#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Morpheus PR Gatekeeper Bot (Zero-Dep Pure Python 3.12, -W error).

Mechanically enforces TauCeti-grade PR metadata, Active Model Allowlist
(AGENTS.md Rule 12), structured Quality Pass (Q1-Q5), diff-size/binary/symlink
guards, new Lean file <= 1,250-line cap, source file-header preflight
(.lean / .rs / .mph), Trojan-Source bidi Unicode ban, and frozen-baseline
protection. Zero network access, zero os.environ reads, deterministic SplitMix64
self-test across 10/10 adversarial traps (B01-B10).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

ALLOWED_TRACKS = frozenset(
    {"morpheus", "lattice", "formalization", "paper", "tests", "docs", "infra"}
)
ALLOWED_SCOPE_GUARDS = frozenset(
    {"no-frozen-baselines-edited", "explicit-maintainer-override"}
)
ALLOWED_MODEL_PREFIXES = ("Gemini", "Morpheus")
ALLOWED_QP_STATUSES = frozenset({"checked", "changed", "declined", "n/a"})
REQUIRED_QP_KEYS = ("Q1", "Q2", "Q3", "Q4", "Q5")

MAX_NEW_LEAN_LINES = 1250
MAX_ADDED_LINES = 5000
MAX_CHANGED_FILES = 200

FROZEN_PREFIXES = (
    "code/",
    "cleanroom/",
    "papers/wp030_shape_propulsion/cleanroom/",
    "papers/wp031_3d_j2_hil/cleanroom/",
    "papers/wp032_bennu_3body/cleanroom/",
    "papers/wp033_halo_tag_guidance/cleanroom/",
    "papers/wp034_null_cone_gravity/cleanroom/",
    "papers/wp035_tuft_hagedorn_repair/cleanroom/",
)
FROZEN_EXACT = frozenset({"LICENSE"})

BOT_MARKER = "<!-- morpheus-pr-gatekeeper:v1 -->"

TRACK_RX = re.compile(r"(?m)^\s*Track:\s*([A-Za-z0-9_.-]+)\s*$")
MODEL_RX = re.compile(r"(?m)^\s*Model:\s*(.+?)\s*$")
SCOPE_RX = re.compile(r"(?m)^\s*Scope-Guard:\s*([A-Za-z0-9_.-]+)\s*$")
QP_LINE_RX = re.compile(
    r"(?m)^\s*-\s*(Q[1-5])\b[^:]*:\s*(checked|changed|declined|n/a)\b(.*)$"
)
MPH_MODEL_RX = re.compile(r'(?m)^\s*model\s+"([^"]+)"\s*$')
LEAN_FORBIDDEN_OPT_RX = re.compile(
    r"set_option\s+(?:warningAsError\s+false|linter\.deprecated\s+false|maxHeartbeats\s+0)"
)
PLACEHOLDER_NOTES = frozenset({"", "...", "\u2026", "tbd", "todo", "none"})


def splitmix64(x: int) -> int:
    z = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF


def fnv1a_64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def is_allowed_model(model: str) -> bool:
    m = model.strip()
    if not m or m.startswith("<") or m.endswith(">"):
        return False
    if m.lower() == "human":
        return True
    return any(m.startswith(p) for p in ALLOWED_MODEL_PREFIXES)


def find_bidi_or_invisible(text: str) -> int | None:
    for ch in text:
        cp = ord(ch)
        if (
            (0x202A <= cp <= 0x202E)
            or (0x2066 <= cp <= 0x2069)
            or (0x200B <= cp <= 0x200F)
            or cp == 0x2060
            or cp == 0xFEFF
            or (0xE0000 <= cp <= 0xE007F)
        ):
            return cp
    return None


PAPER_CLEANROOM_RX = re.compile(r"^papers/[A-Za-z0-9_.-]+/cleanroom/")


def is_paper_cleanroom_path(rel: str) -> bool:
    return bool(PAPER_CLEANROOM_RX.match(rel))


def is_frozen_path(rel: str) -> bool:
    return rel in FROZEN_EXACT or any(rel.startswith(p) for p in FROZEN_PREFIXES)


def validate_pr_body(
    body: str,
    changed_files: list[str],
    file_statuses: dict[str, str] | None = None,
) -> tuple[list[str], dict[str, str]]:
    errors: list[str] = []
    meta: dict[str, str] = {}

    m_track = TRACK_RX.search(body)
    if not m_track:
        errors.append("Missing `Track: <name>` header in PR description.")
    else:
        track = m_track.group(1).strip()
        if track not in ALLOWED_TRACKS:
            errors.append(
                f"Invalid `Track: {track}` (allowed: {', '.join(sorted(ALLOWED_TRACKS))})."
            )
        else:
            meta["track"] = track

    m_model = MODEL_RX.search(body)
    if not m_model:
        errors.append("Missing `Model: <name>` header in PR description.")
    else:
        model = m_model.group(1).strip()
        if not is_allowed_model(model):
            errors.append(
                f"Disallowed `Model: {model}` (AGENTS.md Rule 12 permits only Gemini*, Morpheus*, or human)."
            )
        else:
            meta["model"] = model

    m_scope = SCOPE_RX.search(body)
    if not m_scope:
        errors.append("Missing `Scope-Guard:` header in PR description.")
    else:
        sg = m_scope.group(1).strip()
        if sg not in ALLOWED_SCOPE_GUARDS:
            errors.append(
                f"Invalid `Scope-Guard: {sg}` (allowed: {', '.join(sorted(ALLOWED_SCOPE_GUARDS))})."
            )
        else:
            meta["scope_guard"] = sg

    qp_found: dict[str, tuple[str, str]] = {}
    for m in QP_LINE_RX.finditer(body):
        qkey = m.group(1)
        status = m.group(2).lower()
        note = m.group(3).lstrip(" \t\u2014\u2013-:").strip()
        qp_found[qkey] = (status, note)

    for qkey in REQUIRED_QP_KEYS:
        if qkey not in qp_found:
            errors.append(
                f"Missing or malformed Quality pass line `{qkey}` (must start with checked/changed/declined/n/a)."
            )
            continue
        status, note = qp_found[qkey]
        if status not in ALLOWED_QP_STATUSES:
            errors.append(f"Invalid Quality pass status `{status}` on {qkey}.")
        if note.lower() in PLACEHOLDER_NOTES or len(note) < 4:
            errors.append(f"Quality pass `{qkey}` needs a brief non-placeholder note.")

    code_exts = (".rs", ".lean", ".py", ".cpp", ".hpp", ".swift", ".java", ".mph")
    touches_code = any(f.endswith(code_exts) for f in changed_files)
    if touches_code and "Q3" in qp_found and qp_found["Q3"][0] == "n/a":
        errors.append("Quality pass `Q3` cannot be `n/a` when code/proof files changed.")

    if meta.get("scope_guard") != "explicit-maintainer-override":
        frozen_hits: list[str] = []
        for f in changed_files:
            st = (file_statuses or {}).get(f, "M")
            if is_frozen_path(f):
                frozen_hits.append(f)
            elif is_paper_cleanroom_path(f) and not st.startswith("A"):
                frozen_hits.append(f)
        if frozen_hits:
            errors.append(
                f"Frozen baseline / archived cleanroom / root LICENSE touched without override: {', '.join(frozen_hits)}"
            )

    return errors, meta


def validate_file_content(
    rel: str,
    content: bytes,
    *,
    is_new: bool,
    is_symlink: bool = False,
) -> list[str]:
    errors: list[str] = []
    if is_symlink:
        errors.append(f"{rel}: symlinks are forbidden in repository PR diffs.")
        return errors

    text_exts = (".lean", ".rs", ".py", ".mph", ".md", ".yml", ".yaml", ".toml", ".json", ".cpp", ".hpp")
    if not rel.endswith(text_exts):
        return errors

    if b"\x00" in content:
        errors.append(f"{rel}: NUL byte detected in text source file.")
        return errors

    try:
        text = content.decode("utf-8")
    except UnicodeDecodeError:
        errors.append(f"{rel}: invalid UTF-8 in text source file.")
        return errors

    bad_cp = find_bidi_or_invisible(text)
    if bad_cp is not None:
        errors.append(f"{rel}: Trojan-Source bidi/invisible Unicode U+{bad_cp:04X} forbidden.")

    lines = text.splitlines()

    if rel.endswith(".lean"):
        if is_new and len(lines) > MAX_NEW_LEAN_LINES:
            errors.append(
                f"{rel}: new .lean file has {len(lines)} lines (> {MAX_NEW_LEAN_LINES}-line TauCeti cap)."
            )
        if not re.search(r"(?m)^module\s*$", text):
            errors.append(f"{rel}: missing Lean 4 `module` header.")
        if LEAN_FORBIDDEN_OPT_RX.search(text):
            errors.append(f"{rel}: forbidden Lean warning/heartbeat suppression option.")

    if rel.endswith(("/src/lib.rs", "/src/main.rs")):
        if "#![forbid(" not in text or "unsafe_code" not in text:
            errors.append(f"{rel}: Rust crate root missing `#![forbid(unsafe_code, ...)]`.")

    if rel.endswith(".mph"):
        m_mod = MPH_MODEL_RX.search(text)
        if not m_mod:
            errors.append(f'{rel}: .mph module missing `model "..."` allowlist header.')
        elif not is_allowed_model(m_mod.group(1)):
            errors.append(
                f"{rel}: .mph declares disallowed model `{m_mod.group(1)}` (S11_MODEL_ALLOWLIST)."
            )

    return errors


def git_exe() -> str:
    import shutil

    return shutil.which("git") or "/usr/bin/git"


GIT_REF_RX = re.compile(r"^[A-Za-z0-9_./~^-]{1,128}$")


def validate_git_ref(ref: str) -> str:
    if not GIT_REF_RX.match(ref):
        raise ValueError(f"Invalid git ref/SHA: {ref!r}")
    return ref


def git_changed_files(repo_root: pathlib.Path, base: str, head: str) -> list[tuple[str, str]]:
    ref_range = f"{validate_git_ref(base)}...{validate_git_ref(head)}"
    out = subprocess.check_output(
        [git_exe(), "diff", "--name-status", "--no-renames", ref_range],
        cwd=str(repo_root),
    ).decode("utf-8")
    items: list[tuple[str, str]] = []
    for raw in out.splitlines():
        if not raw.strip():
            continue
        parts = raw.split("\t", 1)
        if len(parts) == 2:
            items.append((parts[0].strip(), parts[1].strip()))
    return items


def git_added_lines(repo_root: pathlib.Path, base: str, head: str) -> int:
    ref_range = f"{validate_git_ref(base)}...{validate_git_ref(head)}"
    out = subprocess.check_output(
        [git_exe(), "diff", "--numstat", ref_range],
        cwd=str(repo_root),
    ).decode("utf-8")
    total = 0
    for raw in out.splitlines():
        parts = raw.split("\t")
        if parts and parts[0].isdigit():
            total += int(parts[0])
    return total


def audit_diff(repo_root: pathlib.Path, base: str, head: str) -> tuple[list[str], list[str], int]:
    changes = git_changed_files(repo_root, base, head)
    changed_paths = [p for _, p in changes]
    added = git_added_lines(repo_root, base, head)
    errors: list[str] = []

    if len(changed_paths) > MAX_CHANGED_FILES:
        errors.append(f"PR touches {len(changed_paths)} files (> {MAX_CHANGED_FILES} cap).")
    if added > MAX_ADDED_LINES:
        errors.append(f"PR adds {added} lines (> {MAX_ADDED_LINES} cap).")

    for status, rel in changes:
        if status.startswith("D"):
            continue
        path = repo_root / rel
        if path.is_symlink():
            errors.extend(validate_file_content(rel, b"", is_new=status.startswith("A"), is_symlink=True))
            continue
        if not path.is_file():
            continue
        errors.extend(
            validate_file_content(rel, path.read_bytes(), is_new=status.startswith("A"))
        )

    return errors, changed_paths, added


def render_bot_comment(
    meta: dict[str, str],
    changed_files: list[str],
    added_lines: int,
    errors: list[str],
) -> str:
    status_badge = "PASS" if not errors else "FAIL"
    track = meta.get("track", "unknown")
    model = meta.get("model", "unknown")
    scope = meta.get("scope_guard", "unknown")
    lines = [
        BOT_MARKER,
        f"### Morpheus PR Gatekeeper — **{status_badge}**",
        "",
        "| Check | Value |",
        "| :--- | :--- |",
        f"| **Track** | `track/{track}` |",
        f"| **Active Model (`S11`)** | `{model}` |",
        f"| **Scope-Guard** | `{scope}` |",
        f"| **Diff Footprint** | `{len(changed_files)}` files, `+{added_lines}` lines |",
        f"| **Findings** | `{len(errors)}` |",
    ]
    if errors:
        lines.append("")
        lines.append("**Action required:**")
        for err in errors:
            lines.append(f"- {err}")
    return "\n".join(lines) + "\n"


def run_self_test() -> tuple[bool, str]:
    valid_body = (
        "Track: infra\n"
        "Model: Gemini 4 Neon\n"
        "Scope-Guard: no-frozen-baselines-edited\n\n"
        "Quality pass:\n"
        "- Q1 Duplicates & reuse: checked — no duplicate bot in tests/.\n"
        "- Q2 Hypotheses & scope: checked — scoped strictly to PR gatekeeper.\n"
        "- Q3 Zero-unsafe & warnings: checked — python3 -W error clean.\n"
        "- Q4 Correspondence & determinism: checked — deterministic SplitMix64 receipt.\n"
        "- Q5 Proof / file modularity: checked — compact single-module bot.\n"
    )
    ok_errs, ok_meta = validate_pr_body(valid_body, ["tests/pr_bot.py"])
    if ok_errs or ok_meta.get("track") != "infra":
        return False, f"Positive PR body unexpectedly failed: {ok_errs}"

    traps: list[tuple[str, bool]] = [
        ("B01_MISSING_TRACK", bool(validate_pr_body(valid_body.replace("Track: infra\n", ""), [])[0])),
        (
            "B02_DISALLOWED_MODEL",
            bool(validate_pr_body(valid_body.replace("Gemini 4 Neon", "ExternalThirdParty-Agent"), [])[0]),
        ),
        (
            "B03_PLACEHOLDER_QUALITY_PASS",
            bool(validate_pr_body(valid_body.replace("checked — no duplicate bot in tests/.", "\u2026"), [])[0]),
        ),
        (
            "B04_CONTRADICTORY_NA_QUALITY_PASS",
            bool(
                validate_pr_body(
                    valid_body.replace("checked — python3 -W error clean.", "n/a — skipped"),
                    ["morpheus/src/main.rs"],
                )[0]
            ),
        ),
        (
            "B05_OVERSIZED_NEW_LEAN_FILE",
            bool(
                validate_file_content(
                    "lean/TooBig.lean",
                    ("module\n" + "-- x\n" * (MAX_NEW_LEAN_LINES + 5)).encode("utf-8"),
                    is_new=True,
                )
            ),
        ),
        (
            "B06_MISSING_LEAN_MODULE_HEADER",
            bool(validate_file_content("lean/NoMod.lean", b"def x : Nat := 1\n", is_new=True)),
        ),
        (
            "B07_MISSING_RUST_FORBID_UNSAFE",
            bool(validate_file_content("morpheus/src/lib.rs", b"pub fn f() {}\n", is_new=False)),
        ),
        (
            "B08_DISALLOWED_MPH_MODEL",
            bool(
                validate_file_content(
                    "morpheus/proofs/bad.mph",
                    b'module Bad\nmodel "ExternalThirdParty-Agent"\n',
                    is_new=True,
                )
            ),
        ),
        (
            "B09_FROZEN_BASELINE_TOUCH",
            bool(validate_pr_body(valid_body, ["LICENSE"])[0]),
        ),
        (
            "B10_BIDI_TROJAN_SOURCE",
            bool(
                validate_file_content(
                    "tests/bidi.py",
                    f"# trap {chr(0x202E)} bidi\n".encode("utf-8"),
                    is_new=True,
                )
            ),
        ),
        (
            "B11_MODIFIED_ARCHIVED_CLEANROOM",
            bool(
                validate_pr_body(
                    valid_body,
                    ["papers/ramanujan_music_in_numbers/cleanroom/ed2.typ"],
                    {"papers/ramanujan_music_in_numbers/cleanroom/ed2.typ": "M"},
                )[0]
            ),
        ),
        (
            "B12_NEW_VERBATIM_CLEANROOM_INTAKE_ALLOWED",
            not validate_pr_body(
                valid_body,
                ["papers/new_paper/cleanroom/intake.typ"],
                {"papers/new_paper/cleanroom/intake.typ": "A"},
            )[0],
        ),
    ]

    failed = [name for name, caught in traps if not caught]
    if failed:
        return False, f"Adversarial traps failed to reject: {', '.join(failed)}"

    # Verify repo CONTRIBUTING.md and PR template exist and carry required markers.
    contrib = ROOT / "CONTRIBUTING.md"
    tmpl = ROOT / ".github" / "pull_request_template.md"
    if not contrib.is_file():
        return False, "Missing root CONTRIBUTING.md"
    if not tmpl.is_file():
        return False, "Missing .github/pull_request_template.md"
    tmpl_text = tmpl.read_text(encoding="utf-8")
    for token in ("Track:", "Model:", "Scope-Guard:", "Quality pass:", "Q1", "Q5"):
        if token not in tmpl_text:
            return False, f".github/pull_request_template.md missing `{token}`"

    acc = 0
    state = 0x4D4F5250424F5431
    h = hashlib.sha256()
    for name, _ in traps:
        state = splitmix64(state ^ fnv1a_64(name.encode("utf-8")))
        acc ^= state
        h.update(name.encode("utf-8"))
    summary = (
        f"[PASS] Morpheus PR Gatekeeper self-test: {len(traps)}/{len(traps)} adversarial traps "
        f"(B01-B12) + CONTRIBUTING.md & PR template OK (xor=0x{acc:016x}, sha256={h.hexdigest()[:16]})"
    )
    return True, summary


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Morpheus PR Gatekeeper Bot")
    parser.add_argument("--self-test", action="store_true", help="Run 10/10 adversarial traps")
    parser.add_argument("--check-diff", action="store_true", help="Audit local git diff & headers")
    parser.add_argument("--check-event", type=pathlib.Path, help="GitHub pull_request event JSON")
    parser.add_argument("--base", default="main", help="Base git ref/SHA for diff audit")
    parser.add_argument("--head", default="HEAD", help="Head git ref/SHA for diff audit")
    parser.add_argument("--emit-comment", type=pathlib.Path, help="Write sticky Markdown comment")
    parser.add_argument("--emit-label", type=pathlib.Path, help="Write auto track label")
    args = parser.parse_args(argv)

    if args.self_test:
        ok, msg = run_self_test()
        print(msg)
        if not ok:
            return 1

    if args.check_event:
        event = json.loads(args.check_event.read_text(encoding="utf-8"))
        pr = event.get("pull_request") or {}
        body = pr.get("body") or ""
        diff_errs, changed_files, added_lines = audit_diff(ROOT, args.base, args.head)
        file_statuses = {p: s for s, p in git_changed_files(ROOT, args.base, args.head)}
        body_errs, meta = validate_pr_body(body, changed_files, file_statuses)
        all_errs = body_errs + diff_errs

        if args.emit_comment:
            args.emit_comment.write_text(
                render_bot_comment(meta, changed_files, added_lines, all_errs),
                encoding="utf-8",
            )
        if args.emit_label and "track" in meta:
            args.emit_label.write_text(f"track/{meta['track']}\n", encoding="utf-8")

        if all_errs:
            for err in all_errs:
                print(f"::error::{err}")
            return 1
        print(
            f"[PASS] PR Gatekeeper: track={meta['track']}, model={meta['model']}, "
            f"files={len(changed_files)}, added=+{added_lines}, 0 findings"
        )
        return 0

    if args.check_diff:
        diff_errs, changed_files, added_lines = audit_diff(ROOT, args.base, args.head)
        if diff_errs:
            for err in diff_errs:
                print(f"[FAIL] {err}")
            return 1
        print(
            f"[PASS] PR diff/header preflight: {len(changed_files)} files, +{added_lines} lines, 0 findings"
        )
        return 0

    if not args.self_test:
        parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
