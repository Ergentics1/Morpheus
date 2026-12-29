#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Governance document inline-path and live-count drift auditor (SKILLS.md P3/G9).

Zero external dependencies (Python 3.12+ standard library only). Complements CI-6
(which validates Markdown links `[label](path)`) by checking inline backtick paths
and key headline counts across canonical governance docs against live repo state.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys
from typing import Dict, List, Optional, Sequence, Tuple

TESTS_DIR = pathlib.Path(__file__).resolve().parent
if str(TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(TESTS_DIR))

from content_integrity_audit import CANONICAL_PAPERS, ROOT  # noqa: E402

DOC_FILES: Tuple[str, ...] = (
    "AGENTS.md",
    "GEMINI.md",
    "MORPHEUS.md",
    "LEGION.md",
    "PRISMA-M.md",
    "SKILLS.md",
    "tests/README.md",
)

LEXICAL_DOC_FILES: Tuple[str, ...] = DOC_FILES + ("README.md",)

CANONICAL_SOURCES_PATH = ROOT / "data" / "citations" / "canonical_primary_sources.json"
UNVERSIONED_PALOMAR_LINK_RX = re.compile(r"\[`?(PALOMAR-\d{4}-\d{2}-\d{2}-\d{6})`?\]\(")
DEPRECATED_URL_RX = re.compile(r"https://github\.com/ammkrn/nanoda(?![A-Za-z0-9_.-])")
DEPRECATED_SPELLING_RULES: Tuple[Tuple[str, re.Pattern[str], str], ...] = (
    ("NanoDa", re.compile(r"\bNanoDa\b"), "use `nanoda` (library/checker) or `nanoda_bin` (executable)"),
    ("Lean Comparator", re.compile(r"\bLean Comparator\b"), "use `lake comparator` (merged into Lean 4 v4.35.0)"),
    ("APA~7", re.compile(r"APA~7"), "use `APA 7th`"),
    (
        "PRISM-M / Prisma-M",
        re.compile(r"\b(?:PRISM-M|Prisma-M)\b"),
        "use `PRISMA-Math` (or `PRISMA-M` on archived v1.0/v1.1 manuscripts)",
    ),
    (
        "PRISM-Math / Prisma-Math",
        re.compile(r"\b(?:PRISM-Math|Prisma-Math)\b"),
        "use `PRISMA-Math` (Morpheus mathematical extension, Wilson 2026)",
    ),
)

PRISMA_ZERO_TRUST_FORBIDDEN_RX = re.compile(
    r"\b(?:"
    r"honest(?:ly|y)?|dishonest(?:ly|y)?|truthful(?:ly)?|sincer(?:e|ely|ity)|candid(?:ly)?|"
    r"good\s+faith|trust\s+me|trustworth(?:y|iness)|"
    r"blindspots?|blind\s+to|blindly|blind\s+acceptance"
    r")\b",
    re.IGNORECASE,
)

PATH_PREFIXES: Tuple[str, ...] = (
    ".github/",
    "cleanroom/",
    "code/",
    "data/",
    "formalization/",
    "lattice/",
    "morpheus/",
    "papers/",
    "reconciliation/",
    "swiftpp/",
    "tests/",
)

BACKTICK_RX = re.compile(r"`([^`\n]+)`")
SKIP_CHARS = set("<>*${}|,;")
SKIP_SUBSTRINGS: Tuple[str, ...] = ("...", "/target/", "/.lake/", "/.build/", "/build/", "__pycache__")


def _extract_inline_paths(md_text: str) -> List[str]:
    paths: List[str] = []
    # Strip fenced code blocks so shell command snippets don't mix flags into paths.
    scrubbed = re.sub(r"```.*?```", "", md_text, flags=re.S)
    for token in BACKTICK_RX.findall(scrubbed):
        cand = token.strip()
        if not cand or any(c.isspace() for c in cand):
            continue
        if any(c in SKIP_CHARS for c in cand) or any(s in cand for s in SKIP_SUBSTRINGS):
            continue
        if cand.startswith("./"):
            cand = cand[2:]
        if not cand.startswith(PATH_PREFIXES):
            continue
        if ":" in cand:
            cand = cand.split(":", 1)[0]
        cand = cand.rstrip(".,;")
        if cand and cand.startswith(PATH_PREFIXES):
            paths.append(cand)
    return paths


def _git_ls_files() -> List[str]:
    out = subprocess.check_output(["git", "-C", str(ROOT), "ls-files"], text=True)
    return [line.strip() for line in out.splitlines() if line.strip()]


def collect_live_counts() -> Dict[str, int]:
    tracked = _git_ls_files()
    rust_crates = sum(1 for p in tracked if p == "Cargo.toml" or p.endswith("/Cargo.toml"))
    rust_files = sum(1 for p in tracked if p.endswith(".rs"))
    lean_projects = sum(1 for p in tracked if p == "lakefile.toml" or p.endswith("/lakefile.toml"))
    lean_files = sum(1 for p in tracked if p.endswith(".lean"))
    java_files = sum(1 for p in tracked if p.endswith(".java"))
    py_maintained = sum(
        1
        for p in tracked
        if p.endswith(".py") and not p.startswith("code/") and "/cleanroom/" not in p
    )
    sh_files = sum(1 for p in tracked if p.endswith(".sh"))
    manifests = sum(1 for p in tracked if p == "MANIFEST.sha256" or p.endswith("/MANIFEST.sha256"))
    dois = json.loads((ROOT / "data/zenodo/paper_dois.json").read_text(encoding="utf-8"))
    papers_total = len(CANONICAL_PAPERS)
    hexagon_locked = sum(1 for p in dois.get("papers", []) if p.get("hexagon_id"))
    neg_text = (ROOT / "NEGATIVES.md").read_text(encoding="utf-8")
    neg_ids = set(re.findall(r"^\|\s*\*\*(NEG-[MEW]\d+)\*\*\s*\|", neg_text, flags=re.M))
    return {
        "rust_crates": rust_crates,
        "rust_files": rust_files,
        "lean_projects": lean_projects,
        "lean_files": lean_files,
        "java_files": java_files,
        "py_maintained": py_maintained,
        "sh_files": sh_files,
        "manifests": manifests,
        "papers": papers_total,
        "hexagon_locked": hexagon_locked,
        "neg_ids": len(neg_ids),
    }


def check_doc_inline_paths(rel: str, text: str, root: pathlib.Path = ROOT) -> List[str]:
    findings: List[str] = []
    seen = set()
    for p in _extract_inline_paths(text):
        if p in seen:
            continue
        seen.add(p)
        if not (root / p).exists():
            findings.append(f"{rel}: missing inline path `{p}`")
    return findings


def check_doc_counts(rel: str, text: str, live: Dict[str, int]) -> List[str]:
    """Validate structured live headline counts in summary docs."""
    patterns: List[Tuple[str, str, int]] = [
        ("rust_crates", r"`(\d+)(?:/\d+)?`(?:\s+zero-crate)?\s+Rust(?:\s+Edition\s+`?2024`?|\s+Ed\.\s+`?2024`?)?\s+crates", live["rust_crates"]),
        ("rust_files", r"`([1-9]\d+)`\s+`\.rs`(?:\s+files)?", live["rust_files"]),
        ("lean_projects", r"`(\d+)(?:/\d+)?`\s+Lean(?:\s+4\.36\.0)?\s+projects", live["lean_projects"]),
        ("lean_files", r"`([1-9]\d+)`\s+`\.lean`(?:\s+files)?", live["lean_files"]),
        ("java_files", r"`(\d+)`\s+(?:Pure\s+)?Java\s+21(?:\s+files)?", live["java_files"]),
        ("py_maintained", r"`(\d+)`\s+maintained\s+(?:Python(?:\s+3\.12)?|`\.py`)", live["py_maintained"]),
        ("manifests", r"`(\d+)/\d+`\s+(?:Data Model\s+)?`MANIFEST\.sha256`", live["manifests"]),
        ("neg_ids", r"`(\d+)`\s+unique\s+`NEG-\*`\s+IDs", live["neg_ids"]),
        ("sh_files", r"`(\d+)`\s+`\.sh`(?:\s+(?:files|scripts))?", live["sh_files"]),
        ("hexagon_locked", r"`(\d+)/\d+`\s+papers?\s+with\s+Hexagon\s+IDs", live["hexagon_locked"]),
    ]
    findings: List[str] = []
    for key, rx, expected in patterns:
        for m in re.finditer(rx, text):
            got = int(m.group(1))
            if got != expected:
                findings.append(f"{rel}: stale {key} count `{got}` (live: `{expected}`)")
    return findings


def check_canonical_sources_registry(
    registry_path: pathlib.Path = CANONICAL_SOURCES_PATH,
) -> List[str]:
    """Validate structural integrity of data/citations/canonical_primary_sources.json."""
    findings: List[str] = []
    if not registry_path.is_file():
        return [f"missing canonical primary-source registry: {registry_path.name}"]
    data = json.loads(registry_path.read_text(encoding="utf-8"))
    sources = data.get("sources", [])
    if len(sources) < 4:
        findings.append(f"canonical_primary_sources.json: expected >= 4 sources, got {len(sources)}")
    seen_keys: set[str] = set()
    seen_aliases: set[str] = set()
    for src in sources:
        key = str(src.get("key", "")).strip()
        if not key:
            findings.append("canonical_primary_sources.json: empty source key")
            continue
        lk = key.lower()
        if lk in seen_keys:
            findings.append(f"canonical_primary_sources.json: duplicate key '{key}'")
        seen_keys.add(lk)
        if not src.get("doi") and not src.get("url"):
            findings.append(f"canonical_primary_sources.json: '{key}' missing both doi and url")
        url = src.get("url")
        if url and DEPRECATED_URL_RX.search(str(url)):
            findings.append(f"canonical_primary_sources.json: '{key}' uses deprecated url '{url}'")
        for alias in src.get("legacy_aliases", []):
            al = str(alias).strip().lower()
            if al in seen_keys or al in seen_aliases:
                findings.append(f"canonical_primary_sources.json: colliding legacy alias '{alias}'")
            seen_aliases.add(al)
    return findings


def check_doc_lexical_consistency(rel: str, text: str) -> List[str]:
    """Catch unversioned Palomar display citations, deprecated URLs, and spelling drift."""
    findings: List[str] = []
    for m in UNVERSIONED_PALOMAR_LINK_RX.finditer(text):
        findings.append(f"{rel}: unversioned Palomar display citation `{m.group(1)}` (append `v<N>`)")
    for m in DEPRECATED_URL_RX.finditer(text):
        findings.append(f"{rel}: deprecated repository URL `{m.group(0)}` (use `ammkrn/nanoda_lib`)")
    for label, rx, hint in DEPRECATED_SPELLING_RULES:
        if rx.search(text):
            findings.append(f"{rel}: non-canonical spelling `{label}` ({hint})")
    return findings


def check_prisma_math_zero_trust_lexicon(rel: str, text: str) -> List[str]:
    """Enforce zero-exemption -trust discipline on PRISMA-M.md (no social-trust/perceptual traps)."""
    if rel != "PRISMA-M.md":
        return []
    findings: List[str] = []
    for lineno, line in enumerate(text.splitlines(), start=1):
        for m in PRISMA_ZERO_TRUST_FORBIDDEN_RX.finditer(line):
            findings.append(
                f"{rel}:{lineno}: forbidden social-trust/perceptual false trap `{m.group(0)}` "
                "(use explicit kernel-auditable -trust wording)"
            )
    return findings


def audit_all_docs() -> Tuple[bool, str]:
    live = collect_live_counts()
    findings: List[str] = []
    checked_paths = 0
    findings.extend(check_canonical_sources_registry())
    for rel in DOC_FILES:
        path = ROOT / rel
        if not path.exists():
            findings.append(f"missing governance doc {rel}")
            continue
        text = path.read_text(encoding="utf-8")
        checked_paths += len(set(_extract_inline_paths(text)))
        findings.extend(check_doc_inline_paths(rel, text, ROOT))
        if rel in ("LEGION.md", "MORPHEUS.md", "SKILLS.md", "tests/README.md"):
            findings.extend(check_doc_counts(rel, text, live))
        if rel == "PRISMA-M.md":
            findings.extend(check_prisma_math_zero_trust_lexicon(rel, text))
    for rel in LEXICAL_DOC_FILES:
        path = ROOT / rel
        if path.exists():
            findings.extend(check_doc_lexical_consistency(rel, path.read_text(encoding="utf-8")))
    if findings:
        return False, "; ".join(findings[:8]) + (
            f" (+{len(findings) - 8} more)" if len(findings) > 8 else ""
        )
    return (
        True,
        f"{len(DOC_FILES)} governance docs + README.md clean ({checked_paths} inline paths, "
        f"canonical sources + lexical + PRISMA-Math -trust rules OK, "
        f"live={live['rust_crates']}c/{live['rust_files']}rs/{live['lean_projects']}L/{live['lean_files']}ln/"
        f"{live['java_files']}j/{live['py_maintained']}py/{live['manifests']}m/"
        f"{live['neg_ids']}neg/{live['hexagon_locked']}/{live['papers']}hex/{live['sh_files']}sh)",
    )


def run_self_test() -> Tuple[bool, str]:
    fake_live = {
        "rust_crates": 38,
        "rust_files": 127,
        "lean_projects": 37,
        "lean_files": 219,
        "java_files": 6,
        "py_maintained": 54,
        "sh_files": 0,
        "manifests": 33,
        "papers": 18,
        "hexagon_locked": 12,
        "neg_ids": 140,
    }
    clean = (
        "Uses `tests/README.md` with `38` Rust crates (`127` `.rs`), `37` Lean projects (`219` `.lean`), "
        "`6` Pure Java 21, `54` maintained Python, and `0` `.sh` files. "
        "Cites [`PALOMAR-2026-12-03-000102 v1`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1), "
        "`nanoda` (`https://github.com/ammkrn/nanoda_lib`), `lake comparator`, PRISMA-Math, and APA 7th.\n"
    )
    if (
        check_doc_inline_paths("t.md", clean, ROOT)
        or check_doc_counts("t.md", clean, fake_live)
        or check_doc_lexical_consistency("t.md", clean)
        or check_prisma_math_zero_trust_lexicon("t.md", clean)
    ):
        return False, "clean control failed"

    # Blue positive control (0% FPR): clean PRISMA-M.md -trust terms + valid mathematical lexicon.
    clean_prisma = (
        "Verification-Scope Stratification and Formal-Scope Parity enforce explicit V1/V2/V3 tiers, "
        "detection gaps with zero detection probability on measure-zero strata, colorblind-safe Okabe-Ito palettes, "
        "Scott's Trick, a naive bound, a faithful functor, a system that admits a unique solution, "
        "v lies in R, pure-imaginary eigenvalues, a greedy algorithm, and a forget plot.\n"
    )
    if check_prisma_math_zero_trust_lexicon("PRISMA-M.md", clean_prisma):
        return False, "clean PRISMA-M.md math-allowlist control triggered false positive"

    # Scope-isolation positive control: non-PRISMA-M.md docs are not governed by this rule.
    if check_prisma_math_zero_trust_lexicon("t.md", "Legacy note mentions honest disclosure.\n"):
        return False, "scope-isolation control triggered outside PRISMA-M.md"

    bad_path = "See `tests/ramanujan_java/` for legacy notes.\n"
    if not any("tests/ramanujan_java/" in f for f in check_doc_inline_paths("t.md", bad_path, ROOT)):
        return False, "missed broken inline path trap"

    bad_count = (
        "Covers `23` zero-crate Rust crates (`123` `.rs`), `182` `.lean` files, `5` Java 21, "
        "`47` maintained `.py`, and `109` unique `NEG-*` IDs.\n"
    )
    c_errs = check_doc_counts("t.md", bad_count, fake_live)
    if len(c_errs) != 6:
        return False, f"expected 6 stale count catches, got {c_errs}"

    bad_lex = (
        "See [`PALOMAR-2026-12-03-000102`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1), "
        "NanoDa at https://github.com/ammkrn/nanoda, Lean Comparator, APA~7, PRISM-M, and PRISM-Math.\n"
    )
    l_errs = check_doc_lexical_consistency("t.md", bad_lex)
    if len(l_errs) != 7:
        return False, f"expected 7 lexical drift catches, got {l_errs}"

    # Red negative controls (100% TPR): 8 social-trust / perceptual false-trap injections in PRISMA-M.md.
    bad_prisma = (
        "Formal-Scope Honesty requires honestly scoped proofs truthfully reported in good faith.\n"
        "A trustworthy verifier avoids blindspots, is never blind to strata, and never calls to blindly accept notes.\n"
    )
    p_errs = check_prisma_math_zero_trust_lexicon("PRISMA-M.md", bad_prisma)
    if len(p_errs) != 8:
        return False, f"expected 8 PRISMA-Math -trust catches, got {p_errs}"

    return True, "3+22 doc-drift, lexical, & PRISMA-Math -trust controls OK"


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Audit governance doc inline paths and live counts.")
    parser.add_argument("--self-test", action="store_true", help="Run 3 positive + 22 negative controls.")
    args = parser.parse_args(argv)

    ok = True
    if args.self_test:
        st_ok, st_msg = run_self_test()
        print(f"  [{'PASS' if st_ok else 'FAIL'}] DOC-DRIFT self-test: {st_msg}")
        ok = ok and st_ok

    ad_ok, ad_msg = audit_all_docs()
    print(f"  [{'PASS' if ad_ok else 'FAIL'}] DOC-DRIFT live audit: {ad_msg}")
    ok = ok and ad_ok
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
