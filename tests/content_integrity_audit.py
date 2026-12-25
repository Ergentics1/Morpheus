#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Morpheus Repository-Wide Content-Integrity Audit Harness.

Zero external dependencies (Python 3.12+ standard library only). Enforces
16 deterministic repository-wide integrity gates covering Data Model manifests,
PROVENANCE.md SHA-256 inventories, arXiv bundle hygiene & byte parity, binary
metadata privacy, LaTeX/BibTeX cross-reference integrity, Markdown links,
Lean 4 static trust boundaries, governance ledgers, Code-vs-Data separation,
frozen baseline immutability locks, cross-paper mathematical seam parity,
three-tier Universal Lexicon / readability compliance, GitHub Actions workflow &
release-asset synchronization, and end-to-end formalization statement-to-proof
traceability (zero-Mathlib Lean 4.36.0 + Mathlib4 v4.36.0 + NEG-W29 anti-facade).

Usage:
    python3 tests/content_integrity_audit.py
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import pathlib
import re
import struct
import subprocess
import sys
import tarfile
from typing import Dict, List, Optional, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent

# Canonical LaTeX papers paired with their arXiv bundles and paper directories.
CANONICAL_PAPERS: List[Tuple[str, str, str, str]] = [
    (
        "Paper #01 (Prime Cadences)",
        "paper/prime-cadences.tex",
        "paper/references.bib",
        "arxiv/prime-cadences-arxiv.tar.gz",
    ),
    (
        "Horizon Synthesis Piece I",
        "papers/horizon_synthesis/piece1_propulsion_hardware/paper/piece1_propulsion_hardware.tex",
        "papers/horizon_synthesis/piece1_propulsion_hardware/paper/references.bib",
        "papers/horizon_synthesis/piece1_propulsion_hardware/arxiv/piece1-propulsion-hardware-arxiv.tar.gz",
    ),
    (
        "Horizon Synthesis Piece II",
        "papers/horizon_synthesis/piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.tex",
        "papers/horizon_synthesis/piece2_smallbody_crtbp/paper/references.bib",
        "papers/horizon_synthesis/piece2_smallbody_crtbp/arxiv/piece2-smallbody-crtbp-arxiv.tar.gz",
    ),
    (
        "Horizon Synthesis Piece III",
        "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.tex",
        "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/paper/references.bib",
        "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/arxiv/piece3-nullcone-tuft-hagedorn-arxiv.tar.gz",
    ),
    (
        "Paper PC-II (Triadic Wreath & Nauru)",
        "papers/triadic_wreath_nauru/paper/triadic_wreath_nauru.tex",
        "papers/triadic_wreath_nauru/paper/references.bib",
        "papers/triadic_wreath_nauru/arxiv/triadic-wreath-nauru-arxiv.tar.gz",
    ),
    (
        "Paper PC-III (3-Adic Dic6 & Real-Quadratic Atlas)",
        "papers/triadic_3adic_frontier/paper/triadic_3adic_frontier.tex",
        "papers/triadic_3adic_frontier/paper/references.bib",
        "papers/triadic_3adic_frontier/arxiv/triadic-3adic-frontier-arxiv.tar.gz",
    ),
    (
        "Paper PC-IV (Closing All Four Open Arithmetic Frontiers)",
        "papers/arithmetic_frontiers_closure/paper/arithmetic_frontiers_closure.tex",
        "papers/arithmetic_frontiers_closure/paper/references.bib",
        "papers/arithmetic_frontiers_closure/arxiv/arithmetic-frontiers-closure-arxiv.tar.gz",
    ),
    (
        "Paper PC-V (Real-Quadratic Dic6 Atlas, X0^21(16), & Degree-8 Squeeze)",
        "papers/realquad_x02116_deg8/paper/realquad_x02116_deg8.tex",
        "papers/realquad_x02116_deg8/paper/references.bib",
        "papers/realquad_x02116_deg8/arxiv/realquad-x02116-deg8-arxiv.tar.gz",
    ),
    (
        "Paper PC-VI (Resolution of the Triadic 3-Adic Open Frontiers)",
        "papers/triadic_open_frontiers/paper/triadic_open_frontiers.tex",
        "papers/triadic_open_frontiers/paper/references.bib",
        "papers/triadic_open_frontiers/arxiv/triadic-open-frontiers-arxiv.tar.gz",
    ),
    (
        "Paper PC-VII (Even-Primitive Octic Closure & Portfolio Synthesis)",
        "papers/even_primitive_octic_closure/paper/even_primitive_octic_closure.tex",
        "papers/even_primitive_octic_closure/paper/references.bib",
        "papers/even_primitive_octic_closure/arxiv/even-primitive-octic-closure-arxiv.tar.gz",
    ),
    (
        "Paper #14 (Euler-Mascheroni Frontier)",
        "papers/euler_mascheroni_frontier/paper/euler_mascheroni_frontier.tex",
        "papers/euler_mascheroni_frontier/paper/references.bib",
        "papers/euler_mascheroni_frontier/arxiv/euler-mascheroni-frontier-arxiv.tar.gz",
    ),
    (
        "Paper #15 (PC-VIII: Complete 50/50 Degree-8 Closure)",
        "papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.tex",
        "papers/complete_deg8_nauru_closure/paper/references.bib",
        "papers/complete_deg8_nauru_closure/arxiv/complete-deg8-nauru-closure-arxiv.tar.gz",
    ),
    (
        "Paper #16 (Music in Numbers: Ramanujan Identities & Five Errata)",
        "papers/ramanujan_music_in_numbers/paper/ramanujan_music_in_numbers.tex",
        "papers/ramanujan_music_in_numbers/paper/references.bib",
        "papers/ramanujan_music_in_numbers/arxiv/ramanujan-music-in-numbers-arxiv.tar.gz",
    ),
    (
        "Paper #17 (Mathematical Structure of the Navier-Stokes Equations)",
        "papers/navier_stokes_structure/paper/navier_stokes_structure.tex",
        "papers/navier_stokes_structure/paper/references.bib",
        "papers/navier_stokes_structure/arxiv/navier-stokes-structure-arxiv.tar.gz",
    ),
    (
        "Paper #18 (Horizon Dynamics Meta-Analysis & Governing-Equation Retrospective)",
        "papers/horizon_dynamics_meta_analysis/paper/horizon_dynamics_meta_analysis.tex",
        "papers/horizon_dynamics_meta_analysis/paper/references.bib",
        "papers/horizon_dynamics_meta_analysis/arxiv/horizon-dynamics-meta-analysis-arxiv.tar.gz",
    ),
    (
        "Paper #19 (Cycle Domination, Kelmans Potential, and Exact Sharpness)",
        "papers/cycle_domination_nikoghosyan/paper/cycle_domination_nikoghosyan.tex",
        "papers/cycle_domination_nikoghosyan/paper/references.bib",
        "papers/cycle_domination_nikoghosyan/arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz",
    ),
    (
        "Paper #20 (Geometric Forward-Flatness of Discrete-Time Nonlinear Control Systems)",
        "papers/discrete_time_flatness/paper/discrete_time_flatness.tex",
        "papers/discrete_time_flatness/paper/references.bib",
        "papers/discrete_time_flatness/arxiv/discrete-time-flatness-arxiv.tar.gz",
    ),
    (
        "Paper #21 (Eigenvalue Localization, Rank-One Interlacing, and Tree-Walk Obstructions)",
        "papers/spectral_graph_interlacing_tauceti/paper/spectral_graph_interlacing_tauceti.tex",
        "papers/spectral_graph_interlacing_tauceti/paper/references.bib",
        "papers/spectral_graph_interlacing_tauceti/arxiv/spectral-graph-interlacing-tauceti-arxiv.tar.gz",
    ),
]

# Rule 5 frozen-baseline waiver map (Horizon Synthesis Piece II graduated in v1.10.0: 0 waivers remaining).
FROZEN_UNUSED_BIB_WAIVERS: Dict[str, Set[str]] = {}

# Rule 5 grandfather list for POLICY.md §5.7 Title & Abstract Editorial Standard.
# Strictly non-expanding (graduated Paper #08 in v1.6.0: 12 -> 11; HS-I in v1.7.0: 11 -> 10; HS-II in v1.10.0: 10 -> 9; HS-III in v1.11.0: 9 -> 8);
# Paper #08, HS-I, HS-II, HS-III, and every new paper added to CANONICAL_PAPERS (#16+) undergo strict CI-5 enforcement.
LEGACY_EDITORIAL_WAIVERS: Set[str] = {
    "paper/prime-cadences.tex",
    "papers/triadic_3adic_frontier/paper/triadic_3adic_frontier.tex",
    "papers/arithmetic_frontiers_closure/paper/arithmetic_frontiers_closure.tex",
    "papers/realquad_x02116_deg8/paper/realquad_x02116_deg8.tex",
    "papers/triadic_open_frontiers/paper/triadic_open_frontiers.tex",
    "papers/even_primitive_octic_closure/paper/even_primitive_octic_closure.tex",
    "papers/euler_mascheroni_frontier/paper/euler_mascheroni_frontier.tex",
    "papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.tex",
}

# Rule 5 cryptographic immutability locks on frozen archived baselines.
FROZEN_BASELINE_SHA256: Dict[str, str] = {
    "paper/prime-cadences.tex": "82465e8f5e4d96dd50e0b4f6214bb2ad66b9347c637689633699f21c15ca4048",
    "paper/prime-cadences.pdf": "86d0ab607f44c4849acecc8cf0d9e38899c707e51ed8f76ae2ac6371a6bb1111",
    "arxiv/prime-cadences-arxiv.tar.gz": "406da9dab04ae99cecd9b97a119db08a7c2eaed5cf034ac0d4eb4ac915f991a8",
    "cleanroom/prime_cadences_resolution/paper.typ": "e8628cb105c0f2e7cad113985b1d16f4d142aba922011c035c251b7616a8f37b",
    "papers/wp030_shape_propulsion/cleanroom/paper.typ": "f2202e9e69861143c44a233e4d403ab266d0c47e0a8dd09ea8afc449e9ea914e",
    "papers/wp031_3d_j2_hil/cleanroom/paper.typ": "2e30d56dbb545fbf323defd9b4d89b118d6db872468a7ef84c1e2e34515427ae",
    "papers/wp032_bennu_3body/cleanroom/paper.typ": "c2fe46dbf0ee42c714926fae71ec9811d95389074e27c5e0c829809b6a9b89dd",
    "papers/wp033_halo_tag_guidance/cleanroom/paper.typ": "0f659f079a459dff2926ce8a81101ecec911a78dc0d302d632e34f6346eb8a47",
    "papers/wp034_null_cone_gravity/cleanroom/paper.typ": "113cf012a95cc52bc2c9565d92d2888e6d1fb8cbb9958df35eb447c6ff7872b3",
    "papers/wp035_tuft_hagedorn_repair/cleanroom/paper.typ": "56152791320c286ff118a0ab6f357b7baf51970015f5c499aca47b8d1ca29fd8",
    "papers/horizon_synthesis/piece1_propulsion_hardware/paper/piece1_propulsion_hardware.pdf": "09a646cde8cc989aba5ba909dbe2c14f14745a8005e935b8dd4724d6424f0ebc",
    "papers/horizon_synthesis/piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.pdf": "827238488ea0e5e0b7d246d4a82ed86aad06a861a3202b3354301e0f16130bd7",
    "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.pdf": "f1a4f1cc08bd0cbeee18236c175502149e28e260e94ad4ea016e2be94724aefc",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    return sha256_bytes(path.read_bytes())


PRUNE_DIRS: Set[str] = {".lake", ".git", "target", "__pycache__", ".build", ".swiftpm"}


def git_tracked_files() -> List[str]:
    out = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode("utf-8")
    tracked = {p for p in out.split("\0") if p}
    # Include untracked non-ignored files in tests/ during pre-commit local runs.
    for p in (ROOT / "tests").rglob("*"):
        if p.is_file() and not (PRUNE_DIRS & set(p.parts)):
            tracked.add(p.relative_to(ROOT).as_posix())
    return sorted(tracked)


def find_files_pruned(root_dir: pathlib.Path, filename: str) -> List[pathlib.Path]:
    out: List[pathlib.Path] = []
    for dirpath, dirnames, filenames in os.walk(root_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in PRUNE_DIRS)
        if filename in filenames:
            out.append(pathlib.Path(dirpath) / filename)
    return sorted(out)


def iter_lean_files(proj_dir: pathlib.Path) -> List[pathlib.Path]:
    out: List[pathlib.Path] = []
    for dirpath, dirnames, filenames in os.walk(proj_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in PRUNE_DIRS)
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                out.append(pathlib.Path(dirpath) / fn)
    return out


def gate_ci1_manifests() -> Tuple[bool, str]:
    """CI-1: Verify all MANIFEST.sha256 files using repo-root-relative paths."""
    manifests = find_files_pruned(ROOT, "MANIFEST.sha256")
    if len(manifests) < 22:
        return False, f"Expected >= 22 MANIFEST.sha256 files, found {len(manifests)}"
    checked_entries = 0
    errors: List[str] = []
    for mf in manifests:
        rel_mf = mf.relative_to(ROOT).as_posix()
        lines = [ln.strip() for ln in mf.read_text(encoding="utf-8").splitlines() if ln.strip()]
        if not lines:
            errors.append(f"Empty manifest: {rel_mf}")
            continue
        for ln in lines:
            m = re.match(r"^([0-9a-f]{64})\s+\*?(.+)$", ln)
            if not m:
                errors.append(f"Malformed line in {rel_mf}: {ln}")
                continue
            expected_hash, rel_target = m.group(1), m.group(2)
            if rel_target.startswith("/") or ".." in pathlib.Path(rel_target).parts or "/" not in rel_target:
                errors.append(f"Non-repo-root-relative path in {rel_mf}: {rel_target}")
                continue
            target = ROOT / rel_target
            if not target.is_file():
                errors.append(f"Missing target in {rel_mf}: {rel_target}")
                continue
            actual = sha256_file(target)
            if actual != expected_hash:
                errors.append(f"SHA-256 mismatch in {rel_mf} for {rel_target}: got {actual[:12]} != {expected_hash[:12]}")
            checked_entries += 1
    if errors:
        return False, "; ".join(errors[:5]) + (f" (+{len(errors)-5} more)" if len(errors) > 5 else "")
    return True, f"{len(manifests)}/{len(manifests)} manifests ({checked_entries} JSON entries) exact SHA-256 OK"


def gate_ci2_provenance() -> Tuple[bool, str]:
    """CI-2: Verify every Current SHA-256 row in PROVENANCE.md against disk."""
    prov = ROOT / "PROVENANCE.md"
    if not prov.is_file():
        return False, "PROVENANCE.md missing"
    row_rx = re.compile(r"^\|\s*`([^`]+)`\s*\|[^|]+\|\s*`([0-9a-f]{64})`\s*\|")
    rows = 0
    errors: List[str] = []
    for lineno, line in enumerate(prov.read_text(encoding="utf-8").splitlines(), 1):
        m = row_rx.match(line)
        if not m:
            continue
        rel_path, expected = m.group(1), m.group(2)
        rows += 1
        target = ROOT / rel_path
        if not target.is_file():
            errors.append(f"PROVENANCE.md:{lineno} missing file {rel_path}")
            continue
        actual = sha256_file(target)
        if actual != expected:
            errors.append(f"PROVENANCE.md:{lineno} stale SHA-256 for {rel_path} (disk {actual[:12]} != table {expected[:12]})")
    if rows < 150:
        return False, f"Too few PROVENANCE.md inventory rows parsed ({rows})"
    if errors:
        return False, "; ".join(errors[:5]) + (f" (+{len(errors)-5} more)" if len(errors) > 5 else "")
    return True, f"{rows}/{rows} PROVENANCE.md SHA-256 rows match disk"


def gate_ci3_arxiv_bundles() -> Tuple[bool, str]:
    """CI-3: Verify neutral 0/0 tar headers and byte-for-byte paper/ parity on all 5 arXiv bundles."""
    total_members = 0
    errors: List[str] = []
    for label, tex_rel, _bib_rel, tar_rel in CANONICAL_PAPERS:
        tar_path = ROOT / tar_rel
        paper_dir = (ROOT / tex_rel).parent
        if not tar_path.is_file():
            errors.append(f"Missing tarball: {tar_rel}")
            continue
        with tarfile.open(tar_path, "r:gz") as tf:
            members = [m for m in tf.getmembers() if m.isfile()]
            if not members:
                errors.append(f"Empty tarball: {tar_rel}")
                continue
            for m in members:
                total_members += 1
                if m.uid != 0 or m.gid != 0 or m.uname != "" or m.gname != "":
                    errors.append(f"Non-neutral tar header in {tar_rel}: {m.name} ({m.uid}/{m.gid} {m.uname}/{m.gname})")
                disk_file = paper_dir / m.name
                if not disk_file.is_file():
                    errors.append(f"Tar member {m.name} missing in {paper_dir.relative_to(ROOT)}")
                    continue
                ef = tf.extractfile(m)
                assert ef is not None
                if sha256_bytes(ef.read()) != sha256_file(disk_file):
                    errors.append(f"Parity mismatch in {label}: {m.name}")
    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} arXiv tarballs ({total_members} members) 0/0 headers & byte-exact parity"


def gate_ci4_binary_privacy() -> Tuple[bool, str]:
    """CI-4: Verify zero PNG text metadata chunks and zero local-path leaks in PDFs."""
    # Construct URI prefix dynamically so security.yml does not self-trigger on this script.
    pdf_leak_rx = re.compile(
        rb"(/home/[A-Za-z0-9._-]+/|/Users/[A-Za-z0-9._-]+/|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\|"
        + b"file:"
        + b"///)"
    )
    png_count = 0
    pdf_count = 0
    errors: List[str] = []
    for rel in git_tracked_files():
        p = ROOT / rel
        if not p.is_file():
            continue
        ext = p.suffix.lower()
        if ext == ".png":
            png_count += 1
            data = p.read_bytes()
            pos = 8
            while pos + 8 <= len(data):
                length = struct.unpack(">I", data[pos : pos + 4])[0]
                ctype = data[pos + 4 : pos + 8].decode("ascii", errors="replace")
                if ctype in ("tEXt", "iTXt", "zTXt"):
                    errors.append(f"PNG metadata chunk {ctype} in {rel}")
                pos += 12 + length
        elif ext == ".pdf":
            pdf_count += 1
            if pdf_leak_rx.search(p.read_bytes()):
                errors.append(f"Local path leak in PDF {rel}")
    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{png_count} PNGs & {pdf_count} PDFs clean (0 metadata/path leaks)"


def strip_tex_comments(src: str) -> str:
    out_lines = []
    for line in src.splitlines():
        # Strip unescaped % comments.
        i = 0
        while i < len(line):
            if line[i] == "%" and (i == 0 or line[i - 1] != "\\"):
                line = line[:i]
                break
            i += 1
        out_lines.append(line)
    return "\n".join(out_lines)


# POLICY.md §5.7 & METHODOLOGY.md §6 Title & Abstract Editorial ceilings (Papers #16+).
EDITORIAL_MAX_TITLE_WORDS = 16
EDITORIAL_MAX_TITLE_CHARS = 120
EDITORIAL_MIN_ABSTRACT_WORDS = 50
EDITORIAL_MAX_ABSTRACT_WORDS = 250
EDITORIAL_MAX_ABSTRACT_PARAS = 2
EDITORIAL_MAX_KEYWORDS = 10

_EDITORIAL_INTERNAL_ID_RX = re.compile(
    r"\b(?:NEG-[MEW]\d+|WP[\s~]*\d+|PC-[IVX]+|RCT-\d+)\b"
)
_EDITORIAL_TITLE_RATIO_RX = re.compile(r"\b\d+/\d+\b")
_EDITORIAL_TELEMETRY_RX = re.compile(
    r"(?:\b0x[0-9a-fA-F]{8,}\b|\bSplitMix64\b|\buncert\s*=|\bovf\s*=|\bg\+\+|\bclang\+\+|\bdiff\s+-u\b)"
)
_PREAMBLE_MACRO_RX = re.compile(
    r"\\(?:(?:new|renew|provide)command\*?|DeclareMathOperator\*?)\s*\{\\([A-Za-z]+)\}"
    r"|\\def\\([A-Za-z]+)(?![A-Za-z])"
)
_UNWRAP_CMD_RX = re.compile(
    r"\\(?:emph|textbf|textit|texttt|mathrm|mathbf|mathcal|mathbb|operatorname|text|mbox|textsc)\{([^{}]*)\}"
)


def _consume_balanced(text: str, pos: int, open_ch: str, close_ch: str) -> Tuple[Optional[str], int]:
    """Consume a balanced delimiter group starting at text[pos] == open_ch, respecting escapes."""
    if pos >= len(text) or text[pos] != open_ch:
        return None, pos
    depth = 0
    i = pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[pos + 1 : i], i + 1
        i += 1
    return None, pos


def _extract_braced_arg(tex_src: str, cmd: str) -> Optional[str]:
    """Extract the mandatory {...} argument of \\<cmd>[...]{...} with balanced-brace support."""
    pat = re.compile(rf"(?<![\\A-Za-z])\\{re.escape(cmd)}(?![A-Za-z])")
    n = len(tex_src)
    for m in pat.finditer(tex_src):
        # Skip definitions such as \renewcommand{\title}{...}.
        prev = m.start() - 1
        while prev >= 0 and tex_src[prev].isspace():
            prev -= 1
        if prev >= 0 and tex_src[prev] == "{":
            continue
        i = m.end()
        while i < n and tex_src[i].isspace():
            i += 1
        if i < n and tex_src[i] == "[":
            opt, i = _consume_balanced(tex_src, i, "[", "]")
            if opt is None:
                continue
            while i < n and tex_src[i].isspace():
                i += 1
        if i < n and tex_src[i] == "{":
            body, _ = _consume_balanced(tex_src, i, "{", "}")
            if body is not None:
                return body
    return None


def _extract_preamble_custom_macros(tex_src: str) -> Set[str]:
    """Return every custom macro name declared in the LaTeX preamble before \\begin{document}."""
    preamble = tex_src.split("\\begin{document}", 1)[0] if "\\begin{document}" in tex_src else ""
    macros: Set[str] = set()
    for m in _PREAMBLE_MACRO_RX.finditer(preamble):
        name = m.group(1) or m.group(2)
        if name:
            macros.add(name)
    return macros


def _tex_to_plain(fragment: str) -> Tuple[List[str], str]:
    """Convert a LaTeX title/abstract fragment to plain text and whitespace-delimited words."""
    s = fragment.replace("{,}", ",").replace("~", " ")
    s = s.replace("---", " — ").replace("--", "–").replace("\\,", " ")
    for _ in range(5):
        nxt = _UNWRAP_CMD_RX.sub(r"\1", s)
        if nxt == s:
            break
        s = nxt
    s = s.replace("$", "")
    s = re.sub(r"\\[A-Za-z]+\*?", " ", s)
    s = re.sub(r"[{}]", "", s)
    plain = " ".join(s.split())
    words = plain.split() if plain else []
    return words, plain


def check_title_abstract_editorial(label: str, tex_src: str) -> List[str]:
    """Enforce POLICY.md §5.7 / METHODOLOGY.md §6 editorial bounds on new canonical papers (#16+)."""
    errs: List[str] = []

    raw_title = _extract_braced_arg(tex_src, "title")
    if raw_title is None or not raw_title.strip():
        errs.append(f"{label}: missing \\title{{...}}")
    else:
        t_words, t_plain = _tex_to_plain(raw_title)
        if len(t_words) > EDITORIAL_MAX_TITLE_WORDS:
            errs.append(
                f"{label}: title word count {len(t_words)} > {EDITORIAL_MAX_TITLE_WORDS} (POLICY.md §5.7)"
            )
        if len(t_plain) > EDITORIAL_MAX_TITLE_CHARS:
            errs.append(
                f"{label}: title length {len(t_plain)} chars > {EDITORIAL_MAX_TITLE_CHARS} (POLICY.md §5.7)"
            )
        m_tid = _EDITORIAL_INTERNAL_ID_RX.search(t_plain)
        if m_tid:
            errs.append(f"{label}: title forbidden internal ID '{m_tid.group(0)}'")
        m_rat = _EDITORIAL_TITLE_RATIO_RX.search(t_plain)
        if m_rat:
            errs.append(f"{label}: title forbidden bookkeeping ratio '{m_rat.group(0)}'")

    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_src, re.S)
    if not m_abs:
        errs.append(f"{label}: missing \\begin{{abstract}}...\\end{{abstract}}")
    else:
        raw_abs = m_abs.group(1).strip()
        paras = [p.strip() for p in re.split(r"\n\s*\n", raw_abs) if p.strip()]
        if len(paras) > EDITORIAL_MAX_ABSTRACT_PARAS:
            errs.append(
                f"{label}: abstract paragraphs {len(paras)} > {EDITORIAL_MAX_ABSTRACT_PARAS} (POLICY.md §5.7)"
            )
        a_words, a_plain = _tex_to_plain(raw_abs)
        if len(a_words) < EDITORIAL_MIN_ABSTRACT_WORDS or len(a_words) > EDITORIAL_MAX_ABSTRACT_WORDS:
            errs.append(
                f"{label}: abstract word count {len(a_words)} outside "
                f"[{EDITORIAL_MIN_ABSTRACT_WORDS}, {EDITORIAL_MAX_ABSTRACT_WORDS}] (POLICY.md §5.7)"
            )
        m_aid = _EDITORIAL_INTERNAL_ID_RX.search(raw_abs) or _EDITORIAL_INTERNAL_ID_RX.search(a_plain)
        if m_aid:
            errs.append(f"{label}: abstract internal ID '{m_aid.group(0)}' belongs in body/ledger")
        m_tel = _EDITORIAL_TELEMETRY_RX.search(raw_abs) or _EDITORIAL_TELEMETRY_RX.search(a_plain)
        if m_tel:
            errs.append(f"{label}: abstract telemetry '{m_tel.group(0)}' belongs in body/ledger")
        custom_macros = _extract_preamble_custom_macros(tex_src)
        leaked_macros = sorted(
            cm for cm in custom_macros if re.search(rf"\\{re.escape(cm)}(?![A-Za-z])", raw_abs)
        )
        if leaked_macros:
            errs.append(
                f"{label}: custom preamble macro(s) {leaked_macros} used inside \\begin{{abstract}}"
            )

    raw_kw = _extract_braced_arg(tex_src, "keywords")
    if raw_kw is not None:
        kws = [k.strip() for k in raw_kw.split(",") if k.strip()]
        if len(kws) > EDITORIAL_MAX_KEYWORDS:
            errs.append(f"{label}: keywords count {len(kws)} > {EDITORIAL_MAX_KEYWORDS} (Hexagon cap)")

    return errs


def _self_test_ci5_editorial() -> Tuple[bool, str]:
    """Run 1 positive gold-standard + 10 adversarial negative controls on CI-5 editorial checks."""
    good_abs = (
        "We prove unconditionally, without the Generalized Riemann Hypothesis, that no totally real "
        "degree-8 number field satisfies the Nauru free-core arithmetic conditions "
        "($|\\zeta_F(-1)| = 1{,}536$, empty finite ramification, and small-norm counts $c_2 = 1$, "
        "$c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$). Combined with earlier work ruling out $47$ of "
        "the $50$ transitive subgroups of $S_8$, this eliminates the final three primitive Galois "
        "groups---$\\mathrm{AGL}_3(2)$, $A_8$, and $S_8$---and completes the classification through "
        "degree $8$.\n\n"
        "Because analytic explicit formulas encounter an exact dual barrier inside the surviving "
        "discriminant window $[883{,}114{,}509;\\,890{,}007{,}374]$, we close the problem "
        "geometrically via two independent Hunter--Minkowski lattice enumerations: a degree-$7$ "
        "$E_6$ septic-resolvent sweep and a direct degree-$8$ $E_7$ sweep whose search volume "
        "contracts $45\\times$. Exact Hermite--Sylvester--Bareiss positivity, arbitrary-precision "
        "Sturm certification, and Cohen's Zassenhaus Round-2 algorithm refute every polynomial "
        "survivor. All bounds and computations are cross-verified across independent C++20, Rust, "
        "and Python implementations and machine-checked in Lean 4 and Mathlib4 with zero sorry."
    )
    good_kw = (
        "totally real octic fields, Nauru graph, Hunter--Minkowski geometry of numbers, "
        "Zassenhaus Round-2, Lean 4, Mathlib4"
    )

    def make_tex(title: str, abstract: str, keywords: str = good_kw) -> str:
        return (
            "\\documentclass{amsart}\n"
            "\\newcommand{\\AGL}{\\mathrm{AGL}}\n"
            "\\DeclareMathOperator{\\Gal}{Gal}\n"
            "\\begin{document}\n"
            f"\\title[Short]{{{title}}}\n"
            "\\author{Ergentics}\n"
            "\\subjclass[2020]{Primary 11R42; Secondary 11Y40}\n"
            f"\\keywords{{{keywords}}}\n"
            f"\\begin{{abstract}}\n{abstract}\n\\end{{abstract}}\n"
            "\\end{document}\n"
        )

    pos_tex = make_tex(
        "Unconditional Nonexistence of Totally Real Octic Nauru Fields via $E_6$/$E_7$ Geometry",
        good_abs,
    )
    pos_errs = check_title_abstract_editorial("SYNTH-POS", pos_tex)
    if pos_errs:
        return False, f"positive editorial control failed: {pos_errs}"

    neg_cases: List[Tuple[str, str, str]] = [
        (
            "overlong-title-words",
            make_tex(
                "A Very Long Title With Far Too Many Technical Words Stacked Across Multiple "
                "Methods And Subclauses Exceeding Sixteen Words",
                good_abs,
            ),
            "title word count",
        ),
        (
            "overlong-title-chars",
            make_tex(
                "Ultra-Comprehensive Characterization of Multidimensional Hyperelliptic "
                "Non-Archimedean Cohomological Obstructions in Algebraic Geometry",
                good_abs,
            ),
            "title length",
        ),
        (
            "title-bookkeeping-ratio",
            make_tex("Complete 50/50 Closure of Totally Real Octic Nauru Fields", good_abs),
            "title forbidden bookkeeping ratio",
        ),
        (
            "title-internal-id",
            make_tex("Closure of Octic Fields After PC-VII via Geometry of Numbers", good_abs),
            "title forbidden internal ID",
        ),
        (
            "overlong-abstract-words",
            make_tex("Octic Nauru Nonexistence", good_abs + " " + " ".join(["theorem"] * 120)),
            "abstract word count",
        ),
        (
            "too-many-abstract-paras",
            make_tex(
                "Octic Nauru Nonexistence",
                good_abs + "\n\nThird unnecessary paragraph violating the two-paragraph cap.",
            ),
            "abstract paragraphs",
        ),
        (
            "abstract-internal-id",
            make_tex("Octic Nauru Nonexistence", good_abs + " See NEG-M99 for details."),
            "abstract internal ID",
        ),
        (
            "abstract-telemetry",
            make_tex(
                "Octic Nauru Nonexistence",
                good_abs + " Consensus SplitMix64 digest 0x7ab693534b346761.",
            ),
            "abstract telemetry",
        ),
        (
            "abstract-custom-macro",
            make_tex("Octic Nauru Nonexistence", good_abs.replace("\\mathrm{AGL}", "\\AGL")),
            "custom preamble macro",
        ),
        (
            "over-cap-keywords",
            make_tex(
                "Octic Nauru Nonexistence",
                good_abs,
                keywords=", ".join(f"kw{i}" for i in range(1, 12)),
            ),
            "keywords count",
        ),
    ]
    for trap_name, tex_payload, expected_substr in neg_cases:
        trap_errs = check_title_abstract_editorial(f"TRAP-{trap_name}", tex_payload)
        if not any(expected_substr in e for e in trap_errs):
            return (
                False,
                f"editorial negative trap '{trap_name}' missed expected '{expected_substr}' (got {trap_errs})",
            )
    return True, f"1+{len(neg_cases)} editorial controls OK"


def gate_ci5_latex_bibtex() -> Tuple[bool, str]:
    """CI-5: Verify zero unresolved/duplicate labels, zero broken/unused BibTeX entries, and POLICY.md §5.7 editorial guard."""
    errors: List[str] = []
    total_labels = 0
    total_cites = 0
    enforced_editorial = 0

    if len(LEGACY_EDITORIAL_WAIVERS) != 8:
        errors.append(
            f"LEGACY_EDITORIAL_WAIVERS must remain frozen at 8 remaining legacy papers (got {len(LEGACY_EDITORIAL_WAIVERS)})"
        )
    ed_ok, ed_msg = _self_test_ci5_editorial()
    if not ed_ok:
        errors.append(f"CI-5 editorial self-test failed: {ed_msg}")

    for label, tex_rel, bib_rel, _tar_rel in CANONICAL_PAPERS:
        tex_src = strip_tex_comments((ROOT / tex_rel).read_text(encoding="utf-8"))
        bib_src = (ROOT / bib_rel).read_text(encoding="utf-8")

        raw_labels = re.findall(r"\\label\{([^}]+)\}", tex_src)
        seen_labels: Set[str] = set()
        for lb in raw_labels:
            if lb in seen_labels:
                errors.append(f"{label}: duplicate label {lb}")
            seen_labels.add(lb)
        total_labels += len(seen_labels)

        refs = re.findall(r"\\(?:eq|page)?ref\{([^}]+)\}", tex_src)
        for rf in refs:
            if rf not in seen_labels:
                errors.append(f"{label}: unresolved ref {rf}")

        bib_keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_src))
        cite_blocks = re.findall(
            r"\\cite(?:p|t|alp|alt|author|year|num)?\*?(?:\[[^\]]*\])*\{([^}]+)\}",
            tex_src,
        )
        cited: Set[str] = set()
        for blk in cite_blocks:
            for k in blk.split(","):
                k = k.strip()
                if k:
                    cited.add(k)
        total_cites += len(cited)

        missing = sorted(cited - bib_keys)
        if missing:
            errors.append(f"{label}: undefined cites {missing}")
        waived = FROZEN_UNUSED_BIB_WAIVERS.get(bib_rel, set())
        unused = sorted((bib_keys - cited) - waived)
        if unused:
            errors.append(f"{label}: unused bib entries {unused}")

        # Preprint & POLICY.md authorship/metadata invariants (zero AI co-authors, MSC 2020 & keywords).
        ai_rx = re.compile(r"\b(Gemini|Grok|Claude|ChatGPT|GPT-?\d|Copilot)\b", re.I)
        for auth in re.findall(r"\\author(?:\[[^\]]*\])?\{([^}]*)\}", tex_src):
            if ai_rx.search(auth):
                errors.append(f"{label}: AI assistant listed in \\author{{{auth}}}")
        for pauth in re.findall(r"pdfauthor=\{([^}]*)\}", tex_src):
            if ai_rx.search(pauth):
                errors.append(f"{label}: AI assistant listed in pdfauthor={{{pauth}}}")
        if "\\subjclass[2020]" not in tex_src:
            errors.append(f"{label}: missing \\subjclass[2020]")
        if "\\keywords{" not in tex_src:
            errors.append(f"{label}: missing \\keywords{{...}}")

        if tex_rel not in LEGACY_EDITORIAL_WAIVERS:
            enforced_editorial += 1
            errors.extend(check_title_abstract_editorial(label, tex_src))

    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} LaTeX/BibTeX papers clean "
        f"({total_labels} labels, {total_cites} cited bib keys, 0 unresolved/unused, "
        f"MSC/keywords/sole-author OK, §5.7 editorial: {enforced_editorial} new + {ed_msg})",
    )


def strip_md_code(src: str) -> str:
    # Remove fenced code blocks and inline code spans.
    src = re.sub(r"```.*?```", "", src, flags=re.S)
    src = re.sub(r"`[^`\n]+`", "", src)
    return src


def gate_ci6_markdown_links() -> Tuple[bool, str]:
    """CI-6: Verify every relative link across all tracked Markdown files resolves on disk."""
    md_files = [rel for rel in git_tracked_files() if rel.endswith(".md")]
    link_rx = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
    checked_links = 0
    errors: List[str] = []
    for rel in md_files:
        md_path = ROOT / rel
        text = strip_md_code(md_path.read_text(encoding="utf-8"))
        for raw_target in link_rx.findall(text):
            target = raw_target.strip().split()[0].strip("<>")
            if not target or target.startswith(("#", "http://", "https://", "mailto:")):
                continue
            path_part = target.split("#", 1)[0]
            if not path_part:
                continue
            checked_links += 1
            resolved = (md_path.parent / path_part).resolve()
            if not resolved.exists():
                errors.append(f"{rel}: broken link -> {target}")
    if errors:
        return False, "; ".join(errors[:5]) + (f" (+{len(errors)-5} more)" if len(errors) > 5 else "")
    return True, f"{len(md_files)} Markdown files, {checked_links} relative links resolved (0 broken)"


def strip_lean_comments(src: str) -> str:
    # Remove /- ... -/ nested block comments, -- line comments, and "..." / r#+"..."#+ string literals while preserving \n.
    out: List[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    raw_hashes: Optional[int] = None
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif raw_hashes is not None:
            if src[i] == '"':
                k = i + 1
                matched = 0
                while matched < raw_hashes and k < n and src[k] == "#":
                    matched += 1
                    k += 1
                if matched == raw_hashes:
                    raw_hashes = None
                    out.append(" ")
                    i = k
                else:
                    i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "--":
                j = src.find("\n", i + 2)
                if j == -1:
                    break
                out.append("\n")
                i = j + 1
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif (
                i + 2 < n
                and src[i] == "r"
                and src[i + 1] == "#"
                and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'"))
            ):
                j = i + 1
                hashes = 0
                while j < n and src[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and src[j] == '"':
                    raw_hashes = hashes
                    i = j + 1
                else:
                    out.append(src[i])
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def gate_ci7_lean_static_trust() -> Tuple[bool, str]:
    """CI-7: Verify all Lean 4.36.0 projects obey Palomar `module` policy and zero forbidden tokens or escape hatches."""
    lakefiles = find_files_pruned(ROOT, "lakefile.toml")
    if len(lakefiles) < 17:
        return False, f"Expected >= 17 Lean projects, found {len(lakefiles)}"
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import palomar_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    bypass_common = (
        "sorryAx|byAsSorry|admit|native_decide|unsafe|partial|extern|csimp|axiom|"
        "implemented_by|skipKernelTC|trustCompiler|ofReduceBool|ofReduceNat|"
        "lcProof|lcErased|lcUnreachable|lcAny|unsafeCast|unsafeIO|unsafeBaseIO|"
        "unsafeEIO|reallyUnsafePtrEq|loadDynlib|importModules"
    )
    forbidden_all = re.compile(rf"\b(sorry|{bypass_common})\b")
    forbidden_challenge = re.compile(rf"\b({bypass_common})\b")
    guillemet_rx = re.compile(r"«([^»\n]+)»")
    module_escape_rx = re.compile(r"^\s*(?:public\s+)?(?:meta\s+import\b|(?:meta\s+)?import\s+all\b)", flags=re.M)
    lean_files_checked = 0
    challenge_files_checked = 0
    theorem_count = 0
    errors: List[str] = []
    for lf in lakefiles:
        proj = lf.parent
        tc_path = proj / "lean-toolchain"
        if not tc_path.is_file():
            errors.append(f"Missing lean-toolchain in {proj.relative_to(ROOT)}")
        else:
            tc = tc_path.read_text(encoding="utf-8").strip()
            if tc != "leanprover/lean4:v4.36.0":
                errors.append(f"Toolchain drift in {proj.relative_to(ROOT)}: {tc}")
        challenge_paths: Set[pathlib.Path] = set()
        cmp_cfg_path = proj / "comparator.json"
        if cmp_cfg_path.is_file():
            try:
                cmp_cfg = json.loads(cmp_cfg_path.read_text(encoding="utf-8"))
                ch_mod = cmp_cfg.get("challenge_module")
                if isinstance(ch_mod, str) and ch_mod:
                    challenge_paths.add((proj / f"{ch_mod.replace('.', '/')}.lean").resolve())
            except Exception as exc:
                errors.append(f"Invalid comparator.json in {proj.relative_to(ROOT)}: {exc}")
        for lean_file in iter_lean_files(proj):
            lean_files_checked += 1
            raw_text = lean_file.read_text(encoding="utf-8")
            if lean_file.name != "lakefile.lean" and not palomar_audit.has_module_header(raw_text):
                errors.append(f"Missing Lean 4 `module` header in {lean_file.relative_to(ROOT)}")
            if palomar_audit.physical_lines(raw_text) > palomar_audit.MAX_LEAN_PHYSICAL_LINES:
                errors.append(f"Exceeds {palomar_audit.MAX_LEAN_PHYSICAL_LINES} lines: {lean_file.relative_to(ROOT)}")
            is_challenge = lean_file.resolve() in challenge_paths
            if is_challenge:
                challenge_files_checked += 1
            code = strip_lean_comments(raw_text)
            if not is_challenge:
                theorem_count += len(re.findall(r"^\s*theorem\s+", code, flags=re.M))
            token_rx = forbidden_challenge if is_challenge else forbidden_all
            for m in token_rx.finditer(code):
                line_start = code.rfind("\n", 0, m.start()) + 1
                line_end = code.find("\n", m.end())
                line = code[line_start : (len(code) if line_end == -1 else line_end)]
                errors.append(f"Forbidden token '{m.group(1)}' in {lean_file.relative_to(ROOT)}: {line.strip()}")
            for gm in guillemet_rx.finditer(code):
                if token_rx.search(gm.group(1)):
                    errors.append(f"Guillemet-escaped forbidden token '«{gm.group(1)}»' in {lean_file.relative_to(ROOT)}")
            for mm in module_escape_rx.finditer(code):
                errors.append(f"Module-encapsulation escape '{mm.group(0).strip()}' in {lean_file.relative_to(ROOT)}")
    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{len(lakefiles)} Lean 4.36.0 projects ({lean_files_checked} module files, {theorem_count} proved theorems, "
        f"{challenge_files_checked} Palomar Challenge surface, 0 forbidden tokens)",
    )


def gate_ci8_governance_ledgers() -> Tuple[bool, str]:
    """CI-8: Verify NEGATIVES.md ID uniqueness, CHANGELOG.md ordering, and CITATION.cff fields."""
    errors: List[str] = []

    # NEGATIVES.md unique table IDs
    neg_text = (ROOT / "NEGATIVES.md").read_text(encoding="utf-8")
    ids = re.findall(r"^\|\s*\*\*(NEG-[MEW]\d+)\*\*\s*\|", neg_text, flags=re.M)
    seen: Set[str] = set()
    for nid in ids:
        if nid in seen:
            errors.append(f"Duplicate NEGATIVE ID: {nid}")
        seen.add(nid)
    if len(ids) < 60:
        errors.append(f"Unexpectedly few NEGATIVE IDs parsed: {len(ids)}")

    # CHANGELOG.md structure
    ch_text = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8")
    if "## [Unreleased]" not in ch_text:
        errors.append("CHANGELOG.md missing ## [Unreleased]")
    vers = re.findall(r"^## \[(\d+\.\d+\.\d+)\] - (\d{4}-\d{2}-\d{2})$", ch_text, flags=re.M)
    if len(vers) != len({v for v, _ in vers}):
        errors.append("Duplicate release version in CHANGELOG.md")
    semver_tuples = [tuple(int(x) for x in v.split(".")) for v, _ in vers]
    if semver_tuples != sorted(semver_tuples, reverse=True):
        errors.append(f"CHANGELOG.md versions not strictly descending: {[v for v, _ in vers]}")

    # CITATION.cff required keys (umbrella software repository metadata, NEG-E13)
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    for key in ("cff-version:", "type:", "title:", "version:", "date-released:", "doi:"):
        if not re.search(rf"^{re.escape(key)}", cff, flags=re.M):
            errors.append(f"CITATION.cff missing {key}")
    if not re.search(r"^type:\s*software\b", cff, flags=re.M):
        errors.append("CITATION.cff must use 'type: software' for the Morpheus monorepo umbrella (NEG-E13)")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"NEGATIVES.md ({len(ids)} unique IDs), CHANGELOG.md ({len(vers)} ordered releases), CITATION.cff OK"


def gate_ci9_code_data_separation() -> Tuple[bool, str]:
    """CI-9: Verify zero data blobs live inside maintained Code Model directories (Rule 2)."""
    data_exts = {".json", ".csv", ".tsv", ".parquet", ".pkl", ".npy", ".npz"}
    build_config_allowlist = {"lake-manifest.json", "comparator.json"}
    code_roots = ("lean/", "formalization/", "rust/", "lattice/", "morpheus/", "swiftpp/", "ergentics/", "tests/")
    errors: List[str] = []
    scanned = 0
    for rel in git_tracked_files():
        is_maintained_code = rel.startswith(code_roots) or bool(
            re.match(r"^(papers|reconciliation)/.+/(code|cpp|formalization|lean|rust)/", rel)
        )
        if not is_maintained_code:
            continue
        scanned += 1
        p = pathlib.Path(rel)
        if p.name in build_config_allowlist:
            continue
        if p.suffix.lower() in data_exts:
            errors.append(f"Data blob inside Code Model directory: {rel}")
    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{scanned} maintained Code Model files checked (0 stray data blobs)"


def gate_ci10_frozen_baselines() -> Tuple[bool, str]:
    """CI-10: Verify cryptographic SHA-256 locks and declarative three-tier baseline registry (Rule 5)."""
    errors: List[str] = []
    reg_path = ROOT / "data" / "baselines" / "baseline_registry.json"
    if not reg_path.is_file():
        return False, "Missing declarative baseline registry: data/baselines/baseline_registry.json"
    reg = json.loads(reg_path.read_text(encoding="utf-8"))
    tiers = reg.get("tiers", {})
    t0 = tiers.get("tier0_immutable_frozen", {})
    t1 = tiers.get("tier1_living_edition_locks", {})
    t2 = tiers.get("tier2_non_expanding_legacy_waivers", {})

    if t0.get("mutable", True) is not False:
        errors.append("Tier-0 immutable frozen baselines must declare mutable=false")
    if t2.get("non_expanding", False) is not True:
        errors.append("Tier-2 legacy waivers must declare non_expanding=true")

    reg_sha: Dict[str, str] = {}
    t0_entries = t0.get("entries", [])
    t1_entries = t1.get("entries", [])
    if len(t0_entries) < 10:
        errors.append(f"Tier-0 immutable baseline anchor count dropped below 10 ({len(t0_entries)})")
    for entry in t0_entries + t1_entries:
        rel = entry.get("path", "")
        h = entry.get("sha256", "")
        if not rel or len(h) != 64:
            errors.append(f"Malformed baseline_registry entry: {entry}")
            continue
        reg_sha[rel] = h

    if reg_sha != FROZEN_BASELINE_SHA256:
        missing = sorted(set(FROZEN_BASELINE_SHA256) - set(reg_sha))
        extra = sorted(set(reg_sha) - set(FROZEN_BASELINE_SHA256))
        diff_hash = sorted(k for k in set(reg_sha) & set(FROZEN_BASELINE_SHA256) if reg_sha[k] != FROZEN_BASELINE_SHA256[k])
        errors.append(f"baseline_registry.json out of sync with CI-10 (missing={missing}, extra={extra}, hash_diff={diff_hash})")

    t2_waivers = set(t2.get("editorial_waiver_paths", []))
    max_w = int(t2.get("max_editorial_waivers", 0))
    if len(t2_waivers) > max_w:
        errors.append(f"Tier-2 legacy editorial waivers expanded ({len(t2_waivers)} > {max_w})")
    if t2_waivers != LEGACY_EDITORIAL_WAIVERS:
        errors.append("Tier-2 baseline_registry.json editorial_waiver_paths out of sync with LEGACY_EDITORIAL_WAIVERS")

    for rel, expected in FROZEN_BASELINE_SHA256.items():
        p = ROOT / rel
        if not p.is_file():
            errors.append(f"Frozen anchor missing: {rel}")
            continue
        actual = sha256_file(p)
        if actual != expected:
            errors.append(f"Frozen anchor modified: {rel} ({actual[:12]} != {expected[:12]})")
    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{len(FROZEN_BASELINE_SHA256)}/{len(FROZEN_BASELINE_SHA256)} baseline anchors intact "
        f"(Tier-0={len(t0_entries)} immutable, Tier-1={len(t1_entries)} living locks, Tier-2={len(t2_waivers)}/{max_w} non-expanding waivers)",
    )


def gate_ci11_cross_paper_seam_parity() -> Tuple[bool, str]:
    """CI-11: Verify cross-paper mathematical invariants across Data Model JSONs and Lean axiom audits."""
    errors: List[str] = []
    checks = 0

    def load_json(rel: str) -> dict:
        p = ROOT / rel
        if not p.is_file():
            errors.append(f"Missing calibration JSON: {rel}")
            return {}
        return json.loads(p.read_text(encoding="utf-8"))

    p1 = load_json("data/calibrations/theorem_d_pincer_swiftpp.json")
    p2 = load_json("papers/triadic_wreath_nauru/data/triadic_nauru_calibration.json")
    p3 = load_json("papers/triadic_3adic_frontier/data/triadic_3adic_calibration.json")
    p4 = load_json("papers/arithmetic_frontiers_closure/data/arithmetic_frontiers_calibration.json")
    p5 = load_json("papers/realquad_x02116_deg8/data/realquad_x02116_deg8_calibration.json")
    p6 = load_json("papers/triadic_open_frontiers/data/triadic_open_frontiers_calibration.json")
    p7 = load_json("papers/even_primitive_octic_closure/data/even_primitive_octic_calibration.json")
    p14 = load_json("papers/euler_mascheroni_frontier/data/euler_mascheroni_calibration.json")
    p15 = load_json("papers/complete_deg8_nauru_closure/data/complete_deg8_calibration.json")
    d8 = load_json("reconciliation/deg8_imprimitive_solvable_closure/data/deg8_closure_calibration.json")
    w30 = load_json("papers/wp030_shape_propulsion/data/wp030_g4n_cycle1_calibration.json")
    w33 = load_json("papers/wp033_halo_tag_guidance/data/wp033_g4n_cycle1_calibration.json")
    w35 = load_json("papers/wp035_tuft_hagedorn_repair/data/wp035_g4n_cycle1_calibration.json")
    hs1 = load_json("papers/horizon_synthesis/piece1_propulsion_hardware/data/piece1_calibration.json")
    hs2 = load_json("papers/horizon_synthesis/piece2_smallbody_crtbp/data/piece2_calibration.json")
    hs3 = load_json("papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/data/piece3_calibration.json")
    p18 = load_json("papers/horizon_dynamics_meta_analysis/data/horizon_dynamics_meta_analysis_calibration.json")
    p19 = load_json("papers/cycle_domination_nikoghosyan/data/cycle_domination_calibration.json")
    p20 = load_json("papers/discrete_time_flatness/data/discrete_time_flatness_calibration.json")
    p21 = load_json("papers/spectral_graph_interlacing_tauceti/data/spectral_graph_interlacing_calibration.json")
    if errors:
        return False, "; ".join(errors[:5])

    # 1. Paper #01 <-> PC-III Poitou-Odlyzko (6, 16, 1, 2) margin & FENV bracket
    p1_margin = p1["three_pincer_results"]["deg6_u16_h1_margin"]
    w616 = p3["F8_poitou_odlyzko_audit"]["witness_6_16_1_2"]
    p3_gap = w616["gap"]
    p3_diff = w616["exp_LB_GL128"] - w616["UB_6_16"]
    if not (
        math.isclose(p1_margin, p3_gap, rel_tol=0.0, abs_tol=1e-12)
        and math.isclose(p3_diff, p3_gap, rel_tol=0.0, abs_tol=1e-12)
        and 0.013629809157 <= p1_margin <= 0.013629809162
    ):
        errors.append(f"Paper#01<->PC-III Poitou (6,16,1,2) mismatch: {p1_margin} vs {p3_gap}")
    checks += 1

    # 2. PC-II <-> PC-III shared arithmetic graph & Shimura invariants
    if p2["D3_nauru_weil"]["prime_cadences_even"] != p3["F1_rational_nauru_and_errata"]["nauru_pi_6_to_24"]:
        errors.append("PC-II<->PC-III Nauru pi_Y(6..24) cadence mismatch")
    checks += 1

    if not (p2["D5_lame_fricke_vogt"]["aut_order"] == p3["F1_rational_nauru_and_errata"]["aut_Y_order"] == 144):
        errors.append("PC-II<->PC-III |Aut(Y)| != 144")
    checks += 1

    p2_tplr = p2["D1_non_fusion"]["T_PLR"]
    p3_tplr = p3["F1_rational_nauru_and_errata"]["tplr_group"]
    if (p2_tplr["order"], p2_tplr["commutator_order"], p2_tplr["abelianization_order"]) != (
        p3_tplr["order"],
        p3_tplr["commutator_order"],
        p3_tplr["abelianization_order"],
    ) or p3_tplr["order"] != 144:
        errors.append("PC-II<->PC-III <T,P,L,R> invariant mismatch")
    checks += 1

    f2 = p3["F2_nauru_metric_gonality"]
    if not (p2["D4_tropical"]["gonality"] == f2["star_scramble_h"] == f2["star_scramble_e"] == 6):
        errors.append("PC-II<->PC-III Nauru gonality != 6")
    checks += 1

    d9 = p2["D9_dic6_3adic"]
    f5 = p3["F5_dic6_cayley_spectrum_gonality"]
    if not (
        d9["divisorial_gonality"] == f5["scramble_S4"]["hitting_number"] == f5["scramble_S4"]["egg_cut_number"] == 8
        and d9["aut_order"] == f5["aut_Z_order"] == 96
        and d9["connected_4reg_cayley"] == f5["connected_cayley_count"] == 18
        and d9["strict_ramanujan_4reg_cayley"] == f5["ramanujan_class_size"] == 12
        and d9["weak_ramanujan_4reg_cayley"] == f5["ramanujan_class_size"] + f5["boundary_class_size"] == 18
        and d9["involutions"] == f5["involution_count"] == 43
    ):
        errors.append("PC-II<->PC-III Dic_6 Cayley/gonality/involution mismatch")
    checks += 1

    d12 = p2["D12_3adic_shimura_manin"]
    f7 = p3["F7_genus25_borel_census"]
    p2_curves = {(c["D"], c["N"], c["e2"], c["e3"]) for c in d12["all_19_results"]}
    p3_curves = {(c["D"], c["N"], c["e2"], c["e3"]) for c in f7["curves"]}
    if not (
        d12["total_genus25_pairs"] == f7["total_curves"] == 19
        and d12["torsion_free_pairs"] == f7["torsion_free_count"] == 9
        and d12["survivors"] == f7["pc2_thm73_manin_T3_survivors"] == 0
        and p2_curves == p3_curves
    ):
        errors.append("PC-II<->PC-III genus-25 Borel census mismatch")
    checks += 1

    # 3. PC-III schema 1.1.0 R1/P1 cross-language SplitMix64 digest seam
    p3_r1 = p3.get("R1_runtime_guards_and_fault_injection", {})
    p3_p1 = p3.get("P1_keyed_prng_rct_and_seam_replay", {})
    if not (
        p3.get("schema_version") == "1.1.0"
        and p3_r1.get("pass") is True
        and p3_r1.get("faults_injected") == 6
        and p3_r1.get("faults_rejected") == 6
        and p3_r1.get("laplacian_rank_Y") == 23
        and p3_r1.get("laplacian_rank_Z") == 23
        and p3_p1.get("pass") is True
        and p3_p1.get("order_invariant_replay") is True
        and p3_p1.get("xor_order_invariant_digest") == "0x8aee1bed32dffe97"
        and p3_p1.get("rct_splitmix64_digest") == "0x76597d8f13155b2c"
    ):
        errors.append("PC-III schema 1.1.0 R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 4. PC-IV <-> Paper #01 / PC-II / PC-III arithmetic closure & SplitMix64 seams
    p4_a1 = p4.get("A1_cubic_lame_noncongruence", {})
    p4_a2 = p4.get("A2_q33_level4_full_congruence", {})
    p4_a3 = p4.get("A3_real_quadratic_dic6_atlas", {})
    p4_a4 = p4.get("A4_genus25_brandt_b3_atlas", {})
    p4_a5 = p4.get("A5_degree8_poitou_odlyzko_closure", {})
    p4_r1 = p4.get("R1_runtime_guards_and_fault_injection", {})
    p4_p1 = p4.get("P1_keyed_prng_rct_and_seam_replay", {})
    p3_tf_dn = {(c["D"], c["N"]) for c in f7["curves"] if c["e2"] == 0 and c["e3"] == 0}
    p4_tf_dn = {(c["D"], c["N"]) for c in p4_a4.get("curves", [])}
    p3_d8 = p3["F8_poitou_odlyzko_audit"]["degree_8_gap"]
    if not (
        p4_a1.get("congruence_count") == 0
        and p4_a1.get("total_realizations") == 8
        and p4_a2.get("Q33_A", {}).get("congruence_realizations") == 4
        and p4_a2.get("Q33_B_twin", {}).get("congruence_realizations") == 4
        and p4_a3.get("congruence_realizations_total") == 8
        and p4_a3.get("total_realizations") == 128
    ):
        errors.append("PC-IV Frontiers 1-2 congruence atlas seam mismatch")
    checks += 1

    if not (
        p4_a4.get("total_torsion_free_curves") == 9
        and p4_a4.get("simple_curves") == 1
        and p4_a4.get("curves_realizing_Z") == 0
        and p4_tf_dn == p3_tf_dn
    ):
        errors.append("PC-IV<->PC-III 9/9 torsion-free genus-25 Borel Brandt curve set mismatch")
    checks += 1

    if not (
        math.isclose(p4_a5.get("UB_max_8_1", 0.0), p3_d8["UB_max_8_1"], rel_tol=0.0, abs_tol=1e-10)
        and math.isclose(p4_a5.get("baseline_c2_1_peak_exp_LB", 0.0), p3_d8["continuous_opt_exp_LB"], rel_tol=0.0, abs_tol=1e-10)
        and math.isclose(p4_a5.get("anti_facade_f_bad_pm1", 0.0), p3["F8_poitou_odlyzko_audit"]["anti_facade_f_bad_pm1"], rel_tol=0.0, abs_tol=1e-12)
    ):
        errors.append("PC-IV<->PC-III degree-8 (8,1,1,E) Poitou-Odlyzko seam mismatch")
    checks += 1

    if not (
        p4_r1.get("pass") is True
        and p4_r1.get("faults_rejected") == 6
        and p4_p1.get("pass") is True
        and p4_p1.get("order_invariant_replay") is True
        and p4_p1.get("xor_order_invariant_digest") == "0x37b4f6b8da592957"
        and p4_p1.get("rct_splitmix64_digest") == "0xb7fbf6c71c86c218"
    ):
        errors.append("PC-IV R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 5. PC-V <-> PC-IV Pillar V closure, X_0^21(16) anatomy, degree-8 Fejer-Riesz & SplitMix64 seams
    p5_a1 = p5.get("A1_realquad_atlas_and_c1", {})
    p5_a2 = p5.get("A2_q33_metabelian_all_level_closure", {})
    p5_a3 = p5.get("A3_w_anatomy_subgroups_snf_resonance", {})
    p5_a4 = p5.get("A4_w_involutions_dhar_and_scramble", {})
    p5_a5 = p5.get("A5_fejer_riesz_ladder_and_kills", {})
    p5_a6 = p5.get("A6_52field_subfield_sieve", {})
    p5_r1 = p5.get("R1_runtime_guards_and_fault_injection", {})
    p5_p1 = p5.get("P1_keyed_prng_rct_and_seam_replay", {})

    p4_q33_lvl4 = p4_a2.get("Q33_A", {}).get("ideal_ladder", [{}])[-1]
    p5_q33_lvl4 = p5_a2.get("direct_levels_B1", {}).get("4_v1sq_v2sq", {})
    p5_q33_lvl8_b1 = p5_a2.get("direct_levels_B1", {}).get("8_v1cu_v2cu", {})
    p5_q33_lvl8_b2 = p5_a2.get("direct_level_8_B2_twin", {})
    expected_ker1 = {"1": 4, "2": 4, "3": 4, "6": 4}
    if not (
        p5_a1.get("total_moduli_atlas_8_plus_1") == 9
        and p5_a1.get("congruence_totals", {}).get("atlas_8_locus_AB") == "8/128"
        and p5_a1.get("congruence_totals", {}).get("atlas_9_incl_C1") == "8/144"
        and p4_q33_lvl4.get("L_signed") == p5_q33_lvl4.get("L_signed") == 2304
        and p4_q33_lvl4.get("L_proj") == p5_q33_lvl4.get("L_proj") == 1152
        and p4_q33_lvl4.get("ker_1_dist") == p5_q33_lvl4.get("ker_1_dist") == expected_ker1
        and p5_q33_lvl8_b1.get("L_signed") == p5_q33_lvl8_b2.get("L_signed") == 147456
        and p5_q33_lvl8_b1.get("L_proj") == p5_q33_lvl8_b2.get("L_proj") == 73728
        and p5_q33_lvl8_b1.get("ker_1_dist") == p5_q33_lvl8_b2.get("ker_1_dist") == expected_ker1
    ):
        errors.append("PC-V<->PC-IV Frontier 5 atlas & Q(sqrt(33)) all-level closure seam mismatch")
    checks += 1

    x21_matches = [c for c in p4_a4.get("curves", []) if c.get("D") == 21 and c.get("N") == 16]
    x21 = x21_matches[0] if x21_matches else {}
    if not (
        x21.get("is_simple") is True
        and p5_a3.get("spectral_moments") == [2 * x21.get("tr_B2", -1), 2 * x21.get("tr_B4", -1), 9216]
        and math.isclose(p5_a3.get("lambda_nt", 0.0), x21.get("lambda_nt", -1.0), rel_tol=0.0, abs_tol=1e-12)
        and p5_a3.get("aut_order") == 768
        and p5_a3.get("regular_order24_total") == 88
        and p5_a3.get("dic6_regular_count") == 0
        and p5_a3.get("jacobian_order_kappa_W") == 587068342272
        and p5_a4.get("involutions_count") == 143
        and p5_a4.get("min_quotient_beta1") == 9
        and p5_a4.get("scramble_h") == 8
        and p5_a4.get("W3_axis_witnesses_count") == 3
    ):
        errors.append("PC-V<->PC-IV Frontier 6 X_0^21(16) W-graph anatomy & gonality seam mismatch")
    checks += 1

    p5_ladder = p5_a5.get("ladder", [])
    p5_kills = p5_a5.get("new_prime_kills", [])
    if not (
        len(p5_ladder) == 6
        and len(p5_kills) == 3
        and math.isclose(p5_a5.get("ub_max_deg8", 0.0), p4_a5.get("UB_max_8_1", -1.0), rel_tol=0.0, abs_tol=1e-10)
        and p5_a5.get("d_max_deg8") == int(p4_a5.get("surviving_free_core_dF_max_exact", 0)) == 890007374
        and math.isclose(p5_ladder[0].get("exp_lb", 0.0), p4_a5.get("baseline_c2_1_peak_exp_LB", -1.0), rel_tol=0.0, abs_tol=1e-10)
        and p5_ladder[0].get("min_dF_floor") == math.ceil(p4_a5.get("surviving_free_core_dF_min_exact", 0)) == 633496452
        and p5_ladder[4].get("min_dF_floor") == 642311541
        and p5_ladder[5].get("min_dF_floor") == 642364642
        and p5_kills[2].get("min_dF_floor") == 890168105 > p5_a5.get("d_max_deg8", 0)
    ):
        errors.append("PC-V<->PC-IV Frontier 7 degree-8 Fejer-Riesz ladder & prime-kill seam mismatch")
    checks += 1

    if not (
        p5_a6.get("total_fundamental_dK_le_172") == 52
        and p5_a6.get("partition") == {"two_inert": 18, "ore_and_window": 25, "forced_c11_dK44": 1, "survivors": 8}
        and p5_a6.get("total_valid_pairs_f4") == 515
        and p5_a6.get("total_valid_pairs_f5_g4n") == 512
        and p5_a6.get("f5_eliminated_shared_dF") == 642318336
        and p5_a6.get("survivors", {}).get("33", {}).get("N_min_f5") == 656
    ):
        errors.append("PC-V Frontier 7 52-field subfield sieve & f_5 trim seam mismatch")
    checks += 1

    if not (
        p5_r1.get("pass") is True
        and p5_r1.get("snf_unimodular_verified") is True
        and p5_r1.get("adversarial_faults_rejected") == "6/6"
        and p5_p1.get("pass") is True
        and p5_p1.get("xor_order_invariant_digest") == "0x000004f08846351e"
        and p5_p1.get("rct_splitmix64_digest") == "0x14c3b1428523005a"
    ):
        errors.append("PC-V R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6. PC-VI <-> PC-V open frontiers resolution (all-degree Dic6, f_0..f_8, 50/52 -> 140, 0 quartics, SplitMix64)
    p6_g = p6.get("gates", {})
    p6_a1 = p6_g.get("A1_all_degree_dic6_rigidity", {})
    p6_a2 = p6_g.get("A2_fejer_riesz_ladder", {})
    p6_a3 = p6_g.get("A3_52field_sieve", {})
    p6_a4 = p6_g.get("A4_imprimitive_zero_tower", {})
    p6_a5 = p6_g.get("A5_primitive_quartic_closure", {})
    p6_r1 = p6_g.get("R1_runtime_guards", {})
    p6_p1 = p6_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p6_a1.get("d2_count") == 56
        and p6_a1.get("d3_count") == 318
        and p6_a1.get("d3_valid_curves") == 0
        and p6_a1.get("d4_count") == 1620
        and p6_a1.get("d4_valid_curves") == 0
        and p6_a1.get("d5_survivors") == 0
        and p6_a1.get("d6_survivors") == 0
        and p6_a1.get("rational_moduli") == 5
        and p6_a1.get("real_quadratic_moduli") == p5_a1.get("total_moduli_atlas_8_plus_1") == 9
        and p6_a1.get("global_total_moduli") == 14
    ):
        errors.append("PC-VI<->PC-V all-degree Dic_6 rigidity seam mismatch")
    checks += 1

    p6_lad = p6_a2.get("ladder", {})
    if not (
        p6_a2.get("D_max_deg8") == p5_a5.get("d_max_deg8") == 890007374
        and p6_lad.get("f_0", {}).get("min_dF") == p5_ladder[0].get("min_dF_floor") == 633496452
        and p6_lad.get("f_4", {}).get("min_dF") == p5_ladder[4].get("min_dF_floor") == 642311541
        and p6_lad.get("f_8", {}).get("min_dF") == 642493229
        and p6_a2.get("c11_c37_f8_opt_min_dF") == 890427256 > 890007374
        and p6_a2.get("deg6_f4_uncond_min_dR") == 251360
        and p6_a2.get("deg6_f4_c2_1_min_dR") == 876558
        and p6_a2.get("deg6_f8_c2_2_min_dR") == 3300576
    ):
        errors.append("PC-VI<->PC-V Fejer-Riesz f_0..f_8 & deg-6 resolvent seam mismatch")
    checks += 1

    if not (
        p6_a3.get("v3_total_norms") == p5_a6.get("total_valid_pairs_f4") == 515
        and p6_a3.get("v4_total_norms") == 231
        and p6_a3.get("v5_total_norms") == 140
        and p6_a3.get("dK17_v5_final") == 0
        and p6_a3.get("ramified_2_survivors", {}).get("8", {}).get("v5_count") == 120
        and p6_a3.get("ramified_2_survivors", {}).get("12", {}).get("v5_count") == 20
        and p6_a3.get("ramified_2_survivors", {}).get("8", {}).get("v5_all_f_sgn_zero") is True
        and p6_a3.get("ramified_2_survivors", {}).get("12", {}).get("v5_all_f_sgn_zero") is True
    ):
        errors.append("PC-VI<->PC-V 50/52 real-quadratic subfield collapse (515->231->140) seam mismatch")
    checks += 1

    if not (
        p6_a4.get("imprimitive_towers_surviving") == 0
        and p6_a4.get("final_4_conductors_actual") == {"A": 8, "B": 4, "C": 6, "D": 4}
        and p6_a4.get("triple_compositum_dF") == 3288334336
        and p6_a5.get("hunter_prim_all") == 1061
        and p6_a5.get("hunter_sf_le_14916") == 534
        and p6_a5.get("distinct_prim_quartics_dL_le_14916") == 27
        and p6_a5.get("distinct_with_c3_zero") == 13
        and p6_a5.get("distinct_with_allowed_t2") == [2777, 6224, 6809, 10889, 11324, 13676]
        and p6_a5.get("primitive_quartic_towers_surviving") == 0
        and p6_a5.get("total_quartic_subfields_surviving") == 0
    ):
        errors.append("PC-VI total zero-quartic-subfield closure seam mismatch")
    checks += 1

    if not (
        p6_r1.get("pass") is True
        and p6_r1.get("guards_passed") == 6
        and p6_p1.get("pass") is True
        and p6_p1.get("rct12_v4_hits") == 258
        and p6_p1.get("rct12_v6_hits") == 118
        and p6_p1.get("rct12_violations") == 0
        and p6_p1.get("rct13_q2_forbidden_hits") == 0
        and p6_p1.get("seam_xor_hex") == "0x0000000000000311"
        and p6_p1.get("seam_fnv1a64_hex") == "0xacbb97af335d941d"
    ):
        errors.append("PC-VI R1/P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6b. Deg8Closure <-> PC-VI 52/52 imprimitive & 8T25/8T36 solvable primitive closure seams
    d8_g = d8.get("gates", {})
    d8_b1 = d8_g.get("B1_local_eisenstein_split_inert", {})
    d8_b2 = d8_g.get("B2_fejer_riesz_deg7_and_pairs", {})
    d8_b3 = d8_g.get("B3_52of52_bucket1_and_bucket2", {})
    d8_b4 = d8_g.get("B4_52of52_bucket3_and_bucket4", {})
    d8_b5 = d8_g.get("B5_solvable_prim_8T25_8T36", {})
    d8_r1 = d8_g.get("R1_runtime_guards", {})
    d8_p1 = d8_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        d8.get("all_gates_passed") is True
        and d8_b1.get("cases_per_ring") == 32768
        and d8_b1.get("rings", {}).get("Z2_sqrt2", {}).get("4") == {"f0_INERT": 16384}
        and d8_b1.get("rings", {}).get("Z2_sqrt2", {}).get("8") == {"f0_INERT": 2048, "f2": 2048}
        and d8_b1.get("rings", {}).get("Z2_sqrt3", {}).get("4") == {"f0_INERT": 16384}
        and d8_b1.get("rings", {}).get("Z2_sqrt3", {}).get("8") == {"f0_INERT": 2048, "f2": 2048}
        and d8_b1.get("v8_excluded_from_v4") is True
    ):
        errors.append("Deg8Closure local ramified-2 Eisenstein split/inert seam mismatch")
    checks += 1

    if not (
        d8_b2.get("deg7_f4_min_dM") == 6018727
        and d8_b2.get("deg8_f8_base_min_dF") == p6_a2.get("ladder", {}).get("f_8", {}).get("min_dF") == 642493229
        and d8_b2.get("deg6_f4_uncond_min_dR") == p6_a2.get("deg6_f4_uncond_min_dR") == 251360
        and d8_b2.get("deg6_f4_c2_1_min_dR") == p6_a2.get("deg6_f4_c2_1_min_dR") == 876558
        and d8_b2.get("forbidden_deg8_pair_count") == 17
    ):
        errors.append("Deg8Closure<->PC-VI Fejer-Riesz deg-6/7/8 floor seam mismatch")
    checks += 1

    if not (
        d8_b3.get("pc6_input_norms") == p6_a3.get("v5_total_norms") == 140
        and d8_b3.get("bucket1_split_inert_killed", {}).get("total") == 52
        and d8_b3.get("bucket2_unit_surjection_killed", {}).get("total") == 54
        and d8_b3.get("v2_eq_8_remaining") == 0
        and d8_b4.get("bucket3_v6_killed") == 30
        and d8_b4.get("bucket4_final4_killed") == 4
        and d8_b4.get("total_norms_eliminated") == 140
        and d8_b4.get("total_norms_surviving") == 0
        and d8_b4.get("real_quadratic_subfields_closed") == 52
        and d8_b4.get("imprimitive_degree8_fields_surviving") == 0
    ):
        errors.append("Deg8Closure<->PC-VI 52/52 real-quadratic closure (140->88->34->0) seam mismatch")
    checks += 1

    if not (
        d8_b5.get("8T25_AGL1_8", {}).get("closed") is True
        and d8_b5.get("8T36_AGammaL1_8", {}).get("closed") is True
        and d8_b5.get("8T36_AGammaL1_8", {}).get("unramified_7_nmid_h_killed") == 22
        and d8_b5.get("total_transitive_groups_eliminated") == 45
        and d8_b5.get("remaining_nonsolvable_primitive_groups") == ["PSL_2(7)", "PGL_2(7)", "AGL_3(2)", "A_8", "S_8"]
    ):
        errors.append("Deg8Closure 8T25/8T36 solvable primitive 45/50 closure seam mismatch")
    checks += 1

    if not (
        d8_r1.get("pass") is True
        and d8_r1.get("guards_passed") == 6
        and d8_r1.get("F52_h3_positive_control_Q_sqrt2_sqrt229", {}).get("f3_cokernel_dim") == 1
        and d8_p1.get("pass") is True
        and d8_p1.get("rct14_v4_hits") == 245
        and d8_p1.get("rct14_v8_f0_hits") == 30
        and d8_p1.get("rct14_violations") == 0
        and d8_p1.get("seam_xor_hex") == "0x00000003ffffbed6"
        and d8_p1.get("seam_fnv1a64_hex") == "0xdb8c99539baea164"
    ):
        errors.append("Deg8Closure R1/P1 positive-control & SplitMix64 seam contract failed")
    checks += 1

    # 6c. PC-VII <-> Deg8Closure / PC-VI even-primitive octic closure, record floors & SplitMix64 seams
    p7_g = p7.get("gates", {})
    p7_e1 = p7_g.get("E1_local_census_and_pass10", {})
    p7_e2 = p7_g.get("E2_agl3_structure", {})
    p7_e3 = p7_g.get("E3_agl3_waterfall", {})
    p7_e4 = p7_g.get("E4_a8_waterfall", {})
    p7_e5 = p7_g.get("E5_pairs_triples_and_record_floors", {})
    p7_e6 = p7_g.get("E6_g13_grh_and_addendum_b", {})
    p7_e7 = p7_g.get("E7_portfolio_meta", {})
    p7_r1 = p7_g.get("R1_adversarial_swe_sweep_20", {})
    p7_p1 = p7_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p7.get("all_gates_passed") is True
        and p7_e1.get("total_squares") == 115
        and p7_e1.get("ore_valid_squares") == 85
        and p7_e1.get("thm1_v2m1_killed") == 22
        and p7_e1.get("pass10_k4_unr_disc") == 229
        and p7_e1.get("pass10_local_cancellation_mod8") == 1
        and p7_e1.get("ore_x8_2x_2_odd_part") == 7565065
    ):
        errors.append("PC-VII local 85-square census & Pass #10 NEG-M41 seam mismatch")
    checks += 1

    if not (
        p7_e2.get("agl3_order") == 1344
        and p7_e2.get("affine_planes_v4") == 14
        and p7_e2.get("tame3_pairs") == 672
        and p7_e2.get("c01_ramified_patterns") == 10
        and p7_e2.get("complementarity_all_hold") is True
        and p7_e3.get("killed") == 72
        and p7_e3.get("survivors_count") == 13
        and p7_e3.get("poitou_15_passed") == 15
        and p7_e3.get("neg_m44_dual_barrier_verified") is True
    ):
        errors.append("PC-VII AGL_3(2) structure, 72/85 waterfall, & NEG-M44 barrier seam mismatch")
    checks += 1

    if not (
        p7_e4.get("total_killed") == 36
        and p7_e4.get("survivors_count") == 49
        and p7_e4.get("new_36th_kill_m") == 29735
        and p7_e4.get("strict_nesting_13_subset_49_subset_85") is True
        and p7_e5.get("record_floor_general") == 883130516
        and p7_e5.get("record_floor_a8") == 883133187
        and p7_e5.get("record_floor_agl3") == 883136904
        and p7_e5.get("pure_poitou_pairs") == 16
        and p7_e5.get("pure_poitou_triples") == 53
        and p7_e5.get("triple_11_41_103_killed") is True
    ):
        errors.append("PC-VII A_8 36/85 closure (m=29735) & world-record Zero-GRH floor seam mismatch")
    checks += 1

    if not (
        p7_e6.get("addendum_b_consensus_fnv") == "0x4d9d11e73f0943f9"
        and p7_e6.get("quarantined_grh_above_dmax") is True
        and p7_e7.get("canonical_papers_total") == 13
        and p7_e7.get("degree8_groups_closed") == 47
        and p7_e7.get("total_logged_negatives") == 86
        and p7_e7.get("paper01_hexagon_id") == "hexagon:2611.01373v1"
        and p7_r1.get("guards_passed") == 20
        and p7_r1.get("misses") == 0
    ):
        errors.append("PC-VII portfolio synthesis, Addendum B FNV, & 20/20 SWE-sweep seam mismatch")
    checks += 1

    if not (
        p7_p1.get("pass") is True
        and p7_p1.get("order_invariant_replay") is True
        and p7_p1.get("violations") == 0
        and p7_p1.get("seam_xor_hex") == "0x0a442c9181a7757d"
        and p7_p1.get("seam_fnv1a64_hex") == "0x70c5948db4506d68"
    ):
        errors.append("PC-VII P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6d. Paper #14 (Euler-Mascheroni Frontier) 5000d Bessel, Theorem EM2b, outward CF, 120 CA, & SplitMix64 seams
    p14_g = p14.get("gates", {})
    p14_g1 = p14_g.get("G1_5000d_bessel_and_companions", {})
    p14_g2 = p14_g.get("G2_diophantine_obstructions_and_sondow", {})
    p14_g3 = p14_g.get("G3_cf_frontier_and_gauss_kuzmin", {})
    p14_g4 = p14_g.get("G4_robin_ca_mertens_stieltjes", {})
    p14_r1 = p14_g.get("R1_falsification_and_runtime_guards", {})
    p14_p1 = p14_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p14.get("all_gates_passed") is True
        and p14_g1.get("certified_digits") == 5000
        and p14_g1.get("n2950_terms") == 12766
        and p14_g1.get("n2980_terms") == 12854
        and p14_g1.get("n2950_vs_n2980_exact_5000d_match") is True
        and p14_g1.get("gamma_5000d_sha256") == "9cf1449cf587ee3bfeb585b42f14303f94efc970175261176138da1b066c8cbb"
    ):
        errors.append("Paper #14 G1 5000d Bessel algorithmic-diversity seam mismatch")
    checks += 1

    if not (
        p14_g2.get("aptekarev_steps") == 150
        and p14_g2.get("aptekarev_exact_divs") == 149
        and p14_g2.get("aptekarev_p5") == 10062642
        and p14_g2.get("aptekarev_q5") == 17254920
        and p14_g2.get("aptekarev_q150_fnv1a64") == "0x355f74ac4fc90539"
        and p14_g2.get("gompertz_q150_fnv1a64") == "0x7c14f80c851b7ca8"
        and p14_g2.get("theorem_em2b_all_positive_and_palindromic") is True
        and len(p14_g2.get("sondow_n1_to_16", [])) == 16
    ):
        errors.append("Paper #14 G2 150-step Aptekarev/Gompertz & Sondow Theorem EM2b seam mismatch")
    checks += 1

    if not (
        p14_g3.get("gamma", {}).get("terms") == 4924
        and p14_g3.get("gamma", {}).get("outward_floor_exp") == 2507
        and p14_g3.get("e_gamma", {}).get("outward_floor_exp") == 2509
        and p14_g3.get("e_neg_gamma", {}).get("outward_floor_exp") == 2509
        and p14_g3.get("delta", {}).get("outward_floor_exp") == 2508
        and p14_g3.get("ein1", {}).get("outward_floor_exp") == 2509
        and p14_g3.get("k19_p") == 367504267
        and p14_g3.get("k19_q") == 636684500
    ):
        errors.append("Paper #14 G3 outward CF frontier (>10^2507..10^2509) seam mismatch")
    checks += 1

    if not (
        p14_g4.get("robin_exceptions_le_5040_count") == 26
        and p14_g4.get("robin_post_5040_champion_n") == 10080
        and p14_g4.get("robin_post_5040_champion_sigma") == 39312
        and p14_g4.get("ca_count") == 120
        and p14_g4.get("ca_n120_digits") == 221
        and p14_g4.get("ca_n120_log10", 0.0) > 220.0
        and len(p14_g4.get("stieltjes_50d", {})) == 7
        and p14_r1.get("pass") is True
        and p14_r1.get("guards_passed") == 12
        and p14_r1.get("misses") == 0
    ):
        errors.append("Paper #14 G4 Robin/120-CA/Stieltjes & R1 12/12 guard seam mismatch")
    checks += 1

    if not (
        p14_p1.get("pass") is True
        and p14_p1.get("order_invariant_replay") is True
        and p14_p1.get("seed_hex") == "0xe01e296020260014"
        and p14_p1.get("rct18_trials") == 512
        and p14_p1.get("rct18_violations") == 0
        and p14_p1.get("rct19_replicates") == 256
        and p14_p1.get("seam_xor_hex") == "0x772de0f7f4fc8dfd"
        and p14_p1.get("seam_fnv1a64_hex") == "0xf82890ca5e4adff2"
    ):
        errors.append("Paper #14 P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 6e. Paper #15 (PC-VIII: Complete 50/50 Degree-8 Closure) <-> PC-VII / Deg8Closure / PC-VI seams
    p15_g = p15.get("gates", {})
    p15_g1 = p15_g.get("G1_e6_e7_ceilings_luts_and_m13_rigidity", {})
    p15_g2 = p15_g.get("G2_track1_deg7_and_wp095_round2", {})
    p15_g3 = p15_g.get("G3_track2_deg8_round2_and_controls", {})
    p15_g4 = p15_g.get("G4_preserved_negatives_m51_m52_and_portfolio", {})
    p15_r1 = p15_g.get("R1_mechanical_falsifiers_12", {})
    p15_p1 = p15_g.get("P1_keyed_rcts_and_seams", {})

    if not (
        p15.get("all_gates_passed") is True
        and p15_g1.get("deg7_slices") == 73
        and p15_g1.get("deg8_slices") == 62
        and p15_g1.get("lut_counts") == {
            "d8_p2": 89,
            "d8_p3": 1668,
            "d7_p2": 18,
            "d7_p3": 432,
            "d7_p5": 17505,
            "d7_p7": 170625,
        }
        and p15_g1.get("m13_primes_count", 0) + p15_g1.get("m13_semiprimes_count", 0) == p7_e3.get("survivors_count") == 13
        and p15_g1.get("euler_primes_verified") == 303
    ):
        errors.append("Paper #15 (PC-VIII) <-> PC-VII G1 E6/E7 ceilings, LUTs & M_13 seam mismatch")
    checks += 1

    if not (
        p15_g2.get("deg7_hits_verified") == 6
        and p15_g2.get("f29737_exact_dF") == 43330169281
        and p15_g2.get("f29737_round2_index") == 1
        and p15_g2.get("wp095_hits_verified") == 9
        and p15_g2.get("wp095_min_dF") == 56547121408
    ):
        errors.append("Paper #15 (PC-VIII) G2 Track-1 deg-7 & WP 095 Round-2 seam mismatch")
    checks += 1

    if not (
        p15_g3.get("ctrl_2q17_index") == 268435456
        and p15_g3.get("ctrl_2q17_dF") == 410338673
        and p15_g3.get("live_d8_s0_sweep", {}).get("tr") == 0
        and p15_g3.get("live_d8_s0_sweep", {}).get("uncert") == 0
        and len(p15_g3.get("track2_hits", [])) == 13
        and p15_g3.get("track2_min_dF") == 14165877872
        and p15_g3.get("sq115_even_imprimitive") == 3
        and p15_g3.get("sq115_reducible_factored") == 1
    ):
        errors.append("Paper #15 (PC-VIII) G3 Track-2 deg-8 Round-2 & 2*Q(z17)+ control seam mismatch")
    checks += 1

    if not (
        p15_g4.get("neg_m51_ghosts_blocked") == 3
        and p15_g4.get("neg_m52_fp", {}).get("exact") == 6
        and p15_g4.get("neg_m52_fp", {}).get("wrapped_i128") == 8
        and p15_g4.get("neg_m52_fp", {}).get("checked_i128") == -1
        and p15_g4.get("neg_m52_fr", {}).get("exact") == 8
        and p15_g4.get("neg_m52_fr", {}).get("wrapped_i128") == 6
        and p15_g4.get("neg_m52_fr", {}).get("checked_i128") == -1
        and p15_g4.get("degree8_groups_closed") == 50
        and p15_g4.get("degree8_groups_total") == 50
        and p15_g4.get("canonical_papers_total") == 15
        and p15_g4.get("canonical_ams_latex_papers") == 12
        and len(CANONICAL_PAPERS) == 18
        and p15_g4.get("total_logged_negatives") == 95
        and p15_r1.get("pass") is True
        and p15_r1.get("guards_passed") == 12
        and p15_r1.get("misses") == 0
    ):
        errors.append("Paper #15 (PC-VIII) G4 NEG-M51/M52, 50/50 closure & R1 12/12 guard seam mismatch")
    checks += 1

    if not (
        p15_p1.get("pass") is True
        and p15_p1.get("order_invariant_replay") is True
        and p15_p1.get("seed_hex") == "0x8750c10520260015"
        and p15_p1.get("rct20_trials") == 512
        and p15_p1.get("rct20_violations") == 0
        and p15_p1.get("anchor_count") == 18
        and p15_p1.get("seam_xor_hex") == "0x7ab693534b346761"
        and p15_p1.get("seam_fnv1a64_hex") == "0x216cd4e20628575a"
    ):
        errors.append("Paper #15 (PC-VIII) P1 cross-language SplitMix64 seam contract failed")
    checks += 1

    # 7. WP 030-035 <-> Horizon Synthesis headline invariant seams
    wp_hs_pairs = [
        (
            "Thm G1 (WP030<->HS1)",
            w30["checks"]["D3_equilateral_hopf_and_T_shape_divergence"]["t_ratio_q0p95"],
            hs1["results"]["D2"]["g1_ke_q95"],
        ),
        (
            "Thm G3 point-mass L2 ref (WP033<->HS2)",
            w33["checks"]["D1_k11_c149_and_theorem_g3"]["didymos_y_exact_resonance_L_m"],
            hs2["results"]["D4"]["didymos_L_y_star_point_mass_l2_ref_m"],
        ),
        (
            "NEG-W22 (WP035<->HS3)",
            w35["results"]["D1_trackA_spectral_zeta_eq65_and_neg_w22"]["metrics"]["neg_w22_s3_true_ratio"],
            hs3["results"]["D4"]["S3_true_ratio"],
        ),
        (
            "Thm G6 (WP035<->HS3)",
            w35["results"]["D4_theorem_g6_hagedorn_equivalence_breaking"]["metrics"]["hagedorn_regimes"][
                "chandrasekaran_clock"
            ]["canonical_gamma_rms_disp"],
            hs3["results"]["D5_P1"]["theorem_g6_exact"]["chandrasekaran_257_90"]["gamma_sigma_over_mean"],
        ),
    ]
    for label, a_val, b_val in wp_hs_pairs:
        if not math.isclose(a_val, b_val, rel_tol=0.0, abs_tol=1e-12):
            errors.append(f"{label} mismatch: {a_val} vs {b_val}")
        checks += 1

    # 7b. Horizon Synthesis Piece I (v1.7.7) NEG-W31..NEG-E23, Corollary 6.2, Gate D5 differential controls & 3-plane SplitMix64 seam contract
    hs1_d1 = hs1.get("results", {}).get("D1", {})
    hs1_d4 = hs1.get("results", {}).get("D4", {})
    hs1_d5 = hs1.get("results", {}).get("D5", {})
    hs1_p1 = hs1.get("results", {}).get("P1", {})
    if not (
        hs1.get("schema_version") == "1.2.0"
        and hs1_d1.get("neg_w31_3d_repaired_max_err", 1.0) < 1e-14
        and 0.0 < hs1_d1.get("neg_w32_3d_maccullagh_relerr", 1.0) < 1e-3
        and hs1_d1.get("maccullagh_correspondence_max_c4", 17.0) <= 16.0
        and 0.181082 <= hs1_d4.get("corollary_6_2_e_g4_min", 0.0) <= 0.181084
        and hs1_d4.get("corollary_6_2_universal_all_orbit_floor", 0.0) > 9.3215
        and hs1_d5.get("forest_ruth_kepler_q0", {}).get("status") == "AGREES"
        and hs1_d5.get("forest_ruth_kepler_q0", {}).get("max_dE", 1.0) < 1e-9
        and hs1_d5.get("fp32_1024_triads_cancellation", {}).get("factored_status") == "FIXED"
        and hs1_d5.get("fp32_1024_triads_cancellation", {}).get("naive_wipeout_count", 0) >= 300
        and hs1_d5.get("fp32_1024_triads_cancellation", {}).get("max_factored_f32_relerr", 1.0) < 1e-5
        and hs1_d5.get("forest_ruth_vs_rk4_r1_splitting", {}).get("status") == "DISAGREES_AND_CLASSIFIED"
        and hs1_d5.get("forest_ruth_vs_rk4_r1_splitting", {}).get("degradation_factor", 0.0) > 1000.0
        and 3.7 <= hs1_d5.get("theorem_4_2_empirical_scaling", {}).get("max_dR_scaling_ratio_L1_over_L2", 0.0) <= 4.3
        and hs1_p1.get("final_digest") == "0x1156b7558c78243a"
        and hs1_p1.get("order_invariant_replay") is True
        and hs1_p1.get("seam_xor_hex") == "0x9d460e1367514351"
        and hs1_p1.get("seam_fnv1a64_hex") == "0x47b7cea848629049"
    ):
        errors.append("HS-I (v1.7.7) NEG-W31..E23 / Corollary 6.2 / Gate D5 / 3-plane SplitMix64 seam contract failed")
    checks += 1

    # 7c. Horizon Synthesis Piece II (v1.13.4) NEG-W33/NEG-E34 Kaula Bennu, L2 eq, converged Wu flyby & TAG RK4 ODE seam
    hs2_d1 = hs2.get("results", {}).get("D1", {})
    hs2_d4 = hs2.get("results", {}).get("D4", {})
    hs2_r1 = hs2.get("results", {}).get("R1", {})
    hs2_p1 = hs2.get("results", {}).get("P1", {})
    if not (
        hs2.get("schema_version") == "1.3.0"
        and math.isclose(hs2_d1.get("net_equatorial_coeff", 0.0), 0.030846338222789888, rel_tol=0.0, abs_tol=1e-12)
        and 1001.65 <= hs2_d1.get("srp_crossover_radius_full_m", 0.0) <= 1001.68
        and 39.068 <= hs2_d4.get("didymos_L_y_star_m", 0.0) <= 39.071
        and 103.74 <= hs2_d4.get("didymos_y_star_altitude_m", 0.0) <= 103.76
        and hs2_d4.get("max_eq_force_res", 1.0) < 1e-13
        and hs2_r1.get("elevated_safe_wu_max_dcj", 1.0) < 2e-5
        and 330.10 <= hs2_r1.get("elevated_safe_wu_alt_km", 0.0) <= 330.15
        and 11.40 <= hs2_r1.get("elevated_safe_wu_dv_l2_mps", 0.0) <= 11.46
        and hs2_r1.get("elevated_safe_wu_cj", 9.0) < hs2_r1.get("c_l2", 0.0) < hs2_r1.get("c_l1", 0.0)
        and 11.513 <= hs2_p1.get("sink_600_cm", 0.0) <= 11.516
        and 7.035 <= hs2_p1.get("sink_1190_cm", 0.0) <= 7.038
        and hs2_p1.get("rk4_ode_err_m", 1.0) < 1e-11
        and hs2_p1.get("mc200_safe_count") == 200
        and hs2_p1.get("mc200_digest") == "0xaa33ca849e87e22b"
    ):
        errors.append("HS-II (v1.13.4) NEG-W33/NEG-E34 Kaula Bennu / extended-body L2 / converged Wu flyby / TAG RK4 seam failed")
    checks += 1

    # 7d. Horizon Synthesis Piece III (v1.11.1) dilog residual, S3 remainder, Sen/Hagedorn alpha & RCT seam
    hs3_d1 = hs3.get("results", {}).get("D1", {})
    hs3_d3 = hs3.get("results", {}).get("D3", {})
    hs3_d4 = hs3.get("results", {}).get("D4", {})
    hs3_rct = hs3.get("results", {}).get("D5_P1", {}).get("rct_1600_alpha_257_90", {})
    if not (
        hs3.get("schema_version") == "1.0.0"
        and hs3_d1.get("k12_re_dilog_residual", 1.0) < 1e-14
        and hs3_d3.get("wp034_fixed_sb_mixed") == "106/45"
        and hs3_d3.get("wp035_alpha") == "257/90"
        and math.isclose(
            hs3_d4.get("S3_dropped_ratio_printed", 0.0) - hs3_d4.get("S3_true_ratio", 0.0),
            1.0,
            rel_tol=0.0,
            abs_tol=1e-12,
        )
        and hs3_d4.get("beltrami_k4_chirality_split") == [4, 4]
        and hs3_rct.get("trials") == 1600
        and hs3_rct.get("digest") == "0x79a0e86265d534e9"
    ):
        errors.append("HS-III (v1.11.1) dilog / S3 remainder / alpha=257/90 / Beltrami / RCT seam failed")
    checks += 1

    # 7e. Paper #18 cross-domain meta-analysis cohort, Five-Pillar frontiers, Cochran Q / Pairwise REML / PM & HS-II TAG seam
    p18_lean = p18.get("lean4_verification", {})
    p18_ml = p18.get("mathlib4_palomar_3kernel", {})
    p18_fp = p18.get("five_pillar_frontiers", {})
    p18_mc = p18.get("meta_analysis_cohort", {})
    p18_seam = p18.get("cross_plane_seam", {})
    p18_seam5 = p18.get("cross_plane_seam_five_pillars", {})
    p18_depths = p18_mc.get("bennu_tag_depths_cm_500_600_700_1190", [])
    if not (
        p18_lean.get("theorems_proved") == 23
        and p18_lean.get("audited_entrypoint_theorems") == 30
        and p18_lean.get("classical_choice") == 0
        and p18_lean.get("sorry_ax") == 0
        and p18_ml.get("theorems_proved") == 17
        and p18_ml.get("sorry_ax") == 0
        and p18_mc.get("k_studies") == 18
        and p18_mc.get("total_weight_W") == 267
        and p18_mc.get("q_pairwise_shifted_2p30_exact_rational_err") == 0.0
        and 1.0e-8 < p18_mc.get("q_pairwise_shifted_2p30_f64_rel_err", 0.0) < 2.0e-8
        and 3.07 < p18_mc.get("tau_sq_pairwise_reml", 0.0) < 3.08
        and 3.07 < p18_mc.get("tau_sq_paule_mandel", 0.0) < 3.08
        and p18_mc.get("reml_frobenius_fisher_info", 0.0) > 0.85
        and p18_mc.get("retrospective_discrepancies_cataloged") == 24
        and len(p18_depths) == 4
        and math.isclose(p18_depths[1], round(hs2_p1.get("sink_600_cm", 0.0), 4), rel_tol=0.0, abs_tol=1e-4)
        and p18_seam.get("trials") == 1600
        and p18_seam.get("xor_digest") == "0xa72ccd32947d1178"
        and p18_seam.get("fnv1a64_digest") == "0x604d725ffe0a046d"
        and 3.28612 < p18_fp.get("p1_true_classical_bryuno_phi", 0.0) < 3.28614
        and 0.13784 < p18_fp.get("p2_s3_coexact_sobolev_c", 0.0) < 0.13785
        and p18_fp.get("p5_bimodal_bnb_suboptimal_basin_pruned") is True
        and -17.576 < p18_fp.get("p5_bimodal_bnb_global_lb", 0.0) < -17.574
        and -17.571 < p18_fp.get("p5_bimodal_bnb_global_ub", 0.0) < -17.570
        and p18_fp.get("mph_l4_sealed_theorems") == 30
        and p18_seam5.get("trials") == 1024
        and p18_seam5.get("violations") == 0
        and p18_seam5.get("xor_digest") == "0x6dfa2f6b8f0f3b84"
        and p18_seam5.get("fnv1a64_digest") == "0x6a97314617b79dd1"
    ):
        errors.append("Paper #18 meta-analysis / Five-Pillar / Cochran Q / Pairwise REML / HS-II TAG / SplitMix64 seam failed")
    checks += 1

    # 7f. Paper #19 (v1.14.0) Cycle Domination, Kelmans Potential, 5-plane seam & 4-axis sharpness witnesses
    p19_fp = p19.get("formal_planes", {})
    p19_l1 = p19_fp.get("pure_lean4_zero_mathlib", {})
    p19_l2 = p19_fp.get("mathlib4_palomar_3kernel", {})
    p19_bank = p19.get("rct_correspondence_bank", {})
    p19_w = p19.get("sharpness_witnesses", {})
    if not (
        p19.get("seam_p19") == "0x9281c8cc5c5ce989"
        and p19.get("upstream_merge_commit") == "1109232f8451"
        and p19_l1.get("theorems") == 13
        and p19_l1.get("classical_choice_count") == 0
        and p19_l1.get("sorry_count") == 0
        and p19_l2.get("theorems") == 8
        and p19_l2.get("sorry_count") == 0
        and p19_bank.get("random_graphs") == 128
        and p19_bank.get("thm1_instances") == 150
        and p19_bank.get("thm2_instances") == 102
        and p19_bank.get("woodall_lining_instances") == 3134
        and p19_bank.get("kelmans_shifts") == 121
        and p19_bank.get("violations") == 0
        and p19_w.get("twoK4", {}).get("n") == 7
        and p19_w.get("twoK4", {}).get("kappa") == 1
        and p19_w.get("kelmans_fin6", {}).get("delta_tau") == 4
    ):
        errors.append("Paper #19 (v1.14.0) cycle-domination / Kelmans / 5-plane SEAM_P19 seam failed")
    checks += 1

    # 7g. Paper #20 (v1.15.0) Discrete-Time Nonlinear Forward-Flatness, 128-plant LTI bank & SEAM_P20
    if not (
        p20.get("seam_p20") == "0x66b6f489d9ee080c"
        and p20.get("seed") == "0x5032305f464c4154"
        and p20.get("lti_bank") == 128
        and p20.get("brunovsky_flat") == 64
        and p20.get("random_flat") == 60
        and p20.get("random_nonflat") == 4
        and p20.get("max_kbar") == 6
        and p20.get("nonlinear_witnesses") == 6
        and p20.get("traps_caught") == 8
        and p20.get("violations") == 0
    ):
        errors.append("Paper #20 (v1.15.0) discrete-time flatness / 128-plant / SEAM_P20 seam failed")
    checks += 1

    # 7h. Paper #21 (v1.16.0) Spectral Graph Localization, Interlacing Families, Tree Walks & SEAM_P21
    if not (
        p21.get("seam_xor_hex") == "0x15790d9c3efe1583"
        and p21.get("seam_fnv_hex") == "0x770fb8728c02d9a0"
        and p21.get("seed_hex") == "0x5032315f53504543"
        and p21.get("bank_a_matrices") == 64
        and p21.get("bank_a_strict_bk") == 48
        and p21.get("bank_a_strict_kg") == 64
        and p21.get("bank_a_violations") == 0
        and p21.get("bank_b_rank_one_mixtures") == 32
        and p21.get("bank_c_regular_graphs") == 32
        and p21.get("traps_caught") == 8
        and p21.get("tree_walks_d3_0_to_6") == [1, 0, 3, 0, 15, 0, 87]
        and p21.get("k4_walks_0_to_6") == [1, 0, 3, 6, 21, 60, 183]
        and p21.get("petersen_walks_0_to_6") == [1, 0, 3, 0, 15, 12, 99]
        and p21.get("mobius_kantor_walks_0_to_6") == [1, 0, 3, 0, 15, 0, 105]
    ):
        errors.append("Paper #21 (v1.16.0) spectral localization / interlacing / tree-walk / SEAM_P21 seam failed")
    checks += 1

    # 8. Lean 4.36.0 #print axioms coverage guard across all Lean projects (core + Mathlib4 companions)
    lakefiles = find_files_pruned(ROOT, "lakefile.toml")
    ax_total = 0
    for lf in lakefiles:
        proj = lf.parent
        c = 0
        for lean_file in iter_lean_files(proj):
            code = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
            c += len(re.findall(r"^\s*#print\s+axioms\b", code, flags=re.M))
        if c < 7:
            errors.append(f"Lean project {proj.relative_to(ROOT)} has only {c} #print axioms audits")
        ax_total += c
    if ax_total < 700:
        errors.append(f"Expected >= 700 total #print axioms audits across 28 Lean projects, found {ax_total}")
    checks += 1

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{checks} cross-paper seams verified (Paper#01<->PC-II..PC-VIII<->Deg8Closure, Paper#14, WP030-035<->HS-I..III<->P18, {ax_total} Lean #print axioms)"


def gate_ci12_universal_lexicon() -> Tuple[bool, str]:
    """CI-12: Verify Morpheus three-tier Universal Lexicon, LEXICON.md parity, & traps."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import lexicon_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    ok, summary, _ = lexicon_audit.run_self_test(check_md_file=True)
    return ok, summary


def gate_ci13_workflow_release_sync() -> Tuple[bool, str]:
    """CI-13: Verify GitHub Actions SHA pinning, least-privilege permissions, Lean/Rust CI coverage, release-assets.yml & zenodo-paper-dois.yml parity."""
    errors: List[str] = []
    wf_dir = ROOT / ".github" / "workflows"
    workflows = sorted(wf_dir.glob("*.yml"))
    if len(workflows) < 4:
        return False, f"Expected >= 4 workflows in .github/workflows, found {len(workflows)}"

    sha_uses_rx = re.compile(r"^\s*-?\s*uses:\s*([^\s#]+)(.*)$")
    pin_rx = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*@[0-9a-f]{40}$")
    dep_action_rx = re.compile(r"#\s*v([1-4])(?:\.|$|\s)")
    uses_checked = 0
    for wf in workflows:
        text = wf.read_text(encoding="utf-8")
        if not re.search(r"^permissions:", text, flags=re.M):
            errors.append(f"{wf.name}: missing top-level permissions declaration")
        for lineno, line in enumerate(text.splitlines(), 1):
            m = sha_uses_rx.match(line)
            if m:
                uses_checked += 1
                ref, comment = m.group(1), m.group(2)
                if not pin_rx.match(ref):
                    errors.append(f"{wf.name}:{lineno}: unpinned GitHub Action '{ref}' (must pin 40-hex commit SHA)")
                if ref.startswith(("actions/checkout@", "actions/cache@", "actions/upload-artifact@")) and dep_action_rx.search(comment):
                    errors.append(f"{wf.name}:{lineno}: deprecated GitHub Action major version '{ref} {comment.strip()}' (treated as CVE)")

    # 1. release-assets.yml parity against CANONICAL_PAPERS (both Bash and Python arrays!)
    rel_text = (wf_dir / "release-assets.yml").read_text(encoding="utf-8")
    for label, tex_rel, _bib_rel, tar_rel in CANONICAL_PAPERS:
        pdf_rel = tex_rel[:-4] + ".pdf"
        if rel_text.count(f'"{pdf_rel}"') < 2:
            errors.append(f"release-assets.yml missing PDF '{pdf_rel}' in Bash/Python arrays ({label})")
        if rel_text.count(f'"{tar_rel}"') < 2:
            errors.append(f"release-assets.yml missing tarball '{tar_rel}' in Bash/Python arrays ({label})")

    # 1b. Hexagon ZIP builder & checksum wiring in release-assets.yml and continuous-testing.yml (NEG-E12)
    if "python3 -W error tests/build_hexagon_bundles.py --out-dir release-assets --verify" not in rel_text:
        errors.append("release-assets.yml missing Hexagon ZIP builder invocation (with -W error)")
    if "sha256sum *.pdf *.tar.gz *.zip > SHA256SUMS.txt" not in rel_text:
        errors.append("release-assets.yml missing *.zip in SHA256SUMS.txt command")
    if rel_text.count("release-assets/*.zip") < 2:
        errors.append("release-assets.yml missing release-assets/*.zip upload in draft/create modes")

    # 1c. Per-paper Zenodo Preprint DOI workflow parity against data/zenodo/paper_dois.json (NEG-E13)
    zen_wf = wf_dir / "zenodo-paper-dois.yml"
    zen_reg = ROOT / "data" / "zenodo" / "paper_dois.json"
    if not zen_wf.is_file():
        errors.append("Missing .github/workflows/zenodo-paper-dois.yml")
    elif not zen_reg.is_file():
        errors.append("Missing data/zenodo/paper_dois.json")
    else:
        zen_text = zen_wf.read_text(encoding="utf-8")
        if "python3 -W error tests/zenodo_paper_publisher.py --self-test" not in zen_text:
            errors.append("zenodo-paper-dois.yml missing zenodo_paper_publisher.py --self-test (with -W error)")
        reg_obj = json.loads(zen_reg.read_text(encoding="utf-8"))
        reg_papers = reg_obj.get("papers", [])
        if len(reg_papers) != len(CANONICAL_PAPERS):
            errors.append(f"data/zenodo/paper_dois.json has {len(reg_papers)} papers != {len(CANONICAL_PAPERS)} CANONICAL_PAPERS")
        for entry in reg_papers:
            slug = entry.get("slug", "")
            if not re.search(rf"^\s*-\s+{re.escape(slug)}\s*$", zen_text, flags=re.M):
                errors.append(f"zenodo-paper-dois.yml missing workflow_dispatch option '{slug}'")

    # 2. Every Lean lakefile.toml project is wired into continuous-testing.yml PROJECTS=(...) or mathlib-formalization
    ct_text = (wf_dir / "continuous-testing.yml").read_text(encoding="utf-8")
    if "python3 -W error tests/build_hexagon_bundles.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing Hexagon ZIP --self-test (with -W error)")
    if "python3 -W error tests/zenodo_paper_publisher.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing Zenodo per-paper publisher --self-test (with -W error)")
    if "python3 -W error tests/formalization_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing formalization_audit.py --self-test (with -W error)")
    if "python3 -W error tests/palomar_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing palomar_audit.py --self-test (with -W error)")
    if "python3 -W error tests/palomar_audit.py --self-test --run-comparator" not in ct_text:
        errors.append("continuous-testing.yml missing live palomar_audit.py --run-comparator check (with -W error)")
    if "python3 -W error tests/correspondence_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing correspondence_audit.py --self-test (with -W error)")
    if "tests/correspondence_cpp/correspondence_fenv.cpp" not in ct_text:
        errors.append("continuous-testing.yml missing freestanding C++20 correspondence_fenv.cpp check")
    if "javac --release 21 -Xlint:all -Werror" not in ct_text or "CorrespondenceVerify.java" not in ct_text:
        errors.append("continuous-testing.yml missing Pure Java 21 / Apache Maven CorrespondenceVerify.java check")
    if "python3 -W error tests/unsafe_audit.py --self-test" not in ct_text:
        errors.append("continuous-testing.yml missing unsafe_audit.py --self-test (with -W error)")
    if "tests/safety_cpp/safety_oracle.cpp" not in ct_text:
        errors.append("continuous-testing.yml missing freestanding C++20 safety_oracle.cpp check")
    if "lattice/Cargo.toml" not in ct_text:
        errors.append("continuous-testing.yml missing Apache-2.0 lattice/Cargo.toml check")
    if "morpheus/Cargo.toml" not in ct_text or "--check-dir morpheus/proofs" not in ct_text:
        errors.append("continuous-testing.yml missing Apache-2.0 morpheus/Cargo.toml & --check-dir morpheus/proofs check")
    if 'RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"' not in ct_text:
        errors.append('continuous-testing.yml missing raised RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" lock')
    if "-fsanitize=address,undefined -fno-sanitize-recover=all" not in ct_text:
        errors.append("continuous-testing.yml missing C++20 ASan+UBSan (-fsanitize=address,undefined -fno-sanitize-recover=all) lock")
    if "--audit-elf" not in ct_text:
        errors.append("continuous-testing.yml missing lattice --audit-elf ELF64 PIE/NX/Full-RELRO lock")
    lakefiles = find_files_pruned(ROOT, "lakefile.toml")
    for lf in lakefiles:
        proj_rel = lf.parent.relative_to(ROOT).as_posix()
        if proj_rel == "formalization" or (lf.parent / "comparator.json").is_file():
            if "mathlib-formalization:" not in ct_text or (
                f"cd {proj_rel}" not in ct_text and f"pkg: {proj_rel}" not in ct_text
            ):
                errors.append(
                    f"continuous-testing.yml missing mathlib-formalization build for '{proj_rel}'"
                )
        elif f'"{proj_rel}:' not in ct_text:
            errors.append(f"continuous-testing.yml missing Lean project '{proj_rel}'")

    # 3. Every Rust Cargo.toml crate is matched by the manifest glob in continuous-testing.yml
    cargos = [p.relative_to(ROOT).as_posix() for p in find_files_pruned(ROOT, "Cargo.toml")]
    m_glob = re.search(r"for manifest in ([^;]+);", ct_text)
    if not m_glob:
        errors.append("continuous-testing.yml missing Rust manifest glob loop")
    else:
        globs = m_glob.group(1).split()
        matched: Set[str] = set()
        for g in globs:
            for p in ROOT.glob(g):
                if p.is_file():
                    matched.add(p.relative_to(ROOT).as_posix())
        for c in cargos:
            if c not in matched:
                errors.append(f"continuous-testing.yml Rust glob misses crate '{c}'")

    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{len(workflows)} workflows ({uses_checked} SHA-pinned actions), {len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} release-asset & Zenodo DOI triplets (PDF+arXiv+Hexagon), "
        f"{len(lakefiles)} Lean projects & {len(cargos)} Rust crates synchronized",
    )


def gate_ci14_end_to_end_formalization() -> Tuple[bool, str]:
    """CI-14: End-to-end statement-to-proof formalization ledger, NEG-W29 guard, DAG, F7 correspondence & Palomar audit."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import formalization_audit  # type: ignore[import-not-found]
        import palomar_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    ok_f, msg_f = formalization_audit.run_self_test(check_md_file=True, live_lean=False)
    if not ok_f:
        return False, msg_f
    ok_p, msg_p = palomar_audit.run_self_test()
    if not ok_p:
        return False, f"Palomar audit failed: {msg_p}"
    return True, f"{msg_f} | {msg_p}"


def gate_ci15_correspondence_principle() -> Tuple[bool, str]:
    """CI-15: End-to-end Core Thesis correspondence engine (K1-K8, CP1-CP6, Lean 4 symbols, & bit-exact seam)."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import correspondence_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    return correspondence_audit.run_self_test(check_md_file=True)


def gate_ci16_forbid_unsafe_code() -> Tuple[bool, str]:
    """CI-16: Six-language Forbid-Unsafe-Code audit (Rust, Lean 4, Python, C++20, Swift 6.4, Java 21, CI locks & 7/7 traps)."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import unsafe_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    return unsafe_audit.run_self_test(check_md_file=True)


def main() -> int:
    gates = [
        ("CI-1", "Data Model MANIFEST.sha256", gate_ci1_manifests),
        ("CI-2", "PROVENANCE.md SHA-256 inventory", gate_ci2_provenance),
        ("CI-3", "arXiv bundles 0/0 headers & parity", gate_ci3_arxiv_bundles),
        ("CI-4", "PNG/PDF metadata privacy", gate_ci4_binary_privacy),
        ("CI-5", "LaTeX/BibTeX cross-references", gate_ci5_latex_bibtex),
        ("CI-6", "Markdown relative link integrity", gate_ci6_markdown_links),
        ("CI-7", "Lean 4.36.0 static trust boundary", gate_ci7_lean_static_trust),
        ("CI-8", "Governance ledgers consistency", gate_ci8_governance_ledgers),
        ("CI-9", "Code-vs-Data Model separation", gate_ci9_code_data_separation),
        ("CI-10", "Frozen baseline SHA-256 locks", gate_ci10_frozen_baselines),
        ("CI-11", "Cross-paper mathematical seam parity", gate_ci11_cross_paper_seam_parity),
        ("CI-12", "Universal Lexicon & readability alignment", gate_ci12_universal_lexicon),
        ("CI-13", "Workflow & release-asset synchronization", gate_ci13_workflow_release_sync),
        ("CI-14", "End-to-end formalization ledger & DAG", gate_ci14_end_to_end_formalization),
        ("CI-15", "End-to-end Correspondence Principle & error bounds", gate_ci15_correspondence_principle),
        ("CI-16", "Six-language Forbid-Unsafe-Code enforcement", gate_ci16_forbid_unsafe_code),
    ]
    passed = 0
    print(f"Running Morpheus {len(gates)}-gate repository-wide content-integrity audit...")
    for gid, title, fn in gates:
        ok, detail = fn()
        tag = "PASS" if ok else "FAIL"
        print(f"  [{tag}] {gid} ({title}): {detail}")
        if ok:
            passed += 1
    print(f"Summary: {passed}/{len(gates)} content-integrity gates PASS.")
    return 0 if passed == len(gates) else 1


if __name__ == "__main__":
    sys.exit(main())
