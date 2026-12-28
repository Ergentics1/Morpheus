# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Shared constants and zero-dependency helpers for Morpheus multi-lane integrity gates."""

from __future__ import annotations

import hashlib
import os
import pathlib
import subprocess
from typing import Dict, List, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent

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
        "Paper #19 (Cycle Domination, Kelmans Potential, and Extremal Bounds)",
        "papers/cycle_domination_nikoghosyan/paper/cycle_domination_nikoghosyan.tex",
        "papers/cycle_domination_nikoghosyan/paper/references.bib",
        "papers/cycle_domination_nikoghosyan/arxiv/cycle-domination-nikoghosyan-arxiv.tar.gz",
    ),
    (
        "Paper #20 (Intersection-First Primal-Dual Flatness and Rank-Barrier Geometry)",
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
    (
        "Paper #22 (Yang-Mills Correspondence, Dimensional Scaling, and Multi-Scale Lattice Verification)",
        "papers/yang_mills_correspondence/paper/yang_mills_correspondence.tex",
        "papers/yang_mills_correspondence/paper/references.bib",
        "papers/yang_mills_correspondence/arxiv/yang-mills-correspondence-arxiv.tar.gz",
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

