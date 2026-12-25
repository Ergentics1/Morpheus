# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Lane 3 (formal): Lean 4 static trust boundary, end-to-end formalization/Palomar DAG, and six-language Forbid-Unsafe-Code enforcement."""

from __future__ import annotations

import json
import pathlib
import re
import sys
from typing import Callable, List, Set, Tuple

from .common import (
    ROOT,
    find_files_pruned,
    iter_lean_files,
    strip_lean_comments,
)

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


def gate_ci16_forbid_unsafe_code() -> Tuple[bool, str]:
    """CI-16: Six-language Forbid-Unsafe-Code audit (Rust, Lean 4, Python, C++20, Swift 6.4, Java 21, CI locks & 7/7 traps)."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import unsafe_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    return unsafe_audit.run_self_test(check_md_file=True)


LANE_NAME = "formal"
LANE_GATES: List[Tuple[str, str, Callable[[], Tuple[bool, str]]]] = [
    ("CI-7", "Lean 4.36.0 static trust boundary", gate_ci7_lean_static_trust),
    ("CI-14", "End-to-end formalization ledger & DAG", gate_ci14_end_to_end_formalization),
    ("CI-16", "Six-language Forbid-Unsafe-Code enforcement", gate_ci16_forbid_unsafe_code),
]
