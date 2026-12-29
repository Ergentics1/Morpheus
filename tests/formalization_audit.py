#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Morpheus End-to-End Formalization Auditor & Ledger Emitter.

Zero external dependencies (Python 3.12+ standard library only). Enforces an
end-to-end machine-verified bridge between canonical AMS LaTeX statements,
zero-Mathlib Lean 4.36.0 kernel oracles, Mathlib4 v4.36.0 companion proofs,
multi-plane calibration JSONs, and cross-paper proof dependency DAGs.

Gates (F1-F7):
  F1  100% canonical LaTeX statement coverage & calibration JSON key existence
  F2  Zero-Mathlib + Mathlib4 symbol existence, 100% theorem mapping & #print axioms
  F3  NEG-W29 anti-facade symbolic-vs-ground tier guard
  F4  Proof Dependency DAG acyclicity, live upstream .tex label resolution & MD parity
  F5  6/6 adversarial negative-control traps (orphan TeX, phantom Lean, NEG-W29, cycle, sorryAx, correspondence)
  F6  Keyed SplitMix64 order-invariant ledger digest
  F7  Core Thesis Correspondence Principle contract on every formalized statement (older theory, dimensionless regime, quantifiable error bound & kernel linkage)

Optional Live Kernel Mode (--live-lean):
  Invokes `lake env lean --stdin` against compiled `.olean` environments and uses
  Lean's own `Lean.collectAxioms` + `Lean.Meta` APIs to verify every mapped declaration's
  actual kernel existence, exact axiom footprint (0 sorryAx, 0 Lean.ofReduceBool,
  0 Lean.ofReduceNat), and 8/8 anti-vacuity & purity checks per Palomar package.

Usage:
    python3 tests/formalization_audit.py --self-test
    python3 tests/formalization_audit.py --self-test --live-lean
    python3 tests/formalization_audit.py --emit-md
"""

from __future__ import annotations

import argparse
import concurrent.futures
import copy
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
from collections import deque
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEDGER_PATH = ROOT / "data" / "formalization" / "statement_ledger.json"
CORR_LEDGER_PATH = ROOT / "data" / "correspondence" / "correspondence_ledger.json"
MD_PATH = ROOT / "FORMALIZATION_LEDGER.md"

SEED_FORMAL = 0x4D4F525048464F52  # "MORPHFOR"
STANDARD_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}
CHOICE_FREE_AXIOMS: Set[str] = {"propext", "Quot.sound"}
FORBIDDEN_AXIOMS: Set[str] = {"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"}
PURE_LEAN_CHOICE_FREE_SUITES: Tuple[Tuple[str, str], ...] = (
    ("papers/horizon_synthesis/piece2_smallbody_crtbp/lean", "HS2SmallBodyCRTBP"),
    ("papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/lean", "HS3NullConeHagedorn"),
    ("papers/horizon_dynamics_meta_analysis/lean", "HorizonMetaAnalysis"),
)

UPSTREAM_TEX_MAP: Dict[str, str] = {
    "Paper#01": "paper/prime-cadences.tex",
    "HS-I": "papers/horizon_synthesis/piece1_propulsion_hardware/paper/piece1_propulsion_hardware.tex",
    "HS-II": "papers/horizon_synthesis/piece2_smallbody_crtbp/paper/piece2_smallbody_crtbp.tex",
    "HS-III": "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/paper/piece3_nullcone_tuft_hagedorn.tex",
    "PC-II": "papers/triadic_wreath_nauru/paper/triadic_wreath_nauru.tex",
    "PC-III": "papers/triadic_3adic_frontier/paper/triadic_3adic_frontier.tex",
    "PC-IV": "papers/arithmetic_frontiers_closure/paper/arithmetic_frontiers_closure.tex",
    "PC-V": "papers/realquad_x02116_deg8/paper/realquad_x02116_deg8.tex",
    "PC-VI": "papers/triadic_open_frontiers/paper/triadic_open_frontiers.tex",
    "PC-VII": "papers/even_primitive_octic_closure/paper/even_primitive_octic_closure.tex",
    "Paper#14": "papers/euler_mascheroni_frontier/paper/euler_mascheroni_frontier.tex",
    "PC-VIII": "papers/complete_deg8_nauru_closure/paper/complete_deg8_nauru_closure.tex",
}

ENV_RX = re.compile(
    r"\\begin\{(theorem|proposition|lemma|corollary)\}(\[[^\]]*\])?(?:\s*\\label\{([^}]+)\})?",
    re.S,
)


def _lake_bin() -> str:
    cand = pathlib.Path.home() / ".elan" / "bin" / "lake"
    return str(cand) if cand.is_file() else "lake"


def strip_lean_comments(src: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and `"..."` / `r#+"..."#+` string contents while preserving newlines."""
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


def splitmix64_step(state: int) -> Tuple[int, int]:
    state = (state + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    z = (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF
    return state, z


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def extract_tex_statements(tex_path: pathlib.Path) -> List[Tuple[str, str]]:
    """Return ordered [(env, label)] for every theorem/prop/lemma/corollary in tex_path."""
    src = tex_path.read_text(encoding="utf-8")
    out: List[Tuple[str, str]] = []
    for m in ENV_RX.finditer(src):
        env, lbl = m.group(1), m.group(3)
        if not lbl:
            chunk = src[m.end() : m.end() + 250]
            lm = re.search(r"\\label\{([^}]+)\}", chunk)
            lbl = lm.group(1) if lm else ""
        out.append((env, lbl))
    return out


def resolve_dotted_key(obj: Any, dotted: str) -> bool:
    cur = obj
    for part in dotted.split("."):
        if isinstance(cur, dict) and part in cur:
            cur = cur[part]
        else:
            return False
    return True


def _iter_lean_files(proj_dir: pathlib.Path) -> List[pathlib.Path]:
    out: List[pathlib.Path] = []
    for dirpath, dirnames, filenames in os.walk(proj_dir):
        dirnames[:] = sorted(d for d in dirnames if d != ".lake")
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                out.append(pathlib.Path(dirpath) / fn)
    return out


def parse_lean_project(proj_dir: pathlib.Path) -> Tuple[Dict[str, Dict[str, Any]], Set[str], List[str]]:
    """Parse Lean declarations, #print axioms targets, and forbidden tokens in proj_dir."""
    decls: Dict[str, Dict[str, Any]] = {}
    printed: Set[str] = set()
    forbidden_hits: List[str] = []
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
    challenge_paths: Set[pathlib.Path] = set()
    cmp_cfg_path = proj_dir / "comparator.json"
    if cmp_cfg_path.is_file():
        try:
            cmp_cfg = json.loads(cmp_cfg_path.read_text(encoding="utf-8"))
            ch_mod = cmp_cfg.get("challenge_module")
            if isinstance(ch_mod, str) and ch_mod:
                challenge_paths.add((proj_dir / f"{ch_mod.replace('.', '/')}.lean").resolve())
        except Exception as exc:
            forbidden_hits.append(f"{cmp_cfg_path.relative_to(ROOT).as_posix()}: invalid JSON ({exc})")

    for lean_file in _iter_lean_files(proj_dir):
        code = strip_lean_comments(lean_file.read_text(encoding="utf-8"))
        rel = lean_file.relative_to(ROOT).as_posix()
        is_challenge = lean_file.resolve() in challenge_paths
        token_rx = forbidden_challenge if is_challenge else forbidden_all

        for m in token_rx.finditer(code):
            forbidden_hits.append(f"{rel}: forbidden token '{m.group(1)}'")
        for gm in guillemet_rx.finditer(code):
            if token_rx.search(gm.group(1)):
                forbidden_hits.append(f"{rel}: guillemet-escaped forbidden token '«{gm.group(1)}»'")
        for mm in module_escape_rx.finditer(code):
            forbidden_hits.append(f"{rel}: module-encapsulation escape '{mm.group(0).strip()}'")

        if is_challenge:
            continue

        for pm in re.finditer(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)", code, flags=re.M):
            printed.add(pm.group(1))

        # Track active namespace stack in a lightweight line-wise scan.
        ns_stack: List[str] = []
        lines = code.splitlines()
        idx = 0
        while idx < len(lines):
            line = lines[idx]
            m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                idx += 1
                continue
            m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", line)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
                idx += 1
                continue

            m_thm = re.match(r"^\s*(?:private\s+)?(theorem|lemma)\s+([A-Za-z0-9_']+)", line)
            if m_thm:
                is_private = line.lstrip().startswith("private ")
                kind, short_name = m_thm.group(1), m_thm.group(2)
                full_name = ".".join(ns_stack + [short_name]) if ns_stack else short_name
                # Gather header + body up to next top-level decl or blank section break
                block_lines = [line]
                j = idx + 1
                while j < len(lines):
                    nxt = lines[j]
                    if re.match(
                        r"^\s*(?:private\s+)?(?:theorem|lemma|def|noncomputable\s+def|structure|inductive|namespace|end\b|#print)\b",
                        nxt,
                    ):
                        break
                    block_lines.append(nxt)
                    j += 1
                block = "\n".join(block_lines)
                header = block.split(":=", 1)[0] if ":=" in block else block
                body = block.split(":=", 1)[1] if ":=" in block else ""
                # Detect symbolic binders in header (typed params `(x : ...)`, `{n : ...}`, or `∀`)
                after_name = header.split(short_name, 1)[1] if short_name in header else header
                before_colon = after_name.split(":", 1)[0]
                has_binders = bool(
                    re.search(r"[\(\{\[]\s*[A-Za-z0-9_ ]+:", after_name)
                    or "∀" in after_name
                    or re.search(r"\bforall\b", after_name)
                )
                is_bare_decide = bool(re.fullmatch(r"\s*by\s+decide\s*", body))
                decls[full_name] = {
                    "file": rel,
                    "kind": kind,
                    "private": is_private,
                    "has_binders": has_binders,
                    "is_bare_decide": is_bare_decide,
                }
                idx = j
                continue
            idx += 1

    return decls, printed, forbidden_hits


def gate_f1_tex_coverage(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    errors: List[str] = []
    papers = ledger.get("papers", [])
    if not papers:
        return False, "No papers registered in statement_ledger.json"

    total_stmts = 0
    total_keys = 0
    for paper in papers:
        slug = paper["slug"]
        tex_path = ROOT / paper["tex_path"]
        if not tex_path.is_file():
            errors.append(f"{slug}: missing tex_path {paper['tex_path']}")
            continue
        tex_stmts = extract_tex_statements(tex_path)
        led_stmts = paper.get("statements", [])
        led_pairs = [(s["env"], s["tex_label"]) for s in led_stmts]
        if tex_stmts != led_pairs:
            tex_set, led_set = set(tex_stmts), set(led_pairs)
            missing = sorted(tex_set - led_set)
            extra = sorted(led_set - tex_set)
            errors.append(
                f"{slug}: TeX/ledger statement mismatch (tex={len(tex_stmts)}, ledger={len(led_pairs)}, missing={missing}, extra={extra})"
            )
        total_stmts += len(led_stmts)

        cal_path = ROOT / paper["calibration_json"]
        if not cal_path.is_file():
            errors.append(f"{slug}: missing calibration_json {paper['calibration_json']}")
        else:
            cal_obj = json.loads(cal_path.read_text(encoding="utf-8"))
            for s in led_stmts:
                for key in s.get("compute_planes", {}).get("calibration_keys", []):
                    total_keys += 1
                    if not resolve_dotted_key(cal_obj, key):
                        errors.append(f"{slug}/{s['id']}: missing calibration key '{key}'")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{len(papers)} paper(s), {total_stmts}/{total_stmts} TeX statements 100% mapped, {total_keys} calibration keys verified"


def gate_f2_lean_symbols(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    errors: List[str] = []
    total_core = 0
    total_mathlib = 0
    for paper in ledger.get("papers", []):
        slug = paper["slug"]
        core_proj = ROOT / paper["zero_mathlib_lean_project"]
        math_proj = ROOT / paper["mathlib_lean_project"]
        math_mod = paper.get("mathlib_module", "")

        core_decls, core_printed, core_forb = parse_lean_project(core_proj)
        math_decls, math_printed, math_forb = parse_lean_project(math_proj)
        errors.extend(core_forb)
        errors.extend(math_forb)

        seen_core: Set[str] = set()
        seen_math: Set[str] = set()
        for s in paper.get("statements", []):
            for item in s.get("zero_mathlib_lean", []):
                d = item["decl"]
                seen_core.add(d)
                if d not in core_decls:
                    errors.append(f"{slug}/{s['id']}: missing zero-Mathlib decl '{d}'")
                if d not in core_printed:
                    errors.append(f"{slug}/{s['id']}: zero-Mathlib decl '{d}' not in #print axioms")
            for item in s.get("mathlib_lean", []):
                d = item["decl"]
                seen_math.add(d)
                if d not in math_decls:
                    errors.append(f"{slug}/{s['id']}: missing Mathlib decl '{d}'")
                if d not in math_printed:
                    errors.append(f"{slug}/{s['id']}: Mathlib decl '{d}' not in #print axioms")

        # Require 100% of public zero-Mathlib theorems in the paper's project to be mapped
        pub_core = {k for k, v in core_decls.items() if not v["private"]}
        unmapped_core = sorted(pub_core - seen_core)
        if unmapped_core:
            errors.append(f"{slug}: unmapped zero-Mathlib theorems {unmapped_core[:4]}")

        # Require 100% of public theorems inside the paper's dedicated Mathlib module to be mapped
        if math_mod:
            prefix = math_mod + "."
            pub_math = {k for k, v in math_decls.items() if not v["private"] and k.startswith(prefix)}
            unmapped_math = sorted(pub_math - seen_math)
            if unmapped_math:
                errors.append(f"{slug}: unmapped Mathlib theorems in {math_mod}: {unmapped_math[:4]}")

        total_core += len(seen_core)
        total_mathlib += len(seen_math)

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{total_core} zero-Mathlib + {total_mathlib} Mathlib4 theorems verified (100% mapped, 100% #print axioms, 0 forbidden tokens)"


def gate_f3_antifacade_tiers(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    """F3: NEG-W29 mechanical anti-facade guard on symbolic claims and tier assignments."""
    errors: List[str] = []
    valid_tiers = set(ledger.get("tiers", {}).keys())
    sym_checked = 0
    f1_count = 0

    for paper in ledger.get("papers", []):
        slug = paper["slug"]
        core_decls, _, _ = parse_lean_project(ROOT / paper["zero_mathlib_lean_project"])
        math_decls, _, _ = parse_lean_project(ROOT / paper["mathlib_lean_project"])

        for s in paper.get("statements", []):
            tier = s.get("tier", "")
            if tier not in valid_tiers:
                errors.append(f"{slug}/{s['id']}: invalid tier '{tier}'")
            if not s.get("proved_in_lean", "").strip():
                errors.append(f"{slug}/{s['id']}: empty proved_in_lean summary")
            if not s.get("bridge_boundary", "").strip():
                errors.append(f"{slug}/{s['id']}: empty bridge_boundary disclosure")

            has_sym_core = False
            for item in s.get("zero_mathlib_lean", []):
                if item.get("symbolic"):
                    sym_checked += 1
                    has_sym_core = True
                    meta = core_decls.get(item["decl"], {})
                    if not meta.get("has_binders") or meta.get("is_bare_decide"):
                        errors.append(
                            f"NEG-W29 trap: {slug}/{s['id']} marks ground/decide decl '{item['decl']}' as symbolic"
                        )

            has_sym_math = False
            for item in s.get("mathlib_lean", []):
                if item.get("symbolic"):
                    sym_checked += 1
                    has_sym_math = True
                    meta = math_decls.get(item["decl"], {})
                    if not meta.get("has_binders") or meta.get("is_bare_decide"):
                        errors.append(
                            f"NEG-W29 trap: {slug}/{s['id']} marks ground/decide Mathlib decl '{item['decl']}' as symbolic"
                        )

            if tier == "F1_symbolic_mathlib":
                f1_count += 1
                if not has_sym_math:
                    errors.append(f"NEG-W29 trap: {slug}/{s['id']} claims F1_symbolic_mathlib without symbolic Mathlib proof")
            elif tier == "F1_symbolic_core":
                f1_count += 1
                if not has_sym_core:
                    errors.append(f"NEG-W29 trap: {slug}/{s['id']} claims F1_symbolic_core without symbolic core proof")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{sym_checked} symbolic Lean theorems & {f1_count} Tier-F1 claims verified against NEG-W29 anti-facade guard"


def validate_kernel_axioms(decl: str, actual_axioms: Set[str], allowed_axioms: Set[str]) -> Optional[str]:
    bad = actual_axioms & FORBIDDEN_AXIOMS
    if bad:
        return f"{decl}: forbidden kernel axiom(s) {sorted(bad)}"
    non_std = actual_axioms - STANDARD_AXIOMS
    if non_std:
        return f"{decl}: non-standard axiom(s) {sorted(non_std)}"
    extra = actual_axioms - allowed_axioms
    if extra:
        return f"{decl}: axioms {sorted(extra)} exceed allowed {sorted(allowed_axioms)}"
    return None


def _normalize_pkg_rel(package: str) -> str:
    return package.strip().replace("\\", "/").rstrip("/")


def run_live_lean_kernel_audit(
    ledger: Dict[str, Any],
    package: Optional[str] = None,
    core_only: bool = False,
) -> Tuple[bool, str, Dict[str, List[str]]]:
    """Query compiled `.olean` environments directly via Lean 4 `Lean.collectAxioms`."""
    if package is not None and core_only:
        return False, "Cannot combine --package with --core-only in live Lean kernel audit", {}
    norm_pkg = _normalize_pkg_rel(package) if package is not None else None
    if norm_pkg is not None and norm_pkg not in PALOMAR_KERNEL_ANCHORS:
        return (
            False,
            f"Unknown Mathlib4 package '{norm_pkg}' for --live-lean --package "
            f"(expected one of {sorted(PALOMAR_KERNEL_ANCHORS)})",
            {},
        )

    errors: List[str] = []
    axiom_map: Dict[str, List[str]] = {}
    lake_exe = _lake_bin()

    def inspect_project(proj_dir: pathlib.Path, imports: Sequence[str], targets: List[Tuple[str, Set[str]]]) -> None:
        imp_lines = "\n".join(f"import {m}" for m in imports)
        decl_list = ", ".join(f"`{d}" for d, _ in targets)
        script = f"""{imp_lines}
import Lean

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let decls : List Name := [{decl_list}]
  for d in decls do
    if !env.contains d then
      IO.println s!"MISSING\\t{{d}}"
    else
      let axs ← collectAxioms d
      let s := String.intercalate "," (axs.toList.map (·.toString))
      IO.println s!"OK\\t{{d}}\\t{{s}}"
"""
        proc = subprocess.run(
            [lake_exe, "-d", str(proj_dir), "env", "lean", "--stdin"],
            input=script,
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            errors.append(
                f"Live Lean kernel inspector failed in {proj_dir.relative_to(ROOT)}: "
                f"{(proc.stderr or proc.stdout).strip()[:300]}"
            )
            return
        found: Dict[str, Set[str]] = {}
        for line in proc.stdout.splitlines():
            parts = line.split("\t")
            if len(parts) >= 2 and parts[0] == "MISSING":
                errors.append(f"Live kernel missing decl '{parts[1]}' in {proj_dir.relative_to(ROOT)}")
            elif len(parts) >= 3 and parts[0] == "OK":
                axs = {a for a in parts[2].split(",") if a}
                found[parts[1]] = axs
                axiom_map[parts[1]] = sorted(axs)
        for decl, allowed in targets:
            if decl not in found:
                errors.append(f"Live kernel omitted '{decl}' in {proj_dir.relative_to(ROOT)}")
                continue
            err = validate_kernel_axioms(decl, found[decl], allowed)
            if err:
                errors.append(err)

    for paper in ledger.get("papers", []):
        core_targets: List[Tuple[str, Set[str]]] = []
        core_mods: Set[str] = set()
        math_targets: List[Tuple[str, Set[str]]] = []
        math_mods: Set[str] = set()
        seen_c: Set[str] = set()
        seen_m: Set[str] = set()
        for s in paper.get("statements", []):
            for item in s.get("zero_mathlib_lean", []):
                core_mods.add(item["module"])
                if item["decl"] not in seen_c:
                    seen_c.add(item["decl"])
                    core_targets.append((item["decl"], set(item["allowed_axioms"])))
            for item in s.get("mathlib_lean", []):
                math_mods.add(item["module"])
                if item["decl"] not in seen_m:
                    seen_m.add(item["decl"])
                    math_targets.append((item["decl"], set(item["allowed_axioms"])))
        if core_targets and norm_pkg is None:
            inspect_project(ROOT / paper["zero_mathlib_lean_project"], sorted(core_mods), core_targets)
        math_proj_rel = _normalize_pkg_rel(paper["mathlib_lean_project"])
        if math_targets and not core_only and (norm_pkg is None or norm_pkg == math_proj_rel):
            inspect_project(ROOT / math_proj_rel, sorted(math_mods), math_targets)

    if norm_pkg is None:
        for proj_rel, root_mod in PURE_LEAN_CHOICE_FREE_SUITES:
            pdir = ROOT / proj_rel
            if not pdir.is_dir():
                errors.append(f"Missing choice-free Pure Lean project: {proj_rel}")
                continue
            _, printed, fhits = parse_lean_project(pdir)
            if fhits:
                errors.extend(fhits[:5])
                continue
            if not printed:
                errors.append(f"{proj_rel}: zero `#print axioms` targets discovered for choice-free live audit")
                continue
            if not (pdir / ".lake" / "build" / "lib").is_dir():
                bproc = subprocess.run(
                    [lake_exe, "-d", str(pdir), "build"],
                    text=True,
                    capture_output=True,
                    check=False,
                )
                if bproc.returncode != 0:
                    errors.append(f"lake build failed for {proj_rel}: {(bproc.stderr or bproc.stdout).strip()[:240]}")
                    continue
            cf_targets = [(decl, set(CHOICE_FREE_AXIOMS)) for decl in sorted(printed)]
            inspect_project(pdir, [root_mod], cf_targets)

    if errors:
        return False, "; ".join(errors[:5]), axiom_map
    if norm_pkg is not None:
        if axiom_map:
            return (
                True,
                f"{len(axiom_map)} declarations live-audited via Lean.collectAxioms for package '{norm_pkg}' "
                f"(0 sorryAx, 0 Lean.ofReduceBool/Nat, 0 custom axioms)",
                axiom_map,
            )
        return (
            True,
            f"0 ledger mathlib_lean declarations scoped to '{norm_pkg}' "
            f"(covered by F8 Lean.Meta & 3-kernel comparator)",
            axiom_map,
        )
    if core_only:
        return (
            True,
            f"{len(axiom_map)} core Pure Lean declarations live-audited via Lean.collectAxioms "
            f"(incl. {len(PURE_LEAN_CHOICE_FREE_SUITES)} choice-free Horizon suites; "
            f"0 sorryAx, 0 Lean.ofReduceBool/Nat, 0 custom axioms)",
            axiom_map,
        )
    return (
        True,
        f"{len(axiom_map)} declarations live-audited via Lean.collectAxioms "
        f"(incl. {len(PURE_LEAN_CHOICE_FREE_SUITES)} choice-free Horizon Pure Lean suites; "
        f"0 sorryAx, 0 Lean.ofReduceBool/Nat, 0 custom axioms)",
        axiom_map,
    )


PALOMAR_KERNEL_ANCHORS: Dict[str, List[str]] = {
    "formalization": ["NumberField.RingOfIntegers", "Polynomial.Gal", "Matrix.det", "Algebra.trace"],
    "papers/triadic_wreath_nauru/formalization": ["WeierstrassCurve", "IsIntegral", "Subring", "RingHom", "ZMod"],
    "papers/horizon_synthesis/piece1_propulsion_hardware/formalization": [
        "HasDerivAt",
        "Asymptotics.IsLittleO",
        "Filter.Tendsto",
        "intervalIntegral",
        "Complex.exp",
        "Real.cos",
    ],
    "papers/ramanujan_music_in_numbers/formalization": [
        "Nat.Prime",
        "Nat.divisors",
        "Nat.totient",
        "ZMod",
        "bernoulli",
        "Matrix.det",
    ],
    "papers/navier_stokes_structure/formalization": [
        "HasDerivAt",
        "ContDiffAt",
        "MeasureTheory.lintegral",
        "MeasureTheory.eLpNorm",
        "intervalIntegral",
        "Matrix.trace",
        "Real.sqrt",
        "Real.exp",
        "ZMod",
        "Summable",
    ],
    "papers/cycle_domination_nikoghosyan/formalization": [
        "SimpleGraph",
        "SimpleGraph.Connected",
        "SimpleGraph.minDegree",
        "SimpleGraph.degree",
        "SimpleGraph.induce",
        "SimpleGraph.Walk.IsCycle",
        "SimpleGraph.Walk.IsPath",
        "SimpleGraph.neighborFinset",
        "Fintype.card",
        "Real",
    ],
    "papers/discrete_time_flatness/formalization": [
        "Submodule.dualAnnihilator",
        "Module.finrank",
        "LinearMap.domRestrict",
        "LinearMap.ker",
        "LinearMap.range",
        "Matrix",
        "HasFDerivAt",
        "fderiv",
        "ContinuousLinearMap.fst",
        "ContinuousLinearMap.snd",
    ],
    "papers/spectral_graph_interlacing_tauceti/formalization": [
        "Matrix",
        "Matrix.charpoly",
        "Matrix.mulVec",
        "Polynomial",
        "Polynomial.eval",
        "Polynomial.C",
        "Polynomial.X",
        "SimpleGraph.adjMatrix",
        "Complex",
        "Real",
    ],
    "papers/horizon_synthesis/piece2_smallbody_crtbp/formalization": [
        "Real",
        "Real.sqrt",
        "Real.cos",
        "Real.log",
        "HasDerivAt",
        "Matrix",
        "Matrix.trace",
        "Matrix.transpose",
        "Finset.sum",
    ],
    "papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/formalization": [
        "Real.pi",
        "Real.sqrt",
        "Real.exp",
        "Real.cosh",
        "Real.sinh",
        "Real.log",
        "HasDerivAt",
        "HasSum",
        "Finset.Icc",
        "Real",
    ],
    "papers/horizon_dynamics_meta_analysis/formalization": [
        "Real",
        "Real.pi",
        "Real.sqrt",
        "Real.exp",
        "Real.log",
        "Real.cos",
        "Real.sin",
        "Real.cosh",
        "Real.sinh",
        "Complex",
        "Complex.normSq",
        "HasDerivAt",
        "HasSum",
        "Matrix.trace",
        "Matrix.det",
        "Matrix.transpose",
        "Set.Ioo",
        "Finset",
        "Finset.sum",
        "Finset.erase",
        "Finset.Icc",
        "Int",
    ],
    "papers/yang_mills_correspondence/formalization": [
        "Real",
        "Real.sqrt",
        "Real.exp",
        "Real.log",
        "HasDerivAt",
        "Matrix",
        "Matrix.trace",
        "Nat",
    ],
}


def run_live_lean_meta_semantic_audit(
    root: pathlib.Path = ROOT,
    package: Optional[str] = None,
) -> Tuple[bool, str]:
    """F8 (--live-lean): Live Lean.Meta proof-term & transitive-cone audit over Palomar Solution.olean environments.

    Verifies across every comparator theorem:
      1. Zero unused non-instance Prop hypotheses in elaborated kernel proof terms;
      2. Zero trivial `True` conclusions;
      3. Zero explicit `False` hypotheses, zero vacuous unused universal data binders (`NEG-W29`),
         and zero syntactic reflexive `x = x` / `P <-> P` conclusions;
      4. Unspoofable `ConstantInfo.type.getUsedConstants` Mathlib semantic anchors;
      5. Full transitive constant dependency-cone purity scan (`0 isUnsafe`, `0 sorryAx`/
         `Lean.ofReduceBool`/`Lean.ofReduceNat`/`Lean.trustCompiler`/`csimp`/`IO.*`/`Lean.Elab`/`Lean.Meta`);
      6. Eight live MetaM adversarial negative traps per package.
    """
    lake_exe = _lake_bin()
    if package is not None:
        norm_pkg = _normalize_pkg_rel(package)
        if norm_pkg not in PALOMAR_KERNEL_ANCHORS:
            return (
                False,
                f"Unknown Mathlib4 package '{norm_pkg}' for F8 Lean.Meta audit "
                f"(expected one of {sorted(PALOMAR_KERNEL_ANCHORS)})",
            )
        items = [(norm_pkg, PALOMAR_KERNEL_ANCHORS[norm_pkg])]
    else:
        items = sorted(PALOMAR_KERNEL_ANCHORS.items())

    def inspect_one(entry: Tuple[str, List[str]]) -> Tuple[str, List[str], int, int, int, int]:
        rel, required_anchors = entry
        local_errs: List[str] = []
        pkg_dir = root / rel
        cfg_path = pkg_dir / "comparator.json"
        if not cfg_path.is_file():
            return rel, [f"{rel}/comparator.json missing"], 0, 0, 0, 0
        cfg = json.loads(cfg_path.read_text(encoding="utf-8"))
        sol_mod = cfg["solution_module"]
        thms = cfg["theorem_names"]
        decl_list = ", ".join(f"`{t}" for t in thms)
        anchor_list = ", ".join(f'"{a}"' for a in required_anchors)

        script = f"""import {sol_mod}
import Lean

open Lean

private partial def morpheusUnusedPropHyps (ty val : Expr) : Meta.MetaM (List Name) := do
  match ty, val with
  | .forallE n d b bi, .lam _ _ body _ =>
    let isP ← Meta.isProp d
    let hit := if isP && bi != .instImplicit && !body.hasLooseBVar 0 then [n] else []
    Meta.withLocalDecl n bi d fun fvar => do
      let rest ← morpheusUnusedPropHyps (b.instantiate1 fvar) (body.instantiate1 fvar)
      return hit ++ rest
  | _, _ => return []

private partial def morpheusForallEscapeIssues (ty : Expr) : Meta.MetaM (List String) := do
  match ty with
  | .forallE n d b bi =>
    let isP ← Meta.isProp d
    let falseHit := if d.isConstOf ``False then [s!"false_hyp:{{n}}"] else []
    let unusedDataHit :=
      if !isP && bi != .instImplicit && !b.hasLooseBVar 0 then [s!"unused_data_binder:{{n}}"] else []
    Meta.withLocalDecl n bi d fun fvar => do
      let rest ← morpheusForallEscapeIssues (b.instantiate1 fvar)
      return falseHit ++ unusedDataHit ++ rest
  | _ =>
    let hit := match ty.getAppFnArgs with
      | (``Eq, #[_, lhs, rhs]) => if lhs == rhs then ["refl_eq_tautology"] else []
      | (``Iff, #[lhs, rhs]) => if lhs == rhs then ["refl_iff_tautology"] else []
      | _ => []
    return hit

private partial def morpheusIsTrivialBody (e : Expr) : Bool :=
  e == mkConst ``True ||
  match e.getAppFnArgs with
  | (``And, #[a, b]) => morpheusIsTrivialBody a && morpheusIsTrivialBody b
  | _ => false

private def morpheusIsTrivialType (ty : Expr) : Meta.MetaM Bool :=
  Meta.forallTelescope ty fun _ body => return morpheusIsTrivialBody body

private def morpheusIsAllowedAxiom (s : String) : Bool :=
  s == "propext" || s == "Quot.sound" || s == "Classical.choice"

private def morpheusIsPureCoreLemma (s : String) : Bool :=
  s == "Lean.Elab.Tactic.nonempty_to_inhabited" ||
  s == "Lean.Meta.FastSubsingleton" ||
  s.startsWith "Lean.Meta.FastSubsingleton." ||
  s.startsWith "Lean.Meta.instFastSubsingleton" ||
  s == "Lean.Meta.FastIsEmpty" ||
  s.startsWith "Lean.Meta.FastIsEmpty." ||
  s.startsWith "Lean.Meta.instFastIsEmpty"

private def morpheusIsForbiddenDep (s : String) : Bool :=
  if morpheusIsPureCoreLemma s then false
  else
    let badPrefixes : List String := [
      "sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler",
      "csimp", "Lean.Compiler.CSimp", "lcProof", "lcErased", "lcUnreachable", "lcAny",
      "unsafeCast", "unsafeIO", "unsafeBaseIO", "unsafeEIO", "reallyUnsafePtrEq",
      "loadDynlib", "importModules",
      "IO.Process", "IO.FS", "IO.println", "System.FilePath",
      "Lean.Elab", "Lean.Meta"
    ]
    badPrefixes.any (fun p => s == p || s.startsWith (p ++ "."))

theorem morpheusMetaTrapUnused (x : Nat) (_h_dead : x = 0) : x = x := rfl
theorem morpheusMetaTrapQuantTrue (_n : Nat) : True := trivial
theorem morpheusMetaTrapNonTrivial (n : Nat) : n + 0 = n := Nat.add_zero n
theorem morpheusMetaTrapFalseHyp (h : False) : 0 = 1 := False.elim h
theorem morpheusMetaTrapUnusedData (_ghost : Nat) (n : Nat) : n + 0 = n := Nat.add_zero n
theorem morpheusMetaTrapReflEq (n : Nat) : n = n := rfl
theorem morpheusMetaTrapReflIff (P : Prop) : P ↔ P := Iff.rfl
opaque morpheusMetaTrapOpaque : Nat := 0
axiom morpheusMetaTrapCustomAxiom : Nat

#eval show Meta.MetaM Unit from do
  let env ← getEnv
  -- Live adversarial trap 1: unused Prop hypothesis detector
  match env.find? `morpheusMetaTrapUnused with
  | some (.thmInfo trapTi) =>
    let trapUnused ← morpheusUnusedPropHyps trapTi.type trapTi.value
    if trapUnused.length == 1 then
      IO.println "TRAP_OK"
    else
      IO.println s!"TRAP_FAIL\\t{{trapUnused}}"
  | _ => IO.println "TRAP_MISSING"

  -- Live adversarial trap 2: quantified trivial `∀ n, True` detector (and non-trivial control)
  match env.find? `morpheusMetaTrapQuantTrue, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo qTi), some (.thmInfo rTi) =>
    let qTriv ← morpheusIsTrivialType qTi.type
    let rTriv ← morpheusIsTrivialType rTi.type
    if qTriv && !rTriv then
      IO.println "TRIVIAL_TRAP_OK"
    else
      IO.println s!"TRIVIAL_TRAP_FAIL\\t{{qTriv}}\\t{{rTriv}}"
  | _, _ => IO.println "TRIVIAL_TRAP_MISSING"

  -- Live adversarial trap 3: opaque definition body inspection (`allowOpaque := true`)
  match env.find? `morpheusMetaTrapOpaque with
  | some ci =>
    if ci.value?.isNone && (ci.value? (allowOpaque := true)).isSome then
      IO.println "OPAQUE_TRAP_OK"
    else
      IO.println "OPAQUE_TRAP_FAIL"
  | _ => IO.println "OPAQUE_TRAP_MISSING"

  -- Live adversarial trap 4: custom axiom detector vs 3-axiom whitelist
  match env.find? `morpheusMetaTrapCustomAxiom with
  | some ci =>
    if ci.isAxiom
       && !morpheusIsAllowedAxiom "morpheusMetaTrapCustomAxiom"
       && morpheusIsAllowedAxiom "propext"
       && morpheusIsAllowedAxiom "Quot.sound"
       && morpheusIsAllowedAxiom "Classical.choice" then
      IO.println "AXIOM_TRAP_OK"
    else
      IO.println "AXIOM_TRAP_FAIL"
  | _ => IO.println "AXIOM_TRAP_MISSING"

  -- Live adversarial trap 5: transitive dependency-cone purity predicate
  if morpheusIsForbiddenDep "IO.Process.run"
     && morpheusIsForbiddenDep "sorryAx"
     && morpheusIsForbiddenDep "Lean.ofReduceBool"
     && morpheusIsForbiddenDep "Lean.ofReduceNat"
     && morpheusIsForbiddenDep "Lean.Compiler.CSimp"
     && morpheusIsForbiddenDep "reallyUnsafePtrEq"
     && morpheusIsForbiddenDep "lcProof"
     && morpheusIsForbiddenDep "lcUnreachable"
     && morpheusIsForbiddenDep "unsafeCast"
     && morpheusIsForbiddenDep "Lean.Elab.Command.liftIO"
     && !morpheusIsForbiddenDep "Nat.add" then
    IO.println "PURITY_TRAP_OK"
  else
    IO.println "PURITY_TRAP_FAIL"

  -- Live adversarial trap 6: explicit `False` hypothesis detector
  match env.find? `morpheusMetaTrapFalseHyp, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo fTi), some (.thmInfo okTi) =>
    let fIss ← morpheusForallEscapeIssues fTi.type
    let okIss ← morpheusForallEscapeIssues okTi.type
    if fIss.any (fun s => s.startsWith "false_hyp:") && okIss.isEmpty then
      IO.println "FALSE_HYP_TRAP_OK"
    else
      IO.println s!"FALSE_HYP_TRAP_FAIL\\t{{fIss}}\\t{{okIss}}"
  | _, _ => IO.println "FALSE_HYP_TRAP_MISSING"

  -- Live adversarial trap 7: vacuous unused universal data binder detector (`NEG-W29`)
  match env.find? `morpheusMetaTrapUnusedData, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo uTi), some (.thmInfo okTi) =>
    let uIss ← morpheusForallEscapeIssues uTi.type
    let okIss ← morpheusForallEscapeIssues okTi.type
    if uIss.any (fun s => s.startsWith "unused_data_binder:") && okIss.isEmpty then
      IO.println "UNUSED_DATA_TRAP_OK"
    else
      IO.println s!"UNUSED_DATA_TRAP_FAIL\\t{{uIss}}\\t{{okIss}}"
  | _, _ => IO.println "UNUSED_DATA_TRAP_MISSING"

  -- Live adversarial trap 8: syntactic reflexive `x = x` / `P <-> P` conclusion detector
  match env.find? `morpheusMetaTrapReflEq, env.find? `morpheusMetaTrapReflIff, env.find? `morpheusMetaTrapNonTrivial with
  | some (.thmInfo eTi), some (.thmInfo iTi), some (.thmInfo okTi) =>
    let eIss ← morpheusForallEscapeIssues eTi.type
    let iIss ← morpheusForallEscapeIssues iTi.type
    let okIss ← morpheusForallEscapeIssues okTi.type
    if eIss.contains "refl_eq_tautology" && iIss.contains "refl_iff_tautology" && okIss.isEmpty then
      IO.println "REFL_TRAP_OK"
    else
      IO.println s!"REFL_TRAP_FAIL\\t{{eIss}}\\t{{iIss}}\\t{{okIss}}"
  | _, _, _ => IO.println "REFL_TRAP_MISSING"

  let decls : List Name := [{decl_list}]
  let mut checked := 0
  let mut allConsts : Std.HashSet String := {{}}
  let mut visited : Std.HashSet Name := {{}}
  let mut stack : Array Name := #[]
  for d in decls do
    match env.find? d with
    | some (.thmInfo ti) =>
      checked := checked + 1
      let unused ← morpheusUnusedPropHyps ti.type ti.value
      let isTrivial ← morpheusIsTrivialType ti.type
      let typeEscapes ← morpheusForallEscapeIssues ti.type
      if !unused.isEmpty then
        IO.println s!"UNUSED_PROP\\t{{d}}\\t{{unused}}"
      if isTrivial then
        IO.println s!"TRIVIAL_TRUE\\t{{d}}"
      for esc in typeEscapes do
        IO.println s!"TYPE_ESCAPE\\t{{d}}\\t{{esc}}"
      for c in ti.type.getUsedConstants do
        allConsts := allConsts.insert c.toString
        if !visited.contains c then
          visited := visited.insert c
          stack := stack.push c
      for c in ti.value.getUsedConstants do
        if !visited.contains c then
          visited := visited.insert c
          stack := stack.push c
    | _ =>
      IO.println s!"MISSING\\t{{d}}"

  let mut impureCount := 0
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    let cs := c.toString
    if morpheusIsForbiddenDep cs then
      impureCount := impureCount + 1
      IO.println s!"FORBIDDEN_DEP\\t{{cs}}"
    if let some ci := env.find? c then
      if ci.isUnsafe then
        impureCount := impureCount + 1
        IO.println s!"UNSAFE_CONST\\t{{cs}}"
      if ci.isAxiom && !morpheusIsAllowedAxiom cs then
        impureCount := impureCount + 1
        IO.println s!"CUSTOM_AXIOM\\t{{cs}}"
      for u in ci.type.getUsedConstants do
        if !visited.contains u then
          visited := visited.insert u
          stack := stack.push u
      if let some v := ci.value? (allowOpaque := true) then
        for u in v.getUsedConstants do
          if !visited.contains u then
            visited := visited.insert u
            stack := stack.push u

  let anchors : List String := [{anchor_list}]
  let mut anchorsOk := 0
  for a in anchors do
    let found := allConsts.toList.any (fun s => s == a || s.startsWith (a ++ "."))
    if found then
      anchorsOk := anchorsOk + 1
    else
      IO.println s!"MISSING_ANCHOR\\t{{a}}"
  IO.println s!"PURITY_SUMMARY\\t{{visited.size}}\\t{{impureCount}}"
  IO.println s!"META_SUMMARY\\t{{checked}}\\t{{decls.length}}\\t{{anchorsOk}}\\t{{anchors.length}}"
"""
        proc = subprocess.run(
            [lake_exe, "-d", str(pkg_dir), "env", "lean", "--stdin"],
            input=script,
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode != 0:
            return (
                rel,
                [f"Live Lean.Meta auditor failed in {rel}: {(proc.stderr or proc.stdout).strip()[:300]}"],
                0,
                0,
                0,
                0,
            )
        expected_ok_tags = {
            "TRAP_OK",
            "TRIVIAL_TRAP_OK",
            "OPAQUE_TRAP_OK",
            "AXIOM_TRAP_OK",
            "PURITY_TRAP_OK",
            "FALSE_HYP_TRAP_OK",
            "UNUSED_DATA_TRAP_OK",
            "REFL_TRAP_OK",
        }
        seen_ok_tags: Set[str] = set()
        saw_purity_summary = False
        saw_summary = False
        loc_checked = 0
        loc_anchors = 0
        loc_cone = 0
        loc_traps = 0
        for line in proc.stdout.splitlines():
            parts = line.split("\t")
            tag = parts[0]
            if tag in expected_ok_tags:
                seen_ok_tags.add(tag)
                loc_traps += 1
            elif tag.endswith("_FAIL") or tag.endswith("_MISSING"):
                local_errs.append(f"{rel}: live MetaM adversarial trap failed ({line})")
            elif tag == "UNUSED_PROP":
                local_errs.append(f"{rel}: unused Prop hypothesis in {parts[1]}: {parts[2]}")
            elif tag == "TRIVIAL_TRUE":
                local_errs.append(f"{rel}: trivial `True` theorem {parts[1]}")
            elif tag == "TYPE_ESCAPE" and len(parts) >= 3:
                local_errs.append(f"{rel}: theorem type escape in {parts[1]}: {parts[2]}")
            elif tag == "MISSING":
                local_errs.append(f"{rel}: missing theorem in Solution.olean: {parts[1]}")
            elif tag == "FORBIDDEN_DEP":
                local_errs.append(f"{rel}: forbidden transitive dependency `{parts[1]}`")
            elif tag == "UNSAFE_CONST":
                local_errs.append(f"{rel}: unsafe transitive constant `{parts[1]}`")
            elif tag == "CUSTOM_AXIOM":
                local_errs.append(f"{rel}: non-whitelisted custom axiom `{parts[1]}` in transitive cone")
            elif tag == "MISSING_ANCHOR":
                local_errs.append(f"{rel}: missing required kernel-type Mathlib anchor `{parts[1]}`")
            elif tag == "PURITY_SUMMARY" and len(parts) == 3:
                saw_purity_summary = True
                cone_n, impure_n = int(parts[1]), int(parts[2])
                if cone_n == 0 or impure_n != 0:
                    local_errs.append(f"{rel}: transitive purity cone failed (visited={cone_n}, impure={impure_n})")
                loc_cone += cone_n
            elif tag == "META_SUMMARY" and len(parts) == 5:
                saw_summary = True
                c_n, c_tot, a_n, a_tot = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
                if c_n != c_tot:
                    local_errs.append(f"{rel}: checked {c_n}/{c_tot} theorems")
                if a_n != a_tot:
                    local_errs.append(f"{rel}: verified {a_n}/{a_tot} kernel-type anchors")
                loc_checked += c_n
                loc_anchors += a_n
        for req_tag in sorted(expected_ok_tags):
            if req_tag not in seen_ok_tags:
                local_errs.append(f"{rel}: live MetaM adversarial trap did not emit {req_tag}")
        if not saw_purity_summary:
            local_errs.append(f"{rel}: live MetaM purity scan did not emit PURITY_SUMMARY")
        if not saw_summary:
            local_errs.append(f"{rel}: live MetaM auditor did not emit META_SUMMARY")
        return rel, local_errs, loc_checked, loc_anchors, loc_cone, loc_traps

    errors: List[str] = []
    total_checked = 0
    total_anchors = 0
    total_cone_consts = 0
    traps_verified = 0
    workers = max(1, min(4, len(items)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(inspect_one, items))
    for _, loc_errs, c_n, a_n, cone_n, t_n in results:
        errors.extend(loc_errs)
        total_checked += c_n
        total_anchors += a_n
        total_cone_consts += cone_n
        traps_verified += t_n

    if errors:
        return False, "; ".join(errors[:5])
    expected_traps = 8 * len(items)
    if traps_verified != expected_traps:
        return False, f"F8 MetaM trap count mismatch: verified {traps_verified}/{expected_traps}"
    scope_tag = f" [{items[0][0]}]" if package is not None else f" [{len(items)} packages]"
    return (
        True,
        f"{total_checked}/{total_checked} Palomar theorems MetaM-audited{scope_tag} (0 unused Prop/data binders, 0 False hyps, "
        f"0 trivial True/refl, {total_cone_consts} transitive cone constants 0 unsafe/custom-axiom/csimp/IO/Elab, "
        f"{total_anchors}/{total_anchors} kernel-type anchors, {traps_verified}/{expected_traps} live MetaM traps PASS)",
    )


def gate_f4_dag_and_md_parity(ledger: Dict[str, Any], check_md_file: bool = True) -> Tuple[bool, str]:
    errors: List[str] = []
    all_ids: Set[str] = set()
    adj: Dict[str, List[str]] = {}
    indeg: Dict[str, int] = {}
    upstream_labels_cache: Dict[str, Set[str]] = {}
    ext_edges = 0

    for paper in ledger.get("papers", []):
        for s in paper.get("statements", []):
            sid = s["id"]
            if sid in all_ids:
                errors.append(f"Duplicate statement ID: {sid}")
            all_ids.add(sid)
            adj.setdefault(sid, [])
            indeg.setdefault(sid, 0)

    internal_edges = 0
    for paper in ledger.get("papers", []):
        for s in paper.get("statements", []):
            sid = s["id"]
            for dep in s.get("depends_on", []):
                internal_edges += 1
                if dep not in all_ids:
                    errors.append(f"{sid}: dangling depends_on '{dep}'")
                else:
                    adj[dep].append(sid)
                    indeg[sid] += 1
            for ext in s.get("external_upstream", []):
                ext_edges += 1
                if ":" not in ext:
                    errors.append(f"{sid}: malformed external_upstream '{ext}'")
                    continue
                up_key, up_lbl = ext.split(":", 1)
                tex_rel = UPSTREAM_TEX_MAP.get(up_key)
                if not tex_rel:
                    errors.append(f"{sid}: unknown external upstream paper '{up_key}'")
                    continue
                if up_key not in upstream_labels_cache:
                    tex_src = (ROOT / tex_rel).read_text(encoding="utf-8")
                    upstream_labels_cache[up_key] = set(re.findall(r"\\label\{([^}]+)\}", tex_src))
                if up_lbl not in upstream_labels_cache[up_key]:
                    errors.append(f"{sid}: upstream label '{up_lbl}' not found in {tex_rel}")

    # Kahn topological sort to prove strict acyclicity
    q = deque(sorted(n for n, d in indeg.items() if d == 0))
    visited = 0
    while q:
        u = q.popleft()
        visited += 1
        for v in adj.get(u, []):
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    if visited != len(all_ids):
        errors.append(f"Dependency DAG cycle detected (visited {visited}/{len(all_ids)} nodes)")

    if check_md_file:
        rendered = render_markdown(ledger)
        if not MD_PATH.is_file():
            errors.append("Missing FORMALIZATION_LEDGER.md (run --emit-md)")
        elif MD_PATH.read_text(encoding="utf-8") != rendered:
            errors.append("FORMALIZATION_LEDGER.md drift vs. data/formalization/statement_ledger.json")

    if errors:
        return False, "; ".join(errors[:5])
    return True, f"DAG acyclic ({len(all_ids)} nodes, {internal_edges} internal + {ext_edges} live upstream .tex edges), FORMALIZATION_LEDGER.md byte-exact"


def gate_f7_correspondence_contract(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    """F7: Enforce Core Thesis correspondence contract on every formalized statement."""
    if not CORR_LEDGER_PATH.is_file():
        return False, f"missing {CORR_LEDGER_PATH.relative_to(ROOT)}"
    corr_doc = json.loads(CORR_LEDGER_PATH.read_text(encoding="utf-8"))
    valid_c = {c["id"] for c in corr_doc.get("calibrations_coverage", [])}
    valid_k = {k["id"] for k in corr_doc.get("kernels", [])}

    errors: List[str] = []
    total_stmts = 0
    non_exact_cnt = 0
    all_kernels_used: Set[str] = set()

    for paper in ledger.get("papers", []):
        slug = paper["slug"]
        paper_kernels: Set[str] = set()
        for s in paper.get("statements", []):
            total_stmts += 1
            sid = s["id"]
            cobj = s.get("correspondence")
            if not isinstance(cobj, dict):
                errors.append(f"{slug}/{sid}: missing correspondence contract")
                continue
            for fld in ("older_theory", "dimensionless_regime", "error_bound"):
                if not str(cobj.get(fld, "")).strip():
                    errors.append(f"{slug}/{sid}: empty correspondence.{fld}")
            err_bnd = str(cobj.get("error_bound", ""))
            if not any(ch.isdigit() for ch in err_bnd):
                errors.append(f"{slug}/{sid}: unquantified error_bound (no numeric bound): '{err_bnd}'")
            exact_limit = cobj.get("exact_limit")
            if not isinstance(exact_limit, bool):
                errors.append(f"{slug}/{sid}: missing boolean exact_limit")
                exact_limit = True
            cids = cobj.get("correspondence_ids", [])
            if not isinstance(cids, list) or not cids:
                errors.append(f"{slug}/{sid}: empty correspondence_ids")
            else:
                for cid in cids:
                    if cid not in valid_c:
                        errors.append(f"{slug}/{sid}: unknown correspondence_id '{cid}'")
            kids = cobj.get("kernel_ids", [])
            if not isinstance(kids, list):
                errors.append(f"{slug}/{sid}: kernel_ids must be a list")
                kids = []
            for kid in kids:
                if kid not in valid_k:
                    errors.append(f"{slug}/{sid}: unknown kernel_id '{kid}'")
                else:
                    paper_kernels.add(kid)
                    all_kernels_used.add(kid)
            if not exact_limit:
                non_exact_cnt += 1
                if not kids:
                    errors.append(
                        f"{slug}/{sid}: non-exact asymptotic statement must bind >= 1 executable kernel K1..K8"
                    )
                if not any(tok in err_bnd for tok in ("<=", "<", "O(", "eps", "/", "^")):
                    errors.append(f"{slug}/{sid}: non-exact error_bound lacks quantitative rate/inequality")
        if not paper_kernels:
            errors.append(f"{slug}: paper must link >= 1 executable correspondence kernel")

    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{total_stmts}/{total_stmts} statements carry verified Correspondence contracts "
        f"({non_exact_cnt} asymptotic + {total_stmts - non_exact_cnt} exact, {len(all_kernels_used)} executable kernels linked)",
    )


def gate_f5_negative_traps(ledger: Dict[str, Any]) -> Tuple[bool, str]:
    caught = 0
    # Trap 1: Drop a TeX statement -> F1 must fail
    t1 = copy.deepcopy(ledger)
    t1["papers"][0]["statements"].pop()
    ok1, _ = gate_f1_tex_coverage(t1)
    if not ok1:
        caught += 1

    # Trap 2: Phantom Lean declaration -> F2 must fail
    t2 = copy.deepcopy(ledger)
    t2["papers"][0]["statements"][0]["mathlib_lean"][0]["decl"] = "MorpheusMathlib.Paper15PC8.phantom_theorem"
    ok2, _ = gate_f2_lean_symbols(t2)
    if not ok2:
        caught += 1

    # Trap 3: NEG-W29 facade escalation (ground decide theorem marked symbolic + F1) -> F3 must fail
    t3 = copy.deepcopy(ledger)
    t3["papers"][0]["statements"][5]["tier"] = "F1_symbolic_core"
    t3["papers"][0]["statements"][5]["zero_mathlib_lean"][0]["symbolic"] = True
    ok3, _ = gate_f3_antifacade_tiers(t3)
    if not ok3:
        caught += 1

    # Trap 4: Circular dependency cycle -> F4 must fail
    t4 = copy.deepcopy(ledger)
    t4["papers"][0]["statements"][0]["depends_on"].append("PC8-S08")
    ok4, _ = gate_f4_dag_and_md_parity(t4, check_md_file=False)
    if not ok4:
        caught += 1

    # Trap 5: Forbidden kernel axioms (sorryAx, Lean.ofReduceBool, Lean.ofReduceNat) -> validator must reject
    e5a = validate_kernel_axioms("fake_decl", {"propext", "sorryAx"}, STANDARD_AXIOMS)
    e5b = validate_kernel_axioms("fake_decl", {"propext", "Lean.ofReduceBool"}, STANDARD_AXIOMS)
    e5c = validate_kernel_axioms("fake_decl", {"propext", "Lean.ofReduceNat"}, STANDARD_AXIOMS)
    if e5a is not None and e5b is not None and e5c is not None:
        caught += 1

    # Trap 6: Unquantified / unlinked correspondence contract -> F7 must fail
    t6 = copy.deepcopy(ledger)
    t6["papers"][0]["statements"][2]["correspondence"]["error_bound"] = "approximately small"
    t6["papers"][0]["statements"][2]["correspondence"]["kernel_ids"] = []
    ok6, _ = gate_f7_correspondence_contract(t6)
    if not ok6:
        caught += 1

    if caught != 6:
        return False, f"Only {caught}/6 adversarial formalization traps caught"
    return True, "6/6 adversarial traps caught (orphan TeX, phantom Lean, NEG-W29 facade, DAG cycle, sorryAx/ofReduceBool/Nat, correspondence)"


def gate_f6_splitmix64_digest(ledger: Dict[str, Any]) -> Tuple[bool, str, str, str]:
    """Deterministic order-invariant XOR + sequential FNV-1a 64-bit seam digest."""
    xor_fwd = 0
    xor_rev = 0
    fnv_acc = 0xCBF29CE484222325
    records: List[str] = []
    for paper in ledger.get("papers", []):
        for s in paper.get("statements", []):
            core_names = ",".join(x["decl"] for x in s.get("zero_mathlib_lean", []))
            math_names = ",".join(x["decl"] for x in s.get("mathlib_lean", []))
            deps = ",".join(s.get("depends_on", []))
            cobj = s.get("correspondence", {})
            c_ids = ",".join(cobj.get("correspondence_ids", []))
            k_ids = ",".join(cobj.get("kernel_ids", []))
            records.append(f"{paper['slug']}|{s['id']}|{s['tex_label']}|{s['tier']}|{core_names}|{math_names}|{deps}|{c_ids}|{k_ids}")

    for idx, rec in enumerate(records):
        h = fnv1a64(rec.encode("utf-8"))
        _, tag = splitmix64_step((SEED_FORMAL ^ h ^ (idx * 0x9E3779B97F4A7C15)) & 0xFFFFFFFFFFFFFFFF)
        xor_fwd ^= tag
        fnv_acc = fnv1a64(fnv_acc.to_bytes(8, "little") + tag.to_bytes(8, "little"))

    for idx in range(len(records) - 1, -1, -1):
        h = fnv1a64(records[idx].encode("utf-8"))
        _, tag = splitmix64_step((SEED_FORMAL ^ h ^ (idx * 0x9E3779B97F4A7C15)) & 0xFFFFFFFFFFFFFFFF)
        xor_rev ^= tag

    if xor_fwd != xor_rev or not records:
        return False, "Order-invariant SplitMix64 digest mismatch", "", ""
    xhex = f"0x{xor_fwd:016x}"
    fhex = f"0x{fnv_acc:016x}"
    return True, f"order_inv=True ({len(records)} statements, xor={xhex}, fnv={fhex})", xhex, fhex


def render_markdown(ledger: Dict[str, Any]) -> str:
    _, _, xhex, fhex = gate_f6_splitmix64_digest(ledger)
    lines: List[str] = [
        "# Morpheus End-to-End Formalization Ledger (`FORMALIZATION_LEDGER.md`)",
        "",
        "<!-- DETERMINISTICALLY GENERATED FROM data/formalization/statement_ledger.json BY tests/formalization_audit.py --emit-md. DO NOT HAND-EDIT. -->",
        "",
        "Machine-verified statement-to-proof traceability ledger linking canonical AMS `LaTeX` theorem statements directly to Morpheus's **zero-Mathlib Lean 4.36.0** kernel oracles, **Mathlib4 (`v4.36.0`)** companion formalizations (`formalization/`, `papers/*/formalization/`), multi-plane compute gates (C++20 `FENV`, Pure Rust, Pure Python), and explicit trust-boundary disclosures (`NEG-W29` anti-facade discipline).",
        "",
        f"- **Schema:** `v{ledger['schema_version']}` · **Toolchain:** `{ledger['lean_toolchain']}` · **Mathlib4:** `{ledger['mathlib_rev']}` (`{ledger['mathlib_commit'][:12]}`)",
        f"- **Keyed `SplitMix64` Ledger Seal:** `xor={xhex}` · `fnv={fhex}` · **License:** `{ledger['license']}`",
        "",
        "## Formalization Tier Definitions (`NEG-W29` Anti-Facade Standard)",
        "",
        "| Tier | Meaning |",
        "| :--- | :--- |",
    ]
    for tid, desc in ledger["tiers"].items():
        lines.append(f"| `{tid}` | {desc} |")

    lines.extend(["", "## Registered Papers Summary", "", "| Paper | Series | TeX Statements | Tier `F1` | Tier `F2` | Zero-Mathlib Lean | Mathlib4 (`v4.36.0`) |", "| :---: | :---: | :---: | :---: | :---: | :---: | :---: |"])
    for paper in ledger["papers"]:
        stmts = paper["statements"]
        f1 = sum(1 for s in stmts if s["tier"].startswith("F1_"))
        f2 = sum(1 for s in stmts if s["tier"].startswith("F2_"))
        c_set = {x["decl"] for s in stmts for x in s["zero_mathlib_lean"]}
        m_set = {x["decl"] for s in stmts for x in s["mathlib_lean"]}
        lines.append(
            f"| **#{paper['paper_number']}** | `{paper['series_id']}` | `{len(stmts)}/{len(stmts)}` (`100%`) | `{f1}` | `{f2}` | `{len(c_set)}` theorems | `{len(m_set)}` theorems |"
        )

    for paper in ledger["papers"]:
        lines.extend([
            "",
            f"## Paper #{paper['paper_number']} (`{paper['series_id']}`): *{paper['title']}*",
            "",
            f"- **Canonical TeX:** [`{paper['tex_path']}`]({paper['tex_path']})",
            f"- **Zero-Mathlib Lean 4.36.0:** [`{paper['zero_mathlib_lean_project']}/`]({paper['zero_mathlib_lean_project']}/)",
            f"- **Mathlib4 (`v4.36.0`) Companion:** [`{paper['mathlib_lean_project']}/`]({paper['mathlib_lean_project']}/) (`{paper['mathlib_module']}`)",
            f"- **Calibration JSON:** [`{paper['calibration_json']}`]({paper['calibration_json']})",
            "",
            "### Statement-to-Proof Traceability Matrix",
            "",
            "| ID | Statement (`LaTeX` Label) | Tier | Zero-Mathlib Lean | Mathlib4 (`v4.36.0`) | Compute Planes | Depends On |",
            "| :---: | :--- | :---: | :---: | :---: | :--- | :--- |",
        ])
        for s in paper["statements"]:
            c_n = len(s["zero_mathlib_lean"])
            c_sym = sum(1 for x in s["zero_mathlib_lean"] if x["symbolic"])
            m_n = len(s["mathlib_lean"])
            m_sym = sum(1 for x in s["mathlib_lean"] if x["symbolic"])
            cp = s["compute_planes"]
            plane_parts = [
                f"Py `{','.join(g.split('_')[0] for g in cp['python_gates'])}`",
                f"Rust `{','.join(cp['rust_suites'])}`",
            ]
            if cp.get("cpp_gates"):
                plane_parts.append(f"C++ `{','.join(cp['cpp_gates'])}`")
            planes_str = " · ".join(plane_parts)
            deps = ", ".join(f"`{d}`" for d in (s["depends_on"] + s["external_upstream"])) or "*(root)*"
            safe_title = s["title"].replace("|", "\\|")
            lines.append(
                f"| `{s['id']}` | **{s['env'].title()} {s['number']}** (`\\label{{{s['tex_label']}}}`): {safe_title} | `{s['tier']}` | `{c_n}` (`{c_sym}` sym) | `{m_n}` (`{m_sym}` sym) | {planes_str} | {deps} |"
            )

        lines.extend(["", "### Trust-Boundary & Bridge Accounting (`NEG-W29` Disclosure)", ""])
        for s in paper["statements"]:
            lines.append(f"- **`{s['id']}` ({s['env'].title()} {s['number']}, `\\label{{{s['tex_label']}}}` — `{s['tier']}`):**")
            lines.append(f"  - **Proved in Lean 4 / Mathlib4:** {s['proved_in_lean']}")
            lines.append(f"  - **Explicit Bridge Boundary:** {s['bridge_boundary']}")
            cobj = s.get("correspondence")
            if isinstance(cobj, dict):
                c_tag = ", ".join(f"`{x}`" for x in cobj.get("correspondence_ids", []))
                k_tag = ", ".join(f"`{x}`" for x in cobj.get("kernel_ids", []))
                lines.append(
                    f"  - **Correspondence Contract:** {c_tag} ({k_tag}) — *Older:* {cobj['older_theory']} | *Regime:* {cobj['dimensionless_regime']} | *Error Bound:* `{cobj['error_bound']}`"
                )
            c_list = ", ".join(f"`{x['decl'].split('.')[-1]}`" for x in s["zero_mathlib_lean"])
            m_list = ", ".join(f"`{x['decl'].split('.')[-1]}`" for x in s["mathlib_lean"])
            lines.append(f"  - **Zero-Mathlib Decls:** {c_list}")
            lines.append(f"  - **Mathlib4 Decls:** {m_list}")

    lines.append("")
    return "\n".join(lines)


def run_self_test(
    check_md_file: bool = True,
    live_lean: bool = False,
    package: Optional[str] = None,
    core_only: bool = False,
) -> Tuple[bool, str]:
    if package is not None and core_only:
        return False, "Cannot combine --package with --core-only"
    ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
    results: List[Tuple[str, bool, str]] = []

    ok1, d1 = gate_f1_tex_coverage(ledger)
    results.append(("F1", ok1, d1))
    ok2, d2 = gate_f2_lean_symbols(ledger)
    results.append(("F2", ok2, d2))
    ok3, d3 = gate_f3_antifacade_tiers(ledger)
    results.append(("F3", ok3, d3))
    ok4, d4 = gate_f4_dag_and_md_parity(ledger, check_md_file=check_md_file)
    results.append(("F4", ok4, d4))
    ok5, d5 = gate_f5_negative_traps(ledger)
    results.append(("F5", ok5, d5))
    ok6, d6, xhex, fhex = gate_f6_splitmix64_digest(ledger)
    results.append(("F6", ok6, d6))
    ok7, d7 = gate_f7_correspondence_contract(ledger)
    results.append(("F7", ok7, d7))

    live_notes: List[str] = []
    if live_lean:
        okl, dl, _ = run_live_lean_kernel_audit(ledger, package=package, core_only=core_only)
        results.append(("LIVE-LEAN", okl, dl))
        live_notes.append(f"LIVE-LEAN: {dl}")
        if not core_only:
            ok8, d8 = run_live_lean_meta_semantic_audit(ROOT, package=package)
            results.append(("F8-LEAN-META", ok8, d8))
            live_notes.append(f"F8-LEAN-META: {d8}")

    failed = [(g, d) for g, ok, d in results if not ok]
    if failed:
        return False, "; ".join(f"{g}: {d}" for g, d in failed)
    suffix = (" + " + " | ".join(live_notes)) if live_notes else ""
    return True, f"{len(results)}/{len(results)} gates PASS ({d1}; {d2}; xor={xhex}, fnv={fhex}{suffix})"


def main() -> int:
    ap = argparse.ArgumentParser(description="Morpheus End-to-End Formalization Auditor")
    ap.add_argument("--self-test", action="store_true", help="Run all formalization audit gates F1-F7")
    ap.add_argument("--live-lean", action="store_true", help="Also run live Lean 4.36.0 .olean Lean.collectAxioms & F8 MetaM audit")
    ap.add_argument(
        "--package",
        default=None,
        help="Scope --live-lean (kernel + F8 MetaM) to a single repo-relative Mathlib4 package",
    )
    ap.add_argument(
        "--core-only",
        action="store_true",
        help="Scope --live-lean strictly to the 6 core Pure Lean projects (skip Mathlib4 packages)",
    )
    ap.add_argument("--emit-md", action="store_true", help="Deterministically emit FORMALIZATION_LEDGER.md")
    args = ap.parse_args()

    if args.package is not None and args.core_only:
        print("[FAIL] Cannot combine --package with --core-only", file=sys.stderr)
        return 2

    ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
    if args.emit_md:
        MD_PATH.write_text(render_markdown(ledger), encoding="utf-8")
        sha = hashlib.sha256(MD_PATH.read_bytes()).hexdigest()
        print(f"[EMIT] Wrote {MD_PATH.relative_to(ROOT)} (SHA-256: {sha})")

    if args.self_test or args.live_lean or not args.emit_md:
        ok, summary = run_self_test(
            check_md_file=True,
            live_lean=args.live_lean,
            package=args.package,
            core_only=args.core_only,
        )
        tag = "PASS" if ok else "FAIL"
        print(f"[{tag}] Morpheus End-to-End Formalization Audit: {summary}")
        return 0 if ok else 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
