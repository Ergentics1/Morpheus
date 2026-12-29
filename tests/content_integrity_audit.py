#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Morpheus Multi-Lane Repository Content-Integrity Audit Orchestrator.

Zero external dependencies (Python 3.12+ standard library only). Dispatches
the 16 deterministic repository-wide integrity gates across 4 fault-isolated
component lanes in `tests/integrity_lanes/`:
  - provenance:   CI-1, CI-2, CI-9, CI-10
  - publication:  CI-3, CI-4, CI-5 (+ PDF float-barrier & editorial), CI-6, CI-12
  - formal:       CI-7, CI-14, CI-16
  - math_seams:   CI-8, CI-11 (+ M1-M5 first-principles math coherence), CI-13, CI-15

Each gate executes inside an independent fault-isolation envelope so an
unexpected exception in one gate or lane never aborts or hides diagnostics from
sibling gates. Preserves 100% backward-compatible module exports (`ROOT`,
`CANONICAL_PAPERS`, `gate_ci1_*`..`gate_ci16_*`) for downstream tools.

Usage:
    python3 -W error tests/content_integrity_audit.py
    python3 -W error tests/content_integrity_audit.py --lane math_seams
    python3 -W error tests/content_integrity_audit.py --self-test
"""

from __future__ import annotations

import argparse
import pathlib
import sys
from typing import Callable, List, Sequence, Tuple

_TESTS_DIR = str(pathlib.Path(__file__).resolve().parent)
if _TESTS_DIR not in sys.path:
    sys.path.insert(0, _TESTS_DIR)

from integrity_lanes import (  # noqa: E402
    ALL_GATES_ORDERED,
    CANONICAL_PAPERS,
    FROZEN_BASELINE_SHA256,
    FROZEN_UNUSED_BIB_WAIVERS,
    LANES,
    LANE_ORDER,
    LEGACY_EDITORIAL_WAIVERS,
    PRUNE_DIRS,
    ROOT,
    _check_pdf_float_into_references,
    _extract_pdf_page_lines_uncompressed,
    _self_test_ci4_png_dpi,
    _self_test_ci5_editorial,
    _self_test_ci13_bottleneck_guards,
    check_manuscript_math_coherence,
    check_title_abstract_editorial,
    check_workflow_bottleneck_guards,
    find_files_pruned,
    gate_ci1_manifests,
    gate_ci2_provenance,
    gate_ci3_arxiv_bundles,
    gate_ci4_binary_privacy,
    gate_ci5_latex_bibtex,
    gate_ci6_markdown_links,
    gate_ci7_lean_static_trust,
    gate_ci8_governance_ledgers,
    gate_ci9_code_data_separation,
    gate_ci10_frozen_baselines,
    gate_ci11_cross_paper_seam_parity,
    gate_ci12_universal_lexicon,
    gate_ci13_workflow_release_sync,
    gate_ci14_end_to_end_formalization,
    gate_ci15_correspondence_principle,
    gate_ci16_forbid_unsafe_code,
    git_tracked_files,
    inspect_png_bytes,
    iter_lean_files,
    math_coherence_self_test,
    sha256_bytes,
    sha256_file,
    strip_lean_comments,
    strip_tex_comments,
    sync_provenance_sha256,
    verify_math_pillar_coherence,
)

GateEntry = Tuple[str, str, str, Callable[[], Tuple[bool, str]]]


def run_isolated_gates(entries: Sequence[GateEntry]) -> Tuple[int, List[Tuple[str, str, str, bool, str]]]:
    """Execute each gate inside an independent exception-isolation envelope (zero SPoF)."""
    passed = 0
    results: List[Tuple[str, str, str, bool, str]] = []
    for gid, lane, title, fn in entries:
        try:
            ok, detail = fn()
        except Exception as exc:  # noqa: BLE001 — deliberate per-gate fault isolation
            ok = False
            detail = f"ISOLATED EXCEPTION ({type(exc).__name__}): {exc}"
        if ok:
            passed += 1
        results.append((gid, lane, title, ok, detail))
    return passed, results


def run_orchestrator_self_test() -> Tuple[bool, str]:
    """Verify multi-lane completeness, zero-SPoF exception isolation, CI-4 PNG 300-DPI, CI-5 editorial, CI-13 bottleneck guards, and M1-M12 math controls."""
    # 1. Verify exact 16-gate partition across the 4 lanes (no missing or duplicate gate IDs)
    lane_gids = [gid for lane in LANE_ORDER for gid, _, _ in LANES[lane]]
    ordered_gids = [gid for gid, _, _, _ in ALL_GATES_ORDERED]
    if len(lane_gids) != 16 or set(lane_gids) != set(ordered_gids):
        return False, f"Lane partition mismatch: lanes={lane_gids}, ordered={ordered_gids}"

    # 2. Verify fault isolation: a crashing synthetic gate must NOT abort subsequent gates
    def _boom() -> Tuple[bool, str]:
        raise RuntimeError("simulated single-gate crash")

    def _ok() -> Tuple[bool, str]:
        return True, "sibling gate survived"

    passed, res = run_isolated_gates([
        ("SYN-1", "test", "Simulated crash", _boom),
        ("SYN-2", "test", "Sibling survival", _ok),
    ])
    if passed != 1 or res[0][3] or not res[1][3] or "ISOLATED EXCEPTION" not in res[0][4]:
        return False, f"Fault isolation failed: passed={passed}, res={res}"

    # 3. Verify CI-4 PNG structural/CRC/metadata/300-DPI synthetic controls
    ok_ci4, msg_ci4 = _self_test_ci4_png_dpi()
    if not ok_ci4:
        return False, f"CI-4 PNG self-test failed: {msg_ci4}"

    # 4. Verify CI-5 editorial + PDF float-barrier synthetic controls
    ok_ci5, msg_ci5 = _self_test_ci5_editorial()
    if not ok_ci5:
        return False, f"CI-5 self-test failed: {msg_ci5}"

    # 5. Verify CI-13 workflow bottleneck regression guards
    ok_ci13, msg_ci13 = _self_test_ci13_bottleneck_guards()
    if not ok_ci13:
        return False, f"CI-13 bottleneck self-test failed: {msg_ci13}"

    # 6. Verify M1-M12 mathematical pillar coherence synthetic controls
    ok_mc, msg_mc = math_coherence_self_test()
    if not ok_mc:
        return False, f"Math coherence self-test failed: {msg_mc}"

    return True, f"4 lanes / 16 gates partitioned, zero-SPoF isolation OK, {msg_ci4}, {msg_ci13}, {msg_mc}"


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Morpheus multi-lane repository content-integrity audit.")
    parser.add_argument(
        "--lane",
        choices=["all", *LANE_ORDER],
        default="all",
        help="Run a single fault-isolated component lane or all 4 lanes (default: all).",
    )
    parser.add_argument(
        "--list-lanes",
        action="store_true",
        help="List all component lanes and their assigned CI gates, then exit.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run multi-lane partition, fault-isolation, editorial, and M1-M12 math negative controls.",
    )
    parser.add_argument(
        "--sync-provenance",
        action="store_true",
        help="Refresh stale SHA-256 digests in PROVENANCE.md and MANIFEST.sha256 for non-frozen files only.",
    )
    args = parser.parse_args(argv)

    if args.list_lanes:
        for lane in LANE_ORDER:
            gids = ", ".join(gid for gid, _, _ in LANES[lane])
            print(f"  {lane:12s} -> {gids}")
        return 0

    if args.sync_provenance:
        ok, msg = sync_provenance_sha256()
        print(f"[{'PASS' if ok else 'FAIL'}] Provenance SHA-256 sync: {msg}")
        return 0 if ok else 1

    if args.self_test:
        ok, msg = run_orchestrator_self_test()
        print(f"[{'PASS' if ok else 'FAIL'}] Multi-lane integrity orchestrator self-test: {msg}")
        return 0 if ok else 1

    if args.lane == "all":
        entries: List[GateEntry] = list(ALL_GATES_ORDERED)
        header = f"Running Morpheus {len(entries)}-gate multi-lane content-integrity audit (4 isolated lanes)..."
    else:
        entries = [(gid, args.lane, title, fn) for gid, title, fn in LANES[args.lane]]
        header = f"Running Morpheus content-integrity lane `{args.lane}` ({len(entries)} gates)..."

    print(header)
    passed, results = run_isolated_gates(entries)
    for gid, lane, title, ok, detail in results:
        tag = "PASS" if ok else "FAIL"
        print(f"  [{tag}] {gid} [{lane}] ({title}): {detail}")
    print(f"Summary: {passed}/{len(entries)} content-integrity gates PASS.")
    return 0 if passed == len(entries) else 1


if __name__ == "__main__":
    sys.exit(main())
