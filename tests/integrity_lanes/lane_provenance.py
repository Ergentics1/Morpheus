# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Lane 1 (provenance): Data manifests, PROVENANCE.md SHA-256 locks, Code-vs-Data separation, and frozen baselines."""

from __future__ import annotations

import json
import pathlib
import re
from typing import Callable, Dict, List, Tuple

from .common import (
    FROZEN_BASELINE_SHA256,
    LEGACY_EDITORIAL_WAIVERS,
    ROOT,
    find_files_pruned,
    git_tracked_files,
    sha256_file,
)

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
    row_rx = re.compile(r"^\|\s*`([^`]+)`\s*\|.+?\|\s*`([0-9a-f]{64})`\s*\|")
    rows = 0
    errors: List[str] = []
    for lineno, line in enumerate(prov.read_text(encoding="utf-8").splitlines(), 1):
        m = row_rx.match(line)
        if not m:
            continue
        rel_path, expected = m.group(1), m.group(2)
        rows += 1
        if expected == "0" * 64:
            errors.append(f"PROVENANCE.md:{lineno} forbidden all-zero placeholder SHA-256 for {rel_path}")
            continue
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


def sync_provenance_sha256() -> Tuple[bool, str]:
    """Refresh stale SHA-256 entries in PROVENANCE.md and MANIFEST.sha256 for non-frozen files only.

    Strictly refuses to update any frozen baseline listed in `FROZEN_BASELINE_SHA256` (Rule 5).
    """
    frozen = set(FROZEN_BASELINE_SHA256.keys())
    updated_manifests = 0
    for mf in find_files_pruned(ROOT, "MANIFEST.sha256"):
        orig_lines = mf.read_text(encoding="utf-8").splitlines()
        new_lines: List[str] = []
        changed = False
        for ln in orig_lines:
            m = re.match(r"^([0-9a-f]{64})(\s+\*?)(.+)$", ln.strip())
            if not m:
                new_lines.append(ln)
                continue
            old_hash, sep, rel_target = m.group(1), m.group(2), m.group(3)
            if rel_target in frozen:
                new_lines.append(ln)
                continue
            target = ROOT / rel_target
            if not target.is_file():
                new_lines.append(ln)
                continue
            actual = sha256_file(target)
            if actual != old_hash:
                new_lines.append(f"{actual}{sep}{rel_target}")
                changed = True
                updated_manifests += 1
            else:
                new_lines.append(ln)
        if changed:
            mf.write_text("\n".join(new_lines) + "\n", encoding="utf-8")

    prov = ROOT / "PROVENANCE.md"
    if not prov.is_file():
        return False, "PROVENANCE.md missing"
    row_rx = re.compile(r"^(\|\s*`([^`]+)`\s*\|.+?\|\s*`)([0-9a-f]{64})(`\s*\|.*)$")
    orig_prov = prov.read_text(encoding="utf-8").splitlines()
    new_prov: List[str] = []
    updated_prov = 0
    for line in orig_prov:
        m = row_rx.match(line)
        if not m:
            new_prov.append(line)
            continue
        prefix, rel_path, old_hash, suffix = m.group(1), m.group(2), m.group(3), m.group(4)
        if rel_path in frozen:
            new_prov.append(line)
            continue
        target = ROOT / rel_path
        if not target.is_file():
            new_prov.append(line)
            continue
        actual = sha256_file(target)
        if actual != old_hash:
            new_prov.append(f"{prefix}{actual}{suffix}")
            updated_prov += 1
        else:
            new_prov.append(line)
    if updated_prov:
        prov.write_text("\n".join(new_prov) + "\n", encoding="utf-8")
    return True, f"Synced {updated_manifests} MANIFEST.sha256 entries and {updated_prov} PROVENANCE.md rows (0 frozen baselines touched)"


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


LANE_NAME = "provenance"
LANE_GATES: List[Tuple[str, str, Callable[[], Tuple[bool, str]]]] = [
    ("CI-1", "Data Model MANIFEST.sha256", gate_ci1_manifests),
    ("CI-2", "PROVENANCE.md SHA-256 inventory", gate_ci2_provenance),
    ("CI-9", "Code-vs-Data Model separation", gate_ci9_code_data_separation),
    ("CI-10", "Frozen baseline SHA-256 locks", gate_ci10_frozen_baselines),
]
