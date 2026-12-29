#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""
Morpheus GitHub Actions Cache Hygiene & 8.0 GiB Budget Guard (`tests/cache_hygiene.py`)

Eliminates unbounded GitHub Actions cache accumulation (closed-PR caches, deleted-branch
caches, superseded `main` build caches, and retired cache families) while strictly
preserving the live `main` working set (`elan-linux-v4.36.0`, `mathlib4-v4.36.0-*`,
all 12 active `mathlib4-build-v4.36.0-<slug>-*` caches, latest `lean-core-*`, and
latest `rust-ed2024-*`) and failing loud if active storage exceeds the 8.0 GiB ceiling.

Zero external Python dependencies (Python 3.12+ stdlib only; invokes `gh api`).
License: Apache-2.0.
"""

from __future__ import annotations

import argparse
import datetime
import json
import re
import subprocess
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

GIB = 1024 * 1024 * 1024
DEFAULT_REPO = "Ergentics1/Morpheus"
DEFAULT_MAX_GIB = 8.0

_TRAILING_HEX_HASH_RX = re.compile(r"-[0-9a-f]{32,64}$")
_PULL_REF_RX = re.compile(r"^refs/pull/(\d+)/(?:merge|head)$")
_HEAD_REF_RX = re.compile(r"^refs/heads/(.+)$")
_RETIRED_PREFIXES: Tuple[str, ...] = ("core-companion-lean-",)
_PROTECTED_MAIN_FAMILIES: Tuple[str, ...] = ("elan-toolchain", "mathlib4-packages")


def classify_cache_family(key: str) -> Tuple[str, bool]:
    """Map a GitHub Actions cache key to `(logical_family, is_retired)`."""
    if any(key.startswith(pref) for pref in _RETIRED_PREFIXES):
        return f"retired:{key.split('-', 3)[0]}", True
    if key.startswith("elan-"):
        return "elan-toolchain", False
    if key.startswith("mathlib4-v4.36.0-"):
        return "mathlib4-packages", False
    if key.startswith("mathlib4-build-v4.36.0-"):
        stem = _TRAILING_HEX_HASH_RX.sub("", key)
        return stem, False
    if key.startswith("lean-core-"):
        return "lean-core", False
    if key.startswith("rust-ed2024-"):
        return "rust-ed2024", False
    stem = _TRAILING_HEX_HASH_RX.sub("", key)
    return f"other:{stem}", False


def _parse_iso_utc(ts: Optional[str]) -> datetime.datetime:
    if not ts:
        return datetime.datetime(1970, 1, 1, tzinfo=datetime.timezone.utc)
    norm = ts.strip()
    if norm.endswith("Z"):
        norm = norm[:-1] + "+00:00"
    parsed = datetime.datetime.fromisoformat(norm)
    if parsed.tzinfo is None:
        return parsed.replace(tzinfo=datetime.timezone.utc)
    return parsed.astimezone(datetime.timezone.utc)


def _freshness_sort_key(cache: Dict[str, Any]) -> Tuple[datetime.datetime, datetime.datetime, int]:
    created = _parse_iso_utc(cache.get("created_at"))
    accessed = _parse_iso_utc(cache.get("last_accessed_at") or cache.get("created_at"))
    cid = int(cache.get("id", 0))
    return (max(accessed, created), created, cid)


def plan_cache_pruning(
    caches: Sequence[Dict[str, Any]],
    open_pr_numbers: Set[int],
    live_branches: Set[str],
    target_ref: Optional[str] = None,
    max_gib: float = DEFAULT_MAX_GIB,
    min_age_minutes: float = 0.0,
    now_utc: Optional[datetime.datetime] = None,
) -> Dict[str, Any]:
    """Deterministically partition caches into `keep` and `delete` lists with budget verification."""
    if max_gib <= 0.0:
        raise ValueError(f"max_gib must be positive, got {max_gib}")
    if target_ref is not None:
        norm_ref = target_ref.strip()
        if norm_ref == "refs/heads/main":
            raise ValueError("Refusing bulk --ref wipe on refs/heads/main (main is only deduplicated per family)")
        if not norm_ref:
            raise ValueError("target_ref must be non-empty when specified")
    else:
        norm_ref = None

    now = now_utc or datetime.datetime.now(datetime.timezone.utc)
    keep: List[Dict[str, Any]] = []
    delete: List[Dict[str, Any]] = []

    if norm_ref is not None:
        for c in caches:
            entry = dict(c)
            if c.get("ref") == norm_ref:
                entry["_reason"] = f"target-ref-closed:{norm_ref}"
                delete.append(entry)
            else:
                entry["_reason"] = "outside-target-ref"
                keep.append(entry)
    else:
        grouped_live: Dict[Tuple[str, str], List[Dict[str, Any]]] = {}
        for c in caches:
            ref = str(c.get("ref", ""))
            key = str(c.get("key", ""))
            family, is_retired = classify_cache_family(key)
            entry = dict(c)
            entry["_family"] = family

            if is_retired:
                entry["_reason"] = f"retired-family:{family}"
                delete.append(entry)
                continue

            m_pr = _PULL_REF_RX.match(ref)
            if m_pr:
                pr_num = int(m_pr.group(1))
                if pr_num not in open_pr_numbers:
                    entry["_reason"] = f"closed-pr:{pr_num}"
                    delete.append(entry)
                else:
                    grouped_live.setdefault((ref, family), []).append(entry)
                continue

            m_br = _HEAD_REF_RX.match(ref)
            if m_br:
                branch = m_br.group(1)
                if branch not in live_branches:
                    entry["_reason"] = f"deleted-branch:{branch}"
                    delete.append(entry)
                else:
                    grouped_live.setdefault((ref, family), []).append(entry)
                continue

            entry["_reason"] = "unrecognized-ref-preserved"
            keep.append(entry)

        for (ref, family), items in sorted(grouped_live.items()):
            ordered = sorted(items, key=_freshness_sort_key, reverse=True)
            winner = ordered[0]
            winner["_reason"] = f"latest:{ref}:{family}"
            keep.append(winner)
            for older in ordered[1:]:
                latest_touch = _freshness_sort_key(older)[0]
                age_min = (now - latest_touch).total_seconds() / 60.0
                if min_age_minutes > 0.0 and age_min < min_age_minutes:
                    older["_reason"] = f"grace-window:{age_min:.1f}m<{min_age_minutes:.1f}m"
                    keep.append(older)
                else:
                    older["_reason"] = f"superseded:{ref}:{family}"
                    delete.append(older)

    # Safety invariant: never wipe the sole live copy of a protected main family
    main_before_fams = {
        classify_cache_family(str(c.get("key", "")))[0]
        for c in caches
        if c.get("ref") == "refs/heads/main"
    }
    main_after_fams = {
        classify_cache_family(str(c.get("key", "")))[0]
        for c in keep
        if c.get("ref") == "refs/heads/main"
    }
    for prot in _PROTECTED_MAIN_FAMILIES:
        if prot in main_before_fams and prot not in main_after_fams:
            raise RuntimeError(f"Safety abort: pruning plan would drop protected main cache family '{prot}'")

    bytes_before = sum(int(c.get("size_in_bytes", 0)) for c in caches)
    bytes_delete = sum(int(c.get("size_in_bytes", 0)) for c in delete)
    bytes_after = bytes_before - bytes_delete
    max_bytes = int(max_gib * GIB)

    return {
        "keep": sorted(keep, key=lambda x: (str(x.get("ref", "")), str(x.get("key", "")), int(x.get("id", 0)))),
        "delete": sorted(delete, key=lambda x: int(x.get("id", 0))),
        "count_before": len(caches),
        "count_keep": len(keep),
        "count_delete": len(delete),
        "bytes_before": bytes_before,
        "bytes_delete": bytes_delete,
        "bytes_after": bytes_after,
        "gib_before": bytes_before / GIB,
        "gib_delete": bytes_delete / GIB,
        "gib_after": bytes_after / GIB,
        "max_gib": max_gib,
        "budget_ok": bytes_after <= max_bytes,
    }


def _gh_api_paginated_objects(endpoint: str) -> List[Any]:
    proc = subprocess.run(
        ["gh", "api", "--paginate", endpoint],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh api --paginate {endpoint} failed: {(proc.stderr or proc.stdout).strip()[:300]}")
    raw = proc.stdout
    dec = json.JSONDecoder()
    pos = 0
    objs: List[Any] = []
    while pos < len(raw):
        while pos < len(raw) and raw[pos].isspace():
            pos += 1
        if pos >= len(raw):
            break
        obj, pos = dec.raw_decode(raw, pos)
        objs.append(obj)
    return objs


def fetch_repo_cache_state(repo: str) -> Tuple[List[Dict[str, Any]], Set[int], Set[str]]:
    """Query live caches, open PR numbers, and live branch names via `gh api`."""
    caches: List[Dict[str, Any]] = []
    for page in _gh_api_paginated_objects(f"repos/{repo}/actions/caches?per_page=100"):
        if isinstance(page, dict):
            caches.extend(page.get("actions_caches", []))

    open_prs: Set[int] = set()
    for page in _gh_api_paginated_objects(f"repos/{repo}/pulls?state=open&per_page=100"):
        if isinstance(page, list):
            for pr in page:
                if isinstance(pr, dict) and "number" in pr:
                    open_prs.add(int(pr["number"]))

    live_branches: Set[str] = set()
    for page in _gh_api_paginated_objects(f"repos/{repo}/branches?per_page=100"):
        if isinstance(page, list):
            for br in page:
                if isinstance(br, dict) and "name" in br:
                    live_branches.add(str(br["name"]))

    return caches, open_prs, live_branches


def fetch_cache_usage(repo: str) -> Dict[str, Any]:
    """Compute exact live cache count and size from the strongly-consistent `/actions/caches` listing.

    Avoids false alarms from GitHub's eventually-consistent `/actions/cache/usage` summary
    endpoint, which lags behind bulk `DELETE` operations by tens of seconds.
    """
    caches: List[Dict[str, Any]] = []
    for page in _gh_api_paginated_objects(f"repos/{repo}/actions/caches?per_page=100"):
        if isinstance(page, dict):
            caches.extend(page.get("actions_caches", []))
    return {
        "active_caches_count": len(caches),
        "active_caches_size_in_bytes": sum(int(c.get("size_in_bytes", 0)) for c in caches),
    }


def delete_cache_entry(repo: str, cache_id: int) -> Tuple[bool, str]:
    proc = subprocess.run(
        ["gh", "api", "-X", "DELETE", f"repos/{repo}/actions/caches/{cache_id}"],
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode == 0:
        return True, "deleted"
    msg = (proc.stderr or proc.stdout).strip()
    if "404" in msg or "Not Found" in msg:
        return True, "already-gone"
    return False, msg[:200]


def run_self_test() -> Tuple[bool, str]:
    """Execute 7 deterministic offline controls (CH1-CH7) validating cache pruning & 8.0 GiB budget guard."""
    h1 = "a" * 64
    h2 = "b" * 64
    h3 = "c" * 64
    now = _parse_iso_utc("2026-12-29T08:00:00Z")

    def mk(cid: int, key: str, ref: str, mib: int, cr: str, acc: Optional[str] = None) -> Dict[str, Any]:
        return {
            "id": cid,
            "key": key,
            "ref": ref,
            "size_in_bytes": mib * 1024 * 1024,
            "created_at": cr,
            "last_accessed_at": acc or cr,
        }

    # Synthetic realistic repo cache set
    sample = [
        mk(1, "elan-linux-v4.36.0", "refs/heads/main", 759, "2026-11-28T00:00:00Z", "2026-12-29T07:00:00Z"),
        mk(2, f"mathlib4-v4.36.0-{h1}", "refs/heads/main", 1998, "2026-12-02T00:00:00Z", "2026-12-29T07:00:00Z"),
        mk(3, f"mathlib4-build-v4.36.0-paper15-pc8-{h1}", "refs/heads/main", 11, "2026-12-07T00:00:00Z", "2026-12-29T06:54:00Z"),
        mk(4, f"mathlib4-build-v4.36.0-paper19-cycle-domination-{h1}", "refs/heads/main", 6, "2026-12-26T00:00:00Z", "2026-12-27T00:00:00Z"),
        mk(5, f"mathlib4-build-v4.36.0-paper19-cycle-domination-{h2}", "refs/heads/main", 17, "2026-12-28T18:00:00Z", "2026-12-29T06:54:00Z"),
        mk(6, f"rust-ed2024-release-Linux-{h1}", "refs/heads/main", 32, "2026-12-28T00:00:00Z", "2026-12-28T01:00:00Z"),
        mk(7, f"rust-ed2024-release-Linux-{h2}", "refs/heads/main", 32, "2026-12-29T07:00:00Z", "2026-12-29T07:00:00Z"),
        mk(8, f"lean-core-v4.36.0-{h1}", "refs/heads/main", 70, "2026-12-28T00:00:00Z", "2026-12-29T07:55:00Z"),  # revert hit!
        mk(9, f"lean-core-v4.36.0-{h2}", "refs/heads/main", 70, "2026-12-29T01:00:00Z", "2026-12-29T01:00:00Z"),
        mk(10, f"core-companion-lean-v4.36.0-{h1}", "refs/heads/main", 17, "2026-12-28T00:00:00Z"),
        mk(11, f"rust-ed2024-release-Linux-{h3}", "refs/pull/242/merge", 32, "2026-12-29T05:00:00Z"),
        mk(12, f"rust-ed2024-release-Linux-{h3}", "refs/pull/999/merge", 32, "2026-12-29T07:30:00Z"),
        mk(13, f"rust-ed2024-release-Linux-{h3}", "refs/heads/feat/dead-branch", 32, "2026-12-28T00:00:00Z"),
    ]

    # CH1-CH4: full sweep classification
    plan = plan_cache_pruning(
        sample,
        open_pr_numbers={999},
        live_branches={"main"},
        max_gib=8.0,
        min_age_minutes=0.0,
        now_utc=now,
    )
    keep_ids = {c["id"] for c in plan["keep"]}
    del_ids = {c["id"] for c in plan["delete"]}
    # CH1: closed PR #242 deleted, open PR #999 kept
    assert 11 in del_ids and 12 in keep_ids, f"CH1 failed: keep={keep_ids} del={del_ids}"
    # CH2: deleted branch deleted
    assert 13 in del_ids, f"CH2 failed: del={del_ids}"
    # CH3: latest per main family kept (including revert hit #8 over #9; paper15 #3; paper19 #5 over #4; rust #7 over #6)
    assert keep_ids == {1, 2, 3, 5, 7, 8, 12}, f"CH3 failed: expected {{1,2,3,5,7,8,12}}, got {keep_ids}"
    # CH4: retired core-companion-lean #10 deleted even on main
    assert 10 in del_ids, f"CH4 failed: del={del_ids}"
    assert plan["budget_ok"], f"CH4 budget should pass at {plan['gib_after']:.3f} GiB"

    # CH5: grace window protects recent superseded cache (< 15 min) while pruning older one
    grace_sample = [
        mk(20, f"rust-ed2024-release-Linux-{h1}", "refs/heads/main", 32, "2026-12-29T07:58:00Z"),
        mk(21, f"rust-ed2024-release-Linux-{h2}", "refs/heads/main", 32, "2026-12-29T07:52:00Z"),  # 8m old -> protected
        mk(22, f"rust-ed2024-release-Linux-{h3}", "refs/heads/main", 32, "2026-12-29T06:00:00Z"),  # 120m old -> deleted
    ]
    gplan = plan_cache_pruning(
        grace_sample,
        open_pr_numbers=set(),
        live_branches={"main"},
        min_age_minutes=15.0,
        now_utc=now,
    )
    assert {c["id"] for c in gplan["keep"]} == {20, 21} and {c["id"] for c in gplan["delete"]} == {22}, (
        f"CH5 grace window failed: keep={[c['id'] for c in gplan['keep']]} del={[c['id'] for c in gplan['delete']]}"
    )

    # CH6: > 8.0 GiB loud budget breach detection
    bloated = [mk(30, f"mathlib4-v4.36.0-{h1}", "refs/heads/main", 8300, "2026-12-29T07:00:00Z")]
    bplan = plan_cache_pruning(bloated, open_pr_numbers=set(), live_branches={"main"}, max_gib=8.0, now_utc=now)
    assert not bplan["budget_ok"] and bplan["gib_after"] > 8.0, f"CH6 failed to flag >8.0 GiB bloat: {bplan}"

    # CH7: target_ref scopes strictly to closed PR ref and refuses refs/heads/main bulk wipe
    pr_plan = plan_cache_pruning(sample, open_pr_numbers={999}, live_branches={"main"}, target_ref="refs/pull/242/merge")
    assert {c["id"] for c in pr_plan["delete"]} == {11}, f"CH7 target_ref failed: {pr_plan['delete']}"
    main_ref_blocked = False
    try:
        plan_cache_pruning(sample, open_pr_numbers=set(), live_branches={"main"}, target_ref="refs/heads/main")
    except ValueError:
        main_ref_blocked = True
    assert main_ref_blocked, "CH7 failed to block bulk --ref wipe on refs/heads/main"

    return True, "7/7 cache-hygiene controls (CH1-CH7: closed-PR, dead-branch, main-dedup+revert, retired-family, grace-window, 8.0-GiB-guard, main-wipe-block) PASS"


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Morpheus GitHub Actions Cache Hygiene & 8.0 GiB Budget Guard")
    ap.add_argument("--self-test", action="store_true", help="Run 7 offline unit & negative controls (CH1-CH7)")
    ap.add_argument("--plan", action="store_true", help="Query GitHub API and print keep/delete plan without deleting")
    ap.add_argument("--prune", action="store_true", help="Execute planned cache deletions via GitHub API and verify budget")
    ap.add_argument("--check-budget", action="store_true", help="Check live GitHub Actions cache usage against --max-gib")
    ap.add_argument("--repo", default=DEFAULT_REPO, help=f"GitHub owner/repo (default: {DEFAULT_REPO})")
    ap.add_argument("--ref", default=None, help="Optional single ref (e.g. refs/pull/244/merge) for targeted PR-closed cleanup")
    ap.add_argument("--max-gib", type=float, default=DEFAULT_MAX_GIB, help=f"Loud failure storage ceiling in GiB (default: {DEFAULT_MAX_GIB})")
    ap.add_argument("--min-age-minutes", type=float, default=0.0, help="Grace window in minutes for superseded live-branch caches (default: 0)")
    args = ap.parse_args(argv)

    if args.self_test or not (args.plan or args.prune or args.check_budget):
        ok, msg = run_self_test()
        print(f"[{'PASS' if ok else 'FAIL'}] Morpheus Cache Hygiene Self-Test: {msg}")
        if not ok:
            return 1
        if not (args.plan or args.prune or args.check_budget):
            return 0

    if args.plan or args.prune:
        caches, open_prs, live_branches = fetch_repo_cache_state(args.repo)
        plan = plan_cache_pruning(
            caches=caches,
            open_pr_numbers=open_prs,
            live_branches=live_branches,
            target_ref=args.ref,
            max_gib=args.max_gib,
            min_age_minutes=args.min_age_minutes,
        )
        mode = "PRUNE" if args.prune else "PLAN"
        print(
            f"[{mode}] repo={args.repo} ref={args.ref or 'ALL'} | "
            f"before={plan['count_before']} ({plan['gib_before']:.3f} GiB) -> "
            f"keep={plan['count_keep']} ({plan['gib_after']:.3f} GiB), "
            f"delete={plan['count_delete']} ({plan['gib_delete']:.3f} GiB) | "
            f"budget<={args.max_gib:.2f} GiB: {'OK' if plan['budget_ok'] else 'EXCEEDED'}"
        )
        print("  KEEP summary:")
        for c in plan["keep"]:
            if c.get("ref") == "refs/heads/main" or args.ref is None:
                mib = int(c.get("size_in_bytes", 0)) / (1024 * 1024)
                print(f"    [KEEP] id={c['id']} {mib:7.1f} MiB  ref={c['ref']}  key={c['key'][:72]}  ({c['_reason']})")

        if args.prune:
            deleted_ok = 0
            failed_del: List[str] = []
            for c in plan["delete"]:
                ok_d, detail = delete_cache_entry(args.repo, int(c["id"]))
                if ok_d:
                    deleted_ok += 1
                else:
                    failed_del.append(f"id={c['id']} ({c['key'][:48]}): {detail}")
                    if "403" in detail or "401" in detail or "Resource not accessible" in detail:
                        print(f"::error::Cache delete permission error (aborting fast): {detail}", file=sys.stderr)
                        return 1
            print(f"[PRUNE] Deleted {deleted_ok}/{plan['count_delete']} dead cache entries ({len(failed_del)} errors)")
            if failed_del:
                for err in failed_del[:10]:
                    print(f"::error::Cache delete failed: {err}", file=sys.stderr)
                return 1

        if args.ref is None and not plan["budget_ok"] and not args.prune:
            print(
                f"::error::Planned post-prune cache usage {plan['gib_after']:.3f} GiB exceeds ceiling {args.max_gib:.2f} GiB",
                file=sys.stderr,
            )
            return 1

    if args.check_budget or args.prune:
        usage = fetch_cache_usage(args.repo)
        active_bytes = int(usage.get("active_caches_size_in_bytes", 0))
        active_count = int(usage.get("active_caches_count", 0))
        active_gib = active_bytes / GIB
        if active_gib > args.max_gib:
            print(
                f"::error::GitHub Actions cache usage {active_gib:.3f} GiB ({active_count} entries) "
                f"exceeds loud budget ceiling {args.max_gib:.2f} GiB!",
                file=sys.stderr,
            )
            return 1
        print(
            f"[PASS] GitHub Actions Cache Budget: {active_gib:.3f} GiB / {args.max_gib:.2f} GiB "
            f"({active_count} active entries, {100.0 * active_gib / 10.0:.1f}% of 10 GiB GitHub quota)"
        )

    return 0


if __name__ == "__main__":
    sys.exit(main())
