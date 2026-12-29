#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Morpheus CVE & News-Advisory Watchdog Bot (OSV.dev + CISA KEV).

Keeps Morpheus's security posture from becoming stale by:
  1. Auditing `requirements.txt` against `data/security/cve_watchlist.json` (zero
     untracked packages, zero expired CVE waivers, bounded staleness).
  2. Querying OSV.dev (`https://api.osv.dev/v1/querybatch`) for exact pinned
     PyPI package CVEs and CISA KEV (`known_exploited_vulnerabilities.json`)
     for actively exploited vulnerabilities in the news affecting Morpheus's
     toolchains (Python, Git, OpenSSL, GCC/glibc, LLVM/Clang, Rust, Bubblewrap,
     TeX Live/Ghostscript, OpenJDK, Swift, GitHub Actions).
  3. Emitting a sticky Markdown alert (`<!-- morpheus-cve-watchdog:v1 -->`) for
     the scheduled GitHub Actions bot workflow (`.github/workflows/cve-watchdog.yml`).

Pure Python 3.12 standard library only (`-W error`, zero external packages, zero
`os.environ`, strict hardcoded HTTPS feed allowlist).
"""

from __future__ import annotations

import argparse
from datetime import date, datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
WATCHLIST_PATH = ROOT / "data" / "security" / "cve_watchlist.json"
REQ_PATH = ROOT / "requirements.txt"

ALLOWED_HTTPS_PREFIXES = (
    "https://api.osv.dev/v1/",
    "https://www.cisa.gov/sites/default/files/feeds/",
)
MAX_RESPONSE_BYTES = 16 * 1024 * 1024
REQ_LINE_RE = re.compile(r"^([A-Za-z0-9_.-]+)==([A-Za-z0-9_.+-]+)$")
STICKY_MARKER = "<!-- morpheus-cve-watchdog:v1 -->"


def splitmix64(x: int) -> int:
    x = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = x
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF


def fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h = ((h ^ b) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def parse_requirements(req_text: str) -> dict[str, str]:
    pkgs: dict[str, str] = {}
    for raw in req_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        m = REQ_LINE_RE.match(line)
        if not m:
            raise ValueError(f"unpinned or malformed requirements.txt line: {line!r}")
        pkgs[m.group(1).lower()] = m.group(2)
    return pkgs


def validate_feed_url(url: str) -> None:
    if not isinstance(url, str) or not url.startswith(ALLOWED_HTTPS_PREFIXES):
        raise ValueError(f"disallowed or non-HTTPS advisory feed URL: {url!r}")


def parse_iso_date(s: str) -> date:
    return date.fromisoformat(s.strip())


def audit_watchlist_inventory(
    watchlist: dict[str, Any],
    req_pkgs: dict[str, str],
    today: date,
) -> list[str]:
    errs: list[str] = []
    feeds = watchlist.get("allowed_feed_urls", {})
    for key in ("osv_querybatch", "cisa_kev"):
        url = feeds.get(key, "")
        try:
            validate_feed_url(url)
        except ValueError as exc:
            errs.append(str(exc))

    last_rev_raw = str(watchlist.get("last_reviewed", ""))
    max_stale = int(watchlist.get("max_staleness_days", 90))
    try:
        last_rev = parse_iso_date(last_rev_raw)
        age = (today - last_rev).days
        if age > max_stale:
            errs.append(
                f"cve_watchlist.json is stale: last_reviewed={last_rev_raw} ({age}d > {max_stale}d)"
            )
    except ValueError:
        errs.append(f"invalid last_reviewed date: {last_rev_raw!r}")

    watched_pypi = {str(p).lower() for p in watchlist.get("pypi_packages", [])}
    missing = sorted(set(req_pkgs.keys()) - watched_pypi)
    if missing:
        errs.append(f"untracked requirements.txt packages missing from watchlist: {missing}")

    for w in watchlist.get("waivers", []):
        cve_id = str(w.get("id", "UNKNOWN"))
        exp_raw = str(w.get("expires", ""))
        try:
            exp = parse_iso_date(exp_raw)
            if exp < today:
                errs.append(f"expired CVE waiver for {cve_id}: expires={exp_raw} < {today.isoformat()}")
        except ValueError:
            errs.append(f"invalid waiver expiry date for {cve_id}: {exp_raw!r}")

    return errs


def active_waiver_ids(watchlist: dict[str, Any], today: date) -> set[str]:
    out: set[str] = set()
    for w in watchlist.get("waivers", []):
        exp_raw = str(w.get("expires", ""))
        try:
            if parse_iso_date(exp_raw) >= today:
                out.add(str(w.get("id", "")).upper())
        except ValueError:
            continue
    return out


def evaluate_osv_results(
    req_pkgs: dict[str, str],
    osv_payload: dict[str, Any],
    waived: set[str],
) -> list[dict[str, str]]:
    if not isinstance(osv_payload, dict) or not isinstance(osv_payload.get("results"), list):
        raise ValueError("malformed OSV querybatch JSON payload")
    findings: list[dict[str, str]] = []
    pkg_items = sorted(req_pkgs.items())
    results = osv_payload["results"]
    if len(results) != len(pkg_items):
        raise ValueError(f"OSV results count mismatch: {len(results)} != {len(pkg_items)}")
    for (pkg, ver), entry in zip(pkg_items, results):
        for v in entry.get("vulns", []) if isinstance(entry, dict) else []:
            vid = str(v.get("id", "UNKNOWN")).upper()
            if vid in waived:
                continue
            findings.append(
                {
                    "source": "OSV.dev (PyPI)",
                    "id": vid,
                    "component": f"{pkg}=={ver}",
                    "summary": str(v.get("summary", "Vulnerability reported in OSV.dev"))[:180],
                    "url": f"https://osv.dev/vulnerability/{vid}",
                }
            )
    return findings


def evaluate_cisa_kev(
    watchlist: dict[str, Any],
    kev_payload: dict[str, Any],
    today: date,
    waived: set[str],
) -> list[dict[str, str]]:
    if not isinstance(kev_payload, dict) or not isinstance(kev_payload.get("vulnerabilities"), list):
        raise ValueError("malformed CISA KEV JSON payload")
    lookback = int(watchlist.get("kev_lookback_days", 30))
    watch_terms = watchlist.get("kev_watch_terms", [])
    findings: list[dict[str, str]] = []
    for item in kev_payload["vulnerabilities"]:
        if not isinstance(item, dict):
            continue
        cve_id = str(item.get("cveID", "")).upper()
        if not cve_id or cve_id in waived:
            continue
        added_raw = str(item.get("dateAdded", ""))
        try:
            added = parse_iso_date(added_raw)
        except ValueError:
            continue
        if (today - added).days > lookback:
            continue
        vendor = str(item.get("vendorProject", "")).lower()
        product = str(item.get("product", "")).lower()
        for rule in watch_terms:
            v_kws = [str(k).lower() for k in rule.get("vendor_keywords", [])]
            p_kws = [str(k).lower() for k in rule.get("product_keywords", [])]
            v_hit = any(k in vendor for k in v_kws)
            p_hit = any(k in product for k in p_kws)
            if v_hit and p_hit:
                findings.append(
                    {
                        "source": "CISA KEV (Actively Exploited)",
                        "id": cve_id,
                        "component": f"{rule.get('component')} ({item.get('vendorProject')} / {item.get('product')})",
                        "summary": f"Added {added_raw}: {str(item.get('vulnerabilityName', ''))[:140]}",
                        "url": f"https://nvd.nist.gov/vuln/detail/{cve_id}",
                    }
                )
                break
    return findings


def fetch_json_https(url: str, body: bytes | None = None, timeout: int = 30) -> dict[str, Any]:
    import urllib.request

    validate_feed_url(url)
    headers = {"User-Agent": "Morpheus-CVE-Watchdog/1.0"}
    method = "GET"
    if body is not None:
        headers["Content-Type"] = "application/json"
        method = "POST"
    req = urllib.request.Request(url, data=body, headers=headers, method=method)  # noqa: S310
    with urllib.request.urlopen(req, timeout=timeout) as resp:  # noqa: S310
        raw = resp.read(MAX_RESPONSE_BYTES + 1)
    if len(raw) > MAX_RESPONSE_BYTES:
        raise ValueError(f"advisory payload exceeds {MAX_RESPONSE_BYTES} byte safety ceiling")
    data = json.loads(raw.decode("utf-8"))
    if not isinstance(data, dict):
        raise ValueError("advisory JSON root must be an object")
    return data


def render_report_md(
    today: date,
    req_pkgs: dict[str, str],
    findings: list[dict[str, str]],
) -> str:
    status = "CLEAN (0 active hits)" if not findings else f"ALERT ({len(findings)} finding(s))"
    lines = [
        STICKY_MARKER,
        f"### Morpheus CVE & KEV Watchdog — **{status}**",
        "",
        f"- **Audit Date (UTC):** `{today.isoformat()}`",
        f"- **Tracked PyPI Packages (`requirements.txt`):** `{len(req_pkgs)}`",
        "- **Feeds:** OSV.dev (`api.osv.dev`) + CISA KEV (`cisa.gov` actively exploited in the news)",
        "",
    ]
    if not findings:
        lines.append("No unwaived OSV.dev CVEs or recent CISA KEV advisories affect Morpheus's tracked dependencies or toolchains.")
    else:
        lines.append("| Source | Advisory ID | Component | Summary |")
        lines.append("| :--- | :--- | :--- | :--- |")
        for f in findings:
            lines.append(
                f"| {f['source']} | [`{f['id']}`]({f['url']}) | `{f['component']}` | {f['summary']} |"
            )
    return "\n".join(lines) + "\n"


def run_self_test(emit_json: bool = False) -> int:
    watchlist = json.loads(WATCHLIST_PATH.read_text(encoding="utf-8"))
    req_pkgs = parse_requirements(REQ_PATH.read_text(encoding="utf-8"))
    today = date(2026, 12, 7)

    # Live repo inventory check
    inv_errs = audit_watchlist_inventory(watchlist, req_pkgs, today)
    if inv_errs:
        print(f"[FAIL] repo watchlist inventory check failed: {inv_errs}", file=sys.stderr)
        return 1

    # V01: Synthetic OSV.dev CRITICAL CVE hit detected
    mock_osv_hit = {"results": [{"vulns": [{"id": "GHSA-TEST-0001", "summary": "Critical RCE"}]} if i == 0 else {} for i in range(len(req_pkgs))]}
    f1 = evaluate_osv_results(req_pkgs, mock_osv_hit, set())
    if len(f1) != 1 or f1[0]["id"] != "GHSA-TEST-0001":
        print("[FAIL] V01_OSV_HIT failed", file=sys.stderr)
        return 1

    # V02: Synthetic CISA KEV news hit detected
    mock_kev_hit = {
        "vulnerabilities": [
            {
                "cveID": "CVE-2026-99999",
                "vendorProject": "OpenSSL",
                "product": "OpenSSL",
                "dateAdded": "2026-12-01",
                "vulnerabilityName": "Synthetic Zero-Day KEV Trap",
            }
        ]
    }
    f2 = evaluate_cisa_kev(watchlist, mock_kev_hit, today, set())
    if len(f2) != 1 or f2[0]["id"] != "CVE-2026-99999":
        print("[FAIL] V02_CISA_KEV_HIT failed", file=sys.stderr)
        return 1

    # V03: Expired CVE waiver rejected
    bad_waiver_wl = dict(watchlist, waivers=[{"id": "CVE-2025-0001", "expires": "2026-01-01"}])
    if not audit_watchlist_inventory(bad_waiver_wl, req_pkgs, today):
        print("[FAIL] V03_EXPIRED_WAIVER failed", file=sys.stderr)
        return 1

    # V04: Non-HTTPS / unauthorized feed URL rejected
    for bad_url in ("http://api.osv.dev/v1/querybatch", "https://evil.example/kev.json"):
        try:
            validate_feed_url(bad_url)
            print(f"[FAIL] V04_BAD_FEED_URL accepted {bad_url}", file=sys.stderr)
            return 1
        except ValueError:
            pass

    # V05: Untracked requirements.txt dependency rejected
    extra_pkgs = dict(req_pkgs, evilpkg="1.0.0")
    if not audit_watchlist_inventory(watchlist, extra_pkgs, today):
        print("[FAIL] V05_UNTRACKED_DEP failed", file=sys.stderr)
        return 1

    # V06: Stale watchlist rejected
    stale_wl = dict(watchlist, last_reviewed="2025-01-01")
    if not audit_watchlist_inventory(stale_wl, req_pkgs, today):
        print("[FAIL] V06_STALE_WATCHLIST failed", file=sys.stderr)
        return 1

    # V07: Clean mock advisory payload deterministic receipt
    clean_osv = {"results": [{} for _ in range(len(req_pkgs))]}
    clean_kev = {"vulnerabilities": []}
    if evaluate_osv_results(req_pkgs, clean_osv, set()) or evaluate_cisa_kev(watchlist, clean_kev, today, set()):
        print("[FAIL] V07_CLEAN_NEGATIVE_CONTROL false positive", file=sys.stderr)
        return 1
    rep = render_report_md(today, req_pkgs, [])
    h = hashlib.sha256(rep.encode("utf-8")).digest()
    rxor = splitmix64(int.from_bytes(h[:8], "little"))
    rfnv = fnv1a64(rep.encode("utf-8"))

    # V08: Malformed JSON payload rejected safely
    try:
        evaluate_osv_results(req_pkgs, {"results": "not-a-list"}, set())
        print("[FAIL] V08_MALFORMED_PAYLOAD accepted bad OSV", file=sys.stderr)
        return 1
    except ValueError:
        pass

    if emit_json:
        print(
            json.dumps(
                {
                    "schema": "morpheus.verdict.v1",
                    "engine": "cve_watchdog_py",
                    "language": "Python 3.12",
                    "status": "PASS",
                    "traps_passed": 8,
                    "traps_total": 8,
                    "digest": f"xor=0x{rxor:016x}",
                },
                separators=(",", ":"),
            )
        )
    else:
        print(
            f"[PASS] cve_watchdog self-test: 8/8 traps (V01-V08) + {len(req_pkgs)} PyPI & "
            f"{len(watchlist['kev_watch_terms'])} KEV rules OK (xor=0x{rxor:016x} fnv=0x{rfnv:016x})"
        )
    return 0


def run_live(emit_issue_md: str) -> int:
    watchlist = json.loads(WATCHLIST_PATH.read_text(encoding="utf-8"))
    req_pkgs = parse_requirements(REQ_PATH.read_text(encoding="utf-8"))
    today = datetime.now(timezone.utc).date()

    inv_errs = audit_watchlist_inventory(watchlist, req_pkgs, today)
    if inv_errs:
        for e in inv_errs:
            print(f"[FAIL] Inventory: {e}", file=sys.stderr)
        return 1

    waived = active_waiver_ids(watchlist, today)
    feeds = watchlist["allowed_feed_urls"]

    queries = [
        {"package": {"name": pkg, "ecosystem": "PyPI"}, "version": ver}
        for pkg, ver in sorted(req_pkgs.items())
    ]
    import urllib.error

    osv_body = json.dumps({"queries": queries}).encode("utf-8")
    try:
        osv_data = fetch_json_https(feeds["osv_querybatch"], body=osv_body)
        kev_data = fetch_json_https(feeds["cisa_kev"])
    except (urllib.error.URLError, TimeoutError, ValueError, json.JSONDecodeError) as exc:
        print(f"[FAIL] Advisory feed fetch failed: {exc}", file=sys.stderr)
        return 1

    findings = evaluate_osv_results(req_pkgs, osv_data, waived) + evaluate_cisa_kev(
        watchlist, kev_data, today, waived
    )
    report = render_report_md(today, req_pkgs, findings)
    if emit_issue_md:
        Path(emit_issue_md).write_text(report, encoding="utf-8")
    print(report)
    return 2 if findings else 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Morpheus CVE & CISA KEV Watchdog Bot")
    ap.add_argument("--self-test", action="store_true", help="Run offline 8-trap self-test & inventory check")
    ap.add_argument("--json", action="store_true", help="Emit canonical morpheus.verdict.v1 JSON on stdout")
    ap.add_argument("--inventory", action="store_true", help="Run offline inventory & staleness check")
    ap.add_argument("--live", action="store_true", help="Query live OSV.dev & CISA KEV advisory feeds")
    ap.add_argument("--emit-issue-md", default="", help="Write Markdown report for sticky GitHub issue")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test(emit_json=args.json)
    if args.inventory:
        wl = json.loads(WATCHLIST_PATH.read_text(encoding="utf-8"))
        pkgs = parse_requirements(REQ_PATH.read_text(encoding="utf-8"))
        errs = audit_watchlist_inventory(wl, pkgs, datetime.now(timezone.utc).date())
        if errs:
            for e in errs:
                print(f"[FAIL] {e}", file=sys.stderr)
            return 1
        print(f"[PASS] CVE watchlist inventory clean ({len(pkgs)} PyPI + {len(wl['kev_watch_terms'])} KEV rules)")
        return 0
    if args.live:
        return run_live(args.emit_issue_md)
    return run_self_test(emit_json=args.json)


if __name__ == "__main__":
    raise SystemExit(main())
