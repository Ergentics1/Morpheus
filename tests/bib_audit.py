#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Offline BibTeX structural, identifier, and duplicate-entry validator (SKILLS.md P4/G5).

Zero external dependencies (Python 3.12+ standard library only). Catches malformed DOIs,
malformed arXiv eprints, impossible year-vs-eprint inversions, duplicate keys/DOIs/titles,
missing required venue fields, empty/placeholder values, and unbalanced braces before
submission. Does not replace primary-source author/page/venue verification (NEG-E31(5)).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from typing import Dict, List, Optional, Sequence, Set, Tuple

TESTS_DIR = pathlib.Path(__file__).resolve().parent
if str(TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(TESTS_DIR))

from content_integrity_audit import CANONICAL_PAPERS, ROOT  # noqa: E402

CANONICAL_SOURCES_PATH = ROOT / "data" / "citations" / "canonical_primary_sources.json"

SKIP_TYPES: Set[str] = {"comment", "preamble", "string"}
DOI_RX = re.compile(r"^10\.\d{4,9}/\S+$")
ARXIV_NEW_RX = re.compile(r"^(\d{2})(\d{2})\.\d{4,5}(v\d+)?$")
ARXIV_OLD_RX = re.compile(r"^[a-z-]+(\.[A-Z]{2})?/\d{7}(v\d+)?$")
YEAR_RX = re.compile(r"^(1[4-9]\d{2}|20\d{2})$")
PLACEHOLDER_RX = re.compile(r"^(todo|tbd|xxx+|n/a|\?+|0000|none)$", re.I)

# Strictly non-expanding waiver map for immutable/published baseline .bib quirks (Rules 5 & 11).
# Entries are keyed by repo-relative .bib path -> exact warning signatures waived until revision.
FROZEN_BIB_WAIVERS: Dict[str, Set[str]] = {
    "paper/references.bib": {
        "paper/references.bib: pari: missing year",
        "paper/references.bib: poitou77: malformed year '1976/77'",
    },
    "papers/triadic_wreath_nauru/paper/references.bib": {
        "papers/triadic_wreath_nauru/paper/references.bib: ergentics2026pc: @article missing journal",
    },
    "papers/triadic_3adic_frontier/paper/references.bib": {
        "papers/triadic_3adic_frontier/paper/references.bib: mouraullrich2021: legacy alias for canonical key 'demoura2021lean4'",
        "papers/triadic_3adic_frontier/paper/references.bib: mouraullrich2021: missing canonical doi '10.1007/978-3-030-79876-5_37'",
    },
    "papers/arithmetic_frontiers_closure/paper/references.bib": {
        "papers/arithmetic_frontiers_closure/paper/references.bib: mouraullrich2021: legacy alias for canonical key 'demoura2021lean4'",
    },
    "papers/realquad_x02116_deg8/paper/references.bib": {
        "papers/realquad_x02116_deg8/paper/references.bib: mouraullrich2021: legacy alias for canonical key 'demoura2021lean4'",
        "papers/realquad_x02116_deg8/paper/references.bib: mouraullrich2021: missing canonical doi '10.1007/978-3-030-79876-5_37'",
    },
    "papers/euler_mascheroni_frontier/paper/references.bib": {
        "papers/euler_mascheroni_frontier/paper/references.bib: moura2021: legacy alias for canonical key 'demoura2021lean4'",
        "papers/euler_mascheroni_frontier/paper/references.bib: moura2021: missing canonical doi '10.1007/978-3-030-79876-5_37'",
    },
    "papers/ramanujan_music_in_numbers/paper/references.bib": {
        "papers/ramanujan_music_in_numbers/paper/references.bib: ramanujan1997hcn2: duplicate title (matches ramanujan1915hcn)",
    },
    "papers/horizon_dynamics_meta_analysis/paper/references.bib": {
        "papers/horizon_dynamics_meta_analysis/paper/references.bib: page2021: missing canonical doi '10.1136/bmj.n71'",
    },
}


def load_canonical_source_maps(
    registry_path: pathlib.Path = CANONICAL_SOURCES_PATH,
) -> Tuple[Dict[str, str], Dict[str, str]]:
    """Return (alias_lower -> canonical_key, canonical_or_alias_lower -> expected_doi)."""
    data = json.loads(registry_path.read_text(encoding="utf-8"))
    alias_to_canon: Dict[str, str] = {}
    key_to_doi: Dict[str, str] = {}
    for src in data.get("sources", []):
        canon = str(src["key"]).strip()
        doi = src.get("doi")
        if doi:
            key_to_doi[canon.lower()] = str(doi).strip()
        for alias in src.get("legacy_aliases", []):
            al = str(alias).strip().lower()
            alias_to_canon[al] = canon
            if doi:
                key_to_doi[al] = str(doi).strip()
    return alias_to_canon, key_to_doi


def _strip_bib_comments(src: str) -> str:
    lines: List[str] = []
    for line in src.splitlines():
        stripped = line.lstrip()
        if stripped.startswith("%"):
            continue
        lines.append(line)
    return "\n".join(lines)


def _read_braced(src: str, pos: int, open_ch: str, close_ch: str) -> Tuple[Optional[str], int]:
    if pos >= len(src) or src[pos] != open_ch:
        return None, pos
    depth = 0
    i = pos
    while i < len(src):
        ch = src[i]
        if ch == "\\":
            i += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return src[pos + 1 : i], i + 1
        i += 1
    return None, pos


def _read_quoted(src: str, pos: int) -> Tuple[Optional[str], int]:
    if pos >= len(src) or src[pos] != '"':
        return None, pos
    depth = 0
    i = pos + 1
    while i < len(src):
        ch = src[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        elif ch == '"' and depth == 0:
            return src[pos + 1 : i], i + 1
        i += 1
    return None, pos


def _parse_fields(body: str) -> Tuple[Dict[str, str], List[str]]:
    fields: Dict[str, str] = {}
    errors: List[str] = []
    i, n = 0, len(body)
    while i < n:
        while i < n and body[i] in " \t\r\n,":
            i += 1
        if i >= n:
            break
        m = re.match(r"([A-Za-z][A-Za-z0-9_-]*)\s*=\s*", body[i:])
        if not m:
            snippet = body[i : i + 30].replace("\n", " ")
            errors.append(f"unparseable field near '{snippet}'")
            break
        fname = m.group(1).lower()
        i += m.end()
        parts: List[str] = []
        while i < n:
            while i < n and body[i] in " \t\r\n":
                i += 1
            if i >= n:
                break
            ch = body[i]
            if ch == "{":
                val, nxt = _read_braced(body, i, "{", "}")
                if val is None:
                    errors.append(f"unbalanced braces in field '{fname}'")
                    return fields, errors
                parts.append(val)
                i = nxt
            elif ch == '"':
                val, nxt = _read_quoted(body, i)
                if val is None:
                    errors.append(f"unclosed quote in field '{fname}'")
                    return fields, errors
                parts.append(val)
                i = nxt
            else:
                bm = re.match(r"([A-Za-z0-9_.:/-]+)", body[i:])
                if not bm:
                    errors.append(f"unexpected token in field '{fname}'")
                    return fields, errors
                parts.append(bm.group(1))
                i += bm.end()
            while i < n and body[i] in " \t\r\n":
                i += 1
            if i < n and body[i] == "#":
                i += 1
                continue
            break
        if fname in fields:
            errors.append(f"duplicate field '{fname}'")
        fields[fname] = " ".join(p.strip() for p in parts if p.strip()).strip()
    return fields, errors


def parse_bib(src: str) -> Tuple[List[Tuple[str, str, Dict[str, str]]], List[str]]:
    """Parse BibTeX entries into (entry_type, key, fields) tuples plus syntax errors."""
    text = _strip_bib_comments(src)
    entries: List[Tuple[str, str, Dict[str, str]]] = []
    errors: List[str] = []
    i, n = 0, len(text)
    while i < n:
        at = text.find("@", i)
        if at == -1:
            break
        tm = re.match(r"@([A-Za-z]+)\s*", text[at:])
        if not tm:
            i = at + 1
            continue
        etype = tm.group(1).lower()
        open_pos = at + tm.end()
        if open_pos >= n or text[open_pos] not in "{(":
            errors.append(f"expected '{{' or '(' after @{etype}")
            i = open_pos + 1
            continue
        open_ch = text[open_pos]
        close_ch = "}" if open_ch == "{" else ")"
        inner, end_pos = _read_braced(text, open_pos, open_ch, close_ch)
        if inner is None:
            errors.append(f"unbalanced delimiter in @{etype}")
            break
        i = end_pos
        if etype in SKIP_TYPES:
            continue
        comma = inner.find(",")
        if comma == -1:
            errors.append(f"missing citation key comma in @{etype}")
            continue
        key = inner[:comma].strip()
        if not key:
            errors.append(f"empty citation key in @{etype}")
            continue
        fields, ferrs = _parse_fields(inner[comma + 1 :])
        for fe in ferrs:
            errors.append(f"{key}: {fe}")
        entries.append((etype, key, fields))
    return entries, errors


def _normalize_title(title: str) -> str:
    t = re.sub(r"\\[A-Za-z]+\*?", " ", title)
    t = re.sub(r"[{}\$`~]", "", t)
    t = re.sub(r"[^a-z0-9]+", " ", t.lower()).strip()
    return t


def _first_author_surname(author_field: str) -> str:
    """Extract normalized first-author surname to distinguish distinct-author homonyms."""
    first = re.split(r"\s+and\s+", author_field.strip(), maxsplit=1, flags=re.IGNORECASE)[0]
    first = re.sub(r"\\[A-Za-z]+\*?", " ", first)
    first = re.sub(r"[{}\$`~]", "", first).strip()
    if "," in first:
        surname = first.split(",", 1)[0]
    else:
        parts = first.split()
        surname = parts[-1] if parts else ""
    return re.sub(r"[^a-z0-9]+", "", surname.lower())


def _check_required_fields(etype: str, key: str, fields: Dict[str, str]) -> List[str]:
    errs: List[str] = []
    if not fields.get("author") and not fields.get("editor"):
        errs.append(f"{key}: missing author/editor")
    if not fields.get("title"):
        errs.append(f"{key}: missing title")
    if not fields.get("year") and not fields.get("date"):
        errs.append(f"{key}: missing year")
    if etype == "article" and not fields.get("journal"):
        errs.append(f"{key}: @article missing journal")
    elif etype in ("inproceedings", "incollection") and not fields.get("booktitle"):
        errs.append(f"{key}: @{etype} missing booktitle")
    elif etype == "book" and not fields.get("publisher"):
        errs.append(f"{key}: @book missing publisher")
    elif etype in ("misc", "unpublished", "techreport") and not any(
        fields.get(k) for k in ("eprint", "doi", "url", "howpublished", "institution", "note")
    ):
        errs.append(f"{key}: @{etype} missing locator/venue field")
    return errs


def audit_bib_text(
    src: str,
    label: str = "<bib>",
    alias_to_canon: Optional[Dict[str, str]] = None,
    key_to_doi: Optional[Dict[str, str]] = None,
) -> Tuple[int, List[str]]:
    """Return (entry_count, findings) for a BibTeX source string."""
    if alias_to_canon is None or key_to_doi is None:
        alias_to_canon, key_to_doi = load_canonical_source_maps()
    entries, findings = parse_bib(src)
    seen_keys: Dict[str, str] = {}
    seen_dois: Dict[str, str] = {}
    seen_titles: Dict[Tuple[str, str], str] = {}

    for etype, key, fields in entries:
        lk = key.lower()
        if lk in seen_keys:
            findings.append(f"{key}: duplicate citation key (matches {seen_keys[lk]})")
        seen_keys[lk] = key

        if lk in alias_to_canon:
            findings.append(f"{key}: legacy alias for canonical key '{alias_to_canon[lk]}'")

        findings.extend(_check_required_fields(etype, key, fields))

        for fname, fval in fields.items():
            clean = re.sub(r"\s+", " ", fval).strip()
            if not clean:
                findings.append(f"{key}: empty field '{fname}'")
            elif PLACEHOLDER_RX.match(clean):
                findings.append(f"{key}: placeholder value in field '{fname}': '{clean}'")

        year_val = fields.get("year", "").strip()
        year_int: Optional[int] = None
        if year_val:
            if not YEAR_RX.match(year_val):
                findings.append(f"{key}: malformed year '{year_val}'")
            else:
                year_int = int(year_val)

        doi_val = fields.get("doi", "").strip()
        if doi_val:
            if doi_val.lower().startswith(("http://", "https://", "doi:")):
                findings.append(f"{key}: doi must be bare identifier, not '{doi_val}'")
            elif doi_val.endswith((".", ",", ";")) or not DOI_RX.match(doi_val):
                findings.append(f"{key}: malformed doi '{doi_val}'")
            else:
                ld = doi_val.lower()
                if ld in seen_dois:
                    findings.append(f"{key}: duplicate doi '{doi_val}' (matches {seen_dois[ld]})")
                seen_dois[ld] = key
                exp_doi = key_to_doi.get(lk)
                if exp_doi and ld != exp_doi.lower():
                    findings.append(
                        f"{key}: canonical doi mismatch '{doi_val}' (expected '{exp_doi}')"
                    )
        elif lk in key_to_doi:
            findings.append(f"{key}: missing canonical doi '{key_to_doi[lk]}'")

        eprint = fields.get("eprint", "").strip()
        arch = fields.get("archiveprefix", "").strip().lower()
        if eprint and (not arch or arch == "arxiv"):
            nm = ARXIV_NEW_RX.match(eprint)
            if nm:
                ep_year = 2000 + int(nm.group(1))
                ep_month = int(nm.group(2))
                if not (1 <= ep_month <= 12):
                    findings.append(f"{key}: invalid arXiv month in eprint '{eprint}'")
                if year_int is not None and year_int < ep_year:
                    findings.append(
                        f"{key}: year {year_int} precedes arXiv eprint year {ep_year} ({eprint})"
                    )
            elif not ARXIV_OLD_RX.match(eprint):
                findings.append(f"{key}: malformed arXiv eprint '{eprint}'")

        title = fields.get("title", "")
        nt = _normalize_title(title)
        first_surname = _first_author_surname(fields.get("author", "") or fields.get("editor", ""))
        if len(nt) >= 12:
            tkey = (nt, first_surname)
            if tkey in seen_titles:
                findings.append(f"{key}: duplicate title (matches {seen_titles[tkey]})")
            seen_titles[tkey] = key

    return len(entries), [f"{label}: {msg}" for msg in findings]


def audit_bib_file(path: pathlib.Path, rel_label: Optional[str] = None) -> Tuple[int, List[str]]:
    label = rel_label or str(path.name)
    text = path.read_text(encoding="utf-8")
    count, findings = audit_bib_text(text, label=label)
    waived = FROZEN_BIB_WAIVERS.get(label, set())
    if waived:
        findings = [f for f in findings if f not in waived]
    return count, findings


def check_all_canonical() -> Tuple[bool, str]:
    total_entries = 0
    all_findings: List[str] = []
    for _name, _tex_rel, bib_rel, _tar_rel in CANONICAL_PAPERS:
        count, findings = audit_bib_file(ROOT / bib_rel, rel_label=bib_rel)
        total_entries += count
        all_findings.extend(findings)
    if all_findings:
        return False, "; ".join(all_findings[:8]) + (
            f" (+{len(all_findings) - 8} more)" if len(all_findings) > 8 else ""
        )
    return (
        True,
        f"{len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} .bib files clean "
        f"({total_entries} entries, 0 structural/DOI/eprint/duplicate findings)",
    )


def run_self_test() -> Tuple[bool, str]:
    good = """
@article{smith2024,
  author  = {Smith, Alice and Jones, Bob},
  title   = {Spectral Bounds on Regular Covers},
  journal = {Journal of Analytic Combinatorics},
  year    = {2024},
  volume  = {12},
  pages   = {101--124},
  doi     = {10.1234/jac.2024.012}
}
@article{lee2025,
  author  = {Lee, Dana},
  title   = {Spectral Bounds on Regular Covers},
  journal = {Annals of Discrete Spectra},
  year    = {2025},
  volume  = {7},
  pages   = {1--18}
}
@misc{doe2025,
  author        = {Doe, Carol},
  title         = {Arithmetic Frontiers in Degree Eight},
  year          = {2025},
  eprint        = {2501.01234},
  archivePrefix = {arXiv},
  primaryClass  = {math.NT}
}
"""
    cnt, g_errs = audit_bib_text(good, "good")
    if cnt != 3 or g_errs:
        return False, f"clean control failed: cnt={cnt}, errs={g_errs}"

    neg_cases: List[Tuple[str, str, str]] = [
        (
            "dup_key",
            "@article{k1, author={A}, title={Alpha Beta Gamma}, journal={J}, year={2024}}\n"
            "@article{K1, author={B}, title={Delta Epsilon Zeta}, journal={J}, year={2024}}\n",
            "duplicate citation key",
        ),
        (
            "doi_url_prefix",
            "@article{k1, author={A}, title={Alpha Beta Gamma}, journal={J}, year={2024}, doi={https://doi.org/10.1000/xyz}}\n",
            "bare identifier",
        ),
        (
            "malformed_doi",
            "@article{k1, author={A}, title={Alpha Beta Gamma}, journal={J}, year={2024}, doi={10.1000/xyz.}}\n",
            "malformed doi",
        ),
        (
            "dup_doi",
            "@article{k1, author={A}, title={Alpha Beta Gamma}, journal={J}, year={2024}, doi={10.1000/abc}}\n"
            "@article{k2, author={B}, title={Delta Epsilon Zeta}, journal={J}, year={2025}, doi={10.1000/ABC}}\n",
            "duplicate doi",
        ),
        (
            "bad_eprint",
            "@misc{k1, author={A}, title={Alpha Beta Gamma}, year={2025}, eprint={2513.99999}, archivePrefix={arXiv}}\n",
            "invalid arXiv month",
        ),
        (
            "year_before_eprint",
            "@misc{k1, author={A}, title={Alpha Beta Gamma}, year={2024}, eprint={2509.00001}, archivePrefix={arXiv}}\n",
            "precedes arXiv eprint year",
        ),
        (
            "dup_title",
            "@article{k1, author={Smith, A.}, title={{Spectral Bounds} on Graphs}, journal={J}, year={2024}}\n"
            "@article{k2, author={Smith, A.}, title={spectral bounds on graphs!}, journal={K}, year={2025}}\n",
            "duplicate title",
        ),
        (
            "missing_journal",
            "@article{k1, author={A}, title={Alpha Beta Gamma}, year={2024}}\n",
            "missing journal",
        ),
        (
            "placeholder_field",
            "@article{k1, author={A}, title={Alpha Beta Gamma}, journal={TODO}, year={2024}}\n",
            "placeholder value",
        ),
        (
            "unbalanced_brace",
            "@article{k1, author={A}, title={Alpha Beta, journal={J}, year={2024}\n",
            "unbalanced",
        ),
        (
            "legacy_alias",
            "@inproceedings{mouraullrich2021, author={de Moura, Leonardo and Ullrich, Sebastian}, "
            "title={The Lean 4 Theorem Prover and Programming Language}, booktitle={CADE 28}, "
            "year={2021}, doi={10.1007/978-3-030-79876-5_37}}\n",
            "legacy alias for canonical key 'demoura2021lean4'",
        ),
        (
            "missing_canonical_doi",
            "@article{page2021, author={Page, Matthew J.}, title={The PRISMA 2020 statement}, "
            "journal={BMJ}, year={2021}}\n",
            "missing canonical doi '10.1136/bmj.n71'",
        ),
        (
            "mismatched_canonical_doi",
            "@inproceedings{mathlib2020, author={{The mathlib Community}}, "
            "title={The Lean Mathematical Library}, booktitle={CPP 2020}, "
            "year={2020}, doi={10.1145/0000000.0000000}}\n",
            "canonical doi mismatch",
        ),
    ]
    for name, src, needle in neg_cases:
        _c, errs = audit_bib_text(src, name)
        if not any(needle in e for e in errs):
            return False, f"trap '{name}' missed '{needle}' (got {errs})"
    return True, f"1+{len(neg_cases)} BibTeX controls OK"


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Offline BibTeX structural & identifier auditor.")
    parser.add_argument("--file", type=pathlib.Path, help="Audit a single .bib file.")
    parser.add_argument("--check-all", action="store_true", help="Audit all canonical paper .bib files.")
    parser.add_argument("--self-test", action="store_true", help="Run 1 positive + 13 negative controls.")
    args = parser.parse_args(argv)

    if not (args.file or args.check_all or args.self_test):
        parser.error("Specify at least one of --file, --check-all, or --self-test.")

    ok = True
    if args.self_test:
        st_ok, st_msg = run_self_test()
        print(f"  [{'PASS' if st_ok else 'FAIL'}] BIB self-test: {st_msg}")
        ok = ok and st_ok

    if args.file:
        cnt, findings = audit_bib_file(args.file, rel_label=str(args.file.name))
        if findings:
            print(f"  [FAIL] BIB file {args.file.name} ({cnt} entries): " + "; ".join(findings))
            ok = False
        else:
            print(f"  [PASS] BIB file {args.file.name}: {cnt} entries clean")

    if args.check_all:
        ca_ok, ca_msg = check_all_canonical()
        print(f"  [{'PASS' if ca_ok else 'FAIL'}] BIB canonical sweep: {ca_msg}")
        ok = ok and ca_ok

    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
