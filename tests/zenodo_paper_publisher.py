#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Morpheus Per-Paper Zenodo Preprint DOI Publisher & Validator (MIT OR Apache-2.0).

Zero external dependencies (Python 3.12+ standard library only). Implements the
Tier-2 half of Morpheus's Two-Tier DataCite/Zenodo DOI architecture (NEG-E13):

  - Tier 1 (Repository Archive DOI): Root CITATION.cff + GitHub<->Zenodo switch
    archives the full Morpheus multi-paper repository (software/data/proofs).
  - Tier 2 (Standalone Per-Paper Preprint DOIs): Each of the 12 canonical AMS
    LaTeX monographs receives its own independent Zenodo Preprint Concept DOI +
    Version DOI with its own title, clean HTML abstract, keywords, CC-BY-4.0
    license, 3-file asset bundle (PDF + arXiv .tar.gz + zero-.bbl Hexagon .zip),
    and machine-readable `isSupplementedBy` links back to the Morpheus archive.

Security contract (AGENTS.md Rule 3):
  - API tokens are read strictly from environment variables (ZENODO_TOKEN for
    production, ZENODO_SANDBOX_TOKEN for sandbox), never written to disk, logs,
    payloads, or GitHub Step Summaries.

Usage:
    python3 tests/zenodo_paper_publisher.py --self-test
    python3 tests/zenodo_paper_publisher.py --paper euler-mascheroni-frontier --mode dry-run
    python3 tests/zenodo_paper_publisher.py --paper all --env sandbox --mode draft --out-dir zenodo-out
    python3 tests/zenodo_paper_publisher.py --paper euler-mascheroni-frontier --env production --mode publish --out-dir zenodo-out
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import html
import json
import os
import pathlib
import re
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from typing import Any, Dict, List, Optional, Sequence, Tuple

TESTS_DIR = pathlib.Path(__file__).resolve().parent
if str(TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(TESTS_DIR))

from build_hexagon_bundles import (  # noqa: E402
    LEGACY_PAPER_FORMAT_WAIVERS,
    STRICT_FORMAT_CEILING,
    collect_hexagon_sources,
    hexagon_zip_name_from_tar,
    inspect_pdf_cleanliness,
    validate_hexagon_zip,
    write_deterministic_zip,
)
from content_integrity_audit import CANONICAL_PAPERS, ROOT  # noqa: E402

DEFAULT_REGISTRY = ROOT / "data" / "zenodo" / "paper_dois.json"

ZENODO_ENDPOINTS: Dict[str, str] = {
    "sandbox": "https://sandbox.zenodo.org/api",
    "production": "https://zenodo.org/api",
}
TRANSIENT_HTTP_CODES = frozenset({429, 500, 502, 503, 504})
ZENODO_USER_AGENT = "Morpheus-Zenodo-Publisher/1.0 (+https://github.com/Ergentics1/Morpheus)"


def sanitize_zenodo_text(text: str, secret_token: str = "", max_len: int = 450) -> str:
    """Redact any API token, query parameters, and control characters for safe logging."""
    cleaned = str(text)
    if secret_token:
        cleaned = cleaned.replace(secret_token, "[REDACTED]")
    cleaned = re.sub(r"access_token=[^&\s\"']+", "access_token=[REDACTED]", cleaned)
    cleaned = re.sub(r"Bearer\s+[A-Za-z0-9._-]+", "Bearer [REDACTED]", cleaned)
    cleaned = re.sub(r"\?[^\s\"')]+", "", cleaned)
    cleaned = re.sub(r"[\r\n\t]+", " ", cleaned)
    cleaned = re.sub(r"\s{2,}", " ", cleaned).strip()
    if len(cleaned) > max_len:
        cleaned = cleaned[: max_len - 3] + "..."
    return cleaned


def emit_gh_annotation(level: str, title: str, message: str, secret_token: str = "") -> None:
    """Emit a single-line secret-redacted GitHub Actions annotation when running in CI."""
    if os.environ.get("GITHUB_ACTIONS") != "true":
        return
    if level not in ("notice", "warning", "error"):
        raise ValueError(f"Unsupported annotation level: {level!r}")
    safe_title = sanitize_zenodo_text(title, secret_token, max_len=120).replace("::", ":")
    safe_msg = sanitize_zenodo_text(message, secret_token, max_len=450)
    print(f"::{level} title={safe_title}::{safe_msg}", flush=True)


AI_AUTHOR_RX = re.compile(r"\b(Gemini|Grok|Claude|ChatGPT|GPT-?\d|Copilot)\b", re.I)
DOI_RX = re.compile(r"^10\.\d{4,9}/[-._;()/:A-Za-z0-9]+$")
ISO_DATE_RX = re.compile(r"^\d{4}-\d{2}-\d{2}$")
SEMVER_TAG_RX = re.compile(r"^v\d+\.\d+\.\d+$")
PALOMAR_ID_RX = re.compile(r"^PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}$")
PALOMAR_URL_RX = re.compile(
    r"^https://palomar-registry\.org/entry\.html\?id=(PALOMAR-\d{4}-\d{2}-\d{2}-\d{6})(?:&version=\d+)?$"
)
LEAKED_MACRO_RX = re.compile(r"\\")
LOCAL_PATH_RX = re.compile(
    rb"(/home/[A-Za-z0-9._-]+/|/Users/[A-Za-z0-9._-]+/|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\|"
    + b"file:"
    + b"///)"
)

FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x100000001B3
MASK64 = (1 << 64) - 1


def fnv1a64_bytes(data: bytes) -> int:
    h = FNV_OFFSET
    for b in data:
        h ^= b
        h = (h * FNV_PRIME) & MASK64
    return h


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def md5_file(path: pathlib.Path) -> str:
    return hashlib.md5(path.read_bytes(), usedforsecurity=False).hexdigest()


def _strip_tex_comments(tex: str) -> str:
    if "%" not in tex:
        return "\n".join(tex.splitlines())
    out_lines: List[str] = []
    for line in tex.splitlines():
        pct = line.find("%")
        while pct != -1 and pct > 0 and line[pct - 1] == "\\":
            pct = line.find("%", pct + 1)
        out_lines.append(line if pct == -1 else line[:pct])
    return "\n".join(out_lines)


def _replace_braced_cmd(text: str, cmd: str, keep_arg: int = 1, n_args: int = 1) -> str:
    """Replace LaTeX command with balanced brace arguments (1-indexed keep_arg)."""
    token = "\\" + cmd
    if token not in text:
        return text
    out: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        idx = text.find(token, i)
        if idx == -1:
            out.append(text[i:])
            break
        end_cmd = idx + len(token)
        if end_cmd < n and text[end_cmd].isalpha():
            out.append(text[i:end_cmd])
            i = end_cmd
            continue
        # Skip optional [...] argument if present.
        j = end_cmd
        while j < n and text[j] in " \t":
            j += 1
        if j < n and text[j] == "[":
            depth = 1
            j += 1
            while j < n and depth > 0:
                if text[j] == "[":
                    depth += 1
                elif text[j] == "]":
                    depth -= 1
                j += 1
        args: List[str] = []
        ok = True
        for _ in range(n_args):
            while j < n and text[j] in " \t":
                j += 1
            if j >= n or text[j] != "{":
                ok = False
                break
            depth = 1
            j += 1
            start_arg = j
            while j < n and depth > 0:
                if text[j] == "\\" and j + 1 < n:
                    j += 2
                    continue
                if text[j] == "{":
                    depth += 1
                elif text[j] == "}":
                    depth -= 1
                j += 1
            args.append(text[start_arg : j - 1])
        if not ok:
            out.append(text[i:end_cmd])
            i = end_cmd
            continue
        out.append(text[i:idx])
        if 1 <= keep_arg <= len(args):
            out.append(args[keep_arg - 1])
        i = j
    return "".join(out)


_BRACED_STRIP_CMDS: Tuple[str, ...] = (
    "textbf", "emph", "textit", "texttt", "mathrm", "operatorname",
    "mathcal", "mathbb", "mathfrak", "text", "textnormal",
    "tilde", "widetilde", "hat", "widehat", "bar", "overline", "vec", "mathbf",
)
_REF_PAREN_RX = re.compile(
    r"\(\s*(?:Theorem|Proposition|Lemma|Corollary|Section|Remark)[~\s]+\\(?:eq)?ref\{[^}]+\}\s*\)"
)
_REF_CMD_RX = re.compile(r"\\(?:eq)?ref\{[^}]+\}")
_ACCENT_LITERAL_MAP: Tuple[Tuple[str, str], ...] = (
    ("\\'e", "é"), ("\\'E", "É"), ("\\'a", "á"), ("\\'o", "ó"), ("\\'c", "ć"),
    ("\\`e", "è"), ('\\"o', "ö"), ('\\"u', "ü"), ('\\"a', "ä"),
    ("\\H{o}", "ő"), ("\\v{C}", "Č"), ("\\v{c}", "č"),
    ("\\v{S}", "Š"), ("\\v{s}", "š"),
)
_NEGATED_MACRO_RULES: Tuple[Tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\\not\s*\\cong(?![A-Za-z])"), "≇"),
    (re.compile(r"\\not\s*\\equiv(?![A-Za-z])"), "≢"),
    (re.compile(r"\\not\s*\\subset(?![A-Za-z])"), "⊄"),
    (re.compile(r"\\not\s*\\in(?![A-Za-z])"), "∉"),
    (re.compile(r"\\not\s*\\mid(?![A-Za-z])"), "∤"),
    (re.compile(r"\\not\s*\\twoheadrightarrow(?![A-Za-z])"), "↛"),
)
_SIMPLE_WORD_MACRO_MAP: Dict[str, str] = {
    "gamma": "γ", "zeta": "ζ", "pi": "π", "lambda": "λ", "delta": "δ", "sigma": "σ",
    "rho": "ρ", "beta": "β", "alpha": "α", "tau": "τ", "chi": "χ", "mu": "μ",
    "nu": "ν", "xi": "ξ", "kappa": "κ", "eta": "η", "theta": "θ", "phi": "φ",
    "varphi": "φ", "psi": "ψ", "omega": "ω", "varepsilon": "ε", "epsilon": "ε",
    "nabla": "∇", "Delta": "Δ", "Gamma": "Γ", "Lambda": "Λ", "Omega": "Ω",
    "Phi": "Φ", "Psi": "Ψ", "Theta": "Θ", "Sigma": "Σ", "Pi": "Π",
    "infty": "∞", "times": "×", "cdot": "·", "pm": "±", "mp": "∓",
    "le": "≤", "leq": "≤", "ge": "≥", "geq": "≥", "ne": "≠", "neq": "≠",
    "lesssim": "≲", "gtrsim": "≳", "approx": "≈", "sim": "~", "simeq": "≃", "asymp": "≍",
    "cong": "≅", "equiv": "≡", "to": "→", "rightarrow": "→", "Rightarrow": "⇒",
    "leftrightarrow": "↔", "mapsto": "↦", "subsetneq": "⊊", "subset": "⊂", "subseteq": "⊆",
    "supsetneq": "⊋", "supset": "⊃", "supseteq": "⊇", "setminus": " ∖ ",
    "partial": "∂", "ell": "ℓ", "in": "∈", "notin": "∉", "forall": "∀", "exists": "∃",
    "mid": "|", "nmid": "∤", "parallel": "∥", "perp": "⊥", "cap": "∩", "cup": "∪",
    "varnothing": "∅", "oplus": " ⊕ ", "wedge": "∧", "vee": "∨",
    "langle": "⟨", "rangle": "⟩", "lceil": "⌈", "rceil": "⌉", "lfloor": "⌊", "rfloor": "⌋",
    "twoheadrightarrow": "↠", "circ": "°", "dagger": "†", "rtimes": "⋊", "ltimes": "⋉",
    "wr": " ≀ ", "ldots": "...", "dots": "...", "cdots": "···",
    "Q": "Q", "Z": "Z", "R": "R", "N": "N", "C": "C", "F": "F",
    "UTT": "UTT", "GP": "GP", "SU": "SU", "Dic": "Dic", "AGL": "AGL", "PSL": "PSL",
    "PGL": "PGL", "SL": "SL", "Aut": "Aut", "Ein": "Ein", "TV": "TV", "JS": "JS",
    "frP": "P", "frQ": "Q", "frp": "p", "frq": "q", "Ocal": "O", "calO": "O",
    "calC": "C", "calE": "E", "calM": "M", "calS": "S", "Gal": "Gal",
    "Ad": "Ad", "Cay": "Cay", "Ram": "Ram", "dgon": "dgon", "gon": "gon", "sn": "sn",
    "ker": "ker", "dim": "dim", "deg": "deg", "sgn": "sgn",
    "liminf": "lim inf", "limsup": "lim sup", "lim": "lim", "inf": "inf", "sup": "sup",
    "sum": "∑", "prod": "∏", "int": "∫",
    "ln": "ln", "log": "log", "exp": "exp", "cosh": "cosh", "sinh": "sinh", "tanh": "tanh",
    "cos": "cos", "sin": "sin", "sech": "sech", "max": "max", "min": "min",
    "det": "det", "tr": "tr", "Tr": "Tr", "iff": " ⇔ ", "gcd": "gcd", "lcm": "lcm",
    "bmod": " mod ", "left": " ", "right": " ", "quad": " ", "qquad": " ",
}
_SIMPLE_WORD_MACRO_RX = re.compile(
    r"\\(" + "|".join(sorted(_SIMPLE_WORD_MACRO_MAP.keys(), key=len, reverse=True)) + r")(?![A-Za-z])"
)
_STRUCTURAL_MACRO_RULES: Tuple[Tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\\sqrt\s*([0-9])"), r"sqrt(\1)"),
    (re.compile(r"\\sqrt\{([^{}]+)\}"), r"sqrt(\1)"),
    (re.compile(r"\\sqrt\{([^{}]+)\}"), r"sqrt(\1)"),
    (re.compile(r"\\binom\{([^}]+)\}\{([^}]+)\}"), r"C(\1,\2)"),
    (re.compile(r"\\[td]?frac\{([^}]+)\}\{([^}]+)\}"), r"(\1)/(\2)"),
    (re.compile(r"\\[td]?frac\s*([0-9])([0-9])"), r"\1/\2"),
    (re.compile(r"\\tilde\s*([A-Za-z])"), r"\1"),
    (re.compile(r"\\pmod\s*\{([^}]+)\}"), r" (mod \1)"),
    (re.compile(r"\\pmod\s+([A-Za-z0-9^_()]+)"), r" (mod \1)"),
    (re.compile(r"\\[,;:!]"), " "),
    (re.compile(r"\\\|"), "‖"),
    (re.compile(r"\\\{"), "\x00LB\x00"),
    (re.compile(r"\\\}"), "\x00RB\x00"),
    (re.compile(r"\\_"), "_"),
    (re.compile(r"\\%"), "%"),
    (re.compile(r"\\&"), "&"),
    (re.compile(r"\\#"), "#"),
    (re.compile(r"\\\s+"), " "),
)
_PARA_SPLIT_RX = re.compile(r"\n\s*\n")
_WS_RX = re.compile(r"\s+")
_PUNCT_SPACE_RX = re.compile(r"\s+([,.;:)])")
_OPEN_PAREN_SPACE_RX = re.compile(r"\(\s+")
_ABSTRACT_RX = re.compile(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", re.S)
_ORPHAN_SUB_RX = re.compile(r"(?:^|\s|\()_[A-Za-z0-9]+")


def _replace_simple_word_macro(m: re.Match[str]) -> str:
    return _SIMPLE_WORD_MACRO_MAP[m.group(1)]


def clean_latex_to_plain(raw: str) -> str:
    """Convert a LaTeX abstract fragment into crisp UTF-8 prose for DataCite/Zenodo."""
    s = _strip_tex_comments(raw)
    if "\\" in s:
        s = _replace_braced_cmd(s, "texorpdfstring", keep_arg=2, n_args=2)
        s = _replace_braced_cmd(s, "cite", keep_arg=0, n_args=1)
        s = _replace_braced_cmd(s, "label", keep_arg=0, n_args=1)
        if "ref{" in s:
            s = _REF_PAREN_RX.sub("", s)
            s = _REF_CMD_RX.sub("(see manuscript)", s)
        for cmd in _BRACED_STRIP_CMDS:
            s = _replace_braced_cmd(s, cmd, keep_arg=1, n_args=1)
        for pat, rep in _ACCENT_LITERAL_MAP:
            if pat in s:
                s = s.replace(pat, rep)

    # Convert non-breaking spaces and dashes BEFORE inserting '~' for \sim.
    s = s.replace("~", " ").replace("---", " — ").replace("--", "–")

    if "\\" in s:
        if "\\not" in s:
            for rx, rep in _NEGATED_MACRO_RULES:
                s = rx.sub(rep, s)
        s = _SIMPLE_WORD_MACRO_RX.sub(_replace_simple_word_macro, s)
        if "\\" in s:
            for rx, rep in _STRUCTURAL_MACRO_RULES:
                s = rx.sub(rep, s)

    # Strip math/grouping delimiters cleanly; restore literal set braces; do NOT strip unknown \macros.
    s = s.replace("$", "").replace("``", '"').replace("''", '"')
    s = s.replace("{", "").replace("}", "")
    s = s.replace("\x00LB\x00", "{").replace("\x00RB\x00", "}")
    paragraphs = []
    for para in _PARA_SPLIT_RX.split(s.strip()):
        cleaned = _WS_RX.sub(" ", para).strip()
        cleaned = _PUNCT_SPACE_RX.sub(r"\1", cleaned)
        cleaned = _OPEN_PAREN_SPACE_RX.sub("(", cleaned)
        if cleaned:
            paragraphs.append(cleaned)
    return "\n\n".join(paragraphs)


def extract_clean_abstract_html(tex_path: pathlib.Path) -> Tuple[str, str]:
    """Extract and clean a manuscript's LaTeX abstract to plain UTF-8 and safe HTML."""
    tex = tex_path.read_text(encoding="utf-8")
    m = _ABSTRACT_RX.search(tex)
    if not m:
        raise ValueError(f"Missing \\begin{{abstract}}...\\end{{abstract}} in {tex_path}")
    plain = clean_latex_to_plain(m.group(1))
    if len(plain) < 120:
        raise ValueError(f"Extracted abstract unexpectedly short ({len(plain)} chars) in {tex_path}")
    if LEAKED_MACRO_RX.search(plain):
        raise ValueError(f"Leaked raw LaTeX macro in cleaned abstract of {tex_path}")
    orphans = _ORPHAN_SUB_RX.findall(plain)
    if orphans:
        raise ValueError(f"Orphaned subscript(s) {orphans[:3]} from stripped macro in {tex_path}")
    html_desc = "\n".join(f"<p>{html.escape(p)}</p>" for p in plain.split("\n\n"))
    return plain, html_desc


def load_registry(path: pathlib.Path = DEFAULT_REGISTRY) -> Dict[str, Any]:
    if not path.is_file():
        raise ValueError(f"Missing Zenodo DOI registry: {path}")
    obj = json.loads(path.read_text(encoding="utf-8"))
    if obj.get("schema_version") != "1.0.0":
        raise ValueError(f"Unsupported schema_version: {obj.get('schema_version')!r}")
    return obj


def build_zenodo_metadata(
    entry: Dict[str, Any],
    repo_meta: Dict[str, Any],
    all_papers: Optional[Sequence[Dict[str, Any]]] = None,
) -> Dict[str, Any]:
    """Construct and validate a Zenodo Deposit API metadata payload for one paper."""
    slug = str(entry["slug"])
    title = str(entry["title"]).strip()
    author = str(entry["author"]).strip()
    version = str(entry["version"]).strip()
    pub_date = str(entry["publication_date"]).strip()
    msc = str(entry["msc_2020"]).strip()
    keywords = [str(k).strip() for k in entry.get("keywords", []) if str(k).strip()]

    if not title or LEAKED_MACRO_RX.search(title):
        raise ValueError(f"{slug}: invalid or raw-LaTeX title: {title!r}")
    if author not in ("Ergentics", "Ashton Wilson") or AI_AUTHOR_RX.search(author):
        raise ValueError(f"{slug}: sole human authorship violated: {author!r}")
    if not ISO_DATE_RX.match(pub_date):
        raise ValueError(f"{slug}: invalid ISO publication_date: {pub_date!r}")
    if not keywords:
        raise ValueError(f"{slug}: keywords list is empty")
    if len(keywords) > 10:
        raise ValueError(f"{slug}: {len(keywords)} keywords exceeds Hexagon's 10-tag maximum")

    tex_path = ROOT / entry["tex_path"]
    if not tex_path.is_file():
        raise ValueError(f"{slug}: missing tex_path {entry['tex_path']}")
    _plain, desc_html = extract_clean_abstract_html(tex_path)

    repo_doi = str(repo_meta.get("version_doi") or "").strip()
    if not DOI_RX.match(repo_doi):
        raise ValueError(f"Invalid Morpheus repository archive DOI: {repo_doi!r}")
    gh_url = str(repo_meta["github_url"]).rstrip("/")
    rel_tag = str(repo_meta["latest_release_tag"]).strip()
    if not SEMVER_TAG_RX.match(rel_tag):
        raise ValueError(f"Invalid Morpheus latest_release_tag: {rel_tag!r}")
    subpath = str(entry["repo_subpath"]).strip("/")

    palomar_id = entry.get("palomar_id")
    palomar_url = entry.get("palomar_url")
    if (palomar_id is None) != (palomar_url is None):
        raise ValueError(f"{slug}: palomar_id and palomar_url must both be set or both null")
    if palomar_id is not None and palomar_url is not None:
        pid = str(palomar_id).strip()
        purl = str(palomar_url).strip()
        if not PALOMAR_ID_RX.match(pid):
            raise ValueError(f"{slug}: invalid palomar_id: {pid!r}")
        m_purl = PALOMAR_URL_RX.match(purl)
        if not m_purl or m_purl.group(1) != pid:
            raise ValueError(f"{slug}: invalid or mismatched palomar_url {purl!r} for {pid!r}")
        palomar_id, palomar_url = pid, purl

    related: List[Dict[str, str]] = [
        {
            "identifier": repo_doi,
            "relation": "isSupplementedBy",
            "resource_type": "software",
            "scheme": "doi",
        },
        {
            "identifier": f"{gh_url}/tree/{rel_tag}/{subpath}",
            "relation": "isSupplementedBy",
            "resource_type": "software",
            "scheme": "url",
        },
    ]
    seen_rel = {(r["relation"], r["identifier"]) for r in related}

    def _add_rel(identifier: str, relation: str, resource_type: str, scheme: str) -> None:
        key = (relation, identifier)
        if identifier and key not in seen_rel:
            seen_rel.add(key)
            related.append(
                {
                    "identifier": identifier,
                    "relation": relation,
                    "resource_type": resource_type,
                    "scheme": scheme,
                }
            )

    hex_url = entry.get("hexagon_url")
    if hex_url:
        _add_rel(str(hex_url), "isIdenticalTo", "publication-preprint", "url")
    if palomar_url:
        _add_rel(str(palomar_url), "isSupplementedBy", "software", "url")
    for tc_url in entry.get("tauceti_urls", []):
        if str(tc_url).strip():
            _add_rel(str(tc_url).strip(), "isSupplementedBy", "software", "url")
    if entry.get("tauceti_url"):
        _add_rel(str(entry["tauceti_url"]).strip(), "isSupplementedBy", "software", "url")
    if all_papers:
        by_slug_all = {str(p.get("slug", "")): p for p in all_papers}
        for cslug in entry.get("cross_link_slugs", []):
            comp = by_slug_all.get(str(cslug))
            if not comp:
                continue
            comp_doi = str(comp.get("zenodo_version_doi") or "").strip()
            comp_hex = str(comp.get("hexagon_url") or "").strip()
            if comp_doi and DOI_RX.match(comp_doi):
                _add_rel(comp_doi, "references", "publication-preprint", "doi")
            elif comp_hex:
                _add_rel(comp_hex, "references", "publication-preprint", "url")

    palomar_note = (
        f" Palomar Registry Mathlib4 formalization: {palomar_id} ({palomar_url})."
        if palomar_id and palomar_url
        else ""
    )
    if author == "Ashton Wilson":
        notes = (
            f"Part of the Morpheus research program ({entry['paper_id']}, {gh_url}). "
            f"Copyright (c) 2026 Ergentics, LLC. All rights reserved. "
            f"MSC 2020: {msc}. "
            f"Code, formal proofs, calibration data, and SHA-256 provenance archive: "
            f"https://doi.org/{repo_doi}."
            f"{palomar_note}"
        )
    else:
        notes = (
            f"Part of the open-source Morpheus research program ({entry['paper_id']}, {gh_url}). "
            f"MSC 2020: {msc}. "
            f"Code, formal proofs, calibration data, and SHA-256 provenance archive: "
            f"https://doi.org/{repo_doi} (Code Model: MIT; Paper & Data Model: CC BY 4.0)."
            f"{palomar_note}"
        )

    payload = {
        "metadata": {
            "title": title,
            "upload_type": "publication",
            "publication_type": "preprint",
            "publication_date": pub_date,
            "description": desc_html,
            "creators": [{"name": author}],
            "access_right": "open",
            "license": "cc-by-4.0",
            "version": version,
            "language": "eng",
            "keywords": keywords,
            "notes": notes,
            "related_identifiers": related,
        }
    }
    return payload


BUNDLE_POLICIES = ("triad", "pdf-only")
MAX_SINGLE_FILE_BYTES = 100 * 1024 * 1024
MAX_TOTAL_BUNDLE_BYTES = 250 * 1024 * 1024


class SealedFile:
    """Immutable in-memory snapshot of one staged Zenodo upload file (TOCTOU-safe)."""

    def __init__(
        self,
        filename: str,
        raw_bytes: bytes,
        disk_source: Optional[pathlib.Path] = None,
    ) -> None:
        if not filename or "/" in filename or "\\" in filename or ".." in filename:
            raise ValueError(f"E_BUNDLE_POLICY_VIOLATION: invalid staged filename {filename!r}")
        if not raw_bytes:
            raise ValueError(f"E_BUNDLE_POLICY_VIOLATION: empty 0-byte staged file {filename!r}")
        if len(raw_bytes) > MAX_SINGLE_FILE_BYTES:
            raise ValueError(
                f"E_BUNDLE_POLICY_VIOLATION: file {filename!r} exceeds {MAX_SINGLE_FILE_BYTES} bytes"
            )
        self.filename = filename
        self.disk_source = disk_source
        self.raw_bytes = raw_bytes
        self.size = len(raw_bytes)
        self.sha256 = hashlib.sha256(raw_bytes).hexdigest()
        self.md5 = hashlib.md5(raw_bytes, usedforsecurity=False).hexdigest()
        self._fnv64: Optional[int] = None

    @property
    def fnv64(self) -> int:
        if self._fnv64 is None:
            self._fnv64 = fnv1a64_bytes(self.raw_bytes)
        return self._fnv64


class SealedUploadPlan:
    """TOCTOU-sealed upload plan binding registry hash, metadata JSON, and exact file bytes."""

    def __init__(
        self,
        *,
        slug: str,
        paper_id: str,
        version: str,
        policy: str,
        registry_sha256: str,
        payload: Dict[str, Any],
        files: Sequence[SealedFile],
    ) -> None:
        if policy not in BUNDLE_POLICIES:
            raise ValueError(f"E_BUNDLE_POLICY_VIOLATION: unknown policy {policy!r}")
        expected_n = 3 if policy == "triad" else 1
        if len(files) != expected_n:
            raise ValueError(
                f"E_BUNDLE_POLICY_VIOLATION: policy '{policy}' requires {expected_n} file(s), got {len(files)}"
            )
        seen_names: set[str] = set()
        total_bytes = 0
        canonical_json = json.dumps(payload, sort_keys=True, ensure_ascii=False)
        payload_fnv64 = fnv1a64_bytes(canonical_json.encode("utf-8"))
        manifest_lines = [
            f"slug={slug}",
            f"version={version}",
            f"policy={policy}",
            f"reg={registry_sha256}",
            f"payload=0x{payload_fnv64:016x}",
        ]
        for sf in files:
            if sf.filename in seen_names:
                raise ValueError(f"E_BUNDLE_POLICY_VIOLATION: duplicate staged filename {sf.filename!r}")
            seen_names.add(sf.filename)
            total_bytes += sf.size
            manifest_lines.append(
                f"file={sf.filename} size={sf.size} sha256={sf.sha256} md5={sf.md5}"
            )
        if total_bytes > MAX_TOTAL_BUNDLE_BYTES:
            raise ValueError(
                f"E_BUNDLE_POLICY_VIOLATION: total bundle bytes {total_bytes} exceed {MAX_TOTAL_BUNDLE_BYTES}"
            )
        self.slug = slug
        self.paper_id = paper_id
        self.version = version
        self.policy = policy
        self.registry_sha256 = registry_sha256
        self.payload = payload
        self.canonical_json = canonical_json
        self.payload_fnv64 = payload_fnv64
        self.files = tuple(files)
        self.total_bytes = total_bytes
        self.plan_sha256 = hashlib.sha256(("\n".join(manifest_lines) + "\n").encode("utf-8")).hexdigest()

    def verify_no_midrun_mutation(self, registry_path: pathlib.Path) -> None:
        """Re-hash registry and disk source files before transport to catch mid-run TOCTOU edits."""
        cur_reg_sha = sha256_file(registry_path)
        if cur_reg_sha != self.registry_sha256:
            raise ValueError(
                f"E_REGISTRY_DRIFT: registry mutated mid-run "
                f"(sealed={self.registry_sha256[:12]} != live={cur_reg_sha[:12]})"
            )
        for sf in self.files:
            if sf.disk_source is not None:
                live_bytes = sf.disk_source.read_bytes()
                live_sha = hashlib.sha256(live_bytes).hexdigest()
                if len(live_bytes) != sf.size or live_sha != sf.sha256:
                    raise ValueError(
                        f"E_MIDRUN_MUTATION: file '{sf.filename}' changed mid-run "
                        f"(sealed {sf.size}B/{sf.sha256[:12]} != live {len(live_bytes)}B/{live_sha[:12]})"
                    )


def _stage_paper_assets_with_bytes(
    entry: Dict[str, Any],
    staging_dir: pathlib.Path,
    *,
    policy: str = "triad",
) -> List[Tuple[pathlib.Path, bytes, Optional[pathlib.Path]]]:
    """Stage clean assets and return (path, bytes, toctou_disk_source) without double-reading disk."""
    if policy not in BUNDLE_POLICIES:
        raise ValueError(f"E_BUNDLE_POLICY_VIOLATION: unknown bundle policy {policy!r}")
    slug = str(entry["slug"])
    pdf_src = ROOT / entry["pdf_path"]
    if not pdf_src.is_file():
        raise ValueError(f"{slug}: missing paper artifact {pdf_src.relative_to(ROOT)}")
    expected_hex_name = str(entry["hexagon_zip_name"])
    ceiling = LEGACY_PAPER_FORMAT_WAIVERS.get(expected_hex_name, STRICT_FORMAT_CEILING)
    pdf_bytes = pdf_src.read_bytes()
    pdf_errs, _ = inspect_pdf_cleanliness(
        pdf_bytes, str(entry["pdf_path"]), max_dup_keys=int(ceiling["dup_pdf_keys"]), telemetry_mode="none"
    )
    if pdf_errs:
        raise ValueError(f"{slug}: PDF cleanliness check failed: {'; '.join(pdf_errs)}")

    if policy == "pdf-only":
        return [(pdf_src, pdf_bytes, pdf_src)]

    tar_src = ROOT / entry["arxiv_tar_path"]
    tex_rel = str(entry["tex_path"])
    bib_rel = str((pathlib.Path(tex_rel).parent / "references.bib").as_posix())
    tar_rel = str(entry["arxiv_tar_path"])

    if not tar_src.is_file():
        raise ValueError(f"{slug}: missing paper artifact {tar_src.relative_to(ROOT)}")
    if expected_hex_name != hexagon_zip_name_from_tar(tar_rel):
        raise ValueError(f"{slug}: hexagon_zip_name mismatch ({expected_hex_name})")

    paper_stage = staging_dir / slug
    paper_stage.mkdir(parents=True, exist_ok=True)

    hex_zip = paper_stage / expected_hex_name
    hex_files = collect_hexagon_sources(tex_rel, bib_rel, tar_rel)
    write_deterministic_zip(hex_zip, hex_files)
    ok, errs = validate_hexagon_zip(hex_zip)
    if not ok:
        raise ValueError(f"{slug}: Hexagon ZIP validation failed: {errs}")

    return [
        (pdf_src, pdf_bytes, pdf_src),
        (tar_src, tar_src.read_bytes(), tar_src),
        (hex_zip, hex_zip.read_bytes(), None),
    ]


def stage_paper_assets(
    entry: Dict[str, Any],
    staging_dir: pathlib.Path,
    *,
    policy: str = "triad",
) -> List[pathlib.Path]:
    """Stage clean assets for one paper: 3-file 'triad' (PDF + arXiv + Hexagon) or 1-file 'pdf-only'."""
    return [fpath for fpath, _, _ in _stage_paper_assets_with_bytes(entry, staging_dir, policy=policy)]


def seal_upload_plan(
    entry: Dict[str, Any],
    repo_meta: Dict[str, Any],
    all_papers: Sequence[Dict[str, Any]],
    staging_dir: pathlib.Path,
    registry_sha256: str,
    *,
    policy: str = "triad",
) -> SealedUploadPlan:
    """Build metadata, stage assets under `policy`, and freeze immutable in-memory byte snapshots."""
    payload = build_zenodo_metadata(entry, repo_meta, all_papers=all_papers)
    staged = _stage_paper_assets_with_bytes(entry, staging_dir, policy=policy)
    sealed_files = [
        SealedFile(filename=fpath.name, raw_bytes=raw_bytes, disk_source=disk_src)
        for fpath, raw_bytes, disk_src in staged
    ]
    return SealedUploadPlan(
        slug=str(entry["slug"]),
        paper_id=str(entry["paper_id"]),
        version=str(entry["version"]),
        policy=policy,
        registry_sha256=registry_sha256,
        payload=payload,
        files=sealed_files,
    )


class ZenodoClient:
    """Minimal stdlib HTTP client for Zenodo Deposits & Bucket API.

    Safety invariants:
      - Non-idempotent POST endpoints (`create_or_newversion`, `newversion`, `publish`)
        are strictly single-shot (`post_max_attempts == 1`) and NEVER auto-retry,
        eliminating duplicate-deposition creation on response-path timeouts.
      - Default mode is pure fail-loud (`retry_idempotent=False`). Opting into
        `retry_idempotent=True` retries ONLY idempotent GET/PUT/DELETE calls on
        `TRANSIENT_HTTP_CODES` or network errors and emits a redacted `::warning::`.
    """

    def __init__(
        self,
        env: str,
        token: str,
        *,
        retry_idempotent: bool = False,
        idempotent_max_attempts: int = 3,
        post_max_attempts: int = 1,
    ) -> None:
        if env not in ZENODO_ENDPOINTS:
            raise ValueError(f"Unsupported Zenodo environment: {env!r}")
        if not token or not token.strip():
            raise ValueError(f"Missing Zenodo API token for environment '{env}'")
        if post_max_attempts != 1:
            raise ValueError(
                f"E_POST_RETRY_FORBIDDEN: non-idempotent POST max_attempts must be strictly 1, got {post_max_attempts}"
            )
        if not (1 <= idempotent_max_attempts <= 4):
            raise ValueError(f"Invalid idempotent_max_attempts: {idempotent_max_attempts}")
        self.env = env
        self.base = ZENODO_ENDPOINTS[env]
        self._token = token.strip()
        self.post_max_attempts = 1
        self.retry_idempotent = bool(retry_idempotent)
        self.idempotent_max_attempts = int(idempotent_max_attempts)
        self.retry_warnings: List[str] = []

    def _attempts_for(self, method: str, max_attempts: Optional[int]) -> int:
        if method == "POST":
            if max_attempts is not None and max_attempts != 1:
                raise ValueError(
                    f"E_POST_RETRY_FORBIDDEN: POST max_attempts must be strictly 1, got {max_attempts}"
                )
            return 1
        if not self.retry_idempotent:
            return 1
        return max_attempts if max_attempts is not None else self.idempotent_max_attempts

    def _request(
        self,
        method: str,
        url: str,
        *,
        json_body: Optional[Dict[str, Any]] = None,
        raw_bytes: Optional[bytes] = None,
        content_type: Optional[str] = None,
        max_attempts: Optional[int] = None,
    ) -> Tuple[int, Any]:
        headers = {
            "Authorization": f"Bearer {self._token}",
            "User-Agent": ZENODO_USER_AGENT,
            "Accept": "application/json",
        }
        data: Optional[bytes] = None
        if json_body is not None:
            data = json.dumps(json_body, ensure_ascii=False).encode("utf-8")
            headers["Content-Type"] = "application/json"
        elif raw_bytes is not None:
            data = raw_bytes
            headers["Content-Type"] = content_type or "application/octet-stream"
        if not url.startswith(("https://zenodo.org/", "https://sandbox.zenodo.org/")):
            raise ValueError(f"Untrusted Zenodo URL: {url}")
        attempts = self._attempts_for(method, max_attempts)
        safe_url = sanitize_zenodo_text(url, self._token, max_len=240)
        for attempt in range(1, attempts + 1):
            req = urllib.request.Request(url, data=data, headers=headers, method=method)  # noqa: S310
            try:
                with urllib.request.urlopen(req, timeout=120) as resp:  # noqa: S310
                    body = resp.read()
                    parsed = json.loads(body.decode("utf-8")) if body else {}
                    return resp.status, parsed
            except urllib.error.HTTPError as exc:
                err_body = sanitize_zenodo_text(
                    exc.read().decode("utf-8", errors="replace"), self._token, max_len=360
                )
                retryable = (
                    method != "POST"
                    and self.retry_idempotent
                    and exc.code in TRANSIENT_HTTP_CODES
                )
                if retryable and attempt < attempts:
                    retry_after = exc.headers.get("Retry-After") if exc.headers else None
                    delay = float(min(30, int(retry_after))) if retry_after and retry_after.isdigit() else float(2 ** attempt)
                    warn_msg = (
                        f"WARN_IDEMPOTENT_RETRY attempt={attempt}/{attempts} "
                        f"method={method} url={safe_url} http={exc.code} sleep={delay:.0f}s"
                    )
                    self.retry_warnings.append(warn_msg)
                    emit_gh_annotation("warning", "Zenodo Idempotent Retry", warn_msg, self._token)
                    print(f"[RETRY] {warn_msg}", file=sys.stderr, flush=True)
                    time.sleep(delay)
                    continue
                tag = "E_POST_SINGLE_SHOT" if method == "POST" else "E_HTTP_FAIL_LOUD"
                raise RuntimeError(
                    f"{tag}: Zenodo API {method} {safe_url} failed (HTTP {exc.code}): {err_body}"
                ) from exc
            except (urllib.error.URLError, TimeoutError, OSError) as exc:
                err_msg = sanitize_zenodo_text(str(exc), self._token, max_len=300)
                if method != "POST" and self.retry_idempotent and attempt < attempts:
                    delay = float(2 ** attempt)
                    warn_msg = (
                        f"WARN_IDEMPOTENT_RETRY attempt={attempt}/{attempts} "
                        f"method={method} url={safe_url} err={type(exc).__name__} sleep={delay:.0f}s"
                    )
                    self.retry_warnings.append(warn_msg)
                    emit_gh_annotation("warning", "Zenodo Idempotent Retry", warn_msg, self._token)
                    print(f"[RETRY] {warn_msg}", file=sys.stderr, flush=True)
                    time.sleep(delay)
                    continue
                tag = "E_POST_SINGLE_SHOT" if method == "POST" else "E_NET_FAIL_LOUD"
                raise RuntimeError(
                    f"{tag}: Zenodo API {method} {safe_url} failed ({type(exc).__name__}): {err_msg}"
                ) from exc
        raise RuntimeError(f"Zenodo API {method} {safe_url} exhausted retries")

    def create_or_newversion(self, existing_dep_id: Optional[int]) -> Dict[str, Any]:
        if existing_dep_id is None:
            _, dep = self._request("POST", f"{self.base}/deposit/depositions", json_body={}, max_attempts=1)
            return dep
        _, cur = self._request("GET", f"{self.base}/deposit/depositions/{existing_dep_id}")
        if cur.get("submitted") is False:
            dep = cur
        else:
            _, nv = self._request(
                "POST", f"{self.base}/deposit/depositions/{existing_dep_id}/actions/newversion", max_attempts=1
            )
            draft_url = nv.get("links", {}).get("latest_draft")
            if not draft_url:
                raise RuntimeError(f"Zenodo newversion for {existing_dep_id} returned no latest_draft link")
            _, dep = self._request("GET", draft_url)
        for fobj in dep.get("files", []):
            fid = fobj.get("id")
            if fid:
                self._request("DELETE", f"{self.base}/deposit/depositions/{dep['id']}/files/{fid}")
        return dep

    def delete_draft(self, dep_id: int) -> None:
        self._request("DELETE", f"{self.base}/deposit/depositions/{dep_id}")

    def upload_bucket_bytes(
        self, bucket_url: str, filename: str, raw: bytes, expected_md5: str
    ) -> Dict[str, Any]:
        """Upload immutable sealed in-memory bytes and verify Zenodo's wire MD5 digest."""
        target_url = f"{bucket_url.rstrip('/')}/{urllib.parse.quote(filename)}"
        _, res = self._request("PUT", target_url, raw_bytes=raw, content_type="application/octet-stream")
        remote_chk = str(res.get("checksum", ""))
        if remote_chk and remote_chk != f"md5:{expected_md5}":
            raise RuntimeError(
                f"E_WIRE_MD5_MISMATCH: uploading {filename}: local md5:{expected_md5} != remote {remote_chk}"
            )
        return res

    def upload_bucket_file(self, bucket_url: str, file_path: pathlib.Path) -> Dict[str, Any]:
        raw = file_path.read_bytes()
        expected_md5 = hashlib.md5(raw, usedforsecurity=False).hexdigest()
        return self.upload_bucket_bytes(bucket_url, file_path.name, raw, expected_md5)

    def set_metadata(self, dep_id: int, payload: Dict[str, Any]) -> Dict[str, Any]:
        _, res = self._request("PUT", f"{self.base}/deposit/depositions/{dep_id}", json_body=payload)
        return res

    def publish(self, dep_id: int) -> Dict[str, Any]:
        _, res = self._request("POST", f"{self.base}/deposit/depositions/{dep_id}/actions/publish", max_attempts=1)
        return res


def run_self_test(registry_path: pathlib.Path = DEFAULT_REGISTRY) -> Tuple[bool, str]:
    """Run all 6 offline self-test gates (Z1-Z6) with zero network access and zero tokens."""
    reg = load_registry(registry_path)
    papers = reg.get("papers", [])
    repo_meta = reg.get("morpheus_repo_archive", {})

    # Z1: Exact 1-to-1 parity with CANONICAL_PAPERS
    expected_map: Dict[str, Tuple[str, str]] = {}
    for _label, tex_rel, _bib_rel, tar_rel in CANONICAL_PAPERS:
        slug = hexagon_zip_name_from_tar(tar_rel).replace("-hexagon.zip", "")
        expected_map[slug] = (tex_rel, tar_rel)

    seen_slugs: set[str] = set()
    for entry in papers:
        slug = entry["slug"]
        if slug in seen_slugs:
            return False, f"Z1 FAIL: duplicate slug {slug}"
        seen_slugs.add(slug)
        if slug not in expected_map:
            return False, f"Z1 FAIL: unknown slug {slug} not in CANONICAL_PAPERS"
        exp_tex, exp_tar = expected_map[slug]
        if entry["tex_path"] != exp_tex or entry["arxiv_tar_path"] != exp_tar:
            return False, f"Z1 FAIL: path drift on {slug}"
        if entry["pdf_path"] != exp_tex[:-4] + ".pdf":
            return False, f"Z1 FAIL: pdf_path drift on {slug}"
    if seen_slugs != set(expected_map.keys()):
        return False, f"Z1 FAIL: missing papers in registry: {sorted(set(expected_map.keys()) - seen_slugs)}"

    # Z2 + Z3 + Z4 + Z6: Validate payloads, 3-file triad + 1-file pdf-only sealing, TOCTOU, & digests
    payload_hashes_1: List[int] = []
    payload_hashes_2: List[int] = []
    pdf_sha_xor = 0
    pdf_md5_xor = 0
    tar_sha_xor = 0
    tar_md5_xor = 0
    reg_sha = sha256_file(registry_path)
    by_slug_test = {str(p["slug"]): p for p in papers}
    with tempfile.TemporaryDirectory(prefix="morpheus-zenodo-selftest-") as tmp:
        stage_dir = pathlib.Path(tmp)
        for entry in papers:
            p1 = build_zenodo_metadata(entry, repo_meta, all_papers=papers)
            p2 = build_zenodo_metadata(entry, repo_meta, all_papers=papers)
            b1 = json.dumps(p1, sort_keys=True, ensure_ascii=False).encode("utf-8")
            b2 = json.dumps(p2, sort_keys=True, ensure_ascii=False).encode("utf-8")
            if b1 != b2:
                return False, f"Z6 FAIL: nondeterministic metadata JSON on {entry['slug']}"
            payload_hashes_1.append(fnv1a64_bytes(b1))
            payload_hashes_2.append(fnv1a64_bytes(b2))

            md = p1["metadata"]
            if md["upload_type"] != "publication" or md["publication_type"] != "preprint":
                return False, f"Z2 FAIL: {entry['slug']} not publication/preprint"
            if md["license"] != "cc-by-4.0" or md["creators"] != [{"name": entry["author"]}]:
                return False, f"Z2 FAIL: {entry['slug']} license/creator contract mismatch"
            if entry["author"] == "Ashton Wilson":
                if "Ergentics, LLC. All rights reserved." not in md["notes"]:
                    return False, f"Z2 FAIL: {entry['slug']} missing Ergentics, LLC rights notice"
                if any(tok in md["notes"] for tok in ("MIT", "Apache", "CC BY")):
                    return False, f"Z2 FAIL: {entry['slug']} notes must not hardcode MIT/Apache/CC BY licenses"
            rel_ids = {(r["relation"], r["identifier"]) for r in md["related_identifiers"]}
            if ("isSupplementedBy", repo_meta["version_doi"]) not in rel_ids:
                return False, f"Z2 FAIL: {entry['slug']} missing isSupplementedBy repo DOI"
            if entry.get("palomar_url") and ("isSupplementedBy", entry["palomar_url"]) not in rel_ids:
                return False, f"Z2 FAIL: {entry['slug']} missing isSupplementedBy Palomar URL"
            for cslug in entry.get("cross_link_slugs", []):
                comp = by_slug_test.get(str(cslug))
                if comp and comp.get("zenodo_version_doi"):
                    if ("references", str(comp["zenodo_version_doi"])) not in rel_ids:
                        return False, f"Z2 FAIL: {entry['slug']} missing companion DOI cross-link {cslug}"

            plan_triad = seal_upload_plan(entry, repo_meta, papers, stage_dir, reg_sha, policy="triad")
            plan_triad.verify_no_midrun_mutation(registry_path)
            if len(plan_triad.files) != 3:
                return False, f"Z4 FAIL: expected 3 files for {entry['slug']}, got {len(plan_triad.files)}"
            exts = [pathlib.Path(sf.filename).suffix.lower() for sf in plan_triad.files]
            if exts != [".pdf", ".gz", ".zip"]:
                return False, f"Z4 FAIL: unexpected 3-file extensions for {entry['slug']}: {exts}"
            pdf_sha_xor ^= fnv1a64_bytes(plan_triad.files[0].sha256.encode("ascii"))
            pdf_md5_xor ^= fnv1a64_bytes(plan_triad.files[0].md5.encode("ascii"))
            tar_sha_xor ^= fnv1a64_bytes(plan_triad.files[1].sha256.encode("ascii"))
            tar_md5_xor ^= fnv1a64_bytes(plan_triad.files[1].md5.encode("ascii"))

            plan_pdf = seal_upload_plan(entry, repo_meta, papers, stage_dir, reg_sha, policy="pdf-only")
            if len(plan_pdf.files) != 1:
                return False, f"Z4 FAIL: pdf-only expected 1 file for {entry['slug']}"

    # Z5: 18 adversarial & edge-case fault-injection controls (E01-E18, parity with Rust & Swift)
    faults_caught = 0
    bad_ai = copy.deepcopy(papers[0])
    bad_ai["author"] = "Ergentics and Gemini 4 Neon"
    bad_macro = copy.deepcopy(papers[0])
    bad_macro["title"] = r"Title with \texorpdfstring{$x$}{x} leak"
    bad_unmapped = copy.deepcopy(papers[0])
    bad_unmapped["title"] = r"Title with unmapped \calX custom macro"
    bad_date = copy.deepcopy(papers[0])
    bad_date["publication_date"] = "November 2026"
    bad_tags = copy.deepcopy(papers[0])
    bad_tags["keywords"] = [f"tag-{i}" for i in range(11)]
    bad_palomar = copy.deepcopy(papers[0])
    bad_palomar["palomar_id"] = "PALOMAR-2026-12-04-000029"
    bad_palomar["palomar_url"] = "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000102&version=1"
    bad_repo = copy.deepcopy(repo_meta)
    bad_repo["version_doi"] = "not-a-doi"

    def _trap_dirty_pdf() -> None:
        errs, _ = inspect_pdf_cleanliness(b"%PDF-1.5\n1 0 obj<</JavaScript (alert(1))>>endobj\n", "trap.pdf")
        if errs:
            raise ValueError("; ".join(errs))

    def _trap_bad_annotation_level() -> None:
        prev = os.environ.get("GITHUB_ACTIONS")
        os.environ["GITHUB_ACTIONS"] = "true"
        try:
            emit_gh_annotation("debug", "bad", "msg")
        finally:
            if prev is None:
                os.environ.pop("GITHUB_ACTIONS", None)
            else:
                os.environ["GITHUB_ACTIONS"] = prev

    def _trap_toctou_file_mutation() -> None:
        with tempfile.TemporaryDirectory(prefix="morpheus-toctou-py-") as td:
            td_p = pathlib.Path(td)
            r_p = td_p / "paper_dois.json"
            f_p = td_p / "paper.pdf"
            r_p.write_bytes(b'{"schema_version":"1.0.0"}')
            f_p.write_bytes(b"%PDF-1.4\n1 0 obj<<>>endobj\n")
            plan = SealedUploadPlan(
                slug="toctou",
                paper_id="Test",
                version="1.0.0",
                policy="pdf-only",
                registry_sha256=sha256_file(r_p),
                payload={"metadata": {}},
                files=[SealedFile("paper.pdf", f_p.read_bytes(), f_p)],
            )
            f_p.write_bytes(b"%PDF-1.4\n1 0 obj<<>>endobj!\n")
            plan.verify_no_midrun_mutation(r_p)

    def _trap_toctou_registry_drift() -> None:
        with tempfile.TemporaryDirectory(prefix="morpheus-regdrift-py-") as td:
            td_p = pathlib.Path(td)
            r_p = td_p / "paper_dois.json"
            f_p = td_p / "paper.pdf"
            r_p.write_bytes(b'{"schema_version":"1.0.0"}')
            f_p.write_bytes(b"%PDF-1.4\n1 0 obj<<>>endobj\n")
            plan = SealedUploadPlan(
                slug="toctou",
                paper_id="Test",
                version="1.0.0",
                policy="pdf-only",
                registry_sha256=sha256_file(r_p),
                payload={"metadata": {}},
                files=[SealedFile("paper.pdf", f_p.read_bytes(), f_p)],
            )
            r_p.write_bytes(b'{"schema_version":"1.0.0","drifted":true}')
            plan.verify_no_midrun_mutation(r_p)

    def _trap_post_retry_forbidden() -> None:
        ZenodoClient("production", "dummy_token_for_selftest", post_max_attempts=2)

    def _trap_post_method_retry_override() -> None:
        c = ZenodoClient("production", "dummy_token_for_selftest", retry_idempotent=True)
        c._attempts_for("POST", 2)

    def _trap_excessive_files_triad() -> None:
        sf1 = SealedFile("a.pdf", b"%PDF-1.4\n")
        sf2 = SealedFile("b.tar.gz", b"tar")
        sf3 = SealedFile("c.zip", b"zip")
        sf4 = SealedFile("extra.bin", b"extra")
        SealedUploadPlan(
            slug="s", paper_id="p", version="1.0.0", policy="triad",
            registry_sha256="0" * 64, payload={}, files=[sf1, sf2, sf3, sf4],
        )

    def _trap_excessive_files_pdf_only() -> None:
        sf1 = SealedFile("a.pdf", b"%PDF-1.4\n")
        sf2 = SealedFile("b.tar.gz", b"tar")
        SealedUploadPlan(
            slug="s", paper_id="p", version="1.0.0", policy="pdf-only",
            registry_sha256="0" * 64, payload={}, files=[sf1, sf2],
        )

    def _trap_duplicate_filename() -> None:
        sf1 = SealedFile("a.pdf", b"%PDF-1.4\n")
        sf2 = SealedFile("a.pdf", b"%PDF-1.4\n")
        sf3 = SealedFile("c.zip", b"zip")
        SealedUploadPlan(
            slug="s", paper_id="p", version="1.0.0", policy="triad",
            registry_sha256="0" * 64, payload={}, files=[sf1, sf2, sf3],
        )

    def _trap_empty_file() -> None:
        SealedFile("empty.pdf", b"")

    redacted = sanitize_zenodo_text(
        "Bearer tok_secret_123 https://zenodo.org/api/deposit?access_token=tok_secret_123\nline2",
        "tok_secret_123",
    )
    if "tok_secret_123" in redacted or "access_token=" in redacted or "\n" in redacted:
        return False, f"Z5 FAIL: sanitize_zenodo_text leaked sensitive content: {redacted!r}"

    # Verify default ZenodoClient enforces strict single-shot across both POST and PUT unless opted in
    c_default = ZenodoClient("production", "dummy_token_for_selftest")
    if c_default._attempts_for("POST", None) != 1 or c_default._attempts_for("PUT", None) != 1:
        return False, "Z5 FAIL: default ZenodoClient must be strict fail-loud (1 attempt)"
    c_idem = ZenodoClient("production", "dummy_token_for_selftest", retry_idempotent=True, idempotent_max_attempts=3)
    if c_idem._attempts_for("POST", None) != 1 or c_idem._attempts_for("PUT", None) != 3:
        return False, "Z5 FAIL: opt-in retry_idempotent must keep POST=1 and PUT=3"

    for fn in (
        lambda: build_zenodo_metadata(bad_ai, repo_meta),
        lambda: build_zenodo_metadata(bad_macro, repo_meta),
        lambda: build_zenodo_metadata(bad_unmapped, repo_meta),
        lambda: build_zenodo_metadata(bad_date, repo_meta),
        lambda: build_zenodo_metadata(bad_tags, repo_meta),
        lambda: build_zenodo_metadata(bad_palomar, repo_meta),
        lambda: build_zenodo_metadata(papers[0], bad_repo),
        lambda: ZenodoClient("production", ""),
        _trap_dirty_pdf,
        _trap_bad_annotation_level,
        _trap_toctou_file_mutation,
        _trap_toctou_registry_drift,
        _trap_post_retry_forbidden,
        _trap_post_method_retry_override,
        _trap_excessive_files_triad,
        _trap_excessive_files_pdf_only,
        _trap_duplicate_filename,
        _trap_empty_file,
    ):
        try:
            fn()
        except ValueError:
            faults_caught += 1
    if faults_caught != 18:
        return False, f"Z5 FAIL: caught only {faults_caught}/18 adversarial faults"

    xor_digest = 0
    for h in payload_hashes_1:
        xor_digest ^= h
    if payload_hashes_1 != payload_hashes_2:
        return False, "Z6 FAIL: deterministic replay mismatch"

    return (
        True,
        f"6/6 gates PASS ({len(papers)}/{len(papers)} standalone Preprint payloads & sealed triad/pdf-only bundles verified, "
        f"0 SVG/active PDF objects, isSupplementedBy->{repo_meta['version_doi']}, 18/18 negative traps caught, "
        f"payload_xor=0x{xor_digest:016x}, pdf_sha_xor=0x{pdf_sha_xor:016x}, pdf_md5_xor=0x{pdf_md5_xor:016x}, "
        f"tar_sha_xor=0x{tar_sha_xor:016x}, tar_md5_xor=0x{tar_md5_xor:016x})",
    )


def run_benchmark(registry_path: pathlib.Path, iters: int, policy: str) -> None:
    """Run apples-to-apples N-iteration preflight benchmark across all 19 canonical papers."""
    if iters < 1:
        raise ValueError("--bench iterations must be >= 1")
    t0 = time.perf_counter()
    last_px = 0
    last_pmd5 = 0
    last_tmd5 = 0
    papers_per_iter = 0
    bytes_per_iter = 0
    with tempfile.TemporaryDirectory(prefix="morpheus-zenodo-bench-") as tmp:
        stage_dir = pathlib.Path(tmp)
        for _ in range(iters):
            reg_sha = sha256_file(registry_path)
            reg = load_registry(registry_path)
            repo_meta = reg["morpheus_repo_archive"]
            papers = reg["papers"]
            papers_per_iter = len(papers)
            px = 0
            pmd5 = 0
            tmd5 = 0
            btot = 0
            for entry in papers:
                plan = seal_upload_plan(entry, repo_meta, papers, stage_dir, reg_sha, policy=policy)
                plan.verify_no_midrun_mutation(registry_path)
                px ^= plan.payload_fnv64
                pmd5 ^= fnv1a64_bytes(plan.files[0].md5.encode("ascii"))
                if len(plan.files) >= 2:
                    tmd5 ^= fnv1a64_bytes(plan.files[1].md5.encode("ascii"))
                btot += plan.total_bytes
            last_px = px
            last_pmd5 = pmd5
            last_tmd5 = tmd5
            bytes_per_iter = btot
    total_s = time.perf_counter() - t0
    total_ms = total_s * 1000.0
    ms_per_iter = total_ms / float(iters)
    us_per_paper = (ms_per_iter * 1000.0) / float(max(1, papers_per_iter))
    throughput = ((bytes_per_iter * iters) / (1024.0 * 1024.0)) / total_s if total_s > 0 else 0.0
    print(
        f"[BENCH:python] policy={policy} iters={iters} papers={papers_per_iter} "
        f"total_ms={total_ms:.2f} ms_per_iter={ms_per_iter:.2f} us_per_paper={us_per_paper:.1f} "
        f"bytes_per_iter={bytes_per_iter} throughput_mbs={throughput:.2f} "
        f"payload_xor=0x{last_px:016x} pdf_md5_xor=0x{last_pmd5:016x} tar_md5_xor=0x{last_tmd5:016x}"
    )


def format_summary_md(results: List[Dict[str, Any]], env: str, mode: str) -> str:
    lines = [
        f"## Morpheus Per-Paper Zenodo DOI Run (`env={env}`, `mode={mode}`)",
        "",
        "| Paper | Slug | Version | Status | Concept DOI | Version DOI | Draft / Record URL | Files |",
        "| :--- | :--- | :---: | :--- | :--- | :--- | :--- | :---: |",
    ]
    for r in results:
        cdoi = r.get("concept_doi") or "*(not yet published)*"
        vdoi = r.get("version_doi") or "*(not yet published)*"
        zurl = r.get("zenodo_url") or "*(dry-run)*"
        lines.append(
            f"| {r['paper_id']} | `{r['slug']}` | `{r['version']}` | `{r['status']}` | `{cdoi}` | `{vdoi}` | {zurl} | {r['file_count']} |"
        )
    lines.append("")
    return "\n".join(lines)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Morpheus Per-Paper Zenodo Preprint DOI Publisher")
    parser.add_argument("--registry", type=pathlib.Path, default=DEFAULT_REGISTRY)
    parser.add_argument("--paper", default="all", help="Paper slug or 'all'")
    parser.add_argument("--env", choices=("sandbox", "production"), default="sandbox")
    parser.add_argument("--mode", choices=("dry-run", "draft", "publish"), default="dry-run")
    parser.add_argument("--bundle-policy", choices=BUNDLE_POLICIES, default="triad", help="Asset bundle policy ('triad' = PDF+arXiv+Hexagon, 'pdf-only' = compiled PDF only)")
    parser.add_argument("--retry-idempotent", action="store_true", help="Opt-in bounded retries strictly for idempotent GET/PUT/DELETE (mutating POST is always single-shot)")
    parser.add_argument("--bench", type=int, default=0, help="Run N-iteration preflight benchmark across all 19 papers")
    parser.add_argument("--out-dir", type=pathlib.Path, default=None, help="Output directory for staged payloads & updated registry")
    parser.add_argument("--summary-md", type=pathlib.Path, default=None, help="Optional Markdown summary output path (e.g. GITHUB_STEP_SUMMARY)")
    parser.add_argument("--self-test", action="store_true", help="Run 6-gate offline self-test (Z1-Z6) + 18 edge traps (E01-E18)")
    args = parser.parse_args(argv)

    if args.self_test:
        ok, summary = run_self_test(args.registry)
        print(f"[{'PASS' if ok else 'FAIL'}] Zenodo Per-Paper Publisher Self-Test: {summary}")
        return 0 if ok else 1

    if args.bench > 0:
        run_benchmark(args.registry, args.bench, args.bundle_policy)
        return 0

    reg_sha = sha256_file(args.registry)
    reg = load_registry(args.registry)
    repo_meta = reg["morpheus_repo_archive"]
    papers = reg["papers"]
    if args.paper != "all":
        selected = [p for p in papers if p["slug"] == args.paper]
        if not selected:
            known = ", ".join(p["slug"] for p in papers)
            print(f"[ERROR] Unknown paper slug {args.paper!r}. Valid slugs: {known}", file=sys.stderr)
            return 2
    else:
        selected = list(papers)

    client: Optional[ZenodoClient] = None
    active_token = ""
    if args.mode in ("draft", "publish"):
        env_var = "ZENODO_SANDBOX_TOKEN" if args.env == "sandbox" else "ZENODO_TOKEN"
        token = os.environ.get(env_var, "")
        if not token:
            msg = (
                f"Mode '{args.mode}' on '{args.env}' requires environment variable {env_var}. "
                f"Add it in GitHub Repo Settings -> Secrets -> Actions (never commit tokens)."
            )
            emit_gh_annotation("error", "Missing Zenodo Token", msg)
            print(f"[ERROR] {msg}", file=sys.stderr)
            return 3
        active_token = token.strip()
        client = ZenodoClient(args.env, active_token, retry_idempotent=args.retry_idempotent)

    out_dir = args.out_dir or pathlib.Path(tempfile.mkdtemp(prefix="morpheus-zenodo-out-"))
    out_dir.mkdir(parents=True, exist_ok=True)
    payloads_dir = out_dir / "payloads"
    payloads_dir.mkdir(parents=True, exist_ok=True)

    updated_reg = copy.deepcopy(reg)
    by_slug = {p["slug"]: p for p in updated_reg["papers"]}
    results: List[Dict[str, Any]] = []
    web_base = "https://sandbox.zenodo.org" if args.env == "sandbox" else "https://zenodo.org"

    for entry in selected:
        slug = entry["slug"]
        plan = seal_upload_plan(
            entry, repo_meta, papers, out_dir / "staged", reg_sha, policy=args.bundle_policy
        )
        plan.verify_no_midrun_mutation(args.registry)
        (payloads_dir / f"{slug}.zenodo.json").write_text(
            json.dumps(plan.payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        file_summary = [f"{sf.filename} ({sf.size} B, sha256={sf.sha256[:12]}, md5={sf.md5[:12]})" for sf in plan.files]

        if args.mode == "dry-run":
            print(
                f"[DRY-RUN] {entry['paper_id']} ({slug}) v{entry['version']} [policy={plan.policy}, plan={plan.plan_sha256[:16]}]: "
                f"{len(plan.files)} files -> {', '.join(file_summary)}"
            )
            results.append(
                {
                    "paper_id": entry["paper_id"],
                    "slug": slug,
                    "version": entry["version"],
                    "status": "dry_run_ok",
                    "concept_doi": entry.get("zenodo_concept_doi"),
                    "version_doi": entry.get("zenodo_version_doi"),
                    "zenodo_url": None,
                    "file_count": len(plan.files),
                }
            )
            continue

        assert client is not None
        existing_id = entry.get("zenodo_deposition_id") if args.env == "production" else None
        created_fresh = existing_id is None
        dep_id: Optional[int] = None
        try:
            # Final TOCTOU re-check right before initiating mutating single-shot POST.
            plan.verify_no_midrun_mutation(args.registry)
            dep = client.create_or_newversion(existing_id)
            dep_id = int(dep["id"])
            bucket_url = dep["links"]["bucket"]
            initial_prereserved = dep.get("metadata", {}).get("prereserve_doi", {}).get("doi")
            # Validate metadata first so any HTTP 400 fails immediately without uploading files.
            dep = client.set_metadata(dep_id, plan.payload)
            bucket_url = dep.get("links", {}).get("bucket") or bucket_url
            for sf in plan.files:
                client.upload_bucket_bytes(bucket_url, sf.filename, sf.raw_bytes, sf.md5)

            if args.mode == "publish":
                dep = client.publish(dep_id)
                vdoi = dep.get("doi")
                cdoi = dep.get("conceptdoi")
                status = f"published_{args.env}"
                zurl = f"{web_base}/records/{dep_id}"
                if args.env == "production":
                    by_slug[slug]["zenodo_concept_doi"] = cdoi
                    by_slug[slug]["zenodo_version_doi"] = vdoi
                    by_slug[slug]["zenodo_deposition_id"] = dep_id
                    by_slug[slug]["zenodo_status"] = "published"
                print(f"[PUBLISHED:{args.env}] {slug}: version_doi={vdoi} concept_doi={cdoi} id={dep_id} url={zurl}")
                emit_gh_annotation(
                    "notice",
                    f"Zenodo Published ({slug})",
                    f"slug={slug} version={entry['version']} policy={plan.policy} dep_id={dep_id} version_doi={vdoi} concept_doi={cdoi} url={zurl}",
                    active_token,
                )
            else:
                prereserved = dep.get("metadata", {}).get("prereserve_doi", {}).get("doi") or initial_prereserved
                vdoi = prereserved
                cdoi = dep.get("conceptdoi")
                status = f"draft_{args.env}"
                zurl = f"{web_base}/uploads/{dep_id}"
                if args.env == "production":
                    by_slug[slug]["zenodo_deposition_id"] = dep_id
                    by_slug[slug]["zenodo_status"] = "draft"
                print(f"[DRAFT:{args.env}] {slug}: prereserved_doi={prereserved} id={dep_id} url={zurl} (review & publish in Zenodo UI)")
                emit_gh_annotation(
                    "notice",
                    f"Zenodo Draft Ready ({slug})",
                    f"slug={slug} version={entry['version']} policy={plan.policy} dep_id={dep_id} prereserved_doi={prereserved} concept_doi={cdoi} url={zurl}",
                    active_token,
                )
        except (RuntimeError, ValueError, OSError) as exc:
            err_msg = sanitize_zenodo_text(f"{slug}: {exc}", active_token, max_len=450)
            if created_fresh and dep_id is not None:
                try:
                    client.delete_draft(dep_id)
                except (RuntimeError, ValueError, OSError) as cleanup_exc:
                    print(
                        f"[WARN] Cleanup of partial draft {dep_id} failed: {sanitize_zenodo_text(str(cleanup_exc), active_token)}",
                        file=sys.stderr,
                    )
            emit_gh_annotation("error", f"Zenodo API Failure ({slug})", err_msg, active_token)
            print(f"[ERROR] {err_msg}", file=sys.stderr)
            return 1

        results.append(
            {
                "paper_id": entry["paper_id"],
                "slug": slug,
                "version": entry["version"],
                "status": status,
                "concept_doi": cdoi,
                "version_doi": vdoi,
                "zenodo_url": zurl,
                "file_count": len(plan.files),
            }
        )

    updated_path = out_dir / "paper_dois_updated.json"
    updated_path.write_text(json.dumps(updated_reg, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    summary_md = format_summary_md(results, args.env, args.mode)
    if args.summary_md is not None:
        args.summary_md.parent.mkdir(parents=True, exist_ok=True)
        with args.summary_md.open("a", encoding="utf-8") as fh:
            fh.write(summary_md + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
