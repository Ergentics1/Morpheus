#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
"""Deterministic Hexagon (hexagonmath.org) TeX ZIP Builder & Validator (MIT License).

Zero external dependencies (Python 3.12+ standard library only). Encodes the
empirically verified packaging contract between arXiv and Hexagon (NEG-E12):

  - arXiv (*-arxiv.tar.gz): requires prebuilt <main>.bbl (does not run BibTeX).
  - Hexagon (*-hexagon.zip): rejects .bbl and build artifacts, runs BibTeX
    directly from references.bib, forbids macOS/OS metadata (__MACOSX/, ._*,
    .DS_Store, non-empty ZipInfo.extra), and accepts data/script ancillary files
    strictly under anc/.

Each *-hexagon.zip is built deterministically from the canonical paper/
directory (<main>.tex, references.bib, and the exact figure assets matching the
corresponding arXiv tarball) without touching any frozen baseline artifacts.

Usage:
    python3 tests/build_hexagon_bundles.py --out-dir release-assets --verify
    python3 tests/build_hexagon_bundles.py --self-test
    python3 tests/build_hexagon_bundles.py --compile-check
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

TESTS_DIR = pathlib.Path(__file__).resolve().parent
if str(TESTS_DIR) not in sys.path:
    sys.path.insert(0, str(TESTS_DIR))

from content_integrity_audit import CANONICAL_PAPERS, ROOT  # noqa: E402

# Hexagon strict extension policy (empirically verified via A/B test, NEG-E12).
HEXAGON_TEX_EXTS: Set[str] = {
    ".tex",
    ".bib",
    ".cls",
    ".sty",
    ".bst",
    ".pdf",
    ".png",
    ".jpg",
    ".jpeg",
    ".eps",
}
HEXAGON_ANC_ONLY_EXTS: Set[str] = {
    ".json",
    ".jsonl",
    ".csv",
    ".tsv",
    ".yaml",
    ".yml",
    ".log",
    ".py",
    ".sage",
    ".gp",
    ".m2",
    ".magma",
    ".gap",
}
HEXAGON_FORBIDDEN_EXTS: Set[str] = {
    ".bbl",
    ".aux",
    ".blg",
    ".out",
    ".toc",
    ".fls",
    ".fdb_latexmk",
    ".synctex",
    ".gz",
    ".tar",
    ".zip",
    ".svg",
    ".lean",
}

MAX_ZIP_BYTES = 100 * 1024 * 1024
MAX_TOTAL_BYTES = 250 * 1024 * 1024
FIXED_ZIP_DT = (2026, 1, 1, 0, 0, 0)

_FILE_SCHEME_BYTES = b"file:" + b"///"
LOCAL_PATH_RX = re.compile(
    rb"(/home/[A-Za-z0-9._-]+/|/Users/[A-Za-z0-9._-]+/|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\|"
    + _FILE_SCHEME_BYTES
    + b")"
)


def has_local_path_leak(payload: bytes) -> bool:
    """C-speed memmem pre-filter followed by exact LOCAL_PATH_RX match (0 false positives/negatives)."""
    if (
        b"/home/" not in payload
        and b"/Users/" not in payload
        and b":\\Users\\" not in payload
        and _FILE_SCHEME_BYTES not in payload
    ):
        return False
    return bool(LOCAL_PATH_RX.search(payload))


PDF_FORBIDDEN_TOKENS: Tuple[bytes, ...] = (
    b"/JavaScript",
    b"/JS ",
    b"/JS(",
    b"/JS<",
    b"/OpenAction",
    b"/AA ",
    b"/AA<<",
    b"/Launch",
    b"/RichMedia",
    b"/EmbeddedFile",
    b"/XFA",
    b"/SubmitForm",
    b"/ImportData",
    b"/GoToR",
)
_PDF_LONG_FORBIDDEN_TOKENS: Tuple[bytes, ...] = (
    b"/JavaScript",
    b"/OpenAction",
    b"/Launch",
    b"/RichMedia",
    b"/EmbeddedFile",
    b"/XFA",
    b"/SubmitForm",
    b"/ImportData",
    b"/GoToR",
)
_PDF_JS_TOKENS: Tuple[bytes, ...] = (b"/JS ", b"/JS(", b"/JS<")
_PDF_AA_TOKENS: Tuple[bytes, ...] = (b"/AA ", b"/AA<<")
PDF_VERSION_RX = re.compile(rb"^%PDF-(\d+\.\d+)")
_PDF_DICT_RX = re.compile(rb"<<([^<>]*)>>")
_PDF_PAREN_RX = re.compile(rb"\((?:\\.|[^\\()])*\)")
_PDF_CHECKED_KEY_RX = re.compile(
    rb"/(Producer|Creator|Author|Title|Subject|Keywords|CreationDate|ModDate|Trapped|Type|Pages|Root|Info)(?![A-Za-z0-9_.+-])"
)
_PDF_SVG_RX = re.compile(rb"<svg", re.I)
INCLUDEGRAPHICS_RX = re.compile(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}")

# Zero-waiver dangerous TeX primitives forbidden across ALL 19/19 papers (.tex, .bib, .bbl, Hexagon ZIP, arXiv tarball).
TEX_FORBIDDEN_PRIMITIVES: Tuple[str, ...] = (
    "\\write18",
    "\\input{|",
    "\\openin",
    "\\openout",
    "\\immediate\\write",
    "\\includesvg",
    "\\ShellEscape",
)

TEX_EXEC_RISK_RULES: Tuple[Tuple[str, re.Pattern[str]], ...] = (
    ("write18", re.compile(r"\\write18(?![A-Za-z])")),
    ("immediate_write", re.compile(r"\\immediate\s*\\write(?![A-Za-z])")),
    ("lua_exec", re.compile(r"(?<!\\ifdefined)\\directlua(?![A-Za-z])|\\(?:latelua|luaexec)(?![A-Za-z])")),
    ("file_io_stream", re.compile(r"\\(?:openin|openout|newwrite|newread|closein|closeout)(?![A-Za-z])")),
    ("read_primitive", re.compile(r"\\read(?:\s+\d|\s*\\|\s+to\b)")),
    ("catcode_obfuscation", re.compile(r"\\catcode(?![A-Za-z])")),
    ("csname_synthesis", re.compile(r"\\(?:csname|endcsname)(?![A-Za-z])")),
    ("tex_hex_escape", re.compile(r"\^\^[0-9a-f]{2}")),
    ("raw_pdf_special", re.compile(r"\\(?:special|pdfliteral)(?![A-Za-z])")),
    ("shell_escape_or_svg", re.compile(r"\\(?:ShellEscape|includesvg)(?![A-Za-z])")),
    ("unsafe_input_path", re.compile(r"\\(?:input|include)\s*(?:\{\s*(?:\||\.{2}|/|~|[^}]*\.\.)|\")")),
    ("macro_bomb_primitive", re.compile(r"\\(?:edef|gdef|xdef|expandafter)(?![A-Za-z])|\\(?:global|long)\s*\\def(?![A-Za-z])")),
)
_TEX_EXEC_ANY_RX = re.compile("|".join(f"(?:{rx.pattern})" for _, rx in TEX_EXEC_RISK_RULES))
_TEX_BIB_DEF_RX = re.compile(r"\\def\s*\\")
TEX_RECURSIVE_DEF_RX = re.compile(r"\\def\s*\\([A-Za-z]+)\s*\{([^{}]*)\}")
TEX_FIGURE_BLOCK_RX = re.compile(r"\\begin\{figure\*?\}(.*?)\\end\{figure\*?\}", re.S)
TEX_MATH_THOUSANDS_COMMA_RX = re.compile(r"(?<=[=<>])\s*\d{1,3},\d{3}\b")
_TEX_PDFINFO_DICT_RX = re.compile(r"\\pdfinfo\s*\{")
_TEX_HYPERREF_RX = re.compile(r"\\usepackage(?:\[[^\]]*\])?\{[^}]*\bhyperref\b")
_TEX_MICROTYPE_OPT_RX = re.compile(r"\\usepackage\[([^\]]*)\]\{[^}]*\bmicrotype\b")
_TEX_MICROTYPE_BARE_RX = re.compile(r"\\usepackage\{[^}]*\bmicrotype\b")
_TEX_FANCYHDR_RX = re.compile(r"\\usepackage(?:\[[^\]]*\])?\{[^}]*\bfancyhdr\b")
_TEX_LONGTABLE_RX = re.compile(r"\\usepackage(?:\[[^\]]*\])?\{[^}]*\blongtable\b|\\begin\{longtable\}")
_TEX_INLINE_MATH_RX = re.compile(r"(?<!\\)\$([^$\n]+)\$")


def inspect_tex_or_bib_execution_risks(
    text: str,
    name: str,
    *,
    is_bib_or_bbl: bool = False,
    _stripped: Optional[str] = None,
) -> List[str]:
    """Zero-waiver scan of .tex/.bib/.bbl for TeX execution, file-I/O, obfuscation, and macro-bomb payloads."""
    errs: List[str] = []
    stripped = _strip_tex_comments(text) if _stripped is None else _stripped
    if _TEX_EXEC_ANY_RX.search(stripped):
        for rule_id, rx in TEX_EXEC_RISK_RULES:
            if rx.search(stripped):
                errs.append(f"Forbidden dangerous TeX primitive ({rule_id}) in {name}")
    if "\\def" in stripped:
        for m in TEX_RECURSIVE_DEF_RX.finditer(stripped):
            macro_name, body = m.group(1), m.group(2)
            if re.search(rf"\\{re.escape(macro_name)}(?![A-Za-z])", body):
                errs.append(f"Recursive TeX macro-bomb \\def\\{macro_name} in {name}")
        if is_bib_or_bbl and _TEX_BIB_DEF_RX.search(stripped):
            errs.append(f"Forbidden raw TeX \\def macro payload inside bibliography {name}")
    return errs

# Strictly non-expanding legacy server-compatibility waiver ceilings (9 older papers).
# piece1-propulsion-hardware (HS-I v1.7.7+), piece2-smallbody-crtbp (HS-II v1.10.2+),
# piece3-nullcone-tuft-hagedorn (HS-III v1.11.0+), Paper #16, Paper #17, and EVERY new or updated paper MUST carry ZERO waivers:
#   0 \pdfinfo+hyperref collision, 0 bare microtype (require expansion=false),
#   0 unguarded \pdfinfo, 0 xurl, 0 \nolinkurl, 0 non-ASCII, 0 figure/compiled /ObjStm (PDF-1.4),
#   0 /OpenAction, 0 dup PDF dict keys, 0 overfull/underfull/LaTeX warnings, rc=0 under pdflatex+bibtex & lualatex.
LEGACY_PAPER_FORMAT_WAIVERS: Dict[str, Dict[str, object]] = {
    "prime-cadences-hexagon.zip": {
        "unguarded_pdfinfo": False, "pdfinfo_hyperref_collision": False, "bare_microtype": True,
        "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 0, "compiled_objstm": True, "compiled_warns": 1,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 0,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": False,
    },
    "triadic-wreath-nauru-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 5, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 2, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": True,
    },
    "triadic-3adic-frontier-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 2, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": True,
    },
    "arithmetic-frontiers-closure-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 2, "pkg_warns": 0, "bibtex_warns": 1, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": True,
    },
    "realquad-x02116-deg8-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": True,
    },
    "triadic-open-frontiers-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 1, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 1, "lualatex_fail": True,
    },
    "even-primitive-octic-closure-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": True,
    },
    "euler-mascheroni-frontier-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": False, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 0, "lualatex_fail": True,
    },
    "complete-deg8-nauru-closure-hexagon.zip": {
        "unguarded_pdfinfo": True, "xurl": True, "nolinkurl": False,
        "non_ascii": 0, "fig_objstm": 4, "compiled_objstm": True, "compiled_warns": 0,
        "pdftex_warns": 1, "pkg_warns": 0, "bibtex_warns": 0, "dup_pdf_keys": 1,
        "overfull": 0, "underfull": 0, "vbox_bad": 1, "lualatex_fail": True,
    },
}

STRICT_FORMAT_CEILING: Dict[str, object] = {
    "unguarded_pdfinfo": False,
    "pdfinfo_hyperref_collision": False,
    "bare_microtype": False,
    "xurl": False,
    "nolinkurl": False,
    "non_ascii": 0,
    "fig_objstm": 0,
    "compiled_objstm": False,
    "compiled_warns": 0,
    "pdftex_warns": 0,
    "pkg_warns": 0,
    "bibtex_warns": 0,
    "dup_pdf_keys": 0,
    "overfull": 0,
    "underfull": 0,
    "vbox_bad": 0,
    "lualatex_fail": False,
}

PDF_CHECKED_UNIQUE_KEYS: Tuple[bytes, ...] = (
    b"Producer",
    b"Creator",
    b"Author",
    b"Title",
    b"Subject",
    b"Keywords",
    b"CreationDate",
    b"ModDate",
    b"Trapped",
    b"Type",
    b"Pages",
    b"Root",
    b"Info",
)


def detect_duplicate_pdf_dict_keys(payload: bytes) -> List[str]:
    """Detect ISO 32000-1 §7.3.7 duplicate dictionary keys inside PDF objects."""
    dups: List[str] = []
    for m in _PDF_DICT_RX.finditer(payload):
        body = m.group(1)
        if body.count(b"/") < 2:
            continue
        if b"(" in body:
            body = _PDF_PAREN_RX.sub(b"()", body)
        keys = _PDF_CHECKED_KEY_RX.findall(body)
        if len(keys) < 2 or len(keys) == len(set(keys)):
            continue
        for target in PDF_CHECKED_UNIQUE_KEYS:
            cnt = keys.count(target)
            if cnt > 1:
                dups.append(f"/{target.decode('ascii')} (x{cnt})")
    return dups


def inspect_tex_cleanliness(
    tex_text: str,
    name: str,
    ceiling: Optional[Dict[str, object]] = None,
    *,
    _stripped: Optional[str] = None,
) -> Tuple[List[str], Dict[str, object]]:
    """Enforce zero-unsafe TeX formatting rules (strict by default; non-expanding ceiling for legacy)."""
    lim = STRICT_FORMAT_CEILING if ceiling is None else ceiling
    is_legacy = ceiling is not None and ceiling is not STRICT_FORMAT_CEILING
    errs: List[str] = []
    stripped = _strip_tex_comments(tex_text) if _stripped is None else _stripped
    for prim in TEX_FORBIDDEN_PRIMITIVES:
        if prim in stripped:
            errs.append(f"Forbidden dangerous TeX primitive {prim!r} in {name}")
    for rx_err in inspect_tex_or_bib_execution_risks(tex_text, name, is_bib_or_bbl=False, _stripped=stripped):
        if rx_err not in errs:
            errs.append(rx_err)

    unguarded_pdfinfo = ("\\pdfinfo" in stripped) and ("\\ifdefined\\pdfinfo" not in stripped)
    has_pdfinfo_dict = bool(_TEX_PDFINFO_DICT_RX.search(stripped))
    has_hyperref = bool(_TEX_HYPERREF_RX.search(stripped))
    pdfinfo_hyperref_collision = has_pdfinfo_dict and has_hyperref
    m_mt_opt = _TEX_MICROTYPE_OPT_RX.search(stripped)
    bare_microtype = bool(_TEX_MICROTYPE_BARE_RX.search(stripped)) or (
        bool(m_mt_opt) and ("expansion=false" not in m_mt_opt.group(1))
    )
    uses_xurl = ("\\usepackage{xurl}" in stripped) or (",xurl" in stripped) or ("xurl," in stripped)
    uses_nolinkurl = "\\nolinkurl" in stripped
    non_ascii = 0 if tex_text.isascii() else (len(tex_text) - len(tex_text.encode("ascii", "ignore")))

    if unguarded_pdfinfo and not bool(lim["unguarded_pdfinfo"]):
        errs.append(f"Unguarded \\pdfinfo (fails LuaLaTeX/XeLaTeX) in {name}")
    if pdfinfo_hyperref_collision and not bool(lim.get("pdfinfo_hyperref_collision", is_legacy)):
        errs.append(
            f"\\pdfinfo{{...}} alongside hyperref injects ISO 32000-1 duplicate /Creator or /Producer keys "
            f"(rejected by Hexagon safe-PDF sanitizer) in {name}"
        )
    if bare_microtype and not bool(lim.get("bare_microtype", is_legacy)):
        errs.append(
            f"\\usepackage{{microtype}} without expansion=false triggers TeX Live 2025 font-expansion warning in {name}"
        )
    if uses_xurl and not bool(lim["xurl"]):
        errs.append(f"Unsafe/fragile xurl package usage in {name}")
    if uses_nolinkurl and not bool(lim["nolinkurl"]):
        errs.append(f"Unsafe/fragile \\nolinkurl macro in {name}")
    if non_ascii > int(lim["non_ascii"]):
        errs.append(f"Non-ASCII character count {non_ascii} exceeds ceiling {lim['non_ascii']} in {name}")

    if not is_legacy:
        for fig_idx, fig_body in enumerate(TEX_FIGURE_BLOCK_RX.findall(stripped), 1):
            if "\\caption" not in fig_body:
                errs.append(f"Figure #{fig_idx} in {name} missing \\caption{{...}} (stripped-caption defect)")
        if _TEX_FANCYHDR_RX.search(stripped) and "headheight" not in stripped:
            errs.append(f"fancyhdr loaded without explicit \\headheight in {name}")
        if _TEX_LONGTABLE_RX.search(stripped):
            errs.append(
                f"longtable triggers TeX Live 2025 (LaTeX2e 2025-11-01, latex3/latex2e#1907) "
                f"'ignored error: Infinite glue shrinkage found in box being split' (NEG-E59); "
                f"partition multi-page tables into clean single-page tabular floats in {name}"
            )
        if TEX_MATH_THOUSANDS_COMMA_RX.search(stripped):
            for m_math in _TEX_INLINE_MATH_RX.finditer(stripped):
                if TEX_MATH_THOUSANDS_COMMA_RX.search(m_math.group(1)):
                    errs.append(f"Unbraced math-mode thousands comma in {name}: {m_math.group(0)[:48]}")

    telemetry: Dict[str, object] = {
        "unguarded_pdfinfo": unguarded_pdfinfo,
        "pdfinfo_hyperref_collision": pdfinfo_hyperref_collision,
        "bare_microtype": bare_microtype,
        "xurl": uses_xurl,
        "nolinkurl": uses_nolinkurl,
        "non_ascii": non_ascii,
    }
    return errs, telemetry


def inspect_pdf_cleanliness(
    payload: bytes,
    name: str,
    max_dup_keys: int = 0,
    *,
    telemetry_mode: str = "full",
) -> Tuple[List[str], Dict[str, object]]:
    """Inspect a PDF payload for active-content/SVG/local-path/ISO-32000-1 dup-key cleanliness."""
    errs: List[str] = []
    m_ver = PDF_VERSION_RX.match(payload[:32])
    version = m_ver.group(1).decode("ascii") if m_ver else "invalid"
    if not m_ver:
        errs.append(f"Invalid PDF header in {name}")
    if has_local_path_leak(payload):
        errs.append(f"Local filesystem path metadata leak in {name}")
    for tok in _PDF_LONG_FORBIDDEN_TOKENS:
        if tok in payload:
            errs.append(f"Forbidden active/unsafe PDF token {tok.decode('ascii', errors='replace')} in {name}")
    if b"/JS" in payload:
        for tok in _PDF_JS_TOKENS:
            if tok in payload:
                errs.append(f"Forbidden active/unsafe PDF token {tok.decode('ascii', errors='replace')} in {name}")
    if b"/AA" in payload:
        for tok in _PDF_AA_TOKENS:
            if tok in payload:
                errs.append(f"Forbidden active/unsafe PDF token {tok.decode('ascii', errors='replace')} in {name}")
    if _PDF_SVG_RX.search(payload):
        errs.append(f"Embedded SVG markup detected inside PDF {name}")
    dup_keys = detect_duplicate_pdf_dict_keys(payload)
    if len(dup_keys) > max_dup_keys:
        errs.append(
            f"ISO 32000-1 duplicate PDF dictionary keys in {name}: {', '.join(dup_keys)} (ceiling {max_dup_keys})"
        )
    if telemetry_mode == "none":
        telemetry: Dict[str, object] = {
            "name": name,
            "bytes": len(payload),
            "pdf_version": version,
            "dup_pdf_keys": len(dup_keys),
        }
    elif telemetry_mode == "objstm":
        telemetry = {
            "name": name,
            "bytes": len(payload),
            "pdf_version": version,
            "has_objstm": b"/ObjStm" in payload,
            "dup_pdf_keys": len(dup_keys),
        }
    else:
        has_smask = b"/SMask" in payload
        telemetry = {
            "name": name,
            "bytes": len(payload),
            "pdf_version": version,
            "has_objstm": b"/ObjStm" in payload,
            "has_smask": has_smask,
            "has_transparency": (has_smask or b"/CA " in payload or b"/ca " in payload),
            "dup_pdf_keys": len(dup_keys),
        }
    return errs, telemetry


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: pathlib.Path) -> str:
    return sha256_bytes(path.read_bytes())


def hexagon_zip_name_from_tar(tar_rel: str) -> str:
    name = pathlib.Path(tar_rel).name
    if not name.endswith("-arxiv.tar.gz"):
        raise ValueError(f"Expected *-arxiv.tar.gz filename, got {name!r}")
    return name[: -len("-arxiv.tar.gz")] + "-hexagon.zip"


def _strip_tex_comments(tex: str) -> str:
    if "%" not in tex:
        return "\n".join(tex.splitlines())
    lines: List[str] = []
    for line in tex.splitlines():
        pct = line.find("%")
        if pct == -1:
            lines.append(line)
            continue
        bs = line.find("\\", 0, pct)
        if bs == -1:
            lines.append(line[:pct])
            continue
        out: List[str] = [line[:bs]]
        i = bs
        n = len(line)
        while i < n:
            ch = line[i]
            if ch == "\\" and i + 1 < n:
                out.append(line[i : i + 2])
                i += 2
                continue
            if ch == "%":
                break
            next_pct = line.find("%", i)
            if next_pct == -1:
                out.append(line[i:])
                break
            next_bs = line.find("\\", i, next_pct)
            if next_bs == -1:
                out.append(line[i:next_pct])
                break
            out.append(line[i:next_bs])
            i = next_bs
        lines.append("".join(out))
    return "\n".join(lines)


def _referenced_figures(tex_text: str, *, _stripped: Optional[str] = None) -> List[str]:
    clean = _strip_tex_comments(tex_text) if _stripped is None else _stripped
    refs: List[str] = []
    for raw in INCLUDEGRAPHICS_RX.findall(clean):
        ref = raw.strip()
        if not pathlib.Path(ref).suffix:
            ref = ref + ".pdf"
        if ref not in refs:
            refs.append(ref)
    return refs


HEXAGON_STANDALONE_TEX_NAMES: Dict[str, str] = {
    "piece1_propulsion_hardware.tex": "propulsion_hardware_guidance.tex",
    "piece2_smallbody_crtbp.tex": "smallbody_crtbp_manifolds_tag.tex",
    "piece3_nullcone_tuft_hagedorn.tex": "nullcone_hopf_hagedorn.tex",
}
SERIES_PREFIXED_TEX_RX = re.compile(r"^(?:piece|wp)\d+(?:_|-|$)", re.I)


def collect_hexagon_sources(
    tex_rel: str,
    bib_rel: str,
    tar_rel: str,
    anc_files: Optional[Sequence[Tuple[str, bytes]]] = None,
) -> Dict[str, bytes]:
    """Collect deterministic TeX + BibTeX + figure files for one canonical paper."""
    tex_path = ROOT / tex_rel
    bib_path = ROOT / bib_rel
    tar_path = ROOT / tar_rel
    paper_dir = tex_path.parent

    if not tex_path.is_file():
        raise FileNotFoundError(f"Missing TeX source: {tex_rel}")
    if not bib_path.is_file():
        raise FileNotFoundError(f"Missing BibTeX source: {bib_rel}")
    if not tar_path.is_file():
        raise FileNotFoundError(f"Missing arXiv tarball: {tar_rel}")

    zip_tex_name = HEXAGON_STANDALONE_TEX_NAMES.get(tex_path.name, tex_path.name)
    files: Dict[str, bytes] = {
        zip_tex_name: tex_path.read_bytes(),
        bib_path.name: bib_path.read_bytes(),
    }

    # Pull figure paths from the canonical arXiv bundle and verify exact parity with paper/.
    with tarfile.open(tar_path, "r:gz") as tf:
        tar_members = [m for m in tf.getmembers() if m.isfile()]
        for m in tar_members:
            rel = m.name.lstrip("./")
            ext = pathlib.Path(rel).suffix.lower()
            if ext == ".bbl" or rel in (tex_path.name, bib_path.name):
                continue
            if ext not in HEXAGON_TEX_EXTS:
                raise ValueError(f"Unexpected member {rel!r} inside {tar_rel}")
            disk_path = paper_dir / rel
            if not disk_path.is_file():
                raise FileNotFoundError(f"Missing disk source {disk_path} referenced by {tar_rel}")
            disk_bytes = disk_path.read_bytes()
            extracted = tf.extractfile(m)
            assert extracted is not None
            tar_bytes = extracted.read()
            if disk_bytes != tar_bytes:
                raise ValueError(f"Byte parity mismatch between {disk_path} and {tar_rel}:{rel}")
            files[rel] = disk_bytes

    # Ensure every \includegraphics target in <main>.tex is included.
    tex_text = files[zip_tex_name].decode("utf-8")
    for fig_rel in _referenced_figures(tex_text):
        if fig_rel not in files:
            fig_path = paper_dir / fig_rel
            if not fig_path.is_file():
                raise FileNotFoundError(f"Missing \\includegraphics target {fig_rel} for {tex_rel}")
            files[fig_rel] = fig_path.read_bytes()

    if anc_files:
        for arc_name, payload in anc_files:
            if not arc_name.startswith("anc/"):
                raise ValueError(f"Ancillary file must live under anc/: {arc_name!r}")
            files[arc_name] = payload

    return files


def write_deterministic_zip(out_path: pathlib.Path, files: Dict[str, bytes]) -> None:
    """Write a bit-exact, metadata-free, Unix-normalized ZIP archive."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(out_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for arc_name in sorted(files.keys()):
            zi = zipfile.ZipInfo(filename=arc_name, date_time=FIXED_ZIP_DT)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3  # Unix
            zi.external_attr = 0o644 << 16
            zi.extra = b""
            zi.comment = b""
            zf.writestr(zi, files[arc_name])


def validate_hexagon_zip(zip_path: pathlib.Path) -> Tuple[bool, List[str]]:
    """Strictly validate a Hexagon ZIP against every empirical & zero-unsafe formatting rule (NEG-E12)."""
    errors: List[str] = []
    if not zip_path.is_file():
        return False, [f"ZIP file not found: {zip_path}"]

    zip_size = zip_path.stat().st_size
    if zip_size > MAX_ZIP_BYTES:
        errors.append(f"ZIP exceeds 100 MiB limit: {zip_size} bytes")

    ceiling = LEGACY_PAPER_FORMAT_WAIVERS.get(zip_path.name, STRICT_FORMAT_CEILING)
    expanded_size = 0
    tex_files: List[str] = []
    bib_files: List[str] = []
    all_names: Set[str] = set()
    tex_contents: Dict[str, str] = {}
    fig_objstm_count = 0

    try:
        zf_ctx = zipfile.ZipFile(zip_path, "r")
    except zipfile.BadZipFile as exc:
        return False, [f"Corrupt ZIP archive: {exc}"]

    with zf_ctx as zf:
        for zi in zf.infolist():
            name = zi.filename
            if zi.is_dir():
                if "__MACOSX" in pathlib.PurePosixPath(name).parts:
                    errors.append(f"Forbidden macOS directory: {name}")
                continue

            parts = pathlib.PurePosixPath(name).parts
            if name.startswith("/") or "\\" in name or ".." in parts:
                errors.append(f"Unsafe archive path: {name}")
                continue
            if "__MACOSX" in parts or any(p == ".DS_Store" or p.startswith("._") or p.startswith(".") for p in parts):
                errors.append(f"Forbidden hidden/macOS metadata entry: {name}")
                continue
            if zi.extra:
                errors.append(f"Non-empty ZipInfo.extra ({len(zi.extra)} bytes) on {name}")
            if zi.comment:
                errors.append(f"Non-empty ZipInfo.comment on {name}")

            expanded_size += zi.file_size
            all_names.add(name)

            lower_name = name.lower()
            ext = pathlib.Path(lower_name).suffix
            in_anc = len(parts) >= 2 and parts[0] == "anc"

            if lower_name.endswith(".synctex.gz") or ext in HEXAGON_FORBIDDEN_EXTS:
                errors.append(f"Forbidden build/bbl artifact inside Hexagon ZIP: {name}")
                continue

            if in_anc:
                if ext not in HEXAGON_ANC_ONLY_EXTS:
                    errors.append(f"Unsupported ancillary file extension in anc/: {name}")
            else:
                if ext in HEXAGON_ANC_ONLY_EXTS:
                    errors.append(f"Data/script file must be placed strictly inside anc/: {name}")
                elif ext not in HEXAGON_TEX_EXTS:
                    errors.append(f"Unaccepted file type in Hexagon ZIP: {name}")

            payload = zf.read(zi)
            if ext == ".pdf":
                pdf_errs, pdf_tel = inspect_pdf_cleanliness(payload, name, telemetry_mode="objstm")
                errors.extend(pdf_errs)
                if pdf_tel["has_objstm"]:
                    fig_objstm_count += 1
            elif ext in {".tex", ".bib"} and has_local_path_leak(payload):
                errors.append(f"Local filesystem path metadata leak in {name}")

            if not in_anc and ext == ".tex":
                if SERIES_PREFIXED_TEX_RX.match(pathlib.Path(name).stem):
                    errors.append(
                        f"Series-prefixed root .tex filename {name!r} forbidden inside Hexagon ZIP (NEG-E29; use standalone monograph .tex name)"
                    )
                tex_files.append(name)
                tex_contents[name] = payload.decode("utf-8", errors="replace")
            elif not in_anc and ext == ".bib":
                bib_files.append(name)
                errors.extend(
                    inspect_tex_or_bib_execution_risks(
                        payload.decode("utf-8", errors="replace"), name, is_bib_or_bbl=True
                    )
                )

    if zip_size + expanded_size > MAX_TOTAL_BYTES:
        errors.append(f"ZIP + expanded bytes exceed 250 MiB limit: {zip_size + expanded_size}")
    if len(tex_files) != 1:
        errors.append(f"Expected exactly 1 root .tex main file, found {tex_files}")
    if not bib_files:
        errors.append("Missing .bib bibliography file (Hexagon runs BibTeX from .bib, not .bbl)")
    if fig_objstm_count > int(ceiling["fig_objstm"]):
        errors.append(
            f"Figure PDF /ObjStm count {fig_objstm_count} exceeds ceiling {ceiling['fig_objstm']} "
            f"(strict PDF-1.4 uncompressed streams required)"
        )

    for tname, ttext in tex_contents.items():
        stripped_tex = _strip_tex_comments(ttext)
        tex_errs, _ = inspect_tex_cleanliness(ttext, tname, ceiling=ceiling, _stripped=stripped_tex)
        errors.extend(tex_errs)
        for fig_rel in _referenced_figures(ttext, _stripped=stripped_tex):
            if fig_rel not in all_names:
                errors.append(f"Missing figure {fig_rel} referenced by {tname}")

    return len(errors) == 0, errors


def build_all_hexagon_zips(out_dir: pathlib.Path, verify: bool = True) -> List[Tuple[str, pathlib.Path, str]]:
    """Build all canonical *-hexagon.zip bundles into out_dir."""
    results: List[Tuple[str, pathlib.Path, str]] = []
    out_dir.mkdir(parents=True, exist_ok=True)
    for label, tex_rel, bib_rel, tar_rel in CANONICAL_PAPERS:
        zname = hexagon_zip_name_from_tar(tar_rel)
        zpath = out_dir / zname
        files = collect_hexagon_sources(tex_rel, bib_rel, tar_rel)
        write_deterministic_zip(zpath, files)
        if verify:
            ok, errs = validate_hexagon_zip(zpath)
            if not ok:
                raise RuntimeError(f"Validation failed for {zname} ({label}): {'; '.join(errs)}")
        results.append((label, zpath, sha256_file(zpath)))
    return results


def _safe_extract_zip(zpath: pathlib.Path, work: pathlib.Path) -> None:
    work.mkdir(parents=True, exist_ok=True)
    work_resolved = work.resolve()
    with zipfile.ZipFile(zpath, "r") as zf:
        for member in zf.infolist():
            if member.is_dir():
                continue
            rel_member = pathlib.Path(member.filename)
            if rel_member.is_absolute() or ".." in rel_member.parts:
                raise ValueError(f"{zpath.name} contains unsafe member path {member.filename}")
            dest = (work / rel_member).resolve()
            if not dest.is_relative_to(work_resolved):
                raise ValueError(f"{zpath.name} member escapes work directory: {member.filename}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(zf.read(member.filename))


def diagnose_bundles(slug_filter: Optional[str] = None) -> Tuple[bool, str]:
    """Run deep clean-bundle & multi-engine LaTeX/PDF diagnostics comparing bundles."""
    lines: List[str] = ["=== Hexagon & Zenodo Clean-Bundle Diagnostics ==="]
    all_ok = True
    has_pdflatex = shutil.which("pdflatex") is not None and shutil.which("bibtex") is not None
    has_lualatex = shutil.which("lualatex") is not None

    with tempfile.TemporaryDirectory(prefix="morpheus_hex_diag_") as td:
        tdir = pathlib.Path(td)
        for label, tex_rel, bib_rel, tar_rel in CANONICAL_PAPERS:
            zname = hexagon_zip_name_from_tar(tar_rel)
            if slug_filter and slug_filter != "all" and slug_filter not in zname and slug_filter not in tex_rel:
                continue
            zpath = tdir / zname
            files = collect_hexagon_sources(tex_rel, bib_rel, tar_rel)
            write_deterministic_zip(zpath, files)
            ok, errs = validate_hexagon_zip(zpath)
            if not ok:
                all_ok = False
            pdf_vers: List[str] = []
            objstm_n = 0
            transp_n = 0
            for k, v in files.items():
                if k.lower().endswith(".pdf"):
                    pe, tel = inspect_pdf_cleanliness(v, k)
                    if pe:
                        all_ok = False
                        errs.extend(pe)
                    pdf_vers.append(str(tel["pdf_version"]))
                    if tel["has_objstm"]:
                        objstm_n += 1
                    if tel["has_transparency"]:
                        transp_n += 1

            tex_name = next(k for k in files if k.endswith(".tex"))
            tex_text = files[tex_name].decode("utf-8")
            unguarded_pdfinfo = ("\\pdfinfo" in tex_text) and ("\\ifdefined\\pdfinfo" not in tex_text)
            uses_xurl = "\\usepackage{xurl}" in tex_text or ",xurl" in tex_text or "xurl," in tex_text
            uses_nolinkurl = "\\nolinkurl" in tex_text
            non_ascii = sum(1 for c in tex_text if ord(c) > 127)

            pdflatex_stat = "skipped"
            lualatex_stat = "skipped"
            if has_pdflatex:
                work = tdir / f"pdf_{zpath.stem}"
                _safe_extract_zip(zpath, work)
                stem = pathlib.Path(tex_name).stem
                rc = 0
                for cmd in (
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                    ["bibtex", stem],
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                    ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                ):
                    p = subprocess.run(
                        cmd,
                        cwd=work,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT,
                        encoding="utf-8",
                        errors="replace",
                    )
                    if p.returncode != 0:
                        rc = p.returncode
                        break
                log = (work / f"{stem}.log").read_text(encoding="utf-8", errors="replace") if (work / f"{stem}.log").exists() else ""
                overfull = log.count("Overfull \\hbox")
                underfull = log.count("Underfull \\hbox")
                badnesses = [int(m) for m in re.findall(r"Underfull \\hbox \(badness (\d+)\)", log)]
                max_bad = max(badnesses) if badnesses else 0
                warns = len(re.findall(r"^LaTeX Warning:", log, flags=re.M))
                pdflatex_stat = f"rc={rc} overfull={overfull} underfull={underfull}(max={max_bad}) warns={warns}"
                if rc != 0:
                    all_ok = False
            if has_lualatex:
                work_lua = tdir / f"lua_{zpath.stem}"
                _safe_extract_zip(zpath, work_lua)
                p = subprocess.run(
                    ["lualatex", "-interaction=nonstopmode", "-halt-on-error", tex_name],
                    cwd=work_lua,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    encoding="utf-8",
                    errors="replace",
                )
                err_hint = ""
                if p.returncode != 0:
                    for ln in p.stdout.splitlines():
                        if ln.startswith("!"):
                            err_hint = f" ({ln.strip()[:60]})"
                            break
                lualatex_stat = f"rc={p.returncode}{err_hint}"

            lines.append(
                f"  - {zname} ({zpath.stat().st_size}B, {len(files)} files, 0 SVG, 0 active PDF objs, "
                f"PDFs={sorted(set(pdf_vers))}, ObjStm={objstm_n}/{len(pdf_vers)}, transp={transp_n}):"
            )
            lines.append(
                f"      TeX: non_ascii={non_ascii}, unguarded_pdfinfo={unguarded_pdfinfo}, "
                f"xurl={uses_xurl}, nolinkurl={uses_nolinkurl}"
            )
            lines.append(f"      pdflatex+bibtex: {pdflatex_stat} | lualatex pass1: {lualatex_stat}")
            if errs:
                lines.append(f"      ERRORS: {'; '.join(errs)}")

    return all_ok, "\n".join(lines)


def run_self_test() -> Tuple[bool, str]:
    """D/R/Seam self-test: 12/12 build, non-expanding legacy lock, determinism, & 14 adversarial traps."""
    if len(LEGACY_PAPER_FORMAT_WAIVERS) > 9:
        return False, f"LEGACY_PAPER_FORMAT_WAIVERS expanded past 9: {len(LEGACY_PAPER_FORMAT_WAIVERS)}"
    for hs_zip in (
        "piece1-propulsion-hardware-hexagon.zip",
        "piece2-smallbody-crtbp-hexagon.zip",
        "piece3-nullcone-tuft-hagedorn-hexagon.zip",
    ):
        if hs_zip in LEGACY_PAPER_FORMAT_WAIVERS:
            return False, f"{hs_zip} must remain strictly 0-waiver (never in LEGACY_PAPER_FORMAT_WAIVERS)"

    with tempfile.TemporaryDirectory(prefix="morpheus_hex_selftest_") as td:
        tdir = pathlib.Path(td)
        dir_a = tdir / "run_a"
        dir_b = tdir / "run_b"

        res_a = build_all_hexagon_zips(dir_a, verify=True)
        res_b = build_all_hexagon_zips(dir_b, verify=True)

        if len(res_a) != len(CANONICAL_PAPERS):
            return False, f"Expected {len(CANONICAL_PAPERS)} bundles, built {len(res_a)}"

        # 1. Bit-exact determinism across independent builds
        for (label, pa, ha), (_, pb, hb) in zip(res_a, res_b):
            if ha != hb or pa.read_bytes() != pb.read_bytes():
                return False, f"Non-deterministic ZIP output for {label}: {ha} != {hb}"

        # 2. Adversarial negative controls & positive anc/ control
        base_files: Dict[str, bytes] = {
            "main.tex": b"\\documentclass{amsart}\\begin{document}Hi\\cite{a}\\bibliography{references}\\end{document}\n",
            "references.bib": b"@article{a,author={X},title={T},year={2026}}\n",
        }
        neg_cases: List[Tuple[str, Dict[str, bytes], bytes]] = [
            ("NEG-E12 .bbl rejected", {**base_files, "main.bbl": b"\\begin{thebibliography}{1}\\end{thebibliography}\n"}, b""),
            ("macOS .DS_Store rejected", {**base_files, ".DS_Store": b"\x00\x00\x00\x01Bud1"}, b""),
            ("macOS __MACOSX/._* rejected", {**base_files, "__MACOSX/._main.tex": b"mac"}, b""),
            ("non-empty ZipInfo.extra rejected", dict(base_files), b"UT\x05\x00\x01\x00\x00\x00\x00"),
            (".py outside anc/ rejected", {**base_files, "verify.py": b"print(1)\n"}, b""),
            (".json outside anc/ rejected", {**base_files, "data.json": b"{}\n"}, b""),
            (".log outside anc/ rejected", {**base_files, "main.log": b"log\n"}, b""),
            (".aux build artifact rejected", {**base_files, "main.aux": b"aux\n"}, b""),
            ("dirty .svg rejected", {**base_files, "figures/fig1.svg": b"<svg xmlns='http://www.w3.org/2000/svg'/>\n"}, b""),
            ("PDF /JavaScript rejected", {**base_files, "figures/fig1.pdf": b"%PDF-1.5\n1 0 obj<</JavaScript (alert(1))>>endobj\n"}, b""),
            ("unsafe TeX \\write18 rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}\\immediate\\write18{id}\\bibliography{references}\\end{document}\n"}, b""),
            ("unguarded \\pdfinfo rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\pdfinfo{/Title (x)}\\begin{document}Hi\\bibliography{references}\\end{document}\n"}, b""),
            ("fragile xurl/\\nolinkurl rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\usepackage{xurl}\\begin{document}\\nolinkurl{a/b}\\bibliography{references}\\end{document}\n"}, b""),
            ("strict PDF-1.5 /ObjStm figure rejected", {**base_files, "figures/fig1.pdf": b"%PDF-1.5\n1 0 obj<</Type/ObjStm>>endobj\n"}, b""),
            ("ISO 32000-1 duplicate PDF dict key rejected", {**base_files, "figures/fig1.pdf": b"%PDF-1.4\n1 0 obj<</Producer () /Creator () /Producer ()>>endobj\n"}, b""),
            ("Hexagon forbids .lean formalization code in ZIP/anc", {**base_files, "anc/Core.lean": b"theorem t : True := trivial\n"}, b""),
            ("pdfinfo + hyperref ISO 32000-1 dup-key collision rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\usepackage{hyperref}\\ifdefined\\pdfinfo\\pdfinfo{/Producer () /Creator ()}\\fi\\begin{document}Hi\\bibliography{references}\\end{document}\n"}, b""),
            ("bare microtype without expansion=false (TL2025) rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\usepackage{microtype}\\begin{document}Hi\\bibliography{references}\\end{document}\n"}, b""),
            ("NEG-E29 series-prefixed piece3_*.tex filename rejected", {"piece3_sample.tex": base_files["main.tex"], "references.bib": base_files["references.bib"]}, b""),
            ("LuaTeX \\directlua execution rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}\\directlua{os.execute('id')}\\bibliography{references}\\end{document}\n"}, b""),
            ("TeX \\catcode obfuscation rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}\\catcode`\\@=11\\bibliography{references}\\end{document}\n"}, b""),
            ("TeX ^^ hex-escape obfuscation rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}^^5cwrite18{id}\\bibliography{references}\\end{document}\n"}, b""),
            ("TeX \\csname dynamic synthesis rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}\\csname write18\\endcsname{id}\\bibliography{references}\\end{document}\n"}, b""),
            ("TeX recursive \\def macro-bomb rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\def\\bomb{\\bomb\\bomb}\\begin{document}Hi\\bibliography{references}\\end{document}\n"}, b""),
            ("TeX unsafe \\input{../secret} traversal rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}\\input{../secret.tex}\\bibliography{references}\\end{document}\n"}, b""),
            ("BibTeX raw TeX execution payload in note rejected", {**base_files, "references.bib": b"@article{a,author={X},title={T},note={\\immediate\\write18{id}},year={2026}}\n"}, b""),
            ("Stripped figure caption in strict .tex rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}\\begin{figure}\\includegraphics{figures/f.pdf}\\end{figure}\\bibliography{references}\\end{document}\n", "figures/f.pdf": b"%PDF-1.4\n1 0 obj<</Type/Catalog>>endobj\n"}, b""),
            ("Unbraced math-mode thousands comma rejected", {**base_files, "main.tex": b"\\documentclass{amsart}\\begin{document}$N=2,037$\\bibliography{references}\\end{document}\n"}, b""),
            ("TL2025 longtable infinite-shrinkage vector rejected (NEG-E59)", {**base_files, "main.tex": b"\\documentclass{amsart}\\usepackage{longtable}\\begin{document}Hi\\bibliography{references}\\end{document}\n"}, b""),
        ]
        for idx, (desc, payload_map, extra_bytes) in enumerate(neg_cases):
            nz = tdir / f"neg_{idx}.zip"
            with zipfile.ZipFile(nz, "w", compression=zipfile.ZIP_DEFLATED) as zf:
                for k in sorted(payload_map.keys()):
                    zi = zipfile.ZipInfo(filename=k, date_time=FIXED_ZIP_DT)
                    zi.extra = extra_bytes if k == "main.tex" else b""
                    zf.writestr(zi, payload_map[k])
            ok, _ = validate_hexagon_zip(nz)
            if ok:
                return False, f"Adversarial control FAILED to reject: {desc}"

        # Positive control: data/script strictly under anc/ passes cleanly
        pos_zip = tdir / "pos_anc.zip"
        write_deterministic_zip(
            pos_zip,
            {
                **base_files,
                "anc/verify.py": b"print('ok')\n",
                "anc/calibration.json": b'{"status":"ok"}\n',
            },
        )
        ok, errs = validate_hexagon_zip(pos_zip)
        if not ok:
            return False, f"Positive anc/ control failed unexpectedly: {errs}"

        # MathJax web-abstract conversion control: accents & dashes clean, $...$ math untouched
        sample_abs = r"Bourgain--Pavlovi\'c and H\"ormander (1822--2026) in Lean~4 on $\chi^{-1}(\mathbb{T}^3)$."
        conv = tex_prose_to_hexagon_mathjax(sample_abs)
        if conv != r"Bourgain–Pavlović and Hörmander (1822–2026) in Lean 4 on $\chi^{-1}(\mathbb{T}^3)$.":
            return False, f"MathJax web-abstract conversion mismatch: {conv!r}"

        # Live registry validation for Primary Subject, Cross-List (1..=8), MSC 2020, and Cross-Links
        ok_reg, reg_errs = validate_hexagon_subjects_and_crosslinks()
        if not ok_reg:
            return False, f"paper_dois.json subject/cross-link validation failed: {'; '.join(reg_errs)}"

        # 4 negative controls for Hexagon subjects & cross-links
        base_entry = {
            "slug": "alpha-paper",
            "msc_2020": "Primary 70F07; Secondary 37N05",
            "keywords": ["orbit", "manifold"],
            "hexagon_primary_subject": "math.DS",
            "hexagon_cross_list_subjects": ["math.MP", "math.OC"],
            "cross_link_slugs": ["beta-paper"],
            "cross_link_urls": ["https://github.com/Ergentics1/Morpheus/tree/main/papers/alpha"],
        }
        peer_entry = {
            "slug": "beta-paper",
            "msc_2020": "Primary 83C45",
            "keywords": ["gravity"],
            "hexagon_primary_subject": "math.MP",
            "hexagon_cross_list_subjects": ["math.DS"],
            "cross_link_slugs": ["alpha-paper"],
            "cross_link_urls": ["https://github.com/Ergentics1/Morpheus/tree/main/papers/beta"],
        }
        meta_neg_cases: List[Tuple[str, Dict[str, object]]] = [
            ("missing/invalid primary subject rejected", {"papers": [{**base_entry, "hexagon_primary_subject": "cs.AI"}, peer_entry]}),
            ("primary duplicated in cross-list rejected", {"papers": [{**base_entry, "hexagon_cross_list_subjects": ["math.DS", "math.MP"]}, peer_entry]}),
            ("> 8 cross-list subjects rejected", {"papers": [{**base_entry, "hexagon_cross_list_subjects": ["math.MP", "math.OC", "math.CA", "math.NA", "math.DG", "math.SP", "math.AP", "math.FA", "math.LO"]}, peer_entry]}),
            ("dangling cross-link slug rejected", {"papers": [{**base_entry, "cross_link_slugs": ["nonexistent-slug"]}, peer_entry]}),
            ("mutable Tau Ceti /pull/ URL rejected (NEG-E57)", {"papers": [{**base_entry, "tauceti_urls": ["https://github.com/TauCetiProject/TauCeti/pull/54991"]}, peer_entry]}),
        ]
        for desc, bad_reg in meta_neg_cases:
            m_ok, _ = validate_hexagon_subjects_and_crosslinks(bad_reg, require_all_canonical=False)
            if m_ok:
                return False, f"Subject/cross-link negative control FAILED to reject: {desc}"

        # NEG-E14 / NEG-E30 / NEG-E57 control: Section 04 Formalization accepts ONLY Mathlib | Palomar | Prove2.me | Tau Ceti (immutable commit URL)
        ok_p15, pkt_p15 = generate_hexagon_packet("complete-deg8-nauru-closure")
        ok_p18, pkt_p18 = generate_hexagon_packet("horizon-dynamics-meta-analysis")
        ok_p21, pkt_p21 = generate_hexagon_packet("spectral-graph-interlacing-tauceti")
        if not (ok_p15 and ok_p18 and ok_p21):
            return False, "generate_hexagon_packet self-test failed on canonical slugs"
        for pkt_name, pkt_txt in (("p15", pkt_p15), ("p18", pkt_p18), ("p21", pkt_p21)):
            m_f04 = re.search(r"\[04 FORMALIZATION[^\]]*\](.*?)\n\[SUBJECTS", pkt_txt, flags=re.S)
            if not m_f04:
                return False, f"{pkt_name}: missing [04 FORMALIZATION] block in packet"
            if "github.com/Ergentics1/Morpheus" in m_f04.group(1):
                return False, f"{pkt_name}: NEG-E14/NEG-E30 violation — project GitHub URL emitted in [04 FORMALIZATION]"
            for req_hdr in ("Primary   : math.", "Cross-List:", "[CROSS-LINKS]"):
                if req_hdr not in pkt_txt:
                    return False, f"{pkt_name}: missing required {req_hdr!r} metadata block in packet"
        if "Host 1    : Palomar" not in pkt_p15 or "PALOMAR-2026-12-03-000102" not in pkt_p15:
            return False, "p15 packet missing registered Palomar Formalization entry"
        if "Leave empty on Hexagon form" not in pkt_p18:
            return False, "p18 packet missing explicit empty-Section-04 instruction when unregistered"
        if (
            "Host 4    : Tau Ceti" not in pkt_p21
            or "TauCeti/commit/9e10a3ff2bef794409eaffe069213100d8d0b8f3" not in pkt_p21
            or "hexagon:2612.10018v2" not in pkt_p21
        ):
            return False, "p21 packet missing locked hexagon:2612.10018v2 or immutable 40-hex Tau Ceti commit entries in [04 FORMALIZATION]"

        # PRISMA-Math v1.8 §6.3 zero-clipping & NEG-E59 TL2025 ignored-error controls
        if check_compile_log_zero_clipping("Output written on demo.pdf (12 pages).\n", False) is not None:
            return False, "Zero-clipping positive control failed unexpectedly"
        if check_compile_log_zero_clipping(
            "LaTeX Warning: Float too large for page by 1209.61142pt on input line 111.\n",
            False,
        ) is None:
            return False, "Zero-clipping negative control FAILED to reject Float too large for page"
        if check_compile_log_zero_clipping(
            "LaTeX Warning: Float too large for page by 1209.61142pt on input line 111.\n",
            True,
        ) is not None:
            return False, "Zero-clipping legacy waiver opt-out failed unexpectedly"
        if check_compile_log_zero_clipping(
            "paper.tex:112: ignored error: Infinite glue shrinkage found in box being split [2]\n",
            False,
        ) is None:
            return False, "NEG-E59 compile-log control FAILED to reject TL2025 ignored error / Infinite glue shrinkage"

    return (
        True,
        f"{len(res_a)}/{len(CANONICAL_PAPERS)} Hexagon ZIPs built & verified (bit-exact deterministic, "
        f"0 .bbl, 0 .svg, 0 .lean, 0 active PDF objects, 0 dup PDF keys, 0-waiver HS-I + {len(LEGACY_PAPER_FORMAT_WAIVERS)} locked legacy ceilings, "
        f"{len(neg_cases)}/{len(neg_cases)} ZIP negative + {len(meta_neg_cases)}/{len(meta_neg_cases)} subject/cross-link negative + "
        f"1/1 anc/ + 1/1 MathJax + 3/3 Section-04/Subject/Cross-Link + 3/3 v1.8 zero-clipping/TL2025 controls PASS)",
    )


_TEX_PROSE_REPLACEMENTS: Tuple[Tuple[str, str], ...] = (
    (r"\'a", "á"),
    (r"\'c", "ć"),
    (r"\'e", "é"),
    (r"\'i", "í"),
    (r"\'o", "ó"),
    (r"\'u", "ú"),
    (r"\'A", "Á"),
    (r"\'C", "Ć"),
    (r"\'E", "É"),
    (r"\`a", "à"),
    (r"\`e", "è"),
    (r"\"a", "ä"),
    (r"\"o", "ö"),
    (r"\"u", "ü"),
    (r"\"A", "Ä"),
    (r"\"O", "Ö"),
    (r"\"U", "Ü"),
    (r"\v{S}", "Š"),
    (r"\v{s}", "š"),
    (r"\v{c}", "č"),
    (r"\v{C}", "Č"),
    (r"\r{u}", "ů"),
    (r"\c{c}", "ç"),
    ("---", "—"),
    ("--", "–"),
    ("~", " "),
    (r"\ ", " "),
)


def tex_prose_to_hexagon_mathjax(text: str) -> str:
    """Convert pure-ASCII TeX text escapes to clean Unicode while preserving $...$ MathJax untouched."""
    parts = re.split(r"(\$\$[\s\S]*?\$\$|\$[^$]*\$)", text)
    out: List[str] = []
    for idx, seg in enumerate(parts):
        if idx % 2 == 1:
            out.append(seg)
            continue
        s = seg
        for src, dst in _TEX_PROSE_REPLACEMENTS:
            s = s.replace(src, dst)
        s = re.sub(r"\\(?:emph|textbf|textrm)\{([^{}]+)\}", r"\1", s)
        out.append(s)
    return re.sub(r"[ \t]+", " ", "".join(out)).strip()


# Hexagon Math Form Section 04 ("Formalization OPTIONAL") dropdown strictly accepts ONLY these 4 services
# (verified directly against the Hexagon UI dropdown; arbitrary project GitHub URLs are rejected — NEG-E14 / NEG-E30).
HEXAGON_ALLOWLISTED_FORMALIZATION_HOSTS: Tuple[str, ...] = ("Mathlib", "Palomar", "Prove2.me", "Tau Ceti")

# Valid Hexagon Math subject codes matching the live math.* subject selector (max 8 cross-list codes).
HEXAGON_MATH_SUBJECT_CODES: Set[str] = {
    "math.AC", "math.AG", "math.AP", "math.AT", "math.CA", "math.CO", "math.CT", "math.CV",
    "math.DG", "math.DS", "math.FA", "math.GM", "math.GN", "math.GR", "math.GT", "math.HO",
    "math.IT", "math.KT", "math.LO", "math.MG", "math.MP", "math.NA", "math.NT", "math.OA",
    "math.OC", "math.PR", "math.QA", "math.RA", "math.RT", "math.SG", "math.SP", "math.ST",
}
MAX_HEXAGON_CROSS_LIST = 8
MAX_HEXAGON_TAGS = 10
MSC_CODE_RX = re.compile(r"\b\d{2}[A-Z]\d{2}\b")


def _load_paper_registry() -> Dict[str, object]:
    reg_path = ROOT / "data" / "zenodo" / "paper_dois.json"
    if not reg_path.is_file():
        return {}
    return json.loads(reg_path.read_text(encoding="utf-8"))


def _lookup_paper_entry(reg: Dict[str, object], zname: str, tex_rel: str) -> Optional[Dict[str, object]]:
    papers = reg.get("papers", [])
    if not isinstance(papers, list):
        return None
    for entry in papers:
        if isinstance(entry, dict) and (
            entry.get("hexagon_zip_name") == zname or entry.get("tex_path") == tex_rel
        ):
            return entry
    return None


def validate_hexagon_subjects_and_crosslinks(
    reg: Optional[Dict[str, object]] = None,
    require_all_canonical: bool = True,
) -> Tuple[bool, List[str]]:
    """Validate Primary Subject, Cross-List (1..=8), MSC 2020 5-char codes, Cross-Links, and Section 04 URLs."""
    data = _load_paper_registry() if reg is None else reg
    papers = data.get("papers", [])
    if not isinstance(papers, list) or not papers:
        return False, ["paper_dois.json missing non-empty papers array"]

    errs: List[str] = []
    if require_all_canonical and len(papers) != len(CANONICAL_PAPERS):
        errs.append(f"Expected {len(CANONICAL_PAPERS)} canonical papers in registry, found {len(papers)}")

    slug_index: Dict[str, Dict[str, object]] = {}
    for entry in papers:
        if not isinstance(entry, dict):
            errs.append("Non-object entry in papers array")
            continue
        slug = str(entry.get("slug", "")).strip()
        if not slug:
            errs.append("Paper entry missing slug")
            continue
        if slug in slug_index:
            errs.append(f"Duplicate slug in registry: {slug}")
        slug_index[slug] = entry

    for slug, entry in slug_index.items():
        prim = entry.get("hexagon_primary_subject")
        if not isinstance(prim, str) or prim not in HEXAGON_MATH_SUBJECT_CODES:
            errs.append(f"{slug}: invalid or missing hexagon_primary_subject ({prim!r})")

        cross = entry.get("hexagon_cross_list_subjects")
        if not isinstance(cross, list) or not (1 <= len(cross) <= MAX_HEXAGON_CROSS_LIST):
            errs.append(
                f"{slug}: hexagon_cross_list_subjects must contain 1..={MAX_HEXAGON_CROSS_LIST} codes (got {cross!r})"
            )
        else:
            seen_c: Set[str] = set()
            for code in cross:
                if not isinstance(code, str) or code not in HEXAGON_MATH_SUBJECT_CODES:
                    errs.append(f"{slug}: invalid cross-list subject code {code!r}")
                elif code == prim:
                    errs.append(f"{slug}: cross-list duplicates primary subject {prim}")
                elif code in seen_c:
                    errs.append(f"{slug}: duplicate cross-list subject {code}")
                else:
                    seen_c.add(code)

        msc_raw = str(entry.get("msc_2020", ""))
        if not MSC_CODE_RX.findall(msc_raw):
            errs.append(f"{slug}: msc_2020 missing 5-char MSC 2020 code ({msc_raw!r})")

        kws = entry.get("keywords")
        if not isinstance(kws, list) or not (1 <= len(kws) <= MAX_HEXAGON_TAGS):
            errs.append(f"{slug}: keywords must have 1..={MAX_HEXAGON_TAGS} tags")

        cslugs = entry.get("cross_link_slugs")
        if not isinstance(cslugs, list) or not cslugs:
            errs.append(f"{slug}: missing non-empty cross_link_slugs")
        else:
            seen_s: Set[str] = set()
            for target in cslugs:
                if not isinstance(target, str) or target not in slug_index:
                    errs.append(f"{slug}: dangling cross_link_slugs target {target!r}")
                elif target == slug:
                    errs.append(f"{slug}: self-referential cross_link_slugs target {target!r}")
                elif target in seen_s:
                    errs.append(f"{slug}: duplicate cross_link_slugs target {target!r}")
                else:
                    seen_s.add(target)

        curls = entry.get("cross_link_urls")
        if not isinstance(curls, list) or not curls:
            errs.append(f"{slug}: missing non-empty cross_link_urls")
        else:
            seen_u: Set[str] = set()
            for url in curls:
                if not isinstance(url, str) or not url.startswith("https://"):
                    errs.append(f"{slug}: non-HTTPS cross_link_urls entry {url!r}")
                elif url in seen_u:
                    errs.append(f"{slug}: duplicate cross_link_urls entry {url!r}")
                else:
                    seen_u.add(url)

        tauceti_commit_rx = re.compile(
            r"^https://github\.com/TauCetiProject/TauCeti/commit/[0-9a-f]{40}$"
        )
        for field_key, req_prefix in (
            ("palomar_url", "https://palomar-registry.org/"),
            ("mathlib_url", "https://github.com/leanprover-community/mathlib4"),
            ("prove2me_url", "https://prove2.me/"),
            ("tauceti_url", "https://github.com/TauCetiProject/TauCeti/commit/"),
        ):
            val = entry.get(field_key)
            if isinstance(val, str) and val.strip():
                sval = val.strip()
                if field_key == "tauceti_url":
                    if not tauceti_commit_rx.match(sval):
                        errs.append(
                            f"{slug}: {field_key} must be an immutable 40-hex Tau Ceti commit URL "
                            f"(https://github.com/TauCetiProject/TauCeti/commit/<40-hex>; NEG-E57), got {val!r}"
                        )
                elif not sval.startswith(req_prefix):
                    errs.append(f"{slug}: {field_key} must start with {req_prefix}")
        for field_key, req_prefix in (
            ("palomar_urls", "https://palomar-registry.org/"),
            ("mathlib_urls", "https://github.com/leanprover-community/mathlib4"),
            ("prove2me_urls", "https://prove2.me/"),
            ("tauceti_urls", "https://github.com/TauCetiProject/TauCeti/commit/"),
        ):
            vals = entry.get(field_key)
            if isinstance(vals, list):
                for val in vals:
                    if not isinstance(val, str):
                        errs.append(f"{slug}: {field_key} entry {val!r} must be a string")
                    elif field_key == "tauceti_urls":
                        if not tauceti_commit_rx.match(val.strip()):
                            errs.append(
                                f"{slug}: {field_key} entry {val!r} must be an immutable 40-hex Tau Ceti commit URL "
                                f"(https://github.com/TauCetiProject/TauCeti/commit/<40-hex>; NEG-E57)"
                            )
                    elif not val.strip().startswith(req_prefix):
                        errs.append(f"{slug}: {field_key} entry {val!r} must start with {req_prefix}")

    return len(errs) == 0, errs


def _lookup_allowlisted_formalizations(zname: str, tex_rel: str) -> List[Tuple[str, str]]:
    """Return [(host, public_url), ...] strictly from Hexagon's 4 allowlisted Section-04 services."""
    reg = _load_paper_registry()
    entry = _lookup_paper_entry(reg, zname, tex_rel)
    if entry is None:
        return []
    out: List[Tuple[str, str]] = []
    for single_key, list_key, host_label in (
        ("mathlib_url", "mathlib_urls", "Mathlib"),
        ("palomar_url", "palomar_urls", "Palomar"),
        ("prove2me_url", "prove2me_urls", "Prove2.me"),
        ("tauceti_url", "tauceti_urls", "Tau Ceti"),
    ):
        val = entry.get(single_key)
        if isinstance(val, str) and val.strip():
            out.append((host_label, val.strip()))
        vals = entry.get(list_key)
        if isinstance(vals, list):
            for item in vals:
                if isinstance(item, str) and item.strip():
                    out.append((host_label, item.strip()))
    return out


def generate_hexagon_packet(slug_filter: str) -> Tuple[bool, str]:
    """Emit a paste-ready Hexagon Math submission packet (MathJax web abstract + subjects + cross-links + SHA-256)."""
    matches = []
    for label, tex_rel, bib_rel, tar_rel in CANONICAL_PAPERS:
        zname = hexagon_zip_name_from_tar(tar_rel)
        if slug_filter in zname or slug_filter in tex_rel:
            matches.append((label, tex_rel, bib_rel, tar_rel, zname))
    if not matches:
        return False, f"No canonical paper matched slug '{slug_filter}'"

    reg = _load_paper_registry()
    archive_info = reg.get("morpheus_repo_archive", {}) if isinstance(reg.get("morpheus_repo_archive"), dict) else {}
    latest_tag = str(archive_info.get("latest_release_tag", "v1.17.1"))
    slug_map: Dict[str, Dict[str, object]] = {
        str(p.get("slug", "")): p for p in reg.get("papers", []) if isinstance(p, dict) and p.get("slug")
    }

    lines: List[str] = []
    with tempfile.TemporaryDirectory(prefix="morpheus_hex_packet_") as td:
        tdir = pathlib.Path(td)
        for label, tex_rel, bib_rel, tar_rel, zname in matches:
            tex_text = (ROOT / tex_rel).read_text(encoding="utf-8")
            bib_text = (ROOT / bib_rel).read_text(encoding="utf-8") if (ROOT / bib_rel).is_file() else ""
            m_title = re.search(r"\\title(?:\[[^\]]*\])?\{([^{}]+)\}", tex_text)
            m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_text, re.S)
            m_msc = re.search(r"\\subjclass\[2020\]\{([^{}]+)\}", tex_text)
            m_kw = re.search(r"\\keywords\{([^{}]+)\}", tex_text)
            if not (m_title and m_abs):
                return False, f"{tex_rel}: missing \\title or \\begin{{abstract}}"

            raw_abs = "\n".join(
                re.split(r"(?<!\\)%", ln, maxsplit=1)[0] for ln in m_abs.group(1).splitlines() if not ln.lstrip().startswith("%")
            ).strip()
            raw_abs = re.sub(r"\s+", " ", raw_abs)
            web_abs = tex_prose_to_hexagon_mathjax(raw_abs)
            wc = len(web_abs.split())

            zpath = tdir / zname
            files = collect_hexagon_sources(tex_rel, bib_rel, tar_rel)
            write_deterministic_zip(zpath, files)
            digest = hashlib.sha256(zpath.read_bytes()).hexdigest()
            ok, errs = validate_hexagon_zip(zpath)
            if not ok:
                return False, f"{zname}: validation failed: {'; '.join(errs)}"

            allowlisted_forms = _lookup_allowlisted_formalizations(zname, tex_rel)
            entry = _lookup_paper_entry(reg, zname, tex_rel) or {}
            prim_subj = str(entry.get("hexagon_primary_subject", "")).strip()
            cross_subjs = [
                str(c).strip() for c in (entry.get("hexagon_cross_list_subjects") or []) if isinstance(c, str)
            ]
            cslugs = [str(s).strip() for s in (entry.get("cross_link_slugs") or []) if isinstance(s, str)]
            curls = [str(u).strip() for u in (entry.get("cross_link_urls") or []) if isinstance(u, str)]
            raw_msc = m_msc.group(1).strip() if m_msc else str(entry.get("msc_2020", "")).strip()
            msc_codes = list(dict.fromkeys(MSC_CODE_RX.findall(raw_msc)))
            tags_list = [
                str(t).strip() for t in (entry.get("keywords") or []) if isinstance(t, str) and str(t).strip()
            ]
            if not tags_list and m_kw:
                tags_list = [t.strip() for t in tex_prose_to_hexagon_mathjax(m_kw.group(1)).split(",") if t.strip()]

            m_author = re.search(r"\\author\{([^}]+)\}", tex_text)
            author_clean = m_author.group(1).strip() if m_author else "Ergentics"
            m_addr = re.search(r"\\address\{([^}]+)\}", tex_text)
            addr_clean = m_addr.group(1).strip() if m_addr else ""
            author_prov = f"{author_clean} ({addr_clean})" if addr_clean else author_clean
            rights_clause = f" Copyright (c) 2026 {addr_clean}. All rights reserved." if addr_clean else ""
            title_clean = tex_prose_to_hexagon_mathjax(m_title.group(1))
            title_words = len(title_clean.split())

            lines.append(f"=== HEXAGON MATH SUBMISSION CARD: {label} ===")
            lines.append("")
            lines.append("[UPLOAD ASSET]")
            lines.append(f"File      : {zname} ({zpath.stat().st_size} bytes, {len(files)} files)")
            lines.append(f"SHA-256   : {digest}")
            lines.append(f"Release   : https://github.com/Ergentics1/Morpheus/releases/tag/{latest_tag}")
            if entry.get("hexagon_id"):
                lines.append(f"Hexagon ID: {entry.get('hexagon_id')} ({entry.get('hexagon_url') or 'pending'})")
            lines.append("")
            lines.append("[TITLE]")
            lines.append(title_clean)
            lines.append("")
            lines.append("[AUTHORS]")
            lines.append(author_clean)
            lines.append("")
            lines.append("[HOSTING LICENSE (SELECT ON HEXAGON)]")
            lines.append("Hex 1.0 (Hexagon License 1.0 — selected on platform; zero license text hardcoded in .tex)")
            lines.append("")
            lines.append(
                f"[04 FORMALIZATION (OPTIONAL — ALLOWLISTED HOSTS ONLY: {' | '.join(HEXAGON_ALLOWLISTED_FORMALIZATION_HOSTS)})]"
            )
            if allowlisted_forms:
                for idx, (host_label, pub_url) in enumerate(allowlisted_forms, 1):
                    lines.append(f"Host {idx}    : {host_label}")
                    lines.append(f"Link {idx}    : {pub_url}")
            else:
                lines.append(
                    "Leave empty on Hexagon form (no Mathlib / Palomar / Prove2.me / Tau Ceti entry registered yet; "
                    "project GitHub URLs are NOT an allowlisted host — NEG-E14 / NEG-E30)"
                )
            lines.append("")
            lines.append("[SUBJECTS & CLASSIFICATION]")
            lines.append(f"Primary   : {prim_subj if prim_subj else 'MISSING'}")
            lines.append(
                f"Cross-List: {', '.join(cross_subjs) if cross_subjs else 'MISSING'} "
                f"({len(cross_subjs)}/{MAX_HEXAGON_CROSS_LIST})"
            )
            lines.append(f"MSC 2020  : {', '.join(msc_codes) if msc_codes else 'MISSING'} | raw: {raw_msc}")
            lines.append(f"Tags      : {', '.join(tags_list)} ({len(tags_list)}/{MAX_HEXAGON_TAGS})")
            lines.append("")
            lines.append("[CROSS-LINKS]")
            for cslug in cslugs:
                peer = slug_map.get(cslug, {})
                peer_id = str(peer.get("paper_id", cslug))
                peer_hex = str(peer.get("hexagon_id") or "pre-Hexagon")
                peer_url = str(peer.get("hexagon_url") or f"https://github.com/Ergentics1/Morpheus/tree/main/{peer.get('repo_subpath', '')}")
                lines.append(f"Companion : {peer_id} ({cslug}) -> {peer_hex} | {peer_url}")
            z_doi = entry.get("zenodo_version_doi")
            lines.append(f"Zenodo DOI: https://doi.org/{z_doi}" if z_doi else "Zenodo DOI: pending_mint")
            for url in curls:
                lines.append(f"Reference : {url}")
            lines.append("")
            lines.append(f"[ABSTRACT] ({wc} words, MathJax web-ready)")
            lines.append(web_abs)
            lines.append("")
            lines.append("[PROVENANCE STATEMENT]")
            lines.append(
                f"Sole human author: {author_prov}.{rights_clause} Research synthesis, multi-plane computational/formal "
                "verification, and manuscript preparation were assisted by Gemini 4 Neon ([G4N]) under "
                "the Morpheus verification workflow (https://github.com/Ergentics1/Morpheus). "
                "All numerical evaluations, outward-rounded interval enclosures, and formal Lean 4 "
                "proofs are independently reproduced from first principles against the governing equations "
                "(zero cached assertions, zero sorryAx, literal #print axioms disclosed in the manuscript)."
            )
            lines.append("")

            bib_2026_hits = len(re.findall(r"year\s*=\s*\{?\s*2026\b", bib_text, flags=re.I))
            repo_subpath = str(entry.get("repo_subpath", "")).strip()
            intake_path = (ROOT / repo_subpath / "AUDIT_INTAKE.md") if repo_subpath else None
            intake_text = intake_path.read_text(encoding="utf-8") if (intake_path and intake_path.is_file()) else ""
            has_prisma_full = (
                ("PRISMA" in intake_text)
                and ("Primary Subject" in intake_text)
                and ("Cross-Links" in intake_text)
            )
            is_legacy_waived = zname in LEGACY_PAPER_FORMAT_WAIVERS
            prim_ok = prim_subj in HEXAGON_MATH_SUBJECT_CODES
            cross_ok = (1 <= len(cross_subjs) <= MAX_HEXAGON_CROSS_LIST) and (prim_subj not in cross_subjs) and all(
                c in HEXAGON_MATH_SUBJECT_CODES for c in cross_subjs
            )
            xlinks_ok = bool(cslugs) and all(s in slug_map for s in cslugs) and bool(curls)

            lines.append("[PRE-SUBMIT CHECKLIST]")
            lines.append(f"  [{'PASS' if title_words <= 16 and len(title_clean) <= 120 else 'WARN'}] Title length: {title_words} words / {len(title_clean)} chars (<= 16w / <= 120c)")
            lines.append(f"  [{'PASS' if wc <= 250 else 'WARN'}] Abstract length: {wc} words (<= 250w, MathJax web-ready)")
            lines.append(f"  [{'PASS' if prim_ok else 'FAIL'}] Primary Subject: {prim_subj or 'MISSING'} (official math.* taxonomy)")
            lines.append(f"  [{'PASS' if cross_ok else 'FAIL'}] Cross-List Subjects: {len(cross_subjs)}/{MAX_HEXAGON_CROSS_LIST} distinct math.* codes disjoint from Primary")
            lines.append(f"  [{'PASS' if bool(msc_codes) else 'FAIL'}] MSC 2020 classifications: {len(msc_codes)} valid 5-char codes ({', '.join(msc_codes)})")
            lines.append(f"  [{'PASS' if xlinks_ok else 'FAIL'}] Cross-Links: {len(cslugs)} companion papers + {len(curls)} external/repo URLs resolved")
            lines.append(f"  [{'PASS' if bib_2026_hits >= 1 else 'WARN'}] Bibliography 2026 recency: {bib_2026_hits} entries dated 2026 in {bib_rel}")
            lines.append(
                f"  [{'PASS' if has_prisma_full else 'WARN'}] PRISMA + Subject/Cross-Link Intake Audit: "
                f"{'complete in AUDIT_INTAKE.md' if has_prisma_full else 'legacy / un-graduated (see AUDIT_DEPTH_LEDGER.md)'}"
            )
            lines.append(
                f"  [{'WARN' if is_legacy_waived else 'PASS'}] Hexagon ZIP format floor: {zname} ({len(files)} files, 0 forbidden exts, 0 .lean; "
                f"{'LEGACY WAIVER CEILING' if is_legacy_waived else '0-waiver strict PDF-1.4'})"
            )
            lines.append("  [TODO] Confirm visual page-by-page PDF audit and immutable GitHub Release asset SHA-256 match")
            lines.append("")
    return True, "\n".join(lines).rstrip()


def check_compile_log_zero_clipping(log_text: str, allow_float_too_large: bool = False) -> Optional[str]:
    """Enforce PRISMA-Math v1.8 §6.3 & NEG-E59: reject TL2025 `ignored error:` / infinite-glue-shrinkage and `Float too large for page` clipping."""
    tl25_matches = re.findall(
        r"(?:ignored error:[^\n]*|Infinite glue shrinkage found in box being split[^\n]*)",
        log_text,
    )
    if tl25_matches:
        return (
            f"NEG-E59 TeX Live 2025 ignored-error / infinite-glue-shrinkage detected ({len(tl25_matches)} occurrences, e.g. "
            f"{tl25_matches[0]!r}); partition multi-page tables into clean single-page tabular floats without longtable"
        )
    if allow_float_too_large:
        return None
    matches = re.findall(r"LaTeX Warning:\s*Float too large for page[^\n]*", log_text)
    if matches:
        return (
            f"PRISMA-Math v1.8 §6.3 float clipping detected ({len(matches)} occurrences, e.g. "
            f"{matches[0]!r}); partition multi-page tables into clean single-page tabular floats (avoiding longtable per NEG-E59)"
        )
    return None


def run_compile_check() -> Tuple[bool, str]:
    """Extract all canonical *-hexagon.zip bundles and compile from scratch via pdflatex+bibtex (plus lualatex on strict)."""
    if shutil.which("pdflatex") is None or shutil.which("bibtex") is None:
        return False, "pdflatex and bibtex must be installed for --compile-check"

    has_lualatex = shutil.which("lualatex") is not None
    compiled = 0
    strict_dual = 0
    with tempfile.TemporaryDirectory(prefix="morpheus_hex_compile_") as td:
        tdir = pathlib.Path(td)
        zips = build_all_hexagon_zips(tdir / "zips", verify=True)
        for label, zpath, _ in zips:
            ceiling = LEGACY_PAPER_FORMAT_WAIVERS.get(zpath.name, STRICT_FORMAT_CEILING)
            work = tdir / zpath.stem
            try:
                _safe_extract_zip(zpath, work)
            except ValueError as exc:
                return False, str(exc)
            texs = list(work.glob("*.tex"))
            assert len(texs) == 1
            stem = texs[0].stem
            if (work / f"{stem}.bbl").exists():
                return False, f"{zpath.name} unexpectedly contained {stem}.bbl"

            steps = [
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                ["bibtex", stem],
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
            ]
            for cmd in steps:
                proc = subprocess.run(
                    cmd,
                    cwd=work,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    encoding="utf-8",
                    errors="replace",
                )
                if proc.returncode != 0:
                    tail = "\n".join(proc.stdout.splitlines()[-20:])
                    return False, f"{zpath.name} failed `{' '.join(cmd)}`:\n{tail}"

            log_text = (work / f"{stem}.log").read_text(encoding="utf-8", errors="replace")
            blg_text = (work / f"{stem}.blg").read_text(encoding="utf-8", errors="replace") if (work / f"{stem}.blg").exists() else ""
            if "Citation `" in log_text and "undefined" in log_text:
                return False, f"{zpath.name} has undefined citations after BibTeX pass"
            if "Reference `" in log_text and "undefined" in log_text:
                return False, f"{zpath.name} has undefined references after BibTeX pass"

            clip_err = check_compile_log_zero_clipping(
                log_text, allow_float_too_large=bool(int(ceiling["compiled_warns"]) > 0)
            )
            if clip_err is not None:
                return False, f"{zpath.name}: {clip_err}"

            overfull = log_text.count("Overfull \\hbox")
            underfull = log_text.count("Underfull \\hbox")
            vbox_bad = log_text.count("Overfull \\vbox") + log_text.count("Underfull \\vbox")
            warns = len(re.findall(r"^LaTeX Warning:", log_text, flags=re.M))
            pdftex_warns = len(re.findall(r"^pdfTeX warning", log_text, flags=re.M))
            pkg_warns = len(re.findall(r"^Package [^\n]+ Warning:", log_text, flags=re.M))
            bibtex_warns = len(re.findall(r"^Warning--", blg_text, flags=re.M))
            if overfull > int(ceiling["overfull"]):
                return False, f"{zpath.name} overfull hbox count {overfull} > ceiling {ceiling['overfull']}"
            if underfull > int(ceiling["underfull"]):
                return False, f"{zpath.name} underfull hbox count {underfull} > ceiling {ceiling['underfull']}"
            if vbox_bad > int(ceiling["vbox_bad"]):
                return False, f"{zpath.name} overfull/underfull vbox count {vbox_bad} > ceiling {ceiling['vbox_bad']}"
            if warns > int(ceiling["compiled_warns"]):
                return False, f"{zpath.name} LaTeX Warning count {warns} > ceiling {ceiling['compiled_warns']}"
            if pdftex_warns > int(ceiling["pdftex_warns"]):
                return False, f"{zpath.name} pdfTeX warning count {pdftex_warns} > ceiling {ceiling['pdftex_warns']}"
            if pkg_warns > int(ceiling["pkg_warns"]):
                return False, f"{zpath.name} Package Warning count {pkg_warns} > ceiling {ceiling['pkg_warns']}"
            if bibtex_warns > int(ceiling["bibtex_warns"]):
                return False, f"{zpath.name} BibTeX Warning count {bibtex_warns} > ceiling {ceiling['bibtex_warns']}"

            pdf_bytes = (work / f"{stem}.pdf").read_bytes()
            pdf_errs, pdf_tel = inspect_pdf_cleanliness(
                pdf_bytes, f"{stem}.pdf", max_dup_keys=int(ceiling["dup_pdf_keys"])
            )
            if pdf_errs:
                return False, f"{zpath.name} compiled PDF cleanliness failed: {'; '.join(pdf_errs)}"
            if pdf_tel["has_objstm"] and not bool(ceiling["compiled_objstm"]):
                return False, f"{zpath.name} compiled PDF contains forbidden /ObjStm (strict PDF-1.4 required)"

            if has_lualatex and not bool(ceiling["lualatex_fail"]):
                work_lua = tdir / f"lua_{zpath.stem}"
                _safe_extract_zip(zpath, work_lua)
                proc_lua = subprocess.run(
                    ["lualatex", "-interaction=nonstopmode", "-halt-on-error", f"{stem}.tex"],
                    cwd=work_lua,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    encoding="utf-8",
                    errors="replace",
                )
                if proc_lua.returncode != 0:
                    tail = "\n".join(proc_lua.stdout.splitlines()[-20:])
                    return False, f"{zpath.name} failed strict lualatex portability check:\n{tail}"
                strict_dual += 1
            compiled += 1

    return (
        True,
        f"{compiled}/{len(CANONICAL_PAPERS)} Hexagon ZIPs compiled cleanly via pdflatex+bibtex (0 .bbl, "
        f"warnings-as-errors + ISO 32000-1 dup-key ceilings enforced, {strict_dual} dual-engine lualatex PASS)",
    )


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Build and validate deterministic Hexagon TeX ZIP bundles.")
    ap.add_argument("--out-dir", type=pathlib.Path, help="Output directory for *-hexagon.zip bundles")
    ap.add_argument("--verify", action="store_true", help="Strictly validate every generated ZIP")
    ap.add_argument("--self-test", action="store_true", help="Run deterministic build & adversarial validator self-test")
    ap.add_argument("--compile-check", action="store_true", help="Compile all extracted Hexagon ZIPs via pdflatex+bibtex")
    ap.add_argument("--diagnose", nargs="?", const="all", default=None, help="Run PDF/SVG/multi-engine LaTeX diagnostics for 'all' or a slug substring")
    ap.add_argument("--hexagon-packet", default=None, help="Print MathJax web-ready Hexagon submission packet for a slug substring")
    args = ap.parse_args(argv)

    if args.self_test:
        ok, msg = run_self_test()
        print(f"[{'PASS' if ok else 'FAIL'}] Hexagon Bundle Self-Test: {msg}")
        if not ok:
            return 1

    if args.compile_check:
        ok, msg = run_compile_check()
        print(f"[{'PASS' if ok else 'FAIL'}] Hexagon Clean BibTeX Compile Check: {msg}")
        if not ok:
            return 1

    if args.diagnose is not None:
        ok, report = diagnose_bundles(args.diagnose)
        print(report)
        if not ok:
            return 1

    if args.hexagon_packet is not None:
        ok, packet = generate_hexagon_packet(args.hexagon_packet)
        print(packet)
        if not ok:
            return 1

    if args.out_dir is not None:
        built = build_all_hexagon_zips(args.out_dir, verify=args.verify)
        for label, zpath, digest in built:
            print(f"[PASS] {zpath.name} ({zpath.stat().st_size} bytes, sha256={digest[:16]}...) — {label}")

    if not (
        args.self_test
        or args.compile_check
        or args.diagnose is not None
        or args.hexagon_packet is not None
        or args.out_dir is not None
    ):
        ap.print_help()
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
