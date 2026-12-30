#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""End-to-End Pure-Vector TikZ Figure Pipeline, Verifier, & Visual QA Builder for Morpheus.

Enforces PRISMA-Math v1.8+ end-to-end pure-TikZ graphical provenance:
  - Canonical colorblind-safe Okabe-Ito / Morpheus palette & standalone %PDF-1.4 header
  - Zero-trust source audit: standalone + tikz/pgfplots, %PDF-1.4 + pdfobjcompresslevel=0,
    ZERO nested \\includegraphics (blocks dummy .tex wrappers over opaque PNG/PDF exports),
    zero TeX execution/obfuscation/macro-bomb primitives (CI-3 / S8), zero longtable (NEG-E59),
    zero Layer-B software-engineering/testing jargon (I48 / B27), zero license bleed (I29)
  - Strict binary vector PDF audit: %PDF-1.4, Creator=TeX, 0 /ObjStm, 0 /Subtype /Image,
    0 /Type3, 0 /OpenAction, 0 local path leaks, valid MediaBox geometry
  - Isolated relative-path pdflatex compilation (--compile) & clean-room parity (--reproduce)
  - Automated multi-page Visual QA Contact Sheet (--qa-sheet) stitching manuscript pages 1-3
    and all paper/figures/*.pdf plates for direct page-by-page inspection
  - Parameterized PRISMA-Math v1.8 four-stage flow + 6-axis C_cal TikZ emitter (--emit-prisma-fig)

Pure Python 3.12 standard library only (zero third-party deps, -W error, CI-16 v2.1.0 clean).
"""

from __future__ import annotations

import argparse
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib
from typing import Dict, List, Optional, Sequence, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent

QA_DPI_TIERS: Tuple[int, int] = (150, 300)
MIN_PPM_BY_DPI: Dict[int, int] = {
    150: 5905,   # round(150 / 0.0254) = 5906 ppm (allow 1 ppm rounding floor)
    300: 11811,  # round(300 / 0.0254) = 11811 ppm (matches CI-4 MIN_PNG_PPM)
}
_PDFBOX_JARS: Tuple[str, ...] = (
    "/usr/share/java/pdfbox.jar",
    "/usr/share/java/fontbox.jar",
    "/usr/share/java/commons-logging.jar",
)

# Canonical Okabe-Ito / Morpheus colorblind-safe vector palette (RGB 0..255).
MORPHEUS_TIKZ_PALETTE: Dict[str, Tuple[int, int, int]] = {
    "colBlue": (25, 95, 175),
    "colTeal": (15, 135, 125),
    "colOrange": (210, 110, 15),
    "colPurple": (135, 40, 125),
    "colGreen": (30, 130, 65),
    "colRed": (185, 45, 35),
    "colGray": (115, 125, 135),
}

_TEX_EXEC_RULES: Tuple[Tuple[str, re.Pattern[str]], ...] = (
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
    ("longtable_tl2025", re.compile(r"\\usepackage(?:\[[^\]]*\])?\{[^}]*\blongtable\b[^}]*\}|\\begin\{longtable\}")),
    ("nested_includegraphics", re.compile(r"\\includegraphics(?:\[[^\]]*\])?\{")),
)
_RECURSIVE_DEF_RX = re.compile(r"\\def\s*\\([A-Za-z]+)\s*\{([^{}]*)\}")
_LAYER_B_JARGON_RX = re.compile(
    r"(?:\b(?:six-plane|four-plane|five-plane|isolated\s+sandbox|compiled\s+verifiers?|"
    r"zero-trust|SplitMix64|FNV-1a|seam\s+hash|bwrap|lake\s+comparator|nanoda|con-ron|"
    r"pull\s+request\s*#|engineering\s+jargon|testing\s+jargon|zero-tautology|unit\s+test|"
    r"hardcoded|bug\s+fix|software-engineering|github\.com)\b)",
    re.IGNORECASE,
)
_LICENSE_BLEED_RX = re.compile(
    r"(?:Creative\s+Commons|CC[\s~]+BY|Apache\s+License|MIT\s+License|"
    r"SPDX-License-Identifier|\bHex\s+1\.0\b)",
    re.IGNORECASE,
)
_PDF_LEAK_RX = re.compile(
    rb"("
    + rb"/" + rb"home/[A-Za-z0-9._-]+/"
    + rb"|/" + rb"Users/[A-Za-z0-9._-]+/"
    + rb"|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\"
    + rb"|file:" + rb"///)"
)
_MEDIABOX_RX = re.compile(
    rb"/MediaBox\s*\[\s*([-0-9.]+)\s+([-0-9.]+)\s+([-0-9.]+)\s+([-0-9.]+)\s*\]"
)
_INC_PDF_RX = re.compile(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}")


def strip_tex_comments(src: str) -> str:
    """Strip TeX line comments while preserving escaped percent signs (\\%)."""
    out: List[str] = []
    for line in src.splitlines():
        i = 0
        cut = len(line)
        while i < len(line):
            ch = line[i]
            if ch == "\\" and i + 1 < len(line):
                i += 2
                continue
            if ch == "%":
                cut = i
                break
            i += 1
        out.append(line[:cut])
    return "\n".join(out)


def render_tikz_preamble(*, use_pgfplots: bool = False, extra_tikz_libs: Sequence[str] = ()) -> str:
    """Return the canonical Morpheus standalone pure-vector TikZ %PDF-1.4 preamble."""
    lines = [
        "% Copyright (c) 2026 Ergentics, LLC. All rights reserved.",
        "% Author: Ashton Wilson (Ergentics, LLC)",
        r"\ifdefined\pdfminorversion\pdfminorversion=4\fi",
        r"\ifdefined\pdfobjcompresslevel\pdfobjcompresslevel=0\fi",
        r"\documentclass[tikz,border=4pt]{standalone}",
        r"\usepackage[T1]{fontenc}",
        r"\usepackage{lmodern}",
        r"\usepackage{amsmath,amssymb}",
    ]
    if extra_tikz_libs:
        lines.append(r"\usetikzlibrary{" + ",".join(extra_tikz_libs) + "}")
    if use_pgfplots:
        lines.extend([
            r"\usepackage{pgfplots}",
            r"\pgfplotsset{compat=1.18}",
            r"\usepgfplotslibrary{groupplots}",
        ])
    return "\n".join(lines) + "\n"


def render_palette_defs(indent: str = "  ") -> str:
    """Return standardized colorblind-safe \\definecolor lines for TikZ scopes."""
    return "\n".join(
        f"{indent}\\definecolor{{{name}}}{{RGB}}{{{r},{g},{b}}}"
        for name, (r, g, b) in MORPHEUS_TIKZ_PALETTE.items()
    )


def render_prisma_math_flow_tex(
    *,
    identified: int,
    screened: int,
    eligible: int,
    included: int,
    version_tag: str = "PRISMA-Math v1.8",
    id_note: str = r"Archival primaries, monographs, \& standards",
    screen_excl: str = r"duplicate preprints \& non-archival notes",
    elig_excl: str = r"secondary surveys without primary proofs",
    inc_excl: str = r"excluded records; errata reconciled",
    inc_note: str = r"$100\%$ cited academic primaries",
    panel_b_rows: Optional[Sequence[Tuple[str, str, str, str]]] = None,
) -> str:
    """Emit a publication-ready standalone pure-TikZ PRISMA-Math flow (+ optional 6-axis C_cal) plate."""
    if not (identified >= screened >= eligible >= included >= 1):
        raise ValueError(
            f"PRISMA counts must be monotone positive: {identified}>={screened}>={eligible}>={included}>=1"
        )
    d1 = identified - screened
    d2 = screened - eligible
    d3 = eligible - included
    pre = render_tikz_preamble(use_pgfplots=False, extra_tikz_libs=("arrows.meta", "positioning"))
    pal = render_palette_defs("  ")

    panel_a = (
        f"  \\begin{{scope}}[xshift=0cm, yshift=0cm]\n"
        f"    \\node[font=\\scriptsize\\bfseries, anchor=south west] at (-0.10, 5.78)\n"
        f"      {{(a) {version_tag} Screening Flow (${identified} \\to {included}$)}};\n"
        f"    \\node[draw=colBlue, thick, fill=colBlue!10, rounded corners=2pt, text width=3.85cm, "
        f"align=center, inner sep=3pt, font=\\tiny] (s1) at (1.96, 5.02)\n"
        f"      {{\\textbf{{1.\\ Identification ($n = {identified}$)}}\\\\{id_note}}};\n"
        f"    \\node[draw=colTeal, thick, fill=colTeal!10, rounded corners=2pt, text width=3.85cm, "
        f"align=center, inner sep=3pt, font=\\tiny] (s2) at (1.96, 3.62)\n"
        f"      {{\\textbf{{2.\\ Screening ($n = {screened}$)}}\\\\Deduplicated primaries with verified DOIs / ISBNs}};\n"
        f"    \\node[draw=colOrange, thick, fill=colOrange!12, rounded corners=2pt, text width=3.85cm, "
        f"align=center, inner sep=3pt, font=\\tiny] (s3) at (1.96, 2.22)\n"
        f"      {{\\textbf{{3.\\ Eligibility ($n = {eligible}$)}}\\\\Full-text governing-equation \\& scope audit}};\n"
        f"    \\node[draw=colPurple, thick, fill=colPurple!12, rounded corners=2pt, text width=3.85cm, "
        f"align=center, inner sep=3pt, font=\\tiny] (s4) at (1.96, 0.82)\n"
        f"      {{\\textbf{{4.\\ Included ($n = {included}$)}}\\\\{inc_note}}};\n"
        f"    \\draw[->, thick, black] (s1.south) -- (s2.north);\n"
        f"    \\draw[->, thick, black] (s2.south) -- (s3.north);\n"
        f"    \\draw[->, thick, black] (s3.south) -- (s4.north);\n"
        f"    \\node[draw=gray!65, fill=gray!8, rounded corners=2pt, text width=2.55cm, "
        f"align=flush left, inner sep=3pt, font=\\tiny] (e1) at (5.72, 4.32)\n"
        f"      {{$-{d1}$ {screen_excl}}};\n"
        f"    \\node[draw=gray!65, fill=gray!8, rounded corners=2pt, text width=2.55cm, "
        f"align=flush left, inner sep=3pt, font=\\tiny] (e2) at (5.72, 2.92)\n"
        f"      {{$-{d2}$ {elig_excl}}};\n"
        f"    \\node[draw=colRed!70, fill=colRed!8, rounded corners=2pt, text width=2.55cm, "
        f"align=flush left, inner sep=3pt, font=\\tiny] (e3) at (5.72, 1.52)\n"
        f"      {{$-{d3}$ {inc_excl}}};\n"
        f"    \\draw[->, gray!75] (1.96, 4.32) -- (e1.west);\n"
        f"    \\draw[->, gray!75] (1.96, 2.92) -- (e2.west);\n"
        f"    \\draw[->, colRed!75] (1.96, 1.52) -- (e3.west);\n"
        f"  \\end{{scope}}\n"
    )

    if panel_b_rows is None:
        panel_b_rows = (
            (r"Scope ($c_{\mathrm{scope}}$)", "Explicit full vs.\\ narrower theorem scope", "colBlue", "1.00"),
            (r"Deterministic ($c_{\mathrm{det}}$)", "Independent evaluated paired controls", "colTeal", "1.00"),
            (r"Statistical ($c_{\mathrm{stat}}$)", r"Exact Clopper--Pearson $95\%$ CIs \& DKW", "colOrange", "1.00"),
            (r"Realizability ($c_{\mathrm{real}}$)", "Non-vacuous domain witnesses \\& datasets", "colPurple", "1.00"),
            (r"Dimensional ($c_{\mathrm{dim}}$)", "RG-6 homogeneity \\& scaling exponents", "colGreen", "1.00"),
            (r"Lexical ($c_{\mathrm{lex}}$)", "APA~7th, pure-TikZ plates, zero drift", "colRed", "1.00"),
        )

    ys = (5.20, 4.36, 3.52, 2.68, 1.84, 1.00)
    row_lines: List[str] = []
    for (lbl, desc, col, score), yy in zip(panel_b_rows, ys):
        row_lines.append(
            f"    \\node[font=\\tiny\\bfseries, anchor=west] at (0.0, {yy:.2f}) {{{lbl}}};\n"
            f"    \\fill[{col}!82] (0.0, {yy - 0.42:.2f}) rectangle (7.30, {yy - 0.12:.2f});\n"
            f"    \\draw[{col}, thick] (0.0, {yy - 0.42:.2f}) rectangle (7.30, {yy - 0.12:.2f});\n"
            f"    \\node[white, font=\\tiny\\bfseries, anchor=west] at (0.10, {yy - 0.27:.2f}) {{{desc}}};\n"
            f"    \\node[{col}, font=\\tiny\\bfseries, anchor=west] at (7.40, {yy - 0.27:.2f}) {{${score}$}};"
        )
    panel_b = (
        "  \\begin{scope}[xshift=7.75cm, yshift=0cm]\n"
        "    \\node[font=\\scriptsize\\bfseries, anchor=south west] at (-0.05, 5.78)\n"
        "      {(b) Six-Axis Qualified Consistency Summary ($C_{\\mathrm{cal}}$)};\n"
        + "\n".join(row_lines)
        + "\n    \\node[draw=colBlue, thick, fill=colBlue!8, rounded corners=2pt, text width=7.85cm, "
        "align=center, inner sep=3.5pt, font=\\tiny] at (3.95, 0.14)\n"
        "      {Qualified internal consistency index $C_{\\mathrm{cal}} = (\\prod_{i=1}^6 c_i)^{1/6}$"
        "\\\\[-1pt](distinct from external physical completeness)};\n"
        "  \\end{scope}\n"
    )

    return (
        pre
        + "\n\\begin{document}\n"
        + "\\begin{tikzpicture}[font=\\scriptsize, >=Stealth]\n"
        + pal
        + "\n"
        + panel_a
        + "\n"
        + panel_b
        + "\\end{tikzpicture}\n"
        + "\\end{document}\n"
    )


def audit_tikz_source(tex_src: str, label: str) -> List[str]:
    """Audit standalone TikZ figure .tex source under zero trust."""
    errs: List[str] = []
    stripped = strip_tex_comments(tex_src)
    if "\\documentclass" not in stripped or "standalone" not in stripped:
        errs.append(f"{label}: figure source must use standalone documentclass")
    if "tikz" not in stripped and "pgfplots" not in stripped:
        errs.append(f"{label}: figure source must draw via tikz or pgfplots")
    if "\\pdfminorversion=4" not in stripped or "\\pdfobjcompresslevel=0" not in stripped:
        errs.append(f"{label}: missing %PDF-1.4 zero-ObjStm header (\\pdfminorversion=4 & \\pdfobjcompresslevel=0)")
    for rid, rx in _TEX_EXEC_RULES:
        if rx.search(stripped):
            errs.append(f"{label}: forbidden TeX construct ({rid}) in standalone TikZ source")
    for m in _RECURSIVE_DEF_RX.finditer(stripped):
        mname, body = m.group(1), m.group(2)
        if re.search(rf"\\{re.escape(mname)}(?![A-Za-z])", body):
            errs.append(f"{label}: recursive TeX macro-bomb \\def\\{mname}")
    m_j = _LAYER_B_JARGON_RX.search(stripped)
    if m_j:
        errs.append(f"{label}: Layer-B engineering/testing jargon `{m_j.group(0)}` forbidden inside figure (I48)")
    m_lic = _LICENSE_BLEED_RX.search(stripped)
    if m_lic:
        errs.append(f"{label}: software/hosting license bleed `{m_lic.group(0)}` forbidden inside figure (I29)")
    if _PDF_LEAK_RX.search(tex_src.encode("utf-8", errors="replace")):
        errs.append(f"{label}: local filesystem path leak in figure source")
    return errs


def extract_pdf_mediabox(pdf_bytes: bytes) -> Optional[Tuple[float, float]]:
    """Extract (width_pt, height_pt) from the first /MediaBox entry in an uncompressed PDF."""
    m = _MEDIABOX_RX.search(pdf_bytes)
    if not m:
        return None
    x0, y0, x1, y1 = (float(m.group(i)) for i in range(1, 5))
    return (x1 - x0, y1 - y0)


def audit_tikz_pdf(pdf_bytes: bytes, label: str, *, require_tex_creator: bool = True) -> List[str]:
    """Audit a compiled standalone TikZ PDF for pure-vector %PDF-1.4 compliance."""
    errs: List[str] = []
    if not pdf_bytes.startswith(b"%PDF-1.4"):
        errs.append(f"{label}: PDF header must be %PDF-1.4 (got {pdf_bytes[:10]!r})")
    if b"/ObjStm" in pdf_bytes:
        errs.append(f"{label}: compressed /ObjStm forbidden (must set \\pdfobjcompresslevel=0)")
    if re.search(rb"/Subtype\s*/Image\b", pdf_bytes):
        errs.append(f"{label}: raster /Subtype /Image object forbidden in pure-vector TikZ figure")
    if re.search(rb"/Subtype\s*/Type3\b|/Type3\b", pdf_bytes):
        errs.append(f"{label}: bitmap /Type3 font forbidden in pure-vector TikZ figure")
    if b"/OpenAction" in pdf_bytes or b"/JavaScript" in pdf_bytes or b"/Launch" in pdf_bytes:
        errs.append(f"{label}: active PDF object (/OpenAction, /JavaScript, /Launch) forbidden")
    if _PDF_LEAK_RX.search(pdf_bytes):
        errs.append(f"{label}: local filesystem path leak inside figure PDF")
    if require_tex_creator and b"/Creator (TeX)" not in pdf_bytes and b"/Creator(TeX)" not in pdf_bytes:
        errs.append(f"{label}: missing /Creator (TeX) provenance marker (not compiled from TeX/TikZ)")
    mb = extract_pdf_mediabox(pdf_bytes)
    if mb is None:
        errs.append(f"{label}: missing /MediaBox geometry")
    else:
        w, h = mb
        if not (40.0 <= w <= 1200.0 and 30.0 <= h <= 1000.0):
            errs.append(f"{label}: degenerate /MediaBox dimensions ({w:.1f}pt x {h:.1f}pt)")
    return errs


def compile_single_tikz(
    tex_path: pathlib.Path,
    *,
    out_pdf: Optional[pathlib.Path] = None,
) -> Tuple[bool, bytes, List[str]]:
    """Compile one standalone TikZ .tex file inside an isolated temp directory with zero warnings."""
    src = tex_path.read_text(encoding="utf-8")
    src_errs = audit_tikz_source(src, tex_path.name)
    if src_errs:
        return False, b"", src_errs
    if shutil.which("pdflatex") is None:
        return False, b"", ["pdflatex not found on PATH"]

    with tempfile.TemporaryDirectory(prefix="morpheus_tikz_") as td:
        tdir = pathlib.Path(td)
        local_tex = tdir / tex_path.name
        local_tex.write_text(src, encoding="utf-8")
        proc = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", tex_path.name],
            cwd=str(tdir),
            shell=False,
            capture_output=True,
            text=True,
            check=False,
            timeout=60,
        )
        log_path = tdir / (tex_path.stem + ".log")
        log_text = log_path.read_text(encoding="utf-8", errors="replace") if log_path.is_file() else proc.stdout
        errs: List[str] = []
        if proc.returncode != 0:
            errs.append(f"{tex_path.name}: pdflatex exit {proc.returncode}")
        for line in log_text.splitlines():
            if (
                "Overfull \\hbox" in line
                or "Overfull \\vbox" in line
                or "Underfull \\hbox" in line
                or "ignored error:" in line
                or "Infinite glue shrinkage" in line
                or "LaTeX Warning:" in line
                or "Package pgfplots Warning:" in line
            ):
                errs.append(f"{tex_path.name}: {line.strip()}")
        built_pdf = tdir / (tex_path.stem + ".pdf")
        if not built_pdf.is_file():
            errs.append(f"{tex_path.name}: compiled PDF not produced")
            return False, b"", errs
        pdf_bytes = built_pdf.read_bytes()
        errs.extend(audit_tikz_pdf(pdf_bytes, built_pdf.name, require_tex_creator=True))
        if errs:
            return False, pdf_bytes, errs
        if out_pdf is not None:
            out_pdf.parent.mkdir(parents=True, exist_ok=True)
            out_pdf.write_bytes(pdf_bytes)
        return True, pdf_bytes, []


def verify_paper_figures(paper_dir: pathlib.Path, *, reproduce: bool = False) -> Tuple[bool, str, List[str]]:
    """Verify 1:1 pure-TikZ source-to-PDF provenance for all figures in a paper workspace."""
    paper_sub = paper_dir / "paper"
    fig_dir = paper_sub / "figures"
    tex_candidates = sorted(p for p in paper_sub.glob("*.tex") if p.is_file())
    if not tex_candidates:
        return False, f"{paper_dir}: no paper/*.tex found", [f"{paper_dir}: missing paper/*.tex"]
    main_tex = tex_candidates[0]
    stripped_main = strip_tex_comments(main_tex.read_text(encoding="utf-8"))
    included_stems: List[str] = []
    errs: List[str] = []
    for raw_arg in _INC_PDF_RX.findall(stripped_main):
        arg = raw_arg.strip()
        if not arg.lower().endswith(".pdf"):
            errs.append(f"{main_tex.name}: non-PDF \\includegraphics{{{arg}}}")
            continue
        stem = pathlib.Path(arg).stem
        if stem not in included_stems:
            included_stems.append(stem)

    if not fig_dir.is_dir():
        return (len(included_stems) == 0 and not errs), f"{paper_dir.name}: 0 figures", errs

    pdfs = sorted(fig_dir.glob("*.pdf"))
    for stem in included_stems:
        tpath = fig_dir / f"{stem}.tex"
        ppath = fig_dir / f"{stem}.pdf"
        if not tpath.is_file():
            errs.append(f"{paper_dir.name}: missing paired TikZ source paper/figures/{stem}.tex")
        if not ppath.is_file():
            errs.append(f"{paper_dir.name}: missing compiled PDF paper/figures/{stem}.pdf")

    checked = 0
    for ppath in pdfs:
        stem = ppath.stem
        tpath = fig_dir / f"{stem}.tex"
        if not tpath.is_file():
            errs.append(f"{paper_dir.name}: orphan binary figure without paired .tex: {ppath.name}")
            continue
        checked += 1
        errs.extend(audit_tikz_source(tpath.read_text(encoding="utf-8"), f"{paper_dir.name}/{tpath.name}"))
        disk_bytes = ppath.read_bytes()
        errs.extend(audit_tikz_pdf(disk_bytes, f"{paper_dir.name}/{ppath.name}", require_tex_creator=True))
        if reproduce:
            ok_c, rebuilt, c_errs = compile_single_tikz(tpath, out_pdf=None)
            if not ok_c:
                errs.extend(f"{paper_dir.name}: reproduce failed: {e}" for e in c_errs)
            else:
                mb_disk = extract_pdf_mediabox(disk_bytes)
                mb_new = extract_pdf_mediabox(rebuilt)
                if mb_disk and mb_new:
                    if abs(mb_disk[0] - mb_new[0]) > 0.5 or abs(mb_disk[1] - mb_new[1]) > 0.5:
                        errs.append(
                            f"{paper_dir.name}/{ppath.name}: MediaBox drift "
                            f"disk={mb_disk} vs rebuilt={mb_new}"
                        )
    ok = len(errs) == 0
    summary = (
        f"{paper_dir.name}: {checked}/{len(pdfs)} pure-TikZ figures verified "
        f"(included={len(included_stems)}, reproduce={reproduce}, errors={len(errs)})"
    )
    return ok, summary, errs


def build_qa_sheet(paper_dir: pathlib.Path, out_pdf: pathlib.Path) -> Tuple[bool, str]:
    """Build a visual QA contact-sheet PDF stitching manuscript pages 1-3 and all figure PDFs."""
    if shutil.which("pdflatex") is None:
        return False, "pdflatex not found on PATH"
    paper_sub = paper_dir / "paper"
    fig_dir = paper_sub / "figures"
    main_pdfs = sorted(p for p in paper_sub.glob("*.pdf") if p.is_file())
    fig_pdfs = sorted(fig_dir.glob("*.pdf")) if fig_dir.is_dir() else []

    with tempfile.TemporaryDirectory(prefix="morpheus_qa_sheet_") as td:
        tdir = pathlib.Path(td)
        body_parts: List[str] = []
        if main_pdfs:
            mp = tdir / "manuscript.pdf"
            mp.write_bytes(main_pdfs[0].read_bytes())
            body_parts.append(r"\includepdf[pages=1-3,frame]{manuscript.pdf}")
        for idx, fp in enumerate(fig_pdfs, 1):
            local_name = f"fig_{idx:02d}.pdf"
            data = fp.read_bytes()
            (tdir / local_name).write_bytes(data)
            mb = extract_pdf_mediabox(data)
            dim_txt = f"{mb[0]:.1f}pt x {mb[1]:.1f}pt" if mb else "unknown MediaBox"
            safe_name = fp.name.replace("_", r"\_")
            body_parts.append(
                "\\clearpage\n"
                "\\begin{center}\n"
                f"  {{\\large\\bfseries Figure {idx:02d}: \\texttt{{{safe_name}}} ({dim_txt})\\par}}\n"
                "  \\vspace{1.2em}\n"
                f"  \\fbox{{\\includegraphics[width=0.92\\textwidth,height=0.82\\textheight,keepaspectratio]{{{local_name}}}}}\n"
                "\\end{center}\n"
            )
        qa_tex = (
            "\\ifdefined\\pdfminorversion\\pdfminorversion=4\\fi\n"
            "\\ifdefined\\pdfobjcompresslevel\\pdfobjcompresslevel=0\\fi\n"
            "\\documentclass[11pt,letterpaper]{article}\n"
            "\\usepackage[T1]{fontenc}\n"
            "\\usepackage{lmodern}\n"
            "\\usepackage[margin=0.6in]{geometry}\n"
            "\\usepackage{graphicx,pdfpages}\n"
            "\\pagestyle{empty}\n"
            "\\begin{document}\n"
            + "\n".join(body_parts)
            + "\n\\end{document}\n"
        )
        (tdir / "qa_sheet.tex").write_text(qa_tex, encoding="utf-8")
        proc = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "qa_sheet.tex"],
            cwd=str(tdir),
            shell=False,
            capture_output=True,
            text=True,
            check=False,
            timeout=90,
        )
        built = tdir / "qa_sheet.pdf"
        if proc.returncode != 0 or not built.is_file():
            return False, f"qa_sheet pdflatex failed (rc={proc.returncode})"
        out_pdf.parent.mkdir(parents=True, exist_ok=True)
        out_pdf.write_bytes(built.read_bytes())
        return True, f"Built QA contact sheet {out_pdf} ({len(fig_pdfs)} figures + manuscript frontmatter)"


def detect_rasterizer() -> Optional[str]:
    """Detect an offline PDF-to-PNG rasterizer (`pdftoppm` preferred, else preinstalled `pdfbox`)."""
    if shutil.which("pdftoppm") is not None:
        return "pdftoppm"
    if shutil.which("java") is not None and all(pathlib.Path(j).is_file() for j in _PDFBOX_JARS):
        return "pdfbox"
    return None


def _paeth_predictor(a: int, b: int, c: int) -> int:
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _build_synthetic_rgb_png(
    w: int,
    h: int,
    *,
    dpi: Optional[int] = 300,
    ink_box: Optional[Tuple[int, int, int, int]] = None,
    phys_override: Optional[Tuple[int, int, int]] = None,
) -> bytes:
    """Build a minimal valid 8-bit RGB PNG (filter=0) in pure stdlib for 150/300 DPI self-tests."""
    def _chunk(ctype: bytes, payload: bytes) -> bytes:
        crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
        return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)

    parts = [b"\x89PNG\r\n\x1a\n"]
    parts.append(_chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)))
    if phys_override is not None:
        parts.append(_chunk(b"pHYs", struct.pack(">IIB", phys_override[0], phys_override[1], phys_override[2])))
    elif dpi is not None:
        ppm = round(dpi / 0.0254)
        parts.append(_chunk(b"pHYs", struct.pack(">IIB", ppm, ppm, 1)))
    rows = bytearray()
    for y in range(h):
        rows.append(0)
        row = bytearray(b"\xff\xff\xff" * w)
        if ink_box is not None:
            x0, y0, x1, y1 = ink_box
            if y0 <= y < y1:
                for x in range(max(0, x0), min(w, x1)):
                    off = x * 3
                    row[off] = 25
                    row[off + 1] = 95
                    row[off + 2] = 175
        rows.extend(row)
    parts.append(_chunk(b"IDAT", zlib.compress(bytes(rows))))
    parts.append(_chunk(b"IEND", b""))
    return b"".join(parts)


def inspect_rendered_png(
    png_bytes: bytes,
    *,
    dpi: int,
    label: str,
    expected_mb_pt: Optional[Tuple[float, float]] = None,
    require_phys: bool = True,
    check_edge_clipping: bool = True,
) -> Tuple[Dict[str, object], List[str]]:
    """Pure-stdlib PNG CRC-32, pHYs DPI, MediaBox-to-pixel, ink-density, & edge-clipping audit."""
    errs: List[str] = []
    metrics: Dict[str, object] = {"dpi": dpi, "width": 0, "height": 0, "ink_ratio": 0.0, "phys": None}
    if len(png_bytes) < 33 or png_bytes[:8] != b"\x89PNG\r\n\x1a\n":
        return metrics, [f"{label}@{dpi}dpi: invalid PNG signature"]

    pos = 8
    w = h = bd = ct = 0
    saw_ihdr = saw_idat = saw_iend = False
    phys: Optional[Tuple[int, int, int]] = None
    idat = bytearray()

    while pos + 12 <= len(png_bytes):
        length = struct.unpack(">I", png_bytes[pos : pos + 4])[0]
        if pos + 12 + length > len(png_bytes):
            errs.append(f"{label}@{dpi}dpi: truncated PNG chunk")
            break
        ctype_b = png_bytes[pos + 4 : pos + 8]
        cdata = png_bytes[pos + 8 : pos + 8 + length]
        crc_stored = struct.unpack(">I", png_bytes[pos + 8 + length : pos + 12 + length])[0]
        if (zlib.crc32(ctype_b + cdata) & 0xFFFFFFFF) != crc_stored:
            errs.append(f"{label}@{dpi}dpi: PNG CRC-32 mismatch in chunk {ctype_b!r}")
        if ctype_b == b"IHDR":
            saw_ihdr = True
            w, h, bd, ct, comp, filt, interl = struct.unpack(">IIBBBBB", cdata)
            if bd != 8 or ct not in (0, 2, 6) or comp != 0 or filt != 0 or interl != 0:
                errs.append(f"{label}@{dpi}dpi: unsupported PNG format (bd={bd}, ct={ct}, interl={interl})")
        elif ctype_b == b"pHYs" and length == 9:
            phys = struct.unpack(">IIB", cdata)
        elif ctype_b == b"IDAT":
            saw_idat = True
            idat.extend(cdata)
        elif ctype_b in (b"tEXt", b"iTXt", b"zTXt", b"eXIf"):
            errs.append(f"{label}@{dpi}dpi: forbidden PNG metadata chunk {ctype_b.decode('ascii')}")
        elif ctype_b == b"IEND":
            saw_iend = True
            break
        pos += 12 + length

    metrics["width"] = w
    metrics["height"] = h
    metrics["phys"] = phys

    if not (saw_ihdr and saw_idat and saw_iend) or w == 0 or h == 0:
        errs.append(f"{label}@{dpi}dpi: malformed PNG structure")
        return metrics, errs

    min_ppm = MIN_PPM_BY_DPI.get(dpi, round(dpi / 0.0254) - 1)
    if phys is not None:
        px, py, unit = phys
        if unit != 1 or px < min_ppm or py < min_ppm:
            errs.append(
                f"{label}@{dpi}dpi: pHYs physical resolution below {dpi} DPI floor "
                f"({px}x{py} ppm, unit={unit}; require >= {min_ppm} ppm)"
            )
    elif require_phys:
        errs.append(f"{label}@{dpi}dpi: missing pHYs physical DPI chunk (require >= {min_ppm} ppm)")

    if expected_mb_pt is not None:
        exp_w = round(expected_mb_pt[0] * dpi / 72.0)
        exp_h = round(expected_mb_pt[1] * dpi / 72.0)
        if abs(w - exp_w) > 3 or abs(h - exp_h) > 3:
            errs.append(
                f"{label}@{dpi}dpi: pixel dimensions {w}x{h} deviate from MediaBox "
                f"expectation {exp_w}x{exp_h} (tolerance +/-3px)"
            )

    try:
        raw = zlib.decompress(bytes(idat))
    except zlib.error as exc:
        errs.append(f"{label}@{dpi}dpi: IDAT zlib decompress failed: {exc}")
        return metrics, errs

    bpp = 3 if ct == 2 else (4 if ct == 6 else 1)
    stride = w * bpp
    if len(raw) < h * (stride + 1):
        errs.append(f"{label}@{dpi}dpi: truncated decoded scanlines")
        return metrics, errs

    # Unfilter scanlines (O(1) slice fast-path for filter=0) and measure ink + outer-margin clipping
    # using C-speed bytes.translate + int.bit_count() (zero third-party deps).
    nonwhite_lut = bytes(1 if v < 245 else 0 for v in range(256))
    alpha_lut = bytes(1 if v > 10 else 0 for v in range(256))
    margin_px = 4 if dpi >= 300 else 2
    margin_bytes = margin_px * bpp
    ink_pixels = 0
    clipped_edges: set[str] = set()
    prev_row = bytearray(stride)
    white_row_bytes = b"\xff" * stride

    for y in range(h):
        row_off = y * (stride + 1)
        ftype = raw[row_off]
        src_slice = raw[row_off + 1 : row_off + 1 + stride]
        if ftype == 0:
            cur = src_slice
        else:
            buf = bytearray(src_slice)
            if ftype == 1:
                for i in range(bpp, stride):
                    buf[i] = (buf[i] + buf[i - bpp]) & 0xFF
            elif ftype == 2:
                for i in range(stride):
                    buf[i] = (buf[i] + prev_row[i]) & 0xFF
            elif ftype == 3:
                for i in range(stride):
                    left = buf[i - bpp] if i >= bpp else 0
                    buf[i] = (buf[i] + ((left + prev_row[i]) >> 1)) & 0xFF
            elif ftype == 4:
                for i in range(stride):
                    left = buf[i - bpp] if i >= bpp else 0
                    up = prev_row[i]
                    ul = prev_row[i - bpp] if i >= bpp else 0
                    buf[i] = (buf[i] + _paeth_predictor(left, up, ul)) & 0xFF
            else:
                errs.append(f"{label}@{dpi}dpi: unknown PNG filter type {ftype}")
                return metrics, errs
            cur = bytes(buf)
        prev_row = bytearray(cur)

        if cur == white_row_bytes:
            continue

        mask = cur.translate(nonwhite_lut)
        if b"\x01" not in mask:
            continue

        is_top = y < margin_px
        is_bot = y >= h - margin_px
        if bpp == 3:
            r_bits = int.from_bytes(mask[0::3], "little")
            g_bits = int.from_bytes(mask[1::3], "little")
            b_bits = int.from_bytes(mask[2::3], "little")
            ink_bits = r_bits | g_bits | b_bits
            ink_pixels += ink_bits.bit_count()
            if check_edge_clipping and ink_bits:
                if is_top:
                    clipped_edges.add("top")
                if is_bot:
                    clipped_edges.add("bottom")
                if b"\x01" in mask[:margin_bytes]:
                    clipped_edges.add("left")
                if b"\x01" in mask[stride - margin_bytes :]:
                    clipped_edges.add("right")
        elif bpp == 4:
            a_mask = cur[3::4].translate(alpha_lut)
            r_bits = int.from_bytes(mask[0::4], "little")
            g_bits = int.from_bytes(mask[1::4], "little")
            b_bits = int.from_bytes(mask[2::4], "little")
            a_bits = int.from_bytes(a_mask, "little")
            ink_bits = (r_bits | g_bits | b_bits) & a_bits
            ink_pixels += ink_bits.bit_count()
            if check_edge_clipping and ink_bits:
                if is_top:
                    clipped_edges.add("top")
                if is_bot:
                    clipped_edges.add("bottom")
                if ink_bits & ((1 << (8 * margin_px)) - 1):
                    clipped_edges.add("left")
                if ink_bits >> (8 * max(0, w - margin_px)):
                    clipped_edges.add("right")
        else:
            row_ink = mask.count(1)
            ink_pixels += row_ink
            if check_edge_clipping and row_ink:
                if is_top:
                    clipped_edges.add("top")
                if is_bot:
                    clipped_edges.add("bottom")
                if b"\x01" in mask[:margin_px]:
                    clipped_edges.add("left")
                if b"\x01" in mask[w - margin_px :]:
                    clipped_edges.add("right")

    ink_ratio = ink_pixels / float(w * h)
    metrics["ink_ratio"] = ink_ratio
    if ink_ratio < 0.0015:
        errs.append(f"{label}@{dpi}dpi: rendered image appears blank/near-blank (ink={ink_ratio * 100:.3f}% < 0.15%)")
    elif ink_ratio > 0.95:
        errs.append(f"{label}@{dpi}dpi: rendered image appears solid/inverted (ink={ink_ratio * 100:.1f}% > 95%)")
    if check_edge_clipping and clipped_edges:
        edges_str = ",".join(sorted(clipped_edges))
        errs.append(
            f"{label}@{dpi}dpi: non-white ink touches outer {margin_px}px canvas border "
            f"(edge clipping detected on: {edges_str})"
        )
    return metrics, errs


def inspect_dual_dpi_png_pair(
    png_150: bytes,
    png_300: bytes,
    *,
    label: str,
    expected_mb_pt: Optional[Tuple[float, float]] = None,
    require_phys: bool = True,
    check_edge_clipping: bool = True,
) -> Tuple[Dict[str, object], List[str]]:
    """Audit paired 150 DPI and 300 DPI PNG renders for scaling lock, pHYs, ink parity, & clipping."""
    m150, errs = inspect_rendered_png(
        png_150,
        dpi=150,
        label=label,
        expected_mb_pt=expected_mb_pt,
        require_phys=require_phys,
        check_edge_clipping=check_edge_clipping,
    )
    m300, e300 = inspect_rendered_png(
        png_300,
        dpi=300,
        label=label,
        expected_mb_pt=expected_mb_pt,
        require_phys=require_phys,
        check_edge_clipping=check_edge_clipping,
    )
    errs.extend(e300)
    w150, h150 = int(m150["width"]), int(m150["height"])  # type: ignore[arg-type]
    w300, h300 = int(m300["width"]), int(m300["height"])  # type: ignore[arg-type]
    if w150 > 0 and h150 > 0 and w300 > 0 and h300 > 0:
        if abs(w300 - 2 * w150) > 3 or abs(h300 - 2 * h150) > 3:
            errs.append(
                f"{label}: 150->300 DPI scaling mismatch ({w150}x{h150} vs {w300}x{h300}; expected 2x)"
            )
        ink150 = float(m150["ink_ratio"])  # type: ignore[arg-type]
        ink300 = float(m300["ink_ratio"])  # type: ignore[arg-type]
        if abs(ink300 - ink150) > 0.035:
            errs.append(
                f"{label}: 150 vs 300 DPI ink-density drift ({ink150 * 100:.2f}% vs {ink300 * 100:.2f}%)"
            )
    return {"150": m150, "300": m300}, errs


def rasterize_pdf_page_png(
    pdf_path: pathlib.Path,
    *,
    page: int,
    dpi: int,
    rasterizer: str,
) -> Tuple[Optional[bytes], Optional[str]]:
    """Rasterize a single 1-indexed PDF page to PNG bytes at the exact requested DPI."""
    with tempfile.TemporaryDirectory(prefix=f"morpheus_dpi{dpi}_") as td:
        tdir = pathlib.Path(td)
        if rasterizer == "pdftoppm":
            prefix = tdir / "page"
            proc = subprocess.run(
                [
                    "pdftoppm",
                    "-png",
                    "-r",
                    str(dpi),
                    "-f",
                    str(page),
                    "-l",
                    str(page),
                    str(pdf_path),
                    str(prefix),
                ],
                cwd=str(tdir),
                shell=False,
                capture_output=True,
                text=True,
                check=False,
                timeout=60,
            )
            if proc.returncode != 0:
                return None, f"pdftoppm rc={proc.returncode}: {proc.stderr.strip()[:160]}"
            outs = sorted(tdir.glob("page-*.png"))
            if not outs:
                return None, f"pdftoppm produced no PNG for {pdf_path.name} p.{page}"
            return outs[0].read_bytes(), None
        if rasterizer == "pdfbox":
            cp = ":".join(_PDFBOX_JARS)
            prefix = str(tdir / "page_")
            proc = subprocess.run(
                [
                    "java",
                    "-cp",
                    cp,
                    "org.apache.pdfbox.PDFToImage",
                    "-imageType",
                    "png",
                    "-resolution",
                    str(dpi),
                    "-startPage",
                    str(page),
                    "-endPage",
                    str(page),
                    "-outputPrefix",
                    prefix,
                    str(pdf_path),
                ],
                cwd=str(tdir),
                shell=False,
                capture_output=True,
                text=True,
                check=False,
                timeout=90,
            )
            if proc.returncode != 0:
                return None, f"pdfbox rc={proc.returncode}: {proc.stderr.strip()[:160]}"
            outs = sorted(tdir.glob("page_*.png"))
            if not outs:
                return None, f"pdfbox produced no PNG for {pdf_path.name} p.{page}"
            return outs[0].read_bytes(), None
        return None, f"unsupported rasterizer {rasterizer!r}"


def run_dual_dpi_qa_pdf(
    pdf_path: pathlib.Path,
    *,
    pages: Sequence[int] = (1,),
    rasterizer: Optional[str] = None,
    save_dir: Optional[pathlib.Path] = None,
    check_edge_clipping: bool = True,
) -> Tuple[bool, List[str], List[str]]:
    """Run live 150 DPI + 300 DPI QA checks on specified pages of a PDF."""
    engine = rasterizer or detect_rasterizer()
    if engine is None:
        return False, [], ["no offline PDF rasterizer found (need pdftoppm or /usr/share/java/pdfbox.jar)"]
    pdf_bytes = pdf_path.read_bytes()
    mb = extract_pdf_mediabox(pdf_bytes)
    require_phys = engine == "pdfbox"
    summaries: List[str] = []
    errs: List[str] = []

    for pg in pages:
        label = f"{pdf_path.name}:p{pg}" if len(pages) > 1 else pdf_path.name
        b150, e1 = rasterize_pdf_page_png(pdf_path, page=pg, dpi=150, rasterizer=engine)
        if e1 or b150 is None:
            errs.append(f"{label}@150dpi: {e1}")
            continue
        b300, e2 = rasterize_pdf_page_png(pdf_path, page=pg, dpi=300, rasterizer=engine)
        if e2 or b300 is None:
            errs.append(f"{label}@300dpi: {e2}")
            continue
        if save_dir is not None:
            save_dir.mkdir(parents=True, exist_ok=True)
            tag = f"{pdf_path.stem}_p{pg}" if len(pages) > 1 else pdf_path.stem
            (save_dir / f"{tag}_150dpi.png").write_bytes(b150)
            (save_dir / f"{tag}_300dpi.png").write_bytes(b300)
        pair_m, pair_errs = inspect_dual_dpi_png_pair(
            b150,
            b300,
            label=label,
            expected_mb_pt=mb,
            require_phys=require_phys,
            check_edge_clipping=check_edge_clipping,
        )
        errs.extend(pair_errs)
        m150 = pair_m["150"]
        m300 = pair_m["300"]
        summaries.append(
            f"{label:52s} 150dpi={m150['width']}x{m150['height']}({float(m150['ink_ratio']) * 100:4.1f}%) "  # type: ignore[index,arg-type]
            f"300dpi={m300['width']}x{m300['height']}({float(m300['ink_ratio']) * 100:4.1f}%) [{engine}]"  # type: ignore[index,arg-type]
        )
    return len(errs) == 0, summaries, errs


def _discover_paper_tex_files() -> List[pathlib.Path]:
    """Return canonical paper/*.tex files across papers/* and papers/*/* without traversing .lake/."""
    found: List[pathlib.Path] = []
    for pattern in ("papers/*/paper/*.tex", "papers/*/*/paper/*.tex"):
        for tex_p in sorted(ROOT.glob(pattern)):
            if tex_p.is_file() and "cleanroom" not in tex_p.parts and "figures" not in tex_p.parts:
                found.append(tex_p)
    return found


def run_self_test(*, require_compile: bool = False, require_dpi: bool = False) -> int:
    """Run 1 positive + 11 adversarial pure-TikZ & 150/300 DPI traps + live compile/DPI + v1.8+ audit."""
    good_tex = render_prisma_math_flow_tex(identified=40, screened=32, eligible=28, included=25)
    pos_errs = audit_tikz_source(good_tex, "pos_clean.tex")
    if pos_errs:
        print(f"[FAIL] positive TikZ control rejected: {pos_errs}", file=sys.stderr)
        return 1

    good_pdf = (
        b"%PDF-1.4\n"
        b"1 0 obj << /Creator (TeX) /MediaBox [0 0 420 210] >> endobj\n"
        b"%%EOF\n"
    )
    if audit_tikz_pdf(good_pdf, "pos_clean.pdf"):
        print("[FAIL] positive PDF control rejected", file=sys.stderr)
        return 1

    src_traps: Tuple[Tuple[str, str, str], ...] = (
        ("T1_NESTED_INCLUDEGRAPHICS_WRAPPER", good_tex.replace(r"\end{tikzpicture}", r"\node{\includegraphics{opaque.png}};\end{tikzpicture}"), "nested_includegraphics"),
        ("T2_MISSING_PDF14_HEADER", good_tex.replace(r"\pdfobjcompresslevel=0", ""), "zero-ObjStm"),
        ("T3_WRITE18_EXEC_INJECTION", good_tex.replace(r"\begin{document}", r"\write18{id}\begin{document}"), "write18"),
        ("T4_LAYER_B_JARGON_IN_NODE", good_tex.replace("Screening Flow", "Zero-Trust SplitMix64 Flow"), "Layer-B"),
        ("T5_LICENSE_BLEED_IN_FIGURE", good_tex.replace("Screening Flow", "CC BY 4.0 Flow"), "license bleed"),
    )
    for name, payload, expect in src_traps:
        got = audit_tikz_source(payload, f"{name}.tex")
        if not any(expect in e for e in got):
            print(f"[FAIL] {name}: expected '{expect}', got {got}", file=sys.stderr)
            return 1

    pdf_traps: Tuple[Tuple[str, bytes, str], ...] = (
        ("T6_RASTER_IMAGE_IN_PDF", good_pdf.replace(b"endobj", b"/Subtype /Image endobj"), "/Subtype /Image"),
        ("T7_COMPRESSED_OBJSTM_PDF", good_pdf.replace(b"endobj", b"/ObjStm endobj"), "/ObjStm"),
        ("T8_LOCAL_PATH_LEAK_PDF", good_pdf + b"/" + b"home/alice/secret.tex\n", "path leak"),
    )
    for name, payload, expect in pdf_traps:
        got = audit_tikz_pdf(payload, f"{name}.pdf")
        if not any(expect in e for e in got):
            print(f"[FAIL] {name}: expected '{expect}', got {got}", file=sys.stderr)
            return 1

    # Dual-tier 150 & 300 DPI synthetic positive control + traps T9-T11.
    pos_150 = _build_synthetic_rgb_png(100, 50, dpi=150, ink_box=(10, 10, 90, 40))
    pos_300 = _build_synthetic_rgb_png(200, 100, dpi=300, ink_box=(20, 20, 180, 80))
    _, pos_dpi_errs = inspect_dual_dpi_png_pair(
        pos_150, pos_300, label="pos_dual_dpi", expected_mb_pt=(48.0, 24.0), require_phys=True
    )
    if pos_dpi_errs:
        print(f"[FAIL] positive 150/300 DPI control rejected: {pos_dpi_errs}", file=sys.stderr)
        return 1

    # T9: Ink clipped against outer right border at 300 DPI.
    clipped_300 = _build_synthetic_rgb_png(200, 100, dpi=300, ink_box=(20, 20, 200, 80))
    _, e_t9 = inspect_dual_dpi_png_pair(pos_150, clipped_300, label="T9_CLIPPED", expected_mb_pt=(48.0, 24.0))
    if not any("edge clipping" in e and "right" in e for e in e_t9):
        print(f"[FAIL] T9_CLIPPED_EDGE_INK_REJECTED missed right-edge clip: {e_t9}", file=sys.stderr)
        return 1

    # T10: Blank white rendered page at 300 DPI.
    blank_300 = _build_synthetic_rgb_png(200, 100, dpi=300, ink_box=None)
    _, e_t10 = inspect_dual_dpi_png_pair(pos_150, blank_300, label="T10_BLANK", expected_mb_pt=(48.0, 24.0))
    if not any("blank" in e for e in e_t10):
        print(f"[FAIL] T10_BLANK_WHITE_PNG_REJECTED missed blank render: {e_t10}", file=sys.stderr)
        return 1

    # T11: Broken 150->300 scaling ratio (1.5x instead of 2x) and sub-300 DPI pHYs.
    bad_300 = _build_synthetic_rgb_png(150, 75, dpi=150, ink_box=(15, 15, 135, 60))
    _, e_t11 = inspect_dual_dpi_png_pair(pos_150, bad_300, label="T11_DPI_MISMATCH", expected_mb_pt=(48.0, 24.0))
    if not any("scaling mismatch" in e for e in e_t11) or not any("below 300 DPI" in e for e in e_t11):
        print(f"[FAIL] T11_DUAL_DPI_SCALING_AND_PHYS_MISMATCH missed traps: {e_t11}", file=sys.stderr)
        return 1

    # Live compile + live dual-tier 150/300 DPI raster QA when pdflatex & rasterizer are installed.
    compile_note = "live pdflatex skipped (not installed)"
    dpi_note = "live 150/300 DPI skipped (no rasterizer)"
    rasterizer = detect_rasterizer()
    if shutil.which("pdflatex") is not None:
        with tempfile.TemporaryDirectory(prefix="morpheus_tikz_selftest_") as td:
            tfile = pathlib.Path(td) / "fig1_prisma_selftest.tex"
            pfile = pathlib.Path(td) / "fig1_prisma_selftest.pdf"
            tfile.write_text(good_tex, encoding="utf-8")
            ok_c, built, c_errs = compile_single_tikz(tfile, out_pdf=pfile)
            if not ok_c or not built:
                print(f"[FAIL] live TikZ compile self-test failed: {c_errs}", file=sys.stderr)
                return 1
            mb = extract_pdf_mediabox(built)
            assert mb is not None
            compile_note = f"live pdflatex TikZ OK ({mb[0]:.1f}x{mb[1]:.1f}pt)"
            if rasterizer is not None:
                ok_d, d_sums, d_errs = run_dual_dpi_qa_pdf(pfile, pages=(1,), rasterizer=rasterizer)
                if not ok_d:
                    print(f"[FAIL] live 150/300 DPI self-test failed: {d_errs}", file=sys.stderr)
                    return 1
                dpi_note = f"live 150+300 DPI OK ({rasterizer}, {d_sums[0].split()[1]} & {d_sums[0].split()[2]})"
            elif require_dpi:
                print("[FAIL] --dpi-check requested but no offline rasterizer found", file=sys.stderr)
                return 1
    elif require_compile:
        print("[FAIL] --compile-check requested but pdflatex not found on PATH", file=sys.stderr)
        return 1

    # Verify all PRISMA-Math v1.8+ workspaces in repository (Paper #22 currently).
    v18_papers: List[pathlib.Path] = []
    for tex_p in _discover_paper_tex_files():
        if "PRISMA-Math v1.8" in tex_p.read_text(encoding="utf-8", errors="replace"):
            v18_papers.append(tex_p.parent.parent)
    total_v18_figs = 0
    for pdir in v18_papers:
        ok_p, _msg, perrs = verify_paper_figures(pdir, reproduce=False)
        if not ok_p:
            print(f"[FAIL] v1.8 workspace TikZ audit failed for {pdir.name}: {perrs[:3]}", file=sys.stderr)
            return 1
        total_v18_figs += len(list((pdir / "paper" / "figures").glob("*.pdf")))

    print(
        f"[PASS] tikz_pipeline self-test: 1+11 traps PASS, {compile_note}, {dpi_note}, "
        f"v1.8+ verified={len(v18_papers)} paper(s) / {total_v18_figs} pure-TikZ plates"
    )
    return 0


def _parse_pages_arg(spec: str) -> List[int]:
    """Parse a 1-indexed page spec such as '1-3' or '1,2,3'."""
    out: List[int] = []
    for part in spec.split(","):
        tok = part.strip()
        if not tok:
            continue
        if "-" in tok:
            a, b = tok.split("-", 1)
            out.extend(range(int(a), int(b) + 1))
        else:
            out.append(int(tok))
    return sorted(set(p for p in out if p >= 1))


def main() -> int:
    ap = argparse.ArgumentParser(description="Morpheus End-to-End Pure-TikZ Figure Pipeline & 150/300 DPI QA Builder")
    ap.add_argument("--self-test", action="store_true", help="Run 1+11 adversarial traps + optional live compile & 150/300 DPI QA")
    ap.add_argument("--compile-check", action="store_true", help="Require live pdflatex TikZ compilation during --self-test")
    ap.add_argument("--dpi-check", action="store_true", help="Require live 150/300 DPI rasterization QA during --self-test")
    ap.add_argument("--verify", type=str, default="", help="Verify pure-TikZ parity for a paper directory")
    ap.add_argument("--verify-all", action="store_true", help="Audit all PRISMA-Math v1.8+ papers & report portfolio coverage")
    ap.add_argument("--reproduce", action="store_true", help="Recompile each figure in temp dir to confirm MediaBox parity")
    ap.add_argument("--compile", type=str, default="", help="Compile all paper/figures/*.tex in a paper directory")
    ap.add_argument("--dpi-qa", type=str, default="", help="Run live 150 DPI + 300 DPI QA on manuscript frontmatter & all figures in a paper dir")
    ap.add_argument("--pages", type=str, default="1-3", help="Manuscript page range for --dpi-qa (default: 1-3)")
    ap.add_argument("--qa-sheet", type=str, default="", help="Build visual QA contact-sheet PDF for a paper directory")
    ap.add_argument("-o", "--output", type=str, default="", help="Output path (.pdf for --qa-sheet, .tex for --emit-prisma-fig, dir for --dpi-qa)")
    ap.add_argument("--emit-prisma-fig", nargs=4, type=int, metavar=("ID", "SCR", "ELIG", "INC"),
                    help="Emit a standalone PRISMA-Math v1.8 pure-TikZ flow plate for given 4 counts")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test(require_compile=args.compile_check, require_dpi=args.dpi_check)

    if args.emit_prisma_fig:
        tex = render_prisma_math_flow_tex(
            identified=args.emit_prisma_fig[0],
            screened=args.emit_prisma_fig[1],
            eligible=args.emit_prisma_fig[2],
            included=args.emit_prisma_fig[3],
        )
        if args.output:
            out_p = pathlib.Path(args.output)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(tex, encoding="utf-8")
            print(f"[PASS] Wrote pure-TikZ PRISMA-Math flow source: {out_p}")
        else:
            sys.stdout.write(tex)
        return 0

    if args.compile:
        pdir = pathlib.Path(args.compile).resolve()
        fig_dir = pdir / "paper" / "figures"
        texs = sorted(fig_dir.glob("*.tex"))
        if not texs:
            print(f"[FAIL] No paper/figures/*.tex found in {pdir}", file=sys.stderr)
            return 1
        all_errs: List[str] = []
        for tpath in texs:
            ok, _b, errs = compile_single_tikz(tpath, out_pdf=fig_dir / f"{tpath.stem}.pdf")
            if not ok:
                all_errs.extend(errs)
            else:
                print(f"  [OK] {tpath.name} -> {tpath.stem}.pdf")
        if all_errs:
            for e in all_errs:
                print(f"[FAIL] {e}", file=sys.stderr)
            return 1
        print(f"[PASS] Compiled and verified {len(texs)}/{len(texs)} pure-TikZ figures in {pdir.name}")
        return 0

    if args.dpi_qa:
        pdir = pathlib.Path(args.dpi_qa).resolve()
        paper_sub = pdir / "paper"
        fig_dir = paper_sub / "figures"
        save_dir = pathlib.Path(args.output) if args.output else None
        engine = detect_rasterizer()
        if engine is None:
            print("[FAIL] --dpi-qa requires pdftoppm or /usr/share/java/pdfbox.jar", file=sys.stderr)
            return 1
        all_errs: List[str] = []
        total_items = 0
        main_pdfs = sorted(p for p in paper_sub.glob("*.pdf") if p.is_file())
        if main_pdfs:
            pg_list = _parse_pages_arg(args.pages)
            ok_m, sums_m, errs_m = run_dual_dpi_qa_pdf(
                main_pdfs[0], pages=pg_list, rasterizer=engine, save_dir=save_dir, check_edge_clipping=True
            )
            for s in sums_m:
                print(f"  [OK] {s}")
            all_errs.extend(errs_m)
            total_items += len(pg_list)
        if fig_dir.is_dir():
            for fp in sorted(fig_dir.glob("*.pdf")):
                ok_f, sums_f, errs_f = run_dual_dpi_qa_pdf(
                    fp, pages=(1,), rasterizer=engine, save_dir=save_dir, check_edge_clipping=True
                )
                for s in sums_f:
                    print(f"  [{'OK' if ok_f else 'FAIL'}] {s}")
                all_errs.extend(errs_f)
                total_items += 1
        if all_errs:
            for e in all_errs:
                print(f"[FAIL] {e}", file=sys.stderr)
            return 1
        print(f"[PASS] Dual-DPI (150 + 300 DPI) QA clean on {total_items} render(s) in {pdir.name} [{engine}]")
        return 0

    if args.verify:
        pdir = pathlib.Path(args.verify).resolve()
        ok, msg, errs = verify_paper_figures(pdir, reproduce=args.reproduce)
        if not ok:
            for e in errs:
                print(f"[FAIL] {e}", file=sys.stderr)
            return 1
        print(f"[PASS] {msg}")
        return 0

    if args.verify_all:
        any_fail = False
        for tex_p in _discover_paper_tex_files():
            pdir = tex_p.parent.parent
            fig_dir = pdir / "paper" / "figures"
            pdfs = list(fig_dir.glob("*.pdf")) if fig_dir.is_dir() else []
            texs = list(fig_dir.glob("*.tex")) if fig_dir.is_dir() else []
            is_v18 = "PRISMA-Math v1.8" in tex_p.read_text(encoding="utf-8", errors="replace")
            if is_v18:
                ok, msg, errs = verify_paper_figures(pdir, reproduce=args.reproduce)
                status = "PASS" if ok else "FAIL"
                print(f"[{status}] (v1.8 strict) {msg}")
                if not ok:
                    any_fail = True
                    for e in errs[:5]:
                        print(f"  ERR: {e}", file=sys.stderr)
            else:
                print(f"[INFO] (pre-v1.8)    {pdir.name}: {len(texs)}/{len(pdfs)} figures have paired .tex")
        return 1 if any_fail else 0

    if args.qa_sheet:
        if not args.output:
            print("[FAIL] --qa-sheet requires -o <output.pdf>", file=sys.stderr)
            return 1
        ok, msg = build_qa_sheet(pathlib.Path(args.qa_sheet).resolve(), pathlib.Path(args.output))
        print(f"[{'PASS' if ok else 'FAIL'}] {msg}")
        return 0 if ok else 1

    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

