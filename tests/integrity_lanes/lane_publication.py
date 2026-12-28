# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Lane 2 (publication): arXiv bundles, binary metadata privacy, LaTeX/BibTeX + editorial/PDF float-barrier checks, Markdown links, and Universal Lexicon."""

from __future__ import annotations

import pathlib
import re
import struct
import sys
import tarfile
import zlib
from typing import Callable, Dict, List, Optional, Set, Tuple

from .common import (
    CANONICAL_PAPERS,
    FROZEN_UNUSED_BIB_WAIVERS,
    LEGACY_EDITORIAL_WAIVERS,
    ROOT,
    find_files_pruned,
    git_tracked_files,
    sha256_bytes,
    sha256_file,
    strip_tex_comments,
)

_ARXIV_TEX_RISK_RULES: Tuple[Tuple[str, re.Pattern[str]], ...] = (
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
_ARXIV_RECURSIVE_DEF_RX = re.compile(r"\\def\s*\\([A-Za-z]+)\s*\{([^{}]*)\}")
_ARXIV_FIG_BLOCK_RX = re.compile(r"\\begin\{figure\*?\}(.*?)\\end\{figure\*?\}", re.S)


def scan_tex_or_bib_risks(text: str, name: str, *, is_bib_or_bbl: bool = False) -> List[str]:
    """Scan .tex/.bib/.bbl text for TeX execution, file-read, obfuscation, or macro-bomb payloads."""
    stripped = strip_tex_comments(text)
    errs: List[str] = []
    for rid, rx in _ARXIV_TEX_RISK_RULES:
        if rx.search(stripped):
            errs.append(f"TeX execution/obfuscation risk ({rid}) in {name}")
    for m in _ARXIV_RECURSIVE_DEF_RX.finditer(stripped):
        mname, body = m.group(1), m.group(2)
        if re.search(rf"\\{re.escape(mname)}(?![A-Za-z])", body):
            errs.append(f"Recursive TeX macro-bomb \\def\\{mname} in {name}")
    if is_bib_or_bbl and re.search(r"\\def\s*\\", stripped):
        errs.append(f"Forbidden raw TeX \\def payload in bibliography {name}")
    return errs


def gate_ci3_arxiv_bundles() -> Tuple[bool, str]:
    """CI-3: Verify neutral 0/0 tar headers, byte-exact paper/ parity, mandatory AutoTeX .bbl, 0 TeX/BibTeX/.bbl execution primitives, and 0 stripped captions on all 19 arXiv bundles."""
    total_members = 0
    errors: List[str] = []
    for label, tex_rel, _bib_rel, tar_rel in CANONICAL_PAPERS:
        tar_path = ROOT / tar_rel
        paper_dir = (ROOT / tex_rel).parent
        if not tar_path.is_file():
            errors.append(f"Missing tarball: {tar_rel}")
            continue
        with tarfile.open(tar_path, "r:gz") as tf:
            members = [m for m in tf.getmembers() if m.isfile()]
            if not members:
                errors.append(f"Empty tarball: {tar_rel}")
                continue
            member_names: Set[str] = set()
            uses_bib_cmd = False
            for m in members:
                total_members += 1
                member_names.add(m.name)
                if m.uid != 0 or m.gid != 0 or m.uname != "" or m.gname != "":
                    errors.append(f"Non-neutral tar header in {tar_rel}: {m.name} ({m.uid}/{m.gid} {m.uname}/{m.gname})")
                disk_file = paper_dir / m.name
                if not disk_file.is_file():
                    errors.append(f"Tar member {m.name} missing in {paper_dir.relative_to(ROOT)}")
                    continue
                ef = tf.extractfile(m)
                assert ef is not None
                raw = ef.read()
                if sha256_bytes(raw) != sha256_file(disk_file):
                    errors.append(f"Parity mismatch in {label}: {m.name}")
                low_name = m.name.lower()
                if low_name.endswith(".tex"):
                    txt = raw.decode("utf-8", errors="replace")
                    errors.extend(scan_tex_or_bib_risks(txt, f"{tar_rel}:{m.name}", is_bib_or_bbl=False))
                    stripped = strip_tex_comments(txt)
                    if "\\bibliography{" in stripped:
                        uses_bib_cmd = True
                    for fi, fbody in enumerate(_ARXIV_FIG_BLOCK_RX.findall(stripped), 1):
                        if "\\caption" not in fbody:
                            errors.append(f"Stripped \\caption in figure #{fi} of {tar_rel}:{m.name}")
                elif low_name.endswith((".bib", ".bbl")):
                    txt = raw.decode("utf-8", errors="replace")
                    errors.extend(scan_tex_or_bib_risks(txt, f"{tar_rel}:{m.name}", is_bib_or_bbl=True))
            if uses_bib_cmd and not any(n.endswith(".bbl") for n in member_names):
                errors.append(f"arXiv AutoTeX missing precompiled .bbl in {tar_rel} (\\bibliography requires .bbl on arXiv)")
    if errors:
        return False, "; ".join(errors[:5])
    return True, f"{len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} arXiv tarballs ({total_members} members) 0/0 headers, byte-exact parity, .bbl AutoTeX-ready, & 0 TeX/BibTeX/.bbl exec risks"


# Strictly non-expanding legacy PNG pHYs exemption set (Rule 5 / CI-10 frozen Paper #01 baselines + 2 existing 1080p video posters).
# Every newly added non-baseline PNG MUST pass full CRC-32/IHDR/IDAT/IEND validation, carry 0 metadata chunks,
# and embed a physical pHYs chunk with >= 300 DPI (>= 11811 pixels/meter, unit=1).
MIN_PNG_DPI = 300
MIN_PNG_PPM = 11811  # round(300 / 0.0254) = 11811 pixels/meter (299.9994 DPI)
MAX_PNG_DIM = 16384
MAX_PNG_PIXELS = 64_000_000
_VALID_PNG_BIT_DEPTHS: Dict[int, Set[int]] = {
    0: {1, 2, 4, 8, 16},
    2: {8, 16},
    3: {1, 2, 4, 8},
    4: {8, 16},
    6: {8, 16},
}
LEGACY_PNG_NO_PHYS_EXEMPTIONS: Set[str] = {
    "figures/fig1_tonnetz_fourier.png",
    "figures/fig2_prime_cadences_poles.png",
    "figures/fig3_flux_winding.png",
    "figures/fig4_reduction_graph_cover.png",
    "figures/fig5_genus2_curve_theta.png",
    "media/gemini4_neon_cycle5_poster.png",
    "media/gemini4_neon_poster.png",
}


LEGACY_PNG_FROZEN_EXIF_EXEMPTIONS: Set[str] = {
    "figures/fig2_prime_cadences_poles.png",
    "figures/fig3_flux_winding.png",
    "figures/fig4_reduction_graph_cover.png",
    "figures/fig5_genus2_curve_theta.png",
}


def inspect_png_bytes(
    data: bytes,
    rel: str,
    *,
    require_300_dpi: bool = True,
    allow_frozen_dim_exif: bool = False,
) -> List[str]:
    """Validate PNG signature, IHDR/IDAT/IEND structure, chunk CRC-32, zero metadata leaks, and >= 300 DPI pHYs."""
    errs: List[str] = []
    if len(data) < 33 or data[:8] != b"\x89PNG\r\n\x1a\n":
        return [f"Invalid PNG signature/header in {rel}"]
    pos = 8
    chunk_idx = 0
    saw_ihdr = False
    saw_idat = False
    saw_iend = False
    phys_ok = False
    while pos + 12 <= len(data):
        length = struct.unpack(">I", data[pos : pos + 4])[0]
        if pos + 12 + length > len(data):
            errs.append(f"Truncated PNG chunk at offset {pos} in {rel}")
            break
        ctype_b = data[pos + 4 : pos + 8]
        cdata = data[pos + 8 : pos + 8 + length]
        crc_stored = struct.unpack(">I", data[pos + 8 + length : pos + 12 + length])[0]
        crc_calc = zlib.crc32(ctype_b + cdata) & 0xFFFFFFFF
        ctype = ctype_b.decode("ascii", errors="replace")
        if crc_stored != crc_calc:
            errs.append(f"PNG CRC-32 mismatch in chunk {ctype} of {rel}")
        if chunk_idx == 0 and ctype != "IHDR":
            errs.append(f"PNG missing leading IHDR chunk in {rel}")
        if ctype == "IHDR":
            if saw_ihdr or length != 13:
                errs.append(f"Malformed/duplicate PNG IHDR in {rel}")
            else:
                saw_ihdr = True
                w, h, bd, ct, comp, filt, interl = struct.unpack(">IIBBBBB", cdata)
                if w == 0 or h == 0 or w > MAX_PNG_DIM or h > MAX_PNG_DIM or w * h > MAX_PNG_PIXELS:
                    errs.append(f"PNG dimension/bomb violation ({w}x{h}) in {rel}")
                if ct not in _VALID_PNG_BIT_DEPTHS or bd not in _VALID_PNG_BIT_DEPTHS[ct]:
                    errs.append(f"Invalid PNG color_type={ct}/bit_depth={bd} in {rel}")
                if comp != 0 or filt != 0 or interl not in (0, 1):
                    errs.append(f"Unsupported PNG compression/filter/interlace in {rel}")
        elif ctype == "IDAT":
            saw_idat = True
        elif ctype == "pHYs":
            if length != 9:
                errs.append(f"Malformed PNG pHYs chunk in {rel}")
            else:
                px, py, unit = struct.unpack(">IIB", cdata)
                if unit == 1 and px >= MIN_PNG_PPM and py >= MIN_PNG_PPM:
                    phys_ok = True
                elif require_300_dpi:
                    dpi_x = px * 0.0254 if unit == 1 else 0.0
                    dpi_y = py * 0.0254 if unit == 1 else 0.0
                    errs.append(
                        f"PNG physical resolution below {MIN_PNG_DPI} DPI "
                        f"({dpi_x:.1f}x{dpi_y:.1f} DPI, unit={unit}) in {rel}"
                    )
        elif ctype in ("tEXt", "iTXt", "zTXt"):
            errs.append(f"PNG metadata chunk {ctype} in {rel}")
        elif ctype == "eXIf":
            if not (allow_frozen_dim_exif and length == 56 and b"/" not in cdata and b"\\" not in cdata):
                errs.append(f"PNG metadata chunk eXIf in {rel}")
        elif ctype == "IEND":
            saw_iend = True
            pos += 12 + length
            if pos != len(data):
                errs.append(f"Trailing bytes after PNG IEND ({len(data) - pos} B) in {rel}")
            break
        pos += 12 + length
        chunk_idx += 1
    if not saw_ihdr:
        errs.append(f"PNG missing IHDR in {rel}")
    if not saw_idat:
        errs.append(f"PNG missing IDAT in {rel}")
    if not saw_iend:
        errs.append(f"PNG missing IEND in {rel}")
    if require_300_dpi and not phys_ok and not any("resolution below" in e for e in errs):
        errs.append(f"PNG missing >= {MIN_PNG_DPI} DPI pHYs chunk (require >= {MIN_PNG_PPM} ppm, unit=1) in {rel}")
    return errs


def _build_synthetic_png(
    *,
    phys: Optional[Tuple[int, int, int]] = (MIN_PNG_PPM, MIN_PNG_PPM, 1),
    text_chunk: Optional[bytes] = None,
    exif_chunk: Optional[bytes] = None,
    corrupt_crc: bool = False,
) -> bytes:
    """Construct a minimal valid 1x1 RGB PNG in pure stdlib for CI-4 adversarial self-tests."""
    def _chunk(ctype: bytes, payload: bytes, bad_crc: bool = False) -> bytes:
        crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
        if bad_crc:
            crc ^= 0x1
        return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)

    parts = [b"\x89PNG\r\n\x1a\n"]
    parts.append(_chunk(b"IHDR", struct.pack(">IIBBBBB", 1, 1, 8, 2, 0, 0, 0)))
    if phys is not None:
        parts.append(_chunk(b"pHYs", struct.pack(">IIB", phys[0], phys[1], phys[2])))
    if text_chunk is not None:
        parts.append(_chunk(b"tEXt", text_chunk))
    if exif_chunk is not None:
        parts.append(_chunk(b"eXIf", exif_chunk))
    parts.append(_chunk(b"IDAT", zlib.compress(b"\x00\x00\x00\x00"), bad_crc=corrupt_crc))
    parts.append(_chunk(b"IEND", b""))
    return b"".join(parts)


def _self_test_ci4_png_dpi() -> Tuple[bool, str]:
    """Run 1 positive + 5 adversarial negative controls on CI-4 PNG structural/CRC/metadata/300-DPI validator."""
    ok_300 = _build_synthetic_png(phys=(MIN_PNG_PPM, MIN_PNG_PPM, 1))
    if inspect_png_bytes(ok_300, "synthetic_300dpi.png", require_300_dpi=True):
        return False, "clean 300-DPI PNG falsely rejected"
    neg_cases = [
        ("bad CRC-32", _build_synthetic_png(corrupt_crc=True)),
        ("tEXt metadata leak", _build_synthetic_png(text_chunk=b"Author\x00leak")),
        ("eXIf metadata leak", _build_synthetic_png(exif_chunk=b"MM\x00*\x00\x00\x00\x08")),
        ("missing pHYs chunk", _build_synthetic_png(phys=None)),
        ("sub-300 DPI (96 DPI)", _build_synthetic_png(phys=(3780, 3780, 1))),
    ]
    for label, blob in neg_cases:
        if not inspect_png_bytes(blob, f"bad_{label}.png", require_300_dpi=True):
            return False, f"CI-4 PNG trap FAILED to reject: {label}"
    return True, "1+5 PNG CRC/metadata/300-DPI controls OK"


def gate_ci4_binary_privacy() -> Tuple[bool, str]:
    """CI-4: Verify PNG structural/CRC/300-DPI hygiene, zero metadata chunks, and zero local-path leaks in PDFs."""
    # Construct URI prefix dynamically so security.yml does not self-trigger on this script.
    pdf_leak_rx = re.compile(
        rb"(/home/[A-Za-z0-9._-]+/|/Users/[A-Za-z0-9._-]+/|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\|"
        + b"file:"
        + b"///)"
    )
    png_count = 0
    png_exempt = 0
    pdf_count = 0
    errors: List[str] = []
    for rel in git_tracked_files():
        p = ROOT / rel
        if not p.is_file():
            continue
        ext = p.suffix.lower()
        if ext == ".png":
            png_count += 1
            is_exempt = rel in LEGACY_PNG_NO_PHYS_EXEMPTIONS
            if is_exempt:
                png_exempt += 1
            errors.extend(
                inspect_png_bytes(
                    p.read_bytes(),
                    rel,
                    require_300_dpi=not is_exempt,
                    allow_frozen_dim_exif=rel in LEGACY_PNG_FROZEN_EXIF_EXEMPTIONS,
                )
            )
        elif ext == ".pdf":
            pdf_count += 1
            if pdf_leak_rx.search(p.read_bytes()):
                errors.append(f"Local path leak in PDF {rel}")
    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{png_count} PNGs (CRC/IHDR clean, 0 metadata leaks, 300-DPI enforced on new PNGs / "
        f"{png_exempt} frozen legacy exempt) & {pdf_count} PDFs clean (0 path leaks)",
    )


# POLICY.md §5.7 & METHODOLOGY.md §6 Title & Abstract Editorial ceilings (Papers #16+).
EDITORIAL_MAX_TITLE_WORDS = 16
EDITORIAL_MAX_TITLE_CHARS = 120
EDITORIAL_MIN_ABSTRACT_WORDS = 50
EDITORIAL_MAX_ABSTRACT_WORDS = 250
EDITORIAL_MAX_ABSTRACT_PARAS = 2
EDITORIAL_MAX_KEYWORDS = 10

_EDITORIAL_INTERNAL_ID_RX = re.compile(
    r"\b(?:NEG-[MEW]\d+|WP[\s~]*\d+|PC-[IVX]+|RCT-\d+)\b"
)
_EDITORIAL_TITLE_RATIO_RX = re.compile(r"\b\d+/\d+\b")
_EDITORIAL_TELEMETRY_RX = re.compile(
    r"(?:\b0x[0-9a-fA-F]{8,}\b|\bSplitMix64\b|\buncert\s*=|\bovf\s*=|\bg\+\+|\bclang\+\+|\bdiff\s+-u\b)"
)
_PREAMBLE_MACRO_RX = re.compile(
    r"\\(?:(?:new|renew|provide)command\*?|DeclareMathOperator\*?)\s*\{\\([A-Za-z]+)\}"
    r"|\\def\\([A-Za-z]+)(?![A-Za-z])"
)
_UNWRAP_CMD_RX = re.compile(
    r"\\(?:emph|textbf|textit|texttt|mathrm|mathbf|mathcal|mathbb|operatorname|text|mbox|textsc)\{([^{}]*)\}"
)


def _consume_balanced(text: str, pos: int, open_ch: str, close_ch: str) -> Tuple[Optional[str], int]:
    """Consume a balanced delimiter group starting at text[pos] == open_ch, respecting escapes."""
    if pos >= len(text) or text[pos] != open_ch:
        return None, pos
    depth = 0
    i = pos
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\\" and i + 1 < n:
            i += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[pos + 1 : i], i + 1
        i += 1
    return None, pos


def _extract_braced_arg(tex_src: str, cmd: str) -> Optional[str]:
    """Extract the mandatory {...} argument of \\<cmd>[...]{...} with balanced-brace support."""
    pat = re.compile(rf"(?<![\\A-Za-z])\\{re.escape(cmd)}(?![A-Za-z])")
    n = len(tex_src)
    for m in pat.finditer(tex_src):
        # Skip definitions such as \renewcommand{\title}{...}.
        prev = m.start() - 1
        while prev >= 0 and tex_src[prev].isspace():
            prev -= 1
        if prev >= 0 and tex_src[prev] == "{":
            continue
        i = m.end()
        while i < n and tex_src[i].isspace():
            i += 1
        if i < n and tex_src[i] == "[":
            opt, i = _consume_balanced(tex_src, i, "[", "]")
            if opt is None:
                continue
            while i < n and tex_src[i].isspace():
                i += 1
        if i < n and tex_src[i] == "{":
            body, _ = _consume_balanced(tex_src, i, "{", "}")
            if body is not None:
                return body
    return None


def _extract_preamble_custom_macros(tex_src: str) -> Set[str]:
    """Return every custom macro name declared in the LaTeX preamble before \\begin{document}."""
    preamble = tex_src.split("\\begin{document}", 1)[0] if "\\begin{document}" in tex_src else ""
    macros: Set[str] = set()
    for m in _PREAMBLE_MACRO_RX.finditer(preamble):
        name = m.group(1) or m.group(2)
        if name:
            macros.add(name)
    return macros


def _tex_to_plain(fragment: str) -> Tuple[List[str], str]:
    """Convert a LaTeX title/abstract fragment to plain text and whitespace-delimited words."""
    s = fragment.replace("{,}", ",").replace("~", " ")
    s = s.replace("---", " — ").replace("--", "–").replace("\\,", " ")
    for _ in range(5):
        nxt = _UNWRAP_CMD_RX.sub(r"\1", s)
        if nxt == s:
            break
        s = nxt
    s = s.replace("$", "")
    s = re.sub(r"\\[A-Za-z]+\*?", " ", s)
    s = re.sub(r"[{}]", "", s)
    plain = " ".join(s.split())
    words = plain.split() if plain else []
    return words, plain


def check_title_abstract_editorial(label: str, tex_src: str) -> List[str]:
    """Enforce POLICY.md §5.7 / METHODOLOGY.md §6 editorial bounds on new canonical papers (#16+)."""
    errs: List[str] = []

    raw_title = _extract_braced_arg(tex_src, "title")
    if raw_title is None or not raw_title.strip():
        errs.append(f"{label}: missing \\title{{...}}")
    else:
        t_words, t_plain = _tex_to_plain(raw_title)
        if len(t_words) > EDITORIAL_MAX_TITLE_WORDS:
            errs.append(
                f"{label}: title word count {len(t_words)} > {EDITORIAL_MAX_TITLE_WORDS} (POLICY.md §5.7)"
            )
        if len(t_plain) > EDITORIAL_MAX_TITLE_CHARS:
            errs.append(
                f"{label}: title length {len(t_plain)} chars > {EDITORIAL_MAX_TITLE_CHARS} (POLICY.md §5.7)"
            )
        m_tid = _EDITORIAL_INTERNAL_ID_RX.search(t_plain)
        if m_tid:
            errs.append(f"{label}: title forbidden internal ID '{m_tid.group(0)}'")
        m_rat = _EDITORIAL_TITLE_RATIO_RX.search(t_plain)
        if m_rat:
            errs.append(f"{label}: title forbidden bookkeeping ratio '{m_rat.group(0)}'")

    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_src, re.S)
    if not m_abs:
        errs.append(f"{label}: missing \\begin{{abstract}}...\\end{{abstract}}")
    else:
        raw_abs = m_abs.group(1).strip()
        paras = [p.strip() for p in re.split(r"\n\s*\n", raw_abs) if p.strip()]
        if len(paras) > EDITORIAL_MAX_ABSTRACT_PARAS:
            errs.append(
                f"{label}: abstract paragraphs {len(paras)} > {EDITORIAL_MAX_ABSTRACT_PARAS} (POLICY.md §5.7)"
            )
        a_words, a_plain = _tex_to_plain(raw_abs)
        if len(a_words) < EDITORIAL_MIN_ABSTRACT_WORDS or len(a_words) > EDITORIAL_MAX_ABSTRACT_WORDS:
            errs.append(
                f"{label}: abstract word count {len(a_words)} outside "
                f"[{EDITORIAL_MIN_ABSTRACT_WORDS}, {EDITORIAL_MAX_ABSTRACT_WORDS}] (POLICY.md §5.7)"
            )
        m_aid = _EDITORIAL_INTERNAL_ID_RX.search(raw_abs) or _EDITORIAL_INTERNAL_ID_RX.search(a_plain)
        if m_aid:
            errs.append(f"{label}: abstract internal ID '{m_aid.group(0)}' belongs in body/ledger")
        m_tel = _EDITORIAL_TELEMETRY_RX.search(raw_abs) or _EDITORIAL_TELEMETRY_RX.search(a_plain)
        if m_tel:
            errs.append(f"{label}: abstract telemetry '{m_tel.group(0)}' belongs in body/ledger")
        custom_macros = _extract_preamble_custom_macros(tex_src)
        leaked_macros = sorted(
            cm for cm in custom_macros if re.search(rf"\\{re.escape(cm)}(?![A-Za-z])", raw_abs)
        )
        if leaked_macros:
            errs.append(
                f"{label}: custom preamble macro(s) {leaked_macros} used inside \\begin{{abstract}}"
            )

    raw_kw = _extract_braced_arg(tex_src, "keywords")
    if raw_kw is not None:
        kws = [k.strip() for k in raw_kw.split(",") if k.strip()]
        if len(kws) > EDITORIAL_MAX_KEYWORDS:
            errs.append(f"{label}: keywords count {len(kws)} > {EDITORIAL_MAX_KEYWORDS} (Hexagon cap)")

    return errs


def _self_test_ci5_editorial() -> Tuple[bool, str]:
    """Run 1 positive gold-standard + 10 adversarial negative controls on CI-5 editorial checks."""
    good_abs = (
        "We prove unconditionally, without the Generalized Riemann Hypothesis, that no totally real "
        "degree-8 number field satisfies the Nauru free-core arithmetic conditions "
        "($|\\zeta_F(-1)| = 1{,}536$, empty finite ramification, and small-norm counts $c_2 = 1$, "
        "$c_3 = c_4 = c_5 = c_7 = c_8 = c_9 = 0$). Combined with earlier work ruling out $47$ of "
        "the $50$ transitive subgroups of $S_8$, this eliminates the final three primitive Galois "
        "groups---$\\mathrm{AGL}_3(2)$, $A_8$, and $S_8$---and completes the classification through "
        "degree $8$.\n\n"
        "Because analytic explicit formulas encounter an exact dual barrier inside the surviving "
        "discriminant window $[883{,}114{,}509;\\,890{,}007{,}374]$, we close the problem "
        "geometrically via two independent Hunter--Minkowski lattice enumerations: a degree-$7$ "
        "$E_6$ septic-resolvent sweep and a direct degree-$8$ $E_7$ sweep whose search volume "
        "contracts $45\\times$. Exact Hermite--Sylvester--Bareiss positivity, arbitrary-precision "
        "Sturm certification, and Cohen's Zassenhaus Round-2 algorithm refute every polynomial "
        "survivor. All bounds and computations are cross-verified across independent C++20, Rust, "
        "and Python implementations and machine-checked in Lean 4 and Mathlib4 with zero sorry."
    )
    good_kw = (
        "totally real octic fields, Nauru graph, Hunter--Minkowski geometry of numbers, "
        "Zassenhaus Round-2, Lean 4, Mathlib4"
    )

    def make_tex(title: str, abstract: str, keywords: str = good_kw) -> str:
        return (
            "\\documentclass{amsart}\n"
            "\\newcommand{\\AGL}{\\mathrm{AGL}}\n"
            "\\DeclareMathOperator{\\Gal}{Gal}\n"
            "\\begin{document}\n"
            f"\\title[Short]{{{title}}}\n"
            "\\author{Ergentics}\n"
            "\\subjclass[2020]{Primary 11R42; Secondary 11Y40}\n"
            f"\\keywords{{{keywords}}}\n"
            f"\\begin{{abstract}}\n{abstract}\n\\end{{abstract}}\n"
            "\\end{document}\n"
        )

    pos_tex = make_tex(
        "Unconditional Nonexistence of Totally Real Octic Nauru Fields via $E_6$/$E_7$ Geometry",
        good_abs,
    )
    pos_errs = check_title_abstract_editorial("SYNTH-POS", pos_tex)
    if pos_errs:
        return False, f"positive editorial control failed: {pos_errs}"

    neg_cases: List[Tuple[str, str, str]] = [
        (
            "overlong-title-words",
            make_tex(
                "A Very Long Title With Far Too Many Technical Words Stacked Across Multiple "
                "Methods And Subclauses Exceeding Sixteen Words",
                good_abs,
            ),
            "title word count",
        ),
        (
            "overlong-title-chars",
            make_tex(
                "Ultra-Comprehensive Characterization of Multidimensional Hyperelliptic "
                "Non-Archimedean Cohomological Obstructions in Algebraic Geometry",
                good_abs,
            ),
            "title length",
        ),
        (
            "title-bookkeeping-ratio",
            make_tex("Complete 50/50 Closure of Totally Real Octic Nauru Fields", good_abs),
            "title forbidden bookkeeping ratio",
        ),
        (
            "title-internal-id",
            make_tex("Closure of Octic Fields After PC-VII via Geometry of Numbers", good_abs),
            "title forbidden internal ID",
        ),
        (
            "overlong-abstract-words",
            make_tex("Octic Nauru Nonexistence", good_abs + " " + " ".join(["theorem"] * 120)),
            "abstract word count",
        ),
        (
            "too-many-abstract-paras",
            make_tex(
                "Octic Nauru Nonexistence",
                good_abs + "\n\nThird unnecessary paragraph violating the two-paragraph cap.",
            ),
            "abstract paragraphs",
        ),
        (
            "abstract-internal-id",
            make_tex("Octic Nauru Nonexistence", good_abs + " See NEG-M99 for details."),
            "abstract internal ID",
        ),
        (
            "abstract-telemetry",
            make_tex(
                "Octic Nauru Nonexistence",
                good_abs + " Consensus SplitMix64 digest 0x7ab693534b346761.",
            ),
            "abstract telemetry",
        ),
        (
            "abstract-custom-macro",
            make_tex("Octic Nauru Nonexistence", good_abs.replace("\\mathrm{AGL}", "\\AGL")),
            "custom preamble macro",
        ),
        (
            "over-cap-keywords",
            make_tex(
                "Octic Nauru Nonexistence",
                good_abs,
                keywords=", ".join(f"kw{i}" for i in range(1, 12)),
            ),
            "keywords count",
        ),
    ]
    for trap_name, tex_payload, expected_substr in neg_cases:
        trap_errs = check_title_abstract_editorial(f"TRAP-{trap_name}", tex_payload)
        if not any(expected_substr in e for e in trap_errs):
            return (
                False,
                f"editorial negative trap '{trap_name}' missed expected '{expected_substr}' (got {trap_errs})",
            )

    def _build_synth_pdf(page_streams: List[bytes]) -> bytes:
        # Build a minimal valid uncompressed %PDF-1.4 document with arbitrary FlateDecode page streams.
        objs: List[bytes] = []
        kids_refs = " ".join(f"{3 + 2 * i} 0 R" for i in range(len(page_streams))).encode("ascii")
        objs.append(b"1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n")
        objs.append(
            b"2 0 obj\n<< /Type /Pages /Kids ["
            + kids_refs
            + f"] /Count {len(page_streams)} >>\nendobj\n".encode("ascii")
        )
        for i, raw_stream in enumerate(page_streams):
            page_id = 3 + 2 * i
            cont_id = 4 + 2 * i
            comp = zlib.compress(raw_stream)
            objs.append(
                f"{page_id} 0 obj\n<< /Type /Page /Parent 2 0 R /Contents {cont_id} 0 R >>\nendobj\n".encode(
                    "ascii"
                )
            )
            objs.append(
                f"{cont_id} 0 obj\n<< /Length {len(comp)} /Filter /FlateDecode >>\nstream\n".encode("ascii")
                + comp
                + b"\nendstream\nendobj\n"
            )
        return b"%PDF-1.4\n" + b"".join(objs) + b"%%EOF\n"

    clean_pdf = _build_synth_pdf(
        [
            b"BT (Section 1 Introduction) Tj (Table 11. Summary) Tj ET\n",
            b"BT [(Ref)-10(erences)] TJ (Page et al., 2021) Tj ET\n",
        ]
    )
    bad_pdf_next_pg = _build_synth_pdf(
        [
            b"BT (Section 1 Introduction) Tj ET\n",
            b"BT [(Ref)-10(erences)] TJ (Page et al., 2021) Tj ET\n",
            b"BT (Table 11. Intruding Float) Tj ET\n",
        ]
    )
    bad_pdf_same_pg = _build_synth_pdf(
        [
            b"BT (Section 1) Tj ET\n",
            b"BT (References) Tj (Figure 3. Intruding Figure) Tj ET\n",
        ]
    )
    if _check_pdf_float_into_references(clean_pdf, "SYNTH-PDF-POS"):
        return False, "positive PDF float-barrier control failed unexpectedly"
    if not _check_pdf_float_into_references(bad_pdf_next_pg, "SYNTH-PDF-NEG-NEXT"):
        return False, "negative PDF trap missed float intruding on page after References"
    if not _check_pdf_float_into_references(bad_pdf_same_pg, "SYNTH-PDF-NEG-SAME"):
        return False, "negative PDF trap missed float intruding after References on same page"

    return True, f"1+{len(neg_cases)} editorial + 1+2 PDF float-barrier controls OK"


def _extract_pdf_page_lines_uncompressed(pdf_bytes: bytes) -> Optional[List[List[str]]]:
    """Linearly decode text lines per page from uncompressed %PDF-1.4 (returns None if /ObjStm compressed)."""
    if b"/ObjStm" in pdf_bytes:
        return None
    objs: Dict[int, bytes] = {}
    for chunk in pdf_bytes.split(b"endobj"):
        m = re.search(rb"(\d+)\s+0\s+obj\b", chunk)
        if m:
            objs[int(m.group(1))] = chunk[m.end() :]
    root_pages: Optional[int] = None
    for oid, body in objs.items():
        header = body.split(b"stream", 1)[0]
        if re.search(rb"/Type\s*/Pages\b", header) and b"/Parent" not in header:
            root_pages = oid
            break
    if root_pages is None:
        return []

    page_ids: List[int] = []

    def _walk(oid: int, depth: int = 0) -> None:
        if depth > 20 or oid not in objs:
            return
        header = objs[oid].split(b"stream", 1)[0]
        if re.search(rb"/Type\s*/Pages\b", header):
            km = re.search(rb"/Kids\s*\[(.*?)\]", header, re.S)
            if km:
                for kid in re.findall(rb"(\d+)\s+0\s+R", km.group(1)):
                    _walk(int(kid), depth + 1)
        elif re.search(rb"/Type\s*/Page\b", header):
            page_ids.append(oid)

    _walk(root_pages)

    def _decode_stream(oid: int) -> bytes:
        body = objs.get(oid, b"")
        sm = re.search(rb"stream\r?\n", body)
        if not sm:
            return b""
        end = body.rfind(b"endstream")
        if end == -1 or end < sm.end():
            return b""
        raw = body[sm.end() : end]
        if raw.endswith(b"\r\n"):
            raw = raw[:-2]
        elif raw.endswith(b"\n"):
            raw = raw[:-1]
        header = body[: sm.start()]
        if b"/FlateDecode" in header:
            try:
                return zlib.decompress(raw)
            except zlib.error:
                return b""
        return raw

    def _extract_lines(stream_bytes: bytes) -> List[str]:
        s = stream_bytes.decode("latin1", errors="replace")
        lines: List[str] = []
        i, n = 0, len(s)
        in_array = False
        arr_buf: List[str] = []
        while i < n:
            c = s[i]
            if c == "[":
                in_array = True
                arr_buf = []
                i += 1
            elif c == "]" and in_array:
                in_array = False
                if s[i + 1 : i + 6].lstrip().startswith("TJ"):
                    txt = "".join(arr_buf).strip()
                    if txt:
                        lines.append(txt)
                i += 1
            elif c == "(":
                j = i + 1
                depth = 1
                buf: List[str] = []
                while j < n and depth > 0:
                    ch = s[j]
                    if ch == "\\" and j + 1 < n:
                        nxt = s[j + 1]
                        if nxt in "()\\":
                            buf.append(nxt)
                            j += 2
                        elif nxt in "01234567":
                            m_oct = re.match(r"[0-7]{1,3}", s[j + 1 : j + 4])
                            if m_oct:
                                buf.append(chr(int(m_oct.group(0), 8)))
                                j += 1 + len(m_oct.group(0))
                            else:
                                j += 2
                        else:
                            j += 2
                    elif ch == "(":
                        depth += 1
                        buf.append(ch)
                        j += 1
                    elif ch == ")":
                        depth -= 1
                        if depth > 0:
                            buf.append(ch)
                        j += 1
                    else:
                        buf.append(ch)
                        j += 1
                piece = "".join(buf)
                if in_array:
                    arr_buf.append(piece)
                else:
                    if s[j : j + 6].lstrip().startswith("Tj") and piece.strip():
                        lines.append(piece.strip())
                i = j
            else:
                i += 1
        return lines

    pages_lines: List[List[str]] = []
    for pid in page_ids:
        header = objs[pid].split(b"stream", 1)[0]
        m_arr = re.search(rb"/Contents\s*\[(.*?)\]", header, re.S)
        if m_arr:
            cids = [int(x) for x in re.findall(rb"(\d+)\s+0\s+R", m_arr.group(1))]
        else:
            m_one = re.search(rb"/Contents\s+(\d+)\s+0\s+R", header)
            cids = [int(m_one.group(1))] if m_one else []
        all_lines: List[str] = []
        for cid in cids:
            all_lines.extend(_extract_lines(_decode_stream(cid)))
        pages_lines.append(all_lines)
    return pages_lines


def _check_pdf_float_into_references(pdf_bytes: bytes, label: str) -> List[str]:
    """Verify no Table or Figure float intrudes into or after the References section in uncompressed %PDF-1.4."""
    pages = _extract_pdf_page_lines_uncompressed(pdf_bytes)
    if not pages:
        return []
    ref_pg: Optional[int] = None
    ref_idx: Optional[int] = None
    start_pg = max(1, len(pages) // 2) if len(pages) > 2 else 0
    for pi in range(start_pg, len(pages)):
        for li, ln in enumerate(pages[pi]):
            if re.match(r"^(?:References|REFERENCES)$", ln.strip()):
                ref_pg = pi
                ref_idx = li
                break
        if ref_pg is not None:
            break
    if ref_pg is None or ref_idx is None:
        return []
    errs: List[str] = []
    float_rx = re.compile(r"^(?:Table|Figure)\s+\d+(?:[\.:]|\b)")
    for pi in range(ref_pg, len(pages)):
        scan_lines = pages[pi][ref_idx + 1 :] if pi == ref_pg else pages[pi]
        for ln in scan_lines:
            s = ln.strip()
            if float_rx.match(s):
                errs.append(
                    f"{label}: float caption '{s[:48]}' intrudes into References on page {pi + 1} "
                    f"(add \\usepackage[section]{{placeins}} and \\FloatBarrier before References)"
                )
    return errs


def gate_ci5_latex_bibtex() -> Tuple[bool, str]:
    """CI-5: Verify zero unresolved/duplicate labels, zero broken/unused BibTeX entries, POLICY.md §5.7 editorial guard, and zero PDF float-into-References intrusions."""
    errors: List[str] = []
    total_labels = 0
    total_cites = 0
    enforced_editorial = 0
    pdf_float_checked = 0

    if len(LEGACY_EDITORIAL_WAIVERS) != 8:
        errors.append(
            f"LEGACY_EDITORIAL_WAIVERS must remain frozen at 8 remaining legacy papers (got {len(LEGACY_EDITORIAL_WAIVERS)})"
        )
    ed_ok, ed_msg = _self_test_ci5_editorial()
    if not ed_ok:
        errors.append(f"CI-5 editorial self-test failed: {ed_msg}")

    for label, tex_rel, bib_rel, _tar_rel in CANONICAL_PAPERS:
        tex_src = strip_tex_comments((ROOT / tex_rel).read_text(encoding="utf-8"))
        bib_src = (ROOT / bib_rel).read_text(encoding="utf-8")

        raw_labels = re.findall(r"\\label\{([^}]+)\}", tex_src)
        seen_labels: Set[str] = set()
        for lb in raw_labels:
            if lb in seen_labels:
                errors.append(f"{label}: duplicate label {lb}")
            seen_labels.add(lb)
        total_labels += len(seen_labels)

        refs = re.findall(r"\\(?:eq|page)?ref\{([^}]+)\}", tex_src)
        for rf in refs:
            if rf not in seen_labels:
                errors.append(f"{label}: unresolved ref {rf}")

        bib_keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_src))
        cite_blocks = re.findall(
            r"\\cite(?:p|t|alp|alt|author|year|num)?\*?(?:\[[^\]]*\])*\{([^}]+)\}",
            tex_src,
        )
        cited: Set[str] = set()
        for blk in cite_blocks:
            for k in blk.split(","):
                k = k.strip()
                if k:
                    cited.add(k)
        total_cites += len(cited)

        missing = sorted(cited - bib_keys)
        if missing:
            errors.append(f"{label}: undefined cites {missing}")
        waived = FROZEN_UNUSED_BIB_WAIVERS.get(bib_rel, set())
        unused = sorted((bib_keys - cited) - waived)
        if unused:
            errors.append(f"{label}: unused bib entries {unused}")

        # Preprint & POLICY.md authorship/metadata invariants (zero AI co-authors, MSC 2020 & keywords).
        ai_rx = re.compile(r"\b(Gemini|Grok|Claude|ChatGPT|GPT-?\d|Copilot)\b", re.I)
        for auth in re.findall(r"\\author(?:\[[^\]]*\])?\{([^}]*)\}", tex_src):
            if ai_rx.search(auth):
                errors.append(f"{label}: AI assistant listed in \\author{{{auth}}}")
        for pauth in re.findall(r"pdfauthor=\{([^}]*)\}", tex_src):
            if ai_rx.search(pauth):
                errors.append(f"{label}: AI assistant listed in pdfauthor={{{pauth}}}")
        if "\\subjclass[2020]" not in tex_src:
            errors.append(f"{label}: missing \\subjclass[2020]")
        if "\\keywords{" not in tex_src:
            errors.append(f"{label}: missing \\keywords{{...}}")

        if tex_rel not in LEGACY_EDITORIAL_WAIVERS:
            enforced_editorial += 1
            errors.extend(check_title_abstract_editorial(label, tex_src))

        pdf_path = ROOT / (tex_rel[:-4] + ".pdf")
        if pdf_path.is_file():
            pdf_bytes = pdf_path.read_bytes()
            if b"/ObjStm" not in pdf_bytes:
                pdf_float_checked += 1
                errors.extend(_check_pdf_float_into_references(pdf_bytes, label))

    if errors:
        return False, "; ".join(errors[:5])
    return (
        True,
        f"{len(CANONICAL_PAPERS)}/{len(CANONICAL_PAPERS)} LaTeX/BibTeX papers clean "
        f"({total_labels} labels, {total_cites} cited bib keys, 0 unresolved/unused, "
        f"MSC/keywords/sole-author OK, {pdf_float_checked} zero-ObjStm PDFs 0 float-into-Ref intrusions, "
        f"§5.7 editorial: {enforced_editorial} new + {ed_msg})",
    )


def strip_md_code(src: str) -> str:
    # Remove fenced code blocks and inline code spans.
    src = re.sub(r"```.*?```", "", src, flags=re.S)
    src = re.sub(r"`[^`\n]+`", "", src)
    return src


def gate_ci6_markdown_links() -> Tuple[bool, str]:
    """CI-6: Verify every relative link across all tracked Markdown files resolves on disk."""
    md_files = [rel for rel in git_tracked_files() if rel.endswith(".md")]
    link_rx = re.compile(r"!?\[[^\]]*\]\(([^)]+)\)")
    checked_links = 0
    errors: List[str] = []
    for rel in md_files:
        md_path = ROOT / rel
        text = strip_md_code(md_path.read_text(encoding="utf-8"))
        for raw_target in link_rx.findall(text):
            target = raw_target.strip().split()[0].strip("<>")
            if not target or target.startswith(("#", "http://", "https://", "mailto:")):
                continue
            path_part = target.split("#", 1)[0]
            if not path_part:
                continue
            checked_links += 1
            resolved = (md_path.parent / path_part).resolve()
            if not resolved.exists():
                errors.append(f"{rel}: broken link -> {target}")
    if errors:
        return False, "; ".join(errors[:5]) + (f" (+{len(errors)-5} more)" if len(errors) > 5 else "")
    return True, f"{len(md_files)} Markdown files, {checked_links} relative links resolved (0 broken)"


def gate_ci12_universal_lexicon() -> Tuple[bool, str]:
    """CI-12: Verify Morpheus three-tier Universal Lexicon, LEXICON.md parity, & traps."""
    sys.path.insert(0, str(ROOT / "tests"))
    try:
        import lexicon_audit  # type: ignore[import-not-found]
    finally:
        if sys.path and sys.path[0] == str(ROOT / "tests"):
            sys.path.pop(0)
    ok, summary, _ = lexicon_audit.run_self_test(check_md_file=True)
    return ok, summary


LANE_NAME = "publication"
LANE_GATES: List[Tuple[str, str, Callable[[], Tuple[bool, str]]]] = [
    ("CI-3", "arXiv bundles 0/0 headers & parity", gate_ci3_arxiv_bundles),
    ("CI-4", "PNG/PDF metadata privacy", gate_ci4_binary_privacy),
    ("CI-5", "LaTeX/BibTeX cross-references", gate_ci5_latex_bibtex),
    ("CI-6", "Markdown relative link integrity", gate_ci6_markdown_links),
    ("CI-12", "Universal Lexicon & readability alignment", gate_ci12_universal_lexicon),
]
