#!/usr/bin/env python3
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
}

MAX_ZIP_BYTES = 100 * 1024 * 1024
MAX_TOTAL_BYTES = 250 * 1024 * 1024
FIXED_ZIP_DT = (2026, 1, 1, 0, 0, 0)

LOCAL_PATH_RX = re.compile(
    rb"(/home/[A-Za-z0-9._-]+/|/Users/[A-Za-z0-9._-]+/|[A-Za-z]:\\Users\\[A-Za-z0-9._-]+\\|"
    + b"file:"
    + b"///)"
)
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
PDF_VERSION_RX = re.compile(rb"^%PDF-(\d+\.\d+)")
INCLUDEGRAPHICS_RX = re.compile(r"\\includegraphics(?:\[[^\]]*\])?\{([^}]+)\}")


def inspect_pdf_cleanliness(payload: bytes, name: str) -> Tuple[List[str], Dict[str, object]]:
    """Inspect a PDF payload for active-content/SVG/local-path cleanliness and structural telemetry."""
    errs: List[str] = []
    m_ver = PDF_VERSION_RX.match(payload[:32])
    version = m_ver.group(1).decode("ascii") if m_ver else "invalid"
    if not m_ver:
        errs.append(f"Invalid PDF header in {name}")
    if LOCAL_PATH_RX.search(payload):
        errs.append(f"Local filesystem path metadata leak in {name}")
    for tok in PDF_FORBIDDEN_TOKENS:
        if tok in payload:
            errs.append(f"Forbidden active/unsafe PDF token {tok.decode('ascii', errors='replace')} in {name}")
    if b"<svg" in payload.lower():
        errs.append(f"Embedded SVG markup detected inside PDF {name}")
    telemetry: Dict[str, object] = {
        "name": name,
        "bytes": len(payload),
        "pdf_version": version,
        "has_objstm": b"/ObjStm" in payload,
        "has_smask": b"/SMask" in payload,
        "has_transparency": (b"/CA " in payload or b"/ca " in payload or b"/SMask" in payload),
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
    lines: List[str] = []
    for line in tex.splitlines():
        out: List[str] = []
        i = 0
        while i < len(line):
            ch = line[i]
            if ch == "\\" and i + 1 < len(line):
                out.append(line[i : i + 2])
                i += 2
                continue
            if ch == "%":
                break
            out.append(ch)
            i += 1
        lines.append("".join(out))
    return "\n".join(lines)


def _referenced_figures(tex_text: str) -> List[str]:
    clean = _strip_tex_comments(tex_text)
    refs: List[str] = []
    for raw in INCLUDEGRAPHICS_RX.findall(clean):
        ref = raw.strip()
        if not pathlib.Path(ref).suffix:
            ref = ref + ".pdf"
        if ref not in refs:
            refs.append(ref)
    return refs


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

    files: Dict[str, bytes] = {
        tex_path.name: tex_path.read_bytes(),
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
    tex_text = files[tex_path.name].decode("utf-8")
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
    """Strictly validate a Hexagon ZIP against every empirical rule (NEG-E12)."""
    errors: List[str] = []
    if not zip_path.is_file():
        return False, [f"ZIP file not found: {zip_path}"]

    zip_size = zip_path.stat().st_size
    if zip_size > MAX_ZIP_BYTES:
        errors.append(f"ZIP exceeds 100 MiB limit: {zip_size} bytes")

    expanded_size = 0
    tex_files: List[str] = []
    bib_files: List[str] = []
    all_names: Set[str] = set()
    tex_contents: Dict[str, str] = {}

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
                pdf_errs, _ = inspect_pdf_cleanliness(payload, name)
                errors.extend(pdf_errs)
            elif ext in {".tex", ".bib"} and LOCAL_PATH_RX.search(payload):
                errors.append(f"Local filesystem path metadata leak in {name}")

            if not in_anc and ext == ".tex":
                tex_files.append(name)
                tex_contents[name] = payload.decode("utf-8", errors="replace")
            elif not in_anc and ext == ".bib":
                bib_files.append(name)

    if zip_size + expanded_size > MAX_TOTAL_BYTES:
        errors.append(f"ZIP + expanded bytes exceed 250 MiB limit: {zip_size + expanded_size}")
    if len(tex_files) != 1:
        errors.append(f"Expected exactly 1 root .tex main file, found {tex_files}")
    if not bib_files:
        errors.append("Missing .bib bibliography file (Hexagon runs BibTeX from .bib, not .bbl)")

    for tname, ttext in tex_contents.items():
        for fig_rel in _referenced_figures(ttext):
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
                ):
                    p = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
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
                    text=True,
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
    """D/R/Seam self-test: 12/12 build, bit-exact determinism, & 10 adversarial validator controls."""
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

    return (
        True,
        f"{len(res_a)}/{len(CANONICAL_PAPERS)} Hexagon ZIPs built & verified (bit-exact deterministic, "
        f"0 .bbl, 0 .svg, 0 active PDF objects, 0 OS metadata, {len(neg_cases)}/{len(neg_cases)} negative + 1/1 anc/ controls PASS)",
    )


def run_compile_check() -> Tuple[bool, str]:
    """Extract all canonical *-hexagon.zip bundles and compile from scratch via pdflatex+bibtex (0 .bbl)."""
    if shutil.which("pdflatex") is None or shutil.which("bibtex") is None:
        return False, "pdflatex and bibtex must be installed for --compile-check"

    compiled = 0
    with tempfile.TemporaryDirectory(prefix="morpheus_hex_compile_") as td:
        tdir = pathlib.Path(td)
        zips = build_all_hexagon_zips(tdir / "zips", verify=True)
        for label, zpath, _ in zips:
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
            ]
            for cmd in steps:
                proc = subprocess.run(
                    cmd,
                    cwd=work,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                )
                if proc.returncode != 0:
                    tail = "\n".join(proc.stdout.splitlines()[-20:])
                    return False, f"{zpath.name} failed `{' '.join(cmd)}`:\n{tail}"

            log_text = (work / f"{stem}.log").read_text(encoding="utf-8", errors="replace")
            if "Citation `" in log_text and "undefined" in log_text:
                return False, f"{zpath.name} has undefined citations after BibTeX pass"
            if "Reference `" in log_text and "undefined" in log_text:
                return False, f"{zpath.name} has undefined references after BibTeX pass"
            compiled += 1

    return True, f"{compiled}/{len(CANONICAL_PAPERS)} Hexagon ZIPs compiled cleanly via pdflatex+bibtex (0 .bbl)"


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description="Build and validate deterministic Hexagon TeX ZIP bundles.")
    ap.add_argument("--out-dir", type=pathlib.Path, help="Output directory for *-hexagon.zip bundles")
    ap.add_argument("--verify", action="store_true", help="Strictly validate every generated ZIP")
    ap.add_argument("--self-test", action="store_true", help="Run deterministic build & adversarial validator self-test")
    ap.add_argument("--compile-check", action="store_true", help="Compile all extracted Hexagon ZIPs via pdflatex+bibtex")
    ap.add_argument("--diagnose", nargs="?", const="all", default=None, help="Run PDF/SVG/multi-engine LaTeX diagnostics for 'all' or a slug substring")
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

    if args.out_dir is not None:
        built = build_all_hexagon_zips(args.out_dir, verify=args.verify)
        for label, zpath, digest in built:
            print(f"[PASS] {zpath.name} ({zpath.stat().st_size} bytes, sha256={digest[:16]}...) — {label}")

    if not (args.self_test or args.compile_check or args.diagnose is not None or args.out_dir is not None):
        ap.print_help()
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
