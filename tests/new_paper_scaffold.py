#!/usr/bin/env python3
# Copyright (c) 2026 Ergentics LLC. All rights reserved.
# Author: Ashton Wilson (Ergentics, LLC)
# Released under Apache License 2.0 as described in the file LICENSE-APACHE.
# SPDX-License-Identifier: Apache-2.0
"""Day-1 Zero-Unsafe APA 7th + PRISMA 2020 Paper Workspace Scaffolder for Morpheus.

Generates a 17-file paper workspace under `papers/<slug>/` pre-aligned with all
16 Morpheus CI gates, Zero-Unsafe `%PDF-1.4` formatting (`0` legacy waivers),
Hexagon Math `POLICY.md §5.7`, APA 7th author-year style (`natbib` + `apalike`),
PRISMA 2020 `AUDIT_INTAKE.md` (`I27`), full-document jargon & license firewall
(`I28`–`I29`), immutable `Ergentics LLC` `Apache-2.0` SPDX headers on all
generated code, Rust Edition 2024 `#![forbid(unsafe_code)]`, freestanding
zero-pointer C++20, Mathlib4 `v4.36.0` (`-DwarningAsError=true`,
`-DautoImplicit=false`, `module`), `level L4_Sealed` `.mph` carrying human
`author` + the four canonical primary sources (`apa2020`, `page2021`,
`page2021ee`, `mathlib2020`), and SHA-256 `MANIFEST.sha256` Data Model separation.

Pure Python 3.12 standard library only (zero network, zero env, `-W error`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tikz_pipeline  # noqa: E402

SLUG_RE = re.compile(r"^[a-z][a-z0-9_]{2,48}$")
MSC_RE = re.compile(r"^[0-9]{2}[A-Z][0-9]{2}(?:,\s*[0-9]{2}[A-Z][0-9]{2})*$")
ALLOWLIST_MODEL_RE = re.compile(r"^(?:Gemini|Morpheus)[A-Za-z0-9 ._/-]*$")

APACHE_HEADER_LINES = (
    "Copyright (c) 2026 Ergentics LLC. All rights reserved.",
    "Author: Ashton Wilson (Ergentics, LLC)",
    "Released under Apache License 2.0 as described in the file LICENSE-APACHE.",
    "SPDX-License-Identifier: Apache-2.0",
)

CANONICAL_PRIMARY_SOURCES = (
    {
        "key": "apa2020",
        "doi": "10.1037/0000165-000",
        "apa_ascii": (
            "American Psychological Association. (2020). Publication manual of the "
            "American Psychological Association (7th ed.). American Psychological "
            "Association."
        ),
        "bib": (
            "@book{apa2020,\n"
            "  author    = {{American Psychological Association}},\n"
            "  title     = {Publication Manual of the {American Psychological Association}},\n"
            "  edition   = {7th},\n"
            "  publisher = {American Psychological Association},\n"
            "  pages     = {xxii + 427},\n"
            "  year      = {2020},\n"
            "  isbn      = {978-1-4338-3215-4},\n"
            "  doi       = {10.1037/0000165-000}\n"
            "}\n"
        ),
        "short_role": "APA 7th title page, citation, heading, and table/figure presentation standard",
    },
    {
        "key": "page2021",
        "doi": "10.1136/bmj.n71",
        "apa_ascii": (
            "Page, M. J., McKenzie, J. E., Bossuyt, P. M., Boutron, I., Hoffmann, T. C., "
            "Mulrow, C. D., Shamseer, L., Tetzlaff, J. M., Akl, E. A., Brennan, S. E., "
            "Chou, R., Glanville, J., Grimshaw, J. M., Hrobjartsson, A., Lalu, M. M., "
            "Li, T., Loder, E. W., Mayo-Wilson, E., McDonald, S., McGuinness, L. A., "
            "Stewart, L. A., Thomas, J., Tricco, A. C., Welch, V. A., Whiting, P., "
            "& Moher, D. (2021). The PRISMA 2020 statement: An updated guideline for "
            "reporting systematic reviews. BMJ, 372, n71."
        ),
        "bib": (
            "@article{page2021,\n"
            "  author  = {Page, Matthew J. and McKenzie, Joanne E. and Bossuyt, Patrick M. "
            "and Boutron, Isabelle and Hoffmann, Tammy C. and Mulrow, Cynthia D. "
            "and Shamseer, Larissa and Tetzlaff, Jennifer M. and Akl, Elie A. "
            "and Brennan, Sue E. and Chou, Roger and Glanville, Julie "
            "and Grimshaw, Jeremy M. and Hr{\\'o}bjartsson, Asbj{\\o}rn and Lalu, Manoj M. "
            "and Li, Tianjing and Loder, Elizabeth W. and Mayo-Wilson, Evan "
            "and McDonald, Steve and McGuinness, Luke A. and Stewart, Lesley A. "
            "and Thomas, James and Tricco, Andrea C. and Welch, Vivian A. "
            "and Whiting, Penny and Moher, David},\n"
            "  title   = {The {PRISMA} 2020 statement: An updated guideline for reporting systematic reviews},\n"
            "  journal = {BMJ},\n"
            "  volume  = {372},\n"
            "  pages   = {n71},\n"
            "  year    = {2021},\n"
            "  doi     = {10.1136/bmj.n71}\n"
            "}\n"
        ),
        "short_role": "PRISMA 2020 27-item checklist and 4-stage flow diagram statement",
    },
    {
        "key": "page2021ee",
        "doi": "10.1136/bmj.n160",
        "apa_ascii": (
            "Page, M. J., Moher, D., Bossuyt, P. M., Boutron, I., Hoffmann, T. C., "
            "Mulrow, C. D., Shamseer, L., Tetzlaff, J. M., Akl, E. A., Brennan, S. E., "
            "Chou, R., Glanville, J., Grimshaw, J. M., Hrobjartsson, A., Lalu, M. M., "
            "Li, T., Loder, E. W., Mayo-Wilson, E., McDonald, S., McGuinness, L. A., "
            "Stewart, L. A., Thomas, J., Tricco, A. C., Welch, V. A., Whiting, P., "
            "& McKenzie, J. E. (2021). PRISMA 2020 explanation and elaboration: "
            "Updated guidance and exemplars for reporting systematic reviews. BMJ, 372, n160."
        ),
        "bib": (
            "@article{page2021ee,\n"
            "  author  = {Page, Matthew J. and Moher, David and Bossuyt, Patrick M. "
            "and Boutron, Isabelle and Hoffmann, Tammy C. and Mulrow, Cynthia D. "
            "and Shamseer, Larissa and Tetzlaff, Jennifer M. and Akl, Elie A. "
            "and Brennan, Sue E. and Chou, Roger and Glanville, Julie "
            "and Grimshaw, Jeremy M. and Hr{\\'o}bjartsson, Asbj{\\o}rn and Lalu, Manoj M. "
            "and Li, Tianjing and Loder, Elizabeth W. and Mayo-Wilson, Evan "
            "and McDonald, Steve and McGuinness, Luke A. and Stewart, Lesley A. "
            "and Thomas, James and Tricco, Andrea C. and Welch, Vivian A. "
            "and Whiting, Penny and McKenzie, Joanne E.},\n"
            "  title   = {{PRISMA} 2020 explanation and elaboration: Updated guidance and exemplars for reporting systematic reviews},\n"
            "  journal = {BMJ},\n"
            "  volume  = {372},\n"
            "  pages   = {n160},\n"
            "  year    = {2021},\n"
            "  doi     = {10.1136/bmj.n160}\n"
            "}\n"
        ),
        "short_role": "PRISMA 2020 explanation, elaboration, and reporting exemplars",
    },
    {
        "key": "wilson2026prismam",
        "doi": "10.5281/zenodo.24727553",
        "apa_ascii": (
            "Wilson, A. (2026). PRISMA-Math: Preferred Reporting Items for Systematic Reviews, "
            "Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification "
            "(Morpheus Extension; pilot PRISMA-M v1.0). Ergentics, LLC."
        ),
        "bib": (
            "@misc{wilson2026prismam,\n"
            "  author       = {Wilson, Ashton},\n"
            "  title        = {{PRISMA-Math}: Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification ({Morpheus} Extension; pilot {PRISMA-M} v1.0)},\n"
            "  howpublished = {Ergentics, LLC},\n"
            "  year         = {2026},\n"
            "  doi          = {10.5281/zenodo.24727553}\n"
            "}\n"
        ),
        "short_role": "PRISMA-Math v1.8 mathematical reporting standard, Terms of Use, and mandatory dual citation",
    },
    {
        "key": "mathlib2020",
        "doi": "10.1145/3372885.3373824",
        "apa_ascii": (
            "The mathlib Community. (2020). The Lean Mathematical Library. "
            "Proceedings of the 9th ACM SIGPLAN International Conference on "
            "Certified Programs and Proofs (CPP 2020), 367-381."
        ),
        "bib": (
            "@inproceedings{mathlib2020,\n"
            "  author    = {{The mathlib Community}},\n"
            "  title     = {The {Lean} Mathematical Library},\n"
            "  booktitle = {Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020)},\n"
            "  pages     = {367--381},\n"
            "  year      = {2020},\n"
            "  doi       = {10.1145/3372885.3373824}\n"
            "}\n"
        ),
        "short_role": "Formal proof library foundation for machine-checked theorems",
    },
)

FORBIDDEN_TEX_PATTERNS = (
    r"\pdfinfo",
    r"\usepackage{xurl}",
    r"\nolinkurl",
    r"\write18",
    r"\openout",
    r"\input|",
    r"\usepackage{longtable}",
    r"\begin{longtable}",
)

LICENSE_BLEED_PATTERNS = (
    "Creative Commons",
    "CC BY",
    "CC~BY",
    "Apache License",
    "MIT License",
    "SPDX-License-Identifier",
    "Hex 1.0",
)

PRISMA_PHASES = ("Identification", "Screening", "Eligibility", "Included")

NA_EVASION_RE = re.compile(r"(?<![A-Za-z0-9_/\\.-])n/a(?![A-Za-z0-9_/\\.-])|not applicable", re.IGNORECASE)
CLINICAL_FRAMING_RE = re.compile(
    r"(?:clinical trials?|placebo|patient blinding|adverse harms|prospero|randomized clinical"
    r"|\b(?:patients?|pico|clinicians?)\b)",
    re.IGNORECASE,
)

MORPHEUS_PRISMA_27_ITEMS: tuple[tuple[str, str, str], ...] = (
    ("Item 01", "Title", "Self-contained mathematical title (<= 16 words, <= 120 chars) matching exact proved scope"),
    ("Item 02", "Structured Abstract", "Standalone plain-TeX/MathJax abstract (<= 250 words, 0 custom macros) stating governing equations, theorems, bounds, and assumptions"),
    ("Item 03", "Rationale", "Mathematical and historical motivation citing foundational and contemporary primary sources (`apa2020`, `page2021`, `page2021ee`)"),
    ("Item 04", "Objectives", "Explicit mathematical problem statements, unreduced governing equations, and target closed-form theorem hypotheses"),
    ("Item 05", "Eligibility Criteria", "Primary-source inclusion/exclusion rules requiring verifiable DOI/arXiv/ISBN metadata and zero internal self-archives"),
    ("Item 06", "Information Sources", "Bibliographic databases, journal archives, and formal-library registries searched through the current publication year"),
    ("Item 07", "Search Strategy", "Reproducible mathematical keyword, MSC 2020 classification, and citation-chaining queries"),
    ("Item 08", "Selection Process", "Deterministic 4-stage screening funnel (`Identification -> Screening -> Eligibility -> Included`) synchronized 1-to-1 with `references.bib` and `.mph`"),
    ("Item 09", "Data & Equation Extraction", "First-principles extraction of unreduced governing equations, physical/normalization conventions, and exact rational parameters"),
    ("Item 10", "Mathematical Outcomes & Invariants", "Target closed-form identities, stability windows, asymptotic remainders, and dimensionless accuracy functionals"),
    ("Item 11", "Governing-Equation Derivation Fidelity", "Independent re-derivation from unreduced governing equations prior to arithmetic evaluation (`NEG-E29`)"),
    ("Item 12", "Quantitative Accuracy & Effect Measures", "Dimensionless residuals, outward-rounded `<cfenv>` interval widths, ULP rounding ceilings, and standardized accuracy gains"),
    ("Item 13", "Synthesis & Multi-Plane Correspondence", "Cross-plane verification (`Rust Ed. 2024`, `Freestanding C++20 <cfenv>`, `Pure Lean 4.36.0`, `Mathlib4 3-Kernel`, `L4_Sealed .mph`) and subtraction-free estimators"),
    ("Item 14", "Omitted-Term & Truncation Audit", "Explicit bounds on asymptotic remainders, series tails, and floating-point subtractive-cancellation cliffs"),
    ("Item 15", "Formal Soundness & Axiom-Cone Certainty", "Literal `#print axioms` disclosure (`0 sorryAx`, `0 Lean.ofReduceBool`) and live `Gate F8` / 3-kernel `bwrap` comparator parity"),
    ("Item 16", "System & Source Selection Results", "Monotone 4-stage PRISMA count table (`Identified >= Screened >= Eligible >= Included`) with explicit mathematical exclusion reasons"),
    ("Item 17", "Characteristics of Included Systems", "Governing-equation derivation matrix (`>= 3` rows) mapping every system/source to its derived theorem and verification plane"),
    ("Item 18", "Discrepancy & Counterexample Assessment", "Itemized audit of pre- and post-derivation mathematical discrepancies, sign/factor traps, and constructive counterexamples"),
    ("Item 19", "Individual System & Theorem Verdicts", "Exact analytical closed forms, outward interval brackets, and independent numerical residuals per governing system"),
    ("Item 20", "Results of Syntheses & Seams", "Cross-plane `SplitMix64` seam parity (`0`-bit drift), stratified mechanism analysis, and baseline-shift sensitivity"),
    ("Item 21", "Boundary-Regime & Non-Vacuity Witnesses", "Explicit non-empty parameter witnesses certifying hypothesis satisfiability and boundary sharpness"),
    ("Item 22", "Certainty of Formal & Numerical Evidence", "Explicit partition between constructive/choice-free theorems, real-analytic Mathlib4 theorems, interval enclosures, and model assumptions"),
    ("Item 23", "Contextualized Discussion & Prior Art", "Direct comparison with prior published equations, honest scope boundaries, and contextualized open mathematical frontiers (`I41`)"),
    ("Item 24", "Workspace Registration & Provenance", "Hexagon `math.*` Primary & Cross-List subjects (`I39`), MSC 2020 codes, companion cross-links, and tracked `AUDIT_INTAKE.md` history"),
    ("Item 25", "Authorship, Affiliation, & AI Disclosure", "Human authorship (`Ashton Wilson`, `Ergentics, LLC`, `Copyright (c) 2026 Ergentics, LLC. All rights reserved.`) and allowlisted model disclosure"),
    ("Item 26", "Rights Separation & Competing Interests", "Strict separation between external hosting license metadata and repository `Apache-2.0` code headers (`I29` / `I31`, zero license bleed)"),
    ("Item 27", "Reproducible Artifacts & Archival", "Self-contained printed equations and APA tables (`0` `github.com` prose bleed) backed by SHA-256 `data/MANIFEST.sha256` and Zenodo DOI registry"),
)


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


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def pascal_from_slug(slug: str) -> str:
    return "".join(part.capitalize() for part in slug.split("_") if part)


HEXAGON_MATH_SUBJECTS = frozenset({
    "math.AC", "math.AG", "math.AP", "math.AT", "math.CA", "math.CO", "math.CT", "math.CV",
    "math.DG", "math.DS", "math.FA", "math.GM", "math.GN", "math.GR", "math.GT", "math.HO",
    "math.IT", "math.KT", "math.LO", "math.MG", "math.MP", "math.NA", "math.NT", "math.OA",
    "math.OC", "math.PR", "math.QA", "math.RA", "math.RT", "math.SG", "math.SP", "math.ST",
})


def parse_cross_list(raw: str) -> list[str]:
    return [tok.strip() for tok in raw.split(",") if tok.strip()]


def validate_inputs(
    slug: str,
    title: str,
    msc: str,
    model: str,
    paper_id: str,
    primary_subject: str = "math.NT",
    cross_list: str = "math.CO, math.LO",
) -> list[str]:
    errs: list[str] = []
    if not SLUG_RE.match(slug):
        errs.append(f"invalid slug {slug!r}: must match ^[a-z][a-z0-9_]{{2,48}}$")
    if ".." in slug or "/" in slug or "\\" in slug:
        errs.append("slug must not contain path separators or '..'")
    if len(title.strip()) < 8:
        errs.append("title must be at least 8 non-whitespace characters")
    if not MSC_RE.match(msc.strip()):
        errs.append(f"invalid MSC 2020 code list {msc!r}")
    if not ALLOWLIST_MODEL_RE.match(model.strip()):
        errs.append(
            f"disallowed active model {model!r}: S11_MODEL_ALLOWLIST permits Gemini* or Morpheus* only"
        )
    if not paper_id.strip():
        errs.append("paper_id must be non-empty")
    prim = primary_subject.strip()
    if prim not in HEXAGON_MATH_SUBJECTS:
        errs.append(f"invalid primary_subject {prim!r}: must be a valid Hexagon math.* code")
    cross_codes = parse_cross_list(cross_list)
    if not (1 <= len(cross_codes) <= 8):
        errs.append(f"cross_list must contain 1..=8 math.* codes (got {len(cross_codes)})")
    else:
        seen: set[str] = set()
        for code in cross_codes:
            if code not in HEXAGON_MATH_SUBJECTS:
                errs.append(f"invalid cross-list subject {code!r}")
            elif code == prim:
                errs.append(f"cross-list subject duplicates primary subject {prim!r}")
            elif code in seen:
                errs.append(f"duplicate cross-list subject {code!r}")
            seen.add(code)
    return errs


def render_workspace_files(
    slug: str,
    title: str,
    msc: str,
    model: str,
    paper_id: str,
    date_str: str,
    author: str = "Ashton Wilson",
    primary_subject: str = "math.NT",
    cross_list: str = "math.CO, math.LO",
) -> dict[str, str]:
    pascal = pascal_from_slug(slug)
    crate_name = f"morpheus_{slug}"
    seed = int.from_bytes(hashlib.sha256(slug.encode("utf-8")).digest()[:8], "little")
    seam_val = splitmix64(seed)

    calib_obj = {
        "schema_version": "1.0.0",
        "paper_id": paper_id,
        "slug": slug,
        "date": date_str,
        "seed": f"0x{seed:016x}",
        "splitmix64_first": f"0x{seam_val:016x}",
        "primary_sources": [s["key"] for s in CANONICAL_PRIMARY_SOURCES],
        "status": "scaffold_day1",
    }
    calib_text = json.dumps(calib_obj, indent=2) + "\n"
    calib_rel = f"data/{slug}_calibration.json"
    manifest_text = f"{sha256_bytes(calib_text.encode('utf-8'))}  {calib_rel}\n"

    spdx_hash = "".join(f"# {line}\n" for line in APACHE_HEADER_LINES)
    spdx_slashes = "".join(f"// {line}\n" for line in APACHE_HEADER_LINES)
    spdx_dash = "".join(f"-- {line}\n" for line in APACHE_HEADER_LINES)
    spdx_lean = "/-\n" + "\n".join(APACHE_HEADER_LINES) + "\n-/\n"

    rh_raw = title.strip()
    if len(rh_raw) <= 48:
        running_head = rh_raw
    else:
        cut = rh_raw[:48].rsplit(" ", 1)[0]
        running_head = (cut if len(cut) >= 12 else rh_raw[:48]).rstrip(" ,;:-")

    tex_content = (
        "% Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n"
        "\\ifdefined\\pdfminorversion\\pdfminorversion=4\\fi\n"
        "\\ifdefined\\pdfobjcompresslevel\\pdfobjcompresslevel=0\\fi\n"
        "\\documentclass[11pt,letterpaper]{article}\n"
        "\\usepackage[T1]{fontenc}\n"
        "\\usepackage{lmodern}\n"
        "\\usepackage[margin=1in,headheight=14pt,headsep=0.35in]{geometry}\n"
        "\\usepackage{mathtools,amssymb,amsthm,graphicx,booktabs,array,enumitem}\n"
        "\\usepackage[section]{placeins}\n"
        "\\usepackage{fancyhdr}\n"
        "\\usepackage{titlesec}\n"
        "\\usepackage[labelfont=bf,textfont=it,labelsep=newline,singlelinecheck=false,justification=raggedright,skip=4pt]{caption}\n"
        "\\usepackage[expansion=false]{microtype}\n"
        "\\usepackage[round,authoryear]{natbib}\n"
        "\\setlength{\\bibsep}{0.15em plus 0.1em}\n"
        "\\usepackage[hidelinks,pdfstartview=]{hyperref}\n"
        "\n"
        "% APA 7th Professional Frontmatter & Heading Layout (Pure LaTeX2e, Zero Forbidden Primitives)\n"
        "\\newcommand{\\mpRunningHead}{}\n"
        "\\newcommand{\\mpFullTitle}{}\n"
        "\\newcommand{\\mpAuthorName}{}\n"
        "\\newcommand{\\mpAffiliation}{}\n"
        "\\newcommand{\\mpDateText}{}\n"
        "\\newcommand{\\mpSubjClass}{}\n"
        "\\newcommand{\\mpKeywords}{}\n"
        "\\newcommand{\\mpRightsNote}{}\n"
        "\\newcommand{\\mpAuthorNoteBody}{}\n"
        "\\renewcommand{\\title}[2][]{\\renewcommand{\\mpRunningHead}{#1}\\renewcommand{\\mpFullTitle}{#2}}\n"
        "\\renewcommand{\\author}[1]{\\renewcommand{\\mpAuthorName}{#1}}\n"
        "\\newcommand{\\address}[1]{\\renewcommand{\\mpAffiliation}{#1}}\n"
        "\\renewcommand{\\date}[1]{\\renewcommand{\\mpDateText}{#1}}\n"
        "\\newcommand{\\subjclass}[2][2020]{\\renewcommand{\\mpSubjClass}{#2}}\n"
        "\\newcommand{\\keywords}[1]{\\renewcommand{\\mpKeywords}{#1}}\n"
        "\\renewcommand{\\thanks}[1]{\\renewcommand{\\mpRightsNote}{#1}}\n"
        "\\newcommand{\\authornote}[1]{\\renewcommand{\\mpAuthorNoteBody}{#1}}\n"
        "\n"
        "% APA 7th Sections 2.8 & 2.18: uppercase running head flush top-left + page number flush top-right on every page\n"
        "\\pagestyle{fancy}\n"
        "\\fancyhf{}\n"
        "\\fancyhead[L]{\\footnotesize\\MakeUppercase{\\mpRunningHead}}\n"
        "\\fancyhead[R]{\\footnotesize\\thepage}\n"
        "\\renewcommand{\\headrulewidth}{0pt}\n"
        "\\renewcommand{\\footrulewidth}{0pt}\n"
        "\n"
        "% APA 7th Section 2.27: Level 1 Centered Bold Title Case; Level 2 Flush-Left Bold; Level 3 Flush-Left Bold Italic\n"
        "\\titleformat{\\section}{\\centering\\large\\bfseries}{\\thesection.}{0.5em}{}\n"
        "\\titlespacing*{\\section}{0pt}{1.4em plus 0.3em minus 0.2em}{0.6em plus 0.15em}\n"
        "\\titleformat{\\subsection}{\\raggedright\\normalsize\\bfseries}{\\thesubsection.}{0.5em}{}\n"
        "\\titlespacing*{\\subsection}{0pt}{1.1em plus 0.2em minus 0.15em}{0.4em plus 0.1em}\n"
        "\\titleformat{\\subsubsection}{\\raggedright\\normalsize\\bfseries\\itshape}{\\thesubsubsection.}{0.5em}{}\n"
        "\\titlespacing*{\\subsubsection}{0pt}{0.9em plus 0.15em minus 0.1em}{0.3em plus 0.1em}\n"
        "\n"
        "% APA 7th Section 2.9 Abstract environment: bold centered heading, unindented single-block body\n"
        "\\renewenvironment{abstract}{%\n"
        "  \\begin{center}\\textbf{Abstract}\\end{center}\\vspace{0.25em}\\par\\noindent\\ignorespaces\n"
        "}{\\par}\n"
        "\n"
        "% APA 7th Sections 2.3-2.7 Professional Title Page (Page 1)\n"
        "\\newcommand{\\makeapatitlepage}{%\n"
        "  \\begin{titlepage}\n"
        "    \\thispagestyle{fancy}\n"
        "    \\linespread{1.15}\\selectfont\n"
        "    \\vspace*{2.1cm}\n"
        "    \\begin{center}\n"
        "      {\\Large\\bfseries \\mpFullTitle\\par}\n"
        "      \\vspace{1.6em}\n"
        "      {\\normalsize \\mpAuthorName\\par}\n"
        "      \\vspace{0.35em}\n"
        "      {\\normalsize \\mpAffiliation\\par}\n"
        "      \\vspace{0.8em}\n"
        "      {\\normalsize \\mpDateText\\par}\n"
        "    \\end{center}\n"
        "    \\vfill\n"
        "    \\begin{center}\n"
        "      {\\normalsize\\bfseries Author Note\\par}\n"
        "    \\end{center}\n"
        "    \\vspace{0.4em}\n"
        "    \\begingroup\n"
        "      \\setlength{\\parindent}{0.5in}\n"
        "      \\setlength{\\parskip}{0.45em}\n"
        "      \\small\n"
        "      \\par \\mpAuthorNoteBody\\par\n"
        "    \\endgroup\n"
        "    \\vspace*{0.8cm}\n"
        "  \\end{titlepage}%\n"
        "  \\setcounter{page}{2}%\n"
        "}\n"
        "\n"
        "% APA 7th Section 2.10 Keywords block beneath Abstract (Page 2), cleanly opening Page 3\n"
        "\\newcommand{\\makeapakeywords}{%\n"
        "  \\vspace{0.9em}\n"
        "  \\par\\noindent\\hspace*{0.5in}\\emph{Keywords:} \\mpKeywords.\\par\n"
        "  \\vspace{0.45em}\n"
        "  \\par\\noindent\\hspace*{0.5in}\\emph{2020 Mathematics Subject Classification:} \\mpSubjClass.\\par\n"
        "  \\clearpage\n"
        "}\n"
        "\n"
        "% APA 7th Section 2.11 Full title repeated bold & centered at top of Page 3 (Body Start)\n"
        "\\newcommand{\\makeapabodytitle}{%\n"
        "  \\begin{center}\n"
        "    {\\Large\\bfseries \\mpFullTitle\\par}\n"
        "  \\end{center}\n"
        "  \\vspace{0.8em}\n"
        "}\n"
        "\n"
        "\\numberwithin{equation}{section}\n"
        "\\theoremstyle{plain}\n"
        "\\newtheorem{theorem}{Theorem}[section]\n"
        "\\newtheorem{proposition}[theorem]{Proposition}\n"
        "\\newtheorem{lemma}[theorem]{Lemma}\n"
        "\\newtheorem{corollary}[theorem]{Corollary}\n"
        "\\theoremstyle{remark}\n"
        "\\newtheorem{remark}[theorem]{Remark}\n"
        "\\emergencystretch=3em\n"
        "\\raggedbottom\n"
        "\n"
        f"\\title[{running_head}]{{{title}}}\n"
        f"\\author{{{author}}}\n"
        "\\address{Ergentics, LLC}\n"
        "\\thanks{\\textcopyright\\ 2026 Ergentics, LLC. All rights reserved.}\n"
        f"\\date{{{date_str}}}\n"
        f"\\subjclass[2020]{{{msc}}}\n"
        "\\keywords{closed-form derivations, governing equations, systematic review, pure-vector TikZ, author-year citation}\n"
        "\\authornote{ORCID: 0009-0001-7062-6581. "
        f"This monograph investigates the mathematical structure, governing equations, and deductive foundations of {title.lower()}.\\par "
        "This research was conducted independently with no external funding and no competing financial or nonfinancial interests. "
        "Correspondence may be addressed to the author at Ergentics,~LLC. "
        "\\textcopyright\\ 2026 Ergentics,~LLC. All rights reserved.}\n"
        "\n"
        "\\begin{document}\n"
        "\\makeapatitlepage\n"
        "\n"
        "\\begin{abstract}\n"
        f"Working manuscript draft for {paper_id.replace('#', r'\#')} conducted under PRISMA-Math v1.8 ($5 \\to 5 \\to 5 \\to 5$). "
        "Replace this summary with a self-contained statement of the problem, governing equations, "
        "main theorems, quantitative bounds, formal verification scope, and open frontiers "
        "(at most 250 words, plain mathematical notation, and zero custom preamble macros).\n"
        "\\end{abstract}\n"
        "\\makeapakeywords\n"
        "\n"
        "\\makeapabodytitle\n"
        "\n"
        "\\section{Introduction}\\label{sec:intro}\n"
        "State the exact mathematical problem, historical context, and main results here. "
        "Manuscript presentation, title-page structure, author--year citations, and table/figure notes follow the APA~7th "
        "publication manual \\citep{apa2020}. Literature curation and transparent mathematical evidence "
        "reporting follow PRISMA-Math v1.8 \\citep{wilson2026prismam}, building upon the upstream PRISMA~2020 "
        "statement and elaboration \\citep{page2021,page2021ee}, while formal proof mechanization builds "
        "on the Lean mathematical library \\citep{mathlib2020}.\n"
        "\n"
        "\\begin{theorem}[Main Result]\\label{thm:main}\n"
        "Replace with the canonical theorem statement proved directly from the governing equations.\n"
        "\\end{theorem}\n"
        "\n"
        "\\begin{figure}[htbp]\n"
        "\\caption{PRISMA-Math v1.8 Evidence Screening Flow and Six-Axis Consistency Overview}\\label{fig:prisma_flow}\n"
        "\\centering\n"
        "\\includegraphics[width=0.94\\textwidth]{figures/fig1_prisma_math_flow.pdf}\n"
        "\\vspace{3pt}\\par\n"
        "{\\raggedright\\footnotesize\\emph{Note.} Standalone pure-vector TikZ figure compiled end-to-end from source with uniform typography \\citep{page2021,wilson2026prismam}.\\par}\n"
        "\\end{figure}\n"
        "\n"
        "\\begin{table}[htbp]\n"
        "\\caption{Baseline Methodological References}\\label{tab:standards}\n"
        "\\centering\n"
        "{\\small\n"
        "\\begin{tabular}{@{}>{\\raggedright\\arraybackslash}p{0.37\\textwidth}"
        ">{\\raggedright\\arraybackslash}p{0.29\\textwidth}"
        ">{\\raggedright\\arraybackslash}p{0.26\\textwidth}@{}}\n"
        "\\toprule\n"
        "Source & Identifier & Role \\\\\n"
        "\\midrule\n"
        "\\citet{apa2020} & \\texttt{10.1037/0000165-000} & Style and citation manual \\\\\n"
        "\\citet{page2021} & \\texttt{10.1136/bmj.n71} & Systematic-review statement \\\\\n"
        "\\citet{page2021ee} & \\texttt{10.1136/bmj.n160} & Guidance and exemplars \\\\\n"
        "\\citet{wilson2026prismam} & \\texttt{10.5281/zenodo.24727553} & PRISMA-Math v1.8 standard \\\\\n"
        "\\citet{mathlib2020} & \\texttt{10.1145/3372885.3373824} & Formal proof library \\\\\n"
        "\\bottomrule\n"
        "\\end{tabular}}\n"
        "\\vspace{4pt}\\par\n"
        "{\\raggedright\\footnotesize\\emph{Note.} Expand this table with "
        "domain-specific primary sources spanning classical foundations through 2026 \\citep{apa2020}.\\par}\n"
        "\\end{table}\n"
        "\n"
        "\\FloatBarrier\n"
        "\\section*{Acknowledgments, Protocol, and Disclosure}\n"
        f"Sole human author: {author} (Ergentics, LLC). "
        "\\textcopyright\\ 2026 Ergentics, LLC. All rights reserved. "
        "Every mathematical claim, erratum, refutation, and scope boundary in this monograph is governed strictly "
        "by its explicit governing equations, deductive proofs, counterexamples, and machine-checked formal certificates. "
        f"Mathematical synthesis, independent formal verification, and editorial preparation were assisted by {model}. "
        "Reporting adheres to \\citet{apa2020}, \\citet{page2021,page2021ee}, and \\citet{wilson2026prismam}. "
        "The author reports no competing interests.\n"
        "\n"
        "\\FloatBarrier\n"
        "\\bibliographystyle{apalike}\n"
        "\\bibliography{references}\n"
        "\\end{document}\n"
    )

    fig1_tikz_tex = tikz_pipeline.render_prisma_math_flow_tex(
        identified=len(CANONICAL_PRIMARY_SOURCES),
        screened=len(CANONICAL_PRIMARY_SOURCES),
        eligible=len(CANONICAL_PRIMARY_SOURCES),
        included=len(CANONICAL_PRIMARY_SOURCES),
        version_tag="PRISMA-Math v1.8",
        id_note=r"APA~7th, PRISMA~2020, PRISMA-Math, \& Mathlib4",
        inc_note=r"$100\%$ cited baseline primaries",
    )

    bib_content = "\n".join(src["bib"] for src in CANONICAL_PRIMARY_SOURCES)

    typ_content = (
        "// Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n"
        f"// Deterministic Typst companion for {paper_id} ({slug}).\n"
        f'#set document(title: "{title}", author: "{author}")\n'
        f'#let calib = json("../data/{slug}_calibration.json")\n'
        '#set page(paper: "us-letter", margin: 1in)\n'
        '#set text(font: "New Computer Modern", size: 11pt)\n'
        f"= {title}\n"
        f"*Author:* {author} (Ergentics, LLC) #h(1em) *Date:* #calib.date\n\n"
        "Copyright (c) 2026 Ergentics, LLC. All rights reserved.\n\n"
        "== Calibration Seam\n"
        "- Paper ID: `#calib.paper_id`\n"
        "- Seed: `#calib.seed`\n"
        "- SplitMix64 first: `#calib.splitmix64_first`\n"
        "\n== Foundational Primary Sources\n"
        + "".join(
            f"- *{s['key']}* (`{s['doi']}`): {s['apa_ascii']}\n"
            for s in CANONICAL_PRIMARY_SOURCES
        )
    )

    py_content = (
        "#!/usr/bin/env python3\n"
        f"{spdx_hash}"
        f'"""Zero-dependency Python 3.12 verifier for {paper_id} ({slug})."""\n'
        "\n"
        "from __future__ import annotations\n"
        "\n"
        "import argparse\n"
        "import json\n"
        "from pathlib import Path\n"
        "import sys\n"
        "\n"
        f"SEED = 0x{seed:016x}\n"
        "\n"
        "\n"
        "def splitmix64(x: int) -> int:\n"
        "    x = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF\n"
        "    z = x\n"
        "    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF\n"
        "    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF\n"
        "    return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF\n"
        "\n"
        "\n"
        "def main() -> int:\n"
        "    ap = argparse.ArgumentParser()\n"
        '    ap.add_argument("--check-only", action="store_true")\n'
        "    args = ap.parse_args()\n"
        "    val = splitmix64(SEED)\n"
        f'    data_path = Path(__file__).resolve().parent.parent / "data" / "{slug}_calibration.json"\n'
        '    calib = json.loads(data_path.read_text(encoding="utf-8"))\n'
        '    expected = int(calib["splitmix64_first"], 16)\n'
        "    if val != expected:\n"
        '        print(f"FAIL seam mismatch: got 0x{val:016x} != 0x{expected:016x}", file=sys.stderr)\n'
        "        return 1\n"
        '    mode = "check-only" if args.check_only else "full"\n'
        '    print(f"[PASS] {calib[\'paper_id\']} ({mode}) seam=0x{val:016x}")\n'
        "    return 0\n"
        "\n"
        "\n"
        'if __name__ == "__main__":\n'
        "    raise SystemExit(main())\n"
    )

    cargo_toml = (
        "[package]\n"
        f'name = "{crate_name}"\n'
        'version = "0.1.0"\n'
        'edition = "2024"\n'
        'rust-version = "1.85"\n'
        'license = "Apache-2.0"\n'
        "\n"
        "[lints.rust]\n"
        'unsafe_code = "forbid"\n'
        'deprecated = "forbid"\n'
        'deprecated_in_future = "forbid"\n'
        'non_ascii_idents = "forbid"\n'
    )

    rust_main = (
        f"{spdx_slashes}"
        "#![forbid(unsafe_code, deprecated, deprecated_in_future, non_ascii_idents)]\n"
        "\n"
        f"const SEED: u64 = 0x{seed:016x};\n"
        f"const EXPECTED: u64 = 0x{seam_val:016x};\n"
        "\n"
        "fn splitmix64(mut x: u64) -> u64 {\n"
        "    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);\n"
        "    let mut z = x;\n"
        "    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);\n"
        "    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);\n"
        "    z ^ (z >> 31)\n"
        "}\n"
        "\n"
        "fn main() {\n"
        "    let got = splitmix64(SEED);\n"
        '    assert_eq!(got, EXPECTED, "SplitMix64 seam mismatch");\n'
        f'    println!("[PASS] {paper_id} Rust seam=0x{{got:016x}}");\n'
        "}\n"
        "\n"
        "#[cfg(test)]\n"
        "mod tests {\n"
        "    use super::*;\n"
        "    #[test]\n"
        "    fn test_seam_parity() {\n"
        "        assert_eq!(splitmix64(SEED), EXPECTED);\n"
        "    }\n"
        "}\n"
    )

    cpp_oracle = (
        f"{spdx_slashes}"
        f"// Freestanding zero-heap zero-pointer C++20 oracle for {paper_id} ({slug}).\n"
        "#include <cfenv>\n"
        "#include <cstdint>\n"
        "#include <cstdio>\n"
        "\n"
        "namespace {\n"
        f"constexpr std::uint64_t kSeed = 0x{seed:016x}ULL;\n"
        f"constexpr std::uint64_t kExpected = 0x{seam_val:016x}ULL;\n"
        "\n"
        "constexpr std::uint64_t splitmix64(std::uint64_t x) noexcept {\n"
        "  x += 0x9E3779B97F4A7C15ULL;\n"
        "  std::uint64_t z = x;\n"
        "  z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;\n"
        "  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;\n"
        "  return z ^ (z >> 31);\n"
        "}\n"
        "}  // namespace\n"
        "\n"
        "int main() {\n"
        "  std::fesetround(FE_UPWARD);\n"
        "  const std::uint64_t got = splitmix64(kSeed);\n"
        "  if (got != kExpected) {\n"
        '    std::fprintf(stderr, "FAIL seam mismatch\\n");\n'
        "    return 1;\n"
        "  }\n"
        '  std::printf("[PASS] C++20 seam=0x%016llx\\n", static_cast<unsigned long long>(got));\n'
        "  return 0;\n"
        "}\n"
    )

    lakefile_toml = (
        f'name = "morpheus_{slug}"\n'
        'version = "0.1.0"\n'
        f'defaultTargets = ["Morpheus{pascal}"]\n'
        'moreLeanArgs = ["-DwarningAsError=true", "-DautoImplicit=false"]\n'
        "\n"
        "[[lean_lib]]\n"
        f'name = "Morpheus{pascal}"\n'
    )

    challenge_lean = (
        f"{spdx_lean}"
        "module\n"
        "\n"
        f"/-!\n# {title} — Challenge Surface\n\n"
        f"Canonical statement surface for {paper_id}.\n-/\n"
        "\n"
        "public section\n"
        "\n"
        f"namespace Morpheus{pascal}\n"
        "\n"
        "/-- Day-1 placeholder theorem: replace with canonical Paper statement. -/\n"
        "theorem day1_scaffold_identity (n : Nat) : n + 0 = n := by\n"
        "  exact Nat.add_zero n\n"
        "\n"
        f"end Morpheus{pascal}\n"
    )

    solution_lean = (
        f"{spdx_lean}"
        "module\n"
        "\n"
        f"/-!\n# {title} — Solution Module\n\n"
        f"Complete machine-checked proof module for {paper_id}.\n-/\n"
        "\n"
        "public section\n"
        "\n"
        f"namespace Morpheus{pascal}\n"
        "\n"
        "/-- Day-1 placeholder proof: replace with canonical Paper proof. -/\n"
        "theorem day1_scaffold_identity (n : Nat) : n + 0 = n := by\n"
        "  exact Nat.add_zero n\n"
        "\n"
        f"end Morpheus{pascal}\n"
    )

    formalization_yaml = (
        'schema_version: "0.4"\n'
        "project:\n"
        f'  name: "morpheus_{slug}"\n'
        '  license: "Apache-2.0"\n'
        '  toolchain: "leanprover/lean4:v4.36.0"\n'
        f'  model: "{model}"\n'
        "paper:\n"
        f'  id: "{paper_id}"\n'
        f'  title: "{title}"\n'
        f'  author: "{author}"\n'
        f'  date: "{date_str}"\n'
    )

    mph_sources = "\n".join(
        f'source {s["key"]} apa "{s["apa_ascii"]}" doi "{s["doi"]}"'
        for s in CANONICAL_PRIMARY_SOURCES
    )
    mph_content = (
        f"{spdx_dash}"
        f"-- Native Morpheus Proof Language (.mph) L4_Sealed starter module for {paper_id}.\n"
        f"module {pascal}Scaffold\n"
        f'paper "{paper_id}"\n'
        f'author "{author}"\n'
        'model "Morpheus-AutoProver-v0.5.1"\n'
        "level L4_Sealed\n"
        f"prisma identified={len(CANONICAL_PRIMARY_SOURCES)} "
        f"screened={len(CANONICAL_PRIMARY_SOURCES)} "
        f"eligible={len(CANONICAL_PRIMARY_SOURCES)} "
        f"included={len(CANONICAL_PRIMARY_SOURCES)}\n"
        f"{mph_sources}\n"
        "\n"
        "theorem day1_nonneg_square : forall x : Rat, x * x >= 0 by auto\n"
    )

    source_rows = "\n".join(
        f"| `{s['key']}` | `{s['doi']}` | {s['short_role']} | {s['apa_ascii']} |"
        for s in CANONICAL_PRIMARY_SOURCES
    )
    prisma_checklist_rows = "\n".join(
        f"| **{item_id}** | {topic} | {math_adaptation} | `Section 1` / `AUDIT_INTAKE.md` |"
        for item_id, topic, math_adaptation in MORPHEUS_PRISMA_27_ITEMS
    )
    cross_codes = parse_cross_list(cross_list)
    cross_md = ", ".join(f"`{c}`" for c in cross_codes)
    msc_md = ", ".join(f"`{m.strip()}`" for m in msc.split(",") if m.strip())
    audit_intake_md = (
        f"# {paper_id} Intake & Audit Ledger — *{title}*\n\n"
        f"**Date:** `{date_str}` · **Author:** `{author} (Ergentics, LLC)` · **Model:** `{model}` · **Workspace:** `papers/{slug}/`\n\n"
        "## 1. PRISMA-Math v1.8 & PRISMA 2020 Systematic Literature Flow (`I27`, `I42`, `I44`)\n\n"
        "Template initialized with the five mandatory foundational primary sources "
        "(`apa2020`, `page2021`, `page2021ee`, `wilson2026prismam`, `mathlib2020`). Update all counts as "
        "domain-specific peer-reviewed literature through **2026** is screened and added.\n\n"
        "| PRISMA 2020 Stage | Count | Exclusion / Filtering Criteria & Audit Record |\n"
        "| :--- | :---: | :--- |\n"
        "| **1. Identification** | `5` | Foundational APA 7th, PRISMA 2020 Statement & E&E, PRISMA-Math v1.8, and Mathlib4 primary sources (`0` duplicates removed) |\n"
        "| **2. Screening** | `5` | Title, author list, publication venue, and DOI verified (`0` records excluded at screening) |\n"
        "| **3. Eligibility** | `5` | Full-text citation integrity, zero placeholders, pure-ASCII BibTeX/MPH compatibility (`0` excluded at eligibility) |\n"
        "| **4. Included** | `5` | Synchronized across `paper/references.bib`, `paper/figures/fig1_prisma_math_flow.tex`, and `proofs/"
        + slug
        + ".mph` (`level L4_Sealed`) |\n\n"
        "### Canonical Baseline Primary Sources (APA 7th)\n\n"
        "| Key | DOI | Role | Full Reference |\n"
        "| :--- | :--- | :--- | :--- |\n"
        f"{source_rows}\n\n"
        "## 2. Governing-Equation-to-Theorem First-Principles Derivation Matrix (`I27`, >= 3 Rows)\n\n"
        "| ID | Governing Equation | Derived Claim | Rust | C++20 `<cfenv>` | Lean 4.36.0 | `.mph` | Status |\n"
        "| :--- | :--- | :--- | :---: | :---: | :---: | :---: | :--- |\n"
        "| `G-01` | Replace with governing PDE/ODE/identity #1 | `Theorem 1.1` | Pending | Pending | Pending | `day1_nonneg_square` | `OPEN` |\n"
        "| `G-02` | Replace with governing PDE/ODE/identity #2 | `Theorem 2.1` | Pending | Pending | Pending | `day1_nonneg_square` | `OPEN` |\n"
        "| `G-03` | Replace with governing PDE/ODE/identity #3 | `Theorem 3.1` | Pending | Pending | Pending | `day1_nonneg_square` | `OPEN` |\n\n"
        "## 3. Morpheus PRISMA 27-Item Customized Mathematical Checklist (`I42`, Zero Uncustomized Cells)\n\n"
        "| Item | PRISMA 2020 Topic | Morpheus Mathematical & Governing-Equation Customization | Verification Location |\n"
        "| :--- | :--- | :--- | :--- |\n"
        f"{prisma_checklist_rows}\n\n"
        "## 4. Primary Subject, Cross-List Subjects, & Cross-Links (`I39`)\n\n"
        f"- **Primary Subject:** `{primary_subject.strip()}`\n"
        f"- **Cross-List Subjects:** {cross_md} (`{len(cross_codes)}/8`, disjoint from primary)\n"
        f"- **MSC 2020 Classifications:** {msc_md}\n"
        "- **Section 04 Formalization (Allowlisted Hosts Only):** Empty on Hexagon form until registered in `Mathlib` / `Palomar` / `Prove2.me` / `Tau Ceti` (`NEG-E14` / `NEG-E30`)\n"
        "- **Cross-Links:**\n"
        "  - Companion Papers: Add resolved `slug` and `hexagon:*` links matching `data/zenodo/paper_dois.json`\n"
        f"  - Repository Workspace: [`https://github.com/Ergentics1/Morpheus/tree/main/papers/{slug}`](https://github.com/Ergentics1/Morpheus/tree/main/papers/{slug})\n\n"
        "## 5. External Moderation Triage & Quality Assessment (`PRISMA-Math v1.8` §8 / `I45`, Optional — Populated Only Upon External Review)\n\n"
        "- **Moderation Status:** `draft / pre-submission` (zero external moderation rounds received yet; populate six-verdict triage + `MQ-1`–`MQ-4` scores upon any external review).\n"
    )

    readme_md = (
        f"# {paper_id}: *{title}*\n\n"
        f"- **Morpheus PRISMA & Derivation Audit:** [`AUDIT_INTAKE.md`](AUDIT_INTAKE.md)\n"
        f"- **Canonical APA 7th Title-Page TeX (`%PDF-1.4`, zero waivers):** [`paper/{slug}.tex`](paper/{slug}.tex)\n"
        "- **End-to-End Pure-TikZ Figure Sources (`tests/tikz_pipeline.py`):** [`paper/figures/fig1_prisma_math_flow.tex`](paper/figures/fig1_prisma_math_flow.tex)\n"
        f"- **Primary-Source Bibliography (`apa2020`, `page2021`, `page2021ee`, `wilson2026prismam`, `mathlib2020`):** [`paper/references.bib`](paper/references.bib)\n"
        f"- **Deterministic Typst Companion:** [`paper/{slug}.typ`](paper/{slug}.typ)\n"
        f"- **Python Verifier:** [`code/verify_{slug}.py`](code/verify_{slug}.py)\n"
        f"- **Rust Edition 2024 Crate (`Apache-2.0`):** [`rust/`](rust/)\n"
        f"- **Freestanding C++20 Oracle (`Apache-2.0`):** [`cpp/fenv_oracle.cpp`](cpp/fenv_oracle.cpp)\n"
        f"- **Lean 4.36.0 Formalization (`Apache-2.0`):** [`formalization/`](formalization/)\n"
        f"- **Native `L4_Sealed` `.mph` Proof Module (`Apache-2.0`):** [`proofs/{slug}.mph`](proofs/{slug}.mph)\n"
        f"- **SHA-256 Data Manifest:** [`data/MANIFEST.sha256`](data/MANIFEST.sha256)\n"
    )

    return {
        "README.md": readme_md,
        "AUDIT_INTAKE.md": audit_intake_md,
        f"paper/{slug}.tex": tex_content,
        "paper/figures/fig1_prisma_math_flow.tex": fig1_tikz_tex,
        "paper/references.bib": bib_content,
        f"paper/{slug}.typ": typ_content,
        f"code/verify_{slug}.py": py_content,
        "rust/Cargo.toml": cargo_toml,
        "rust/src/main.rs": rust_main,
        "cpp/fenv_oracle.cpp": cpp_oracle,
        "formalization/lakefile.toml": lakefile_toml,
        "formalization/lean-toolchain": "leanprover/lean4:v4.36.0\n",
        "formalization/Challenge.lean": challenge_lean,
        "formalization/Solution.lean": solution_lean,
        "formalization/formalization.yaml": formalization_yaml,
        f"proofs/{slug}.mph": mph_content,
        calib_rel: calib_text,
        "data/MANIFEST.sha256": manifest_text,
    }


def write_workspace(
    dest_dir: Path,
    files: dict[str, str],
    force: bool = False,
) -> tuple[int, int]:
    if dest_dir.exists() and any(dest_dir.iterdir()) and not force:
        raise FileExistsError(f"target directory already exists and is non-empty: {dest_dir}")
    digest_xor = 0
    buf = bytearray()
    for rel in sorted(files):
        out = dest_dir / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        raw = files[rel].encode("utf-8")
        out.write_bytes(raw)
        h = hashlib.sha256(raw).digest()
        digest_xor ^= int.from_bytes(h[:8], "little")
        buf.extend(rel.encode("utf-8"))
        buf.extend(h)
    return digest_xor, fnv1a64(bytes(buf))


def audit_generated_workspace(dest_dir: Path, slug: str) -> list[str]:
    errs: list[str] = []
    tex_text = (dest_dir / f"paper/{slug}.tex").read_text(encoding="utf-8")
    if "\\pdfminorversion=4" not in tex_text or "\\pdfobjcompresslevel=0" not in tex_text:
        errs.append("missing %PDF-1.4 zero-ObjStm header in .tex")
    if "pdfstartview=" not in tex_text:
        errs.append("missing hyperref pdfstartview= guard against /OpenAction")
    if "{natbib}" not in tex_text or "authoryear" not in tex_text or "\\bibliographystyle{apalike}" not in tex_text:
        errs.append("missing APA author-year natbib + apalike bibliography setup in .tex")
    if "\\FloatBarrier" not in tex_text:
        errs.append("missing \\FloatBarrier float-containment guard in .tex (I43)")
    for apa_tok in (
        "\\makeapatitlepage",
        "\\begin{titlepage}",
        "Author Note",
        "\\usepackage{fancyhdr}",
        "\\makeapakeywords",
        "\\makeapabodytitle",
    ):
        if apa_tok not in tex_text:
            errs.append(f"missing APA 7th Title Page / frontmatter element {apa_tok!r} in .tex (I43c)")
    tp_match = re.search(r"\\begin\{titlepage\}(.*?)\\end\{titlepage\}", tex_text, re.S)
    an_match = re.search(r"\\authornote\{([^{}]*(?:\{[^{}]*\}[^{}]*)*)\}", tex_text, re.S)
    tp_parts: list[str] = []
    if tp_match:
        if "Mathematics Subject Classification" in tp_match.group(1):
            errs.append("APA 7th Title Page duplicates Mathematics Subject Classification inside titlepage (I43c)")
        tp_parts.append(tp_match.group(1))
    if an_match:
        tp_parts.append(an_match.group(1))
    tp_lower = "\n".join(tp_parts).lower()
    for bad_tp in (
        "gemini",
        "claude",
        "gpt-",
        "llama",
        "morpheus-autoprover",
        "prisma-math",
        "apa 7th",
        "apa~7th",
        "formalization-registry",
        "at the time of writing",
        "machine-checked",
        "edition ",
        "edition~",
    ):
        if bad_tp in tp_lower:
            errs.append(f"APA 7th Title Page / Author Note contains non-timeless meta-jargon or model string {bad_tp!r} (I43c)")
    if "github.com" in tex_text.lower():
        errs.append("github.com URL bleed found in generated .tex manuscript")
    if "Ergentics, LLC" not in tex_text or "All rights reserved" not in tex_text:
        errs.append("generated .tex missing Ergentics, LLC and All rights reserved retention (I31/B18)")
    active_tex = "\n".join(line.split("%", 1)[0] for line in tex_text.splitlines())
    clin_tex = CLINICAL_FRAMING_RE.search(active_tex)
    if clin_tex:
        errs.append(f"clinical-trial framing bleed {clin_tex.group(0)!r} found in generated .tex (I42)")
    for pat in FORBIDDEN_TEX_PATTERNS:
        if pat in tex_text:
            errs.append(f"forbidden TeX pattern {pat!r} found in generated .tex")
    for pat in LICENSE_BLEED_PATTERNS:
        if pat in tex_text:
            errs.append(f"license bleed pattern {pat!r} found in generated .tex (I29)")

    fig1_path = dest_dir / "paper/figures/fig1_prisma_math_flow.tex"
    if not fig1_path.is_file():
        errs.append("missing Day-1 end-to-end pure-TikZ source paper/figures/fig1_prisma_math_flow.tex (I44)")
    else:
        errs.extend(
            tikz_pipeline.audit_tikz_source(
                fig1_path.read_text(encoding="utf-8"),
                "paper/figures/fig1_prisma_math_flow.tex",
            )
        )

    typ_text = (dest_dir / f"paper/{slug}.typ").read_text(encoding="utf-8")
    for pat in LICENSE_BLEED_PATTERNS:
        if pat in typ_text:
            errs.append(f"license bleed pattern {pat!r} found in generated .typ (I31)")
    if "Ergentics, LLC" not in typ_text or "All rights reserved" not in typ_text:
        errs.append("generated .typ missing Ergentics, LLC and All rights reserved retention (I31)")

    bib_text = (dest_dir / "paper/references.bib").read_text(encoding="utf-8")
    for src in CANONICAL_PRIMARY_SOURCES:
        if f"{{{src['key']}," not in bib_text or src["doi"] not in bib_text:
            errs.append(f"references.bib missing canonical source {src['key']} ({src['doi']})")
        if f"{{{src['key']}}}" not in tex_text and f",{src['key']}" not in tex_text and f"{src['key']}," not in tex_text:
            errs.append(f".tex does not cite canonical source {src['key']}")

    audit_path = dest_dir / "AUDIT_INTAKE.md"
    if not audit_path.is_file():
        errs.append("missing AUDIT_INTAKE.md (I27)")
    else:
        audit_text = audit_path.read_text(encoding="utf-8")
        if "PRISMA 2020" not in audit_text:
            errs.append("AUDIT_INTAKE.md missing PRISMA 2020 section (I27)")
        for phase in PRISMA_PHASES:
            if phase not in audit_text:
                errs.append(f"AUDIT_INTAKE.md missing PRISMA phase {phase!r} (I27)")
        if "Governing-Equation" not in audit_text:
            errs.append("AUDIT_INTAKE.md missing Governing-Equation matrix (I27)")
        for item_id, _, _ in MORPHEUS_PRISMA_27_ITEMS:
            if f"**{item_id}**" not in audit_text:
                errs.append(f"AUDIT_INTAKE.md missing Morpheus PRISMA checklist {item_id} (I42)")
        na_hit = NA_EVASION_RE.search(audit_text)
        if na_hit:
            errs.append(f"AUDIT_INTAKE.md contains forbidden N/A evasion token {na_hit.group(0)!r} (I42)")
        clin_audit = CLINICAL_FRAMING_RE.search(audit_text)
        if clin_audit:
            errs.append(f"AUDIT_INTAKE.md contains clinical-trial framing {clin_audit.group(0)!r} (I42)")
        for req_i39 in ("Primary Subject:", "Cross-List Subjects:", "Cross-Links:"):
            if req_i39 not in audit_text:
                errs.append(f"AUDIT_INTAKE.md missing {req_i39!r} section (I39)")

    mph_text = (dest_dir / f"proofs/{slug}.mph").read_text(encoding="utf-8")
    if "level L4_Sealed" not in mph_text or "author \"" not in mph_text or "prisma " not in mph_text:
        errs.append(f"proofs/{slug}.mph missing level L4_Sealed, author, or prisma declaration")
    if mph_text.lstrip().startswith("//"):
        errs.append(f"proofs/{slug}.mph must use '--' comments, not '//'")
    if not mph_text.isascii():
        errs.append(f"proofs/{slug}.mph must be pure ASCII")
    for src in CANONICAL_PRIMARY_SOURCES:
        if f"source {src['key']} apa " not in mph_text or src["doi"] not in mph_text:
            errs.append(f"proofs/{slug}.mph missing canonical source {src['key']} ({src['doi']})")

    cargo_text = (dest_dir / "rust/Cargo.toml").read_text(encoding="utf-8")
    if (
        'edition = "2024"' not in cargo_text
        or 'unsafe_code = "forbid"' not in cargo_text
        or 'license = "Apache-2.0"' not in cargo_text
    ):
        errs.append("Rust Cargo.toml missing Edition 2024, forbid(unsafe_code), or Apache-2.0")

    yaml_text = (dest_dir / "formalization/formalization.yaml").read_text(encoding="utf-8")
    if 'license: "Apache-2.0"' not in yaml_text:
        errs.append("formalization.yaml missing Apache-2.0 license")

    for code_rel in (
        f"code/verify_{slug}.py",
        "rust/src/main.rs",
        "cpp/fenv_oracle.cpp",
        "formalization/Challenge.lean",
        "formalization/Solution.lean",
        f"proofs/{slug}.mph",
    ):
        ct = (dest_dir / code_rel).read_text(encoding="utf-8")
        for line in APACHE_HEADER_LINES:
            if line not in ct:
                errs.append(f"{code_rel} missing immutable Ergentics LLC Apache-2.0 header line: {line}")

    lake_text = (dest_dir / "formalization/lakefile.toml").read_text(encoding="utf-8")
    if "-DwarningAsError=true" not in lake_text or "-DautoImplicit=false" not in lake_text:
        errs.append("Lean lakefile.toml missing warningAsError or autoImplicit=false")

    for lean_name in ("Challenge.lean", "Solution.lean"):
        lt = (dest_dir / "formalization" / lean_name).read_text(encoding="utf-8")
        if "\nmodule\n" not in lt and not lt.startswith("module\n"):
            errs.append(f"{lean_name} missing `module` declaration")
        if "sorry" in lt or "axiom " in lt:
            errs.append(f"{lean_name} contains forbidden sorry/axiom")

    manifest_line = (dest_dir / "data/MANIFEST.sha256").read_text(encoding="utf-8").strip()
    expected_hash, rel_path = manifest_line.split("  ", 1)
    actual_hash = sha256_bytes((dest_dir / rel_path).read_bytes())
    if actual_hash != expected_hash:
        errs.append("data/MANIFEST.sha256 mismatch")

    return errs


def run_self_test() -> int:
    traps = [
        ("N01_BAD_SLUG_TRAVERSAL", "../escape", "Valid Paper Title", "11F11", "Gemini 4 Neon", "Paper #16", "math.NT", "math.CO"),
        ("N02_BAD_SLUG_CAPS", "BadSlug", "Valid Paper Title", "11F11", "Gemini 4 Neon", "Paper #16", "math.NT", "math.CO"),
        ("N03_SHORT_TITLE", "demo_paper", "Short", "11F11", "Gemini 4 Neon", "Paper #16", "math.NT", "math.CO"),
        ("N04_BAD_MSC", "demo_paper", "Valid Paper Title", "not-msc", "Gemini 4 Neon", "Paper #16", "math.NT", "math.CO"),
        ("N05_DISALLOWED_MODEL", "demo_paper", "Valid Paper Title", "11F11", "ExternalBot-v1", "Paper #16", "math.NT", "math.CO"),
        ("N09_INVALID_PRIMARY_SUBJECT", "demo_paper", "Valid Paper Title", "11F11", "Gemini 4 Neon", "Paper #16", "cs.AI", "math.CO"),
        ("N10_DUPLICATE_PRIMARY_IN_CROSSLIST", "demo_paper", "Valid Paper Title", "11F11", "Gemini 4 Neon", "Paper #16", "math.NT", "math.NT, math.CO"),
    ]
    for name, sl, ti, msc, mod, pid, prim, clist in traps:
        errs = validate_inputs(sl, ti, msc, mod, pid, prim, clist)
        if not errs:
            print(f"[FAIL] {name}: expected validation error", file=sys.stderr)
            return 1

    with tempfile.TemporaryDirectory(prefix="morpheus_scaffold_test_") as td:
        base = Path(td)
        slug = "demo_gold_paper"
        files = render_workspace_files(
            slug=slug,
            title="Day-One Zero-Unsafe Demo Paper",
            msc="11F11, 68V15",
            model="Gemini 4 Neon",
            paper_id="Paper #23",
            date_str="2026-12-30",
            author="Ashton Wilson",
            primary_subject="math.NT",
            cross_list="math.CO, math.LO",
        )
        d1 = base / "run1"
        d2 = base / "run2"
        xor1, fnv1 = write_workspace(d1, files, force=False)
        xor2, fnv2 = write_workspace(d2, files, force=False)
        if (xor1, fnv1) != (xor2, fnv2):
            print("[FAIL] non-deterministic scaffold output", file=sys.stderr)
            return 1

        # Trap N06: refuse overwrite of non-empty directory without --force
        try:
            write_workspace(d1, files, force=False)
            print("[FAIL] N06_OVERWRITE_GUARD: expected FileExistsError", file=sys.stderr)
            return 1
        except FileExistsError:
            pass

        audit_errs = audit_generated_workspace(d1, slug)
        if audit_errs:
            print(f"[FAIL] scaffold audit: {audit_errs}", file=sys.stderr)
            return 1

        # Trap N07: detect missing APA/PRISMA source in .mph
        d_n07 = base / "n07"
        files_n07 = dict(files)
        files_n07[f"proofs/{slug}.mph"] = files_n07[f"proofs/{slug}.mph"].replace(
            "source page2021 apa ", "-- stripped "
        )
        write_workspace(d_n07, files_n07, force=False)
        if not any("page2021" in e for e in audit_generated_workspace(d_n07, slug)):
            print("[FAIL] N07_MISSING_APA_PRISMA_SOURCE: expected audit error", file=sys.stderr)
            return 1

        # Trap N08: detect software/hosting license bleed inside .tex
        d_n08 = base / "n08"
        files_n08 = dict(files)
        files_n08[f"paper/{slug}.tex"] = files_n08[f"paper/{slug}.tex"].replace(
            "\\end{document}",
            "Released under Apache License 2.0 and Hex 1.0.\n\\end{document}",
        )
        write_workspace(d_n08, files_n08, force=False)
        if not any("license bleed" in e for e in audit_generated_workspace(d_n08, slug)):
            print("[FAIL] N08_LICENSE_BLEED_IN_TEX: expected audit error", file=sys.stderr)
            return 1

        # Trap N11: detect N/A evasion in Morpheus PRISMA AUDIT_INTAKE.md checklist
        d_n11 = base / "n11"
        files_n11 = dict(files)
        files_n11["AUDIT_INTAKE.md"] = files_n11["AUDIT_INTAKE.md"] + "\n| **Item 12** | Effect | N/A | - |\n"
        write_workspace(d_n11, files_n11, force=False)
        if not any("N/A evasion" in e for e in audit_generated_workspace(d_n11, slug)):
            print("[FAIL] N11_PRISMA_NA_EVASION: expected audit error", file=sys.stderr)
            return 1

        # Trap N12: detect clinical-trial framing bleed in manuscript or AUDIT_INTAKE.md
        d_n12 = base / "n12"
        files_n12 = dict(files)
        files_n12[f"paper/{slug}.tex"] = files_n12[f"paper/{slug}.tex"].replace(
            "\\end{document}",
            "We compare placebo and patient blinding across randomized clinical trials.\n\\end{document}",
        )
        write_workspace(d_n12, files_n12, force=False)
        if not any("clinical-trial framing" in e for e in audit_generated_workspace(d_n12, slug)):
            print("[FAIL] N12_CLINICAL_FRAMING_BLEED: expected audit error", file=sys.stderr)
            return 1

        # Trap N13: detect missing FloatBarrier guard in generated .tex
        d_n13 = base / "n13"
        files_n13 = dict(files)
        files_n13[f"paper/{slug}.tex"] = files_n13[f"paper/{slug}.tex"].replace("\\FloatBarrier", "")
        write_workspace(d_n13, files_n13, force=False)
        if not any("FloatBarrier" in e for e in audit_generated_workspace(d_n13, slug)):
            print("[FAIL] N13_MISSING_FLOAT_BARRIER: expected audit error", file=sys.stderr)
            return 1

        # Trap N14: detect missing APA 7th Title Page / Author Note frontmatter
        d_n14 = base / "n14"
        files_n14 = dict(files)
        files_n14[f"paper/{slug}.tex"] = files_n14[f"paper/{slug}.tex"].replace("Author Note", "Notes")
        write_workspace(d_n14, files_n14, force=False)
        if not any("APA 7th Title Page" in e for e in audit_generated_workspace(d_n14, slug)):
            print("[FAIL] N14_MISSING_APA7_TITLE_PAGE: expected audit error", file=sys.stderr)
            return 1

        # Trap N15: detect TL2025 longtable regression (NEG-E59)
        d_n15 = base / "n15"
        files_n15 = dict(files)
        files_n15[f"paper/{slug}.tex"] = files_n15[f"paper/{slug}.tex"].replace(
            "\\begin{document}", "\\usepackage{longtable}\n\\begin{document}"
        )
        write_workspace(d_n15, files_n15, force=False)
        if not any("longtable" in e for e in audit_generated_workspace(d_n15, slug)):
            print("[FAIL] N15_TL2025_LONGTABLE_REJECTED: expected audit error", file=sys.stderr)
            return 1

        # Trap N16: detect nested \includegraphics wrapper inside TikZ starter figure
        d_n16 = base / "n16"
        files_n16 = dict(files)
        files_n16["paper/figures/fig1_prisma_math_flow.tex"] = files_n16[
            "paper/figures/fig1_prisma_math_flow.tex"
        ].replace(r"\end{tikzpicture}", r"\node{\includegraphics{opaque.png}};\end{tikzpicture}")
        write_workspace(d_n16, files_n16, force=False)
        if not any("nested_includegraphics" in e for e in audit_generated_workspace(d_n16, slug)):
            print("[FAIL] N16_NESTED_TIKZ_WRAPPER_REJECTED: expected audit error", file=sys.stderr)
            return 1

        # Trap N17: detect missing Day-1 pure-TikZ starter figure source
        d_n17 = base / "n17"
        files_n17 = {k: v for k, v in files.items() if k != "paper/figures/fig1_prisma_math_flow.tex"}
        write_workspace(d_n17, files_n17, force=False)
        if not any("fig1_prisma_math_flow.tex" in e for e in audit_generated_workspace(d_n17, slug)):
            print("[FAIL] N17_MISSING_STARTER_TIKZ_SOURCE: expected audit error", file=sys.stderr)
            return 1

        # Trap N18: detect AI model strings, process meta-jargon, or duplicate MSC on Page 1 Title Page / Author Note
        d_n18 = base / "n18"
        files_n18 = dict(files)
        files_n18[f"paper/{slug}.tex"] = re.sub(
            r"\\authornote\{[^}]*\}",
            r"\\authornote{This Edition~4 monograph uses PRISMA-Math v1.8 with Gemini 4 Neon assistance.}",
            files_n18[f"paper/{slug}.tex"],
            count=1,
        )
        write_workspace(d_n18, files_n18, force=False)
        n18_errs = audit_generated_workspace(d_n18, slug)
        if not any("gemini" in e and "Author Note" in e for e in n18_errs) or not any("prisma-math" in e for e in n18_errs):
            print(f"[FAIL] N18_TITLEPAGE_META_OR_MODEL_REJECTED: expected model & meta-jargon errors, got {n18_errs}", file=sys.stderr)
            return 1

        # Live end-to-end compile test when pdflatex & bibtex are installed (TikZ -> PDF -> APA 7th PDF).
        live_note = "live pdflatex skipped (not installed)"
        if shutil.which("pdflatex") is not None and shutil.which("bibtex") is not None:
            fig_tex = d1 / "paper/figures/fig1_prisma_math_flow.tex"
            fig_pdf = d1 / "paper/figures/fig1_prisma_math_flow.pdf"
            ok_f, _fb, f_errs = tikz_pipeline.compile_single_tikz(fig_tex, out_pdf=fig_pdf)
            if not ok_f:
                print(f"[FAIL] live scaffold TikZ compile failed: {f_errs}", file=sys.stderr)
                return 1
            paper_dir = d1 / "paper"
            for cmd in (
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{slug}.tex"],
                ["bibtex", slug],
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{slug}.tex"],
                ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", f"{slug}.tex"],
            ):
                proc = subprocess.run(
                    cmd,
                    cwd=str(paper_dir),
                    shell=False,
                    capture_output=True,
                    text=True,
                    check=False,
                    timeout=60,
                )
                if proc.returncode != 0:
                    print(f"[FAIL] live scaffold compile {cmd} failed rc={proc.returncode}", file=sys.stderr)
                    return 1
            log_txt = (paper_dir / f"{slug}.log").read_text(encoding="utf-8", errors="replace")
            bad_log = [
                ln.strip()
                for ln in log_txt.splitlines()
                if any(
                    tok in ln
                    for tok in (
                        "Overfull \\hbox",
                        "Overfull \\vbox",
                        "Float too large",
                        "ignored error:",
                        "Infinite glue shrinkage",
                        "LaTeX Warning:",
                        "Package natbib Warning:",
                    )
                )
            ]
            if bad_log:
                print(f"[FAIL] live scaffold compile log issues: {bad_log[:5]}", file=sys.stderr)
                return 1
            pdf_bytes = (paper_dir / f"{slug}.pdf").read_bytes()
            if not pdf_bytes.startswith(b"%PDF-1.4") or b"/ObjStm" in pdf_bytes or b"/Subtype /Image" in pdf_bytes:
                print("[FAIL] live scaffold PDF failed %PDF-1.4 / 0-ObjStm / pure-vector check", file=sys.stderr)
                return 1
            rast = tikz_pipeline.detect_rasterizer()
            if rast is not None:
                ok_d1, _s1, e_d1 = tikz_pipeline.run_dual_dpi_qa_pdf(
                    paper_dir / f"{slug}.pdf", pages=(1, 2, 3), rasterizer=rast
                )
                ok_d2, _s2, e_d2 = tikz_pipeline.run_dual_dpi_qa_pdf(
                    fig_pdf, pages=(1,), rasterizer=rast
                )
                if not ok_d1 or not ok_d2:
                    print(f"[FAIL] live scaffold 150/300 DPI QA failed: {e_d1 + e_d2}", file=sys.stderr)
                    return 1
                live_note = f"live APA 7th + pure-TikZ pdflatex/bibtex + 150/300 DPI QA OK ({rast})"
            else:
                live_note = "live APA 7th + pure-TikZ pdflatex/bibtex OK (0 warnings, %PDF-1.4)"

    print(
        f"[PASS] new_paper_scaffold self-test: 18/18 traps caught, {len(files)} files verified, "
        f"{live_note}, xor=0x{xor1:016x} fnv=0x{fnv1:016x}"
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Morpheus Day-1 Zero-Unsafe APA 7th Title Page + PRISMA-Math v1.8 + Pure-TikZ Paper Scaffolder")
    ap.add_argument("--self-test", action="store_true", help="Run deterministic self-test & 18 traps (+ live pdflatex when present)")
    ap.add_argument("--slug", default="", help="Snake_case workspace slug (e.g. pc_ix_frontier)")
    ap.add_argument("--title", default="", help="Paper title")
    ap.add_argument("--msc", default="11F11, 68V15", help="MSC 2020 code list")
    ap.add_argument("--primary-subject", default="math.NT", help="Hexagon Primary Subject (math.*)")
    ap.add_argument("--cross-list", default="math.CO, math.LO", help="Comma-separated Hexagon Cross-List subjects (1..=8 math.*)")
    ap.add_argument("--model", default="Gemini 4 Neon", help="Allowlisted active model (Gemini*/Morpheus*)")
    ap.add_argument("--paper-id", default="Paper #22", help="Human-readable paper identifier")
    ap.add_argument("--author", default="Ashton Wilson", help="Human sole author name")
    ap.add_argument("--date", default="2026-12-22", help="ISO date YYYY-MM-DD")
    ap.add_argument("--out-root", default="papers", help="Parent directory for generated workspace")
    ap.add_argument("--force", action="store_true", help="Allow writing into an existing directory")
    args = ap.parse_args()

    if args.self_test:
        return run_self_test()

    errs = validate_inputs(
        args.slug,
        args.title,
        args.msc,
        args.model,
        args.paper_id,
        args.primary_subject,
        args.cross_list,
    )
    if errs:
        for e in errs:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1

    dest = Path(args.out_root) / args.slug
    files = render_workspace_files(
        slug=args.slug,
        title=args.title,
        msc=args.msc,
        model=args.model,
        paper_id=args.paper_id,
        date_str=args.date,
        author=args.author,
        primary_subject=args.primary_subject,
        cross_list=args.cross_list,
    )
    dx, fnv = write_workspace(dest, files, force=args.force)
    audit_errs = audit_generated_workspace(dest, args.slug)
    if audit_errs:
        for e in audit_errs:
            print(f"AUDIT ERROR: {e}", file=sys.stderr)
        return 1
    print(f"[PASS] Scaffolded {len(files)} files in {dest} (xor=0x{dx:016x}, fnv=0x{fnv:016x})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
