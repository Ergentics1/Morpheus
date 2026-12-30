# PRISMA-Math v1.8 (Pilot Lineage: PRISMA-M v1.0/v1.1; v1.2–v1.7) — Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification

**Canonical Standard Identifier (v1.2+):** `PRISMA-Math v1.8` *(superseding internal pilot shorthand `PRISMA-M v1.0`/`v1.1` to eliminate acronym collision with the published `PRISMA-M 2020` Moxibustion extension, Zhang et al., 2020, Chinese Medicine 15:111, PMID 33100229, and aligning with the PRISMA Executive registration proposal; frozen v1.0–v1.7 editions remain unaltered)*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Copyright:** © 2026 Ergentics, LLC. All rights reserved.  
**Publication Date:** December 25, 2026 *(v1.2 & v1.3: December 26, 2026; v1.4 Layer A/B Hygiene & v1.5 Constructive Regression Invariants, Calibrations Metric, and Statistical Rigor: December 27, 2026; v1.6 Dimensional Homogeneity, Scaling Exponents, & Normalization Verification (`RG-6`, 6-Axis $C_{\mathrm{cal}}$): December 28, 2026; v1.7 Purpose-Scoped Rational Contraction & Anti-Over-Correction (§11.1), Non-Driving Optional §10 Annex, Zero-Trust `0-Trust` Formal Proof Assistant & Persistent-Identifier Metadata Contract (`RG-7`, §13 `Z-1`–`Z-6`, `L0`–`L4`): December 29, 2026; v1.8 Source-Backed Vector Provenance, Zero-Clipping Multi-Page Pagination, Errata-Ledger Anti-Contamination (§11.2), Analytic Truncation Boundary-Supremum Cross-Check (`RG-2`), & Special-Function Normalization Parity (`RG-6`): December 29, 2026)*  
**Canonical Archival Pilot DOI:** [`10.5281/zenodo.24727553`](https://doi.org/10.5281/zenodo.24727553)  
**Upstream Foundations Extended:** PRISMA 2020 Statement (Page et al., 2021a, *BMJ*, 372, n71) & Explanation and Elaboration (Page et al., 2021b, *BMJ*, 372, n160); *Publication Manual of the American Psychological Association* (7th ed., American Psychological Association, 2020).

---

## 1. Purpose, Scope, Acronym Disambiguation, and Non-Substitution Boundary

**PRISMA-Math** (*Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification — Morpheus Extension*, piloted internally as `PRISMA-M v1.0`/`v1.1`) is a domain-customized reporting standard extending **PRISMA 2020** (Page et al., 2021a, 2021b) for deductive mathematical monographs, systematic literature syntheses, cross-domain meta-analyses, errata reconciliations, and machine-checked formalization companions.

**Acronym Disambiguation (`PRISMA-Math` vs. Pilot `PRISMA-M`):** Because `PRISMA-M 2020` is already registered and published for Moxibustion (Zhang et al., 2020), all new and elevated editions from `v1.2` onward adopt the non-colliding canonical identifier **`PRISMA-Math`** (paralleling `PRISMA-EcoEvo`) so scholarly records, preprints, and formalization companions do not collide with an existing PRISMA extension. Previously published or frozen manuscripts referencing pilot `PRISMA-M v1.0`/`v1.1` remain preserved verbatim.

Upstream PRISMA 2020 explicitly encourages discipline-specific tailoring for non-intervention reviews whenever modifications are reported transparently (Page et al., 2021b). Copying clinical-trial templates directly into mathematics produces pervasive `"N/A"` placeholders and misapplied medical-trial terminology (`GRADE`, `PROSPERO`, `RoB 2`, `PICOS`, `clinical trial`, `patient`). **PRISMA-Math** (`v1.0`–`v1.8`, preserving full `PRISMA-Math v1.7` lineage) eliminates those failure modes by mapping all **27 numbered items** onto rigorous mathematical, proof-auditing, falsifiable-hypothesis, source-backed graphical-fidelity, zero-clipping pagination, moderation-triage, research-vs-engineering separation (including errata-ledger anti-contamination), purpose-scoped rational-contraction, constructive regression-invariant (`RG-1`–`RG-7`), dimensional-homogeneity, statistical-calibration, and zero-trust (`0-trust`) formal proof assistant requirements while keeping external formalization registries (e.g., Palomar Registry, `Prove2.me`, Mathlib, Tau Ceti) strictly optional, non-driving, platform-neutral, and cited only when actually used.

**Tool-Agnostic Specification Boundary:** This document defines the **pure scholarly reporting standard** independently of any particular repository layout, programming language, build system, or software pipeline. Repository-specific automation profiles belong exclusively in external Layer B implementation guides.

**Non-Substitution Boundary:** `PRISMA-Math` (pilot `PRISMA-M v1.0`) **extends** — and never replaces or supersedes — PRISMA 2020 (Page et al., 2021a, 2021b). Every manuscript adopting `PRISMA-Math` or `PRISMA-M` MUST cite both upstream PRISMA 2020 and `wilson2026prismam` per Section 6 below.

---

## 2. Core Architectural Pillars of PRISMA-Math (v1.0–v1.8)

Every `PRISMA-Math`-compliant monograph and companion review dossier enforces six orthogonal scholarly requirements:

1. **Four-Stage Monotonic Evidence & Literature Flow:** Monotonic counts `Identified >= Screened >= Eligible >= Included`, where `Included` equals the exact primary bibliography entry count (`100%` cited in the text, `0` uncited entries, `0` unverified publisher venues or author spellings).
2. **Zero `"N/A"` & Zero Clinical Framing Bleed:** Every one of the 27 items carries an affirmative mathematical reporting obligation; `"N/A"`, `"not applicable"`, `"PROSPERO"`, `"GRADE"`, `"RoB 2"`, `"PICOS"`, `"clinical trial"`, and `"patient"` are prohibited inside active `PRISMA-Math` checklists and prose.
3. **Governing-Equation First-Principles Derivation Matrix:** Every headline quantitative law, threshold, sign, prefactor, or combinatorial bound MUST be re-derived directly from its governing differential, variational, operator, or structural graph equation rather than copied from cached outputs or pre-reduced expressions.
4. **Falsifiable Hypothesis–Experiment Protocol (`H_i`):** Open structural barriers MUST be attacked via explicit, falsifiable hypotheses (`H_1..H_k`) paired with independent exact or computational experiments, falsifying negative controls, and explicit disposition labels (`CONFIRMED`, `PARTIALLY COLLAPSED / SHARPENED`, `REFUTED WITH EXPLICIT WITNESS`, or `REDUCED OPEN FRONTIER`). Every refutation or erratum is preserved permanently in the companion errata record and never silently deleted.
5. **Source-Backed End-to-End Pure-Vector Graphical Fidelity, APA 7th Professional Title Page & Frontmatter, Zero-Clipping Pagination, & 300 DPI QA Standard (`v1.8`):**
   - All manuscript figures MUST be standalone pure-vector PDF (`%PDF-1.4`) graphics with embedded fonts (`0` rasterized charts, `0` unembedded host font fallbacks, `0` bitmap fonts, and `0` unauthorized external hyperlink egress). From **`PRISMA-Math v1.8`** onward, every active manuscript figure PDF MUST be compiled **end-to-end** from a paired reproducible standalone pure-vector source file (e.g., TikZ/PGFPlots `.tex`) drawing directly in vector primitives with typography uniform with the manuscript — forbidding both opaque binary-only exported PDFs and nested graphic wrappers inside figure sources (strictly non-retroactive on frozen pre-`v1.8` editions).
   - **APA 7th Professional Title Page & Frontmatter (APA 7th §§2.3–2.12, 2.18, 2.27; non-retroactive on frozen prior editions):** New and newly elevated monographs SHOULD adopt a dedicated three-part APA 7th frontmatter layout: **(a) Page 1 Dedicated Title Page** with a bold, centered, **Title Case** title (never all caps), centered Title Case author byline directly above institutional affiliation and date, and a timeless, non-redundant lower-half bold centered **`Author Note`** (stable across editions and moderation revisions just like the monograph title itself, avoiding redundant repetition of the byline directly above) pairing persistent author identity (ORCID) with one concise, lexically anchored sentence stating the enduring mathematical scope of the work, followed by brief independent-research, no-competing-interests, correspondence, and copyright-retention disclosures — strictly prohibiting duplicate MSC repetition on Page 1, AI model strings, edition/version numbers, moderation or review-round churn, transient status phrases, formatting-standard or workflow meta-jargon, hardcoded software/hosting licenses, and repository URLs (AI-assistance and methodological disclosures belong exclusively in end-matter Acknowledgments and external provenance logs); **(b) Page 2 Dedicated Abstract Page** with a bold centered **`Abstract`** heading, unindented self-contained abstract (`<= 250` words, zero custom preamble macros), and `0.5in`-indented italicized *`Keywords:`* (`<= 10` entries) followed once by italicized *`2020 Mathematics Subject Classification:`*; **(c) Page 3 Body Start** repeating the full bold centered title above APA Level 1–3 headings (Level 1 centered bold Title Case; Level 2 flush-left bold Title Case block; Level 3 flush-left bold italic Title Case block); and **(d) Uniform Running Header** placing the uppercase short running head (`<= 50` characters, without a `"Running head:"` prefix) flush top-left and the Arabic page number flush top-right on **every page including Page 1**.
   - Every figure and table MUST use clean APA 7th scholarly formatting (bold label and italic Title Case title above the table or figure, horizontal rules only with zero vertical tabular rules, flush-left italicized `*Note.*` below, and strict float barriers preventing tables or figures from intruding into Acknowledgments or References). Multi-page errata, formal-scope, or compliance tables exceeding one page MUST be cleanly partitioned across paginated single-page table parts with repeated column headers and cross-referenced captions (avoiding `longtable`, whose `\vss` split-box glue emits `ignored error: Infinite glue shrinkage found in box being split` under LaTeX2e `2025-11-01` / TeX Live 2025) so zero rows clip off page bottoms (`0` `Float too large for page` warnings) and builds remain clean across TeX Live 2023–2026; theorem environments immediately introducing enumerated lists MUST break cleanly (`\leavevmode`) so zero lines overflow the right margin.
   - Every compiled figure and manuscript page (including dedicated Title Page, Abstract Page, and Body Start) MUST undergo dual-tier visual and structural rasterization QA at **both `150 DPI`** (rapid layout, margin-clearance, and blank/solid-fault screening) **and `300 DPI`** (print-grade typography crispness, `2x` scaling parity, zero edge-clipping overflow, exact legend parity, and `150`-vs-`300 DPI` ink-density consistency) alongside `0` LaTeX/BibTeX warnings and `0` overfull or underfull boxes. Any standalone non-manuscript companion PNG graphic MUST be lossless, pass full chunk `CRC-32` and structural `IHDR`/`IDAT`/`IEND` validation, carry zero embedded text/EXIF metadata leaks, and declare physical print resolution `>= 300 DPI` (`pHYs >= 11,811` pixels/meter, `unit = 1`).
6. **Lexical Consistency, Research-vs-Engineering Separation, & Explicit Verification-Scope Disclosure:**
   - Enforce exact canonical spelling of primary scholarly standards and proof systems (`PRISMA-Math`, pilot `PRISMA-M`, `PRISMA 2020`, `APA 7th`, `Lean 4`, `Mathlib4`, and optional external registry names strictly when used and documented in companion audit records).
   - Separate **Layer A** (pure mathematical research manuscripts — including their errata ledgers per §11.2 — reporting literal logical axioms such as `propext`, `Quot.sound`, `Classical.choice`, zero `sorry`, and explicit `V1`/`V2`/`V3` scope tiers in clean mathematical prose) from **Layer B** (software-engineering verification logs, sandbox/container configurations, build flags, hash digests, and repository automation, which reside strictly in external companion records per Section 11).

---

## 3. The 27-Item PRISMA-Math Checklist (Mathematical & Formal-Verification Standard)

| Item | Section | Upstream PRISMA 2020 Element | PRISMA-Math Mathematical & Formal-Verification Requirement |
| :--- | :--- | :--- | :--- |
| **M1** | Title | Identify report as systematic review | Concise scholarly title (`<= 16` words, `<= 120` chars) accurately reflecting proved scope; no overclaimed conjectures or internal series tags. |
| **M2** | Abstract | Structured 12-item summary | Self-contained abstract (`<= 250` words, MathJax-clean, `0` custom macros) stating exact `Identified -> Included` counts, proved theorems, refutations, and formal/computational scope consistent with the body. |
| **M3** | Introduction | Rationale in existing knowledge | Historical lineage across mathematical eras paired with clear conceptual intuition lenses explaining *why* the governing structures couple. |
| **M4** | Introduction | Explicit objectives / questions | Numbered mathematical research questions (`RQ_1..RQ_m`) and explicit falsifiable hypotheses (`H_1..H_k`) targeting named structural barriers. |
| **M5** | Methods | Eligibility criteria & grouping | Exact mathematical object class (e.g., finite simple undirected graphs, compact manifolds, differential regimes), inclusion/exclusion boundaries, and structural grouping. |
| **M6** | Methods | Information sources & dates | Archival primary publisher indices, preprint servers, upstream formalization developments, and verified search cutoff date. |
| **M7** | Methods | Search strategy | Explicit symbolic/Boolean query terms, subject classifications (MSC 2020, `math.*`), and primary-source verification protocol. |
| **M8** | Methods | Selection process | Monotonic 4-stage deduplication, eligibility audit, and primary-source title/author/venue verification (eliminating bibliographic conflations). |
| **M9** | Methods | Data / theorem extraction | Extraction of exact quantifier domains, governing equations, sharpness families, and errata checkpoints (`ERR-*`). |
| **M10** | Methods | Extracted outcomes / variables | Exact algebraic margins, integer lattice counts, dimensionless ratios, error brackets, or combinatorial invariants extracted per source. |
| **M11** | Methods | Risk of bias / proof-defect audit | Structured proof-failure taxonomy (e.g., reflection-axis conflation, sign/slack inversion, unverified connectivity escalation, vacuous hypothesis, missing edge-case splice). |
| **M12** | Methods | Effect measures / synthesis metrics | Exact deductive margins (integer deficits, interval enclosures, random-effects estimators where quantitative meta-analysis applies, or exact combinatorial invariants). |
| **M13** | Methods | Synthesis & verification methods | Independent deductive derivation, exact computational cross-verification across independent implementations, machine-checked proof architecture, and falsifying negative controls (keeping software-engineering internals in Layer B companion records). |
| **M14** | Methods | Reporting-bias & attribution audit | Audit of primary-source attribution, prior-art separation (known foundations vs. new closed-form extensions), and immutable edition lineage. |
| **M15** | Methods | Certainty of evidence stratification | Explicit deductive certainty tiers (*Unconditionally Proved*, *Sharp Boundary Witnessed*, *Refuted with Explicit Witness*, *Reduced Open Frontier*) paired with `V1`/`V2`/`V3` formal-scope stratification. |
| **M16** | Results | Study selection flow | Monotonic `Identified -> Screened -> Eligible -> Included` counts synchronized 1-to-1 across abstract, flow diagram, bibliography, and companion review dossier. |
| **M17** | Results | Study characteristics | Structured corpus synthesis mapping every included primary source across historical era, mathematical pillar, and governing parameter. |
| **M18** | Results | Proof-defect & errata table | Transparent errata ledger (`ERR-*`) and claim-by-claim disposition (`VERIFIED`, `NARROWED`, `CORRECTED`, `REFUTED`, `OPEN`) without silent overwrites. |
| **M19** | Results | Individual theorem / experiment results | Complete self-contained proofs, explicit worked examples, exact witness constructions, and visually inspected pure-vector PDF figures and tables. |
| **M20** | Results | Cross-domain synthesis & hypotheses | Unified cross-domain synthesis and full results of all falsifiable hypotheses (`H_1..H_k`), reporting confirmations, partial collapses, and refutations symmetrically. |
| **M21** | Results | Attribution & primary-source parity | Verification of `0` unresolved citations, `0` uncited bibliography keys, `0` author/venue errata, and accurate prior-art credit. |
| **M22** | Results | Certainty & verification summary | Summary table pairing every theorem or hypothesis block with its certainty tier, `V1`/`V2`/`V3` formal-proof scope, exact computational bounds/controls, and literal logical axiom footprint (keeping build internals and digests in Layer B companion records). |
| **M23** | Discussion | Interpretation, proved limits, & next targets | Exact proved structural limitations (Item 23b), deductive process boundaries (Item 23c), and concrete next open-frontier targets (Item 23d). |
| **M24** | Other Info | Lineage, protocol, & edition amendments | Prior formalization lineage (if any), embedded deductive protocol, lossless edition progression, §8 moderation triage, §9 cross-session audits, optional §10 external registry status, and §13 zero-trust verification lattice (`L0`–`L4`). |
| **M25** | Other Info | Support & funding | Explicit funding and sponsorship declaration. |
| **M26** | Other Info | Competing interests | Explicit financial/non-financial competing-interest and AI-assistance provenance disclosure. |
| **M27** | Other Info | Reproducible artifacts & archival | Self-contained printed mathematics (`0` repository URLs, `0` hardcoded software/hosting license strings, and `0` software-engineering/DevOps jargon inside manuscript prose per §11), verified archival source bundles, persistent DOI, and external Layer B companion records. |

---

## 4. Companion Dossier & Reproducibility Record *(Layer B Separation Principle)*

To keep research manuscripts self-contained and uncluttered while preserving full auditability, every `PRISMA-Math` monograph is paired with an **external Layer B companion dossier** maintained outside the printed article. The companion dossier records:

1. Exact four-stage screening counts (`Identified >= Screened >= Eligible >= Included`) synchronized 1-to-1 with the monograph bibliography;
2. The complete 27-item mathematical checklist (`M1`–`M27`), Governing-Equation Derivation Matrix, and Hypothesis–Experiment disposition table (`H_1..H_k`);
3. Complete errata and negative-result logs (`ERR-*`), external moderation triage records (§8), and cross-session audit findings (§9);
4. Full machine-checked formalization inventories, literal axiom outputs, independent checker receipts, zero-trust lattice (`L0`–`L4`) and persistent-identifier metadata cross-locks (§13), and optional external registry metadata (§10).

Implementations and repositories adopting `PRISMA-Math` may enforce these dossier invariants mechanically through their own external engineering rulesets without embedding tool-specific names, paths, or gate codes into the scholarly manuscript or into this specification.

---

## 5. Versioning & Immutable Edition Policy

- `PRISMA-Math` uses semantic versioning (`v1.0`/`v1.1` pilot as `PRISMA-M`, `v1.2`, `v1.3`, `v1.4`, `v1.5`, `v1.6`, `v1.7`, `v1.8`, `v2.0`).
- Prior published papers using earlier conventions, pilot `PRISMA-M v1.0`/`v1.1`, `v1.2`–`v1.7`, or pre-PRISMA frozen baselines remain permanently preserved and are never retroactively altered to force compliance.
- Substantive updates to existing manuscripts adopt the latest `PRISMA-Math` version cleanly as new, elevated editions referencing their preserved predecessor.

---

## 6. Terms of Use & Mandatory Citation Style (`PRISMA-Math`, Pilot `PRISMA-M v1.0`)

Modeled on the attribution and open-reuse principles of the PRISMA 2020 Statement (Page et al., 2021a), **PRISMA-Math** (piloted as `PRISMA-M v1.0`) is made openly available for academic, educational, research, and formal-verification use subject to the following **Terms of Use**:

1. **Permitted Use & Tailoring:** Researchers, authors, reviewers, and verification workflows may freely apply, reproduce, and adapt the `PRISMA-Math` 27-item checklist, 4-stage mathematical evidence flow diagram, Governing-Equation Derivation Matrix, Hypothesis–Experiment Falsification Protocol, External Moderation Triage schema (§8), Source-Integrity & Claims Audit Contract (§9), Optional Formalization Registry Protocol (§10), Research-vs-Engineering Hygiene, Rational-Contraction, & Errata-Ledger Anti-Contamination boundary (§11), Constructive Regression Invariants, Calibrations Metric, & Dimensional Verification Standard (§12), and Zero-Trust (`0-Trust`) Formal Proof Assistant & Persistent-Identifier Metadata Contract (§13) in preprints, journal articles, theses, formalization audits, and technical reports.
2. **Mandatory Dual Citation (Required Condition of Use):** Any work that applies, adapts, or reports compliance with `PRISMA-Math` (or pilot `PRISMA-M v1.0`/`v1.1`) **MUST** cite **both**:
   - **Upstream PRISMA 2020 Statement:** Page, M. J., et al. (2021). The PRISMA 2020 statement: An updated guideline for reporting systematic reviews. *BMJ*, *372*, n71. `https://doi.org/10.1136/bmj.n71` (BibTeX key: `page2021`; optionally paired with `page2021ee`, *BMJ*, *372*, n160); **and**
   - **PRISMA-Math Morpheus Extension:** Wilson, A. (2026). *PRISMA-Math: Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification (Morpheus Extension; pilot PRISMA-M v1.0)*. Ergentics, LLC. `https://doi.org/10.5281/zenodo.24727553` (BibTeX key: `wilson2026prismam`).
   - Where APA 7th edition manuscript formatting is also used, cite American Psychological Association (2020), `https://doi.org/10.1037/0000165-000` (BibTeX key: `apa2020`).
3. **Version & Modification Transparency:** Users must state the exact standard version (`PRISMA-Math v1.8`, or earlier exact version applied) and disclose any discipline-specific additions or omissions transparently without substituting `"N/A"` placeholders.
4. **No Implied Endorsement or Conflation:** Using `PRISMA-Math` does not constitute endorsement by the PRISMA Group, the American Psychological Association, the Palomar Registry, `Prove2.me`, the Mathlib community, or Ergentics, LLC, and must not be represented as a clinical-trial registration or an external formalization-registry acceptance certificate.
5. **Preservation of Rights Notice:** Redistributions of this specification document must retain the author attribution (`Ashton Wilson, Ergentics, LLC`), version tag (`PRISMA-Math v1.8`), and copyright notice (`© 2026 Ergentics, LLC. All rights reserved.`).

### Canonical Copy-Paste Citations

**In-Text Citation (APA 7th):**
- Parenthetical: `(Page et al., 2021; Wilson, 2026)`
- Narrative: `Following PRISMA 2020 (Page et al., 2021) and its mathematical formal-verification extension PRISMA-Math (Wilson, 2026)...`

**APA 7th Reference List Entry:**
> Wilson, A. (2026). *PRISMA-Math: Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification (Morpheus Extension; pilot PRISMA-M v1.0)*. Ergentics, LLC. https://doi.org/10.5281/zenodo.24727553

**Canonical BibTeX Entry (`wilson2026prismam`):**
```bibtex
@misc{wilson2026prismam,
  author       = {Wilson, Ashton},
  title        = {{PRISMA-Math}: Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification ({Morpheus} Extension; pilot {PRISMA-M} v1.0)},
  howpublished = {Ergentics, LLC},
  year         = {2026},
  doi          = {10.5281/zenodo.24727553}
}
```

---

## 7. Canonical Governing-Equation-Anchored Acknowledgments, Protocol, and Disclosure Template *(Layer A — Clean Scholarly Prose)*

To maintain consistent, auditable scholarly disclosures across all `PRISMA-Math` monographs (aligning narrative disclosures with the same mathematical consistency that governs every theorem, proof, and equation), manuscripts adopting `PRISMA-Math` SHOULD close their main text immediately before References (separated by a float barrier) with an unnumbered top-level `\section*{Acknowledgments, Protocol, and Disclosure}` (American English) containing four explicit, jargon-free elements:

1. **Authorship, Rights, and Equation-Governed Validity:** State sole human authorship (`Ashton Wilson (Ergentics, LLC)` or applicable human authors), rights notice, and the epistemic standard that every mathematical claim, erratum, refutation, and scope boundary in the manuscript is governed strictly by its explicit governing equations, deductive proofs, counterexample constructions, and machine-checked formal certificates — never by informal prose assertions or external authority.
2. **Transparent Formal-Verification and AI-Assistance Accounting:** State in clean mathematical prose which formal proof assistants or mathematical libraries were used (e.g., Lean 4 and Mathlib4), their literal logical axiom footprint (`propext`, `Quot.sound`, and `Classical.choice` where classical logic is used, with zero unproven gaps), the explicit `V1`/`V2`/`V3` deductive scope tier of each mechanized claim, independent exact computational cross-checks, and explicit attribution of AI assistance operating under sole human mathematical direction and independent proof verification. **Do NOT** embed software-engineering, DevOps, sandbox, hash, pull-request, or raw code-syntax jargon inside manuscript prose; record technical verification logs exclusively in the external Layer B companion dossier.
3. **Mandatory Standards & Dual-Citation Compliance:** Cite upstream PRISMA 2020 (both *BMJ* 372:n71 `page2021` and *BMJ* 372:n160 `page2021ee`), `PRISMA-Math` (`wilson2026prismam`), and the APA 7th edition manual (`apa2020`), while stating any optional external formalization-registry status accurately without conflation.
4. **Funding, Competing Interests, and Self-Contained Archival Boundary (`M25`–`M27`):** Declare funding support, financial or non-financial competing interests, and self-contained presentation (`0` repository URLs, `0` software or hosting license strings, and `0` engineering/tooling jargon inside manuscript prose).

---

## 8. External Moderation, Referee Triage, Verification-Scope Stratification, & Quality Assessment (`PRISMA-M v1.1`, Optional — Parallel to Optional Formalization)

Modeled strictly in parallel to optional external formalization fields (evidence-gated and never blindly adopted), `PRISMA-M v1.1` introduces a first-class **External Moderation Triage & Quality Assessment** protocol inside the Layer B companion dossier whenever a preprint receives external moderation or peer-review feedback (and left explicitly as `submitted / awaiting review` otherwise).

### 8.1 Adversarial Intake Boundary (No Blind Acceptance, No Defensiveness)

Every external moderation note, referee letter, or third-party critique MUST be treated as **unverified external input**. Authors MUST **neither** blindly accept external moderation demands (which can introduce unverified citations, weaken preserved baselines, or substitute irreducible prose assertions for proofs) **nor** defensively dismiss legitimate mathematical catches. Every claim `MC-1..MC-k` in a moderation note MUST be decomposed atomically and audited from first principles against governing equations, counterexample search, exact computations, and live primary publisher indices.

### 8.2 Six-Verdict Auditable Triage Schema

Every decomposed external moderation item `MC-i` MUST receive exactly one explicit verdict before any manuscript edit is performed:

| Verdict Tag | Definition & Mandatory Action |
| :--- | :--- |
| `CONFIRMED_REAL_DEFECT` | Independent proof, counterexample witness, or live calculation confirms the defect in the manuscript or formal companion. **Action:** Repair or withdraw the claim cleanly, log a permanent erratum entry, and publish an elevated new edition preserving prior baselines. |
| `PARTIAL_SCOPE_GAP` | The core theorem holds under an omitted explicit hypothesis or narrowed parameter domain, or holds in one branch while failing in another. **Action:** State the exact missing hypothesis or branch dichotomy explicitly and exhibit the sharp boundary witness where it fails. |
| `UNPROVED_PROSE_ASSERTION` | External note raises an assertion without mathematical proof, counterexample, or specific theorem pointer, and independent verification shows the manuscript claim holds. **Action:** Retain the proved claim unchanged and record the independent verification witness in the companion dossier. |
| `REFUTED_MODERATOR_CLAIM` | External note asserts a mathematical falsehood or misreads a proved equation, directly refuted by a formal proof or explicit witness. **Action:** Retain the proved claim unchanged and document the explicit counter-proof in the companion dossier. |
| `CITATION_VERIFIED` | Suggested prior-art reference is independently verified against live primary publisher or arXiv metadata and genuinely overlaps or contextualizes the manuscript. **Action:** Cite accurately with verified metadata and separate prior art from new contributions clearly. |
| `CITATION_UNVERIFIED_OR_FABRICATED` | Suggested reference cannot be verified against primary indices, carries fabricated identifiers, or is mathematically unrelated. **Action:** Reject insertion into the bibliography and log the verification trace in the companion dossier. |

### 8.3 Symmetric Moderation Quality Metrics (`MQ-1`–`MQ-4`)

To assess review quality objectively across rounds and expose blind spots in both external review processes and internal checklists, every moderation round recorded in the companion dossier scores four axes (`0`–`2` per axis, `0`–`8` composite):

- **`MQ-1` (Specificity):** `0` = vague global complaint; `1` = names theorem or section numbers; `2` = pinpoints exact equations, parameter values, or table entries.
- **`MQ-2` (Proof / Counterexample Witness Presence):** `0` = prose assertion only with zero mathematical witness; `1` = identifies the logical gap mechanism; `2` = supplies an explicit counterexample, closed-form contradiction, or formal derivation.
- **`MQ-3` (Citation Verifiability & Relevance):** `0` = unverified/fabricated or irrelevant reference; `1` = real reference with loose topical overlap; `2` = live-verified primary source with direct theorem-level overlap.
- **`MQ-4` (Scope & Attribution Accuracy):** `0` = conflates external deposit forms/licenses or misstates author claims; `1` = accurate on manuscript claims with minor scope ambiguity; `2` = completely accurate separation of manuscript theorems, verification summary, and deposit metadata.

### 8.4 Mandatory Verification-Scope Stratification Tiers (`V1` / `V2` / `V3`) & Table-to-Computation Parity

Every formal-verification ledger MUST stratify each machine-checked theorem into its literal deductive abstraction tier and NEVER misrepresent a lower tier as a full domain-level theorem proof:

- **`V1` (`Domain / Graph / Operator Level`):** Proved directly over canonical mathematical structures (e.g., finite simple graphs, cycle walks, Fréchet derivatives, dual annihilator submodules, matrix determinants) without passing the theorem's conclusion or an unproved paper-specific inequality as a hypothesis.
- **`V2` (`Combinatorial-Sequence / Structural Model Level`):** Proved universally over an explicit structural abstraction (e.g., arbitrary cyclic attachment sequences, telescoping potentials, or cut-constrained degree profiles) with the domain-to-model reduction stated explicitly in the manuscript proof.
- **`V3` (`Algebraic / Arithmetic Reduction Level`):** Proves closed-form identities, equivalence rewritings, lattice-point enumerations, or algebraic consequences over $\mathbb{N}$ / $\mathbb{Z}$ / $\mathbb{R}$. **Hard Rule:** Passing an unproved domain inequality as a hypothesis to derive a contradiction via linear arithmetic is forbidden; every `V3` theorem MUST be labeled explicitly as an algebraic/arithmetic reduction rather than a domain-level discharge.
- **Zero-Drift Table Parity:** Every integer cascade, lattice count, or experiment table in the manuscript MUST match exact independent computation with `0` manual transcription discrepancies.

---

## 9. Source-to-PDF Provenance, TeX/arXiv Source Safety, & Abstract-vs-Body Claims Audit (`PRISMA-Math v1.2`)

Because TeX is Turing-complete and preprints circulate across multiple typesetting engines (`pdfLaTeX`, arXiv AutoTeX, and secondary mirrors), **`PRISMA-Math v1.2`** codifies four archival source-integrity requirements audited in Layer B before release:

1. **TeX, BibTeX, `.bbl`, & Archival Bundle Safety:**
   - Manuscript sources, figure sources, bibliographies, compiled `.bbl` files, and submission archives MUST contain **zero** shell-execution, host file-I/O, obfuscation, or macro-bomb primitives (including `\write18`, `\immediate\write`, unguarded Lua execution, `\openin`/`\openout`/`\read`, `\catcode` obfuscation, `\csname`/`\endcsname` dynamic command synthesis, hex-escaped control sequences, unsafe relative/pipe `\input`, recursive `\def` loops, or raw TeX definitions hidden inside bibliography fields).
2. **Source-to-PDF Equivalence & arXiv `.bbl` Contract (Zero "Dual-Truth" Packaging):**
   - Never pair a PDF rendered from one source system with an uncompiled or condensed `.tex` stub from another inside the same submission bundle. The published PDF MUST compile directly from the accompanying canonical `.tex` source with exact page-count and theorem parity.
   - Archival arXiv bundles calling `\bibliography{...}` MUST include the precompiled `.bbl` (since arXiv AutoTeX runs `pdflatex` without `bibtex`) and compile cleanly without shell escape (`0` undefined citations, `0` warnings); platforms compiling BibTeX directly receive `.bib` without stale `.bbl` files.
   - Every figure environment MUST preserve a non-empty descriptive caption.
3. **Abstract-vs-Body Mathematical Claims & Witness Audit:**
   - Every quantitative four-stage screening flow (`Identified -> Screened -> Eligible -> Included`) in the abstract MUST be monotonic and match the bibliography entry count identically.
   - Every theorem range or formal-scope summary (`Theorems 1--N`, `V1/V2/V3` counts) in the abstract MUST match the exact theorem count and verification table in the body, preventing overclaimed scope or `V3` proxies presented as `V1` structural proofs.
   - Every concrete witness or counterexample named in prose MUST be verified independently from first principles — never copied unverified from prose drafts.
4. **Zero-Trust Cross-Session External Bundle Audit:**
   - Any bundle, patch, or manuscript draft produced by an external contributor or a separate AI session MUST undergo independent first-principles verification: recompute every reported table, count, witness, and inequality from scratch, preserve verified catches as explicit errata, and refute false or unproved claims with explicit witnesses.

---

## 10. Optional External Formalization Registry & Upstream Library Protocol (`PRISMA-Math v1.3`, Strictly Optional Non-Driving Annex)

> **Non-Driving Optionality Boundary:** This entire section is a **strictly optional, non-driving annex**. External formalization registration (**Palomar Registry**, **`Prove2.me`**, **Mathlib**, **Tau Ceti**, or optional preprint formalization fields) is never required for `PRISMA-Math` compliance and never alters core Sections 1–9 or 11–13. Authors choosing to target an external registry or upstream mathematical library apply the following scholarly readiness criteria in Layer B without burdening Layer A manuscripts with registry-specific staging terminology:

### 10.1–10.5 Optional Registry Submission Readiness (e.g., `PalomarPolicy`)

1. **Immutable Commit & Repository-Root License Parity (`project.license` vs. `LICENSE`):**
   - Pin an exact pushed `40`-character commit SHA inside a clean source tree (`0` submodules, `0` LFS pointers, `0` symlinks, `0` committed build binaries).
   - Where a registry requires single-license root alignment (such as `PalomarPolicy`), ensure `project.license` matches the repository-root `LICENSE` file literally while disclosing any per-file licensing transparently in companion documentation.
2. **Schema-Valid Metadata (`sources[].type`, `related_formalizations`, `review.status`) & Zero-Overclaim Alignment:**
   - Use only valid enumerated `sources[].type` categories (`paper`, `book`, `web discussion`, `folklore`, `original-proof`, `other`; avoiding non-schema values such as `"preprint"`).
   - List human authors and maintainers only; record AI-assisted tooling exclusively in dedicated automation metadata.
   - Separate prior or independent formal developments under `related_formalizations` rather than conflating them with mathematical literature sources.
   - Set pre-submission `review.status` strictly (`self-assessed`, `author-verified`, or `unchecked`) and align every statement strictly as completely `proved` versus model-bridged `partial` (`V2`/`V3` or step-level formalization) matching the companion dossier 1-to-1.
3. **Minimal, Self-Documenting Formal Statement Surface & Dependency Pinning:**
   - Document every helper definition and target theorem with a concise mathematical docstring, keep imports minimal (avoiding catch-all tactic imports in statement interfaces), and pin exact toolchain and library dependency revisions consistently across build configuration and lockfiles.
4. **Independent Kernel Replay & Anti-Vacuity Verification:**
   - Confirm zero `sorry`, zero trusted-evaluation shortcuts, literal logical axiom footprints (`<= {propext, Classical.choice, Quot.sound}`), non-vacuous hypotheses (no unused or contradictory premises), and independent kernel verification where supported by the target host.
5. **Two-Phase Optional Registration (`Phase 1` vs. `Phase 2`):**
   - **Phase 1 (Staged / Pre-Registration or Withdrawn):** Leave external registry identifiers unset (`null`) and preprint formalization-host fields empty while a submission is pending, unstaged, or voluntarily withdrawn; document any withdrawal or platform transition explicitly in the companion dossier without altering frozen manuscripts.
   - **Phase 2 (Post-Acceptance Lock):** Triage any external review findings under Section 8; ONLY **after** an external registry assigns a permanent identifier or merges an upstream library PR, record that permanent identifier in the companion dossier and optional preprint metadata.

### 10.6 Optional Upstream Mathematical Library Readiness (e.g., Mathlib4)

When a research monograph yields general-purpose mathematical definitions or lemmas of broad interest beyond a single paper (such as polymorphic graph transformations or dual graph operations), authors may optionally factor those results into standalone upstream-ready library modules governed by nine clean-room library criteria:

1. **Polymorphic Generality:** State definitions and theorems over general mathematical structures (e.g., arbitrary vertex types without unnecessary finiteness or decidability hypotheses on the core definition) rather than paper-specific concrete sizes.
2. **Zero Manuscript Coupling:** Omit paper-specific theorem numbering, edition labels, errata tags, and repository-internal terminology from module names, identifiers, and docstrings.
3. **Minimal Import Cone & Style Fidelity:** Import only the exact upstream modules required (zero catch-all tactic imports), observe upstream naming, visibility, and line-width conventions, and prove canonical API lemmas (functoriality, duality, isomorphisms, invariants) alongside main theorems.
4. **Direct Delegation (Zero Duplication):** Refactor the paper's specialized formalization to import and delegate directly to the general library modules rather than maintaining duplicated proof scripts.
5. **Unbundled Upstream Contribution:** Keep pure mathematical library modules cleanly separated from software-engineering, build-automation, or manuscript-formatting changes so upstream library maintainers can review pure mathematics on its own merits.
6. **Upstream Precedent & Duality Audit:** Before proposing a new library module, inspect the target library's current mainline for existing dual constructions or generalizations (such as disjoint graph sum dual to graph join) so new results compose through canonical duality rather than duplicating long standalone proofs.
7. **Atomic Type-Signature Hygiene (Library Modules Only):** Strip unused decidability or finiteness typeclass arguments and dead paper-context hypotheses from exported library signatures, and split compound conjunction conclusions into atomic reusable lemmas. *(This criterion applies exclusively to optional general-purpose library modules and never restricts paper-level bundled summary theorems whose multi-part statements trace a monograph's numbered theorems 1-to-1.)*
8. **Reviewable Granularity & Primary Bibliography Traceability:** Partition large upstream library developments into small, independently reviewable units and trace classical definitions or theorems to primary literature entries in the target library's bibliography whenever that library requires citation linkage.
9. **Host-Specific Governance & Human Ownership (Cite-As-Used):** When voluntarily contributing to a community-curated mathematical library that enforces explicit AI-assistance disclosure, human-authored correspondence, or design-ownership policies, adhere strictly to that host's stated disclosure and review rules while observing Two-Phase registration (link the upstream library host in optional preprint metadata only after upstream acceptance/merge).

**Containment & Non-Propagation Boundary:** Section 10.6 is **strictly opt-in and host-conditional**. None of criteria 1–9 alter core `PRISMA-Math` Sections 1–9, mandatory verification tiers (`V1`–`V3`), frozen published editions, standalone self-contained paper formalizations, or existing local verification frameworks; external library conventions apply exclusively to modules voluntarily prepared for submission to that upstream host.

---

## 11. Research-vs-Engineering Hygiene & Zero Tooling-Jargon Bundling (`PRISMA-Math v1.4`)

A recurring failure mode in AI-assisted formal-mathematics publishing is **architecture-to-research bleed**: bundling software-engineering, DevOps, build-harness, or verification-pipeline terminology into pure mathematical research manuscripts, standalone figures, or scholarly methodology standards. **`PRISMA-Math v1.4`** establishes a strict two-layer architectural boundary:

| Layer | Scope & Artifacts | Allowed Content | Strictly Forbidden Content |
| :--- | :--- | :--- | :--- |
| **Layer A — Pure Mathematical Research & Scholarly Standard** | Research monographs (`.tex`, standalone pure-vector figures, compiled `.pdf`), `PRISMA-Math` specification (`PRISMA-M.md`), and upstream mathematical library modules | Definitions, governing equations, theorems, self-contained proofs, explicit counterexamples, exact numerical/combinatorial tables, pure-vector mathematical figures, explicit `V1`/`V2`/`V3` scope stratification, literal logical axioms (`propext`, `Quot.sound`, `Classical.choice`, zero `sorry`), and verified primary academic references | Multi-plane harness labels, container/sandbox flags or tool names, cryptographic hash or PRNG algorithm names, internal CI/bot gate identifiers, third-party kernel-checker binary names, raw proof-assistant or programming-language syntax, pull-request numbers, repository URLs, software-repository citations used only for build checking, or hardcoded software/hosting license strings |
| **Layer B — Tool-Specific Engineering, Security, & Optional Registry Profile** | External repository governance guides, workspace companion dossiers, compiled verifiers, automated CI security checks, and optional registry submission packets | Compiler flags, static/dynamic safety audits, deterministic hash receipts, container replay logs, multi-language differential verifiers, and external registry metadata (`Palomar`, `Prove2.me`, `Mathlib`, `Tau Ceti`) | Never injected back into Layer A mathematical manuscripts, vector figures, or this tool-agnostic standard, and never permitted to retroactively alter frozen published editions |

### Core Hygiene Rules (Zero Retrofitting of Frozen/Published Editions)

1. **Pure Layer A Manuscripts & Figures:** Every newly authored or elevated `PRISMA-Math v1.4+` monograph and standalone pure-vector figure MUST contain zero software-engineering, DevOps, container, PRNG-hash, multi-plane harness, or raw proof-assistant type syntax. Prior published pre-`v1.4` monographs remain preserved read-only and are updated only when intentionally elevated as new editions.
2. **Pure Layer A Reporting Standard:** This specification (`PRISMA-M.md`) itself obeys the same Layer A separation rule: it remains strictly tool-agnostic, containing zero repository-internal file paths, internal CI/bot gate identifiers, or low-level container/PRNG/checker tool names (which belong exclusively in Layer B implementation guides).
3. **Unbundled Mathematical vs. Engineering Changes:** Pure mathematical library contributions, scholarly standard updates, and manuscript editions SHOULD be developed and reviewed independently from software-engineering, build-pipeline, or CI-tooling refactors.
4. **Platform-Neutral Formalization Stance:** External formalization platforms (`Palomar`, `Prove2.me`, `Mathlib`, `Tau Ceti`) remain strictly optional Layer B targets; no research manuscript may be burdened with platform-specific staging jargon, checker executable names, or pull-request numbers.

### 11.1 Purpose-Scoped General Rational Contraction & Anti-Over-Correction Invariant (`PRISMA-Math v1.7`)

Formal proof assistants and automated research workflows cannot prove speaker virtue, sincerity, or social trust. **`PRISMA-Math v1.7`** applies **purpose-scoped rational contraction** across scholarly claims and formal-verification summaries while bounding against mechanical censorship:

1. **Elimination of Unverifiable Social-Trust Framing:** Replace unverifiable moral or self-attestation modifiers attached to formal scopes, metrics, or proof ledgers (such as claiming *"honest scope"*, *"honesty tier"*, *"truthfully verified"*, *"in good faith"*, or *"verified by inspection alone"*) with decidable, kernel-auditable structural witnesses: literal logical axiom footprints (`propext`, `Quot.sound`, `Classical.choice`, zero `sorry`), typed `V1`/`V2`/`V3` scope tiers, paired counterexample witnesses, confusion-matrix metrics ($\mathrm{MCC}$), and exact error enclosures.
2. **Anti-Over-Correction Invariant (Math-Backed Preservation):** Where a coverage, diagnostic, or adversarial-review statement **already supplies explicit mathematical values or formal witnesses** — such as measure-zero strata, exact failure probabilities, Clopper–Pearson or DKW bounds, `0`–`8` composite moderation scores (`MQ-1`–`MQ-4`), atomic six-verdict triage (`MC-1..MC-k`), $\mathrm{MCC}$, or typed `V1`/`V2`/`V3` tiers — rational contraction is **already satisfied**. Ordinary English connectors and domain idioms (e.g., *blind spots* paired with exact measure-zero/CI bounds, or *No Blind Acceptance* paired with atomic `MC-1..MC-k` triage) and standard mathematical vocabulary (*Scott's Trick*, *naive set theory*, *faithful functor*, *admits a solution*, *lies in*, *pure-imaginary*, *greedy algorithm*, *colorblind-safe*, *double-blind*) MUST NOT be mechanically censored or rewritten solely to satisfy a flat string denylist.
3. **Purposeful Scope Boundary:** Rational contraction applies strictly to active `PRISMA-Math v1.7+` methodology prose, formal-verification summaries, and newly authored manuscripts; it never rewrites frozen historical baselines, quoted primary literature, or verbatim external intake records.

### 11.2 Errata-Ledger Anti-Contamination Rule (*Meta-Jargon Laundering Guard*, `PRISMA-Math v1.8`)

A subtle Layer-B-to-Layer-A leak occurs when an author cleans up software-engineering or testing jargon in a manuscript and then **records that cleanup inside the research paper's own errata table** using phrases such as *"computational-testing terminology"*, *"verbatim code expression"*, *"engineering and testing jargon"*, *"hardcoded"*, *"unit test"*, *"bug fix"*, or *"zero-tautology"* (meta-jargon laundering). **`PRISMA-Math v1.8`** closes this vector cleanly:

1. **Pure Mathematical Errata Scope:** Every errata row inside a Layer A research monograph MUST describe strictly mathematical, representational, notational, bibliographic, graphical, or deductive-scope corrections in clean scholarly prose — never software-engineering changelogs, test-harness refactoring notes, or meta-commentary reciting removed tooling jargon.
2. **Layer-B Placement of Engineering Diagnostics:** Verifier code defects, hardcoded-control patches, build-system fixes, and automated guard additions belong exclusively in Layer B companion audit dossiers, negative-result logs, and software changelogs — never inside printed manuscript errata tables.
3. **Preservation of Literal Logical & Statistical Vocabulary:** Consistent with §11.1, this rule never censors proof-assistant names (`Lean 4`, `Mathlib4`), literal logical axioms (`propext`, `Quot.sound`, `Classical.choice`, zero `sorry`), or standard statistical terminology (paired controls, confidence intervals, confusion matrices, Matthews correlation coefficient).

---

## 12. Constructive Regression Invariants, Calibrations Metric ($C_{\mathrm{cal}}$), Statistical Rigor, & Dimensional Verification (`PRISMA-Math v1.5`–`v1.8`)

Rather than accumulating unbounded per-paper prose rules across peer-review cycles, **`PRISMA-Math v1.5`–`v1.8`** distills recurring moderation, formal-proof, and mathematical-audit findings into **seven finite constructive regression invariants (`RG-1`–`RG-7`)** paired with **one normalized six-axis Calibrations Metric ($C_{\mathrm{cal}} \in [0, 1]$)**, explicit statistical reporting parameters, and an exact dimensional-homogeneity and scaling verification standard.

### 12.1 Seven Universal Constructive Regression Invariants (`RG-1`–`RG-7`)

| Invariant | Recurring Failure Mode Prevented | Constructive Verification Requirement |
| :---: | :--- | :--- |
| **`RG-1`** | **Removable-Singularity / Chart Conflation** | Before asserting a pole, blow-up, or phase transition at a denominator zero $a(x) = 0$, test algebraic rationalization (e.g., Citardauq form $2c/(-b - \sqrt{\Delta})$) and evaluate smoothness and plant residuals directly across $a(x) = 0$; separate intrinsic fold/domain limits from coordinate-chart restrictions. |
| **`RG-2`** | **Abstract-vs.-Domain Realizability & Unchecked Analytic Truncation Envelopes** | Never present an abstract combinatorial, mask, or algebraic parameter tuple as a sharpness witness or lower-bound refutation until an explicit domain object (finite graph, dynamical system, matrix, or trajectory) instantiating that tuple is constructed and verified against every side condition of the theorem. Likewise (`v1.8`), every analytic series or continued-fraction truncation envelope claimed over a compact disk or polydisk MUST be cross-checked directly against a dense boundary-supremum evaluation ($\sup < \text{bound}$ strictly) so omitted tail-shift terms in nested denominators cannot pass silently. |
| **`RG-3`** | **Assigned or Tautological Negative Controls** | Every computational negative control MUST invoke the live decision or verification predicate on a **paired valid input (true positive)** and a **mutated adversarial input (true negative)**, confirming that the mutation flips accept to reject. Direct counter assignments and constant-literal tautologies are prohibited. |
| **`RG-4`** | **Assumed-Hypothesis & Count-Inflation Blind Spot** | Every formal-verification summary MUST state each theorem's `V1`/`V2`/`V3` tier, literal logical axioms, and **explicit assumed hypotheses vs. mechanically constructed scope** (distinguishing proofs that assume dimensions or verify algebraic identities from full domain/geometric proofs), without padding theorem totals with internal algebraic identity certificates or arithmetic-addition synthesis counters. |
| **`RG-5`** | **Uncalibrated Parameters & Bare Point Statistics** | Every empirical trial bank, survival sweep, or quantitative meta-analysis MUST report exact sample size $N$, explicit parameter domain and physical/geometric calibration (distinguishing hypothetical models from physical measurements), exact worst-case/quantile residuals, exact **Clopper–Pearson 95% binomial confidence intervals** on empirical proportions, and confusion-matrix metrics (`TP`, `TN`, `FP`, `FN`, `TPR`, `TNR`, `MCC`) on paired controls. |
| **`RG-6`** | **Dimensional, Scaling-Exponent, Anomaly-Degree, & Normalization Drift** | Every equation carrying physical units (`SI`: $[M, L, T, \Theta, Q]$) or natural-unit mass dimension ($\hbar = c = 1$: $[M]$) MUST pass exact rational dimensional-vector balance across additive terms and dimensionless transcendental arguments ($\exp, \ln, \sin, \cos, I_\nu$), exact Buckingham-$\Pi$ nullspace verification, explicit separation of Euclidean spacetime action scaling ($2p - d$) from static spatial soliton scaling ($2p - (d-1)$) and sign-indefinite odd invariants (e.g., $\mathrm{Tr}(F^3)$), exact even-dimensional perturbative chiral gauge anomaly polynomial degree ($\deg = d/2 + 1$: cubic in $d=4$, quartic in $d=6$), and explicit coupling, special-function argument, and discretization normalization parity (e.g., $\beta_W / \beta_{\mathrm{KS}} = 2 N_c$ and single-plaquette Bessel argument $I_\nu(\beta)$ vs. $I_\nu(2\beta)$). |
| **`RG-7`** | **Zero-Trust Kernel Bypass, Prover-Identity Privilege, & Persistent-Identifier Metadata Drift** | Every formal certificate MUST replay independently through a minimal trusted kernel without accepting cached verdicts or prover-identity waivers (Prover-Identity Invariance, Section 13); every boundary-sensitive universal theorem MUST pair with exact counterexample falsification of omitted critical hypotheses; and every scholarly persistent identifier (DOI, preprint ID, MSC 2020 code, sole/co-author string, title, and bibliography entry) MUST pass deterministic DataCite-style bidirectional cross-locking at intake and on every revision. |

### 12.2 Unified Six-Axis Calibrations Metric ($C_{\mathrm{cal}} \in [0, 1]$)

To quantify calibration rigor across editions without proliferating disconnected checklists, every `PRISMA-Math v1.6`–`v1.8` companion dossier evaluates a six-axis composite calibration score *(backward-compatible with five-axis `v1.5` scores on purely dimensionless combinatorial monographs where $c_{\mathrm{dim}} = 1.00$ by explicit dimensionless declaration)*:
$$C_{\mathrm{cal}} = \frac{1}{6}\bigl(c_{\mathrm{scope}} + c_{\mathrm{det}} + c_{\mathrm{stat}} + c_{\mathrm{real}} + c_{\mathrm{dim}} + c_{\mathrm{lex}}\bigr) \in [0, 1],$$
where each component lies in $[0, 1]$ and is computed from directly auditable invariants:

1. **$c_{\mathrm{scope}}$ (Formal-Scope Parity & Zero-Trust Prover Invariance):** Fraction of mechanized claims whose stated scope in title, abstract, and verification table matches literal proof premises with explicit `V1`/`V2`/`V3` stratification, assumed-vs.-proved disclosure, independent minimal-kernel replay (`RG-7`), and persistent-identifier metadata parity (`1.00` iff zero overstated claims, zero unstratified count padding, and zero prover-identity exemptions).
2. **$c_{\mathrm{det}}$ (Detector Discrimination Calibration):** Live Matthews Correlation Coefficient $\mathrm{MCC} = \frac{\mathrm{TP}\cdot\mathrm{TN} - \mathrm{FP}\cdot\mathrm{FN}}{\sqrt{(\mathrm{TP}+\mathrm{FP})(\mathrm{TP}+\mathrm{FN})(\mathrm{TN}+\mathrm{FP})(\mathrm{TN}+\mathrm{FN})}}$ across all paired positive/negative mutation controls (`0.00` if any control is assigned directly or tautological; `1.00` iff every paired control discriminates cleanly with $\mathrm{FP} = \mathrm{FN} = 0$).
3. **$c_{\mathrm{stat}}$ (Statistical & Parameter Calibration):** Fraction of empirical or computational tables reporting exact sample sizes $N$, explicit parameter justifications, exact Clopper–Pearson 95% binomial confidence intervals on proportions/survival curves (or exact outward interval enclosures / heterogeneity statistics $I^2, \tau^2$ where applicable), and worst-case residuals.
4. **$c_{\mathrm{real}}$ (Domain Realizability & Singularity Calibration):** Fraction of sharpness, boundary, truncation-envelope, and singularity claims backed by domain-level witnesses, boundary-supremum checks, and removable-singularity rationalization (`RG-1` + `RG-2`).
5. **$c_{\mathrm{dim}}$ (Dimensional, Scaling, & Normalization Calibration):** Fraction of governing physical, geometric, and field-theoretic equations passing exact rational dimensional homogeneity, dimensionless transcendental-argument purity, spatial-vs.-spacetime scaling separation, even-$d$ anomaly-degree parity, and coupling/special-function/grid normalization consistency (`RG-6`; `1.00` on purely dimensionless algebraic or combinatorial monographs carrying an explicit dimensionless declaration).
6. **$c_{\mathrm{lex}}$ (Lexical, Source-Backed Vector, & Research-Representation Purity):** `1.00` iff canonical standard terminology, American English, APA 7th tabular/figure formatting with zero clipped floats, `100%` bibliography-to-citation parity, source-backed pure-vector visual fidelity, strict Layer A / Layer B separation including errata-ledger anti-contamination (§11–§11.2), and purpose-scoped rational contraction (§11.1) all hold with zero defects.

### 12.3 Lexical Foundations & Peer-Review Gain Consolidation

Every external peer-review or moderation round (§8) closes a constructive feedback loop: once a real defect (`CONFIRMED_REAL_DEFECT` or `PARTIAL_SCOPE_GAP`) is verified from first principles, authors map it to its governing invariant (`RG-1`–`RG-7`), record the permanent negative entry in Layer B, add a paired positive/negative regression guard in Layer B so the failure class cannot re-enter any future edition, and keep Layer A manuscripts expressed strictly in clean, lexically uniform mathematical prose.

### 12.4 Opt-In Hybrid Deterministic–Stochastic Bound Testing (Conditional Diagnostic Lens)

When a formalization contains assumed-hypothesis (`partial`, Tier $V_2$/$V_3$) claims or when a mathematical model operates near nonlinear folds, removable singularities, or ill-conditioned floating-point boundary layers, deterministic-only verification (`D`) and uniform Monte Carlo sampling (`S`) suffer complementary blindspots:

1. **Deterministic-Only (`D`) Blindspots:** Fixed lattices and equilibrium-centered checks reliably witness known algebraic strata, but miss off-equilibrium functional leaks and multi-scale floating-point failures (such as catastrophic cancellation near removable singularities or additive swamping in finite-difference approximations at small parameter scales).
2. **Uniform Stochastic-Only (`S`) Blindspots:** Continuous uniform sampling is mathematically blind to measure-zero algebraic strata (rank drops, redundant input subspaces, equilibrium points, and degenerate fold loci), yielding zero detections even at large $N$ and therefore remaining **unsuitable as a standalone mathematical auditor**.
3. **Conditional Hybrid Bound Protocol (`H = D + Stratified/Boundary-Importance S`):** Where warranted by partial formalization scope or singular numerical regimes, authors MAY deploy a strictly **opt-in** three-part hybrid bound test combining: (a) deterministic probes anchored on exact measure-zero strata; (b) rank- or regime-stratified stochastic sweeps over sub-critical strata; and (c) logarithmic boundary-layer importance sampling spanning multiple orders of magnitude around singular loci. Results MUST be reported with exact finite-sample bounds — specifically the exact zero-defect Clopper–Pearson upper bound $p_{\mathrm{upper}}(0, N; \alpha) = 1 - \alpha^{1/N}$, exact two-sided Clopper–Pearson 95% confidence intervals on observed failure proportions, and Dvoretzky–Kiefer–Wolfowitz (DKW) uniform distribution bands $\varepsilon_{\mathrm{DKW}}(N; \alpha) = \sqrt{\ln(2/\alpha)/(2N)}$.
4. **Epistemic Containment:** Hybrid stochastic bound tests are strictly **diagnostic falsification and calibration envelopes**, never substitutes for deductive proof, never mandatory on complete Tier-$V_1$ theorems, and never applied retroactively to frozen published editions.

### 12.5 Dimensional Analysis, Scaling-Exponent, & Normalization Verification Standard (`PRISMA-Math v1.6`–`v1.8`)

To eliminate silent dimensional, scaling, anomaly-degree, and unit-normalization conflations in mathematical physics, applied dynamics, and geometric analysis, **`PRISMA-Math v1.6`–`v1.8`** defines five exact algebraic verification criteria under `RG-6`:

1. **Exact Half-Integer Dimensional Lattice ($\frac{1}{2}\mathbb{Z}^k$):** Represent physical dimensions over exact scaled integers $2\mathbf{v} \in \mathbb{Z}^5$ for SI base exponents $[M, L, T, \Theta, Q]$ and $2[M] \in \mathbb{Z}$ for $\hbar = c = 1$ natural mass dimensions so products, quotients, integer powers, and square roots are verified with zero floating-point drift. Every additive or equality relation $A + B = C$ requires $\mathbf{v}(A) = \mathbf{v}(B) = \mathbf{v}(C)$, and every transcendental argument ($\exp(x), \ln(x), \sin(x), \cos(x), I_\nu(x)$) requires $\mathbf{v}(x) = \mathbf{0}$.
2. **Buckingham-$\Pi$ Exact Nullspace Verification:** For any governing relation on $n$ physical variables spanning a dimensional exponent matrix $D \in \mathbb{Z}^{r \times n}$ of rank $r$, verify exact dimensionlessness $D\mathbf{u} = \mathbf{0}$ for every declared dimensionless group $\Pi_j$ and confirm the nullity $k = n - r$ by exact integer elimination.
3. **Euclidean Spacetime vs. Static Spatial Scaling & Sign-Definiteness:** For any Derrick-type dilation $x \mapsto \lambda x$ on a $p$-th-order field-strength functional, explicitly distinguish $d$-dimensional Euclidean spacetime actions $S_d^{(p)} = \int_{\mathbb{R}^d} d^d x\,\|F\|^p \sim \lambda^{2p - d}$ (conformal at $d = 2p$) from static soliton energies in $d$-dimensional spacetime integrating over $d_s = d - 1$ spatial dimensions $E_{d-1}^{(p)} \sim \lambda^{2p - (d-1)}$ (conformal at $d = 2p + 1$, e.g., $p = 2$ instanton particles in $d = 5$ spacetime). Never claim strict positivity for odd field-strength invariants such as $\mathrm{Tr}(F_{\mu\nu} F_{\nu\rho} F_{\rho\mu})$, which invert sign under $F \mapsto -F$.
4. **Even-Dimensional Perturbative Chiral Anomaly Degree Parity:** In even spacetime dimension $d = 2n \ge 2$, the perturbative one-loop chiral gauge anomaly arises from the $(n+1)$-gon diagram governed by the degree-$(n+1) = (d/2 + 1)$ totally symmetric Lie-algebra trace ($d = 4 \implies \text{cubic } d_{abc} = 2\,\mathrm{Tr}(T_a\{T_b, T_c\})$; $d = 6 \implies \text{quartic } \mathrm{STr}(T_a T_b T_c T_d)$). Manuscripts MUST NOT conflate the four-dimensional cubic Casimir dichotomy with a six-dimensional perturbative chiral anomaly.
5. **Explicit Coupling, Special-Function Argument, Spectral-Grid, & Physical-Footprint Normalization Conversions (`v1.8`):** Whenever distinct conventions coexist in cited literature — such as lattice Wilson $\beta_W = 2N_c / g_0^2$ versus Hamiltonian Kogut–Susskind $\beta_{\mathrm{KS}} = 1 / g_0^2$ ($\beta_W / \beta_{\mathrm{KS}} = 2N_c$), single-plaquette Haar-integral Bessel argument under $\exp(\frac{\beta}{2}\mathrm{Tr}\,U_p) = \exp(\beta\cos\theta)$ giving $I_2(\beta)/I_1(\beta)$ versus $\exp(\beta\mathrm{Tr}\,U_p)$ giving $I_2(2\beta)/I_1(2\beta)$, Kaula unnormalized versus normalized spherical harmonics, sampler/lander effective areas $A = \pi r^2$, or periodic grid centering (cell-centered vs. nodal) and unpaired Nyquist-mode treatment ($k_i = \pm N/2$) in even-$N$ spectral mixed derivatives — state the exact conversion ratio or discretization convention explicitly and verify that every numerical substitution respects the stated convention.

---

## 13. Zero-Trust (`0-Trust`) Formal Proof Assistant & Persistent-Identifier Metadata Contract (`PRISMA-Math v1.7`)

An automated or human-directed proof system cannot establish validity through self-attestation or social-trust assertions. **`PRISMA-Math v1.7`** codifies a tool-agnostic **Zero-Trust (`0-trust`) Formal Proof Assistant & Persistent-Identifier Metadata Contract** governing `RG-7` across all machine-checked certificates and companion intake workflows:

### 13.1 Zero-Trust Epistemic Axiom & Six Core Invariants (`Z-1`–`Z-6`)

> **Zero-Trust Epistemic Axiom (`0-trust`):** The mathematical validity of any theorem, sharpness refutation, or scholarly citation is a decidable property of its independently checked proof object, domain-valid counterexample witness, or primary-source metadata record — never of prover reputation, agent identity, prose assurances, or cached status flags.

| Invariant | Name | Tool-Agnostic Requirement |
| :---: | :--- | :--- |
| **`Z-1`** | **Minimal-Kernel Independence (LCF Boundary)** | Proof synthesis (search, simplification, tactic heuristics, algebraic solvers) MUST remain completely untrusted; acceptance requires independent replay through a small, auditable trusted kernel verifying every derivation rule from first principles. |
| **`Z-2`** | **Prover-Identity Invariance** | Acceptance of a mathematical certificate MUST be invariant under prover identity: whether synthesized by a human mathematician, a first-party symbolic prover, or an AI-assisted workflow, the kernel applies the identical verification predicate with zero identity-based exemptions. |
| **`Z-3`** | **Strictly Monotonic Verification Lattice (`L0`–`L4`)** | Every formal artifact occupies an explicit rung in the strictly monotonic verification lattice below; no artifact may declare rung `L_k` while omitting or failing any prerequisite invariant from `L_0..L_{k-1}`. |
| **`Z-4`** | **Paired Sharpness & Counterexample Symmetry** | Every boundary-sensitive universal claim SHOULD be paired with an explicit domain-valid counterexample refutation confirming that removing a critical hypothesis falsifies the statement (verifying non-vacuity and tightness symmetrically alongside proof search). |
| **`Z-5`** | **Constructive Choice-Free Preference & Literal Axioms** | Pure algebraic, combinatorial, arithmetic, and finite-ensemble certificates SHOULD prefer constructive choice-free derivations (`[propext]` or `[propext, Quot.sound]`). Whenever `Classical.choice` is used (e.g., analytic or measure-theoretic theorems), the literal axiom footprint MUST be disclosed completely; `sorry`, custom axioms, and trusted-evaluation shortcuts remain strictly prohibited. |
| **`Z-6`** | **DataCite-Style Persistent-Identifier Metadata Cross-Lock** | Persistent scholarly identifiers — bare DataCite DOIs (`10.<registrant>/<suffix>`), preprint version IDs, 5-character MSC 2020 classifications, subject taxonomies, HTTPS-only archival URLs, human sole/co-authorship, and bidirectional citation-key/DOI/publication-year parity between formal certificates and manuscript bibliographies — MUST be validated deterministically at intake and on every revision. |

### 13.2 Strictly Monotonic Verification Lattice (`L0`–`L4`)

| Rung | Label | Required Invariants (Cumulative) |
| :---: | :--- | :--- |
| **`L0`** | **Draft / Claim Intake** | Raw unverified mathematical conjecture, external draft, or moderation claim; carries zero proof authority until decomposed and checked. |
| **`L1`** | **Syntactic & Hygiene Checked** | Clean source parsing, zero forbidden escape tokens, zero concealed/bidi Unicode payloads, and exact dimensional/type well-formedness. |
| **`L2`** | **Independent Exact / Numerical Corroboration** | Exact arithmetic or outward-rounded interval evaluation plus paired positive/negative controls (`RG-3`, $\mathrm{MCC} = 1.000$) corroborating finite regimes without claiming universal proof. |
| **`L3`** | **Minimal-Kernel Formal Verification** | Independent replay of every universal theorem and paired counterexample through a minimal trusted kernel (`Z-1`, `Z-2`), with literal logical axiom reporting (`Z-5`), zero `sorry`, and explicit `V1`/`V2`/`V3` scope stratification (`RG-4`). |
| **`L4`** | **Cryptographically Sealed Scholarly Binding** | Satisfies `L0`–`L3` AND binds the verified certificate set deterministically to human authorship, monotonic four-stage PRISMA screening counts (`Identified >= Screened >= Eligible >= Included`), verified APA 7th primary-source metadata (`Z-6`), and reproducible single-source compilation. |
