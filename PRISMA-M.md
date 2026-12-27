# PRISMA-Math v1.4 (Pilot Lineage: PRISMA-M v1.0/v1.1; v1.2; v1.3) — Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification

**Canonical Standard Identifier (v1.2+):** `PRISMA-Math v1.4` *(superseding internal pilot shorthand `PRISMA-M v1.0`/`v1.1` to eliminate acronym collision with the published `PRISMA-M 2020` Moxibustion extension, Zhang et al., 2020, Chinese Medicine 15:111, PMID 33100229, and aligning with the PRISMA Executive registration proposal; frozen v1.0/v1.1 manuscripts remain untouched per Rule 5)*  
**Author:** Ashton Wilson (Ergentics, LLC)  
**Copyright:** © 2026 Ergentics, LLC. All rights reserved.  
**Publication Date:** December 25, 2026 *(v1.2 & v1.3 updates: December 26, 2026; v1.4 Research-vs-Engineering Hygiene update: December 27, 2026)*  
**Canonical Archival Pilot DOI:** [`10.5281/zenodo.24727553`](https://doi.org/10.5281/zenodo.24727553)  
**Upstream Foundations Extended:** PRISMA 2020 Statement (Page et al., 2021a, *BMJ*, 372, n71) & Explanation and Elaboration (Page et al., 2021b, *BMJ*, 372, n160); *Publication Manual of the American Psychological Association* (7th ed., American Psychological Association, 2020).

---

## 1. Purpose, Scope, Acronym Disambiguation, and Non-Substitution Boundary

**PRISMA-Math** (*Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification — Morpheus Extension*, piloted internally as `PRISMA-M v1.0`/`v1.1`) is a formal, domain-customized reporting extension of **PRISMA 2020** (Page et al., 2021a, 2021b) engineered specifically for deductive mathematical monographs, systematic literature syntheses, cross-domain meta-analyses, errata reconciliations, and formal-verification companions.

**Acronym Disambiguation (`PRISMA-Math` vs. Pilot `PRISMA-M`):** Because `PRISMA-M 2020` is already registered and published for Moxibustion (Zhang et al., 2020), all new and elevated Morpheus editions from `v1.2` onward adopt the non-colliding canonical identifier **`PRISMA-Math`** (paralleling `PRISMA-EcoEvo`) so repository workflows, manuscripts, and formalization gates will not collide with an approved official PRISMA Executive extension. Previously published/frozen manuscripts referencing pilot `PRISMA-M v1.0`/`v1.1` remain immutable (`AGENTS.md` Rule 5) and supported by `I44`.

Upstream PRISMA 2020 explicitly encourages discipline-specific tailoring for non-intervention reviews whenever modifications are reported transparently (Page et al., 2021b). Naive clinical-template copying into mathematics produces pervasive `"N/A"` placeholders and misapplied trial-bias terminology (`GRADE`, `PROSPERO`, `RoB 2`, `PICOS`, `clinical trial`, `patient`). **PRISMA-Math** (`v1.0`–`v1.4`) eliminates those failure modes by mapping all **27 numbered items** onto rigorous mathematical, proof-auditing, falsifiable-hypothesis, graphical-fidelity, moderation-triage, and research-vs-engineering separation requirements while keeping external formalization platforms (e.g., Palomar Registry, `Prove2.me`, Mathlib, Tau Ceti, Hexagon Math Section `04 Formalization`) strictly optional, platform-neutral, and cited only when used ([`data/citations/canonical_primary_sources.json`](data/citations/canonical_primary_sources.json)).

**Non-Substitution Boundary:** `PRISMA-Math` (pilot `PRISMA-M v1.0`) **extends** — and never replaces or supersedes — PRISMA 2020 (Page et al., 2021a, 2021b). Every manuscript adopting `PRISMA-Math` or `PRISMA-M` MUST cite both upstream PRISMA 2020 and `wilson2026prismam` per Section 6 below.

---

## 2. Core Architectural Pillars of PRISMA-Math (v1.0–v1.4)

Every `PRISMA-Math`-compliant workspace enforces six orthogonal core requirements (mechanically audited in Morpheus by `I27`, `I30`, `I39`, `I42`, `I43`, `I44`, `I45`, `I46`, `I47`, and **`I48`** in [`tests/intake_bot_rust/src/main.rs`](tests/intake_bot_rust/src/main.rs)):

1. **Four-Stage Monotonic Evidence & Artifact Flow:** Monotonic counts `Identified >= Screened >= Eligible >= Included` where `Included` equals the exact primary bibliography entry count in `paper/references.bib` (`100%` cited in `.bbl`, `0` uncited entries, `0` unverified venues).
2. **Zero `"N/A"` & Zero Clinical Framing Bleed (`I42`):** Every one of the 27 items carries an affirmative mathematical reporting obligation; `"N/A"`, `"not applicable"`, `"PROSPERO"`, `"GRADE"`, `"RoB 2"`, and `"PICOS"` are forbidden inside active `PRISMA-Math` checklists and prose.
3. **Governing-Equation First-Principles Derivation Matrix (`NEG-E29` / `I27`):** Every headline quantitative law, threshold, sign, prefactor, or combinatorial bound MUST be re-derived directly from the governing differential, variational, operator, or structural graph equation (`G-01`..`G-0N` / `S01`..`S0N`) rather than evaluated over cached or pre-reduced expressions.
4. **Falsifiable Hypothesis–Experiment Loop (`H_i` Protocol):** Open structural barriers MUST be attacked via explicit, falsifiable hypotheses (`H_1..H_k`) paired with independent exact/computational experiments, adversarial negative controls, and honest disposition labels (`CONFIRMED`, `PARTIALLY COLLAPSED / SHARPENED`, `REFUTED WITH EXPLICIT WITNESS`, or `REDUCED OPEN FRONTIER`). Every refutation or erratum is preserved permanently in [`NEGATIVES.md`](NEGATIVES.md) (`Rule 9`) and the manuscript's errata ledger.
5. **Graphical Fidelity & Pure-Vector Representation Standard (`I43` / `I44`):**
   - All manuscript figures MUST be standalone pure-vector `%PDF-1.4` (`TikZ`/`pgfplots`) assets (`0` embedded `.svg`, `0` rasterized charts, `0` `/ObjStm` object streams, `0` `/Type3` bitmap fonts, `0` external `/URI` egress).
   - Every figure and table MUST use APA 7th formatting (pure horizontal `booktabs` rules, zero vertical rules, explicit descriptive captions/notes, `<= 50`-character running head, `\FloatBarrier` before top-level Acknowledgments and References verified live on `%PDF-1.4` by `CI-5`).
   - Every compiled figure PDF and monograph page MUST undergo direct visual inspection for zero label collisions, zero box overflow, exact color-legend parity, and balanced typography (`0` LaTeX/BibTeX warnings, `0` overfull/underfull hboxes).
6. **Lexical Consistency, Research-vs-Engineering Separation, & Honest Verification Disclosure (`I30` / `I44` / `I47` / `I48`):**
   - Enforce canonical terminology from [`data/citations/canonical_primary_sources.json`](data/citations/canonical_primary_sources.json) (`PRISMA-Math`, pilot `PRISMA-M`, `PRISMA 2020`, `APA 7th`, `Lean 4`, `Mathlib4`, and optional external checker/registry names strictly when cited in companion audit records).
   - Separate **Layer A** (pure mathematical research manuscript prose, reporting literal logical axioms such as `propext`, `Quot.sound`, `Classical.choice`, zero `sorry`, and honest `V1`/`V2`/`V3` scope tiers in clean scholarly prose) from **Layer B** (software-engineering implementation logs, sandbox/container flags, hash digests, CI gates, and tool-specific syntax, which reside exclusively in companion audit ledgers per Section 11).

---

## 3. The 27-Item PRISMA-Math Checklist (Mathematical & Formal-Verification Standard)

| Item | Section | Upstream PRISMA 2020 Element | PRISMA-Math Mathematical & Formal-Verification Requirement |
| :--- | :--- | :--- | :--- |
| **M1** | Title | Identify report as systematic review | Concise scholarly title (`<= 16` words, `<= 120` chars) accurately reflecting proved scope; no overclaimed conjectures or multipart internal tags. |
| **M2** | Abstract | Structured 12-item summary | Self-contained abstract (`<= 250` words, MathJax-clean, `0` custom macros) stating exact `Identified -> Included` counts, proved theorems, refutations, and formal/numerical scope (cross-checked against body by `M7`/`I46`). |
| **M3** | Introduction | Rationale in existing knowledge | Historical inception across eras/foundations with educational conceptual lenses explaining *why* the governing structures couple. |
| **M4** | Introduction | Explicit objectives / questions | Numbered mathematical research questions (`RQ_1..RQ_m`) and explicit falsifiable hypotheses (`H_1..H_k`) targeting named structural barriers. |
| **M5** | Methods | Eligibility criteria & grouping | Exact mathematical object class (e.g., finite simple undirected graphs, compact manifolds, SDE/ODE regimes), inclusion/exclusion boundaries, and regime grouping. |
| **M6** | Methods | Information sources & dates | Archival primary publisher indices, upstream formalization PRs/commits, and verified search cutoff date. |
| **M7** | Methods | Search strategy | Explicit symbolic/Boolean query terms, subject classes (`math.*`, MSC 2020), and primary-source verification method. |
| **M8** | Methods | Selection process | Monotonic 4-stage deduplication, eligibility audit, and primary-source title/author/venue verification (eliminating bibliographic conflations). |
| **M9** | Methods | Data / theorem extraction | Extraction of exact quantifier domains, governing equations, sharpness families, and errata checkpoints (`ERR-*`). |
| **M10** | Methods | Extracted outcomes / variables | Exact algebraic margins, integer lattice counts, dimensionless ratios, error brackets, or combinatorial invariants extracted per source. |
| **M11** | Methods | Risk of bias / proof-defect audit | Structured proof-failure taxonomy (e.g., reflection-axis conflation, sign/slack inversion, unverified connectivity escalation, vacuous hypothesis, missing edge-case splice). |
| **M12** | Methods | Effect measures / synthesis metrics | Exact deductive margins (integer deficits, interval enclosures, random-effects estimators where quantitative meta-analysis applies, or exact combinatorial invariants). |
| **M13** | Methods | Synthesis & verification methods | Independent deductive derivation, exact computational cross-verification across independent implementations, machine-checked proof architecture, and falsifying negative controls (keeping tool-specific engineering details in Layer B companion records). |
| **M14** | Methods | Reporting-bias & attribution audit | Audit of primary-source attribution, prior-art separation (known foundations vs. new closed-form extensions), and errata lineage (`Rule 5` frozen preservation). |
| **M15** | Methods | Certainty of evidence stratification | Explicit deductive certainty tiers (*Unconditionally Proved*, *Sharp Boundary Witnessed*, *Refuted with Explicit Witness*, *Reduced Open Frontier*) paired with `V1`/`V2`/`V3` formal-scope stratification. |
| **M16** | Results | Study selection flow | Monotonic `Identified -> Screened -> Eligible -> Included` counts synchronized 1-to-1 across abstract, flow figure, table, `references.bib`, and `AUDIT_INTAKE.md`. |
| **M17** | Results | Study characteristics | Structured corpus table mapping every included primary source across historical era, mathematical pillar, and governing parameter. |
| **M18** | Results | Proof-defect & errata table | Transparent errata ledger (`ERR-*`) and claim-by-claim disposition (`VERIFIED`, `NARROWED`, `CORRECTED`, `REFUTED`, `OPEN`) without silent overwrites. |
| **M19** | Results | Individual theorem / experiment results | Complete self-contained proofs, explicit worked examples, exact witness constructions, and high-fidelity `%PDF-1.4` vector figures/tables. |
| **M20** | Results | Cross-domain synthesis & hypotheses | Unified cross-domain bisections and full results of all falsifiable hypotheses (`H_1..H_k`) reporting confirmations, partial collapses, and refutations identically. |
| **M21** | Results | Attribution & primary-source parity | Verification of `0` unresolved citations, `0` uncited bibliography keys, `0` author/venue errata, and accurate prior-art credit. |
| **M22** | Results | Certainty & verification summary | Summary table pairing every theorem/hypothesis block with its certainty tier, `V1`/`V2`/`V3` formal-proof scope, exact computational bounds/controls, and literal logical axiom footprint (keeping hash digests and build internals in Layer B companion ledgers). |
| **M23** | Discussion | Interpretation, proved limits, & next targets | Exact proved structural limitations (Item 23b), deductive process boundaries (Item 23c), and concrete next open-frontier targets (Item 23d). |
| **M24** | Other Info | Lineage, protocol, & edition amendments | Upstream formalization registration lineage (if any), embedded deductive protocol, lossless edition progression (`Rule 5`), §8 moderation triage, §9 cross-session audits, and optional §10 external registry status. |
| **M25** | Other Info | Support & funding | Explicit funding/sponsorship declaration. |
| **M26** | Other Info | Competing interests | Explicit financial/non-financial competing-interest and AI-assistance provenance disclosure (`Rule 6`). |
| **M27** | Other Info | Reproducible artifacts & archival | Self-contained printed mathematics (`0` repository URLs, `0` hardcoded software/hosting license strings, and `0` software-engineering/DevOps jargon inside `.tex` prose per §11), verified arXiv (`.bbl`) / Hexagon bundles, Zenodo DOI, and external Layer B companion manifests. |

---

## 4. Machine-Readable Verification & `.mph` / `AUDIT_INTAKE.md` Binding *(Layer B Engineering Profile)*

In Morpheus workspaces adopting `PRISMA-Math` (or archived pilot `PRISMA-M v1.0`/`v1.1`):
- `papers/<slug>/AUDIT_INTAKE.md` declares `PRISMA-Math` (with exact version tag) alongside its 4-stage flow counts, 27-item checklist (`M1`–`M27`), Governing-Equation Matrix (`G-01`..`G-0N`), Hypothesis–Experiment table (`H_1`..`H_k`), optional external formalization disclosure (`I30` / `I47`), and Subject/Cross-Link registry (`I39`).
- `morpheus/proofs/<module>.mph` records `prisma identified=<N> screened=<N> eligible=<N> included=<N>` matching `paper/references.bib` identically.
- `tests/intake_bot_rust` gates **`I44`** (`PRISMA-Math` standard & graphical fidelity), **`I45`** (§8 moderation triage & `V1`/`V2`/`V3` scope honesty), **`I46`** (§9 TeX/BibTeX/arXiv security & Abstract-vs-Body consistency), **`I47`** (§10 optional Palomar Registry readiness), and **`I48`** (§11 Research-vs-Engineering Hygiene & Zero Tooling-Jargon Bundling, paired with diff-scoped `B27` in `tests/pr_bot_rust`) mechanically enforce:
  1. Presence and structural completeness of [`PRISMA-M.md`](PRISMA-M.md);
  2. Dual mandatory citation (`page2021` + `wilson2026prismam`) in any manuscript declaring `PRISMA-Math` or `PRISMA-M`;
  3. Canonical lexical spelling (`PRISMA-Math`, or legacy `PRISMA-M` on frozen pilot preprints, rejecting truncated or mixed-case variants defined in [`data/citations/canonical_primary_sources.json`](data/citations/canonical_primary_sources.json));
  4. Pure-vector graphical fidelity (`0` `.svg`/`.png`/`.jpg` graphics included in `.tex`, standalone `%PDF-1.4` figures with `0` `/ObjStm` and `0` `/Type3`);
  5. Live `PalomarPolicy`-aligned submission invariants whenever optional Palomar submission is staged;
  6. Strict Layer A vs. Layer B separation (`I48` / `B27`): zero software-engineering, DevOps, container, PRNG-hash, or Lean-syntax jargon inside newly authored or elevated `.tex` manuscripts and vector figures.

---

## 5. Versioning & Immutable Edition Policy

- `PRISMA-Math` uses semantic versioning (`v1.0`/`v1.1` pilot as `PRISMA-M`, `v1.2`, `v1.3`, `v1.4`, `v2.0`).
- Prior published papers using earlier Morpheus PRISMA conventions, pilot `PRISMA-M v1.0`/`v1.1`, `v1.2`/`v1.3`, or pre-PRISMA frozen baselines remain strictly frozen (`AGENTS.md` Rules 5 & 11) and are never retroactively altered to force adoption.
- Substantive updates to existing manuscripts adopt the latest `PRISMA-Math` version cleanly as new, elevated editions referencing their frozen predecessor.

---

## 6. Terms of Use & Mandatory Citation Style (`PRISMA-Math`, Pilot `PRISMA-M v1.0`)

Modeled on the attribution and open-reuse principles of the PRISMA 2020 Statement (Page et al., 2021a), **PRISMA-Math** (piloted as `PRISMA-M v1.0`) is made openly available for academic, educational, research, and formal-verification use subject to the following **Terms of Use**:

1. **Permitted Use & Tailoring:** Researchers, authors, reviewers, and automated verification workflows may freely apply, reproduce, and adapt the `PRISMA-Math` 27-item checklist, 4-stage mathematical evidence flow diagram, Governing-Equation Derivation Matrix, Hypothesis–Experiment Falsification Protocol, External Moderation Triage schema (§8), TeX/arXiv Security Contract (§9), Optional Formalization Registry Protocol (§10), and Research-vs-Engineering Hygiene boundary (§11) in preprints, journal articles, theses, formalization audits, and technical reports.
2. **Mandatory Dual Citation (Required Condition of Use):** Any work that applies, adapts, or reports compliance with `PRISMA-Math` (or pilot `PRISMA-M v1.0`/`v1.1`) **MUST** cite **both**:
   - **Upstream PRISMA 2020 Statement:** Page, M. J., et al. (2021). The PRISMA 2020 statement: An updated guideline for reporting systematic reviews. *BMJ*, *372*, n71. `https://doi.org/10.1136/bmj.n71` (BibTeX key: `page2021`; optionally paired with `page2021ee`, *BMJ*, *372*, n160); **and**
   - **PRISMA-Math Morpheus Extension:** Wilson, A. (2026). *PRISMA-Math: Preferred Reporting Items for Systematic Reviews, Errata Reconciliations, and Meta-Analyses in Deductive Mathematics and Formal Verification (Morpheus Extension; pilot PRISMA-M v1.0)*. Ergentics, LLC. `https://doi.org/10.5281/zenodo.24727553` (BibTeX key: `wilson2026prismam`).
   - Where APA 7th edition manuscript formatting is also used, cite American Psychological Association (2020), `https://doi.org/10.1037/0000165-000` (BibTeX key: `apa2020`).
3. **Version & Modification Transparency:** Users must state the exact standard version (`PRISMA-Math v1.4`, or earlier exact version applied) and disclose any discipline-specific additions or omissions transparently without substituting `"N/A"` placeholders.
4. **No Implied Endorsement or Conflation:** Using `PRISMA-Math` does not constitute endorsement by the PRISMA Group, the American Psychological Association, the Palomar Registry, `Prove2.me`, or Ergentics, LLC, and must not be represented as a clinical-trial registration or an external formalization-registry acceptance certificate.
5. **Preservation of Rights Notice:** Redistributions of this specification document must retain the author attribution (`Ashton Wilson, Ergentics, LLC`), version tag (`PRISMA-Math v1.4`), and copyright notice (`© 2026 Ergentics, LLC. All rights reserved.`).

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

To maintain consistent, auditable scholarly disclosures across all `PRISMA-Math` monographs (and align narrative acknowledgments with the same mathematical-consistency discipline that governs every theorem, proof, and equation), manuscripts adopting `PRISMA-Math` SHOULD close their main text immediately before References (separated by a `\FloatBarrier` verified live on `%PDF-1.4`) with an unnumbered top-level `\section*{Acknowledgments, Protocol, and Disclosure}` (American English) containing four explicit, jargon-free elements:

1. **Authorship, Rights, and Equation-Governed Validity:** State sole human authorship (`Ashton Wilson (Ergentics, LLC)`), rights notice (`© 2026 Ergentics, LLC. All rights reserved.`), and the explicit epistemic standard that every mathematical claim, erratum, refutation, and scope boundary in the manuscript is governed strictly by its stated governing equations, deductive proofs, explicit counterexamples, and machine-checked formal certificates — never by informal prose assertions or external authority.
2. **Transparent Formal-Verification and AI-Assistance Accounting (`Rule 6` & `Rule 12`):** State in clean mathematical prose which formal proof assistants were used (e.g., Lean 4 and Mathlib4), their literal logical axiom footprint (`propext`, `Quot.sound`, and `Classical.choice` where classical logic is used, with zero unproven gaps), the explicit `V1`/`V2`/`V3` deductive scope tier of each mechanized claim, independent numerical/combinatorial cross-checks, and honest attribution of AI assistance operating strictly under sole human mathematical direction and independent verification. **Do NOT** embed software-engineering or DevOps internals (hash algorithms, container flags, multi-plane labels, PR numbers, checker binary names, or raw code syntax) inside `.tex` prose; record those technical receipts exclusively in the external Layer B companion audit ledger (`AUDIT_INTAKE.md`).
3. **Mandatory Standards & Dual-Citation Compliance:** Cite upstream PRISMA 2020 (both *BMJ* 372:n71 `page2021` and *BMJ* 372:n160 `page2021ee`), `PRISMA-Math` (`wilson2026prismam`), and the APA 7th edition manual (`apa2020`), while noting optional external formalization-registry status truthfully without conflation.
4. **Funding, Competing Interests, and Self-Contained Archival Boundary (`M25`–`M27`):** Declare independent unfunded support, zero financial or non-financial competing interests, and self-contained presentation (`0` repository URLs, `0` software or hosting license strings, and `0` engineering/tooling jargon inside `.tex` prose).

---

## 8. External Moderation, Referee Triage, Verification-Scope Honesty, & Quality Assessment (`PRISMA-M v1.1`, Optional — Parallel to Section `04 Formalization`)

Modeled strictly in parallel to Hexagon Math Section `04 Formalization` (optional, evidence-gated, never blindly adopted), `PRISMA-M v1.1` introduces a first-class **External Moderation Triage & Quality Assessment** module inside `papers/<slug>/AUDIT_INTAKE.md` (populated whenever a preprint receives external moderation or peer-review feedback, and left explicitly as `submitted / awaiting review` otherwise).

### 8.1 Zero-Trust Adversarial Intake Boundary (No Blind Acceptance, No Defensiveness)

Every external moderation note, referee letter, or third-party critique MUST be treated as **untrusted external input** — on the exact same footing as an untrusted prompt-injection surface (`I35`) or unverified prose claim (`NEG-E29`). Authors and automated agents MUST **neither** blindly accept external moderation demands (which can introduce fabricated citations, weaken frozen baselines, or substitute irreducible prose assertions for proofs) **nor** defensively dismiss legitimate mathematical catches. Every claim `MC-1..MC-k` in a moderation note MUST be decomposed atomically and audited from first principles against governing equations, counterexample search, compiled oracles, and live primary publisher indices.

### 8.2 Six-Verdict Machine-Auditable Triage Schema

Every decomposed external moderation item `MC-i` MUST receive exactly one explicit verdict before any manuscript edit is performed:

| Verdict Tag | Definition & Mandatory Action |
| :--- | :--- |
| `CONFIRMED_REAL_DEFECT` | Independent proof, counterexample witness, or live calculation confirms the defect in the manuscript or formal companion. **Action:** Repair or withdraw the claim cleanly, log a permanent `NEG-*` / `ERR-*` entry, and elevate as a new edition (preserving frozen baselines per Rule 5). |
| `PARTIAL_SCOPE_GAP` | The core theorem holds under an omitted explicit hypothesis or narrowed parameter domain, or holds in one branch while failing in another. **Action:** State the exact missing hypothesis/branch dichotomy explicitly and exhibit the sharp boundary witness where it fails. |
| `UNPROVED_PROSE_ASSERTION` | External note raises an assertion without mathematical proof, counterexample, or specific theorem pointer, and independent testing shows the manuscript claim holds. **Action:** Retain the proved claim unchanged, record the independent verification witness in `AUDIT_INTAKE.md`, and note why the prose assertion failed to falsify it. |
| `REFUTED_MODERATOR_CLAIM` | External note asserts a mathematical falsehood or misreads a proved equation, directly refuted by a formal proof or explicit witness. **Action:** Retain the proved claim unchanged and document the explicit counter-proof in `AUDIT_INTAKE.md`. |
| `CITATION_VERIFIED` | Suggested prior-art reference is independently verified against live primary publisher/arXiv metadata and genuinely overlaps or contextualizes the manuscript. **Action:** Cite accurately with verified metadata and state clearly what is prior art vs. new contribution (obeying `Rule 12` / `S11`). |
| `CITATION_UNVERIFIED_OR_FABRICATED` | Suggested reference cannot be verified against primary indices, carries fabricated DOIs/arXiv IDs, or is mathematically unrelated. **Action:** Reject insertion into `references.bib` and log the verification trace in `AUDIT_INTAKE.md`. |

### 8.3 Symmetric Moderation Quality Metrics (`MQ-1`–`MQ-4`)

To systematically assess moderation quality across rounds and expose structural blind spots in both external review processes and internal `PRISMA-M` checklists, every moderation round recorded in `AUDIT_INTAKE.md` scores four objective metrics (`0`–`2` per axis, `0`–`8` composite):

- **`MQ-1` (Specificity):** `0` = vague global complaint; `1` = names theorem/section numbers; `2` = pinpoints exact equations, parameter values, or table entries.
- **`MQ-2` (Proof / Counterexample Witness Presence):** `0` = prose assertion only with zero mathematical witness; `1` = identifies the logical gap mechanism; `2` = supplies an explicit counterexample, closed-form contradiction, or formal derivation.
- **`MQ-3` (Citation Verifiability & Relevance):** `0` = unverified/fabricated or irrelevant reference; `1` = real reference with loose topical overlap; `2` = live-verified primary source with direct theorem-level overlap.
- **`MQ-4` (Scope & Attribution Accuracy):** `0` = conflates external deposit form/licenses or misstates author claims; `1` = accurate on manuscript claims with minor scope ambiguity; `2` = completely accurate separation of manuscript theorems, verification summary, and deposit metadata.

### 8.4 Mandatory Verification-Scope Honesty Tiers (`V1` / `V2` / `V3`) & Table-to-Oracle Parity (`I45`)

Every formal-verification ledger (`Table` in `.tex` and Section 3/5 of `AUDIT_INTAKE.md`) MUST stratify each machine-checked theorem into its literal deductive abstraction tier and NEVER misrepresent a lower tier as a full theorem proof:

- **`V1` (`Domain / Graph / Operator Level`):** Proved directly over canonical mathematical structures (e.g., finite simple graphs, cycle walks, Fréchet derivatives, dual annihilator submodules, matrix determinants) without passing the theorem's conclusion or a paper-specific unproved inequality as a hypothesis.
- **`V2` (`Combinatorial-Sequence / Structural Model Level`):** Proved universally over an explicit structural abstraction (e.g., arbitrary cyclic attachment sequences, telescoping potentials, or cut-constrained degree profiles) with the graph-to-sequence reduction stated explicitly in the manuscript proof.
- **`V3` (`Algebraic / Arithmetic Reduction Level`):** Proves closed-form identities, equivalence rewritings, lattice-point enumerations, or algebraic consequences over `ℕ` / `ℤ` / `ℝ`. **Hard Rule (`I45` / `G22`):** Passing an unproved domain inequality as a hypothesis to derive `False` via linear arithmetic is forbidden; every `V3` theorem MUST be labeled explicitly as an algebraic/arithmetic reduction rather than a domain-level discharge.
- **Zero-Drift `.tex`-vs-Oracle Table Parity:** Every integer cascade, lattice count, or experiment table in `.tex` MUST be cross-checked directly against independent exact computational verification with `0` manual transcription discrepancies.

---

## 9. Zero-Trust TeX/arXiv Source Security, Source-to-PDF Provenance, & Abstract-vs-Body Claims Audit *(Layer B Engineering Profile — `PRISMA-Math v1.2`, `I46`, `M6`–`M8`)*

Because TeX is Turing-complete and preprints are distributed across multiple compilers (`pdfLaTeX`, arXiv AutoTeX, Hexagon Math `pdfLaTeX`, and Typst mirrors), **`PRISMA-Math v1.2`** codifies four mandatory-by-construction engineering hardening invariants enforced mechanically in Layer B by `I46_TEX_SECURITY_ARXIV_AND_ABSTRACT_CONSISTENCY_GUARD` (`tests/intake_bot_rust`), `CI-3` / `CI-5` (`tests/integrity_lanes/lane_publication.py`), `M6`–`M8` (`tests/integrity_lanes/math_coherence.py`), `tests/build_hexagon_bundles.py`, and `LEGION V17`–`V20` (`tests/safety_rust`):

1. **TeX, BibTeX, `.bbl`, & arXiv Execution-Primitive / Obfuscation / Macro-Bomb Ban:**
   - Every active `.tex`, `figures/*.tex`, `references.bib`, `<main>.bbl`, Hexagon ZIP, and `*-arxiv.tar.gz` tarball MUST contain **zero** Turing-complete execution, file-I/O, obfuscation, or macro-bomb primitives: `\write18`, `\immediate\write`, LuaTeX execution (`\directlua` outside `\ifdefined\directlua`, `\latelua`, `\luaexec`), `\openin` / `\openout` / `\read` / `\newwrite` / `\newread` / `\closein` / `\closeout`, `\catcode` obfuscation, `\csname` / `\endcsname` dynamic command synthesis, `^^[0-9a-f]{2}` hex-escaped control sequences, `\special` / `\pdfliteral`, unsafe `\input` / `\include` (`|` pipe, `..` traversal, leading `/`, `~`), `\edef` / `\gdef` / `\xdef` / `\expandafter` / `\global\def` / `\long\def`, recursive `\def\<cmd>{...\<cmd>...}`, or ANY `\def\` hidden inside `.bib` / `.bbl` fields (`note`, `title`, `howpublished`).
2. **Source-to-PDF Equivalence & arXiv AutoTeX `.bbl` Contract (Zero "Dual-Truth" Packaging):**
   - Never ship a Typst-compiled PDF paired with an uncompiled or condensed `.tex` stub inside the same submission bundle. The canonical `paper/<main>.pdf` MUST be compiled directly from `paper/<main>.tex` with exact page-count and theorem parity.
   - **arXiv vs. Hexagon Packaging Parity (`NEG-E12`):** Every `*-arxiv.tar.gz` whose `.tex` calls `\bibliography{...}` MUST bundle its precompiled `<main>.bbl` (arXiv AutoTeX does not run `bibtex` on `.bib` submissions) and compile cleanly with `pdflatex -no-shell-escape` alone (`0` undefined citations, `0` warnings); every `*-hexagon.zip` MUST exclude `.bbl` and supply `references.bib`.
   - Every `\begin{figure}` environment MUST preserve a non-empty `\caption{...}` (no stripped captions during packaging), and any `fancyhdr` usage at `11pt`+ MUST declare `\headheight`.
3. **Automated Abstract-vs-Body Mathematical Claims & Planted-Value Audit (`M7`, `I46`):**
   - Every quantitative PRISMA 4-stage flow (`Identified -> Screened -> Eligible -> Included`) in `\begin{abstract}` MUST be monotonic and match `paper/references.bib` (`Included == .bib` entries) and `AUDIT_INTAKE.md` identically.
   - Every theorem-range or formal-scope claim (`Theorems 1--N`, `X Tier A / Y Tier B`, `V1/V2/V3`) in `\begin{abstract}` MUST match the exact theorem count and verification table rows in the body — preventing abstract-vs-body contradictions and arithmetic-proxy mislabeling (`V3` integer inequalities misrepresented as `V1`/`Tier A` structural proofs).
   - Every concrete witness graph named in prose (e.g., $C_6$, $H(\lambda, a)$, $G_8^{\mathrm{bridge}}$, $G_{12}^{\mathrm{dbl}}$) MUST be independently verified by exact compiled graph solvers AND/OR Tier `V1` formal proofs — never accepted from prose alone.
4. **Zero-Trust Cross-Session External Bundle Audit (`M6`–`M8`, `NEG-E50`):**
   - Any bundle, patch, or manuscript draft produced by another AI session or external contributor MUST undergo full zero-trust first-principles verification: recompute every reported table, count, graph witness, and stochastic/combinatorial number from scratch (watching explicitly for planted values, unverified edge sets, Tier-A/V1 proxy inflation, and false citation quarantines), preserve verified real catches as `ERR-*`/`NEG-*` repairs, and refute unproved or false claims with explicit formal witnesses.

---

## 10. Optional External Formalization Registry Protocol *(Layer B Engineering Profile — `PRISMA-Math v1.3`, `I47`, `L29`–`L30`)*

External formalization registration (e.g., **Palomar Registry**, **`Prove2.me`**, **Mathlib**, **Tau Ceti**, or Hexagon Math Section `04 Formalization`) remains **strictly optional**, platform-neutral, and evidence-gated (`Rule 1` / `NEG-E14` / `NEG-E30`). Whenever a `PRISMA-Math` workspace elects to stage or submit a Mathlib4 `Challenge.lean` / `Solution.lean` package to the Palomar Registry, **`PRISMA-Math v1.3`** enforces five Layer B mechanical and editorial integrity gates (audited across Rust `I47` in [`tests/intake_bot_rust/src/main.rs`](tests/intake_bot_rust/src/main.rs), Pure Lean 4.36.0 `L29`–`L30` in [`tests/palomar_bot_lean/PalomarBot.lean`](tests/palomar_bot_lean/PalomarBot.lean), and Python [`tests/palomar_audit.py`](tests/palomar_audit.py), aligned directly against `PalomarPolicy/CONTRIBUTING.md`):

1. **Immutable Commit & Repository-Root Licence Parity (`project.license` vs. `LICENSE`):**
   - Every submission pins an exact, pushed `40`-character lowercase Git commit SHA (never a mutable branch or tag) inside a checkout `<= 500 MiB` with `0` Git submodules, `0` Git LFS pointers, `0` symlinks, and `0` committed compiled artifacts (`.olean`, `.ilean`, `.o`, `.so`, `.a`, `.trace`).
   - Per `PalomarPolicy` §2.5, `project.license` in `formalization.yaml` MUST match the single conventional repository-root `LICENSE` file literally (`MIT` in Morpheus, while individual new `.lean` source files retain their `Copyright (c) 2026 Ergentics LLC. All rights reserved.` / `SPDX-License-Identifier: Apache-2.0` headers and disclose both transparently in `acknowledgements` and `README.md`).
2. **Schema-Valid `formalization.yaml` v0.4 Provenance, `sources[].type`, & Zero-Overclaim Alignment:**
   - Every `sources[]` entry declaring a `type` MUST use a valid `PalomarPolicy` §3.2 enumerated value: `paper`, `book`, `web discussion`, `folklore`, `original-proof`, or `other` (forbidding invalid `"preprint"`). Source lists MUST satisfy the mutually exclusive `original` (`type: original-proof` + `relationship: other`) vs. `source-based` (at least one `formalizes` / `adapts` / `independently-proves`) origin contract.
   - `project.authors` and `project.responsible_maintainers` list humans only (Leiden Declaration); AI assistance belongs exclusively in `automation.methods` and narrative notes.
   - Prior or independent Lean developments MUST be separated from mathematical sources under `related_formalizations` (`builds-on`, `adapts`, `independent`, `supersedes`, `other`).
   - Pre-submission `review.status` MUST be honest (`self-assessed`, `author-verified`, or `unchecked` — never implying unperformed independent third-party review).
   - `alignment.statements` and `fidelity.divergences` MUST honestly separate completely proved statements (`proved`) from model-bridged `V2`/`V3` or step-level formalizations (`partial`), matching `AUDIT_INTAKE.md` counts (`M/N proved`, `K/N partial`) 1-to-1 (`I30` / `I47`).
3. **Minimal-Cone, Self-Documenting `Challenge.lean` & Manifest Parity:**
   - Every `Challenge.lean` helper definition and every compared declaration in `comparator.json` MUST carry a concise mathematical docstring (`/-- ... -/`) and obey the hard Palomar caps (`<= 1,000` lines, `<= 100 KiB`; `<= 10,000` lines repo-wide with `module` header).
   - `Challenge.lean` MUST keep a minimal Mathlib import cone (forbidding unnecessary `public import Mathlib.Tactic` bloat so Verso HTML renders well below `8 MiB` and the trusted statement surface stays auditable).
   - `lake-manifest.json` MUST match `lakefile.toml`'s package `name`, pin every Git dependency to a credential-free public `https://github.com/owner/repo` URL and `40`-hex SHA, and match the resolved Mathlib revision's `lean-toolchain` identically.
4. **Sandboxed Multi-Kernel Replay & Live MetaM Anti-Vacuity (`lake comparator` + Gate `F8`):**
   - Execute `lake comparator` inside `bwrap --clearenv --unshare-net` verifying `100%` of `theorem_names` through Lean's kernel plus independent checkers (`con-ron` required / `con-leche` fallback, and advisory `nanoda_bin`), paired with live `Lean.collectAxioms` (`<= {propext, Classical.choice, Quot.sound}`, `0 sorryAx`, `0 Lean.ofReduceBool`) and dual-language Gate `F8` MetaM anti-vacuity/cone-purity (`0` unused propositional hypotheses).
5. **Two-Phase Optional Registration Gate (`Hexagon Section 04` Synchronization):**
   - **Phase 1 (Staged / Pre-Registration or Withdrawn):** Keep `palomar_id: null` in `data/zenodo/paper_dois.json` and Hexagon Section `04 Formalization` left **empty** (`NEG-E14` / `NEG-E30`); if electing to submit to Palomar, generate the exact form packet via `python3 -W error tests/palomar_audit.py --palomar-packet <pkg>`. If a submission is withdrawn or evaluated on an alternative platform (e.g., `Prove2.me`), record that withdrawal honestly in `AUDIT_INTAKE.md` without altering frozen manuscripts.
   - **Phase 2 (Post-Acceptance Lock):** Triage any external editorial findings under `PRISMA-Math` §8 zero-trust rules; ONLY **after** an allowlisted external host (`Mathlib`, `Palomar`, `Prove2.me`, `Tau Ceti`) merges and assigns a permanent identifier, record that identifier in `data/zenodo/paper_dois.json` and `AUDIT_INTAKE.md`, and optionally populate Hexagon Section `04 Formalization`.

---

## 11. Research-vs-Engineering Hygiene & Zero Tooling-Jargon Bundling (`PRISMA-Math v1.4`, `I48`, `B27`, `NEG-E53`)

A core failure mode in AI-assisted formal-mathematics publishing is **architecture-to-research bleed**: conflating the software-engineering security/verification harness that *audits* a paper with the mathematical research manuscript *itself* (`G26` / `NEG-E53`). **`PRISMA-Math v1.4`** establishes a hard structural firewall separating two strictly distinct layers:

| Layer | Scope & Artifacts | Allowed Content | Strictly Forbidden Content |
| :--- | :--- | :--- | :--- |
| **Layer A — Pure Mathematical Research & Tool-Agnostic `PRISMA-Math` Standard** | Research monographs (`paper/*.tex`, `paper/figures/*.tex`, `paper/*.pdf`), `PRISMA-Math` checklist §§1–8, and academic citations | Definitions, governing equations, theorems, self-contained proofs, explicit counterexamples, exact numerical/combinatorial tables, pure-vector mathematical figures, honest `V1`/`V2`/`V3` scope stratification, literal logical axioms (`propext`, `Quot.sound`, `Classical.choice`, zero `sorry`), and verified primary references | Verification-harness jargon (`six-plane`, `6-plane`, `four-plane`, `4-plane`, `multi-plane`, `Planes 1–6`, `compiled verifiers`, `isolated sandbox`, `sealed constructive kernel`, `zero-trust`, `TeX/BibTeX source audit`, `pull request #`, `adversarial negative controls (T1..)`), PRNG/hash names (`SplitMix64`, `FNV-1a`, `seam hash`, `seam digest`), checker/container tooling (`bwrap`, `lake comparator`, `nanoda`, `con-ron`), raw Lean/code type syntax (`SimpleGraph (`, `List (Fin`), repository URLs, or hardcoded license strings |
| **Layer B — Tool-Specific Engineering, Security, & Optional Registry Profile** | Repository governance (`MORPHEUS.md`, `LEGION.md`), workspace audit ledgers (`AUDIT_INTAKE.md`), compiled verifiers, CI security gates (`CI-16`), and optional external registry packets (§§9–10) | Multi-language compiler flags, Python-shaped AI sabotage defenses (`CI-16 v2.1.0`), `LEGION 24/24` matrices, keyed `SplitMix64`+`FNV-1a64` seam receipts, `bwrap` sandbox logs, 3-kernel comparator output, and optional registry metadata (`Palomar`, `Prove2.me`, `Mathlib`, `Tau Ceti`) | Never injected back into Layer A mathematical prose or allowed to alter frozen Rule-5 manuscripts |

### Mechanical Enforcement (`I48` + `B27`, Zero Retrofitting of Frozen/Published Papers)

1. **`I48_RESEARCH_VS_ENGINEERING_HYGIENE_GUARD` (`tests/intake_bot_rust`):** Verifies that `PRISMA-M.md` preserves Section 11 (`Layer A` vs. `Layer B` separation) and cleans Section 7.2 of PRNG/hash/checker directives, and rejects all verification-engineering, DevOps, sandbox, PRNG-hash, and Lean-syntax jargon inside every **new or elevated** `PRISMA-Math v1.4+` `.tex` manuscript and standalone vector figure (`PRE_I48_PUBLISHED_EXEMPT` locks the `6` pre-`v1.4` already-published manuscripts read-only per `Rule 5` with a strictly non-expanding ratchet `<= 6`).
2. **`B27_RESEARCH_VS_ENGINEERING_JARGON_IN_MANUSCRIPT` (`tests/pr_bot_rust`):** Enforces the exact same zero-jargon firewall diff-scoped on every newly added or edited `.tex` / `figures/*.tex` / `.typ` manuscript outside `cleanroom/` in every future PR (`0` exemptions on new manuscript edits).
3. **Platform-Neutral Formalization Stance:** External formalization platforms (`Palomar`, `Prove2.me`, `Mathlib`, `Tau Ceti`) remain strictly optional Layer B submission targets; no research manuscript may be burdened with platform-specific staging jargon (`staged (unregistered)`, checker names, or PR numbers).


