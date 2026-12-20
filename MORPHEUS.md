# MORPHEUS.md — Foundation Integrity & Modernized Paper Intake/Reconciliation Standard

Canonical operational blueprint for **Morpheus**'s six-language verification foundation, Sovereign Bot Fleet, and end-to-end paper intake, backlog graduation, and Hexagon Math / Zenodo / Palomar release pipeline.

> **Companion Governance Docs:** [`AGENTS.md`](AGENTS.md) (Rules 1–12), [`GEMINI.md`](GEMINI.md) (`[G4N]` agent execution contract), [`METHODOLOGY.md`](METHODOLOGY.md) (Correspondence Principle & `D/R/P/Seam`), [`POLICY.md`](POLICY.md) (attribution, licensing, §5.7 editorial ceilings), [`ARCHITECTURE.md`](ARCHITECTURE.md) (system layout), [`SAFETY_LEDGER.md`](SAFETY_LEDGER.md) (`CI-16`), and [`NEGATIVES.md`](NEGATIVES.md) (permanent negative-result registry).

---

## 1. Foundation Integrity Architecture (Live Baseline)

Morpheus enforces mathematical, computational, and formatting integrity mechanically across **six languages**, **nine Sovereign Bots (`128/128` adversarial traps)**, **sixteen repository-wide CI gates (`CI-1`–`CI-16`)**, and a **five-level Security Lattice (`L0`–`L4`)**:

| Pillar | Live Mechanism | Enforced Scope |
| :--- | :--- | :--- |
| **Six-Language Forbid-Unsafe & Threat Sweep (`CI-16`)** | [`tests/unsafe_audit.py`](tests/unsafe_audit.py) ↔ Pure Rust [`tests/safety_rust/`](tests/safety_rust/) ↔ [`lattice/`](lattice/) ↔ Lean [`tests/safety_lean/`](tests/safety_lean/) ↔ C++20 [`tests/safety_cpp/`](tests/safety_cpp/) | `29` zero-crate Rust Ed. 2024 crates, `26` Lean 4.36.0 projects (`140` `.lean` files), `34` C++20 files (`26` zero-ptr + `8` quarantined), `16` Pure Swift 6.4 (`SE-0458`), `3` Pure Java 21, `42` maintained Python 3.12 (`-W error`), `15/15` traps, `S11_MODEL_ALLOWLIST` |
| **Sovereign 9-Bot Fleet (`morpheus-bot-health`)** | [`tests/bot_health_rust/`](tests/bot_health_rust/) orchestrating `pr_bot_rust` (`14`), `intake_bot_rust` (`26`), `release_bot_cpp` (`8`), `integrity_cpp` (`8`), `proof_sound_cpp` (`16`), `ramanujan_java` (`10`), `cve_watchdog_py` (`8`), `palomar_bot_lean` (`26`), `core_thesis_swift` (`12`) | **`128/128` traps (`100%` TPR / `0%` FPR)**, `10/10` rule-consistency invariants (`RC1`–`RC10`), `100%` 2-run bit-exact stdout determinism |
| **16-Gate Content Integrity (`CI-1`–`CI-16`)** | [`tests/content_integrity_audit.py`](tests/content_integrity_audit.py) | `27/27` Data Model `MANIFEST.sha256` (`CI-1`), `PROVENANCE.md` SHA-256 inventory (`CI-2`), `14/14` neutral `0/0` arXiv bundles (`CI-3`), PNG/PDF metadata privacy (`CI-4`), LaTeX/BibTeX & `§5.7` editorial (`CI-5`), Markdown links (`CI-6`), Lean static trust (`CI-7`), ledgers (`CI-8`), Code/Data separation (`CI-9`), `13/13` frozen baseline locks (`CI-10`), `48` cross-paper seams (`CI-11`), Universal Lexicon (`CI-12`), workflows/releases/DOIs (`CI-13`), formalization/Palomar/TauCeti (`CI-14`), 5-language Correspondence (`CI-15`), 7-plane safety (`CI-16`) |
| **Formal Soundness & 3-Kernel Verification** | Dual-language Python + Rust Gate `F8` (`tests/formalization_audit.py`, `tests/formalization_rust/`) + `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net`) | Live `Lean.collectAxioms`, `Meta.forallTelescope` anti-vacuity, `ci.value? (allowOpaque := true)` opaque-`sorryAx` detection, `ci.isAxiom` 3-axiom whitelist (`25/25` live MetaM traps across `5/5` Mathlib4 Palomar packages) |
| **First-Party Prover & Proof OS** | Apache-2.0 [`morpheus/`](morpheus/) (`.mph` LCF kernel, `28/28` traps + `proof_soundness_torture` `51` forged `AutoPlan` + `42` paired real/fake + `500`-pair fuzzer) & [`lattice/`](lattice/) (`L0`–`L4` CAS Merkle sealing + ELF64 `--audit-elf-freestanding`) | Independent offline certificate verification with zero external crates or third-party AI backends |

---

## 2. Modernized 6-Stage Paper Intake & Backlog-Graduation Pipeline

This replaces legacy Python-only intake workflows with the **Zero-Waiver, Compiled-Core, Visual-TikZ, Hexagon-Ready** standard validated on Paper #17 (`v1.9.4`, `hexagon:2612.01910v2`) and Horizon Synthesis Piece II (`v1.10.2`, `hexagon:2612.02569`). Apply it identically to **new cleanroom intakes** and **backlog paper graduations** (Horizon Synthesis Piece III, `PC-III`–`PC-VII`):

### Stage 1 — Cleanroom Lock / Backlog Assessment (`Assess & Diagnose`)
1. **New intake:** Copy incoming manuscript/bib/figures verbatim into `papers/<slug>/cleanroom/` (frozen forever per Rule 5) and lock SHA-256 hashes in [`PROVENANCE.md`](PROVENANCE.md).
2. **Backlog graduation:** Verify frozen baselines (`CI-10`) remain untouched; audit the existing `v0.x` manuscript, bibliography, figures, and simulator claim-by-claim.
3. **Write / update `papers/<slug>/AUDIT_INTAKE.md`** listing every theorem, numerical table, citation, and open question (`VERIFIED`, `NARROWED`, `CORRECTED`, `REFUTED`, `OPEN`), logging every discrepancy or scope boundary in [`NEGATIVES.md`](NEGATIVES.md) with a unique `NEG-*` ID.
4. **Zero-Degradation Cleanroom Reconciliation Floor:** Reconciling any `cleanroom/` manuscript into `paper/` must strictly **elevate** — never weaken, strip, or dilute — the cleanroom source's depth, physical/historical background, worked derivations, and domain rigor. Every verified cleanroom claim, table, and regime boundary must either be carried forward in full with sharper proofs and human-readable explainers or explicitly superseded with its logged `NEG-*` resolution; never lapse into a terse summary memo or minimum-passing-bar baseline.

### Stage 2 — Compiled Multi-Plane Verification Core (`D / R / P / Seam`)
Build independent first-principles verifiers with **zero shared cached data**. **Every new source file across all six languages MUST carry the immutable `Ergentics LLC` Apache-2.0 header** (`Copyright (c) 2026 Ergentics LLC. All rights reserved. / Released under Apache License 2.0 as described in the file LICENSE-APACHE. / SPDX-License-Identifier: Apache-2.0`):
1. **Rust Edition 2024 (`papers/<slug>/rust/`):** Zero external crates, `#![forbid(unsafe_code, deprecated, non_ascii_idents)]`, implementing exact arithmetic/ODE/spectral/geometric checks, `R-Type` global invariants & fault injection, `P-Type` calibration/RCTs, and keyed `SplitMix64` + `FNV-1a64` seam receipts.
2. **Freestanding C++20 (`papers/<slug>/cpp/fenv_oracle.cpp`):** Zero heap, zero raw pointers (use `std::span`/`std::array`), `<cfenv>` outward-rounded interval verification, dual-compiler clean (`g++` = `clang++` = live `ASan+UBSan`, `0` banned ELF64 symbols via `lattice --audit-elf-freestanding`), matching the Rust `SplitMix64` seam digest bit-for-bit.
3. **Optional Additional Planes:** Pure **Swift 6.4** (`-O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety`), Pure **Java 21** (`StrictMath` + `BigInteger`), and existing **Python 3.12** (`-W error --check-only`) retained as a differential check.
4. **Data Model Separation (`papers/<slug>/data/`):** Store calibration JSONs exclusively under `data/` with a repo-root-relative `MANIFEST.sha256` (`CI-1`, `CI-9`).

### Stage 3 — Machine-Checked Formalization (Pure Lean 4.36.0 & Optional Mathlib4)
1. **Pure Lean 4.36.0 (`papers/<slug>/lean/`):** Universally quantified algebraic/geometric/interval/combinatorial theorems with zero Mathlib, immutable **Ergentics LLC Apache-2.0** SPDX header, `module` header, `-DwarningAsError=true -DautoImplicit=false`, `0 sorryAx`, `0 Lean.ofReduceBool`, and `#print axioms` audit (prefer choice-free `[propext]` / `[propext, Quot.sound]`).
2. **Mathlib4 `v4.36.0` Companion (`papers/<slug>/formalization/`, when warranted by calculus/ODE/measure/PDE theorems or Palomar targeting):**
   - Pin `lake-manifest.json` byte-identically to the existing Mathlib4 `v4.36.0` packages; stamp immutable **Ergentics LLC Apache-2.0** SPDX headers on every formalization file.
   - Keep every Lean module `<= 1,250` lines; expose standalone Mathlib4-only `Challenge.lean`, zero-`sorry` `Solution.lean`, `Audit.lean`, `formalization.yaml` (`v0.4`, allowlisted models only), and `comparator.json`.
   - Verify live via `morpheus-palomar-bot`, 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap`), and dual-language live Gate `F8`.

### Stage 4 — Zero-Waiver `%PDF-1.4`, Visual TikZ (`I21`–`I24`), & *Music in Numbers* Editorial Standard
1. **Two-Track Quality Separation (Never Let Palomar Weaken Publication Quality):**
   - **Track A — Publication Monograph (Hexagon Math / Zenodo):** Optimized for human mathematicians, physicists, and engineers, adopting and improving upon **Paper #16 (*Music in Numbers*)** as the editorial floor:
     - **Depth & Pacing (`12–16 pp` target):** Rich end-to-end historical, physical, and mathematical background; clear conceptual intuition *before* dense equations; explicit step-by-step **Worked Examples** with concrete numbers; curated **Open Research Frontiers** table; verified bibliography through **2026**; zero internal repo/CI/audit jargon in the main prose.
     - **Clean Provenance Isolation:** Place author/AI-assistance provenance and multi-plane verification receipts cleanly in a dedicated *Provenance & Verification* section/appendix without cluttering scientific theorems.
   - **Track B — Formal Proof / Palomar Package (`formalization/` / `lean/`):** Optimized for kernel soundness, universal quantification, and 3-kernel verification. **Track B constraints must NEVER compress, strip, or weaken the narrative, background, or pedagogical depth of Track A.**
2. **Scholarly Title, Abstract & Literature (`POLICY.md §5.7` & `CI-12`):**
   - Sole author `Ergentics`; valid MSC 2020 codes; `<= 10` keywords; title `<= 16` words & `<= 120` chars; abstract `<= 250` words, `<= 2` paragraphs, zero internal repo/CI/PRNG jargon (`I17`), zero custom preamble macros inside `\begin{abstract}` (`I22`).
   - Curated, verified pure-ASCII BibTeX bibliography covering classical foundations and recent literature through **2026**; zero unresolved citations or unused entries (`CI-5`).
   - Honest literal `#print axioms` disclosure and clean AI-assistance attribution in *Provenance & Verification*.
3. **Zero-Collision Auto-Sizing TikZ Figures (`morpheus-intake-bot` `I21`):**
   - Never draw hardcoded `\draw[rounded corners] rectangle` boxes around unconstrained `\node` text — use styled auto-sizing `\node[draw=..., rounded corners=..., text width=...]` or `\usetikzlibrary{fit}`.
   - Constrain every multi-column bracket caption with explicit `text width=`; leave clear vertical separation between axis tips and panel titles; place callouts strictly in open whitespace.
   - Compile every standalone figure to strict `%PDF-1.4` (`0` `/ObjStm`, `0` `/OpenAction`, `0` PDF transparency, `0` local paths) and **visually inspect every compiled figure PDF** before committing.
4. **Balanced Zero-Waiver `%PDF-1.4` Monograph & Companions (`I23`–`I24`):**
   - `pdfLaTeX`-only compatible source (guard `\pdfminorversion`/`\pdfobjcompresslevel`/`\pdfinfo` with `\ifdefined...`); zero `.lean` files in TeX/Hexagon ZIPs.
   - Compile cleanly across both `pdflatex` + `bibtex` (3 post-BibTeX convergence passes) and `lualatex`: **`0` warnings, `0` overfull hboxes, `0` underfull hboxes (`max=0`), `0` waivers**, balanced page density (no near-blank trailing pages).
   - Sync the 1-to-1 GFM mirror (`.md`) and deterministic Typst companion (`.typ`, `0` `.svg`).

### Stage 5 — Packaging, Canonical Hexagon Submission Block, & Ledger Sync
1. Rebuild neutral `0/0` uid/gid deterministic arXiv bundle (`papers/<slug>/arxiv/*.tar.gz`) with byte-exact parity against `paper/` (`CI-3`).
2. Verify deterministic Hexagon ZIP and emit the **Canonical Hexagon Submission Block** (Title, Authors, Primary/Cross-List Subject, MSC 2020, Keywords, Abstract, **Provenance Statement**, Upload Asset + SHA-256, and live Pre-Submit Checklist):
   ```bash
   python3 -W error tests/build_hexagon_bundles.py --self-test --compile-check
   python3 -W error tests/build_hexagon_bundles.py --hexagon-packet <slug>
   ```
3. Sync `data/zenodo/paper_dois.json` (+ `MANIFEST.sha256`), `CITATION.cff`, `README.md`, `papers/README.md`, `papers/<slug>/README.md`, `SAFETY_LEDGER.md` (`--write-md`), `PROVENANCE.md` (every SHA-256 row + audit-trail row), and `CHANGELOG.md`.

### Stage 6 — Zero-Retrospective-Fail PR & Atomic Immutable Release (`Rule 11` & `NEG-E11`)
1. Run the full preflight in [`GEMINI.md`](GEMINI.md) §4 (`16/16` `content_integrity_audit.py`, `morpheus-safety-rust`, `morpheus-intake-bot --audit-all`, `morpheus-bot-health`, `morpheus-pr-bot --check-body` `0 findings`, split PRs if `+added > 5,000` lines).
2. Open PR, wait for all GitHub Actions checks green, squash-merge to `main`, and sync local `main`.
3. Cut the versioned immutable GitHub release safely via `--draft` + `gh workflow run release-assets.yml -f tag=vX.Y.Z` (never publish an empty non-draft release), confirm `isDraft: false` and all `3N + 1` assets attached, then submit to Hexagon Math and lock `hexagon:YYMM.NNNNNvN` (+ optional Zenodo DOI) in a follow-up lock PR.

---

## 3. Canonical Hexagon Math Submission Block & Pre-Submission Checklist

Every Hexagon Math submission MUST be handed to the maintainer in this exact copy-pasteable block style (generated deterministically by `python3 -W error tests/build_hexagon_bundles.py --hexagon-packet <slug>`) so no field or provenance disclosure is ever lost at submission time:

```text
=== HEXAGON MATH SUBMISSION CARD: <Paper Label> ===

[UPLOAD ASSET]
File      : <slug>-hexagon.zip (<bytes> bytes, <N> files)
Release   : https://github.com/Ergentics1/Morpheus/releases/tag/vX.Y.Z
SHA-256   : <64-hex-sha256>

[TITLE]
<Clean <= 16-word, <= 120-char title>

[AUTHORS]
Ergentics

[SUBJECTS & CLASSIFICATION]
Primary   : <Hexagon / arXiv primary subject>
Cross-List: <Hexagon / arXiv cross-list subject(s)>
MSC 2020  : <Primary ...; Secondary ...>

[KEYWORDS]
<comma-separated <= 10 keywords>

[ABSTRACT] (<= 250 words, MathJax web-ready, 0 custom macros)
<Clean Unicode + $...$ MathJax abstract>

[PROVENANCE STATEMENT]
Sole human author: Ergentics. Research synthesis, multi-plane verification,
and manuscript preparation were assisted by Gemini 4 Neon ([G4N]) under the
Morpheus open-source verification workflow (https://github.com/Ergentics1/Morpheus).
All numerical results, interval enclosures, and formal proofs are independently
reproduced from first principles across compiled/formal planes (zero cached
assertions, zero sorryAx, literal Lean 4 #print axioms disclosed in manuscript).
Code: MIT OR Apache-2.0; Manuscript & Data: CC BY 4.0.
```

### 10-Point Hexagon Math Pre-Submission Checklist
1. [ ] **Editorial Depth (Track A / *Music in Numbers* floor):** Full end-to-end physical/historical background, conceptual explainers before formulas, worked numerical examples, and an Open Research Frontiers table (`12–16 pp`, zero internal repo jargon in main prose).
2. [ ] **Literature Recency through 2026:** Verified primary-source peer-reviewed references spanning classical foundations through **2026**; `0` unresolved citations, `0` unused `.bib` keys (`CI-5`).
3. [ ] **Title & Abstract (`POLICY.md §5.7` & `I22`):** Title `<= 16` words & `<= 120` chars; abstract `<= 250` words, `<= 2` paragraphs, `0` custom preamble macros, `0` internal repo/audit jargon, MathJax verified via `--hexagon-packet`.
4. [ ] **Zero-Unsafe `%PDF-1.4` Hygiene:** Monograph and every standalone figure are `%PDF-1.4` with `0` `/ObjStm`, `0` `/OpenAction` (`pdfstartview=`), `0` PDF transparency (`transp=0`), `0` SVG, `0` local path/metadata leaks.
5. [ ] **Visual Page-by-Page & Figure Audit:** Every compiled standalone TikZ figure PDF and every monograph page visually inspected via `view_file` (zero overlapping labels, zero clipped axes, balanced page density).
6. [ ] **Dual-Engine Zero-Waiver Compile:** `pdflatex+bibtex` (3 passes) and `lualatex` both exit `0` with `0` warnings, `0` overfull hboxes, `0` underfull hboxes (`max=0`).
7. [ ] **Multi-Plane Compiled & Formal Verification:** Independent Rust Ed. 2024 + Freestanding C++20 `<cfenv>` (0-bit seam, `g++`=`clang++`=`ASan+UBSan`, `0` banned ELF64 symbols) + Pure Lean 4.36.0 (`0 sorryAx`, literal `#print axioms`) all green in CI.
8. [ ] **Provenance Statement Included:** Honest sole-author + `[G4N]` AI-disclosure + open-source repository/verification provenance statement present in both the manuscript and the Hexagon Submission Card.
9. [ ] **Deterministic Hexagon ZIP & TeX Live 2025 Safe-PDF Validated:** `build_hexagon_bundles.py --diagnose <slug>` and `--hexagon-packet <slug>` pass with `0` errors (`0` `.lean` files inside ZIP, `0` ISO 32000-1 duplicate PDF keys — never combine `\pdfinfo{...}` with `hyperref` [`I25`] — and `\usepackage[expansion=false]{microtype}` [`I26`]).
10. [ ] **Immutable GitHub Release Verified (`Rule 11` / `NEG-E11`):** Published via `--draft` + `release-assets.yml`, `isDraft: false`, all `3N + 1` assets + `SHA256SUMS.txt` attached and matching ZIP SHA-256.

---

## 4. Backlog Paper Graduation Queue (Hexagon Math 5/Day Pipeline)

Eight of fourteen canonical manuscripts are live on **Hexagon Math** (`#01`, `HS-I`, `HS-II` [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569), `#08`, `#14`, `#15`, `#16`, `#17`), and **Horizon Synthesis Piece III (`HS-III`, `piece3-nullcone-tuft-hagedorn`)** is graduated to **5-plane Zero-Waiver + `v1.11.0` `%PDF-1.4` Hexagon-ready monograph** (`16 pp`, `47` refs `1884–2026`). The remaining **5 backlog manuscripts** queued for *Music in Numbers* editorial depth + visual-TikZ `%PDF-1.4` + Hexagon graduation are:

| Priority | Canonical Paper (`data/zenodo/paper_dois.json` slug) | Workspace Path | Current Baseline | Upgrade Target for Hexagon Graduation |
| :---: | :--- | :--- | :--- | :--- |
| **1 (Ready)** | **Horizon Synthesis Piece III** (`piece3-nullcone-tuft-hagedorn`) | [`papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/`](papers/horizon_synthesis/piece3_nullcone_tuft_hagedorn/) | **`v1.11.0` Graduated** (5-plane Zero-Waiver, `16 pp`, `47` refs) | Ready for Hexagon upload & standalone Zenodo DOI mint |
| **2 (Next)** | **Paper PC-III** (`triadic-3adic-frontier`) | [`papers/triadic_3adic_frontier/`](papers/triadic_3adic_frontier/) | `v0.8.0` (4-plane) | *Music in Numbers* editorial pass + visual-TikZ `%PDF-1.4` + 2026 refs + Hexagon Submission Card |
| **3** | **Paper PC-IV** (`arithmetic-frontiers-closure`) | [`papers/arithmetic_frontiers_closure/`](papers/arithmetic_frontiers_closure/) | `v0.9.0` (4-plane) | *Music in Numbers* editorial pass + visual-TikZ `%PDF-1.4` + 2026 refs + Hexagon Submission Card |
| **4** | **Paper PC-V** (`realquad-x02116-deg8`) | [`papers/realquad_x02116_deg8/`](papers/realquad_x02116_deg8/) | `v1.0.0` (4-plane) | *Music in Numbers* editorial pass + visual-TikZ `%PDF-1.4` + 2026 refs + Hexagon Submission Card |
| **5** | **Paper PC-VI** (`triadic-open-frontiers`) | [`papers/triadic_open_frontiers/`](papers/triadic_open_frontiers/) | `v1.2.0` (4-plane) | *Music in Numbers* editorial pass + visual-TikZ `%PDF-1.4` + 2026 refs + Hexagon Submission Card |
| **6** | **Paper PC-VII** (`even-primitive-octic-closure`) | [`papers/even_primitive_octic_closure/`](papers/even_primitive_octic_closure/) | `v1.3.0` (4-plane) | *Music in Numbers* editorial pass + visual-TikZ `%PDF-1.4` + 2026 refs + Hexagon Submission Card |
