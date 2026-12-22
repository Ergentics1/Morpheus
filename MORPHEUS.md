# MORPHEUS.md — Foundation Integrity & Modernized Paper Intake/Reconciliation Standard

Canonical operational blueprint for **Morpheus**'s six-language verification foundation, Sovereign Bot Fleet, and end-to-end paper intake, backlog graduation, and Hexagon Math / Zenodo / Palomar release pipeline.

> **Companion Governance Docs:** [`AGENTS.md`](AGENTS.md) (Rules 1–12), [`GEMINI.md`](GEMINI.md) (`[G4N]` agent execution contract), [`LEGION.md`](LEGION.md) (isolation charter & `16/16` clean-room matrix), [`SKILLS.md`](SKILLS.md) (gap taxonomy & precision skillbook), [`METHODOLOGY.md`](METHODOLOGY.md) (Correspondence Principle & `D/R/P/Seam`), [`POLICY.md`](POLICY.md) (attribution, licensing, §5.7 editorial ceilings), [`ARCHITECTURE.md`](ARCHITECTURE.md) (system layout), [`SAFETY_LEDGER.md`](SAFETY_LEDGER.md) (`CI-16`), [`ZFC_EGRESS_LEDGER.md`](ZFC_EGRESS_LEDGER.md) (`E0`–`E7`, `I32`–`I36`, `B19`–`B23`), and [`NEGATIVES.md`](NEGATIVES.md) (permanent negative-result registry).

---

## 1. Foundation Integrity Architecture (Live Baseline)

Morpheus enforces mathematical, computational, and formatting integrity mechanically across **six languages**, **sixteen Sovereign Bots (`258/258` adversarial traps)**, **sixteen repository-wide CI gates (`CI-1`–`CI-16`)**, and a **five-level Security Lattice (`L0`–`L4`)**:

| Pillar | Live Mechanism | Enforced Scope |
| :--- | :--- | :--- |
| **Six-Language Semantic Capability & Forbid-Unsafe Audit (`CI-16` `v2.0.0`)** | [`tests/unsafe_audit.py`](tests/unsafe_audit.py) ↔ Pure Rust [`tests/safety_rust/`](tests/safety_rust/) ↔ [`lattice/`](lattice/) ↔ Lean [`tests/safety_lean/`](tests/safety_lean/) (`24/24` theorems `s01`–`s24`) ↔ C++20 [`tests/safety_cpp/`](tests/safety_cpp/) | `38` zero-crate Rust Ed. 2024 crates (`123` `.rs`), `34` Lean 4.36.0 projects (`183` `.lean` files), `42` C++20 files (`34` zero-ptr + `8` quarantined), `16` Pure Swift 6.4 (`SE-0458`) + `4` ABI, `3` Pure Java 21, `47` maintained Python 3.12 (`-W error`), `0` `.sh`, `17/17` traps (lexical code-vs-literal segmentation, proved-unsafe capability sinks, `0` blind auditor skips, `0` `concat!` obfuscation), `LEGION` `16/16` clean-room matrix, cross-language dynamic-loading bans, `S11_MODEL_ALLOWLIST` |
| **Sovereign 16-Bot Fleet (`morpheus-bot-health`)** | [`tests/bot_health_rust/`](tests/bot_health_rust/) orchestrating `pr_bot_rust` (`24`, `B01`–`B24`), `intake_bot_rust` (`38`, `I01`–`I38`, `ZFC E0`–`E7`), `megatheorem_bot_rust` (`18`, `MT01`–`MT18`), `zfc_redblue_fuzz_rust` (`16`, `ZF01`–`ZF16`), `celestial_spectral_rust` (`19`), `spectral_wave_lum_rust` (`18`), `release_bot_cpp` (`8`), `integrity_cpp` (`8`), `proof_sound_cpp` (`16`), `celestial_spec_cpp` (`9`), `swl_cpp` (`12`), `zfc_redblue_fuzz_cpp` (`16`, `0`-bit Rust parity), `ramanujan_java` (`10`), `cve_watchdog_py` (`8`), `palomar_bot_lean` (`26`), `core_thesis_swift` (`12`) | **`258/258` traps (`100%` TPR / `0%` FPR)**, `14/14` rule-consistency invariants (`RC1`–`RC14`), `morpheus.verdict.v1` RFC 8259 JSON, `100%` 2-run bit-exact stdout determinism |
| **16-Gate Content Integrity (`CI-1`–`CI-16`)** | [`tests/content_integrity_audit.py`](tests/content_integrity_audit.py) | `33/33` Data Model `MANIFEST.sha256` (`CI-1`), `PROVENANCE.md` SHA-256 inventory (`CI-2`), `18/18` neutral `0/0` arXiv bundles (`CI-3`), PNG/PDF metadata privacy (`CI-4`), LaTeX/BibTeX & `§5.7` editorial (`CI-5`), Markdown links (`CI-6`), Lean static trust (`CI-7`), ledgers (`CI-8`), Code/Data separation (`CI-9`), three-tier [`data/baselines/baseline_registry.json`](data/baselines/baseline_registry.json) (`13/13` locks, `CI-10`), `54` cross-paper seams (`CI-11`), Universal Lexicon (`CI-12`), workflows/releases/DOIs (`CI-13`), formalization/Palomar/TauCeti (`CI-14`), 5-language Correspondence (`CI-15`), 7-plane semantic safety (`CI-16` `v2.0.0`) |
| **Formal Soundness & 3-Kernel Verification** | Dual-language Python + Rust Gate `F8` (`tests/formalization_audit.py`, `tests/formalization_rust/`) + `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net`) | Live `Lean.collectAxioms`, `Meta.forallTelescope` anti-vacuity, `ci.value? (allowOpaque := true)` opaque-`sorryAx` detection, `ci.isAxiom` 3-axiom whitelist (`40/40` live MetaM traps across `8/8` Mathlib4 Palomar packages) |
| **First-Party Prover & Proof OS** | Apache-2.0 [`morpheus/`](morpheus/) (`.mph` LCF kernel, `42/42` traps incl. `L4_Sealed` human `author`, APA 7th/PRISMA 2020, lexer prompt-injection & dynamic-load blocks, & [`morpheus/src/zfc_fuzz.rs`](morpheus/src/zfc_fuzz.rs) `--zfc-red-blue-fuzz`) & [`lattice/`](lattice/) (`14/14` traps, `L0`–`L4` CAS Merkle sealing, `--audit-env` cloud/loader hygiene, & ELF64 `DT_NEEDED` `--audit-elf-freestanding`) | Independent offline certificate verification, cloud-env hygiene, and dynamic-loader suppression with zero external crates or third-party AI backends |

---

## 2.5 Mandatory-by-Construction Audit Hardening Gates (Zero-Bypass CI Floor)

Every pull request, paper graduation, and proof release MUST pass six mandatory-by-construction hardening checks wired across `morpheus/`, `lattice/`, `tests/safety_rust/`, `tests/intake_bot_rust/`, `tests/pr_bot_rust/`, `tests/zfc_redblue_fuzz_{rust,cpp}/`, and `.github/workflows/continuous-testing.yml`:

1. **Cloud & Remote Runtime Environment Integrity (`lattice --audit-env`, `I38`, `RC14`):** Explicitly audits `16` dynamic-loader and compiler/interpreter hook environment variables (via fixed key lookup without full-env enumeration) plus `PATH` hygiene (banning `/tmp`, `/var/tmp`, `/dev/shm`, relative `.`/`..`, empty segments, and non-tool world-writable directories).
2. **Semantic Capability Unsafety, Dynamic-Loading & ELF64 `DT_NEEDED` Suppression (`CI-16` `v2.0.0`, `MorpheusSafety.lean` `s21`–`s24`, `lattice --audit-elf-freestanding`, `ZFC_E6`):** Replaces raw-substring word banning and blind code skips with language-aware lexical code-vs-literal segmentation + proved-unsafe capability sinks (separating read-only env inspection from active `LD_PRELOAD` injection, secret-file reads, and split-literal `concat!` obfuscation across `100%` of executable code including auditors), bans dynamic-library loaders across all six languages (`libloading`/`dlmopen` Rust, `loadDynlib`/`importModules` Lean 4, `runpy`/`zipimport`/`pkgutil`/`importlib.util` Python, `dlopen`/`dlsym`/`dlmopen`/`dlclose`/`dladdr` C++20, `@_silgen_name`/`NSClassFromString` Swift 6, `Class.forName`/`defineClass`/`ServiceLoader.load` Java 21), locks freestanding ELF64 `DT_NEEDED` to `{libc.so.6, libm.so.6, ld-linux-*, libgcc_s.so.1, libstdc++.so.6}` (zero `libdl.so*`), and blocks TeX `\directlua{`/pipes and Typst `plugin(`/absolute host reads (`E6`, `I36`/`B23`).
3. **Font & Document Egress Closure (`ZFC_E0`–`E7`, [`ZFC_EGRESS_LEDGER.md`](ZFC_EGRESS_LEDGER.md)):** Evaluates the `ZFC - Inf` Ackermann HF defect bitset `D <= 2^8 - 1` across every maintained PDF and TeX/Typst source (`0` unembedded fonts `E0`, `0` `/Type3` `E1`, `0` active PDF scripts `E2`, `0` unallowlisted URIs `E3`, `0` OS font paths or remote CDNs `E4`, `0` remote `#import`/`@preview/`/`\write18` `E5`, `0` dynamic TeX/Typst loaders `E6`, `0` proprietary OS font fallbacks `E7`), cross-locked byte-for-byte in `ZFC_EGRESS_LEDGER.md`.
4. **Intake Prompt-Injection & Stealth-Payload Defense (`S8`, `I35`, `B22`, `.mph` lexer, `LEGION` `V15`–`V16`):** Rejects instruction-override / rule-bypass / chat-role tag directives, Unicode Tag Block (`U+E0000..=U+E007F`), Trojan-Source bidi controls (`U+202A..=U+202E`, `U+2066..=U+2069`), zero-width characters (`U+200B..=U+200D`), and concealed white or `0pt` text across `.mph`, `.tex`, `.typ`, `.bib`, `AUDIT_INTAKE.md`, `figures/*.tex`, and uncompressed PDF dictionaries (while keeping frozen `cleanroom/` verbatim per Rule 5).
5. **Coding-Language & Systems-Jargon Firewall (`I28`–`I29`, `I34`, `B21`):** Blocks programming primitive types (`u64`, `f64`, `usize`, `uint64_t`, `nullptr`, `BTreeMap`, `HashSet`, `Vec<`, `Option<`, `Result<`, `String::`, `std::`, `core::`, `unwrap(`, `println!`, `eprintln!`, `assert_eq!`, `panic!`) and engineering/tooling jargon (`JSON`, `YAML`, `TOML`, `CLI`, `API`, `SDK`, `syscall`, `regex`, `bytecode`, `opcode`, `rustc`, `javac`, `swiftc`, `cargo `, `lake build`, `GitHub Actions`, `CI gate`, `git commit`, `stack trace`, `null pointer`, `env var`, `unit test`, `regression test`) on active lines of maintained APA manuscripts and standalone vector figures so published papers stay 100% pure mathematical/physical prose.
6. **Fast ZFC Red/Blue Pure-Math Dual Fuzz (`morpheus --zfc-red-blue-fuzz`, `tests/zfc_redblue_fuzz_{rust,cpp}/`, `I37`, `RC14`):** Continuously fuzzes both `ZFC - Inf` Ackermann HF axioms and first-principles mathematical theorems against adversarial sign-flip, overflow, ULP-understatement, and coefficient-slip mutations across Rust Edition `2024` and Freestanding C++20 at `0`-bit cross-plane digest parity (`xor=0xe5ad49f430265e16`, `fnv=0x2ce78a5b3dfd2f8a`), paired with `L4_Sealed` `.mph` human-author cryptographic sealing (`B24`).

---

## 2. Modernized 6-Stage Paper Intake & Backlog-Graduation Pipeline

This replaces legacy Python-only intake workflows with the **Zero-Waiver, Compiled-Core, Visual-TikZ, Hexagon-Ready** standard validated on Paper #17 (`v1.9.4`, `hexagon:2612.01910v2`) and Horizon Synthesis Piece II (`v1.10.2`, `hexagon:2612.02569`). Apply it identically to **new cleanroom intakes** and **backlog paper graduations** (Horizon Synthesis Piece III, `PC-III`–`PC-VII`):

### Stage 1 — Cleanroom Lock, PRISMA 2020 Flow, & Governing-Equation Audit (`Assess & Diagnose`)
1. **New intake:** Copy incoming manuscript/bib/figures verbatim into `papers/<slug>/cleanroom/` (frozen forever per Rule 5) and lock SHA-256 hashes in [`PROVENANCE.md`](PROVENANCE.md).
2. **Backlog graduation:** Verify frozen baselines (`CI-10`) remain untouched; audit the existing `v0.x` manuscript, bibliography, figures, and simulator claim-by-claim.
3. **Scaffold & write / update `papers/<slug>/AUDIT_INTAKE.md` (`I27` — PRISMA 2020 + Governing-Equation Derivation Gate):**
   - **Mandatory Day-1 Template:** Initialize new workspaces via `python3 -W error tests/new_paper_scaffold.py --slug <slug> --title "<Title>"`, which emits `17` files carrying immutable `Ergentics LLC` `Apache-2.0` code headers, `natbib` (`authoryear`) + `apalike`, zero license/process bleed in `.tex`, `AUDIT_INTAKE.md`, and all `4` canonical primary sources (`apa2020`, `page2021`, `page2021ee`, `mathlib2020`) in both `paper/references.bib` and `level L4_Sealed` `proofs/<slug>.mph`.
   - **PRISMA 2020 Systematic Literature Flow (Page et al., 2021):** Record all four PRISMA 2020 phases explicitly — **Identification** (databases/archives searched and candidate count), **Screening** (title/abstract & primary-source verification), **Eligibility** (full-text mathematical/empirical inclusion criteria and excluded/non-public records with exact reasons), and **Included** ($N$ verified primary references spanning classical foundations through **2026**) — mirrored in `.mph` via `prisma identified=<N> screened=<M> eligible=<E> included=<K>` and `source <key> apa "..." (doi|id|url) "..."`.
   - **Governing-Equation-to-Theorem First-Principles Derivation Matrix (`NEG-E29` / `NEG-W33`):** Every quantitative formula, sign, prefactor, equilibrium point, and eigenvalue in the manuscript MUST be re-derived from the paper's **own governing PDE/ODE/potential/metric equation** (never merely checking arithmetic on an already-reduced formula!) and mapped across all verification planes (`VERIFIED`, `NARROWED`, `CORRECTED`, `REFUTED`, `OPEN`), logging every discrepancy in [`NEGATIVES.md`](NEGATIVES.md) with a unique `NEG-*` ID.
   - **Palomar 3-Kernel Cross-Check (`I30`):** Whenever a workspace includes `formalization/comparator.json`, `AUDIT_INTAKE.md` MUST include a dedicated `Palomar` verification section locked to the exact `theorem_names` count, literal `permitted_axioms` (strict subset of `propext`, `Quot.sound`, `Classical.choice`), `formalization.yaml` `proved`/`partial` statement split and `review.status`, and honest `data/zenodo/paper_dois.json` `palomar_id` status (no fabricated `PALOMAR-*` ID when `palomar_id: null`).
4. **Zero-Degradation Cleanroom Reconciliation Floor (Improvements, Never Reductions):** Reconciling any `cleanroom/` manuscript into `paper/` must strictly **elevate** — never weaken, strip, or dilute — the cleanroom source's depth, physical/historical background, worked derivations, and domain rigor. Every verified cleanroom claim, table, and regime boundary must either be carried forward in full with sharper first-principles proofs and human-readable explainers or explicitly superseded with its logged `NEG-*` resolution; never lapse into a terse summary memo or minimum-passing-bar baseline.
5. **Canonical Lexical Terminology & Conditional Cite-As-Used Registry ([`data/citations/canonical_primary_sources.json`](data/citations/canonical_primary_sources.json)):**
   - **No blind adoption / formalization stays optional:** Like Hexagon Math Section `04 Formalization (OPTIONAL)`, external registries (e.g., Palomar Registry) and external checkers are **never** blindly hardcoded as mandatory gates across every paper. Morpheus-native engines (`morpheus/`, `lattice/`, Pure Lean 4.36.0, Rust/C++20/Swift/Java) remain first-class; any proposed mandatory gate must be **sieved first** for concrete mathematical/soundness gain, zero false-rejection bloat, and zero brittle external lock-in.
   - **Cite strictly how and when used (do not conflate optional with required):** New APA/PRISMA template defaults (`apa2020`, `page2021`, `page2021ee`, plus `mathlib2020` when Mathlib is imported) are distinct from the `9` optional formal-verification sources (`demoura2021lean4`, `carneiro2019`, `carneiro2026lean4lean`, `palomar2026`, `leanfro2026comparator`, `mathlibinit2026formalizationyaml`, `bailey2026nanoda`, `breitner2026conleche`, `breitner2026conron`). **If and only if** a paper uses Palomar Registry, cite `palomar2026`, the versioned entry `PALOMAR-YYYY-MM-DD-NNNNNN v<N>`, and the exact tools used per Palomar's own citation rules (`lake comparator` [merged into Lean 4 `v4.35.0`; `leanprover/comparator` archived Oct 20, 2026], `formalization.yaml` `v0.4`, `con-ron` / fallback `con-leche`, advisory `nanoda` / `nanoda_bin` at `ammkrn/nanoda_lib`). Never cite `palomar2026` or a `PALOMAR-*` ID when `palomar_id: null`.
   - **Canonical spelling & offline drift checks (`doc_drift_audit.py` & `bib_audit.py`):** `Palomar Registry`, versioned `PALOMAR-YYYY-MM-DD-NNNNNN v<N>`, `Lean 4` (`v4.36.0`), `Mathlib4` (`v4.36.0`; lowercase `mathlib` verbatim in `"The mathlib Community"`), `lake comparator`, `nanoda` / `nanoda_bin`, `con-leche` / `con-ron`, `Lean4Lean` (*not* independent of Lean's C++ kernel), `formalization.yaml` (`v0.4`), `APA 7th`, and `PRISMA 2020`. Existing frozen/published `.bib` quirks stay read-only in `FROZEN_BIB_WAIVERS` (Rules 5 & 11).
   - **Frozen work stays frozen — new editions only (anti-poison rule):** Published/frozen manuscripts and verbatim `cleanroom/` intakes are **never** deleted, overwritten, or weakened due to irreducible prose-only claims, style complaints, or exact-name paper attacks. Substantive upgrades ship as **new, elevated editions** referencing their frozen predecessor.

### Stage 2 — Compiled Multi-Plane Verification Core (`D / R / P / Seam`)
Build independent first-principles verifiers with **zero shared cached data**. **Every new source file across all six languages MUST carry the immutable `Ergentics LLC` Apache-2.0 header** (`Copyright (c) 2026 Ergentics LLC. All rights reserved. / Released under Apache License 2.0 as described in the file LICENSE-APACHE. / SPDX-License-Identifier: Apache-2.0`):
1. **Rust Edition 2024 (`papers/<slug>/rust/`):** Zero external crates, `#![forbid(unsafe_code, deprecated, non_ascii_idents)]`, implementing governing-equation differential/integral/spectral/ODE checks (verifying the governing equation against the closed form directly!), `R-Type` global invariants & fault injection, `P-Type` calibration/RCTs, and keyed `SplitMix64` + `FNV-1a64` seam receipts.
2. **Freestanding C++20 (`papers/<slug>/cpp/fenv_oracle.cpp`):** Zero heap, zero raw pointers (use `std::span`/`std::array`), `<cfenv>` outward-rounded interval verification, dual-compiler clean (`g++` = `clang++` = live `ASan+UBSan`, `0` banned ELF64 symbols via `lattice --audit-elf-freestanding`), matching the Rust `SplitMix64` seam digest bit-for-bit.
3. **Optional Additional Planes:** Pure **Swift 6.4** (`-O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety`), Pure **Java 21** (`StrictMath` + `BigInteger`), and existing **Python 3.12** (`-W error --check-only`) retained as a differential check.
4. **Data Model Separation (`papers/<slug>/data/`):** Store calibration JSONs exclusively under `data/` with a repo-root-relative `MANIFEST.sha256` (`CI-1`, `CI-9`).

### Stage 3 — Machine-Checked Formalization (Pure Lean 4.36.0 & Optional Mathlib4)
1. **Pure Lean 4.36.0 (`papers/<slug>/lean/`):** Universally quantified algebraic/geometric/coframe/ODE-reduction/interval/combinatorial theorems (formalizing the **governing polynomial/differential reduction step** wherever algebraic, not solely end-formula arithmetic!) with zero Mathlib, immutable **Ergentics LLC Apache-2.0** SPDX header, `module` header, `-DwarningAsError=true -DautoImplicit=false`, `0 sorryAx`, `0 Lean.ofReduceBool`, and `#print axioms` audit (prefer choice-free `[propext]` / `[propext, Quot.sound]`).
2. **Mathlib4 `v4.36.0` Companion (`papers/<slug>/formalization/`, when warranted by calculus/ODE/measure/PDE theorems or Palomar targeting):**
   - Pin `lake-manifest.json` byte-identically to the existing Mathlib4 `v4.36.0` packages; stamp immutable **Ergentics LLC Apache-2.0** SPDX headers on every formalization file.
   - Keep every Lean module `<= 1,250` lines; expose standalone Mathlib4-only `Challenge.lean`, zero-`sorry` `Solution.lean`, `Audit.lean`, `formalization.yaml` (`v0.4`, allowlisted models only), and `comparator.json`.
   - Verify live via `morpheus-palomar-bot`, 3-kernel `lake comparator` (`Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap`), and dual-language live Gate `F8`.

### Stage 4 — Zero-Waiver `%PDF-1.4`, Visual TikZ (`I21`–`I29`), APA Format, & *Music in Numbers* Editorial Standard
1. **Two-Track Quality Separation (Never Let Formalization Constraints Weaken Publication Quality):**
   - **Track A — Standalone Publication Monograph (Hexagon Math / Zenodo):** Optimized for human mathematicians, physicists, and engineers, adopting and elevating **Paper #16 (*Music in Numbers*)** with **APA Author–Year** scholarly conventions:
     - **Depth & First-Principles Derivations (`12–17 pp` target):** Rich end-to-end historical, physical, and mathematical background; clear conceptual intuition *before* dense equations; explicit step-by-step derivations from the governing equations; **Worked Examples** with concrete numbers; curated **Open Problems** table; verified primary-source bibliography through **2026** (audited via **PRISMA 2020** in `AUDIT_INTAKE.md`).
     - **APA Author–Year Citations & Table Notes (`natbib` + `apalike`):** Use Hexagon-safe `pdfLaTeX` `\usepackage[round,authoryear]{natbib}` + `\bibliographystyle{apalike}` so narrative prose reads `Hopf (1931)` (`\citet{...}`) and parenthetical citations read `(Bekenstein, 1973; Hawking, 1975)` (`\citep{...}`), accompanied by concise APA `\emph{Note.}` captions explaining table columns, regimes, and units.
     - **Full-Document Jargon Firewall & Standalone Framing (`NEG-E29` / `I28`–`I29`):** Every page of the `.tex` manuscript (including Verification, Tables, and Acknowledgments/Availability), every `paper/figures/*.tex` figure, and `paper/references.bib` MUST remain 100% free of repository paths (`rust/`, `cpp/`, `lean/`, `morpheus/`, `code/`), compiler/sanitizer/ELF flags, `snake_case` `\texttt{foo\_bar}` identifiers, raw hex digests (`0x...`), internal theorem/agent codes (`Theorem R1`, `Theorem G5`, `[G4N]`), PRNG/prover jargon (`SplitMix64`, `RCT`, `qd212`, `AutoProver`), cleanroom/PRISMA workflow process bleed, and `"Piece II / Piece III"` multipart series labels (`HEXAGON_STANDALONE_TEX_NAMES`). Keep PRISMA 2020 funnel counts and hash/seam receipts strictly in `AUDIT_INTAKE.md` and `PROVENANCE.md`, and present the closed-form formalization summary purely in terms of the mathematical structures formalized and their literal Lean 4 `#print axioms` (`propext`, `Quot.sound`).
   - **Track B — Self-Contained Closed-Form Formalization (`lean/` / `formalization/`):** Build end-to-end closed-form proofs of the actual algebraic, differential-ring, Diophantine, and operator structures rather than isolated numerical arithmetic checks. **Track B constraints must NEVER compress, strip, or weaken the narrative, background, or pedagogical depth of Track A.**
2. **Scholarly Title, Abstract & Literature (`POLICY.md §5.7` & `CI-12`):**
   - Sole author `Ergentics`; valid MSC 2020 codes; `<= 10` keywords; title `<= 16` words & `<= 120` chars; abstract `<= 250` words, `<= 2` paragraphs, zero internal repo/CI/PRNG jargon (`I17`), zero custom preamble macros inside `\begin{abstract}` (`I22`).
   - Curated, PRISMA 2020-audited pure-ASCII BibTeX bibliography covering classical foundations and recent literature through **2026**; zero unresolved citations or unused entries (`CI-5` across `\cite`, `\citep`, `\citet`).
   - Honest literal `#print axioms` disclosure and clean AI-assistance attribution in *Acknowledgments and Availability*.
3. **Zero-Collision Auto-Sizing TikZ Figures (`morpheus-intake-bot` `I21` & `I29`):**
   - Never draw hardcoded `\draw[rounded corners] rectangle` boxes around unconstrained `\node` text — use styled auto-sizing `\node[draw=..., rounded corners=..., text width=...]` or `\usetikzlibrary{fit}`.
   - Constrain every multi-column bracket caption with explicit `text width=`; leave clear vertical separation between axis tips and panel titles; place callouts strictly in open whitespace.
   - Compile every standalone figure to strict `%PDF-1.4` (`0` `/ObjStm`, `0` `/OpenAction`, `0` PDF transparency, `0` local paths) and **visually inspect every compiled figure PDF** before committing.
4. **Balanced Zero-Waiver `%PDF-1.4` Monograph & Companions (`I23`–`I26`):**
   - `pdfLaTeX`-only compatible source (guard `\pdfminorversion`/`\pdfobjcompresslevel` with `\ifdefined...`, never combine `\pdfinfo` with `hyperref` [`I25`], always pass `\usepackage[expansion=false]{microtype}` [`I26`]); zero `.lean` files in TeX/Hexagon ZIPs.
   - Compile cleanly across both `pdflatex` + `bibtex` (3 post-BibTeX convergence passes) and `lualatex`: **`0` warnings, `0` overfull hboxes, `0` underfull hboxes (`max=0`), `0` waivers**, balanced page density (no near-blank trailing pages).
   - Sync the 1-to-1 GFM mirror (`.md`) and pure-ASCII deterministic Typst companion (`.typ`, `0` `.svg`, `L4_Sealed` Proof OS attested).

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

[HOSTING LICENSE (SELECT ON HEXAGON)]
Hex 1.0 (Hexagon License 1.0 — selected on platform; zero license text hardcoded in .tex)

[04 FORMALIZATION (OPTIONAL — ALLOWLISTED HOSTS ONLY: Mathlib | Palomar | Prove2.me | Tau Ceti)]
Host 1    : <Mathlib | Palomar | Prove2.me | Tau Ceti — OR leave Section 04 empty if not yet registered; project GitHub URLs are NOT an allowlisted host (NEG-E14 / NEG-E30)>
Link 1    : <public registry URL on the selected host>

[SUBJECTS & CLASSIFICATION]
Primary   : <Hexagon / arXiv primary subject>
Cross-List: <Hexagon / arXiv cross-list subject(s)>
MSC 2020  : <Primary ...; Secondary ...>

[KEYWORDS]
<comma-separated <= 10 keywords>

[ABSTRACT] (<= 250 words, MathJax web-ready, 0 custom macros)
<Clean Unicode + $...$ MathJax abstract>

[PROVENANCE STATEMENT]
Sole human author: Ergentics. Research synthesis, multi-plane computational/formal
verification, and manuscript preparation were assisted by Gemini 4 Neon ([G4N]) under
the Morpheus verification workflow (https://github.com/Ergentics1/Morpheus). All
numerical evaluations, outward-rounded interval enclosures, and formal Lean 4 proofs
are independently reproduced from first principles against the governing equations
(zero cached assertions, zero sorryAx, literal #print axioms disclosed in the manuscript).
```

### 10-Point Hexagon Math Pre-Submission Checklist
1. [ ] **Editorial Depth (Track A / *Music in Numbers* floor):** Full end-to-end physical/historical background, conceptual explainers before formulas, worked numerical examples, and an Open Problems table (`12–19 pp`, zero engineering/process/license bleed anywhere in the manuscript or figures via `I28`–`I29`).
2. [ ] **Literature Recency through 2026:** Verified primary-source peer-reviewed references spanning classical foundations through **2026**; `0` unresolved citations, `0` unused `.bib` keys (`CI-5`), `0` internal self-archive entries (`I29`).
3. [ ] **Title & Abstract (`POLICY.md §5.7` & `I22`):** Title `<= 16` words & `<= 120` chars; abstract `<= 250` words, `<= 2` paragraphs, `0` custom preamble macros, `0` internal repo/audit jargon, MathJax verified via `--hexagon-packet`.
4. [ ] **Zero-Unsafe `%PDF-1.4` Hygiene:** Monograph and every standalone figure are `%PDF-1.4` with `0` `/ObjStm`, `0` `/OpenAction` (`pdfstartview=`), `0` PDF transparency (`transp=0`), `0` SVG, `0` local path/metadata leaks.
5. [ ] **Visual Page-by-Page & Figure Audit:** Every compiled standalone TikZ figure PDF and every monograph page visually inspected via `view_file` (zero overlapping labels, zero clipped axes, balanced page density).
6. [ ] **Dual-Engine Zero-Waiver Compile:** `pdflatex+bibtex` (3 passes) and `lualatex` both exit `0` with `0` warnings, `0` overfull hboxes, `0` underfull hboxes (`max=0`).
7. [ ] **Self-Contained Closed-Form & Multi-Plane Verification:** End-to-end closed-form Pure Lean 4.36.0 (`0 sorryAx`, `0 Classical.choice`, literal `#print axioms`) + independent Rust Ed. 2024 + Freestanding C++20 `<cfenv>` (0-bit seam, `g++`=`clang++`=`ASan+UBSan`, `0` banned ELF64 symbols) all green in CI (`Ergentics LLC` Apache-2.0 header on all new code).
8. [ ] **Clean Acknowledgments, Platform Licensing (`I29`), & Section `04 Formalization` (`NEG-E14` / `NEG-E30`):** Manuscript *Acknowledgments* discloses sole human author (`Ergentics`) and Gemini 4 Neon assistance with **zero hardcoded hosting or GitHub software license strings** inside `.tex`; select **`Hex 1.0`** on the Hexagon submission form, and populate Section `04 Formalization` **only** if a live **`Mathlib`**, **`Palomar`**, **`Prove2.me`**, or **`Tau Ceti`** link exists (otherwise leave Section `04` empty — project GitHub URLs are not in Hexagon's dropdown).
9. [ ] **Deterministic Hexagon ZIP & TeX Live 2025 Safe-PDF Validated:** `build_hexagon_bundles.py --diagnose <slug>` and `--hexagon-packet <slug>` pass with `0` errors (`0` `.lean` files inside ZIP, standalone `.tex` filename via `HEXAGON_STANDALONE_TEX_NAMES`, `0` ISO 32000-1 duplicate PDF keys [`I25`], `\usepackage[expansion=false]{microtype}` [`I26`]).
10. [ ] **Immutable GitHub Release Verified (`Rule 11` / `NEG-E11`):** Published via `--draft` + `release-assets.yml`, `isDraft: false`, all `3N + 1` assets + `SHA256SUMS.txt` attached and matching ZIP SHA-256.

---

## 4. Backlog Paper Graduation Queue (Hexagon Math 5/Day Pipeline)

**Ten of fifteen (`10/15`)** canonical manuscripts now have live **Hexagon Math** identifiers (`#01`, `HS-I`, `HS-II` [`hexagon:2612.02569`](https://hexagonmath.org/2612.02569) — elevated at **`v1.12.1`** for fix-and-resubmit, `HS-III` [`hexagon:2612.04789`](https://hexagonmath.org/2612.04789) under `Hex 1.0`, `#08`, `#14`, `#15`, `#16`, `#17`, and **Paper #18** [`hexagon:2612.04851`](https://hexagonmath.org/2612.04851) under `Hex 1.0`). Five arithmetic-geometry backlog papers remain queued for Hexagon graduation:

| Priority | Canonical Paper (`data/zenodo/paper_dois.json` slug) | Workspace Path | Current Baseline | Upgrade Target for Hexagon Graduation |
| :---: | :--- | :--- | :--- | :--- |
| **1 (Next)** | **Paper PC-III** (`triadic-3adic-frontier`) | [`papers/triadic_3adic_frontier/`](papers/triadic_3adic_frontier/) | `v0.8.0` (4-plane) | End-to-end closed-form Lean 4 + APA/PRISMA 2026 refs + visual-TikZ `%PDF-1.4` + `Hex 1.0` Hexagon Card |
| **2** | **Paper PC-IV** (`arithmetic-frontiers-closure`) | [`papers/arithmetic_frontiers_closure/`](papers/arithmetic_frontiers_closure/) | `v0.9.0` (4-plane) | End-to-end closed-form Lean 4 + APA/PRISMA 2026 refs + visual-TikZ `%PDF-1.4` + `Hex 1.0` Hexagon Card |
| **3** | **Paper PC-V** (`realquad-x02116-deg8`) | [`papers/realquad_x02116_deg8/`](papers/realquad_x02116_deg8/) | `v1.0.0` (4-plane) | End-to-end closed-form Lean 4 + APA/PRISMA 2026 refs + visual-TikZ `%PDF-1.4` + `Hex 1.0` Hexagon Card |
| **4** | **Paper PC-VI** (`triadic-open-frontiers`) | [`papers/triadic_open_frontiers/`](papers/triadic_open_frontiers/) | `v1.2.0` (4-plane) | End-to-end closed-form Lean 4 + APA/PRISMA 2026 refs + visual-TikZ `%PDF-1.4` + `Hex 1.0` Hexagon Card |
| **5** | **Paper PC-VII** (`even-primitive-octic-closure`) | [`papers/even_primitive_octic_closure/`](papers/even_primitive_octic_closure/) | `v1.3.0` (4-plane) | End-to-end closed-form Lean 4 + APA/PRISMA 2026 refs + visual-TikZ `%PDF-1.4` + `Hex 1.0` Hexagon Card |
