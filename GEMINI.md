# GEMINI.md — Gemini 4 Neon (`[G4N]`) Operational Contract for Morpheus

Canonical runtime instructions for **Gemini** agents (`Gemini 4 Neon` / `[G4N]`) operating on **Morpheus**, complementing [`AGENTS.md`](AGENTS.md) (Rules 1–12) and [`MORPHEUS.md`](MORPHEUS.md) (Foundation Integrity & Intake/Reconciliation Playbook).

---

## 1. Identity, Allowlist & Attribution Boundaries

- **Active Model Allowlist (`AGENTS.md` Rule 12 / `S11_MODEL_ALLOWLIST`):** Only **Gemini** models (`Gemini*`) and **first-party Morpheus** provers (`Morpheus*`, e.g., `Morpheus-AutoProver-v0.5`) may operate actively on this repository, appear in `formalization.yaml` `automation.methods`, `.mph` headers, or PR `Model:` metadata. External third-party agent CLIs/SDKs are mechanically rejected by `CI-16`.
- **Sole Human Authorship:** `Ashton Wilson` (`Ergentics, LLC`) is the sole human author of every active manuscript (`CITATION.cff`, `\author{Ashton Wilson}`, `data/zenodo/paper_dois.json`, Hexagon Math). Record AI assistance explicitly using symmetric markers (`[E→G4N]`, `[G4N]`, `[X]`) in [`PROVENANCE.md`](PROVENANCE.md) and [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md).
- **Licensing Boundaries:**
  - Root [`LICENSE`](LICENSE) (verbatim MIT) is **frozen** — never overwrite or append to it.
  - **Immutable `Ergentics LLC` Apache-2.0 Header on ALL New Code Going Forward:** Every newly created source file across all six languages (Rust `.rs`, C++20 `.cpp`/`.hpp`, Lean 4 `.lean`, Swift `.swift`, Java `.java`, Python `.py`, `.mph`) — as well as `lattice/`, `morpheus/`, and all Mathlib4 `formalization/` packages — MUST carry the immutable header:
    ```text
    Copyright (c) 2026 Ergentics LLC. All rights reserved.
    Author: Ashton Wilson (Ergentics, LLC)
    Released under Apache License 2.0 as described in the file LICENSE-APACHE.
    SPDX-License-Identifier: Apache-2.0
    ```
    Existing legacy Code Model files retain their original dual `MIT OR Apache-2.0` licensing untouched unless explicitly migrated; frozen baselines and `cleanroom/` files remain strictly untouched (Rule 5).
  - **Hexagon Math Hosting License (`Hex 1.0`), Section `04 Formalization` Allowlist, vs. Repository Files (`Zero License Bleed in .tex`):** Hexagon Math preprints are published under the platform's selectable **`Hex 1.0`** (Hexagon License 1.0) hosting license (`CC BY 4.0` in [`LICENSE-paper`](LICENSE-paper) governs repository-hosted docs/data). **NEVER hardcode software or hosting license strings (`CC BY 4.0`, `Apache License 2.0`, `MIT License`, `SPDX-License-Identifier`, `Hex 1.0`) inside `.tex` manuscripts (`I29`)** — hosting platforms attach selectable license metadata externally, and companion formalizations/verifiers carry their `Apache-2.0` SPDX headers on GitHub. On Hexagon Math's submission form, Section `04 Formalization (OPTIONAL)` is a structured host dropdown accepting **ONLY** **`Mathlib`**, **`Palomar`**, **`Prove2.me`**, or **`Tau Ceti`** (`NEG-E14` / `NEG-E30`) — never emit or paste a project `github.com/Ergentics1/Morpheus/...` URL into Section `04 Formalization` (leave Section `04` empty unless the paper has a live `Mathlib`, `Palomar`, `Prove2.me`, or `Tau Ceti` entry).

---

## 2. Execution Loop (ADPIE) & Non-Negotiable Floors

Execute every task via **Assess → Diagnose → Plan → Implement → Evaluate** ([`METHODOLOGY.md`](METHODOLOGY.md) §4):

1. **Deep Code, Tight Comments (Rule 1):** Build real, first-principles mathematical and verification foundations; eliminate superseded scaffolding, placeholder fixtures, and dead stubs (Rule 10).
2. **Strict Code-vs-Data Separation (Rule 2 / `CI-9`):** Never drop `.json`, `.csv`, `.log`, or `MANIFEST.sha256` files into maintained Code Model directories, and never treat assertions over cached data files as independent verification.
3. **Zero Leaks & Frozen Baselines (Rules 3–5 / `CI-4`, `CI-10`):** Zero secrets, tokens, or absolute local paths (`/home/...`, `/Users/...`) in any source, comment, config, PNG, or PDF metadata. Never edit the `13/13` frozen baselines or verbatim `cleanroom/` intakes.
4. **Permanent Negatives & Literal Axioms (Rules 6 & 9):** Log every refuted hypothesis, erratum, or scope boundary in [`NEGATIVES.md`](NEGATIVES.md). In Lean 4 manuscripts and audits, report **literal** `#print axioms` output (`[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`) — never write `"zero axioms"` when `propext`/`Quot.sound` are present.
5. **Zero-Waiver Compilation & Soundness:**
   - **Rust Edition 2024:** Zero external crates, `#![forbid(unsafe_code, deprecated, non_ascii_idents)]`, `[lints.rust]` forbids, `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"`.
   - **Freestanding C++20:** Dual-compiler clean (`g++` = `clang++` = live `ASan+UBSan`, `-Wall -Wextra -Werror -Werror=deprecated`), zero heap, zero banned ELF64 symbols (`lattice --audit-elf-freestanding`).
   - **Lean 4.36.0 / Mathlib4 `v4.36.0`:** `module` header, `-DwarningAsError=true -DautoImplicit=false`, `<= 1,250` lines per new file, `0 sorryAx` (outside Palomar `Challenge.lean`), `0 Lean.ofReduceBool`, `0 unsafe`/`partial`/`axiom`, verified by live `#print axioms` and dual-language Gate `F8` MetaM anti-vacuity & transitive cone purity.
   - **Pure Swift 6.4 (`SE-0458`):** `-O -warnings-as-errors -strict-memory-safety -Werror StrictMemorySafety`.
   - **Pure Java 21:** `javac --release 21 -Xlint:all -Werror`, zero `Unsafe`/JNI/FFI.
   - **Python 3.12+ (optional oracle/audit):** Zero third-party deps, `python3 -W error`, `CI-16 v2.1.0` sabotage-clean (`T18`–`T20`, `LEGION 24/24`: zero forbidden/aliased imports, zero non-`False` `shell=`, zero builtin/dunder reflection or `sys.*` hook hijacks, zero silent/bare `except`, zero `.pth`/`sitecustomize` startup hooks).
6. **Anti-Fragmentation & Explicit Enforcement Coverage (`G14`, `G15`, `NEG-E41`):** Never strand durable repository state — Hexagon IDs, Zenodo DOIs, `math.*` primary/cross-list subjects, companion cross-links, merged upstream `TauCeti` / `formal-papers` PR URLs, referee triage records, or enforcement-depth gaps — solely inside ephemeral cloud-VM `/brain` artifacts. Consolidate all public scholarly facts into tracked repository files ([`data/zenodo/paper_dois.json`](data/zenodo/paper_dois.json), `papers/<slug>/AUDIT_INTAKE.md`, [`AUDIT_DEPTH_LEDGER.md`](AUDIT_DEPTH_LEDGER.md), [`CALIBRATIONS.md`](CALIBRATIONS.md), [`NEGATIVES.md`](NEGATIVES.md), [`SKILLS.md`](SKILLS.md)) while keeping private external repositories and local workstation paths strictly excluded (`Rules 3–4`). Always report literal enforced vs. legacy-opt-out coverage from [`AUDIT_DEPTH_LEDGER.md`](AUDIT_DEPTH_LEDGER.md) instead of flat false-"clean" summaries.
7. **APA 7th Editorial, Educational-Lens, Float-Barrier, & Multi-Lane Integrity (`I43`, `CI-5`, `CI-11`, `G19`–`G20`, `NEG-E46`, `NEG-M53`):** On every active APA+PRISMA manuscript update, execute the **Morpheus Editorial & Lexical Consistency Agent** checklist (`I43a`–`I43e`: `<= 50`-char running head, `\FloatBarrier` before top-level Acknowledgments/References verified live on `%PDF-1.4` by `CI-5`, zero vertical tabular rules, American English lexical consistency, exact `PRISMA Included == .bib` synchronization, and educational problem-background framing), verify first-principles mathematical coherence via [`tests/integrity_lanes/math_coherence.py`](tests/integrity_lanes/math_coherence.py) (`M1`–`M12`), and run fault-isolated lanes (`--lane provenance|publication|formal|math_seams`) without single-point-of-failure monolith regressions.
8. **`PRISMA-Math v1.8` Standard, Mandatory Dual Citation, Regression Guards (`RG-1`–`RG-7`), Six-Axis Calibrations Metric ($C_{\mathrm{cal}}$), Zero-Trust (`0-Trust`) FPA Contract (§13), & Source-Backed Pure-Vector Graphical Fidelity (`PRISMA-M.md`, `CALIBRATIONS.md` §5, `I44`–`I45`, `I49`, `M11`, `tests/dimension_bot_swift/`, `G21`–`G22`, `NEG-E47`, `NEG-E49`, `NEG-M60`, `NEG-E56`):** All new rounds and future manuscripts adopt canonical name **`PRISMA-Math`** (disambiguating from the already-published Moxibustion extension `PRISMA-M 2020`, while keeping frozen `PRISMA-M v1.0`/`v1.1` preprints untouched per Rule 5). Every adopting manuscript or audit MUST satisfy [`PRISMA-M.md`](PRISMA-M.md) Terms of Use by citing **both** `wilson2026prismam` (`10.5281/zenodo.24727553`) and upstream PRISMA 2020 `page2021` (`10.1136/bmj.n71`), encoding falsifiable hypothesis–experiment protocols with explicit refutations, stratifying formal claims strictly into `V1`/`V2`/`V3`, enforcing `RG-7` and §13 (`0-trust` minimal-kernel replay, Prover-Identity Invariance, monotonic `L0`–`L4` lattice, and DataCite Schema 4.5 drift checks `DC01`–`DC13` via `morpheus-lang`), passing exact dimensional homogeneity, Euclidean-vs-spatial Derrick scaling, even-$d$ chiral anomaly degree (`d/2 + 1`), and coupling/special-function/Nyquist-grid normalization checks (`RG-6` / $c_{\mathrm{dim}}$ via [`dimension_verifier_bot.swift`](tests/dimension_bot_swift/dimension_verifier_bot.swift) and `M11`), cross-checking analytic truncation bounds strictly against boundary suprema (`RG-2`), supplying exact Clopper–Pearson 95% CIs + paired positive/negative confusion-matrix `MCC` + six-axis $C_{\mathrm{cal}}$ without directly assigned or tautological controls (`§12`), and supplying visually inspected source-backed pure-vector `%PDF-1.4` figures (paired `.tex` <-> `.pdf` TikZ sources on `v1.8+` manuscripts, zero `.svg`/`.png`/`.jpg` raster embeds in `\includegraphics`, and zero `Float too large` clipping, mechanically guarded by `I44` and `--compile-check`).
9. **Zero-Trust TeX/BibTeX/arXiv Security, Source-to-PDF Equivalence, Abstract-vs-Body Claims Audit, & Cross-Session Discipline (`PRISMA-M.md` §9, `I46`, `CI-3`, `S8`, `M6`–`M9`, `LEGION 24/24`, `G23`–`G24`, `NEG-E50`, `NEG-M57`):** Mechanically forbid Turing-complete TeX execution, file-I/O, hex-escape, `\catcode`/`\csname` synthesis, macro-bomb, and BibTeX payload primitives across every `.tex`, `.bib`, `.bbl`, arXiv `.tar.gz`, and Hexagon `.zip`; enforce mandatory precompiled `.bbl` in arXiv tarballs (arXiv AutoTeX runs `pdflatex` without `bibtex`), strict single-source PDF equivalence (zero Dual-Truth Typst-PDF + uncompiled-LaTeX bundles), and automated Abstract-vs-Body numerical/theorem/tier consistency (`M7`, `I46`). Treat every external draft, moderation note, or cross-session AI bundle under strict zero trust (`0-trust`): recompute every count, counterexample, and inequality from first principles, live-verify every primary citation, and reject `V3` integer-`omega` proxies disguised as `V1`/`Tier A` proofs.
10. **Strictly Optional, Non-Driving Formalization Registry Annex (`PRISMA-M.md` §10, `I47`, `L29`–`L30`, `P13`–`P15`, `G25`, `NEG-E52`):** External formalization registration (`Palomar`, `Prove2.me`, `Mathlib`, `Tau Ceti`) stays strictly optional, non-driving, and Two-Phase (leave `palomar_id: null` and Hexagon Section `04 Formalization` empty until a registry assigns an ID or whenever a submission is voluntarily withdrawn). Only when voluntarily targeting an external registry such as Palomar, enforce `project.license` == repository-root `LICENSE`, valid `PalomarPolicy` §3.2 `sources[].type` (forbidding `"preprint"`), strict pre-submission `review.status` (`self-assessed` / `author-verified` / `unchecked`) and `proved`/`partial` alignment matching `AUDIT_INTAKE.md`, separated `related_formalizations`, minimal documented `Challenge.lean` (`0` unnecessary `Mathlib.Tactic` bloat, `/-- ... -/` on every helper & compared theorem, `<= 1,000`L / `100 KiB`), `lake-manifest.json` ↔ `lakefile.toml` name parity, and live sandboxed 3-kernel `lake comparator` (`lean + nanoda_bin + con-ron`) + Gate `F8` before generating the immutable `main` commit SHA card via `python3 -W error tests/palomar_audit.py --palomar-packet <pkg>`.
11. **Research-vs-Engineering Hygiene, Purpose-Scoped Rational Contraction, Errata-Ledger Anti-Contamination, & Python-Shaped AI Sabotage Defense (`PRISMA-M.md` §§11–11.2, `CALIBRATIONS.md` §5, `I48`, `B27`, `CI-16 v2.1.0`, `LEGION 24/24`, `G26`–`G27`, `NEG-E53`, `NEG-E54`, `NEG-E56`, `NEG-E58`):** Keep Layer A mathematical manuscripts, errata tables, and standalone vector figures strictly free of Layer B software-engineering/verification-harness jargon (`six-plane`/`four-plane`, `isolated sandbox`, `compiled verifiers`, `zero-trust`, `SplitMix64`/`FNV-1a`/`seam hash`, `bwrap`, `lake comparator`, `nanoda`, `con-ron`, `SimpleGraph (Fin ...)`, `List (Fin ...)`, `pull request #`, `staged (unregistered)`) AND errata-laundered meta-jargon (`engineering jargon`, `testing jargon`, `engineering and testing`, `computational-testing`, `verbatim code`, `code expression`, `zero-tautology`, `unit test`, `hardcoded`, `bug fix`, `software-engineering`) via `I48` and diff-scoped `B27` while preserving frozen pre-`v1.4` published monographs untouched (`<= 2` non-expanding exemption ratchet). Apply purpose-scoped rational contraction (§11.1, calibrated in [`CALIBRATIONS.md`](CALIBRATIONS.md) §5 `RCAL-01`–`RCAL-13`): replace unverifiable social-trust framing with kernel-auditable scope/axiom witnesses while preserving already math-backed coverage prose, literal logical axioms (`propext`, `Quot.sound`, `Classical.choice`, zero `sorry`), and standard mathematical vocabulary (zero over-correction). Enforce `CI-16 v2.1.0` (`20/20` traps, `LEGION 24/24`, `0`-bit Rust ↔ Python parity) across all maintained Python tooling to block aliased sensitive imports, non-`False` `shell=`, builtin/dunder reflection gadgets, `sys.*` runtime hooks, silent/bare `except`, and `.pth`/`sitecustomize` startup hooks.

---

## 3. Language-First Verification Hierarchy

When building or upgrading a paper workspace (see [`MORPHEUS.md`](MORPHEUS.md) §2):

1. **Primary Numerical & Systems Core:** Zero-crate **Rust Edition 2024** + dual-compiler **Freestanding C++20** (`<cfenv>` outward intervals), cross-locked via a keyed `SplitMix64` + `FNV-1a64` seam digest (`0`-bit drift).
2. **Formal Proof Core:** **Pure Lean 4.36.0** (zero Mathlib, choice-free `[propext]`/`[propext, Quot.sound]`) and, when targeting full real/calculus/measure/PDE theorems or Palomar submission, isolated **Mathlib4 `v4.36.0`** (`3`-kernel `lake comparator`: `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap --clearenv --unshare-net`).
3. **Secondary Planes (as needed):** **Pure Swift 6.4** (`SE-0458` / `swiftpp` 3-lane C++20 interop), **Pure Java 21** (`StrictMath` + `BigInteger`), and **Python 3.12** (`-W error --check-only`) as an optional differential oracle.

---

## 4. Zero-Retrospective-Fail Pre-PR & Release Checklist

Run locally **before every commit/PR** (split PRs cleanly if `+added > 5,000` lines):

```bash
# 1. Regenerate SAFETY_LEDGER.md, ZFC_EGRESS_LEDGER.md & AUDIT_DEPTH_LEDGER.md whenever source counts or paper audits change
python3 -W error tests/unsafe_audit.py --write-md
./tests/intake_bot_rust/target/release/morpheus-intake-bot --write-egress-ledger
./tests/intake_bot_rust/target/release/morpheus-intake-bot --write-depth-ledger

# 2. Run compiled Rust, Lean, and Fleet bots + 4-lane 16-gate Content Integrity & Math Coherence + doc/bib checks
./tests/safety_rust/target/release/morpheus-safety-rust
./tests/intake_bot_rust/target/release/morpheus-intake-bot --self-test --audit-all
./tests/bot_health_rust/target/release/morpheus-bot-health
python3 -W error tests/content_integrity_audit.py --self-test
python3 -W error tests/content_integrity_audit.py
python3 -W error tests/doc_drift_audit.py --self-test

# 3. When touching Mathlib4 formalizations: run 3-kernel comparator & dual-language live Gate F8
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot --package <pkg>
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package <pkg>
python3 -W error tests/formalization_audit.py --self-test --live-lean
./tests/formalization_rust/target/release/morpheus-formalization-audit --self-test --live-lean

# 4. Generate & validate PR body locally (require 0 findings before git push / gh pr create)
./tests/pr_bot_rust/target/release/morpheus-pr-bot --generate-body --base origin/main > /tmp/pr_body.md
./tests/pr_bot_rust/target/release/morpheus-pr-bot --check-body /tmp/pr_body.md --base origin/main
```

### Paper-Update & Immutable GitHub Release Guard (`Rule 11` & `NEG-E11`)

- **No paper manuscript edited → NO release tag** (record changes under `## [Unreleased]` in [`CHANGELOG.md`](CHANGELOG.md)).
- **Paper manuscript added or updated → cut a versioned immutable GitHub release** after merging to `main`:
  - **NEVER** run `gh release create vX.Y.Z` without `--draft` (GitHub Immutable Releases permanently freeze non-draft releases with 0 custom assets).
  - Always create a `--draft` release on `main` and dispatch `.github/workflows/release-assets.yml` (`-f tag=vX.Y.Z`), OR push an annotated tag with no pre-existing release, then verify `isDraft: false` and all `3N + 1` assets + `SHA256SUMS.txt`.
  - Generate the paste-ready Hexagon Math submission card via `python3 -W error tests/build_hexagon_bundles.py --hexagon-packet <slug>`.
