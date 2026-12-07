# Policy

Guidelines for research integrity, transparency, model separation, licensing, and repository hygiene in **Morpheus**.

## 1. AI Assistance, Symmetric Attribution & Provenance

- **Sole human authorship & scholarly AI disclosure:** Ergentics is the sole author responsible for scientific direction, methodology, review, and content. Following standard scholarly practice on AI disclosure, AI assistants are never listed as authors and are credited transparently under uniform attribution bounds in [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md), [`PROVENANCE.md`](PROVENANCE.md), and the manuscript's *Contributions and provenance* section.
- **Uniform marker scheme (symmetric across AI assistants):**
  - `[E]` — by Ergentics.
  - `[GB]` / `[G4N]` — statement, proof, and computation by Grok Bot (`GB`) or Gemini 4 Neon (`G4N`), respectively (extensible to future assistants via a consistent short code).
  - `[E→GB]` / `[E→G4N]` — question, direction, or methodology set by Ergentics, with statement, proof, and computation by the named AI assistant.
  - `[lit.]` — result from the cited literature, re-checked computationally/formally.
  - `[X]` — cross-verified across at least two independent toolchains (zero shared cached outputs); `independently E→<AI>` marks an independent derivation reached in a second toolchain.
- **Lexical discipline:** Match terminology and citations consistently to established mathematical, physical, and music-theory literature.
- **Baseline auditability:** Archive versioned manuscripts and artifacts cleanly with SHA-256 checksums in [`PROVENANCE.md`](PROVENANCE.md) so revisions remain auditable.
- **Keep negatives:** Record refuted hypotheses, obstructions, negative controls, and engineering traps permanently in [`NEGATIVES.md`](NEGATIVES.md) with their exact scope boundaries so they are neither repeated nor lost when rechecking under relaxed hypotheses.
- **Active Model Allowlist (`Gemini` + First-Party `Morpheus` Only):** Only **Gemini** models (`Gemini*`) and **first-party Morpheus-built models/provers** (`Morpheus*`) are permitted to operate actively on this repository (enforced mechanically by `S11_MODEL_ALLOWLIST` across [`data/safety/unsafe_policy.json`](data/safety/unsafe_policy.json), [`tests/unsafe_audit.py`](tests/unsafe_audit.py), [`tests/safety_rust/`](tests/safety_rust/), [`lattice/`](lattice/), [`morpheus/`](morpheus/), [`tests/safety_lean/`](tests/safety_lean/), and [`tests/safety_cpp/`](tests/safety_cpp/)). Historical read-only provenance records for archived `[GB]` and `Epsilon` artifacts are preserved verbatim under Rule 5 without granting active runtime access to external third-party agent backends.
- Unverified claims, references, or external computational results must be labeled honestly until independently reproduced in this repository.

## 2. Verification Standards

All verification follows Ergentics' **Correspondence Principle**, **Code-vs-Data Non-Conflation**, and the **D / R / P / Seam SWE-sweep protocol** defined in [`METHODOLOGY.md`](METHODOLOGY.md). Keep verification tiers clearly separated:

1. **Single-Toolchain AI-Assisted (`[GB]`, `[E→GB]`, `[G4N]`, `[E→G4N]`):** Results derived and audited within one toolchain.
2. **Cross-Verified (`[X]`):** Results independently reproduced from first principles across separate toolchains (zero reads of cached upstream data), via D/R/P/Seam SWE-sweeps and RCT/calibration checks, recorded in [`CONTRIBUTIONS.md`](CONTRIBUTIONS.md).
3. **Formal:** Machine-checked proofs (e.g., Lean 4 without Mathlib) with zero `sorryAx` and zero unreviewed axioms.

## 3. Code Depth, Comments & Non-Conflation

- Lay out open-source code deeply and thoroughly so mathematical steps and verification logic are directly inspectable; keep comments tight and to the point.
- **No lingering scaffolding or hardcoded shortcuts:** Prefer real foundations over temporary fixtures; actively monitor for and remove superseded scaffolding before committing.
- **Do not conflate data with code:** Code (executable logic, proofs, verifiers) and Data (cached tables, empirical measurements, external lookups, audit logs) are two distinct models and must stay structurally separated. Assertions over cached data files do not constitute independent code execution.
- Never commit credentials, API keys, tokens, `.env` files, private keys, or personal data.
- Never commit absolute local filesystem paths, workstation usernames, or embedded file-path metadata in assets. Use repository-relative paths only.

## 4. Dual Licensing & Dependencies

- **Code Model (`code/`, `ergentics/`, `lean/`, `swiftpp/`, `rust/`, `tests/`, `papers/<slug>/{code,cpp,lean,rust}/`, `reconciliation/*/code/`, `media/*.py`, `Makefile`):** [MIT License](LICENSE) ([`LICENSES/MIT.txt`](LICENSES/MIT.txt)).
- **Paper & Data Model (`paper/`, `arxiv/`, `figures/`, `audits/`, `cleanroom/`, `data/`, `papers/<slug>/{paper,arxiv,data,cleanroom}/`, `reconciliation/`, and documentation):** [CC BY 4.0](LICENSE-paper) ([`LICENSES/CC-BY-4.0.txt`](LICENSES/CC-BY-4.0.txt)).
- Third-party code dependencies must use MIT-compatible permissive licenses (e.g., MIT, Apache-2.0, BSD) unless explicitly approved by the maintainer.

## 5. Repeatable Reconciliation, Continuous Testing & Release Workflow

Every research or paper-update cycle follows a single consistent pattern:

1. **ADPIE execution (`Assess → Diagnose → Plan → Implement → Evaluate`):** Develop and verify changes against first-principles tests and formal oracles without mutating prior tagged or frozen baselines (`CI-10` locks) in place.
2. **Multi-plane zero-shared-data verification & reconciliation (`reconciliation/`):** Independently cross-check all claims across Pure Python (`--check-only`), Zero-Crate Rust, Dual-Compiler C++20 (`g++` & `clang++`), and Live Kernel-Compiled Zero-Mathlib Lean 4.36.0 (`0 sorryAx`, `0 Lean.ofReduceBool`), logging any bidirectional reconciliation packets or portfolio retrospectives in `reconciliation/`.
3. **Full manuscript & metadata sync:** Whenever any canonical AMS `LaTeX` manuscript (`paper/prime-cadences.tex` or `papers/<slug>/paper/*.tex`) is added or updated:
   - Rebuild the canonical `.pdf` and `.bbl` cleanly via `latexmk` (`0` errors, `0` warnings, `0` overfull hboxes, `0` local-path metadata) and remove LaTeX auxiliaries.
   - Rebuild the standalone-verified neutral `0/0` ownership arXiv bundle under `arxiv/` or `papers/<slug>/arxiv/`.
   - Sync the 1-to-1 GFM mirror, `CONTRIBUTIONS.md`, `NEGATIVES.md`, `CALIBRATIONS.md`, `README.md`, `papers/README.md`, `data/zenodo/paper_dois.json` (+ `data/zenodo/MANIFEST.sha256`), `CITATION.cff` (umbrella repository version/date), and `CHANGELOG.md` (moving released items from `[Unreleased]` into `## [X.Y.Z] - YYYY-MM-DD`).
   - Recompute and verify every SHA-256 in `PROVENANCE.md` and all repo-root-relative `MANIFEST.sha256` files.
4. **Pre-commit & Continuous-Testing CI gate:** Run [`tests/content_integrity_audit.py`](tests/content_integrity_audit.py) (`14/14` gates incl. `CI-5` editorial & LaTeX/BibTeX integrity, `CI-11` cross-paper mathematical seam parity, `CI-12` Universal Lexicon, `CI-13` workflow/release/DOI sync, & `CI-14` end-to-end formalization ledger) and verify all 6 GitHub Actions PR jobs pass green — [`.github/workflows/continuous-testing.yml`](.github/workflows/continuous-testing.yml) (`content-integrity`, `python-verifiers`, `rust-and-cpp-verifiers` under both `g++` & `clang++`, `lean-formal-oracles`, `mathlib-formalization`) and [`.github/workflows/security.yml`](.github/workflows/security.yml) (`hygiene-check`).
5. **Versioned immutable GitHub release on paper update (Rule 11):** Because GitHub Immutable Releases lock tags and assets upon publication (`NEG-E11`), cut releases only when a paper manuscript is added or updated (keeping non-manuscript code/CI/governance improvements under `CHANGELOG.md` `## [Unreleased]`). Trigger [`.github/workflows/release-assets.yml`](.github/workflows/release-assets.yml) by pushing an annotated `vX.Y.Z` tag on `main` (or via `workflow_dispatch` targeting a `--draft` release); the workflow verifies PDF, neutral-tar (`0/0`), and deterministic zero-`.bbl` Hexagon `.zip` hygiene across all `12/12` canonical manuscripts (`37` assets: `12` PDFs + `12` arXiv `.tar.gz` + `12` Hexagon `.zip` + `SHA256SUMS.txt`), uploads all assets before publication, and atomically seals the immutable release.
6. **Two-Tier DataCite/Zenodo DOI Architecture (`NEG-E13`):** Keep the monorepo intact while granting every canonical manuscript its own independent, citable Preprint Concept + Version DOI:
   - **Tier 1 (Repository Archive DOI):** Root [`CITATION.cff`](CITATION.cff) carries umbrella **Morpheus Research Program & Four-Plane Verification Suite** metadata (`type: software`, `license: [MIT, CC-BY-4.0]`, repository archive DOI `10.5281/zenodo.24727553`), so the native GitHub ↔ Zenodo webhook archives each tagged release cleanly as a unified software/code+data collection.
   - **Tier 2 (Standalone Per-Paper Preprint DOIs):** [`data/zenodo/paper_dois.json`](data/zenodo/paper_dois.json) (Data Model, CC BY 4.0, manifested in [`data/zenodo/MANIFEST.sha256`](data/zenodo/MANIFEST.sha256)) tracks per-paper metadata and minted Zenodo Concept/Version DOIs for all `12/12` canonical AMS `LaTeX` manuscripts. [`tests/zenodo_paper_publisher.py`](tests/zenodo_paper_publisher.py) (Code Model, MIT, zero external dependencies) and manual workflow [`.github/workflows/zenodo-paper-dois.yml`](.github/workflows/zenodo-paper-dois.yml) (`dry-run` / `draft` / `publish` across `sandbox` / `production`, authenticated strictly via GitHub Actions secrets `ZENODO_TOKEN` / `ZENODO_SANDBOX_TOKEN`) mint or version each paper independently as `publication/preprint` with strictly its own 3 files (PDF + arXiv `.tar.gz` + zero-`.bbl` Hexagon `.zip`), fail-fast DataCite HTML abstract, sole human author `Ergentics`, and `isSupplementedBy` → `10.5281/zenodo.24727553`.
7. **Title & Abstract Editorial Standard (New Work — Papers #16+):** Every newly added canonical manuscript (`Papers #16+`, while grandfathering frozen/published Papers `#01–#15` through `v1.5.1` per Rule 5) must separate **theorem-level signal** in the title and abstract from **execution telemetry** in Section 1, tables, and [`FORMALIZATION_LEDGER.md`](FORMALIZATION_LEDGER.md), enforced mechanically by Gate `CI-5` in [`tests/content_integrity_audit.py`](tests/content_integrity_audit.py):
   - **Title:** Target `6–14` words; hard ceiling **`<= 16` words** and **`<= 120` plain-text characters**. State one main claim or object (optional short `Main Claim: Key Mechanism` subtitle). Exclude internal ledger/paper IDs (`WP *`, `PC-*`, `NEG-*`, `RCT-*`), fractional bookkeeping (`50/50`), stacked multi-clause `via A, B, and C` method chains, and portfolio-synthesis tag-ons.
   - **Abstract:** Target `140–220` words; hard ceiling **`<= 250` words** and **`<= 2` paragraphs** following the four-move scholarly arc in [`METHODOLOGY.md`](METHODOLOGY.md) §6 (Context → Main Theorem → Core Proof Mechanism → 1-sentence multi-plane & Lean 4 / Mathlib4 verification summary). Exclude internal repository IDs (`NEG-[MEW]*`, `WP *`, `PC-*`, `RCT-*`), hex digests or PRNG/compiler telemetry (`0x...`, `SplitMix64`, `uncert=`, `ovf=`, `g++/clang++`, `diff -u`), and custom preamble `\newcommand` / `\DeclareMathOperator` macros (use standard AMS/LaTeX math inside `\begin{abstract}` so Hexagon Math, arXiv, and Zenodo parse cleanly).
   - **Keywords:** Strictly `<= 10` tags in `\keywords{...}` (matching Hexagon Math's 10-tag cap).
