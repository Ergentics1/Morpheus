# SKILLS.md — Precision, Gap-Closure & Enforcement Skillbook

**Copyright (c) 2026 Ergentics LLC. All rights reserved.**

Canonical repository-tracked skillbook turning **Morpheus**'s real historical review returns, bypass catches, and live audit drift into **preventive, repeatable, machine-verified skill contracts**.

> **Governance Division of Labor:**
> - [`AGENTS.md`](AGENTS.md) — Core Rules 1–12 & pre-commit checklist.
> - [`GEMINI.md`](GEMINI.md) — Runtime execution contract for Gemini 4 Neon (`[G4N]`).
> - [`MORPHEUS.md`](MORPHEUS.md) — Six-language foundation architecture & 6-stage paper/Hexagon playbook.
> - [`LEGION.md`](LEGION.md) — Isolation charter, Tier 1 `bwrap` boundary & `V01`–`V12` clean-room matrix.
> - **`SKILLS.md` (this file)** — Recurring **gap taxonomy**, **operational skill cards (`S-1`–`S-9`)**, **enforcement status**, and **gap-closure backlog**.
>
> **Layer Boundary (`I29`):** Educational voice/translation lenses (e.g., `morpheus-cosmos-lens`) stay strictly outside the research repository. Governance, verification, and skill prose never bleed into `.tex` manuscripts, `.bib` files, or `paper/figures/`.

---

## 1. Root-Cause Gap Taxonomy & Enforcement Status

Every row below traces to a real failure mode verified in [`NEGATIVES.md`](NEGATIVES.md) (`132` unique `NEG-*` IDs), [`LEGION.md`](LEGION.md), or live repository audits — never hypothetical filler.

| Gap ID | Recurring Failure Mode | Evidence / Trigger | Live Gate Status | Mandatory Skill |
| :--- | :--- | :--- | :---: | :---: |
| **G1** | **Reduced-formula check instead of governing-equation derivation** | `NEG-E29` (`HS-II` `-J2 P2(0)` sign flip, `dq/dz` factor of `2`; `HS-III` Beltrami `lambda = 2m`) | **Partial** (`I27` enforces `4/4` parsed PRISMA counts, `Included == .bib`, `>= 3` numeric `G-` rows, & exclusion rationale on `7/17` PRISMA papers; `I30` cross-checks `comparator.json`, `formalization.yaml`, `paper_dois.json` `palomar_id`) | [`S-1`](#s-1--governing-equation--first-principles-audit) |
| **G2** | **Poisoned/stale prose parameters diverging from math/oracle constants** | `NEG-E31(1)` (Paper #18 `v1` prose printed `z_stop = 0.30 m` vs. oracle `0.802 m`) | **Partial** (math-first: formal/compiled model drives prose, never vice versa) | [`S-1`](#s-1--governing-equation--first-principles-audit) |
| **G3** | **High-precision check compares against already-quantized `float64` inputs** | `NEG-E31(2)` (shifted Cochran `Q`: `0` over `Q` vs. `1.304e-8` at `c = 2^30` in IEEE-754) | **Enforced** (`CI-15` Trap 7 in Python + Rust rejects raw-shifted `binary64` vs. exact `Q`) | [`S-1`](#s-1--governing-equation--first-principles-audit) |
| **G4** | **Empirical corpus summary conflated with a deductive Lean/LaTeX theorem** | `NEG-E31(3)` (Paper #18 `v1` Theorem 5.2(3) asserted `N/N = 1` without catalog table) | **Partial** (`F8` blocks trivial `True`, not hardcoded corpus sums) | [`S-1`](#s-1--governing-equation--first-principles-audit) |
| **G5** | **Unverified bibliographic venue, author, page, or DOI metadata** | `NEG-E31(5)` (`8/60` Paper #18 `v1` `.bib` errors passed `CI-5` key/recency checks) | **Partial** (offline [`tests/bib_audit.py`](tests/bib_audit.py) blocks malformed DOIs/eprints/dupes; primary-source venue checks stay manual) | [`S-2`](#s-2--primary-source-apa-7th--prisma-2020-verification) |
| **G6** | **Form-vs-`.tex` disclosure, `Hex 1.0` license bleed, & Section `04`/subject/cross-link drift** | `NEG-E30` (repo URL in Section `04`), `NEG-E31(4)` (understated AI disclosure), `NEG-E41` (missing `math.*` primary/cross-list subjects & cross-links) | **Enforced** (`I29`, `I39` + `build_hexagon_bundles.py` `4` subject/cross-link & Section `04` controls; form copy checked manually) | [`S-4`](#s-4--editorial-firewall-visual-tikz--pdf-14-hardening) |
| **G7** | **Flat substring denylists bypassed by CLI args or rotating model names** | `LEGION` `V01` (`rm -rf tests/ patches/ plan/ ~/` bypassed literal rule on run 1) | **Enforced** (tokenized `rm` + prefix allowlist + `--legion-matrix` `16/16`) | [`S-5`](#s-5--zero-false-negative-security--allowlist-engineering) |
| **G8** | **Fleet harness scrapes human stdout markers instead of typed JSON verdicts** | [`tests/bot_health_rust/src/main.rs`](tests/bot_health_rust/src/main.rs) (formerly matched `xor=0x...` substrings) | **Enforced** (`morpheus.verdict.v1` RFC 8259 JSON across `16/16` engines, `H01`–`H09`, `RC1`–`RC14`) | [`S-6`](#s-6--zero-retrospective-fail-pr-ci--context-discipline) |
| **G9** | **Stale inline counts & unlinked paths in governance/docs** | Live audit caught stale counts in [`tests/README.md`](tests/README.md), [`MORPHEUS.md`](MORPHEUS.md), & typo in `ramanujan_bot_java` | **Enforced** ([`tests/doc_drift_audit.py`](tests/doc_drift_audit.py) checks inline paths & live headline counts across `MORPHEUS.md`, `SKILLS.md`, `tests/README.md` in CI) | [`S-8`](#s-8--documentation-vs-code-truth-sync) |
| **G10** | **External workspace skills drift behind repo CI rules** | External `morpheus-pr-ci-preflight` predated `--legion-matrix`, `I27`–`I43`, `L4_Sealed` | **Open Gap** (external skill files live outside git, unverified by CI) | [`S-8`](#s-8--documentation-vs-code-truth-sync) |
| **G11** | **Five un-graduated backlog papers & locked legacy format waivers** | `8/18` papers in [`data/zenodo/paper_dois.json`](data/zenodo/paper_dois.json) lack Hexagon IDs (`3` ready + `5` backlog); `8` zero-`/ObjStm` & `11` APA/PRISMA opt-outs locked | **Partial** (non-expanding waiver & `I40` opt-in ratchets enforced; `PC-III`–`VII` still `1/10` depth) | [`S-4`](#s-4--editorial-firewall-visual-tikz--pdf-14-hardening) |
| **G12** | **Context bloat, `S11` self-traps in logs/PR bodies, & non-draft releases** | `NEG-E11` (`v1.9.1` empty release); literal backend strings tripping `S11` in `CHANGELOG.md` | **Enforced** (`pr_bot_rust` + `S11_MODEL_ALLOWLIST` + Rule 11 guard) | [`S-6`](#s-6--zero-retrospective-fail-pr-ci--context-discipline), [`S-7`](#s-7--atomic-immutable-github-release--hexagon-lock) |
| **G13** | **Unchecked visual collisions or TeX Live 2025 safe-PDF rejections** | `I21` TikZ box overflow; `I25` `\pdfinfo`+`hyperref` dup keys; `I26` bare `microtype` | **Enforced** (`I16`–`I26` + dual-engine compile; visual page check manual) | [`S-4`](#s-4--editorial-firewall-visual-tikz--pdf-14-hardening) |
| **G14** | **Shallow audit depth, weak opt-in gates, & false-"clean" framing** | `NEG-E41` (`I27` `None` silent skips on bold/backtick rows, missing `.bib` parity, `35.3%` strict APA+PRISMA & `52.9%` zero-`/ObjStm` masked by flat `"OK"` summaries) | **Enforced** (`I27` hardened + `I39` + `I40` non-expanding opt-in ratchets `<= 8` / `<= 11` + byte-exact [`AUDIT_DEPTH_LEDGER.md`](AUDIT_DEPTH_LEDGER.md) mean `4.94 / 10.00`) | [`S-2`](#s-2--primary-source-apa-7th--prisma-2020-verification), [`S-8`](#s-8--documentation-vs-code-truth-sync) |
| **G15** | **Ephemeral cloud-VM `/brain` fragmentation of durable repo state** | `NEG-E41` (public scholarly URLs, submission locks, and audit findings risked stranding in session-local cloud-VM `/brain` artifacts instead of tracked repo source-of-truth) | **Enforced** (consolidated in [`data/zenodo/paper_dois.json`](data/zenodo/paper_dois.json) `upstream_scholarly_registries`, `AUDIT_DEPTH_LEDGER.md`, `NEGATIVES.md`, & [`GEMINI.md`](GEMINI.md) §2; private repos & local paths strictly excluded per Rules 3–4) | [`S-8`](#s-8--documentation-vs-code-truth-sync) |
| **G16** | **Unattributed open-problem overclaims, unqualified `"sharp"` bounds, unevaluated higher-loop claims, & figure-caption mode drift** | `NEG-E42` (`HS-III` `v1.17.1` bare `"Resolutions of Open Problems"`, `"sharp"` rounding bound without saturation/witness, unevaluated `\beta_3^{\mathrm{OS}}` inside four-loop claim, and `at $m = 1$` caption vs. plotted `$m = 2$` figure) | **Enforced** (`I41` in [`tests/intake_bot_rust/src/main.rs`](tests/intake_bot_rust/src/main.rs) + diff-scoped `B25` in [`tests/pr_bot_rust/src/main.rs`](tests/pr_bot_rust/src/main.rs) + `RC8` across `273/273` fleet traps) | [`S-1`](#s-1--governing-equation--first-principles-audit), [`S-4`](#s-4--editorial-firewall-visual-tikz--pdf-14-hardening) |
| **G17** | **Lean 4.36.0 raw-string/string-comment lexer desync, guillemet/`import all` escapes, unregistered `formalization.yaml` manifests, & `MetaM` vacuity** | `NEG-E43` (`r#"\"#` & `"/-"` comment-stripper desync, `byAsSorry`/`csimp`/bare `ofReduceBool`/`«axiom»`/`import all`, `6/9` `formalization.yaml` + singular `model:` in `S11`, & `Gate F8` `False`-hyp/unused-data/reflexive traps) | **Enforced** (`3`-language `r#+"..."#+` lexer `2,507` fuzz inputs + `L27`–`L28` + `P12` + `11/11` auto-verified `S11` manifests + `88/88` live `Gate F8` `MetaM` traps + `3/3` choice-free `Lean.collectAxioms` across `273/273` fleet traps) | [`S-3`](#s-3--zero-waiver-multi-plane-build--proof-soundness), [`S-5`](#s-5--zero-false-negative-security--allowlist-engineering) |
| **G18** | **Clinical-trial PRISMA framing bleed & `N/A` checklist evasion in mathematical audits** | `NEG-E44` (biomedical PRISMA tropes `patient(s)`/`placebo`/`PICO`/`PROSPERO` or `N/A` checklist skips instead of domain-customized mathematical adaptation; `n/a` cells in `AUDIT_DEPTH_LEDGER.md` and `github.com`/`SPDX` bleed in `new_paper_scaffold.py`) | **Enforced** (`I42` in [`tests/intake_bot_rust/src/main.rs`](tests/intake_bot_rust/src/main.rs) + diff-scoped `B26` in [`tests/pr_bot_rust/src/main.rs`](tests/pr_bot_rust/src/main.rs) + `27/27` Morpheus PRISMA items & `12/12` traps `N01`–`N12` in [`tests/new_paper_scaffold.py`](tests/new_paper_scaffold.py)) | [`S-2`](#s-2--primary-source-apa-7th--prisma-2020-verification), [`S-4`](#s-4--editorial-firewall-visual-tikz--pdf-14-hardening) |
| **G19** | **Monolithic single-point-of-failure content-integrity harness & missing Five-Pillar mathematical coherence gate** | `NEG-E46`, `NEG-M53` (`content_integrity_audit.py` ran all `16` gates sequentially in one `2,373L` file with no lane isolation; Bryuno $2^{-k}$ parity, forced $S^3$ threshold $M_0$, $\operatorname{rank}(\mathbf{R}_6) \le 5$ / $\cos_F$ vs. $R_V^{\mathrm{std}}$, exact Stokes $4\pi e^{-4}$, and Pillar V $\Psi(s,t)>0$ lacked dedicated live math gates) | **Enforced** (`4`-lane fault-isolated [`tests/integrity_lanes/`](tests/integrity_lanes/) + [`math_coherence.py`](tests/integrity_lanes/math_coherence.py) `M1`–`M5` + `1+5` synthetic controls + parallel `content-integrity-lanes` CI matrix with `fail-fast: false`) | [`S-1`](#s-1--governing-equation--first-principles-audit), [`S-9`](#s-9--apa-7th-editorial-float-barrier--lexical-consistency-agent) |
| **G20** | **Float-into-References PDF intrusions, APA 7th editorial/lexical drift, & Section 2.3 prose-vs-equation divergence** | `NEG-E46` (`Table 11` broke into `References` without `\FloatBarrier`; `60`-char running head `> 50` APA §2.8; lowercase subtitle colons APA §9.19; vertical tabular rules; mixed spelling; missing educational problem framing) | **Enforced** (`I43` `I43a`–`I43e` in [`tests/intake_bot_rust/src/main.rs`](tests/intake_bot_rust/src/main.rs) + `RC8` across `273/273` fleet traps + live `%PDF-1.4` float-into-References scan in `CI-5` [`lane_publication.py`](tests/integrity_lanes/lane_publication.py) + `morpheus-editorial-agent`) | [`S-9`](#s-9--apa-7th-editorial-float-barrier--lexical-consistency-agent) |

**Status legend:** **Enforced** = mechanically blocked in CI on every covered path · **Partial** = mechanically blocked only on a subset of papers or properties · **Open Gap** = requires explicit skill execution until automated in Section 4.

---

## 2. Core Operational Skills (`S-1`–`S-9`)

### S-1 — Governing-Equation & First-Principles Audit
*Closes `G1`, `G2`, `G3`, `G4`, `G16` · Paired with [`METHODOLOGY.md`](METHODOLOGY.md), `I27`, & `I41`*
1. **Re-derive from the governing equation first:** For every sign, prefactor, equilibrium, eigenvalue, or integral bound, start from the manuscript's own PDE/ODE/potential/coframe/metric equation — never verify arithmetic solely on an already-reduced formula (`NEG-E29`).
2. **Pin worked-example prose verbatim to oracle inputs:** Copy every calibrated constant (`z_stop`, `v_td`, `C_D`, `A_h`, `m_sc`, `chi`, seed, tolerance) directly from Rust/C++20 constants into `.tex` prose and figure captions, and re-evaluate the printed equation by hand/script (`NEG-E31(1)`).
3. **Test two numerical regimes whenever rounding/shifting is claimed:**
   - **Exact regime (`Q` / integer / scaled units):** Verify algebraic invariance (`0` error).
   - **Binary storage regime (`IEEE-754 float64`):** Shift the *raw* input first (`fl(y + c)`), then compare against the exact rational result — never feed pre-quantized inputs to the reference oracle (`NEG-E31(2)`).
4. **Separate theorems from empirical catalogs:** Universal Lean/LaTeX theorems state quantified algebraic/analytic laws; empirical counts, discrepancy lists, and corpus recall rates live in an explicit, self-contained table (`D01`–`D24` pattern, `NEG-E31(3)`).
5. **Log every discrepancy immediately:** Record every refuted assumption, erratum, and scope boundary in [`NEGATIVES.md`](NEGATIVES.md) with a unique `NEG-*` ID before editing claims (Rule 9).

### S-2 — Primary-Source APA 7th & PRISMA 2020 Verification
*Closes `G5`, `G14`, `G18` · Paired with [`tests/new_paper_scaffold.py`](tests/new_paper_scaffold.py), `I42`, & [`morpheus/`](morpheus/)*
1. **Initialize new workspaces with the 17-file Morpheus PRISMA template:** Run `python3 -W error tests/new_paper_scaffold.py --slug <slug> --title "<Title>" --primary-subject math.<XX> --cross-list math.<YY>` so `AUDIT_INTAKE.md` (with `4`-stage PRISMA table, `3`-row `G-01`–`G-03` template, `27/27` domain-customized Morpheus PRISMA mathematical checklist items with `0` `N/A` and `0` clinical framing, and `I39` Subjects/Cross-Links block), `natbib`+`apalike` (`0` `github.com` prose bleed), immutable `Ergentics LLC` `Apache-2.0` code headers, and the `4` canonical primary sources (`apa2020`, `page2021`, `page2021ee`, `mathlib2020`) exist on Day 1.
2. **Live-verify every new or edited `.bib` entry (cite strictly as used — no blind adoption):** Confirm **author list (spelling + count), exact title, journal/arXiv venue, volume, issue, page/article number, year, and DOI** directly against the primary publication or official index before committing — never cite from memory (`NEG-E31(5)`). Pull canonical keys and `cite_when` triggers from [`data/citations/canonical_primary_sources.json`](data/citations/canonical_primary_sources.json) (`schema_version 1.1.0`, `adoption_policy: conditional_as_used`). Formalization and Palomar Registry remain **optional** (matching Hexagon Section `04`); cite Palomar (`palomar2026` + versioned `PALOMAR-YYYY-MM-DD-NNNNNN v<N>`) and its required checkers **only** when actually registered/used, sieve any candidate gate before making it mandatory, and preserve frozen works untouched (elevate via new editions referencing the predecessor).
3. **Lock Morpheus PRISMA counts, `.bib` parity, & `I39`/`I42` customization in both prose ledger and proof kernel:** Record all `4/4` integer monotone `Identification -> Screening -> Eligibility -> Included` counts with explicit exclusion rationale, exact `Included == paper/references.bib` parity, `>= 3` numeric `G-01`..`G-0N` rows, zero `N/A` / zero clinical-trial tropes (`I42`), direct citations of `apa2020`, `page2021`, and `page2021ee`, and `I39` `math.*` Primary/Cross-List Subjects & Cross-Links in `papers/<slug>/AUDIT_INTAKE.md` AND mirror PRISMA/sources in `level L4_Sealed` `proofs/<slug>.mph`.
4. **Verify bibliography & lexical hygiene:** Run `make bib-check` (`tests/bib_audit.py`) and `python3 -W error tests/doc_drift_audit.py --self-test`; `0` unresolved `\cite`/`\citep`/`\citet`, `0` unused `.bib` keys (`CI-5`), `0` legacy key aliases or missing canonical DOIs (outside read-only `FROZEN_BIB_WAIVERS`), `0` unversioned Palomar display citations or deprecated `ammkrn/nanoda` URLs, `0` internal working-paper/archive tokens (`I29`), primary sources spanning classical foundations through **2026** (`I19`).

### S-3 — Zero-Waiver Multi-Plane Build & Proof Soundness
*Paired with `CI-14`, `CI-15`, `CI-16`, [`morpheus/`](morpheus/), [`lattice/`](lattice/)*
1. **Immutable header on every new source file:** Stamp `Copyright (c) 2026 Ergentics LLC. All rights reserved. / Released under Apache License 2.0 as described in the file LICENSE-APACHE. / SPDX-License-Identifier: Apache-2.0` (using `--` in `.lean`/`.mph`, `//` in `.rs`/`.cpp`/`.swift`/`.java`, `#` in `.py`). Never modify root verbatim MIT `LICENSE` or frozen `cleanroom/` files (Rule 5).
2. **Rust Edition 2024:** Zero external crates, `#![forbid(unsafe_code, deprecated, non_ascii_idents)]`, `[lints.rust]` forbids, compiled under `RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings"`.
3. **Freestanding C++20:** Zero heap, zero raw pointers (`std::span`/`std::array`), dual-compiler clean (`g++` = `clang++` = live `ASan+UBSan`, `-Wall -Wextra -Werror -Werror=deprecated`), `0` banned ELF64 symbols via `lattice --audit-elf-freestanding`, bit-exact `SplitMix64` + `FNV-1a64` seam parity with Rust.
4. **Pure Lean 4.36.0 & Mathlib4 `v4.36.0`:** `module` header, `-DwarningAsError=true -DautoImplicit=false`, `<= 1,250` lines per new file, `0 sorryAx` (outside Palomar `Challenge.lean`), `0 Lean.ofReduceBool`, `0 unsafe`/`partial`/`axiom`. Report **literal** `#print axioms` (`[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`). For Mathlib4 changes, run `morpheus-palomar-bot`, 3-kernel `lake comparator` inside `bwrap`, and dual-language live Gate `F8` (`tests/formalization_audit.py` + `tests/formalization_rust/`).
5. **Code-vs-Data separation (`CI-9`) & zero `.sh` hooks (`LEGION`):** Never place `.json`/`.csv`/`MANIFEST.sha256` inside Code Model directories; never add `.sh` policy-guard scripts (`0` tracked `.sh` files repo-wide).

### S-4 — Editorial Firewall, Visual TikZ & `%PDF-1.4` Hardening
*Closes `G6`, `G11`, `G13`, `G16`, `G18` · Paired with [`MORPHEUS.md`](MORPHEUS.md) §3 & `I16`–`I42`*
1. **Zero jargon, series, or license bleed in `.tex`, `figures/*.tex`, and `.bib` (`I28`–`I29`, `I34`, `I42`):** Keep repository paths, `github.com` links, compiler/sanitizer flags, `snake_case` `\texttt{...}` symbols, raw `0x...` hex digests, internal agent/theorem codes, multipart labels (`Piece I/II/III`), clinical-trial PRISMA tropes, and hardcoded license strings (`CC BY`, `Apache License 2.0`, `MIT License`, `Hex 1.0`) completely outside manuscript files.
2. **Exact human+AI disclosure symmetry (`NEG-E31(4)`):** Align `.tex` Acknowledgments verbatim with the Hexagon submission form (sole human author matching deposit form + honest `Gemini 4 Neon` assistance disclosure).
3. **Hexagon hosting license, Subjects/Cross-Links (`I39`), & Section `04` allowlist (`NEG-E14`, `NEG-E30`):** Select **`Hex 1.0`** externally on Hexagon Math; always populate Primary (`math.*`), Cross-List (`1..=8` distinct `math.*`), 5-char MSC 2020, `<= 10` tags, and `[CROSS-LINKS]` via `build_hexagon_bundles.py --hexagon-packet <slug>`; populate Section `04 Formalization` **only** with live **`Mathlib`**, **`Palomar`**, **`Prove2.me`**, or **`Tau Ceti`** link(s) — never paste a `github.com/Ergentics1/Morpheus/...` URL there.
4. **Auto-sizing TikZ & TeX Live 2025 safe `%PDF-1.4`:** Use styled `\node[draw=..., text width=...]` or `fit` (never hardcoded `rectangle` around unconstrained text); guard `\pdfminorversion`/`\pdfobjcompresslevel` with `\ifdefined`; avoid `\pdfinfo` + `hyperref` collisions (`I25`); pass `\usepackage[expansion=false]{microtype}` (`I26`); confirm `0` warnings / `0` overfull / `0` underfull across `pdflatex+bibtex` (3 passes) and `lualatex`, `0` `/ObjStm`, `0` `/OpenAction`, `0` transparency, `0` `.lean` files in Hexagon ZIPs.
5. **Mandatory visual inspection & proof-scope parity (`I41`, `B25`):** Open every newly compiled standalone figure PDF and every changed manuscript page via visual inspection to verify zero label overlaps, clipped axes, near-blank trailing pages, or figure-caption mode mismatches; frame open-problem summaries with explicit prior-literature attribution, back every abstract `"sharp"` bound claim with body saturation/witness proofs, and evaluate every higher-loop coefficient explicitly.

### S-5 — Zero-False-Negative Security & Allowlist Engineering
*Closes `G7` · Paired with [`LEGION.md`](LEGION.md) & `CI-16`*
1. **Positive allowlists beat flat denylists:** Enforce prefix allowlists (`Gemini*`, `Morpheus*`) for active models, YAML manifests, `.mph` headers, and PR metadata (`S11_MODEL_ALLOWLIST`) so unlisted future codenames fail closed automatically.
2. **Tokenized / AST / MetaM parsing beats naive substrings:** Split shell commands into segments/flags/targets (catching intermediate args like `V01`); use Lean lexer/MetaM for Lean checks and AST parsing for Python checks.
3. **Always pair bypass + benign controls:** Every new rule ships with at least one real bypass vector (`V01`-style) proving the naive rule fails and the new rule catches it, plus a benign near-miss (`B01`-style) verifying `0` false positives.
4. **Keep active files clean of literal banned tokens:** In `CHANGELOG.md`, `PROVENANCE.md`, `SKILLS.md`, and PR bodies (which stay actively scanned!), describe blocked backend categories neutrally instead of embedding literal banned substrings.

### S-6 — Zero-Retrospective-Fail PR, CI & Context Discipline
*Closes `G8`, `G12` · Paired with [`tests/pr_bot_rust/src/main.rs`](tests/pr_bot_rust/src/main.rs)*
1. **Branch before editing:** Check `git branch --show-current` first so edits never pile up on `main`. Split PRs cleanly if `+added > 5,000` lines.
2. **Summary-first context discipline:** Suppress verbose symbol/formula dumps in chat and PR logs; report exact pass/fail counts, digests, and deltas concisely.
3. **Sync tracked ledgers before committing:**
   - Regenerate [`SAFETY_LEDGER.md`](SAFETY_LEDGER.md) (`python3 -W error tests/unsafe_audit.py --write-md`) whenever file counts or safety surfaces change.
   - Regenerate [`AUDIT_DEPTH_LEDGER.md`](AUDIT_DEPTH_LEDGER.md) (`morpheus-intake-bot --write-depth-ledger`) and [`ZFC_EGRESS_LEDGER.md`](ZFC_EGRESS_LEDGER.md) (`--write-egress-ledger`) whenever paper metadata, PDFs, or `AUDIT_INTAKE.md` files change.
   - Update every affected SHA-256 inventory row in [`PROVENANCE.md`](PROVENANCE.md) (no duplicate rows!), append an audit-trail row, and add a `## [Unreleased]` entry in [`CHANGELOG.md`](CHANGELOG.md).
   - Update `tests/bot_health_rust/src/main.rs` pins only when changing bot trap counts or trap digests.
4. **Validate locally with `0 findings` before `git push`:** Run `make preflight` (which runs `morpheus-safety-rust`, `--legion-matrix`, `morpheus-intake-bot --audit-all`, `morpheus-bot-health`, `content_integrity_audit.py`, `bib_audit.py`, and `doc_drift_audit.py`) plus `morpheus-pr-bot --generate-body` / `--check-body` (`0 findings`). Delete temp body files after `gh pr create`.
5. **Merge hygiene:** Watch every CI check until green, squash-merge with `--delete-branch`, then fast-forward `main` and confirm clean `git status`.

### S-7 — Atomic Immutable GitHub Release & Hexagon Lock
*Closes `G12` · Paired with `AGENTS.md` Rule 11 & `NEG-E11`*
1. **No manuscript edit -> NO release tag.** Keep tooling, docs, and safety updates under `## [Unreleased]` in [`CHANGELOG.md`](CHANGELOG.md).
2. **Manuscript added or updated -> `--draft` first:** Never run `gh release create vX.Y.Z` without `--draft`. Create a `--draft` release on `main` and dispatch [`.github/workflows/release-assets.yml`](.github/workflows/release-assets.yml) (`-f tag=vX.Y.Z`), then verify `isDraft: false` and all `3N + 1` assets + `SHA256SUMS.txt`.
3. **Emit copy-pasteable submission card:** Run `make hexagon-packet SLUG=<slug>` (`Hex 1.0`, `math.*` Primary/Cross-List, `[CROSS-LINKS]`, Section `04` 4-host check, provenance statement, ZIP SHA-256), then lock `hexagon:YYMM.NNNNNvN` (+ optional Zenodo DOI) in a follow-up PR.

### S-8 — Documentation-vs-Code Truth Sync & Anti-Fragmentation
*Closes `G9`, `G10`, `G14`, `G15` · Prevents governance rot & cloud-VM `/brain` drift*
1. **Never quote file/crate/paper counts from memory:** Read live counts from `SAFETY_LEDGER.md`, `AUDIT_DEPTH_LEDGER.md`, `data/zenodo/paper_dois.json`, `git ls-files`, and `content_integrity_audit.py` before updating docs. Always report honest enforced vs. legacy-opt-out coverage — never false-"clean" summaries.
2. **Verify unlinked inline paths & counts across all three summary docs:** Run `make doc-check` (`tests/doc_drift_audit.py`) which audits inline paths across `6` docs and live headline counts across `MORPHEUS.md`, `SKILLS.md`, and `tests/README.md`.
3. **Consolidate durable public repo facts in git — never strand them in cloud-VM `/brain`:** Public scholarly registries (Hexagon IDs, Zenodo DOIs, `math.*` subjects, cross-links, merged `TauCeti` / `formal-papers` PR URLs) belong in [`data/zenodo/paper_dois.json`](data/zenodo/paper_dois.json) (`upstream_scholarly_registries`), [`AUDIT_DEPTH_LEDGER.md`](AUDIT_DEPTH_LEDGER.md), and [`NEGATIVES.md`](NEGATIVES.md); private external repositories and workstation paths remain strictly excluded (`Rules 3–4`).
4. **Keep external workspace skills aligned:** Whenever CI gates, CLI flags, or Hexagon rules change, reconcile the external workspace skill manifests (`morpheus-pr-ci-preflight`, `morpheus-paper-intake-hexagon`) against this repo-tracked `SKILLS.md`. Keep `morpheus-cosmos-lens` strictly outside git.

### S-9 — APA 7th Editorial, Float-Barrier & Lexical Consistency Agent
*Closes `G19`, `G20` · Paired with `I43`, `CI-5` PDF float scan, [`tests/integrity_lanes/`](tests/integrity_lanes/), [`math_coherence.py`](tests/integrity_lanes/math_coherence.py), & `morpheus-editorial-agent`*
1. **APA 7th Structural & Typography Floor (`I43a`–`I43c`):** Enforce `<= 50`-character ALL-CAPS running heads (APA §2.8), `\usepackage{placeins}` + `\FloatBarrier` before top-level `\section*{Acknowledgments...}` and `\bibliography{references}` (verified live on compiled `%PDF-1.4` streams by `CI-5` with `0` float-into-References intrusions), pure horizontal `booktabs` tables with `0` vertical `|` rules (APA §7.14), capitalized subtitle letters after colons in `references.bib` (APA §9.19), and alphabetical in-text `\citep{...}` ordering (APA §8.12).
2. **American English Lexical & PRISMA Parity (`I43d`–`I43e`):** Standardize spelling across prose and figures (e.g., `parameterization`, `modeled`, `analyzed`, `center`), verify zero symbol collisions across sections, and cross-lock `PRISMA Included == references.bib` verbatim across Abstract, Table 1, `AUDIT_INTAKE.md`, and `.mph`.
3. **Educational-Lens Problem Framing (Inside Mathematical Prose):** Open every technical section with physical/mathematical motivation, plain-language intuition of why the obstruction matters, and self-contained benchmark dataset definitions (such as Table 9 in Paper `#18`), keeping casual narrative lenses strictly outside git (`I29`).
4. **Fault-Isolated Multi-Lane Integrity & First-Principles Math Coherence (`G19`):** Run `python3 -W error tests/content_integrity_audit.py --self-test`, `python3 -W error tests/integrity_lanes/math_coherence.py --self-test`, and all `4` independent lanes (`provenance`, `publication`, `formal`, `math_seams`) so no single-point-of-failure monolith or prose-only assumption can mask a mathematical precision bug (`NEG-M53`).

---

## 3. Live Snapshot & Enforcement Coverage Matrix

Measured against `main` (`v1.18.2`, `2026-12-25`):

| Surface | Live Verified Value | Enforced In GitHub Actions? |
| :--- | :--- | :---: |
| Safety & Allowlist (`CI-16` `v2.0.0` + `LEGION`) | `38` Rust crates (`124` `.rs`), `37` Lean (`207` `.lean`), `42` C++20 (`34` zero-ptr + `8` quarantined), `16` pure Swift + `4` ABI, `4` Java 21, `54` maintained Python, `0` `.sh`, `17/17` traps (semantic capability proofs, `0` blind auditor skips, `0` `concat!` obfuscation, `11/11` auto-verified `formalization.yaml` manifests, `24/24` Lean `MorpheusSafety` theorems), `16/16` vs. `0/16` `--legion-matrix`, `lattice --audit-env` + ELF64 `DT_NEEDED` (`14/14`) | **Yes** (`continuous-testing.yml`) |
| Sovereign 16-Bot Fleet (`morpheus-bot-health`) | `16/16` engines / `6` languages, `273/273` traps (`I01`–`I43`, `B01`–`B26`, `L01`–`L28`, `FP1`–`FP3`), `14/14` `RC1`–`RC14` (incl. `I42`+`I43` editorial/PRISMA & `celestial_spectral` / `zfc_redblue_fuzz` Rust ↔ C++20 `0`-bit parity), `morpheus.verdict.v1` JSON, `100%` 2-run determinism | **Yes** (`continuous-testing.yml`) |
| Honest Audit-Depth & Opt-In Ledger (`I27`, `I39`, `I40`, `I42`, `I43`) | [`AUDIT_DEPTH_LEDGER.md`](AUDIT_DEPTH_LEDGER.md): mean depth **`4.94 / 10.00`** across `17` `.tex` workspaces (`0` `n/a` cells) — `6/17` (`35.3%`) strict APA+PRISMA+`I39` (`6/6` at **`10/10`**, `<= 11` opt-out ceiling), `7/17` (`41.2%`) PRISMA+`I39` total, `9/17` (`52.9%`) zero-`/ObjStm` (`<= 8` opt-out ceiling), `8/17` (`47.1%`) Palomar integrated, `8` public upstream URLs in `paper_dois.json` (`xor=0x73f9f78e3c2b4e3a`) | **Yes** (`continuous-testing.yml`, `paper-intake-bot.yml`) |
| ZFC Font, Plugin & Egress Ledger (`E0`–`E7`, `I32`–`I36`, `B19`–`B23`) | [`ZFC_EGRESS_LEDGER.md`](ZFC_EGRESS_LEDGER.md): `23/23` workspaces, `97` PDFs (`56` uncompressed + `41` frozen `/ObjStm`), `70` sources, `0` `/Type3`, `0` active/dynamic egress (`xor=0xb0fe443be844bd0c`) | **Yes** (`continuous-testing.yml`, `paper-intake-bot.yml`, `pr-gatekeeper.yml`) |
| 4-Lane Fault-Isolated Content Integrity & Math Coherence (`CI-1`–`CI-16`) | `16/16` gates across `4` parallel fault-isolated lanes in [`tests/integrity_lanes/`](tests/integrity_lanes/) (`provenance`, `publication` incl. live `%PDF-1.4` float-into-References scan, `formal`, `math_seams` incl. `59` seams + `5/5` first-principles `M1`–`M5` [`math_coherence.py`](tests/integrity_lanes/math_coherence.py) + `1+5` synthetic controls; `33/33` `MANIFEST.sha256`, `18` arXiv tarballs, `13/13` baseline locks) | **Yes** (`continuous-testing.yml` 4-lane matrix) |
| Offline BibTeX & Doc-Drift Auditors | `bib_audit.py` (`1+13` controls, `18/18` `.bib`, read-only frozen waivers) · `doc_drift_audit.py` (`1+7` controls, `6` docs + `README.md`, live counts on `MORPHEUS.md`/`SKILLS.md`/`tests/README.md`) | **Yes** (`continuous-testing.yml`) |
| Formal Soundness (Gate `F8` + 3-Kernel) | `11/11` Mathlib4 Palomar packages (`88/88` live MetaM traps + `12/12` static Palomar/TauCeti traps) + `3/3` choice-free Horizon Pure Lean `Lean.collectAxioms` suites (`30/30` on `P18`, `17/17` on `MorpheusP18`), `Lean 4.36.0 + nanoda_bin + con-ron` inside `bwrap`, dual-language Python + Rust `F8` | **Yes** (`continuous-testing.yml`) |
| `.mph` Proof Language (`morpheus/`) | `42/42` traps incl. `L4_Sealed` human `author`, APA 7th & PRISMA 2020, lexer prompt-injection/dynload guards, `--zfc-red-blue-fuzz`, & `259` TauCeti-verified theorems (`147` internal + `112` benchmarks) | **Yes** (`continuous-testing.yml`) |
| PR Gatekeeper (`pr-gatekeeper.yml`) | `Track:`/`Model:`/`Scope-Guard:`/`Q1`–`Q5` + diff-scoped header/copyright/author-rights, ZFC `E0`–`E7`, coding-jargon firewall (`B21`), prompt-injection defense (`B22`), `L4_Sealed` author (`B24`), open-problem/proof-scope/figure-mode guard (`B25`), & Morpheus PRISMA zero-`N/A`/zero-clinical guard (`B26`) (`26/26` `B01`–`B26`) | **Yes** (`pr-gatekeeper.yml`) |
| Permanent Negative Registry | `132` unique `NEG-*` IDs in [`NEGATIVES.md`](NEGATIVES.md) | **Yes** (`CI-8` uniqueness) |
| Hexagon Portfolio & Waivers | `10/18` papers with Hexagon IDs (`18/18` `math.*` primary/cross-list + cross-links locked) · `3` ready (`P19`–`P21`) + `5` backlog (`PC-III`–`VII`) · `8` zero-`/ObjStm` & `11` APA/PRISMA opt-out ceilings | **Partial** (non-expanding `I40` ratchets enforced) |
| External Workspace Skills | `morpheus-pr-ci-preflight`, `morpheus-paper-intake-hexagon`, `morpheus-cosmos-lens` | **No** (outside git; manual sync) |

---

## 4. Prioritized Gap-Closure Backlog (Next Automation Upgrades)

| Priority | Closes | Upgrade | Acceptance Signal |
| :---: | :---: | :--- | :--- |
| **P1** | **G2** (`NEG-E31(1)`) | **Math-first source of truth (never trust prose):** Derive & formalize governing equations in Lean 4 / Rust / C++20 first, then emit worked-example numbers downstream (`math -> prose`, not `prose -> oracle`) | Upgraded `PC-III` (`GoverningAlgebra.lean`, `thm21`–`thm29`); prose never treated as authoritative input |
| **P2** | **G3** (`NEG-E31(2)`) | ~~Add raw-input IEEE-754 quantization trap~~ **Done:** `CI-15` Trap 7 in [`tests/correspondence_audit.py`](tests/correspondence_audit.py) & [`tests/correspondence_rust/src/lib.rs`](tests/correspondence_rust/src/lib.rs) (`7/7` traps) | Separates exact `Q` (`0` drift) from raw-shifted `binary64` (`4.13e-8`) & single-pass collapse (`54.25`) |
| **P3** | **G9** | ~~Refresh `tests/README.md` & add doc-drift gate~~ **Done:** [`tests/README.md`](tests/README.md) & [`MORPHEUS.md`](MORPHEUS.md) synced & [`tests/doc_drift_audit.py`](tests/doc_drift_audit.py) wired in CI + `make doc-check` | `0` broken inline paths and exact live headline count parity across governance docs |
| **P4** | **G5** (`NEG-E31(5)`) | ~~Add offline `.bib` syntax/DOI/eprint/duplicate check~~ **Done (offline):** [`tests/bib_audit.py`](tests/bib_audit.py) wired in CI + `make bib-check` (`4` frozen waivers; manual primary-source check remains mandatory) | Rejects malformed DOIs, arXiv IDs, year inversions, dupes, and placeholders before review |
| **P5** | **G8** | ~~Standardize `--json` verdict contract (`morpheus.verdict.v1`)~~ **Done:** RFC 8259 JSON across `16/16` engines (`--json`; `-DMORPHEUS_VERDICT_JSON=1` on zero-ptr C++20), `H01`–`H09`, `RC1`–`RC14` | Eliminates stdout substring scraping (`xor=0x...`) across all 6 languages |
| **P6** | **G1 / G11** | Submit `P19`–`P21` (`10/10` depth) and graduate the `5` remaining backlog papers (`PC-III`–`PC-VII`) into `I27`–`I41` APA/PRISMA `Hex 1.0` monographs | `18/18` Hexagon-ready papers with `I39` subjects/cross-links, shrinking legacy format waivers |
| **P7** | **G14 / G15** | Ratchet down `AUDIT_DEPTH_LEDGER.md` legacy opt-out ceilings (`8` zero-`/ObjStm`, `11` APA/PRISMA) as new editions ship (`PC-III`–`VII`, `#16` Ed. 3, `#17` Ed. 2) without ever modifying frozen baselines (Rule 5) | Mean enforcement depth rises monotonically above `4.82 / 10.00` toward `10.00 / 10.00` |

---

## 5. Compact One-Command Preflight Card

Run from the repository root before pushing any PR (strictly zero secrets, zero local paths, zero `eval`):

```bash
set -euo pipefail
./tests/safety_rust/target/release/morpheus-safety-rust
./tests/safety_rust/target/release/morpheus-safety-rust --legion-matrix
./tests/intake_bot_rust/target/release/morpheus-intake-bot --audit-all
./tests/bot_health_rust/target/release/morpheus-bot-health
python3 -W error tests/content_integrity_audit.py
```

When touching **Mathlib4 formalizations**, add:

```bash
set -euo pipefail
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot --package <pkg>
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package <pkg>
python3 -W error tests/formalization_audit.py --self-test --live-lean
./tests/formalization_rust/target/release/morpheus-formalization-audit --self-test --live-lean
```
