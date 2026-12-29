# Changelog — Morpheus Proof Language & Auto-Prover (`morpheus/`, `.mph`)

All notable changes to the first-party Apache-2.0 Morpheus proof language, `Morpheus-AutoProver`, small LCF proof kernel, zero-trust `.mph` intake assistant, DataCite 4.5 drift guard, and zero-Mathlib Lean 4.36.0 certificate compiler are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and tracks crate semver in [`Cargo.toml`](Cargo.toml) synchronized mechanically with `FIRST_PARTY_PROVER_MODEL` (`src/agent.rs`) and DataCite drift rule `DC07` (`src/datacite.rs`).

## [0.4.1] - 2026-12-29

### Added
- **Decision-Complete Phase-I Simplex Conic Polynomial Solver (`src/prover/farkas.rs`, `src/prover/sos.rs`):**
  - Added exact zero-float `farkas::solve_conic_exact` (Bland anti-cycling Phase-I Simplex over nonnegative inequality weights + unconstrained equality columns with positive-scaling strict-positivity homogenization) as a complete conic fallback inside `sos::try_conic_hyp_combination`.
  - Expanded the conic generator basis in `try_conic_hyp_combination` with the strictly positive constant `+1` cone element (`hyp_mask = []`), single-variable squares `x_v^2`, and square-weighted inequality hypotheses `x_v^2 * h_i`, automatically discharging symbolic $n$-dependent shifted-orthant denominators and monotone rational bounds (`n*d - d^2 - 4*d - 2*k > 0`, McKay conditional edge monotonicity, $2 d / n$ short-cycle envelopes, and Bollobás–McKay configuration-model pairing factors) without modifying the trusted LCF kernel or Lean 4.36.0 certificate format.
- **Paper `#21` `OF-1B` Symbolic $n$-Dependent & Exact $\mathcal{G}_{8,3}$ Expansion (`proofs/spectral_graph_interlacing_p21.mph`):** Expanded Paper `#21` from `64` to **`80` LCF-verified choice-free proofs** (`74` theorems + `6` paired sharpness refutations; `393` total emitted TauCeti theorems across `17` modules) covering McKay conditional subgraph denominators, $2 d / n$ short-cycle factors, configuration-model double-factorial & Bollobás–McKay factors, exact `19,355`-graph `6`-class $\mathcal{G}_{8,3}$ census identities, local $R=1$ tree-ball monotonicity ($\mathcal{G}_{6,3} \to \mathcal{G}_{8,3}$), and paired sharpness refutations (`P21-SHARP-OF1B-DEN`, `P21-SHARP-OF1B-CM`).
- **Real-vs-Fake Torture Tests (`tests/proof_soundness_torture.rs`):** Added paired positive/negative soundness tests for the `v0.4.1` shifted-conic `OF-1B` solver.

## [0.4.0] - 2026-12-29

### Added
- **Exact Polynomial Ideal Membership Engine (`src/prover/ideal.rs`):** Exact `BigRat` Gaussian elimination (`solve_exact_linear_system`), linear-in-a-variable equality reduction with exact cofactor pullback (`reduce_by_linear_var_equalities`), nonlinear ideal-membership certificate synthesis (`IdealEqCert`), and rational $S^1/S^2/S^3$ variety counterexample witnesses.
- **Putinar Ideal SOS, Exact Homogeneous Variety Lifting, Multi-Factor Conic Products & Linear Factor Peeling (`src/prover/sos.rs`):**
  - `SosStrategy::PutinarIdealSos` and `SosCertKind::IdealDirect { eq_cofactors, terms }`.
  - Exact Homogeneous Variety Lifting (`h = q - c == 0` homogenization on $S^1, S^2, S^3$, ellipsoids, and hyperplanes) producing compact rational cofactors + exact Gram SOS certificates in microseconds.
  - Degree-canceling 1-, 2-, and 3-factor conic hypothesis products (`try_conic_hyp_combination` up to degree 6) certifying Brauer ($k=2$), Brualdi 3-cycle ($k=3$), general-$d$ Citardauq linear stability & gap barrier, and twisted-$K_4$ OP1 discriminants.
  - Exact multivariate synthetic division by linear hypotheses (`exact_div_by_linear`), shifted-coordinate univariate positivity (`try_linear_hyp_factor_cone`), monomial-canceling equality shifts, and strict monomial-square promotion (`promote_strict_monomial_squares`) certifying Varga 3-cycle closing arcs, $n=3$ secular pole alternation, and Möbius Rayleigh denominators.
- **Non-Circular Rational-Function Hypothesis Clearing (`src/prover/rat_func.rs`):** Universal clearing over both goals and rational hypotheses (`lower_hyps_and_goal_rat_func` + `clear_pending_rat_hyps` without placeholder hypotheses), plus `ClearedGoalCert::Ideal` for equality goals modulo polynomial ideals.
- **Rational Telescoping & Rational Geometric Sum Induction (`src/prover/induction.rs`):** Exact inductive verification of rational-summand telescoping series (`SumInductionKind::RationalTelescoping`) with full syntactic denominator positivity checks (`ob_b`, `ob_r`) and rational geometric prefix sums (`SumInductionKind::RationalGeometric`), plus division-by-zero-safe sum falsification (`find_sum_counterexample`).
- **Native `.mph` Zero-Trust Formal Assistant & Automatic Intake Engine (`src/intake.rs`):**
  - CLI modes `--intake-self-test [--json]`, `--assist-goal <prop>`, `--intake-scaffold <paper_dir>`, `--intake-paper <paper_dir>`, `--intake-all`, and `--intake-pr --base <sha> --head <sha> [--emit-comment <md>]`.
  - Enforces `MPH-I1` (PRISMA ↔ `AUDIT_INTAKE.md` ↔ `references.bib`), `MPH-I2` (`.mph` `source` ↔ BibTeX key/DOI/URL/title), `MPH-I3` (deterministic zero-`sorry` Lean 4.36.0 emission), `MPH-I4` (zero-trust prose quarantine + bidi/injection defense), `MPH-I5` (`MORPHEUS.md` §5.1 `OF-1` derivation spine), and `MPH-I6` (DataCite bidirectional drift lock).
  - `20/20` paired self-test controls (`MA01`–`MA20`, `TP=16, TN=4, FP=0, FN=0, MCC=1.000`).
- **Zero-Crate DataCite Schema 4.5 Drift Guard & Deterministic Emitter (`src/datacite.rs`):**
  - Native RFC 8259 JSON parser and **`13` drift rules (`DC01`–`DC13`)** enforcing Hexagon/Zenodo/Palomar identifier parity (`DC01`), on-disk artifact paths (`DC02`), cross-link relation graph integrity (`DC03`), dates/semver/MSC/subject taxonomy (`DC04`), `.mph` ↔ DataCite binding (`DC05`), `AUDIT_INTAKE.md` Two-Phase Palomar parity (`DC06`), `Cargo.toml`/`CITATION.cff` parity (`DC07`), live `.tex` `\author`/`\title`/Primary MSC 2020 parity (`DC08`), live FIPS 180-4 SHA-256 verification of `MANIFEST.sha256` & `PROVENANCE.md` + PDF/gzip magic (`DC09`), strict HTTPS/TauCeti/upstream-registry URL hygiene (`DC10`), `.mph`-vs-`.bib` bidirectional DOI/year & duplicate-DOI lock (`DC11`), DataCite Schema 4.5 round-trip JSON & controlled-vocabulary self-validation (`DC12`), and dated `morpheus/CHANGELOG.md` + `morpheus/README.md` + root `CHANGELOG.md` provenance sync (`DC13`).
  - CLI modes `--datacite-audit` and `--emit-datacite <slug>`.
- **Paper #21 (`hexagon:2612.10018v2`, Tau Ceti Published) Universal Theorem & Open-Problem Expansion (`proofs/spectral_graph_interlacing_p21.mph`):** Expanded from `28` to `64` LCF-verified theorems & paired sharpness refutations covering Theorems 1–15, `OP1`–`OP3`, and `MORPHEUS.md` §5.1 `OF-1` (`M-R1`–`M-R6` + general-$d$ Citardauq), independently compiled in zero-Mathlib Lean 4.36.0 (`0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`).
- **LCF Kernel Forgery Traps `T43`–`T46` & Header Regression Guard (`src/kernel.rs`, `tests/verify_morpheus.rs`, `tests/proof_soundness_torture.rs`):** White-box LCF kernel traps for `IdealEq`, `IdealDirect`, `RationalTelescoping`, and circular `RatFunc` hypotheses (`46/46` traps total), plus a permanent unit test locking the canonical 4-line immutable Ergentics LLC Apache-2.0 header across all `morpheus/` `.rs` files.

### Fixed
- Restored canonical 4-line immutable Ergentics LLC Apache-2.0 header (`// Author: Ashton Wilson (Ergentics, LLC)`) across all Rust source files in `morpheus/` (including `src/prover/rat_func.rs`) and Lean 4.36.0 emitters (`src/lean_emit.rs`, `src/fol/lean_bridge.rs`, `src/fol/mathlib_bridge.rs`).
- Fixed `RationalTelescoping` Lean 4.36.0 emission in `src/lean_emit.rs` using pure-kernel `congrArg` + `h1.trans (hmid.trans h2)` (live verified in Lean 4.36.0 at literal `[propext]` with zero tactics).
- Fixed `parse_audit_intake_prisma` in `src/intake.rs` to parse both 3-column and 4-column PRISMA summary tables without misreading calendar years.
- Repaired four live repository metadata drifts surfaced on Day 1 by `DC08` and `DC11`: Paper #16 stale `msc_2020` `11Y40 -> 01A70` in `data/zenodo/paper_dois.json`, `HS-III` `.mph` `dowker2005`/`chojnacki2008` DOIs, and Paper #21 `.mph` `kesten1959` DOI.

## [0.3.0] - 2026-12-22

### Added
- `Morpheus-AutoProver-v0.3`: $S_n$ (`n=2..5`) & $C_3$ Order Cones, over-relaxed Douglas–Rachford (`rho=1.5`) SOS, Sturm-guided irrational-minimum strict peeling, `O(log p)`-depth `noDivisorPow2` Lean primality certificates, `L4_Sealed` APA 7th + PRISMA 2020 + human `author` binding, `ExternalTauCetiStress` (`20` problems; `112/112` external benchmark total), deep-embedded de Bruijn Hilbert FOL kernel (`PA`, `ZFC - Inf`, `ZFC`), Ackermann `Nat <-> HF` dual fuzzer (`--zfc-red-blue-fuzz`), and TauCeti `--emit-tauceti` compiler.

## [0.2.0] - 2026-12-10

### Added
- `Morpheus-AutoProver-v0.2`: Universal quantifier engine (`forall ... [: Rat|Int|Nat]`), exact `BigRat` Phase-I Simplex Farkas linear arithmetic, multivariate Gram-matrix SOS, Artin Hilbert-17th multipliers, Faulhaber & geometric `SumInduction`, periodic `ModDivInduction`, `BezoutCoprime`, squarefree-descent `IrrationalSqrt`, and `4` external benchmark suites (`92/92`).

## [0.1.0] - 2026-12-06

### Added
- Initial first-party Apache-2.0 `.mph` proof language, exact `BigInt`/`BigRat`/`Poly`/`RatMatrix`/`Interval` primitives, small LCF proof kernel, Active Model Allowlist (`Gemini*` and `Morpheus*`), standalone Lean 4.36.0 emitter, and initial Paper #08/#14/#15/HS-I `.mph` modules.
