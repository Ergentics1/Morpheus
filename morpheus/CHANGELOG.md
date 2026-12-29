# Changelog — Morpheus Proof Language & Auto-Prover (`morpheus/`, `.mph`)

All notable changes to the first-party Apache-2.0 Morpheus proof language, `Morpheus-AutoProver`, small LCF proof kernel, zero-trust `.mph` intake assistant, DataCite 4.5 drift guard, and zero-Mathlib Lean 4.36.0 certificate compiler are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/) and tracks crate semver in [`Cargo.toml`](Cargo.toml) synchronized mechanically with `FIRST_PARTY_PROVER_MODEL` (`src/agent.rs`) and DataCite drift rule `DC07` (`src/datacite.rs`).

## [0.5.1] - 2026-12-29

### Added
- **Multigraded Reznick Pruning, Shifted-Taylor Putinar SOS, & Hypothesis-Residual SOS (`src/prover/sos.rs`):**
  - Added multigraded Reznick Newton-Polytope group-homogeneity pruning in `build_gram_basis` to keep exact Gram bases compact on coupled multivariable polynomials.
  - Added Stage 2b `try_univariate_shifted_taylor_sos` (exact Euclidean `div_rem` expansion along any linear inequality hypothesis `h(x) >= 0` yielding exact Putinar SOS, discharging Worpitzky all-$m \ge 5$ contraction `(4m^2-14)(4(m+1)^2-14) > 174*64`, RK3 stability `6 - 6h + 3h^2 - h^3 > 0`, and Bender–Wu `Δ_3`/`Δ_4`).
  - Added Stage 5a' `try_hyp_residual_sos` (`g = SOS + c*h_i` and `g = SOS + c*h_i*h_j`, discharging Kato–Fujita / Lei–Lin quadratic contraction collapse `4*b*(a + b*y^2 - D*y) > 0`).
- **Cross-Language Paired-Control Anti-Tautology Guard `MPH-I7` & Controls `MA21`–`MA22` (`src/intake.rs`):**
  - Added `scan_verifier_paired_control_tautologies` and `audit_paper_verifiers_antitautology` wired into `audit_paper_workspace`, rejecting literal boolean tautologies (`and False`, `or True`, `&& false`, `|| true`, `{true, false}`, `(true, false)`, `(_, false)`) inside paired-control tables across Python, Rust, C++20, and Swift.
  - Expanded zero-trust intake self-test from `20/20` to **`22/22` paired controls** (`MA01`–`MA22`, `TP=17, TN=5, FP=0, FN=0, MCC=1.000`, `xor=0x85f62f3b69615e95`, `fnv=0xe068ad39e09c0a15`).
- **Paper `#22` (`yang_mills_correspondence_p22.mph`) `16 -> 44` `L4_Sealed` Proof Expansion (`459` Cumulative TauCeti Theorems):**
  - Expanded [`proofs/yang_mills_correspondence_p22.mph`](proofs/yang_mills_correspondence_p22.mph) from `16` to **`44` kernel-checked choice-free proofs** (`40` universal theorems + `4` paired sharpness/counterexample refutations including `E=0` Derrick vanishing, `diag(1,-1,0)` zero cubic trace, `SU(4)` quartic witness, `Z_2` frustration sign flip, Worpitzky `174*64`, Tomboulis Cauchy–Schwarz, Betchov, and Calderón–Zygmund `2/3:1/3`; `347` internal + `112` external = **`459` cumulative TauCeti Lean `4.36.0` theorems**).

## [0.5.0] - 2026-12-29

### Added
- **Multi-Domain Universal Quantifiers & `power_induction` Tactic (`src/lang/ast.rs`, `src/lang/parser.rs`, `src/prover/power_ind.rs`):**
  - Extended `.mph` with parenthesized multi-domain binders `forall (p : Nat) (x y : Rat), H_1, ..., H_m => G` (lowering single-group binders cleanly to `PropExpr::Forall` for `100%` backward compatibility).
  - Added the **`PowerInduction`** universal prover (`src/prover/power_ind.rs`) with `11` kernel-checked parametric induction & involution families: `PowerSplitYoung`, `WeightedPolyYoung`, `LoopGeoTail`, `LoopSelfBounding`, `MarkovMomentDom`, `MarkovTailContract`, `MarkovStrictStepDecay`, `SymbolicRatioScaling`, `SymbolicMonotoneDecay`, `InvolutionSumReversal`, and `InvolutionAntisymmZero`, plus parametric exact counterexample falsification (`find_power_counterexample`).
- **Positive-Multiplier & Nonnegative Difference-of-Squares Positivstellensatz + Exact Conic Monomial Pruning (`src/prover/sos.rs`):**
  - Added `SosStrategy::PosMultPositivstellensatz`, `SosCertKind::PosMult` (including Strategy B geometric power-difference ideal lifting for symbolic crossover laws such as $n^2 e_{\mathrm{edge}}^3 = 1, n e_{\mathrm{bulk}}^2 = 1 \implies e_{\mathrm{edge}} < e_{\mathrm{bulk}}$), and `SosCertKind::DiffSqPosMult` ($A \ge 0, B \ge 0, M > 0, M(A+B)(A-B) \ge 0 \implies A \ge B$) closing exact boundary contractions at $s = \sigma$.
  - Added exact fixed-point nonnegative-cone deductive monomial pruning before RREF/Simplex in `try_conic_hyp_combination`, degree-5/6 square-free monomial-weighted conic products, and equality-eliminated active-face rational counterexample search (`find_active_face_counterexample`).
- **White-Box LCF Kernel Forgery Traps `T47`–`T50` & Choice-Free Lean `4.36.0` Compilation (`src/kernel.rs`, `src/lean_emit.rs`):**
  - Independent zero-trust kernel verifiers for `PosMult`, `DiffSqPosMult`, and all `11` `PowerIndKind` families, backed by white-box forgery traps `T47`–`T50` (`50/50` kernel traps total).
  - Zero-Mathlib choice-free Lean `4.36.0` emitters and `MorpheusPrelude` theorems (`int_pow_nonneg`, `int_pow_pos`, `int_pow_le_pow`, `int_pow_lt_pow`, `int_power_split_young`, `int_weighted_poly_young`, `int_loop_self_bounding`, `int_markov_dom`, `int_markov_tail_contract`, `int_markov_strict_step`, `sumNat_rev`, `sumNat_antisymm_zero`, `nonneg_of_diff_sq_pos_mult`; `0 sorryAx`, `0 Classical.choice`, `0 Lean.ofReduceBool`).
- **11 Universal Frontier Targets Module (`proofs/spectral_graph_p21_frontier_targets.mph`, `L4_Sealed`, `38` Proofs):**
  - Certifies `33` universal theorems + `5` paired sharpness refutations (`13/13` proof modules, `319` internal + `112` external = **`431` total TauCeti theorems**) covering: (1) Brauer strict contrapositive, (2) 6-var unconditional $2\times 2$ MSS rank-one discriminant SOS, (3) cubic Tier-2 quartic trace obstruction ($n \ge 16$) & $n=14$ sharpness, (4) cavity defect & general-$d$ Citardauq rationalization, (5) repaired Ward edge crossover ($n > 1$) & $n=1$ sharpness, (6) arbitrary-$p \ge 2$ polynomial Young & arbitrary-$2p$ Huang–Yau loop-error closure, (7) symbolic $(n,d,\ell)$ Bollobás–McKay configuration-model short-cycle $O_d(n^{-1})$ decay, (8) McKay–Wormald simple-graph conditioning transfer & certified $e^{-2} > 1/8$, (9) symbolic $(n,d,s,\eta)$ Ward-to-Citardauq edge bootstrap above $n\eta^{3/2} \ge 16(d-1)$ & $8(d-1)$ sharpness, (10) arbitrary-$2p$ Markov stochastic domination & tail decay, and (11) universal finite-ensemble involution switching IBP (reversal, zero-drift antisymmetry, balance equation, & defect residual bound).

### Fixed
- Forwarded exact `FarkasOutcome::Counterexample` and `SosOutcome::Counterexample` witnesses through `rat_func.rs` with strict domain and non-zero-denominator validation (`is_valid_rat_func_cex`), enabling exact off-grid rational refutations (such as $n = 14$ cubic sharpness and $8(d-1)$ Ward threshold sharpness).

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
