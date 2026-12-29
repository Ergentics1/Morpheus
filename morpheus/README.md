# Morpheus Proof Language & Auto-Prover (`morpheus/`, `.mph`, `v0.4.1`, Apache-2.0)

First-party, zero-crate, zero-`unsafe` mathematical proof programming language, auto-prover (`Morpheus-AutoProver-v0.4` / crate `v0.4.1`), zero-trust paper intake assistant, and DataCite Schema 4.5 drift guard written in **Rust Edition 2024** (`license = "Apache-2.0"`, tracked durably in [`CHANGELOG.md`](CHANGELOG.md)), pairing exact native mathematical primitives with a small LCF-style proof kernel and a standalone zero-`sorry`, zero-Mathlib **Lean 4.36.0** certificate compiler.

## Architecture

| Layer | Files | Responsibility |
|---|---|---|
| **Exact Math Primitives** | [`src/math/`](src/math/) | Arbitrary-precision `BigInt` (`ext_gcd`, `lcm`, squarefree odd-prime witness), canonical `BigRat` (continued-fraction reconstruction), `Q[x]` `Poly` (Euclidean & extended GCD, Yun square-free decomposition, exact Sturm chain), canonical sparse `Q[x_0..x_{k-1}]` `MPoly` (symmetry/cyclic checks, homogenization), `RatMatrix` (Bareiss `det`, Sylvester PD, exact `LDL^T`, pivoted rank-deficient `psd_sum_of_squares`, Hermite matrix `H(f)`), and certified rational `Interval` (`sqrt_iv` / `pi_iv` / `exp_iv`) |
| **Language Frontend** | [`src/lang/`](src/lang/) | Pure-ASCII `.mph` lexer, parser, and evaluator with universal quantifiers (`forall x y [: Rat|Int|Nat], [hyps =>] goal`), `coprime(a, b)`, `sum(k, lo, hi, body)`, first-class `author`, `prisma identified=<N> screened=<M> eligible=<E> included=<K>` & `source <key> apa "<APA 7th>" (doi|id|url) "<...>"` metadata declarations, and hard syntax-floor bans on floats, Trojan-Source bidi Unicode, prompt-injection overrides, and escape keywords (`sorry`, `admit`, `axiom`, `unsafe`, `extern`, `eval`, `deprecated`, `dlopen`) |
| **Model Allowlist & `Morpheus-AutoProver-v0.4` (`v0.4.1`)** | [`src/agent.rs`](src/agent.rs), [`src/prover/`](src/prover/) | Enforces the Active Model Allowlist (`Gemini*` & first-party `Morpheus*` only) and runs **`Morpheus-AutoProver-v0.4`** (`v0.4.1`, `by auto`, zero external APIs) with untrusted certificate-synthesizing engines: exact `BigRat` Phase-I Simplex Farkas & nonneg conic-combination solver (`farkas.rs`: `solve_conic_exact` with Bland's anti-cycling rule & strict positive-scaling homogenization), **Exact Polynomial Ideal Membership & Linear-Variable Elimination** (`ideal.rs`), **Putinar Ideal SOS + Exact Homogeneous Variety Lifting + Degree-Canceling 1/2/3-Factor Conic Products + Constant `+1` & Square-Weighted Cone Terms (`x_v^2`, `x_v^2 * h_i`) + Exact Linear-Hypothesis Factor Peeling + Strict Monomial-Square Promotion** + Reznick Newton-polytope / Douglas–Rachford (`rho=1.5`) / $S_n$ (`n=2..5`) & $C_3$ Order Cones / Artin Hilbert-17th / Sturm & damped diagonal-Newton falsifiers (`sos.rs`), **Non-Circular Rational-Function Hypothesis Clearing** + `ClearedGoalCert::Ideal` (`rat_func.rs`), **Rational Telescoping & Rational Geometric Sum Induction** + Faulhaber / `ModDivInduction` (`induction.rs`), `BezoutCoprime` & squarefree-descent `IrrationalSqrt` (`number_theory.rs`), and adaptive interval refinement |
| **Trusted LCF Kernel & Traps** | [`src/kernel.rs`](src/kernel.rs) | Small LCF kernel independently re-verifying every synthesized certificate from scratch (`theorem`, `refute`, `correspondence`, `fol_theorem`), enforcing `L4_Sealed` human `author`, monotone PRISMA 2020 counts, valid APA 7th + persistent-identifier primary sources, Lean docstring-breakout guards, FIPS 180-4 `SHA-256` + `SplitMix64` + `FNV-1a64` receipt binding, and **`46/46` adversarial & white-box forgery traps** (`T01`–`T46`) |
| **Zero-Trust Intake Assistant & DataCite Schema 4.5 Drift Guard** | [`src/intake.rs`](src/intake.rs), [`src/datacite.rs`](src/datacite.rs) | Fires automatically on paper intakes & edits (`--intake-paper`, `--intake-all`, `--intake-pr`, `--assist-goal`, `--intake-scaffold`, `--datacite-audit`, `--emit-datacite`), enforcing `MPH-I1`–`MPH-I6` and **`DC01`–`DC13`** (Hexagon/Zenodo/Palomar identifier parity, live FIPS 180-4 SHA-256 `MANIFEST.sha256` & `PROVENANCE.md` locks, `.tex` `\author`/`\title`/MSC parity, `.mph`-vs-`.bib` bidirectional DOI/year lock, strict URL/TauCeti hygiene, Schema 4.5 round-trip validation, and `Cargo.toml`/`CHANGELOG.md`/`CITATION.cff` provenance sync) with **`20/20` paired controls** (`MA01`–`MA20`, `TP=16, TN=4, FP=0, FN=0, MCC=1.000`) |
| **Deep-Embedded FOL & ZFC Dual Fuzzer** | [`src/fol/`](src/fol/), [`src/zfc_fuzz.rs`](src/zfc_fuzz.rs) | De Bruijn Hilbert FOL kernel for `PA`, `ZFC - Inf`, and `ZFC`, Ackermann `Nat <-> HF` bijection, Lean 4.36.0 / Mathlib4 `ZFSet` bridges, and fast `--zfc-red-blue-fuzz` |
| **Universal Lean 4.36.0 & TauCeti Compiler** | [`src/lean_emit.rs`](src/lean_emit.rs) | Compiles all ground and universal `.mph` certificates into Mathlib4-style `module` files via `--emit-lean` or TauCeti-ready `--emit-tauceti` (`lake build --iofail`, shared `MorpheusPrelude`, every file `<= 1,250L`, separate `AxiomAudit.lean` with `0 sorryAx` and `0 Lean.ofReduceBool`) |

## Verified Proof Corpus (`proofs/`, `12/12` Modules · `281` LCF-Verified Proofs · `393` Total TauCeti Theorems)

| Module | Source / Level | Certified Results |
|---|---|---|
| [`spectral_graph_interlacing_p21.mph`](proofs/spectral_graph_interlacing_p21.mph) | [`hexagon:2612.10018v2`](https://hexagonmath.org/2612.10018v2) · `L4_Sealed` (Tau Ceti published) | **`80` proofs (`74` thm + `6` paired sharpness refutations; `100%` choice-free in Lean 4.36.0):** Universal Brauer ($k=2$), Brualdi 3-cycle ($k=3$), Varga 3-cycle closing arc, $2$-SCC adaptive scaling, MSS $2 \times 2$ splitting & rank-2 obstruction, Cauchy $2 \times 2$, $n=3$ secular pole alternation, Möbius Rayleigh preservation, $K_4$ 3-lift quartic Sturm/Hermite isolation, Alon–Boppana floor & $n \ge 16$ obstruction, Moore-shell residuals, Ihara–Bass functional invariance, general-$d$ Citardauq stability & gap barrier, `OP1` twisted-$K_4$ discriminant & $r=4$/$r=6$ crossing, `OP2` $n=16/18/20$ minimal polynomials, `MORPHEUS.md` §5.1 `OF-1` (`M-R1`–`M-R6`), and **Section 9 `OF-1B`** (symbolic $n$-dependent McKay edge/subgraph/short-cycle/$R$-ball tree-defect bounds, configuration-model $k$-edge & Bollobás–McKay $L$-cycle bounds, binomial switching-forest sub-Gaussian contraction, $\mathcal{G}_{8,3}$ exact `19,355`-graph rational identities, & paired sharpness refutations) |
| [`horizon_hs3_nullcone_hagedorn.mph`](proofs/horizon_hs3_nullcone_hagedorn.mph) | [`hexagon:2612.04789v1`](https://hexagonmath.org/2612.04789v1) · `L4_Sealed` | `40` proofs (`38` thm + `2` refute): null-cone polylogarithm cancellation, Hopf spectral zeta determinants, Hagedorn nuclearity |
| [`horizon_p18_meta_analysis.mph`](proofs/horizon_p18_meta_analysis.mph) | [`hexagon:2612.04851v1`](https://hexagonmath.org/2612.04851v1) · `L4_Sealed` | `30` proofs: Hopf gauge mechanics, Jacobi–Beltrami equilibria, subtraction-free pairwise REML / Paule–Mandel meta-analysis |
| [`cycle_domination_p19.mph`](proofs/cycle_domination_p19.mph) | [`hexagon:2612.08120`](https://hexagonmath.org/2612.08120) · `L4_Sealed` | `22` proofs: cycle domination, Kelmans potential, Bondy $k=4$ & extremal bounds |
| [`discrete_time_flatness_p20.mph`](proofs/discrete_time_flatness_p20.mph) | [`hexagon:2612.08538`](https://hexagonmath.org/2612.08538) · `L4_Sealed` | `16` proofs: intersection-first primal-dual flatness, time-reversal symmetry, rank-barrier & Citardauq smooth-branch geometry |
| [`yang_mills_correspondence_p22.mph`](proofs/yang_mills_correspondence_p22.mph) | [`hexagon:2612.10506`](https://hexagonmath.org/2612.10506) · `L4_Sealed` | `16` proofs: Yang–Mills dimensional scaling, Derrick scaling, even-$d$ chiral anomaly degree, lattice correspondence |
| [`hexagon_2612_00134_euler_mascheroni.mph`](proofs/hexagon_2612_00134_euler_mascheroni.mph) | [`hexagon:2612.00134v2`](https://hexagonmath.org/2612.00134v2) · `L3_Kernel` | `14` proofs: Aptekarev `n=2,4`, `NEG-M45`, Sondow, Robin, `NEG-M50`, `p_19/q_19` |
| [`hexagon_2612_00249_deg8_closure.mph`](proofs/hexagon_2612_00249_deg8_closure.mph) | [`hexagon:2612.00249v1`](https://hexagonmath.org/2612.00249v1) · `L3_Kernel` | `18` proofs: `|GL_3(F_2)|=168`, `|AGL_3(2)|=1344`, Hermite–Sylvester + Sturm for `pohst7`, `f_29737`, `Q(zeta_17)^+`, `Q(zeta_32)^+` |
| [`hexagon_2612_00371_triadic_wreath_nauru.mph`](proofs/hexagon_2612_00371_triadic_wreath_nauru.mph) | [`hexagon:2612.00371`](https://hexagonmath.org/2612.00371) · `L3_Kernel` | `14` proofs: `|UTT|=288`, Nauru Ramanujan gap, `NEG-M24`, `B_5` Gram `det=25` & `LDL^T` PD |
| [`hexagon_2612_00613_horizon_hs1.mph`](proofs/hexagon_2612_00613_horizon_hs1.mph) | [`hexagon:2612.00613v1`](https://hexagonmath.org/2612.00613v1) · `L3_Kernel` | `14` proofs: `NEG-W31`/`NEG-W32`, `G1` kinetic wall, Hopf min-sep, `G4` floor, MacCullagh `O(eps^4)` |
| [`fol_pa_zfc_foundations.mph`](proofs/fol_pa_zfc_foundations.mph) | `L3_Kernel` | `8` FOL/PA/ZFC Hilbert kernel proofs |
| [`morpheus_autoprover_benchmark.mph`](proofs/morpheus_autoprover_benchmark.mph) | `Morpheus-AutoProver-v0.1` · `L3_Kernel` | `9` ground `by auto` proofs |

## External Regression Suites (`benchmarks/`, `5/5` Suites · `112/112` Solved via `by auto`)

| Suite | Count | Coverage |
|---|---|---|
| [`external_wiedijk100.mph`](benchmarks/external_wiedijk100.mph) | `29` (`27` thm, `2` refute) | Wiedijk 100 subset: irrationality of $\sqrt{2},\sqrt{3},\sqrt{5},\sqrt{6},\sqrt{12}$, Euler 4-square, Brahmagupta–Fibonacci, Bézout, geometric/Faulhaber sums, Cauchy–Schwarz, Vandermonde |
| [`external_minif2f_olympiad.mph`](benchmarks/external_minif2f_olympiad.mph) | `24` (`21` thm, `3` refute) | IMO 1959 P1, IMO 1964 P1a, IMO 1983 P6, modular divisibilities, AM–GM 2/3/4-var, Schur deg 3, Nesbitt |
| [`external_smtlib_real_alg.mph`](benchmarks/external_smtlib_real_alg.mph) | `23` (`20` thm, `3` refute) | SMT-LIB `QF_LRA` exact Farkas + counterexample, `QF_NRA` SOS, Wilkinson $W_5/W_6$, Mignotte $M_4/M_5$, Chebyshev $T_5$, Legendre $P_4$ |
| [`external_putnam_hilbert17.mph`](benchmarks/external_putnam_hilbert17.mph) | `16` (`14` thm, `2` refute) | Motzkin Artin Hilbert-17th, Vasile Cirtoaje ($C_3$ cone), Schur deg 4, Putnam classics, adaptive `sqrt_iv` |
| [`external_tauceti_stress.mph`](benchmarks/external_tauceti_stress.mph) | `20` (`16` thm, `4` refute) | Robinson Artin Hilbert-17th, Schur deg 5, 4-var Muirhead/Chebyshev, 8-var 4D Cauchy–Schwarz, 10-var Farkas, extreme dynamic ranges, irrational-min strict peeling, $O(\log p)$-depth primality |

## Usage

```bash
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo test --release --manifest-path morpheus/Cargo.toml

RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo run --release --manifest-path morpheus/Cargo.toml -- \
  --self-test --intake-self-test --datacite-audit --intake-all \
  --check-dir morpheus/proofs --benchmark-dir morpheus/benchmarks \
  --emit-tauceti /tmp/morpheus-tauceti

# First live intake test on Paper #21 (Sharp Eigenvalue Localization, hexagon:2612.10018v2)
./morpheus/target/release/morpheus-lang --intake-paper papers/spectral_graph_interlacing_tauceti
./morpheus/target/release/morpheus-lang --emit-datacite spectral-graph-interlacing-tauceti
./morpheus/target/release/morpheus-lang --assist-goal "forall d1 d2 r1 r2 : Rat, r1 >= 0, r2 >= 0, d1 > r1, d2 > r2 => d1 * d2 > r1 * r2"
```
