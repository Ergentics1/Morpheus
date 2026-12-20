# Morpheus Proof Language (`morpheus/`, `.mph`, Apache-2.0)

First-party, zero-crate, zero-`unsafe` mathematical proof programming language written in **Rust Edition 2024** (`license = "Apache-2.0"`), pairing exact native mathematical primitives with a small LCF-style proof kernel and a standalone zero-`sorry`, zero-Mathlib **Lean 4.36.0** certificate compiler.

## Architecture

| Layer | Files | Responsibility |
|---|---|---|
| **Exact Math Primitives** | [`src/math/`](src/math/) | Arbitrary-precision `BigInt` (`ext_gcd`, `lcm`, squarefree odd-prime witness), canonical `BigRat` (continued-fraction reconstruction), `Q[x]` `Poly` (Euclidean & extended GCD, Yun square-free decomposition, exact Sturm chain), canonical sparse `Q[x_0..x_{k-1}]` `MPoly` (symmetry/cyclic checks, homogenization), `RatMatrix` (Bareiss `det`, Sylvester PD, exact `LDL^T`, pivoted rank-deficient `psd_sum_of_squares`, Hermite matrix `H(f)`), and certified rational `Interval` (`sqrt_iv` adaptive Heron brackets) |
| **Language Frontend** | [`src/lang/`](src/lang/) | Pure-ASCII `.mph` lexer, parser, and evaluator with universal quantifiers (`forall x y [: Rat|Int|Nat], [hyps =>] goal`), `coprime(a, b)`, `sum(k, lo, hi, body)`, first-class `prisma identified=<N> screened=<M> eligible=<E> included=<K>` & `source <key> apa "<APA 7th>" (doi|id|url) "<...>"` primary-source metadata declarations, and hard syntax-floor bans on floats, Trojan-Source bidi Unicode, and escape keywords (`sorry`, `admit`, `axiom`, `unsafe`, `extern`, `eval`, `deprecated`) |
| **Model Allowlist & Auto-Prover** | [`src/agent.rs`](src/agent.rs), [`src/prover/`](src/prover/) | Enforces the Active Model Allowlist (`Gemini*` & first-party `Morpheus*` only) and runs **`Morpheus-AutoProver-v0.3`** (`by auto`, zero external APIs) with 6 untrusted certificate-synthesizing engines: exact `BigRat` Phase-I Simplex Farkas (`farkas.rs`), Rational SOS / Reznick Newton-polytope + over-relaxed Douglas–Rachford (`rho=1.5`) + extreme dynamic-range rescaling / $S_n$ (`n=2..5`) & $C_3$ Order Cones / Positivstellensatz / Artin Hilbert-17th + exact Sturm critical-point & damped diagonal-Newton off-grid falsifiers + Sturm-guided irrational-minimum strict peeling (`sos.rs`), Faulhaber & Geometric `SumInduction` + periodic `ModDivInduction` (`induction.rs`), `BezoutCoprime` & squarefree-descent `IrrationalSqrt` (`number_theory.rs`), and adaptive `sqrt_iv` refinement (ceiling `14` Newton iterations) |
| **Trusted LCF Kernel & Traps** | [`src/kernel.rs`](src/kernel.rs) | Small LCF kernel independently re-verifying every synthesized certificate from scratch (`theorem`, `refute` with structured `CounterexampleProp`, `correspondence`), enforcing monotone PRISMA 2020 flow counts, valid APA 7th + persistent-identifier primary sources (mandatory at `level L4_Sealed`), Lean docstring-breakout guards, conditional `SplitMix64`/`FNV-1a64`/`SHA-256` receipt binding (backward-compatible for legacy `L3_Kernel` modules without `prisma`/`source`), and **`36/36` adversarial negative controls** (`T01`–`T36`) |
| **Universal Lean 4.36.0 & TauCeti Compiler** | [`src/lean_emit.rs`](src/lean_emit.rs) | Compiles all ground and universal `.mph` certificates into Mathlib4-style `module` files (emitting `- PRISMA :` & `- Sources:` provenance inside `/-! ... -/`, selective `@[expose] public`/`public`/`private`, docstrings ending in `.`, zero `.1`/`.2` numeric projections, `O(log p)`-depth `noDivisorPow2` primality, `symm2..5_nonneg`/`cyc3_nonneg`, `MPExpr.varPow`/`sq`/`pow`, exact $\mathbb{Q}$-homogenization, and non-vacuous `¬ (∀ ...)` counterexamples) via standalone `--emit-lean` or TauCeti-ready `--emit-tauceti` (`lake build --iofail`, shared `MorpheusPrelude`, every file `<= 1,250L`, separate `AxiomAudit.lean` with `0 sorryAx` and `0 Lean.ofReduceBool`) |

## Verified Proof Corpus (`proofs/`, `69` Proofs)

| Module | Source / Model | Certified Results |
|---|---|---|
| [`hexagon_2612_00134_euler_mascheroni.mph`](proofs/hexagon_2612_00134_euler_mascheroni.mph) | [`hexagon:2612.00134v2`](https://hexagonmath.org/2612.00134v2) · `Gemini 4 Neon` | Aptekarev `n=2,4` exact steps, `NEG-M45` refutation, Sondow `n=3`, Robin `n=10080`, `NEG-M50` DeTemple sign, `p_19/q_19` correspondence |
| [`hexagon_2612_00249_deg8_closure.mph`](proofs/hexagon_2612_00249_deg8_closure.mph) | [`hexagon:2612.00249v1`](https://hexagonmath.org/2612.00249v1) · `Gemini 4 Neon` | `|GL_3(F_2)|=168`, `|AGL_3(2)|=1344`, exact Hermite–Sylvester + Sturm + discriminant for `pohst7`, `f_29737`, `Q(zeta_17)^+`, `Q(zeta_32)^+`, `NEG-M51` non-real refutation |
| [`hexagon_2612_00371_triadic_wreath_nauru.mph`](proofs/hexagon_2612_00371_triadic_wreath_nauru.mph) | [`hexagon:2612.00371`](https://hexagonmath.org/2612.00371) · `Gemini 4 Neon` | `|UTT|=288`, Nauru Ramanujan gap `2 < sqrt(5) < sqrt(8)`, `NEG-M24` refutation, `B_5` Gram `det=25` & `LDL^T` PD |
| [`hexagon_2612_00613_horizon_hs1.mph`](proofs/hexagon_2612_00613_horizon_hs1.mph) | [`hexagon:2612.00613`](https://hexagonmath.org/2612.00613) · `Gemini 4 Neon` | `NEG-W31`/`NEG-W32` refutations, `G1` kinetic wall (`361/39 > 9`), Hopf min-sep `> 0.5176`, `G4` floor & `740/33` bypass, `K4` & MacCullagh `O(eps^4)` correspondences |
| [`morpheus_autoprover_benchmark.mph`](proofs/morpheus_autoprover_benchmark.mph) | `Morpheus-AutoProver-v0.1` (`by auto`) | `9/9` goals across `BigInt`, `Poly`, Hermite–Sylvester, Sturm, `RatMatrix`, `Interval`, `refute`, & `correspondence` |

## External Mathematical Benchmark Suites (`benchmarks/`, `112/112` Solved via `by auto`)

Pure external test/development corpus (`100%` independent of Morpheus papers, every theorem proved via `by auto` by `Morpheus-AutoProver-v0.3` in `~144 ms` and independently cross-verified in zero-Mathlib **Lean 4.36.0** under `lake build --iofail` + `-DwarningAsError=true -DautoImplicit=false` with `0` warnings, `0 sorryAx`, and `0 Lean.ofReduceBool`):

| Suite | Count | Coverage |
|---|---|---|
| [`external_wiedijk100.mph`](benchmarks/external_wiedijk100.mph) | `29` (`27` thm, `2` refute) | Wiedijk 100 subset: #01 irrationality of $\sqrt{2},\sqrt{3},\sqrt{5},\sqrt{6},\sqrt{12}$, #04 Pythagorean param, #16 Abel quintic, #19 Euler 4-square (8-var), #20 Brahmagupta–Fibonacci, #45 quadratic reciprocity, #60 Bézout, #66 geometric series, #70 perfect numbers, #74 Gauss/Odd/Faulhaber $k^2$–$k^4$, #78 2D/3D Cauchy–Schwarz, #97 Vandermonde |
| [`external_minif2f_olympiad.mph`](benchmarks/external_minif2f_olympiad.mph) | `24` (`21` thm, `3` refute) | IMO 1959 P1 (`coprime(21n+4, 14n+3)`), IMO 1964 P1a, IMO 1983 P6 Ravi, 8 Olympiad modular divisibilities, Sophie Germain, Lagrange 3D, miniF2F algebra/induction, AM–GM 2/3/4-var, Schur deg 3, Nesbitt |
| [`external_smtlib_real_alg.mph`](benchmarks/external_smtlib_real_alg.mph) | `23` (`20` thm, `3` refute) | SMT-LIB `QF_LRA` exact Farkas linear arithmetic + primal counterexample, `QF_NRA` SOS (incl. strict `>`), Wilkinson $W_5/W_6$, Mignotte $M_4/M_5$, Chebyshev $T_5$, Legendre $P_4$ |
| [`external_putnam_hilbert17.mph`](benchmarks/external_putnam_hilbert17.mph) | `16` (`14` thm, `2` refute) | 2-var & homogenized 3-var **Motzkin** polynomial via Artin Hilbert-17th multiplier, **Vasile Cirtoaje** cyclic quartic ($C_3$ cone), Schur deg 4, Putnam classics, adaptive `sqrt_iv`, telescoping sum, polynomial coprimality |
| [`external_tauceti_stress.mph`](benchmarks/external_tauceti_stress.mph) | `20` (`16` thm, `4` refute) | **TauCeti v0.3 Stress Suite:** Robinson 2-var ($\mathbb{Q}$-homogenized) & 3-var Artin Hilbert-17th, Schur deg 5, 4-var Muirhead & Chebyshev (`symm4_nonneg`), 8-var 4D Cauchy–Schwarz, 10-var $\mathbb{Q}$-homogenized Farkas chain, `10^100`/`10^-12` dynamic ranges, irrational-minimum strict positivity `(x^2 - 2)^2 + 10^-4 / 10^-8 > 0`, deg-10 univariate SOS, `p = 1000003` & `4*1000003` $O(\log p)$-depth irrationality, 19-digit adaptive `sqrt_iv`, and 4 non-vacuous off-grid/irrational-min/large-square refutations |

## Usage

```bash
RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo test --release --manifest-path morpheus/Cargo.toml

RUSTFLAGS="-F unsafe_code -F deprecated -F deprecated-in-future -F non-ascii-idents -D warnings" \
  cargo run --release --manifest-path morpheus/Cargo.toml -- \
  --self-test --check-dir morpheus/proofs --benchmark-dir morpheus/benchmarks \
  --emit-tauceti /tmp/morpheus-tauceti

lake -d /tmp/morpheus-tauceti build --iofail
lake -d /tmp/morpheus-tauceti env lean -DwarningAsError=true -DautoImplicit=false /tmp/morpheus-tauceti/AxiomAudit.lean
```
