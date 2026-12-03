# Morpheus Mathlib4 Companion Formalization & Palomar Package (`formalization/`)

Isolated **Mathlib4 (`v4.36.0`)** formalization workspace and **Palomar Registry (`https://palomar-registry.org`)** submission package for **Morpheus** (MIT License; external Lake dependency `leanprover-community/mathlib4 @ v4.36.0` is Apache 2.0 and materialized into gitignored `.lake/` at build time — zero Mathlib source is vendored into this repository).

## Architecture & Separation from Zero-Mathlib Core Oracles

- **Zero-Mathlib Core Preserved (`16` projects, `338` audited theorems):** All `16` paper-level Lean 4.36.0 projects (`lean/`, `papers/*/lean/`, `reconciliation/*/lean/`) remain strictly **zero-dependency / zero-Mathlib** for fast, completely self-contained kernel verification, and every `.lean` file across the entire repository uses Lean 4's modern `module` system (`<= 10,000` physical lines per file, zero symlinks) in full compliance with Palomar's repo-wide source policy.
- **Exact Toolchain Unity:** Both the `16` zero-Mathlib core projects and this `formalization/` Mathlib4 companion layer are pinned to **`leanprover/lean4:v4.36.0`** (`mathlib4` release tag **`v4.36.0`**, commit `fc4f59e577fe`).
- **End-to-End Traceability & Multi-Kernel Replay:** Linked directly into [`data/formalization/statement_ledger.json`](../data/formalization/statement_ledger.json), [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md), Gate **`CI-7`** / **`CI-14`** ([`tests/formalization_audit.py`](../tests/formalization_audit.py) & [`tests/palomar_audit.py`](../tests/palomar_audit.py)), and live CI sandboxed **`lake comparator`** verification replaying `Solution.lean` against `Challenge.lean` through **Lean 4.36.0 + `nanoda_bin` + `con-ron`**.

## Module & Palomar Package Inventory

- [`MorpheusMathlib/HermiteSylvester.lean`](MorpheusMathlib/HermiteSylvester.lean) (**Universal `Tier F1` Algebraic & Real-Root Theorems**):
  - **Sylvester's Criterion** (`posDef_iff_leadingPrincipalMinors_pos`): every real symmetric `n × n` matrix is positive definite iff all `n` leading principal minors are strictly positive (proved by Schur complement induction).
  - **Exact `L D Lᵀ` & Fraction-Free Integer Congruence Bridges** (`posDef_iff_of_ldlt`, `posDef_and_det_of_rat_ldlt`, `posDef_and_det_of_int_congruence`, `splits_real_and_separable_and_det_of_checkCongruenceList`): `O(n^3)` pure-kernel certification of positive definiteness and exact determinant without `n!`-term Leibniz expansion.
  - **Universal Newton–Girard Power-Sum & Hermite–Vandermonde Bridges** (`newtonPowerSum_eq_sum_pow`, `polyHermiteMatrix_map_eq_vandermonde`, `polyHermiteMatrix_det_eq_vandermonde_sq`) over every commutative ring `R`.
  - **Hermite's Real-Root Theorem (1856)** (`splits_real_and_separable_iff_hermiteMatrix_posDef`, `splits_real_and_separable_iff_leadingPrincipalMinors_pos`): every monic degree-`n` `f ∈ ℤ[X]` splits into `n` distinct real roots over `ℝ` (`(f.map ℝ).Splits ∧ (f.map ℝ).Separable`) **if and only if** its Hermite matrix is positive definite **if and only if** all `n` leading principal minors are strictly positive.
- [`MorpheusMathlib/GroupOrders.lean`](MorpheusMathlib/GroupOrders.lean) (`6` canonical Mathlib4 group-order theorems): `Nat.card (GL (Fin 3) (ZMod 2)) = 168` (via `Matrix.card_GL_field`), `Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) = 1344` (`|AGL_3(2)|`), `5 ∤ |GL_3(𝔽_2)|`, `5 ∤ |AGL_3(2)|`, `|A_7| = 2520`, `|A_8| = 20160`, `|S_8| = 40320`.
- [`MorpheusMathlib/Paper15HermiteCerts.lean`](MorpheusMathlib/Paper15HermiteCerts.lean) (`33` exact Mathlib4 `Splits ∧ Separable` + `det(H(f))` certifications): applies Hermite's Real-Root Theorem (1856) via pure-kernel `decide` (zero `native_decide`) to certify all `3/3` `NEG-M51` positive-discriminant complex-root ghosts (`ghost8`, `ghost15`, `ghostA8`), both `NEG-M52` `__int128` Sturm overflow dual traps (`negM52TrapFP`, `negM52TrapFR`), all `5/5` classical positive controls (`Pohst7`, `ℚ(ζ_17)^+`, `ℚ(ζ_32)^+`, `ℚ(ζ_60)^+`, `ℚ(ζ_29)^+_7`), `f_29737`, all `9/9` Track-1 Round-2 octics, and all `13/13` Track-2 Round-2 octics.
- [`MorpheusMathlib.lean`](MorpheusMathlib.lean) (`7` root bridges): real-analytic Euler–Mascheroni log brackets over `ℝ`, general `ℝ^n` Hunter–Minkowski Cauchy–Schwarz, generalized `QuaternionAlgebra R a 0 c` reduced-norm multiplicativity (constructive `[propext, Quot.sound]`), and canonical `|S_8|`, `|A_8|`, `|A_7|` group orders.
- [`MorpheusMathlib/Paper15PC8.lean`](MorpheusMathlib/Paper15PC8.lean) (`22` Paper #15 `PC-VIII` theorems covering `8/8` canonical `.tex` statements):
  - **`thm:slicing`:** exact `ℝ^n` `t2Cent` variance, translation & negation invariance, all-degree `ℝ^n` Laguerre–Samuelson (`n ≥ 2`) & shifted Hankel PSD, real `ℝ^8` AM–GM `|∏ x_i| ≤ (T_2/8)^4`, and real `E_6`/`E_7` `Real.rpow` Hunter ceilings.
  - **`prop:luts`:** exact real `2`-inert `T_2^cent(c + 2y) = 4 T_2^cent(y)` scaling and `Polynomial ℤ → ZMod p` root-free divisibility barrier.
  - **`lem:euler` (Tier `F1_symbolic_mathlib`):** literal real-analytic proof over `ℝ` that `(1 - 1/p^2)^(2/3) < 1 - 2/(3p^2)` for every integer `p ≥ 2`.
  - **`thm:agl3`:** `Nat.Prime` certification of all `6` primes & `7` semiprimes in `M_13`, canonical `Polynomial ℤ` `¬ Irreducible` refutations for Hits #2 & #6, and `Polynomial (ZMod 13)` factorization of `f_29737` with `5 ∤ |GL_3(𝔽_2)|` vs. `5 ∣ |A_7|`.
  - **`thm:complete-50of50` & `cor:pure-arith`:** `Polynomial ℤ` `¬ Irreducible` refutation of `SQ115` Hit #4, universal even-octic `q.comp (X^2)` symmetry over any `CommRing R`, and exact Track-1/Track-2 Round-2 ratio gaps.
  - **`thm:neg-m51-m52`:** direct real-analytic Vieta proof over `ℝ` that `NEG-M51` `ghostA8 = x^8 - 12x^6 + 18x^4 + 1` has strictly at most `4` real roots (complementing the universal Hermite–Sylvester proof covering all 3 `NEG-M51` ghosts and both `NEG-M52` traps).
  - **`thm:grand`:** genuine canonical Mathlib4 group orders (`|GL_3(𝔽_2)| = 168`, `|AGL_3(2)| = 1,344`, `|A_8| = 20,160`, `|S_8| = 40,320`) and strict corridor-to-Round-2 ordering.
- [`Audit.lean`](Audit.lean): compile-time `#print axioms` verification on all `78/78` theorems (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms).
- [`Challenge.lean`](Challenge.lean): standalone Palomar trusted statement surface (`394` lines, `< 20 KiB`, Lean core + pinned Mathlib4 imports only — zero `MorpheusMathlib` imports) declaring `42` `MorpheusPaper15.*` theorems with deliberate `sorry` holes.
- [`Solution.lean`](Solution.lean): Palomar solution discharging all `42/42` `MorpheusPaper15.*` theorems under `-DwarningAsError=true -DautoImplicit=false` (`0 sorry`, `0 sorryAx`, `0 Lean.ofReduceBool`).
- [`comparator.json`](comparator.json): Palomar-compliant Comparator specification (`Challenge` vs `Solution`, `42` `theorem_names`, `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`, omitting submitter `external_kernels`).
- [`formalization.yaml`](formalization.yaml): `formalization.yaml` `v0.4` metadata linking Paper #15 (`hexagon:2612.00249v1`, Release `v1.5.1`, Zenodo `10.5281/zenodo.24761753`), MIT license, MSC 2020 / `math.NT`, transparent `NEG-W29` / `NEG-E15` scope, and `8/8` statement alignment.

## Build & Verify Locally

```bash
lake -d formalization exe cache get
lake -d formalization build
python3 tests/formalization_audit.py --self-test --live-lean
python3 tests/palomar_audit.py --self-test --run-comparator
```

All Morpheus Mathlib modules (`MorpheusMathlib`, `GroupOrders`, `HermiteSylvester`, `Paper15HermiteCerts`, `Paper15PC8`, `Audit`, and `Solution`) build strictly as pure-`.olean` targets (zero Mathlib C compilation) under `-DwarningAsError=true -DautoImplicit=false`. Running `tests/palomar_audit.py --run-comparator` injects the toolchain's bundled `nanoda_bin` and `con-ron` kernels into a temporary config and invokes sandboxed `lake comparator` inside `bwrap` (pass `--paranoid` to run all `6` bundled kernels).
