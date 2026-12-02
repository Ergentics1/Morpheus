# Morpheus Mathlib4 Companion Formalization (`formalization/`)

Isolated **Mathlib4 (`v4.36.0`)** formalization workspace for **Morpheus** (MIT License; external Lake dependency `leanprover-community/mathlib4 @ v4.36.0` is Apache 2.0 and materialized into gitignored `.lake/` at build time — zero Mathlib source is vendored into this repository).

## Architecture & Separation from Zero-Mathlib Core Oracles

- **Zero-Mathlib Core Preserved (`16` projects, `338` audited theorems):** All `16` paper-level Lean 4.36.0 projects (`lean/`, `papers/*/lean/`, `reconciliation/*/lean/`) remain strictly **zero-dependency / zero-Mathlib** for fast, completely self-contained kernel verification.
- **Exact Toolchain Unity:** Both the `16` zero-Mathlib core projects and this `formalization/` Mathlib4 companion layer are pinned to **`leanprover/lean4:v4.36.0`** (`mathlib4` release tag **`v4.36.0`**, commit `fc4f59e577fe`).
- **End-to-End Traceability:** Linked directly into [`data/formalization/statement_ledger.json`](../data/formalization/statement_ledger.json), [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md), and Gate **`CI-14`** ([`tests/formalization_audit.py`](../tests/formalization_audit.py)), including live `.olean` kernel introspection via `Lean.collectAxioms`.

## Module Inventory (`29` Audited Mathlib4 Theorems)

- [`MorpheusMathlib.lean`](MorpheusMathlib.lean) (`7` root bridges): real-analytic Euler–Mascheroni log brackets over `ℝ`, general `ℝ^n` Hunter–Minkowski Cauchy–Schwarz, generalized `QuaternionAlgebra R a 0 c` reduced-norm multiplicativity (constructive `[propext, Quot.sound]`), and canonical `|S_8|`, `|A_8|`, `|A_7|` group orders.
- [`MorpheusMathlib/Paper15PC8.lean`](MorpheusMathlib/Paper15PC8.lean) (`22` Paper #15 `PC-VIII` bridges covering `8/8` canonical `.tex` statements):
  - **`thm:slicing`:** exact `ℝ^n` `t2Cent` variance, translation & negation invariance, all-degree `ℝ^n` Laguerre–Samuelson (`n ≥ 2`) & shifted Hankel PSD, real `ℝ^8` AM–GM `|∏ x_i| ≤ (T_2/8)^4`, and real `E_6`/`E_7` `Real.rpow` Hunter ceilings.
  - **`prop:luts`:** exact real `2`-inert `T_2^cent(c + 2y) = 4 T_2^cent(y)` scaling and `Polynomial ℤ → ZMod p` root-free divisibility barrier.
  - **`lem:euler` (Tier `F1_symbolic_mathlib`):** literal real-analytic proof over `ℝ` that `(1 - 1/p^2)^(2/3) < 1 - 2/(3p^2)` for every integer `p ≥ 2`.
  - **`thm:agl3`:** `Nat.Prime` certification of all `6` primes & `7` semiprimes in `M_13`, canonical `Polynomial ℤ` `¬ Irreducible` refutations for Hits #2 & #6, and `Polynomial (ZMod 13)` factorization of `f_29737` with `5 ∤ 168` vs. `5 ∣ |A_7|`.
  - **`thm:complete-50of50` & `cor:pure-arith`:** `Polynomial ℤ` `¬ Irreducible` refutation of `SQ115` Hit #4, universal even-octic `q.comp (X^2)` symmetry over any `CommRing R`, and exact Track-1/Track-2 Round-2 ratio gaps.
  - **`thm:neg-m51-m52`:** real-analytic Vieta proof over `ℝ` that `NEG-M51` `ghostA8 = x^8 - 12x^6 + 18x^4 + 1` has strictly at most `4` real roots (`¬` 5 distinct real roots).
  - **`thm:grand`:** `50/50` disjoint partition, canonical group orders (`|AGL_3(2)| = 1344`, `|A_8| = 20160`, `|S_8| = 40320`), and corridor-to-Round-2 ordering.
- [`Audit.lean`](Audit.lean): compile-time `#print axioms` verification on all `29/29` theorems (`0 sorryAx`, `0 Lean.ofReduceBool`, `0` custom axioms).

## Build & Verify Locally

```bash
lake -d formalization exe cache get
lake -d formalization build
python3 tests/formalization_audit.py --self-test --live-lean
```

All Morpheus Mathlib modules (`MorpheusMathlib`, `MorpheusMathlib.Paper15PC8`, and `Audit`) build strictly as pure-`.olean` targets (zero Mathlib C compilation) under `-DwarningAsError=true -DautoImplicit=false`.
