# Morpheus Mathlib4 Companion Formalization & Palomar Package (`formalization/`)

Isolated **Mathlib4 (`v4.36.0`)** formalization workspace and **Palomar Registry (`https://palomar-registry.org`)** submission package for **Morpheus** (MIT License; external Lake dependency `leanprover-community/mathlib4 @ v4.36.0` is Apache 2.0 and materialized into gitignored `.lake/` at build time — zero Mathlib source is vendored into this repository).

## Architecture & Separation from Zero-Mathlib Core Oracles

- **Zero-Mathlib Core Preserved (`16` projects, `338` audited theorems):** All `16` paper-level Lean 4.36.0 projects (`lean/`, `papers/*/lean/`, `reconciliation/*/lean/`) remain strictly **zero-dependency / zero-Mathlib** for fast, completely self-contained kernel verification, and every `.lean` file across the entire repository uses Lean 4's modern `module` system (`<= 10,000` physical lines per file, zero symlinks) in full compliance with Palomar's repo-wide source policy.
- **Exact Toolchain Unity:** Both the `16` zero-Mathlib core projects and this `formalization/` Mathlib4 companion layer are pinned to **`leanprover/lean4:v4.36.0`** (`mathlib4` release tag **`v4.36.0`**, commit `fc4f59e577fe`).
- **End-to-End Traceability & Multi-Kernel Replay:** Linked directly into [`data/formalization/statement_ledger.json`](../data/formalization/statement_ledger.json), [`FORMALIZATION_LEDGER.md`](../FORMALIZATION_LEDGER.md), Gate **`CI-7`** / **`CI-14`** ([`tests/formalization_audit.py`](../tests/formalization_audit.py) & [`tests/palomar_audit.py`](../tests/palomar_audit.py)), and live CI sandboxed **`lake comparator`** verification replaying `Solution.lean` against `Challenge.lean` through **Lean 4.36.0 + `nanoda_bin` + `con-ron`**.

## Module & Palomar Package Inventory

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
- [`Challenge.lean`](Challenge.lean): standalone Palomar trusted statement surface (`<= 210` lines, `< 9 KiB`, Lean core + pinned Mathlib4 imports only — zero `MorpheusMathlib` imports) declaring all `22` `MorpheusPaper15.*` theorems with deliberate `sorry` holes.
- [`Solution.lean`](Solution.lean): Palomar solution discharging all `22/22` `MorpheusPaper15.*` theorems via `MorpheusMathlib.Paper15PC8` under `-DwarningAsError=true -DautoImplicit=false` (`0 sorry`, `0 sorryAx`, `0 Lean.ofReduceBool`).
- [`comparator.json`](comparator.json): Palomar-compliant Comparator specification (`Challenge` vs `Solution`, `22` `theorem_names`, `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`, omitting submitter `external_kernels`).
- [`formalization.yaml`](formalization.yaml): `formalization.yaml` `v0.4` metadata linking Paper #15 (`hexagon:2612.00249`, Release `v1.5.1`, Zenodo `10.5281/zenodo.24761753`), MIT license, MSC 2020 / `math.NT`, transparent `NEG-W29` scope, and `8/8` statement alignment.

## Build & Verify Locally

```bash
lake -d formalization exe cache get
lake -d formalization build
python3 tests/formalization_audit.py --self-test --live-lean
python3 tests/palomar_audit.py --self-test --run-comparator
```

All Morpheus Mathlib modules (`MorpheusMathlib`, `MorpheusMathlib.Paper15PC8`, `Audit`, and `Solution`) build strictly as pure-`.olean` targets (zero Mathlib C compilation) under `-DwarningAsError=true -DautoImplicit=false`. Running `tests/palomar_audit.py --run-comparator` injects the toolchain's bundled `nanoda_bin` and `con-ron` kernels into a temporary config and invokes sandboxed `lake comparator` inside `bwrap` (pass `--paranoid` to run all `6` bundled kernels).
