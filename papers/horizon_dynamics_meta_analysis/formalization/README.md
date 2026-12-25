# Morpheus Paper #18 — Mathlib4 (`v4.36.0`) Palomar 3-Kernel Formalization

Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: **Ashton Wilson (Ergentics, LLC)**
Released under Apache License 2.0 ([`LICENSE-APACHE`](../../../LICENSE-APACHE)).

## Overview

Isolated **Lean `4.36.0` + Mathlib4 `v4.36.0`** formalization closing real-analysis, complex Hopf fibration (`Complex.normSq`), calculus (`HasDerivAt`), matrix-trace (`Matrix.trace`), radical (`Real.sqrt`), and `Finset` meta-analytic heterogeneity (`Finset.sum`, `Finset.erase`) theorems over `ℝ` and `ℂ` for Paper #18 (*Hopf Gauge Mechanics, Multipole Equilibria, and Horizon Nuclearity: Meta-Analysis and Retrospective*, [`hexagon:2612.04851`](https://hexagonmath.org/2612.04851), Zenodo [`10.5281/zenodo.25577613`](https://doi.org/10.5281/zenodo.25577613)), complementing the `6`-module choice-free Pure Lean `4.36.0` core in [`../lean/`](../lean/).

## Theorem Suite (`12/12` Universally Quantified)

| # | Declaration (`MorpheusP18Challenge.*`) | Manuscript Reference | Mathlib4 Anchors |
| :-: | :--- | :--- | :--- |
| 1 | `p18_hopf_clifford_fibration_norm_and_kinetic_wall_real` | Theorem 2.1 | `Complex`, `Complex.normSq`, `Real` |
| 2 | `p18_dissipation_envelope_cubic_hasDerivAt_and_floor_real` | Theorem 2.2 | `HasDerivAt`, `Real` |
| 3 | `p18_multipole_equilibrium_shift_hasDerivAt_and_laplace_real` | Theorem 2.4 | `Matrix`, `Matrix.trace`, `HasDerivAt` |
| 4 | `p18_biquadratic_l4_two_window_eigenvalue_characterization_real` | Theorem 2.5 & Example 2.6 | `Real.sqrt`, `Real` |
| 5 | `p18_subtractive_error_upper_bound_vs_ulp_quantization_floor_real` | Theorem 4.1 | `Real`, `Int` |
| 6 | `p18_cochran_gauss_markov_and_lagrange_pairwise_real` | Theorem 5.1(1)–(2) | `Finset`, `Finset.sum`, `Real` |
| 7 | `p18_cochran_shift_invariance_and_quantization_law_real` | Theorem 5.1(3)–(4) | `Finset`, `Finset.sum`, `Real` |
| 8 | `p18_cauchy_lagrange_scaling_factor_positivity_real` | Theorem 5.1(5) | `Finset`, `Finset.erase`, `Finset.sum` |
| 9 | `p18_dersimonian_laird_higgins_bijection_and_shrinkage_real` | Theorem 5.2 | `Real` |
| 10 | `p18_stratified_anova_heterogeneity_decomposition_real` | Theorem 5.4 | `Finset`, `Finset.sum`, `Real` |
| 11 | `p18_pairwise_reml_score_frobenius_fisher_and_pm_deriv_real` | Theorem 5.3 | `Finset`, `Finset.erase`, `HasDerivAt` |
| 12 | `p18_beltrami_morse_cubic_and_conformal_collar_hasSum_real` | Theorems 3.8 & 4.3 | `Finset.Icc`, `HasSum`, `Real.exp`, `Real.sinh`, `Real.cosh` |

## Independent Verification

```bash
lake -d papers/horizon_dynamics_meta_analysis/formalization build
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot --package papers/horizon_dynamics_meta_analysis/formalization
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/horizon_dynamics_meta_analysis/formalization
```
