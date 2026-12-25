# Morpheus Horizon Synthesis Piece II — Mathlib4 (`v4.36.0`) Palomar 3-Kernel Formalization

Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: **Ashton Wilson (Ergentics, LLC)**
Released under Apache License 2.0 ([`LICENSE-APACHE`](../../../../LICENSE-APACHE)).

## Overview

Isolated **Lean `4.36.0` + Mathlib4 `v4.36.0`** formalization closing real-analysis, trigonometric (`Real.sin`, `Real.cos`), radical (`Real.sqrt`), matrix-trace/symplectic (`Matrix.trace`, `Matrix.transpose`), and ODE calculus (`HasDerivAt`, `Real.exp`, `Real.log`) theorems over `ℝ` for Horizon Synthesis Piece II (*Triaxial Small-Body Gravity, Extended-Body CRTBP Equilibria, Cislunar Halo Manifolds, and Bennu Touch-and-Go Guidance*, [`hexagon:2612.02569v1`](https://hexagonmath.org/2612.02569v1), Zenodo [`10.5281/zenodo.25262946`](https://doi.org/10.5281/zenodo.25262946)), complementing the choice-free Pure Lean `4.36.0` core in [`../lean/`](../lean/).

## Theorem Suite (`10/10` Universally Quantified)

| # | Declaration (`MorpheusHS2Challenge.*`) | Manuscript Reference | Mathlib4 Anchors |
| :-: | :--- | :--- | :--- |
| 1 | `hs2_triaxial_equatorial_reinforcement_and_kaula_real` | §2.1 & Example 2.2 | `Real.sin`, `Real.cos`, `Real.sqrt` |
| 2 | `hs2_collinear_triad_tidal_contrast_real` | §2.1 | `Real` |
| 3 | `hs2_four_body_barycentric_inertia_and_tension_inversion_real` | Theorems 2.3–2.4 | `Real.sqrt`, `Real` |
| 4 | `hs2_crtbp_l4_stiffness_discriminant_and_routh_real` | Theorem 3.1 | `Real.sqrt`, `Real` |
| 5 | `hs2_crtbp_l4_quadrupole_hessian_trace_and_anisotropy_real` | Theorem 3.2 | `Matrix`, `Matrix.trace`, `Real.sqrt` |
| 6 | `hs2_extended_l2_equilibrium_shift_and_laplace_trace_real` | Theorem 3.3 | `Matrix`, `Matrix.trace`, `Real` |
| 7 | `hs2_rotating_crtbp_hamiltonian_symplecticity_hasDerivAt_real` | Proposition 4.1 | `Matrix.fromBlocks`, `Matrix.transpose`, `HasDerivAt` |
| 8 | `hs2_broucke_monodromy_trace_and_floquet_projection_real` | Proposition 4.2 | `Real.cos`, `Finset.sum` |
| 9 | `hs2_poncelet_regolith_braking_ode_hasDerivAt_real` | Proposition 5.1 | `HasDerivAt`, `Real.exp`, `Real.log` |
| 10 | `hs2_rotating_asteroid_centrifugal_relief_and_coriolis_hasDerivAt_real` | Proposition 5.2 | `HasDerivAt`, `Real.cos` |

## Independent Verification

```bash
lake -d papers/horizon_synthesis/piece2_smallbody_crtbp/formalization build
./tests/palomar_bot_lean/.lake/build/bin/morpheus-palomar-bot --package papers/horizon_synthesis/piece2_smallbody_crtbp/formalization
python3 -W error tests/palomar_audit.py --self-test --run-comparator --package papers/horizon_synthesis/piece2_smallbody_crtbp/formalization
```
