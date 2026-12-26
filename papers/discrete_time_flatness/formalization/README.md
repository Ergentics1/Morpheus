# Morpheus Paper #20 Edition 2 — Mathlib4 `v4.36.0` Palomar 3-Kernel Companion (`MorpheusDTF20`)

**Author:** Ashton Wilson (Ergentics, LLC)  
**Rights:** © 2026 Ergentics, LLC. All rights reserved.  
**License:** Apache License 2.0 ([`LICENSE-APACHE`](../../../LICENSE-APACHE))  
**Toolchain:** Lean `v4.36.0` + Mathlib4 `v4.36.0` (isolated Lake package, `0 sorryAx` in `Solution.lean`/`MorpheusDTF20/`, literal axioms `[propext, Classical.choice, Quot.sound]`).

## Scope (`14/14` Universally Quantified Control, Matrix, & Calculus Theorems)

Extends the merged [`google-deepmind/formal-papers` PR `#103`](https://github.com/google-deepmind/formal-papers/pull/103) discharge (commit `2d9a0b705f62`) of Kolar, Schöberl, & Diwold (2021) and Kolar, Diwold, & Schöberl (2023) with fourteen standalone theorems in [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) (audited via [`Audit.lean`](Audit.lean)):

1. `MorpheusDTF20Challenge.distribution_codistribution_duality`: `finrank E + finrank (Submodule.dualAnnihilator E) = n + m` and kernel-intersection rank-nullity over `ℝ`.
2. `MorpheusDTF20Challenge.algorithm_ascent_termination_and_submersive_drop`: sharp stabilization horizon `kbar <= n + 1` and submersive decomposition conservation with strict descent `n₁ < n`.
3. `MorpheusDTF20Challenge.kalman_controllability_forward_flat_iff`: exact universal submodule equality `algDelta A B k = kalmanSubspace A B k` and forward-flatness iff Kalman controllability over every `A, B`.
4. `MorpheusDTF20Challenge.shift_jacobian_highest_order_rank_eq`: highest-shift Jacobian kernel and rank conservation under injective `∂_u f` (Schrotshamer–Kolar–Schöberl 2026, Proposition 12).
5. `MorpheusDTF20Challenge.state_only_flat_lift_zero_input_fderiv`: `HasFDerivAt` chain-rule proof that lifted state-only flat outputs have identically zero input Fréchet derivative.
6. `MorpheusDTF20Challenge.delay_plant_equilibrium_and_noneq_obstruction`: global `HasFDerivAt`, equilibrium characterization, and non-equilibrium obstruction for `x^+ = u`.
7. `MorpheusDTF20Challenge.decoupled_plant_rank_deficit_and_obstruction`: `finrank (algE decA decB 2) = 2 < 3`, 1D dual annihilator obstruction, and invariant-mode reachability failure.
8. `MorpheusDTF20Challenge.kolar_nonlinear_triangular_fderiv_and_inversion`: global `HasFDerivAt`, global surjectivity, exact 2D kernel basis, `k = 1` projectable recovery vector, and exact zero-residual state-only flat output inversion for the nonlinear 3-state 2-input Kolar triangular plant.
9. `MorpheusDTF20Challenge.universal_nonlinear_horizon_from_pushforward_ascent`: universal nonlinear pushforward-ascent horizon `r <= n - r_u + 1` (`H6a`) paired with explicit `(3, 2)` redundant-input refutation witness `r = 3 > 2` (`H6b`).
10. `MorpheusDTF20Challenge.sfl_cubic_input_intersection_first_duality`: global `HasFDerivAt` on `x_1^+ = x_2, x_2^+ = x_1 + u + u^3`, exact kernel vector, nonzero `6u != 0` un-intersected Lie leak, and universal `Submodule.dualAnnihilator` defect conservation (`H1`).
11. `MorpheusDTF20Challenge.refute_draft2_axis4_plant_forward_flat`: global `HasFDerivAt` refutation of Draft II (4.1) via nonzero projectable field `w_0` and explicit forward-flat rational inversion over `ℝ` (`H2`).
12. `MorpheusDTF20Challenge.parametric_axis4_curved_witness_and_barrier`: parametric curved Axis 4 witness `f_λ` global `HasFDerivAt`, global polynomial inverse `g_λ`, 2D kernel, `-4 λ² s³ != 0` obstruction, barrier bound `F(1/4) < 1/2`, uniform trajectory-disk positivity, and exact `λ_c = 1/16` pole-vs-fold phase transition with 2-periodic zero-slack witness over `Real.sqrt` (`H3`, `H7`).
13. `MorpheusDTF20Challenge.strictly_two_sided_64_and_eps_bifurcation`: decoupled `(6, 4)` dual stalls (`7 < 10`, `3 > 0`) and universal `ε != 0` singular-perturbation forward-flat bifurcation over `Real.sqrt` (`H4`, `H10`).
14. `MorpheusDTF20Challenge.parallel_chain_prolongation_and_orthogonal_invariance`: orthogonal Kalman power & `Module.finrank` invariance under `Q * Q.transpose = 1`, unimodular shear `det = 1` & Frobenius trace blowup `2 + (p*s)^2`, and universal `(L+1, 2)` parallel-chain Brunovský lift over `ℝ` (`H8`, `H9`).

Complements the `40/40` choice-free Pure Lean 4.36.0 theorems in `papers/discrete_time_flatness/lean/` and `16/16` `L4_Sealed` Morpheus Proof Language certificates in `morpheus/proofs/discrete_time_flatness_p20.mph`.

## Verification

```bash
python3 -W error tests/palomar_audit.py --self-test --run-comparator \
  --package papers/discrete_time_flatness/formalization
```
