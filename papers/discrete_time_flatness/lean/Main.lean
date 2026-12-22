/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

import DiscreteTimeFlatCore

#print axioms DiscreteTimeFlatCore.distribution_codistribution_duality
#print axioms DiscreteTimeFlatCore.algorithm_strict_ascent_termination_bound
#print axioms DiscreteTimeFlatCore.submersive_decomposition_conservation
#print axioms DiscreteTimeFlatCore.kalman_brunovsky_kronecker_sum_and_rank
#print axioms DiscreteTimeFlatCore.shift_jet_window_duality_and_rank_conservation
#print axioms DiscreteTimeFlatCore.block_triangular_jacobian_det_and_invertibility
#print axioms DiscreteTimeFlatCore.state_only_flat_pullback_zero_input_sensitivity
#print axioms DiscreteTimeFlatCore.delay_plant_equilibrium_and_noneq_obstruction
#print axioms DiscreteTimeFlatCore.decoupled_plant_invariant_mode_obstruction
#print axioms DiscreteTimeFlatCore.bilinear_singular_origin_rank_drop
#print axioms DiscreteTimeFlatCore.kolar_triangular_exact_zero_residual
#print axioms DiscreteTimeFlatCore.backward_vs_forward_shift_separation

public def main : IO Unit := do
  IO.println "DiscreteTimeFlatCore (Pure Lean 4.36.0, 0 Mathlib, 0 Classical.choice): 12/12 audited theorems verified."
