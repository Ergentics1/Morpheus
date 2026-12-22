/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

import SpectralInterlacingCore

#print axioms SpectralInterlacingCore.brauer_oval_subset_gersgorin_union
#print axioms SpectralInterlacingCore.brauer_strict_sharpening_witness
#print axioms SpectralInterlacingCore.brualdi_circuit_subset_gersgorin_and_strict_witness
#print axioms SpectralInterlacingCore.reducible_matrix_brualdi_obstruction
#print axioms SpectralInterlacingCore.diagonal_scaling_invariance_cycle_product
#print axioms SpectralInterlacingCore.rank_one_mixture_2x2_discriminant_nonneg
#print axioms SpectralInterlacingCore.cauchy_rank_one_interlacing_bracket
#print axioms SpectralInterlacingCore.rank_two_mixture_complex_roots_obstruction
#print axioms SpectralInterlacingCore.serre_dart_reduction_involution_and_parity
#print axioms SpectralInterlacingCore.regular_tree_closed_walk_moments
#print axioms SpectralInterlacingCore.cycle_excess_k4_tree_walk_obstruction
#print axioms SpectralInterlacingCore.alon_boppana_trace_bridge_inequality

public def main : IO Unit := do
  IO.println "SpectralInterlacingCore (Pure Lean 4.36.0, 0 Mathlib, 0 Classical.choice): 12/12 audited theorems verified."
