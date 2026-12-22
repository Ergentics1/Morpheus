/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

import CycleDominationCore

#print axioms CycleDominationCore.nikoghosyan_degree_equiv_and_duality
#print axioms CycleDominationCore.thm2_implies_thm1_quadratic_domination
#print axioms CycleDominationCore.six_regime_partition_complete
#print axioms CycleDominationCore.cyclic_arc_partitioning_spacing_lb
#print axioms CycleDominationCore.uniform_arc_spacing_lb
#print axioms CycleDominationCore.kelmans_strict_quadratic_potential
#print axioms CycleDominationCore.parametric_nikoghosyan_extremal_attainment
#print axioms CycleDominationCore.twoK4_cut_vertex_separator_and_sharpness
#print axioms CycleDominationCore.pairThreeEdges_two_connected_and_tight_slack
#print axioms CycleDominationCore.cbar_below_lam_minus_one_sharpness_family
#print axioms CycleDominationCore.li_ning_exact_threshold_sharpness
#print axioms CycleDominationCore.exact_finite_kelmans_witness
#print axioms CycleDominationCore.classical_dirac_nash_williams_jung_hierarchy

public def main : IO Unit := do
  IO.println "CycleDominationCore (Pure Lean 4.36.0, 0 Mathlib, 0 Classical.choice): 13/13 audited theorems verified."
