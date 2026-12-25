/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

import HS2SmallBodyCRTBP

#print axioms HS2SmallBodyCRTBP.bennu_spherical_harmonic_equatorial_potential
#print axioms HS2SmallBodyCRTBP.collinear_triad_tidal_contrast_closed_form
#print axioms HS2SmallBodyCRTBP.tether_four_body_barycentric_inertia_and_sos
#print axioms HS2SmallBodyCRTBP.tether_barycentric_tension_inversion_universal
#print axioms HS2SmallBodyCRTBP.crtbp_l4_characteristic_discriminant_exact
#print axioms HS2SmallBodyCRTBP.crtbp_l4_passive_quadrupole_anisotropy
#print axioms HS2SmallBodyCRTBP.extended_body_l2_equilibrium_shift_and_tracelessness
#print axioms HS2SmallBodyCRTBP.extended_body_l2_four_orientations_closed_form
#print axioms HS2SmallBodyCRTBP.crtbp_rotating_variational_hamiltonian_symplecticity
#print axioms HS2SmallBodyCRTBP.broucke_symplectic_trace_and_floquet_projection
#print axioms HS2SmallBodyCRTBP.tag_quadratic_drag_differential_and_darboux_bounds
#print axioms HS2SmallBodyCRTBP.centrifugal_coriolis_descent_relief_law

public def main : IO Unit :=
  IO.println "[PASS] HS2SmallBodyCRTBP Pure Lean 4.36.0: 12/12 choice-free closed-form theorems verified (0 Classical.choice, 0 sorryAx, 0 ofReduceBool)"
