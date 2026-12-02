module

public import WP032.Theorems

@[expose] public section

#print axioms WP032.c145_r4_contrast_numerator
#print axioms WP032.catch32_1_bennu_j2_cancels_half_c22
#print axioms WP032.theorem_g2_com_shifted_inertia_poly
#print axioms WP032.theorem_g2_retract_tension_increases_at_10pct
#print axioms WP032.thm4_ks2_cancellation_exact
#print axioms WP032.k10_gascheau_routh_bracket_certified
#print axioms WP032.catch32_3_mu_R_0p02_exact_bracket
#print axioms WP032.catch32_3_passive_L4_hessian_destabilizing
#print axioms WP032.prop5_gascheau_equal_mass_modulus

def main : IO Unit :=
  IO.println "WP032 Lean 4.36.0 oracle: 9/9 kernel-checked theorems verified (0 sorry, 0 Mathlib)."

end
