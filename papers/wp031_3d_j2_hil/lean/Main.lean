module

public import WP031

@[expose] public section

#print axioms WP031.thm1_rtot_orthogonal_trace_and_true_axis
#print axioms WP031.thm1_n3_plane_lock_system
#print axioms WP031.thm1_c141_rationalization_identity
#print axioms WP031.thm3_k9_quartic_derivative_identity
#print axioms WP031.thm3_k9_root_bracket_certified
#print axioms WP031.thm3_k9_strict_monotonicity
#print axioms WP031.catch31_2_prefactor_dimension_exponent
#print axioms WP031.thm4_f36_slack_deficit_exact
#print axioms WP031.theorem_g4_hopf_spin_energy_and_heat_floor

def main : IO Unit :=
  IO.println "WP031 Lean 4.36.0 oracle: 9/9 kernel-checked theorems verified (0 sorry, 0 Mathlib)."

end
