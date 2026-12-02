module

public import MorpheusMathlib

/-!
# Compile-Time Axiom Audit (`Audit`)

Verifies that every bridge theorem in `MorpheusMathlib` and `MorpheusMathlib.Paper15PC8`
uses only standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorryAx` and zero `Lean.ofReduceBool`.
-/

-- Root companion bridges (7)
#print axioms MorpheusMathlib.em_inv_succ_lt_log_succ_div
#print axioms MorpheusMathlib.em_log_succ_div_lt_inv
#print axioms MorpheusMathlib.hunter_minkowski_cauchy_schwarz_real
#print axioms MorpheusMathlib.quaternion_norm_mul
#print axioms MorpheusMathlib.deg8_card_S8
#print axioms MorpheusMathlib.deg8_card_A8
#print axioms MorpheusMathlib.deg7_card_A7

-- Paper #15 (PC-VIII) end-to-end Mathlib4 bridges (22)
#print axioms MorpheusMathlib.Paper15PC8.t2Cent_eq_sum_sq_sub
#print axioms MorpheusMathlib.Paper15PC8.t2Cent_translate_invariant
#print axioms MorpheusMathlib.Paper15PC8.t2Cent_neg_invariant
#print axioms MorpheusMathlib.Paper15PC8.universal_laguerre_samuelson_real
#print axioms MorpheusMathlib.Paper15PC8.universal_hankel_psd_real
#print axioms MorpheusMathlib.Paper15PC8.deg8_amgm_constant_term_real
#print axioms MorpheusMathlib.Paper15PC8.e6_e7_real_hunter_ceilings
#print axioms MorpheusMathlib.Paper15PC8.two_inert_scaling_real
#print axioms MorpheusMathlib.Paper15PC8.no_int_div_of_no_zmod_root
#print axioms MorpheusMathlib.Paper15PC8.algebraic_euler_bound_real
#print axioms MorpheusMathlib.Paper15PC8.not_irreducible_of_mul_pos_deg
#print axioms MorpheusMathlib.Paper15PC8.deg7_hit2_not_irreducible
#print axioms MorpheusMathlib.Paper15PC8.deg7_hit6_not_irreducible
#print axioms MorpheusMathlib.Paper15PC8.deg7_f29737_mod13_and_a7_obstruction
#print axioms MorpheusMathlib.Paper15PC8.m13_nat_prime_and_semiprime_rigidity
#print axioms MorpheusMathlib.Paper15PC8.sq115_hit4_not_irreducible
#print axioms MorpheusMathlib.Paper15PC8.even_octic_comp_symm
#print axioms MorpheusMathlib.Paper15PC8.track1_and_track2_round2_gap_ratios
#print axioms MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_shadow_pos_le_three_halves
#print axioms MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_shadow_at_most_two_real_roots
#print axioms MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_not_five_distinct_real_roots
#print axioms MorpheusMathlib.Paper15PC8.grand_50of50_partition_and_group_orders
