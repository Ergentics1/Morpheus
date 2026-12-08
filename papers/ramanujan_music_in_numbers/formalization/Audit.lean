module

import Solution

/-!
# Compile-Time Axiom Audit (`Audit`) — Paper #16 (16/16 Universal Mathlib4 Suite)

Verifies all 16 universally quantified Mathlib4 `v4.36.0` theorems in
`MorpheusRamanujanChallenge` depend only on standard Lean kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx` and zero
`Lean.ofReduceBool`.
-/

#print axioms MorpheusRamanujanChallenge.euler_four_square_identity
#print axioms MorpheusRamanujanChallenge.quadform_1_2_5_5_mult5_iff
#print axioms MorpheusRamanujanChallenge.dickson_1_2_5_5_omits_15
#print axioms MorpheusRamanujanChallenge.legendre_three_squares_obstruction
#print axioms MorpheusRamanujanChallenge.ramanujan_taxicab_1729_least
#print axioms MorpheusRamanujanChallenge.bernoulli_recurrence_odd_vanishing_and_p01_refutation
#print axioms MorpheusRamanujanChallenge.ramanujanSumC_zero
#print axioms MorpheusRamanujanChallenge.ramanujanSumC_periodic
#print axioms MorpheusRamanujanChallenge.ramanujanSumC_conj_eq_self
#print axioms MorpheusRamanujanChallenge.ramanujanSumC_sum_period_eq_zero
#print axioms MorpheusRamanujanChallenge.ramanujanSumC_orthogonality
#print axioms MorpheusRamanujanChallenge.lpsMatrix_mul
#print axioms MorpheusRamanujanChallenge.lpsMatrix_det
#print axioms MorpheusRamanujanChallenge.lpsMatrix_mul_conj
#print axioms MorpheusRamanujanChallenge.lpsMatrix_isUnit_of_norm_ne_zero
#print axioms MorpheusRamanujanChallenge.hcn_prime_exponent_swap_and_divisor_laws
