module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MorpheusMathlib.DedekindCriterion
public import MorpheusMathlib.DedekindGalois
public import MorpheusMathlib.GradedCharpoly
public import MorpheusMathlib.GroupOrders
public import MorpheusMathlib.HermiteSylvester
public import MorpheusMathlib.HunterMinkowski
public import MorpheusMathlib.Paper15HermiteCerts
public import MorpheusMathlib.Paper15PC8

/-!
# Morpheus Mathlib4 Companion Formalization (`MorpheusMathlib`)

Establishes end-to-end Mathlib4 (`v4.36.0`) research theorems and bridges across
Morpheus's canonical types (`ℝ`, `ℂ`, `Real.log`, `QuaternionAlgebra`, `GL (Fin 3) (ZMod 2)`,
`AffineEquiv`, `alternatingGroup`, `Equiv.Perm`, `Matrix.PosDef`, `Polynomial.Splits`,
`Polynomial.Separable`, `Polynomial.Gal`, `AdjoinRoot`, `IntermediateField`,
`NumberField`, `IsTotallyReal`, `NumberField.discr`, `NumberField.RingOfIntegers.exponent`,
`LinearMap.charpoly`, `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `Ideal.absNorm`, `ZLattice`).
-/

@[expose] public section

namespace MorpheusMathlib

/-- Paper #14 (`EM`): Standard real-analytic log bracket `1 / (n + 1) < log ((n + 1) / n)`
for every positive integer `n`, driving Euler–Mascheroni sequence monotonicity over `ℝ`. -/
theorem em_inv_succ_lt_log_succ_div (n : ℕ) (hn : 0 < n) :
    (1 : ℝ) / ((n : ℝ) + 1) < Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hx_pos : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := div_pos hn_pos hn1_pos
  have hx_ne : (n : ℝ) / ((n : ℝ) + 1) ≠ 1 := by
    intro h
    have h1 : (n : ℝ) = (n : ℝ) + 1 := (div_eq_one_iff_eq hn1_pos.ne').mp h
    linarith
  have hlog : Real.log ((n : ℝ) / ((n : ℝ) + 1)) < (n : ℝ) / ((n : ℝ) + 1) - 1 :=
    Real.log_lt_sub_one_of_pos hx_pos hx_ne
  have hinv : Real.log (((n : ℝ) + 1) / (n : ℝ)) = -Real.log ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [← Real.log_inv, inv_div]
  have halg : -((n : ℝ) / ((n : ℝ) + 1) - 1) = (1 : ℝ) / ((n : ℝ) + 1) := by
    field_simp [hn1_pos.ne']
    ring
  linarith

/-- Paper #14 (`EM`): Upper real-analytic log bracket `log ((n + 1) / n) < 1 / n`
for every positive integer `n`. -/
theorem em_log_succ_div_lt_inv (n : ℕ) (hn : 0 < n) :
    Real.log (((n : ℝ) + 1) / (n : ℝ)) < (1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hx_pos : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := div_pos hn1_pos hn_pos
  have hx_ne : ((n : ℝ) + 1) / (n : ℝ) ≠ 1 := by
    intro h
    have h1 : (n : ℝ) + 1 = (n : ℝ) := (div_eq_one_iff_eq hn_pos.ne').mp h
    linarith
  have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ)) < ((n : ℝ) + 1) / (n : ℝ) - 1 :=
    Real.log_lt_sub_one_of_pos hx_pos hx_ne
  have halg : ((n : ℝ) + 1) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Paper #15 (`PC-VIII`): Exact Hunter–Minkowski variance identity over `ℝ` for any finite
real tuple `x : Fin n → ℝ`: `(∑ x_i)^2 ≤ n * ∑ x_i^2`. -/
theorem hunter_minkowski_cauchy_schwarz_real {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set s : ℝ := ∑ i : Fin n, x i
  have hsq : 0 ≤ ∑ i : Fin n, ((n : ℝ) * x i - s) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp :
      ∑ i : Fin n, ((n : ℝ) * x i - s) ^ 2 =
        (n : ℝ) * ((n : ℝ) * ∑ i : Fin n, (x i) ^ 2 - s ^ 2) := by
    have h1 :
        ∑ i : Fin n, ((n : ℝ) * x i - s) ^ 2 =
          ∑ i : Fin n, ((n : ℝ) ^ 2 * (x i) ^ 2 - 2 * (n : ℝ) * s * x i + s ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    change (n : ℝ) ^ 2 * (∑ i : Fin n, x i ^ 2) - 2 * (n : ℝ) * s * s + (n : ℝ) * s ^ 2 =
      (n : ℝ) * ((n : ℝ) * ∑ i : Fin n, x i ^ 2 - s ^ 2)
    ring
  rw [hexp] at hsq
  have hnonneg : 0 ≤ (n : ℝ) * ∑ i : Fin n, (x i) ^ 2 - s ^ 2 :=
    nonneg_of_mul_nonneg_right hsq hn_pos
  linarith

/-- Papers #01, `PC-II`..`PC-V`: Exact reduced-norm multiplicativity in any standard
quaternion algebra `(a, c)_R = QuaternionAlgebra R a 0 c` over any commutative ring `R`
(covering `B_2 = (-1,-1)_ℚ`, `B_3 = (-1,-3)_ℚ`, `B_5 = (-3,-5)_ℚ`, real-quadratic orders,
and finite-field reductions `F_p`). -/
theorem quaternion_norm_mul {R : Type*} [CommRing R] (a c : R)
    (x y : QuaternionAlgebra R a 0 c) :
    ((x * y) * star (x * y)).re = (x * star x).re * (y * star y).re := by
  simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
    QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star]
  ring

/-- Paper #15 (`PC-VIII`): Canonical Mathlib group order `|S_8| = 40,320`. -/
theorem deg8_card_S8 : Fintype.card (Equiv.Perm (Fin 8)) = 40320 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

/-- Paper #15 (`PC-VIII`): Canonical Mathlib group order `|A_8| = 20,160`. -/
theorem deg8_card_A8 : Fintype.card (alternatingGroup (Fin 8)) = 20160 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- Paper #15 (`PC-VIII`): Canonical Mathlib group order `|A_7| = 2,520` (Track 1 `f_29737`). -/
theorem deg7_card_A7 : Fintype.card (alternatingGroup (Fin 7)) = 2520 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

end MorpheusMathlib

end
