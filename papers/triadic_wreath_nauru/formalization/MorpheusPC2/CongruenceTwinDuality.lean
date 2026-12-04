module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic
public import MorpheusPC2.SpectralSNF
public import MorpheusPC2.FrickeVogtQuaternion
public import MorpheusPC2.NauruSpectral

/-!
# Morpheus Paper #08 (`PC-II`) — Pillar 4: Universal Twin Duality, All-Primes Strong Approximation, `B_5` Congruence Arithmetic & Truncated Tetrahedron `G_12` Spectrum

Establishes Tier F1 Mathlib4 proofs of Theorems 6.1 (`thm:noncongruence`, `NEG-M23`, `NEG-M24`)
and 6.2 (`thm:noborel`, `NEG-M18`) directly on Mathlib4's canonical `QuaternionAlgebra`,
`Matrix.SpecialLinearGroup`, `Matrix.det`, `SimpleGraph`, `Matrix.charpoly`, and `ZMod` types:
- Universal algebraic twin duality directly on `QuaternionAlgebra K (-3) 0 D_b`:
  `τ((j * t) * a) + τ(t * a) = 3` (`NEG-M24`, exchanging `(B_5, 5/2, ρ_6) ≅ (B_5, 1/2, ρ_12)`
  and fixing `(B_3, 3/2)` as self-twin).
- Universal finite-field `SL₂` cardinality theorem for EVERY finite field `F`:
  `Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) = Fintype.card F * ((Fintype.card F) ^ 2 - 1)`,
  yielding exact Strong Approximation bounds `|PSL₂(𝔽_p)| ≥ 60 > |S_3|` (`p ≥ 5`) and
  `|PSL₂(𝔽_p)| ≥ 168 > |S_4|` (`p ≥ 7`).
- `B_5 = (-3, -5)_ℚ` maximal-order `4 × 4` Gram determinants (`Matrix.det = 25 = 5^2`),
  exact `ZMod 5` residue/unit-norm counts (`|𝔓_5 / 5 𝒪_5| = 25`, `|(𝒪_5 / 5 𝒪_5)^1| = 150`,
  quotient `C_3`), and tower indices (`12 * 3 = 36` congruence vs. `9 * 4 = 36` non-congruence).
- Truncated Tetrahedron `G_12` (`truncTetGraph : SimpleGraph (Fin 12)`), exact quotient map
  `nauruGraph → truncTetGraph` via `g_2`, exact `12 × 12` characteristic polynomial
  `(X - 3)(X - 2)^3 X^2 (X + 1)^3 (X + 2)^3`, and exact degree-5 matrix minimal polynomial
  `A (A - 3I)(A + I)(A^2 - 4I) = 0` (`thm:noborel`, `NEG-M18`).

License: MIT.
-/

@[expose] public section

namespace MorpheusPC2.CongruenceTwinDuality

open Polynomial Matrix MorpheusPC2.SpectralSNF MorpheusPC2.FrickeVogtQuaternion MorpheusPC2.NauruSpectral
open scoped Quaternion

/-! ### 1. Universal Algebraic Twin Duality on `QuaternionAlgebra K (-3) 0 D_b` (`NEG-M24`) -/

/-- Theorem 6.1 (`thm:noncongruence`, `NEG-M24`): Universal algebraic twin duality
    `τ((j * t) * a) + τ(t * a) = 3` inside `QuaternionAlgebra K (-3) 0 D_b` for ANY field `K`
    (`2 ≠ 0, 3 ≠ 0`), exchanging `x ↔ 3 - x` (hence `(B_5, 5/2, ρ_6) ≅ (B_5, 1/2, ρ_12)`
    and fixing `(B_3, 3/2)` as self-twin). -/
theorem universal_twin_duality {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (Db α γ : K) (hDb : Db ≠ 0) (hden : α ^ 2 - Db * γ ^ 2 ≠ 0) :
    qTau ((fvJ Db * fvT Db α γ) * fvA Db) + qTau (fvT Db α γ * fvA Db) = 3 := by
  have h1_trd : qTrd (fvT Db α γ * fvA Db) = -3 * α := by
    simp [fvT, fvA, qTrd]; field_simp
  have h1_nrd : qNrd (fvT Db α γ * fvA Db) = 3 * (α ^ 2 - Db * γ ^ 2) := by
    simp [fvT, fvA, qNrd]; field_simp; ring
  have h2_trd : qTrd ((fvJ Db * fvT Db α γ) * fvA Db) = 3 * Db * γ := by
    simp [fvJ, fvT, fvA, qTrd]; field_simp
  have h2_nrd : qNrd ((fvJ Db * fvT Db α γ) * fvA Db) = -3 * Db * (α ^ 2 - Db * γ ^ 2) := by
    simp [fvJ, fvT, fvA, qNrd]; field_simp; ring
  rw [qTau, qTau, h1_trd, h1_nrd, h2_trd, h2_nrd]
  field_simp
  ring

/-! ### 2. Universal Finite-Field `SL₂(F)` Cardinality & Strong Approximation Bounds -/

/-- Explicit bijection `SL₂(F) ≃ (Fˣ × F) ⊕ (Fˣ × F × F)` partitioning by `a = 0` vs. `a ≠ 0`,
    holding for EVERY field `F` with decidable equality. -/
def sl2FinEquiv (F : Type*) [Field F] [DecidableEq F] :
    Matrix.SpecialLinearGroup (Fin 2) F ≃ (Fˣ × F) ⊕ (Fˣ × F × F) where
  toFun M :=
    let A := M.1
    if h : A 0 0 = 0 then
      have hb : A 0 1 ≠ 0 := by
        intro hb0
        have hdet : A.det = 1 := M.2
        rw [Matrix.det_fin_two, h, hb0] at hdet
        simp at hdet
      Sum.inl (Units.mk0 (A 0 1) hb, A 1 1)
    else
      Sum.inr (Units.mk0 (A 0 0) h, A 0 1, A 1 0)
  invFun s :=
    match s with
    | Sum.inl (b, d) =>
      ⟨!![(0 : F), (b : F); -((b : F)⁻¹), d], by
        rw [Matrix.det_fin_two]
        simp [b.ne_zero]⟩
    | Sum.inr (a, b, c) =>
      ⟨!![(a : F), b; c, (a : F)⁻¹ * (1 + b * c)], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        have ha : (a : F) ≠ 0 := a.ne_zero
        field_simp
        ring⟩
  left_inv M := by
    rcases M with ⟨A, hA⟩
    apply Subtype.ext
    by_cases h : A 0 0 = 0
    · simp only [h, ↓reduceDIte]
      have hdet : -(A 0 1 * A 1 0) = 1 := by
        rw [Matrix.det_fin_two, h, zero_mul, zero_sub] at hA
        exact hA
      have hb : A 0 1 ≠ 0 := by
        intro hb0; rw [hb0, zero_mul, neg_zero] at hdet; exact zero_ne_one hdet
      have hc : -((A 0 1)⁻¹) = A 1 0 := by
        field_simp
        linear_combination hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [h, hc]
    · simp only [h, ↓reduceDIte]
      have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        rw [Matrix.det_fin_two] at hA; exact hA
      have hd : (A 0 0)⁻¹ * (1 + A 0 1 * A 1 0) = A 1 1 := by
        field_simp
        linear_combination -hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [hd]
  right_inv s := by
    rcases s with ⟨b, d⟩ | ⟨a, b, c⟩
    · simp
    · simp [a.ne_zero]

/-- **Universal Finite-Field `|SL₂(F)| = q(q² - 1)` Theorem (`Tier F1`):**
    For EVERY finite field `F` of order `q = Fintype.card F`,
    `Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) = q * (q ^ 2 - 1)`. -/
theorem card_SL2_fin_field (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  have h1 : Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card ((Fˣ × F) ⊕ (Fˣ × F × F)) :=
    Fintype.card_congr (sl2FinEquiv F)
  rw [h1, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_units]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hq2 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  zify [hq1, hq2]
  ring

/-- Universal prime lower bounds on `|SL₂(𝔽_p)|` for `p ≥ 5` and `p ≥ 7`
    (finite-field target group orders used in Strong Approximation). -/
lemma card_SL2_zmod_prime_bounds (p : ℕ) [Fact (Nat.Prime p)] :
    (p ≥ 5 → Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 120) ∧
    (p ≥ 7 → Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 336) := by
  rw [card_SL2_fin_field (ZMod p), ZMod.card p]
  constructor
  · intro hp
    have hsq : p ^ 2 ≥ 25 := by nlinarith
    have hsub : p ^ 2 - 1 ≥ 24 := by omega
    nlinarith
  · intro hp
    have hsq : p ^ 2 ≥ 49 := by nlinarith
    have hsub : p ^ 2 - 1 ≥ 48 := by omega
    nlinarith

/-- Elementary Steinberg transvection `E₁₂ = !![1, 1; 0, 1]` in `SL₂(ZMod p)`. -/
def sl2E12 (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Elementary Steinberg transvection `E₂₁ = !![1, 0; 1, 1]` in `SL₂(ZMod p)`. -/
def sl2E21 (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

private def sl2U (p : ℕ) (x : ZMod p) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

private def sl2L (p : ℕ) (x : ZMod p) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

private lemma sl2E12_pow (p : ℕ) (n : ℕ) : (sl2E12 p) ^ n = sl2U p (n : ZMod p) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = (sl2U p (0 : ℕ)).1
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2U]
  | succ k ih =>
    rw [pow_succ, ih]
    apply Subtype.ext
    change (sl2U p (k : ZMod p)).1 * (sl2E12 p).1 = (sl2U p ((k + 1 : ℕ) : ZMod p)).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2U, sl2E12, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma sl2E21_pow (p : ℕ) (n : ℕ) : (sl2E21 p) ^ n = sl2L p (n : ZMod p) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = (sl2L p (0 : ℕ)).1
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2L]
  | succ k ih =>
    rw [pow_succ, ih]
    apply Subtype.ext
    change (sl2L p (k : ZMod p)).1 * (sl2E21 p).1 = (sl2L p ((k + 1 : ℕ) : ZMod p)).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2L, sl2E21, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Universal Steinberg Generation of `SL₂(𝔽_p)` (`Tier F1`):**
    For EVERY prime `p`, the two elementary transvections `E₁₂` and `E₂₁` generate the
    entire group `Matrix.SpecialLinearGroup (Fin 2) (ZMod p)`. -/
lemma sl2_eq_closure_elementary (p : ℕ) [Fact (Nat.Prime p)] :
    Subgroup.closure ({sl2E12 p, sl2E21 p} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ := by
  set H := Subgroup.closure ({sl2E12 p, sl2E21 p} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)))
  have hE12 : sl2E12 p ∈ H := Subgroup.subset_closure (by simp)
  have hE21 : sl2E21 p ∈ H := Subgroup.subset_closure (by simp)
  have hU : ∀ x : ZMod p, sl2U p x ∈ H := by
    intro x
    have hpow : (sl2E12 p) ^ x.val = sl2U p x := by
      rw [sl2E12_pow, ZMod.natCast_zmod_val]
    rw [← hpow]; exact Subgroup.pow_mem H hE12 x.val
  have hL : ∀ x : ZMod p, sl2L p x ∈ H := by
    intro x
    have hpow : (sl2E21 p) ^ x.val = sl2L p x := by
      rw [sl2E21_pow, ZMod.natCast_zmod_val]
    rw [← hpow]; exact Subgroup.pow_mem H hE21 x.val
  let sl2W : ∀ (u : ZMod p), u ≠ 0 → Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    fun u hu => ⟨!![0, u; -u⁻¹, 0], by rw [Matrix.det_fin_two]; simp [hu]⟩
  have hW : ∀ (u : ZMod p) (hu : u ≠ 0), sl2W u hu ∈ H := by
    intro u hu
    have heq : sl2U p u * sl2L p (-u⁻¹) * sl2U p u = sl2W u hu := by
      apply Subtype.ext
      change (sl2U p u).1 * (sl2L p (-u⁻¹)).1 * (sl2U p u).1 = (sl2W u hu).1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2U, sl2L, sl2W, Matrix.mul_apply, Fin.sum_univ_two,
          mul_inv_cancel₀ hu, inv_mul_cancel₀ hu]
    rw [← heq]
    exact Subgroup.mul_mem H (Subgroup.mul_mem H (hU u) (hL (-u⁻¹))) (hU u)
  let sl2D : ∀ (u : ZMod p), u ≠ 0 → Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
    fun u hu => ⟨!![u, 0; 0, u⁻¹], by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hu]⟩
  have hD : ∀ (u : ZMod p) (hu : u ≠ 0), sl2D u hu ∈ H := by
    intro u hu
    have h1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have heq : sl2W u hu * sl2W (-1) h1 = sl2D u hu := by
      apply Subtype.ext
      change (sl2W u hu).1 * (sl2W (-1) h1).1 = (sl2D u hu).1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2W, sl2D, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← heq]
    exact Subgroup.mul_mem H (hW u hu) (hW (-1) h1)
  rw [eq_top_iff]
  intro M _
  rcases M with ⟨A, hA⟩
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hA; exact hA
  by_cases ha : A 0 0 = 0
  · have hbc : -(A 0 1 * A 1 0) = 1 := by rw [ha, zero_mul, zero_sub] at hdet; exact hdet
    have hb : A 0 1 ≠ 0 := by
      intro hb0; rw [hb0, zero_mul, neg_zero] at hbc; exact zero_ne_one hbc
    have hc : -((A 0 1)⁻¹) = A 1 0 := by field_simp; linear_combination hbc
    have heq : sl2L p (A 1 1 * (A 0 1)⁻¹) * sl2W (A 0 1) hb = ⟨A, hA⟩ := by
      apply Subtype.ext
      change (sl2L p (A 1 1 * (A 0 1)⁻¹)).1 * (sl2W (A 0 1) hb).1 = A
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2L, sl2W, Matrix.mul_apply, Fin.sum_univ_two, ha, hc, inv_mul_cancel_right₀ hb]
    rw [← heq]
    exact Subgroup.mul_mem H (hL (A 1 1 * (A 0 1)⁻¹)) (hW (A 0 1) hb)
  · have hd : A 1 0 * (A 0 0)⁻¹ * A 0 1 + (A 0 0)⁻¹ = A 1 1 := by
      field_simp; linear_combination -hdet
    have heq : sl2L p (A 1 0 * (A 0 0)⁻¹) * sl2D (A 0 0) ha * sl2U p ((A 0 0)⁻¹ * A 0 1) = ⟨A, hA⟩ := by
      apply Subtype.ext
      change (sl2L p (A 1 0 * (A 0 0)⁻¹)).1 * (sl2D (A 0 0) ha).1 * (sl2U p ((A 0 0)⁻¹ * A 0 1)).1 = A
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sl2L, sl2D, sl2U, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel_right₀ ha,
          mul_inv_cancel_left₀ ha]
      · linear_combination hd
    rw [← heq]
    exact Subgroup.mul_mem H
      (Subgroup.mul_mem H (hL (A 1 0 * (A 0 0)⁻¹)) (hD (A 0 0) ha))
      (hU ((A 0 0)⁻¹ * A 0 1))

/-! ### 2B. Universal `ℤ_{(p)} → ZMod p` Localization Reduction Helper -/

/-- Canonical reduction `r ↦ (r.num : ZMod p) * (r.den : ZMod p)⁻¹` for `p`-integral rationals. -/
def ratToZMod (p : ℕ) (r : ℚ) : ZMod p :=
  (r.num : ZMod p) * ((r.den : ZMod p)⁻¹)

private lemma den_add_not_dvd {p : ℕ} (hp : Nat.Prime p) {r s : ℚ}
    (hr : ¬(p ∣ r.den)) (hs : ¬(p ∣ s.den)) : ¬(p ∣ (r + s).den) := by
  intro hd
  have h1 : (r + s).den ∣ r.den * s.den := Rat.add_den_dvd r s
  have h2 : p ∣ r.den * s.den := dvd_trans hd h1
  rcases hp.dvd_mul.mp h2 with h | h
  · exact hr h
  · exact hs h

private lemma den_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) {r s : ℚ}
    (hr : ¬(p ∣ r.den)) (hs : ¬(p ∣ s.den)) : ¬(p ∣ (r * s).den) := by
  intro hd
  have h1 : (r * s).den ∣ r.den * s.den := Rat.mul_den_dvd r s
  have h2 : p ∣ r.den * s.den := dvd_trans hd h1
  rcases hp.dvd_mul.mp h2 with h | h
  · exact hr h
  · exact hs h

private lemma zmod_den_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {r : ℚ} (hr : ¬(p ∣ r.den)) :
    (r.den : ZMod p) ≠ 0 := by
  intro h0
  exact hr ((ZMod.natCast_eq_zero_iff r.den p).mp h0)

lemma ratToZMod_add {p : ℕ} [Fact (Nat.Prime p)] {r s : ℚ}
    (hr : ¬(p ∣ r.den)) (hs : ¬(p ∣ s.den)) :
    ratToZMod p (r + s) = ratToZMod p r + ratToZMod p s := by
  have hp : Nat.Prime p := Fact.out
  have hrs : ¬(p ∣ (r + s).den) := den_add_not_dvd hp hr hs
  have hr0 : (r.den : ZMod p) ≠ 0 := zmod_den_ne_zero hr
  have hs0 : (s.den : ZMod p) ≠ 0 := zmod_den_ne_zero hs
  have hrs0 : ((r + s).den : ZMod p) ≠ 0 := zmod_den_ne_zero hrs
  have hq : ((r + s).num : ℚ) * (r.den : ℚ) * (s.den : ℚ) =
      ((r.num : ℚ) * (s.den : ℚ) + (s.num : ℚ) * (r.den : ℚ)) * ((r + s).den : ℚ) := by
    have h1 : ((r + s).num : ℚ) / ((r + s).den : ℚ) =
        (r.num : ℚ) / (r.den : ℚ) + (s.num : ℚ) / (s.den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hd1 : ((r + s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r + s).den_nz
    have hd2 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hd3 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    field_simp at h1
    linarith
  have hz : (r + s).num * (r.den : ℤ) * (s.den : ℤ) =
      (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ) := by
    exact_mod_cast hq
  have hzm : ((r + s).num : ZMod p) * (r.den : ZMod p) * (s.den : ZMod p) =
      ((r.num : ZMod p) * (s.den : ZMod p) + (s.num : ZMod p) * (r.den : ZMod p)) *
        ((r + s).den : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hz
    simpa using this
  unfold ratToZMod
  field_simp [hr0, hs0, hrs0]
  linear_combination hzm

lemma ratToZMod_mul {p : ℕ} [Fact (Nat.Prime p)] {r s : ℚ}
    (hr : ¬(p ∣ r.den)) (hs : ¬(p ∣ s.den)) :
    ratToZMod p (r * s) = ratToZMod p r * ratToZMod p s := by
  have hp : Nat.Prime p := Fact.out
  have hrs : ¬(p ∣ (r * s).den) := den_mul_not_dvd hp hr hs
  have hr0 : (r.den : ZMod p) ≠ 0 := zmod_den_ne_zero hr
  have hs0 : (s.den : ZMod p) ≠ 0 := zmod_den_ne_zero hs
  have hrs0 : ((r * s).den : ZMod p) ≠ 0 := zmod_den_ne_zero hrs
  have hq : ((r * s).num : ℚ) * (r.den : ℚ) * (s.den : ℚ) =
      (r.num : ℚ) * (s.num : ℚ) * ((r * s).den : ℚ) := by
    have h1 : ((r * s).num : ℚ) / ((r * s).den : ℚ) =
        ((r.num : ℚ) / (r.den : ℚ)) * ((s.num : ℚ) / (s.den : ℚ)) := by
      rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
    have hd1 : ((r * s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r * s).den_nz
    have hd2 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hd3 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    field_simp at h1
    linarith
  have hz : (r * s).num * (r.den : ℤ) * (s.den : ℤ) =
      r.num * s.num * ((r * s).den : ℤ) := by
    exact_mod_cast hq
  have hzm : ((r * s).num : ZMod p) * (r.den : ZMod p) * (s.den : ZMod p) =
      (r.num : ZMod p) * (s.num : ZMod p) * ((r * s).den : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hz
    simpa using this
  unfold ratToZMod
  field_simp [hr0, hs0, hrs0]
  linear_combination hzm

lemma not_dvd_den_of_mul {p : ℕ} {r : ℚ} {a b : ℤ}
    (hb : ¬(p ∣ b.natAbs)) (h : r * (b : ℚ) = (a : ℚ)) : ¬(p ∣ r.den) := by
  intro hd
  have h1 : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) := by
    have hnd : r * (r.den : ℚ) = (r.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den r]
      exact div_mul_cancel₀ (r.num : ℚ) (Nat.cast_ne_zero.mpr r.den_nz)
    linear_combination (r.den : ℚ) * h - (b : ℚ) * hnd
  have hz : r.num * b = a * (r.den : ℤ) := by exact_mod_cast h1
  have hdn : r.den ∣ r.num.natAbs * b.natAbs := by
    refine ⟨a.natAbs, ?_⟩
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, mul_comm] using this
  have hdb : r.den ∣ b.natAbs := r.reduced.symm.dvd_of_dvd_mul_left hdn
  exact hb (dvd_trans hd hdb)

lemma ratToZMod_eq_of_mul {p : ℕ} [Fact (Nat.Prime p)] {r : ℚ} {a b : ℤ}
    (hb : ¬(p ∣ b.natAbs)) (h : r * (b : ℚ) = (a : ℚ)) :
    ratToZMod p r = (a : ZMod p) * ((b : ZMod p)⁻¹) := by
  have hr : ¬(p ∣ r.den) := not_dvd_den_of_mul hb h
  have hr0 : (r.den : ZMod p) ≠ 0 := zmod_den_ne_zero hr
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have hzd : ((p : ℕ) : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0
    exact hb (Int.ofNat_dvd_left.mp hzd)
  have h1 : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) := by
    have hnd : r * (r.den : ℚ) = (r.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den r]
      exact div_mul_cancel₀ (r.num : ℚ) (Nat.cast_ne_zero.mpr r.den_nz)
    linear_combination (r.den : ℚ) * h - (b : ℚ) * hnd
  have hz : r.num * b = a * (r.den : ℤ) := by exact_mod_cast h1
  have hzm : (r.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (r.den : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hz
    simpa using this
  unfold ratToZMod
  field_simp [hr0, hb0]
  linear_combination hzm

lemma ratToZMod_eq_val_of_mul {p : ℕ} [Fact (Nat.Prime p)] {r : ℚ} {a b : ℤ} {c : ZMod p}
    (hb : ¬(p ∣ b.natAbs)) (h : r * (b : ℚ) = (a : ℚ)) (hc : c * (b : ZMod p) = (a : ZMod p)) :
    ratToZMod p r = c := by
  rw [ratToZMod_eq_of_mul hb h]
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have hzd : ((p : ℕ) : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0
    exact hb (Int.ofNat_dvd_left.mp hzd)
  rw [← hc, mul_inv_cancel_right₀ hb0]

/-! ### 3. Genuine `B_5 = (-3, -5)_ℚ` Maximal Orders (`Subring`), Actual `star`-Gram Matrices,
    Two-Sided Ramified Ideal `𝔓_5`, & `𝒪_5(5/2)[1/2]^1 ↠ SL₂(𝔽_3)` Surjection (`NEG-M23`) -/

/-- Explicit `ℤ`-basis `[1, a_5, t_{5/2}, a_5 t_{5/2}]` of the maximal order `𝒪_5(5/2) ⊂ B_5`. -/
def b5Basis52 : Fin 4 → ℍ[ℚ, -3, -5]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => fvA (-5)
  | ⟨2, _⟩ => fvT (-5) (5 / 3) (1 / 3)
  | ⟨3, _⟩ => fvA (-5) * fvT (-5) (5 / 3) (1 / 3)

/-- Explicit `ℤ`-basis `[1, a_5, t_{1/2}, a_5 t_{1/2}]` of the maximal order `𝒪_5(1/2) ⊂ B_5`. -/
def b5Basis12 : Fin 4 → ℍ[ℚ, -3, -5]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => fvA (-5)
  | ⟨2, _⟩ => fvT (-5) (1 / 3) (1 / 3)
  | ⟨3, _⟩ => fvA (-5) * fvT (-5) (1 / 3) (1 / 3)

/-- Actual reduced-trace Gram matrix `G_{r, c} = trd(e_r * star(e_c))` directly inside `B_5`. -/
def b5GramMatrix (basis : Fin 4 → ℍ[ℚ, -3, -5]) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun r c => qTrd (basis r * star (basis c))

/-- Integral linear combination `∑ i, v_i • e_i` directly inside `ℍ[ℚ, -3, -5]`. -/
def b5LinComb (basis : Fin 4 → ℍ[ℚ, -3, -5]) (v : Fin 4 → ℤ) : ℍ[ℚ, -3, -5] :=
  ∑ i : Fin 4, (v i : ℚ) • basis i

/-- Rational coordinate extraction in `b5Basis52`: exact left inverse of `b5LinComb b5Basis52`. -/
def b5Coord52 (q : ℍ[ℚ, -3, -5]) : Fin 4 → ℚ
  | ⟨0, _⟩ => q.re + q.imI - 5 * q.imJ - 5 * q.imK
  | ⟨1, _⟩ => 2 * q.imI - 10 * q.imK
  | ⟨2, _⟩ => -q.imJ + 3 * q.imK
  | ⟨3, _⟩ => -2 * q.imJ

/-- Rational coordinate extraction in `b5Basis12`: exact left inverse of `b5LinComb b5Basis12`. -/
def b5Coord12 (q : ℍ[ℚ, -3, -5]) : Fin 4 → ℚ
  | ⟨0, _⟩ => q.re + q.imI - q.imJ - q.imK
  | ⟨1, _⟩ => 2 * q.imI - 2 * q.imK
  | ⟨2, _⟩ => -q.imJ + 3 * q.imK
  | ⟨3, _⟩ => -2 * q.imJ

private lemma b5LinComb_basis52_eq (v : Fin 4 → ℤ) :
    b5LinComb b5Basis52 v =
      ⟨(v 0 : ℚ) - (v 1 : ℚ) / 2 - 5 * (v 3 : ℚ) / 2,
       (v 1 : ℚ) / 2 + 5 * (v 2 : ℚ) / 3 - 5 * (v 3 : ℚ) / 6,
       -(v 3 : ℚ) / 2,
       (v 2 : ℚ) / 3 - (v 3 : ℚ) / 6⟩ := by
  ext <;> simp [b5LinComb, b5Basis52, fvA, fvT, Fin.sum_univ_four] <;> ring

private lemma b5LinComb_basis12_eq (v : Fin 4 → ℤ) :
    b5LinComb b5Basis12 v =
      ⟨(v 0 : ℚ) - (v 1 : ℚ) / 2 - (v 3 : ℚ) / 2,
       (v 1 : ℚ) / 2 + (v 2 : ℚ) / 3 - (v 3 : ℚ) / 6,
       -(v 3 : ℚ) / 2,
       (v 2 : ℚ) / 3 - (v 3 : ℚ) / 6⟩ := by
  ext <;> simp [b5LinComb, b5Basis12, fvA, fvT, Fin.sum_univ_four] <;> ring

private lemma b5Coord52_linComb (v : Fin 4 → ℤ) (i : Fin 4) :
    b5Coord52 (b5LinComb b5Basis52 v) i = (v i : ℚ) := by
  rw [b5LinComb_basis52_eq]
  fin_cases i <;> simp [b5Coord52] <;> ring

private lemma b5Coord12_linComb (v : Fin 4 → ℤ) (i : Fin 4) :
    b5Coord12 (b5LinComb b5Basis12 v) i = (v i : ℚ) := by
  rw [b5LinComb_basis12_eq]
  fin_cases i <;> simp [b5Coord12] <;> ring

private lemma b5LinComb52_injective : Function.Injective (b5LinComb b5Basis52) := by
  intro v w h
  funext i
  have hi := congrArg (fun q => b5Coord52 q i) h
  rw [b5Coord52_linComb, b5Coord52_linComb] at hi
  exact_mod_cast hi

private lemma b5LinComb12_injective : Function.Injective (b5LinComb b5Basis12) := by
  intro v w h
  funext i
  have hi := congrArg (fun q => b5Coord12 q i) h
  rw [b5Coord12_linComb, b5Coord12_linComb] at hi
  exact_mod_cast hi

/-- Explicit multiplication of `b5LinComb b5Basis52` coordinates (proving `Subring` closure). -/
private def o5Mul52Coords (u v : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => u 0 * v 0 - u 1 * v 1 - 5 * u 2 * v 1 - 10 * u 2 * v 2 +
              10 * u 2 * v 3 - 10 * u 3 * v 3
  | ⟨1, _⟩ => u 0 * v 1 + u 1 * v 0 - u 1 * v 1 + 10 * u 2 * v 3 -
              5 * u 3 * v 1 - 10 * u 3 * v 2
  | ⟨2, _⟩ => u 0 * v 2 - u 1 * v 3 + u 2 * v 0 - u 2 * v 1 - 5 * u 2 * v 3 + u 3 * v 1
  | ⟨3, _⟩ => u 0 * v 3 + u 1 * v 2 - u 1 * v 3 - u 2 * v 1 + u 3 * v 0 - 5 * u 3 * v 3

private lemma b5LinComb52_mul (u v : Fin 4 → ℤ) :
    b5LinComb b5Basis52 u * b5LinComb b5Basis52 v = b5LinComb b5Basis52 (o5Mul52Coords u v) := by
  rw [b5LinComb_basis52_eq, b5LinComb_basis52_eq, b5LinComb_basis52_eq]
  ext <;> simp [o5Mul52Coords] <;> ring

/-- Explicit multiplication of `b5LinComb b5Basis12` coordinates (proving `Subring` closure). -/
private def o5Mul12Coords (u v : Fin 4 → ℤ) : Fin 4 → ℤ
  | ⟨0, _⟩ => u 0 * v 0 - u 1 * v 1 - u 2 * v 1 - 2 * u 2 * v 2 +
              2 * u 2 * v 3 - 2 * u 3 * v 3
  | ⟨1, _⟩ => u 0 * v 1 + u 1 * v 0 - u 1 * v 1 + 2 * u 2 * v 3 -
              u 3 * v 1 - 2 * u 3 * v 2
  | ⟨2, _⟩ => u 0 * v 2 - u 1 * v 3 + u 2 * v 0 - u 2 * v 1 - u 2 * v 3 + u 3 * v 1
  | ⟨3, _⟩ => u 0 * v 3 + u 1 * v 2 - u 1 * v 3 - u 2 * v 1 + u 3 * v 0 - u 3 * v 3

private lemma b5LinComb12_mul (u v : Fin 4 → ℤ) :
    b5LinComb b5Basis12 u * b5LinComb b5Basis12 v = b5LinComb b5Basis12 (o5Mul12Coords u v) := by
  rw [b5LinComb_basis12_eq, b5LinComb_basis12_eq, b5LinComb_basis12_eq]
  ext <;> simp [o5Mul12Coords] <;> ring

/-- Genuine Mathlib4 `Subring` maximal order `𝒪_5(5/2) ⊂ B_5 = ℍ[ℚ, -3, -5]`. -/
def O5Order52 : Subring (ℍ[ℚ, -3, -5]) where
  carrier := Set.range (b5LinComb b5Basis52)
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨o5Mul52Coords u v, (b5LinComb52_mul u v).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], by rw [b5LinComb_basis52_eq]; ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨fun i => u i + v i, ?_⟩
    rw [b5LinComb_basis52_eq, b5LinComb_basis52_eq, b5LinComb_basis52_eq]
    ext <;> simp <;> ring
  zero_mem' := ⟨fun _ => 0, by rw [b5LinComb_basis52_eq]; ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun i => -u i, ?_⟩
    rw [b5LinComb_basis52_eq, b5LinComb_basis52_eq]
    ext <;> simp <;> ring

/-- Genuine Mathlib4 `Subring` maximal order `𝒪_5(1/2) ⊂ B_5 = ℍ[ℚ, -3, -5]`. -/
def O5Order12 : Subring (ℍ[ℚ, -3, -5]) where
  carrier := Set.range (b5LinComb b5Basis12)
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨o5Mul12Coords u v, (b5LinComb12_mul u v).symm⟩
  one_mem' := ⟨![1, 0, 0, 0], by rw [b5LinComb_basis12_eq]; ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨fun i => u i + v i, ?_⟩
    rw [b5LinComb_basis12_eq, b5LinComb_basis12_eq, b5LinComb_basis12_eq]
    ext <;> simp <;> ring
  zero_mem' := ⟨fun _ => 0, by rw [b5LinComb_basis12_eq]; ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun i => -u i, ?_⟩
    rw [b5LinComb_basis12_eq, b5LinComb_basis12_eq]
    ext <;> simp <;> ring

/-- Exact reduced norm of an element of `O5Order52` in integer coordinates. -/
private def o5Nrd52Int (v : Fin 4 → ℤ) : ℤ :=
  v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2 - 5 * v 0 * v 3 + 5 * v 1 * v 2 +
    10 * v 2 ^ 2 - 10 * v 2 * v 3 + 10 * v 3 ^ 2

private lemma qNrd_b5LinComb52 (v : Fin 4 → ℤ) :
    qNrd (b5LinComb b5Basis52 v) = (o5Nrd52Int v : ℚ) := by
  rw [b5LinComb_basis52_eq]
  simp only [qNrd, o5Nrd52Int]
  push_cast; ring

/-- Exact reduced norm of an element of `O5Order12` in integer coordinates. -/
private def o5Nrd12Int (v : Fin 4 → ℤ) : ℤ :=
  v 0 ^ 2 - v 0 * v 1 + v 1 ^ 2 - v 0 * v 3 + v 1 * v 2 +
    2 * v 2 ^ 2 - 2 * v 2 * v 3 + 2 * v 3 ^ 2

private lemma qNrd_b5LinComb12 (v : Fin 4 → ℤ) :
    qNrd (b5LinComb b5Basis12 v) = (o5Nrd12Int v : ℚ) := by
  rw [b5LinComb_basis12_eq]
  simp only [qNrd, o5Nrd12Int]
  push_cast; ring

/-- Genuine Mathlib4 `Subring` `𝒪_5(5/2)_{(3)} ⊂ B_5` (all elements whose `b5Basis52` coordinates
    have denominators coprime to `3`, containing `𝒪_5(5/2)[1/2]`). -/
def O5Loc3Subring52 : Subring (ℍ[ℚ, -3, -5]) where
  carrier := {q | ∀ i : Fin 4, ¬(3 ∣ (b5Coord52 q i).den)}
  mul_mem' := by
    intro x y hx hy i
    have hmul : ∀ j : Fin 4, b5Coord52 (x * y) j =
        match j with
        | ⟨0, _⟩ => b5Coord52 x 0 * b5Coord52 y 0 - b5Coord52 x 1 * b5Coord52 y 1 -
            5 * b5Coord52 x 2 * b5Coord52 y 1 - 10 * b5Coord52 x 2 * b5Coord52 y 2 +
            10 * b5Coord52 x 2 * b5Coord52 y 3 - 10 * b5Coord52 x 3 * b5Coord52 y 3
        | ⟨1, _⟩ => b5Coord52 x 0 * b5Coord52 y 1 + b5Coord52 x 1 * b5Coord52 y 0 -
            b5Coord52 x 1 * b5Coord52 y 1 + 10 * b5Coord52 x 2 * b5Coord52 y 3 -
            5 * b5Coord52 x 3 * b5Coord52 y 1 - 10 * b5Coord52 x 3 * b5Coord52 y 2
        | ⟨2, _⟩ => b5Coord52 x 0 * b5Coord52 y 2 - b5Coord52 x 1 * b5Coord52 y 3 +
            b5Coord52 x 2 * b5Coord52 y 0 - b5Coord52 x 2 * b5Coord52 y 1 -
            5 * b5Coord52 x 2 * b5Coord52 y 3 + b5Coord52 x 3 * b5Coord52 y 1
        | ⟨3, _⟩ => b5Coord52 x 0 * b5Coord52 y 3 + b5Coord52 x 1 * b5Coord52 y 2 -
            b5Coord52 x 1 * b5Coord52 y 3 - b5Coord52 x 2 * b5Coord52 y 1 +
            b5Coord52 x 3 * b5Coord52 y 0 - 5 * b5Coord52 x 3 * b5Coord52 y 3 := by
      intro j; fin_cases j <;> simp [b5Coord52] <;> ring
    have hp3 : Nat.Prime 3 := by decide
    have hsub : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) → ¬(3 ∣ (a - b).den) := by
      intro a b ha hb
      rw [sub_eq_add_neg]
      exact den_add_not_dvd hp3 ha (by simpa using hb)
    have hmul' : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) → ¬(3 ∣ (a * b).den) :=
      den_mul_not_dvd hp3
    have hadd' : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) → ¬(3 ∣ (a + b).den) :=
      den_add_not_dvd hp3
    have h5 : ¬(3 ∣ (5 : ℚ).den) :=
      not_dvd_den_of_mul (a := 5) (b := 1) (by decide) (by norm_num)
    have h10 : ¬(3 ∣ (10 : ℚ).den) :=
      not_dvd_den_of_mul (a := 10) (b := 1) (by decide) (by norm_num)
    rw [hmul i]
    fin_cases i
    · exact hsub (hadd' (hsub (hsub (hsub (hmul' (hx 0) (hy 0)) (hmul' (hx 1) (hy 1)))
        (hmul' (hmul' h5 (hx 2)) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 2)))
        (hmul' (hmul' h10 (hx 2)) (hy 3))) (hmul' (hmul' h10 (hx 3)) (hy 3))
    · exact hsub (hsub (hadd' (hsub (hadd' (hmul' (hx 0) (hy 1)) (hmul' (hx 1) (hy 0)))
        (hmul' (hx 1) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 3)))
        (hmul' (hmul' h5 (hx 3)) (hy 1))) (hmul' (hmul' h10 (hx 3)) (hy 2))
    · exact hadd' (hsub (hsub (hadd' (hsub (hmul' (hx 0) (hy 2)) (hmul' (hx 1) (hy 3)))
        (hmul' (hx 2) (hy 0))) (hmul' (hx 2) (hy 1)))
        (hmul' (hmul' h5 (hx 2)) (hy 3))) (hmul' (hx 3) (hy 1))
    · exact hsub (hadd' (hsub (hsub (hadd' (hmul' (hx 0) (hy 3)) (hmul' (hx 1) (hy 2)))
        (hmul' (hx 1) (hy 3))) (hmul' (hx 2) (hy 1)))
        (hmul' (hx 3) (hy 0))) (hmul' (hmul' h5 (hx 3)) (hy 3))
  one_mem' := by
    intro i
    fin_cases i
    · exact not_dvd_den_of_mul (a := 1) (b := 1) (by decide) (by simp [b5Coord52])
    · exact not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52])
    · exact not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52])
    · exact not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52])
  add_mem' := by
    intro x y hx hy i
    have hadd_c : b5Coord52 (x + y) i = b5Coord52 x i + b5Coord52 y i := by
      fin_cases i <;> simp [b5Coord52] <;> ring
    rw [hadd_c]
    exact den_add_not_dvd (by decide) (hx i) (hy i)
  zero_mem' := by
    intro i
    fin_cases i <;> exact not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52])
  neg_mem' := by
    intro x hx i
    have hneg_c : b5Coord52 (-x) i = -b5Coord52 x i := by
      fin_cases i <;> simp [b5Coord52] <;> ring
    rw [hneg_c]; simpa using hx i

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Genuine Mathlib4 `RingHom` reduction `𝒪_5(5/2)_{(3)} →+* M₂(ZMod 3)` mapping `𝒪_5(5/2)[1/2]`
    modulo `3` onto `M₂(𝔽_3)`. -/
def o5Mod3RingHom : O5Loc3Subring52 →+* Matrix (Fin 2) (Fin 2) (ZMod 3) where
  toFun x :=
    let c0 := ratToZMod 3 (b5Coord52 x.1 0)
    let c1 := ratToZMod 3 (b5Coord52 x.1 1)
    let c2 := ratToZMod 3 (b5Coord52 x.1 2)
    let c3 := ratToZMod 3 (b5Coord52 x.1 3)
    !![c0 + 2 * c3, c1 + c2; 2 * c1 + 2 * c2 + c3, c0 + 2 * c1 + 2 * c3]
  map_one' := by
    have hc0 : ratToZMod 3 (b5Coord52 1 0) = 1 :=
      ratToZMod_eq_val_of_mul (a := 1) (b := 1) (by decide) (by simp [b5Coord52]) (by decide)
    have hc1 : ratToZMod 3 (b5Coord52 1 1) = 0 :=
      ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52]) (by decide)
    have hc2 : ratToZMod 3 (b5Coord52 1 2) = 0 :=
      ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52]) (by decide)
    have hc3 : ratToZMod 3 (b5Coord52 1 3) = 0 :=
      ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52]) (by decide)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc0, hc1, hc2, hc3]
  map_mul' x y := by
    have hx := x.2
    have hy := y.2
    have hp3 : Nat.Prime 3 := by decide
    have hsub : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) → ¬(3 ∣ (a - b).den) := by
      intro a b ha hb; rw [sub_eq_add_neg]; exact den_add_not_dvd hp3 ha (by simpa using hb)
    have hmul' : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) → ¬(3 ∣ (a * b).den) :=
      den_mul_not_dvd hp3
    have hadd' : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) → ¬(3 ∣ (a + b).den) :=
      den_add_not_dvd hp3
    have h5 : ¬(3 ∣ (5 : ℚ).den) :=
      not_dvd_den_of_mul (a := 5) (b := 1) (by decide) (by norm_num)
    have h10 : ¬(3 ∣ (10 : ℚ).den) :=
      not_dvd_den_of_mul (a := 10) (b := 1) (by decide) (by norm_num)
    have hr_sub : ∀ {a b : ℚ}, ¬(3 ∣ a.den) → ¬(3 ∣ b.den) →
        ratToZMod 3 (a - b) = ratToZMod 3 a - ratToZMod 3 b := by
      intro a b ha hb
      have hneg : ratToZMod 3 (-b) = -ratToZMod 3 b := by
        unfold ratToZMod; simp
      rw [sub_eq_add_neg, ratToZMod_add ha (by simpa using hb), hneg, sub_eq_add_neg]
    have h5z : ratToZMod 3 5 = 2 :=
      ratToZMod_eq_val_of_mul (a := 5) (b := 1) (by decide) (by norm_num) (by decide)
    have h10z : ratToZMod 3 10 = 1 :=
      ratToZMod_eq_val_of_mul (a := 10) (b := 1) (by decide) (by norm_num) (by decide)
    set a0 := ratToZMod 3 (b5Coord52 x.1 0)
    set a1 := ratToZMod 3 (b5Coord52 x.1 1)
    set a2 := ratToZMod 3 (b5Coord52 x.1 2)
    set a3 := ratToZMod 3 (b5Coord52 x.1 3)
    set b0 := ratToZMod 3 (b5Coord52 y.1 0)
    set b1 := ratToZMod 3 (b5Coord52 y.1 1)
    set b2 := ratToZMod 3 (b5Coord52 y.1 2)
    set b3 := ratToZMod 3 (b5Coord52 y.1 3)
    have hc0 : ratToZMod 3 (b5Coord52 (x.1 * y.1) 0) =
        a0 * b0 - a1 * b1 - 2 * a2 * b1 - a2 * b2 + a2 * b3 - a3 * b3 := by
      have heq : b5Coord52 (x.1 * y.1) 0 =
          b5Coord52 x.1 0 * b5Coord52 y.1 0 - b5Coord52 x.1 1 * b5Coord52 y.1 1 -
          5 * b5Coord52 x.1 2 * b5Coord52 y.1 1 - 10 * b5Coord52 x.1 2 * b5Coord52 y.1 2 +
          10 * b5Coord52 x.1 2 * b5Coord52 y.1 3 - 10 * b5Coord52 x.1 3 * b5Coord52 y.1 3 := by
        simp [b5Coord52]; ring
      rw [heq,
        hr_sub (hadd' (hsub (hsub (hsub (hmul' (hx 0) (hy 0)) (hmul' (hx 1) (hy 1)))
          (hmul' (hmul' h5 (hx 2)) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 2)))
          (hmul' (hmul' h10 (hx 2)) (hy 3))) (hmul' (hmul' h10 (hx 3)) (hy 3)),
        ratToZMod_add (hsub (hsub (hsub (hmul' (hx 0) (hy 0)) (hmul' (hx 1) (hy 1)))
          (hmul' (hmul' h5 (hx 2)) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 2)))
          (hmul' (hmul' h10 (hx 2)) (hy 3)),
        hr_sub (hsub (hsub (hmul' (hx 0) (hy 0)) (hmul' (hx 1) (hy 1)))
          (hmul' (hmul' h5 (hx 2)) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 2)),
        hr_sub (hsub (hmul' (hx 0) (hy 0)) (hmul' (hx 1) (hy 1)))
          (hmul' (hmul' h5 (hx 2)) (hy 1)),
        hr_sub (hmul' (hx 0) (hy 0)) (hmul' (hx 1) (hy 1)),
        ratToZMod_mul (hx 0) (hy 0), ratToZMod_mul (hx 1) (hy 1),
        ratToZMod_mul (hmul' h5 (hx 2)) (hy 1), ratToZMod_mul h5 (hx 2),
        ratToZMod_mul (hmul' h10 (hx 2)) (hy 2), ratToZMod_mul (hmul' h10 (hx 2)) (hy 3),
        ratToZMod_mul h10 (hx 2), ratToZMod_mul (hmul' h10 (hx 3)) (hy 3),
        ratToZMod_mul h10 (hx 3), h5z, h10z]
      ring
    have hc1 : ratToZMod 3 (b5Coord52 (x.1 * y.1) 1) =
        a0 * b1 + a1 * b0 - a1 * b1 + a2 * b3 - 2 * a3 * b1 - a3 * b2 := by
      have heq : b5Coord52 (x.1 * y.1) 1 =
          b5Coord52 x.1 0 * b5Coord52 y.1 1 + b5Coord52 x.1 1 * b5Coord52 y.1 0 -
          b5Coord52 x.1 1 * b5Coord52 y.1 1 + 10 * b5Coord52 x.1 2 * b5Coord52 y.1 3 -
          5 * b5Coord52 x.1 3 * b5Coord52 y.1 1 - 10 * b5Coord52 x.1 3 * b5Coord52 y.1 2 := by
        simp [b5Coord52]; ring
      rw [heq,
        hr_sub (hsub (hadd' (hsub (hadd' (hmul' (hx 0) (hy 1)) (hmul' (hx 1) (hy 0)))
          (hmul' (hx 1) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 3)))
          (hmul' (hmul' h5 (hx 3)) (hy 1))) (hmul' (hmul' h10 (hx 3)) (hy 2)),
        hr_sub (hadd' (hsub (hadd' (hmul' (hx 0) (hy 1)) (hmul' (hx 1) (hy 0)))
          (hmul' (hx 1) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 3)))
          (hmul' (hmul' h5 (hx 3)) (hy 1)),
        ratToZMod_add (hsub (hadd' (hmul' (hx 0) (hy 1)) (hmul' (hx 1) (hy 0)))
          (hmul' (hx 1) (hy 1))) (hmul' (hmul' h10 (hx 2)) (hy 3)),
        hr_sub (hadd' (hmul' (hx 0) (hy 1)) (hmul' (hx 1) (hy 0))) (hmul' (hx 1) (hy 1)),
        ratToZMod_add (hmul' (hx 0) (hy 1)) (hmul' (hx 1) (hy 0)),
        ratToZMod_mul (hx 0) (hy 1), ratToZMod_mul (hx 1) (hy 0), ratToZMod_mul (hx 1) (hy 1),
        ratToZMod_mul (hmul' h10 (hx 2)) (hy 3), ratToZMod_mul h10 (hx 2),
        ratToZMod_mul (hmul' h5 (hx 3)) (hy 1), ratToZMod_mul h5 (hx 3),
        ratToZMod_mul (hmul' h10 (hx 3)) (hy 2), ratToZMod_mul h10 (hx 3), h5z, h10z]
      ring
    have hc2 : ratToZMod 3 (b5Coord52 (x.1 * y.1) 2) =
        a0 * b2 - a1 * b3 + a2 * b0 - a2 * b1 - 2 * a2 * b3 + a3 * b1 := by
      have heq : b5Coord52 (x.1 * y.1) 2 =
          b5Coord52 x.1 0 * b5Coord52 y.1 2 - b5Coord52 x.1 1 * b5Coord52 y.1 3 +
          b5Coord52 x.1 2 * b5Coord52 y.1 0 - b5Coord52 x.1 2 * b5Coord52 y.1 1 -
          5 * b5Coord52 x.1 2 * b5Coord52 y.1 3 + b5Coord52 x.1 3 * b5Coord52 y.1 1 := by
        simp [b5Coord52]; ring
      rw [heq,
        ratToZMod_add (hsub (hsub (hadd' (hsub (hmul' (hx 0) (hy 2)) (hmul' (hx 1) (hy 3)))
          (hmul' (hx 2) (hy 0))) (hmul' (hx 2) (hy 1)))
          (hmul' (hmul' h5 (hx 2)) (hy 3))) (hmul' (hx 3) (hy 1)),
        hr_sub (hsub (hadd' (hsub (hmul' (hx 0) (hy 2)) (hmul' (hx 1) (hy 3)))
          (hmul' (hx 2) (hy 0))) (hmul' (hx 2) (hy 1))) (hmul' (hmul' h5 (hx 2)) (hy 3)),
        hr_sub (hadd' (hsub (hmul' (hx 0) (hy 2)) (hmul' (hx 1) (hy 3)))
          (hmul' (hx 2) (hy 0))) (hmul' (hx 2) (hy 1)),
        ratToZMod_add (hsub (hmul' (hx 0) (hy 2)) (hmul' (hx 1) (hy 3))) (hmul' (hx 2) (hy 0)),
        hr_sub (hmul' (hx 0) (hy 2)) (hmul' (hx 1) (hy 3)),
        ratToZMod_mul (hx 0) (hy 2), ratToZMod_mul (hx 1) (hy 3), ratToZMod_mul (hx 2) (hy 0),
        ratToZMod_mul (hx 2) (hy 1), ratToZMod_mul (hmul' h5 (hx 2)) (hy 3),
        ratToZMod_mul h5 (hx 2), ratToZMod_mul (hx 3) (hy 1), h5z]
    have hc3 : ratToZMod 3 (b5Coord52 (x.1 * y.1) 3) =
        a0 * b3 + a1 * b2 - a1 * b3 - a2 * b1 + a3 * b0 - 2 * a3 * b3 := by
      have heq : b5Coord52 (x.1 * y.1) 3 =
          b5Coord52 x.1 0 * b5Coord52 y.1 3 + b5Coord52 x.1 1 * b5Coord52 y.1 2 -
          b5Coord52 x.1 1 * b5Coord52 y.1 3 - b5Coord52 x.1 2 * b5Coord52 y.1 1 +
          b5Coord52 x.1 3 * b5Coord52 y.1 0 - 5 * b5Coord52 x.1 3 * b5Coord52 y.1 3 := by
        simp [b5Coord52]; ring
      rw [heq,
        hr_sub (hadd' (hsub (hsub (hadd' (hmul' (hx 0) (hy 3)) (hmul' (hx 1) (hy 2)))
          (hmul' (hx 1) (hy 3))) (hmul' (hx 2) (hy 1))) (hmul' (hx 3) (hy 0)))
          (hmul' (hmul' h5 (hx 3)) (hy 3)),
        ratToZMod_add (hsub (hsub (hadd' (hmul' (hx 0) (hy 3)) (hmul' (hx 1) (hy 2)))
          (hmul' (hx 1) (hy 3))) (hmul' (hx 2) (hy 1))) (hmul' (hx 3) (hy 0)),
        hr_sub (hsub (hadd' (hmul' (hx 0) (hy 3)) (hmul' (hx 1) (hy 2)))
          (hmul' (hx 1) (hy 3))) (hmul' (hx 2) (hy 1)),
        hr_sub (hadd' (hmul' (hx 0) (hy 3)) (hmul' (hx 1) (hy 2))) (hmul' (hx 1) (hy 3)),
        ratToZMod_add (hmul' (hx 0) (hy 3)) (hmul' (hx 1) (hy 2)),
        ratToZMod_mul (hx 0) (hy 3), ratToZMod_mul (hx 1) (hy 2), ratToZMod_mul (hx 1) (hy 3),
        ratToZMod_mul (hx 2) (hy 1), ratToZMod_mul (hx 3) (hy 0),
        ratToZMod_mul (hmul' h5 (hx 3)) (hy 3), ratToZMod_mul h5 (hx 3), h5z]
    have h3 : (3 : ZMod 3) = 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hc0, hc1, hc2, hc3, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(a1 * b1 + a1 * b3 + 2 * a2 * b1 + a2 * b2 + 3 * a3 * b3)) * h3
    · linear_combination (-(a1 * b1 + a1 * b3 + a2 * b1 + a2 * b3 + a3 * b1 + a3 * b2)) * h3
    · linear_combination (-(2 * a1 * b1 + a1 * b2 + 3 * a1 * b3 + a2 * b1 + 2 * a2 * b3 +
        2 * a3 * b1 + 2 * a3 * b2 + 2 * a3 * b3)) * h3
    · linear_combination (-(3 * a1 * b1 + 2 * a1 * b3 + 2 * a2 * b1 + a2 * b2 - a2 * b3 +
        3 * a3 * b1 + a3 * b2 + 3 * a3 * b3)) * h3
  map_zero' := by
    have hc : ∀ k : Fin 4, ratToZMod 3 (b5Coord52 0 k) = 0 := by
      intro k
      fin_cases k <;>
        exact ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [b5Coord52]) (by decide)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc]
  map_add' x y := by
    have hc : ∀ k : Fin 4, ratToZMod 3 (b5Coord52 (x.1 + y.1) k) =
        ratToZMod 3 (b5Coord52 x.1 k) + ratToZMod 3 (b5Coord52 y.1 k) := by
      intro k
      have heq : b5Coord52 (x.1 + y.1) k = b5Coord52 x.1 k + b5Coord52 y.1 k := by
        fin_cases k <;> simp [b5Coord52] <;> ring
      rw [heq]
      exact ratToZMod_add (x.2 k) (y.2 k)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hc 0, hc 1, hc 2, hc 3] <;> ring

/-- **Theorem 6.1(b) Mod-3 Reduction Surjectivity & Prime `|SL₂(𝔽_p)|` Bounds:**
    (1) Universal finite-field lower bounds `|SL₂(𝔽_p)| ≥ 120` (`p ≥ 5`) and `≥ 336` (`p ≥ 7`),
    (2) Universal Steinberg generation `Subgroup.closure {E₁₂, E₂₁} = ⊤` for every prime `p`,
    (3) Exact basis expansion `q = ∑ i, b5Coord52 q i • b5Basis52 i`, and
    (4) Explicit `RingHom` reduction on the exact localized order
        `R := Subring.closure (Set.range b5Basis52 ∪ {(1 / 2 : ℚ) • 1}) = 𝒪_5(5/2)[1/2]`
        agreeing pointwise on EVERY `x : R` with mod-3 coordinate reduction `ratToZMod 3 (b5Coord52 x.1 k)`
        into `M₂(ZMod 3)`, sending the two norm-1 `B_5(5/2)` amalgam elements `a_5 = fvA (-5)` and
        `g₂ = (-1/10) • (t_{5/2} * a_5 * t_{5/2})` (`qNrd = 1`) surjectively onto `SL₂(ZMod 3)` (`= ⊤`). -/
theorem sl2_zmod_prime_bounds_and_mod3_surjection (p : ℕ) [Fact (Nat.Prime p)] :
    (p ≥ 5 → Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 120) ∧
    (p ≥ 7 → Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 336) ∧
    Subgroup.closure ({sl2E12 p, sl2E21 p} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ ∧
    (∀ q : ℍ[ℚ, -3, -5], q = ∑ i : Fin 4, b5Coord52 q i • b5Basis52 i) ∧
    let R : Subring (ℍ[ℚ, -3, -5]) :=
      Subring.closure (Set.range b5Basis52 ∪ {(1 / 2 : ℚ) • (1 : ℍ[ℚ, -3, -5])})
    ∃ φ : R →+* Matrix (Fin 2) (Fin 2) (ZMod 3),
      (∀ x : R,
        (∀ i : Fin 4, ¬(3 ∣ (b5Coord52 x.1 i).den)) ∧
        let c0 := ratToZMod 3 (b5Coord52 x.1 0)
        let c1 := ratToZMod 3 (b5Coord52 x.1 1)
        let c2 := ratToZMod 3 (b5Coord52 x.1 2)
        let c3 := ratToZMod 3 (b5Coord52 x.1 3)
        φ x = !![c0 + 2 * c3, c1 + c2; 2 * c1 + 2 * c2 + c3, c0 + 2 * c1 + 2 * c3]) ∧
      ∃ (g₁ g₂ : R) (hg₁ : (φ g₁).det = 1) (hg₂ : (φ g₂).det = 1),
        g₁.1 = fvA (-5) ∧
        g₂.1 = (-(1 / 10 : ℚ)) • (fvT (-5) (5 / 3) (1 / 3) * fvA (-5) * fvT (-5) (5 / 3) (1 / 3)) ∧
        qNrd g₁.1 = 1 ∧ qNrd g₂.1 = 1 ∧
        Subgroup.closure ({⟨φ g₁, hg₁⟩, ⟨φ g₂, hg₂⟩} :
          Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤ := by
  refine ⟨(card_SL2_zmod_prime_bounds p).1, (card_SL2_zmod_prime_bounds p).2,
    sl2_eq_closure_elementary p, ?_, ?_⟩
  · intro q
    ext <;> simp [b5Coord52, b5Basis52, fvA, fvT, Fin.sum_univ_four] <;> ring
  · dsimp only
    let R : Subring (ℍ[ℚ, -3, -5]) :=
      Subring.closure (Set.range b5Basis52 ∪ {(1 / 2 : ℚ) • (1 : ℍ[ℚ, -3, -5])})
    have hle : R ≤ O5Loc3Subring52 := by
      rw [Subring.closure_le]
      rintro q (⟨i, rfl⟩ | hq)
      · intro j
        refine not_dvd_den_of_mul (a := if i = j then 1 else 0) (b := 1) (by decide) ?_
        fin_cases i <;> fin_cases j <;> simp [b5Coord52, b5Basis52, fvA, fvT] <;> norm_num
      · simp only [Set.mem_singleton_iff] at hq
        subst hq
        intro j
        refine not_dvd_den_of_mul (a := if j = 0 then 1 else 0) (b := 2) (by decide) ?_
        fin_cases j <;> simp [b5Coord52]
    let φ : R →+* Matrix (Fin 2) (Fin 2) (ZMod 3) :=
      o5Mod3RingHom.comp (Subring.inclusion hle)
    refine ⟨φ, fun x => ⟨hle x.2, rfl⟩, ?_⟩
    let a5q : ℍ[ℚ, -3, -5] := fvA (-5)
    let tatq : ℍ[ℚ, -3, -5] :=
      (-(1 / 10 : ℚ)) • (fvT (-5) (5 / 3) (1 / 3) * fvA (-5) * fvT (-5) (5 / 3) (1 / 3))
    have hb_mem : ∀ i : Fin 4, b5Basis52 i ∈ R := fun i =>
      Subring.subset_closure (Or.inl ⟨i, rfl⟩)
    have hhalf_mem : (1 / 2 : ℚ) • (1 : ℍ[ℚ, -3, -5]) ∈ R :=
      Subring.subset_closure (Or.inr rfl)
    have ha5_mem : a5q ∈ R := hb_mem 1
    have htat_eq : tatq =
        -(b5Basis52 0) - b5Basis52 1 + ((1 / 2 : ℚ) • (1 : ℍ[ℚ, -3, -5])) * b5Basis52 2 := by
      ext <;> simp [tatq, b5Basis52, fvA, fvT] <;> norm_num
    have htat_mem : tatq ∈ R := by
      rw [htat_eq]
      exact R.add_mem (R.sub_mem (R.neg_mem (hb_mem 0)) (hb_mem 1))
        (R.mul_mem hhalf_mem (hb_mem 2))
    let g₁ : R := ⟨a5q, ha5_mem⟩
    let g₂ : R := ⟨tatq, htat_mem⟩
    have hM1 : φ g₁ = !![(0 : ZMod 3), 1; 2, 2] := by
      have c0 : ratToZMod 3 (b5Coord52 a5q 0) = 0 :=
        ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [a5q, b5Coord52, fvA]) (by decide)
      have c1 : ratToZMod 3 (b5Coord52 a5q 1) = 1 :=
        ratToZMod_eq_val_of_mul (a := 1) (b := 1) (by decide) (by simp [a5q, b5Coord52, fvA]) (by decide)
      have c2 : ratToZMod 3 (b5Coord52 a5q 2) = 0 :=
        ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [a5q, b5Coord52, fvA]) (by decide)
      have c3 : ratToZMod 3 (b5Coord52 a5q 3) = 0 :=
        ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by simp [a5q, b5Coord52, fvA]) (by decide)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [φ, o5Mod3RingHom, g₁, c0, c1, c2, c3]
    have hM2 : φ g₂ = !![(2 : ZMod 3), 1; 2, 0] := by
      have c0 : ratToZMod 3 (b5Coord52 tatq 0) = 2 :=
        ratToZMod_eq_val_of_mul (a := -2) (b := 2) (by decide)
          (by simp [tatq, b5Coord52, fvA, fvT]; norm_num) (by decide)
      have c1 : ratToZMod 3 (b5Coord52 tatq 1) = 2 :=
        ratToZMod_eq_val_of_mul (a := -2) (b := 2) (by decide)
          (by simp [tatq, b5Coord52, fvA, fvT]; norm_num) (by decide)
      have c2 : ratToZMod 3 (b5Coord52 tatq 2) = 2 :=
        ratToZMod_eq_val_of_mul (a := 1) (b := 2) (by decide)
          (by simp [tatq, b5Coord52, fvA, fvT]; norm_num) (by decide)
      have c3 : ratToZMod 3 (b5Coord52 tatq 3) = 0 :=
        ratToZMod_eq_val_of_mul (a := 0) (b := 2) (by decide)
          (by simp [tatq, b5Coord52, fvA, fvT]; norm_num) (by decide)
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [φ, o5Mod3RingHom, g₂, c0, c1, c2, c3] <;> decide
    have hd1 : (φ g₁).det = 1 := by rw [hM1, Matrix.det_fin_two]; decide
    have hd2 : (φ g₂).det = 1 := by rw [hM2, Matrix.det_fin_two]; decide
    refine ⟨g₁, g₂, hd1, hd2, rfl, rfl, ?_, ?_, ?_⟩
    · simp [g₁, a5q, fvA, qNrd]; norm_num
    · simp [g₂, tatq, fvA, fvT, qNrd]; norm_num
    · set M1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨φ g₁, hd1⟩
      set M2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨φ g₂, hd2⟩
      set K := Subgroup.closure ({M1, M2} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
      have h1 : M1 ∈ K := Subgroup.subset_closure (by simp)
      have h2 : M2 ∈ K := Subgroup.subset_closure (by simp)
      have hE12_eq : M1 * M2 * M1 * M1 = sl2E12 3 := by
        apply Subtype.ext
        change φ g₁ * φ g₂ * φ g₁ * φ g₁ = (sl2E12 3).1
        rw [hM1, hM2]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [sl2E12, Matrix.mul_apply, Fin.sum_univ_two]; decide)
      have hE21_eq : M1 * M1 * M2 * M2 * M1 = sl2E21 3 := by
        apply Subtype.ext
        change φ g₁ * φ g₁ * φ g₂ * φ g₂ * φ g₁ = (sl2E21 3).1
        rw [hM1, hM2]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp [sl2E21, Matrix.mul_apply, Fin.sum_univ_two]; decide)
      have hE12 : sl2E12 3 ∈ K := by
        rw [← hE12_eq]
        exact Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.mul_mem K h1 h2) h1) h1
      have hE21 : sl2E21 3 ∈ K := by
        rw [← hE21_eq]
        exact Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.mul_mem K h1 h1) h2) h2) h1
      rw [eq_top_iff, ← sl2_eq_closure_elementary 3, Subgroup.closure_le]
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl
      · exact hE12
      · exact hE21

private lemma zmod5_p5_iff_52 (a b _c _d : ZMod 5) :
    (a ^ 2 - a * b + b ^ 2 = 0) ↔ (a = 0 ∧ b = 0) := by
  revert a b; decide

private lemma zmod5_p5_iff_12 (a b c d : ZMod 5) :
    (a ^ 2 - a * b + b ^ 2 - a * d + b * c + 2 * c ^ 2 - 2 * c * d + 2 * d ^ 2 = 0) ↔
    ((-a + b + 2 * c + 2 * d = 0) ∧ (b + 4 * c - 2 * d = 0) ∧
     (-a - b - c + d = 0) ∧ (-2 * a + b + d = 0)) := by
  revert a b c d; decide

private lemma zmod5_p5_right_iff_12 (a b c d : ZMod 5) :
    (a ^ 2 - a * b + b ^ 2 - a * d + b * c + 2 * c ^ 2 - 2 * c * d + 2 * d ^ 2 = 0) ↔
    ((-a - 2 * c + 4 * d = 0) ∧ (-b - 4 * c + 2 * d = 0) ∧
     (-a + 2 * b + c = 0) ∧ (-2 * a + b + d = 0)) := by
  revert a b c d; decide

private lemma int_five_dvd_iff_zmod5 (z : ℤ) : (5 : ℤ) ∣ z ↔ (z : ZMod 5) = 0 := by
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).symm

private lemma card_fin5_4_eq (P : (Fin 4 → Fin 5) → Prop) [DecidablePred P] :
    Fintype.card {v : Fin 4 → Fin 5 // P v} =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        if P ![a, b, c, d] then (1 : ℕ) else 0 := by
  let e : (Fin 4 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h1 : Fintype.card {v : Fin 4 → Fin 5 // P v} =
      Fintype.card {t : Fin 5 × Fin 5 × Fin 5 × Fin 5 // P ![t.1, t.2.1, t.2.2.1, t.2.2.2]} := by
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ =>
          ⟨e v, by
            have hveq : ![v 0, v 1, v 2, v 3] = v := e.left_inv v
            change P ![v 0, v 1, v 2, v 3]
            rwa [hveq]⟩
        invFun := fun ⟨t, ht⟩ => ⟨e.symm t, ht⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (e.left_inv v)
        right_inv := fun ⟨t, _⟩ => Subtype.ext (e.right_inv t) }
  rw [h1, Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]

private lemma o5_p5_52_iff : ∀ x ∈ O5Order52, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) ↔
    ((∃ y ∈ O5Order52, x = fvJ (-5) * y) ∧ (∃ y ∈ O5Order52, x = y * fvJ (-5))) := by
  rintro _ ⟨v, rfl⟩
  have hn : (∃ k : ℤ, qNrd (b5LinComb b5Basis52 v) = 5 * (k : ℚ)) ↔ (5 : ℤ) ∣ o5Nrd52Int v := by
    rw [qNrd_b5LinComb52]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
  have hn_iff : (5 : ℤ) ∣ o5Nrd52Int v ↔ ((5 : ℤ) ∣ v 0 ∧ (5 : ℤ) ∣ v 1) := by
    have hcast : ((o5Nrd52Int v : ℤ) : ZMod 5) =
        (v 0 : ZMod 5) ^ 2 - (v 0 : ZMod 5) * (v 1 : ZMod 5) + (v 1 : ZMod 5) ^ 2 := by
      simp only [o5Nrd52Int]; push_cast
      have h5z : (5 : ZMod 5) = 0 := by decide
      have h10z : (10 : ZMod 5) = 0 := by decide
      rw [h5z, h10z]; ring
    rw [int_five_dvd_iff_zmod5, int_five_dvd_iff_zmod5, int_five_dvd_iff_zmod5, hcast]
    exact zmod5_p5_iff_52 (v 0) (v 1) (v 2) (v 3)
  rw [hn, hn_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    constructor
    · refine ⟨b5LinComb b5Basis52 (fun i => match i with
        | ⟨0, _⟩ => 5 * a - 5 * b - 2 * v 2 - 2 * v 3
        | ⟨1, _⟩ => -5 * b - 4 * v 2 + 2 * v 3
        | ⟨2, _⟩ => a + b + v 2 - v 3
        | ⟨3, _⟩ => 2 * a - b - v 3), ⟨_, rfl⟩, ?_⟩
      rw [b5LinComb_basis52_eq, b5LinComb_basis52_eq, ha, hb]
      ext <;> simp [fvJ] <;> ring
    · refine ⟨b5LinComb b5Basis52 (fun i => match i with
        | ⟨0, _⟩ => 5 * a + 2 * v 2 - 4 * v 3
        | ⟨1, _⟩ => 5 * b + 4 * v 2 - 2 * v 3
        | ⟨2, _⟩ => a - 2 * b - v 2
        | ⟨3, _⟩ => 2 * a - b - v 3), ⟨_, rfl⟩, ?_⟩
      rw [b5LinComb_basis52_eq, b5LinComb_basis52_eq, ha, hb]
      ext <;> simp [fvJ] <;> ring
  · rintro ⟨⟨_, ⟨w, rfl⟩, hxy⟩, _⟩
    have h5n : (5 : ℤ) ∣ o5Nrd52Int v := by
      have h1 : qNrd (b5LinComb b5Basis52 v) = 5 * (o5Nrd52Int w : ℚ) := by
        rw [hxy, qNrd_mul, qNrd_b5LinComb52]
        have hjb : qNrd (fvJ (-5 : ℚ)) = 5 := by simp [fvJ, qNrd]
        rw [hjb]
      rw [qNrd_b5LinComb52] at h1
      exact ⟨o5Nrd52Int w, by exact_mod_cast h1⟩
    exact hn_iff.mp h5n

private lemma o5_p5_12_iff : ∀ x ∈ O5Order12, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) ↔
    ((∃ y ∈ O5Order12, x = fvJ (-5) * y) ∧ (∃ y ∈ O5Order12, x = y * fvJ (-5))) := by
  rintro _ ⟨v, rfl⟩
  have hn : (∃ k : ℤ, qNrd (b5LinComb b5Basis12 v) = 5 * (k : ℚ)) ↔ (5 : ℤ) ∣ o5Nrd12Int v := by
    rw [qNrd_b5LinComb12]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by exact_mod_cast hk⟩
  rw [hn]
  constructor
  · intro h5n
    have hz0 : ((o5Nrd12Int v : ℤ) : ZMod 5) = 0 :=
      (int_five_dvd_iff_zmod5 _).mp h5n
    have hcast : ((o5Nrd12Int v : ℤ) : ZMod 5) =
        (v 0 : ZMod 5) ^ 2 - (v 0 : ZMod 5) * (v 1 : ZMod 5) + (v 1 : ZMod 5) ^ 2 -
        (v 0 : ZMod 5) * (v 3 : ZMod 5) + (v 1 : ZMod 5) * (v 2 : ZMod 5) +
        2 * (v 2 : ZMod 5) ^ 2 - 2 * (v 2 : ZMod 5) * (v 3 : ZMod 5) + 2 * (v 3 : ZMod 5) ^ 2 := by
      simp only [o5Nrd12Int]; push_cast; ring
    rw [hcast] at hz0
    have hL := (zmod5_p5_iff_12 (v 0) (v 1) (v 2) (v 3)).mp hz0
    have hR := (zmod5_p5_right_iff_12 (v 0) (v 1) (v 2) (v 3)).mp hz0
    have dL0 : (5 : ℤ) ∣ (-v 0 + v 1 + 2 * v 2 + 2 * v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hL.1
    have dL1 : (5 : ℤ) ∣ (v 1 + 4 * v 2 - 2 * v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hL.2.1
    have dL2 : (5 : ℤ) ∣ (-v 0 - v 1 - v 2 + v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hL.2.2.1
    have dL3 : (5 : ℤ) ∣ (-2 * v 0 + v 1 + v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hL.2.2.2
    have dR0 : (5 : ℤ) ∣ (-v 0 - 2 * v 2 + 4 * v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hR.1
    have dR1 : (5 : ℤ) ∣ (-v 1 - 4 * v 2 + 2 * v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hR.2.1
    have dR2 : (5 : ℤ) ∣ (-v 0 + 2 * v 1 + v 2) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hR.2.2.1
    have dR3 : (5 : ℤ) ∣ (-2 * v 0 + v 1 + v 3) := by
      rw [int_five_dvd_iff_zmod5]; push_cast; exact hR.2.2.2
    rcases dL0 with ⟨a0, ha0⟩; rcases dL1 with ⟨a1, ha1⟩
    rcases dL2 with ⟨a2, ha2⟩; rcases dL3 with ⟨a3, ha3⟩
    rcases dR0 with ⟨b0, hb0⟩; rcases dR1 with ⟨b1, hb1⟩
    rcases dR2 with ⟨b2, hb2⟩; rcases dR3 with ⟨b3, hb3⟩
    constructor
    · refine ⟨b5LinComb b5Basis12 (fun i => match i with
        | ⟨0, _⟩ => -a0 | ⟨1, _⟩ => -a1 | ⟨2, _⟩ => -a2 | ⟨3, _⟩ => -a3), ⟨_, rfl⟩, ?_⟩
      have hq0 : (a0 : ℚ) = (-(v 0 : ℚ) + v 1 + 2 * v 2 + 2 * v 3) / 5 := by
        have : (5 : ℚ) * (a0 : ℚ) = -(v 0 : ℚ) + v 1 + 2 * v 2 + 2 * v 3 := by exact_mod_cast ha0.symm
        linarith
      have hq1 : (a1 : ℚ) = ((v 1 : ℚ) + 4 * v 2 - 2 * v 3) / 5 := by
        have : (5 : ℚ) * (a1 : ℚ) = (v 1 : ℚ) + 4 * v 2 - 2 * v 3 := by exact_mod_cast ha1.symm
        linarith
      have hq2 : (a2 : ℚ) = (-(v 0 : ℚ) - v 1 - v 2 + v 3) / 5 := by
        have : (5 : ℚ) * (a2 : ℚ) = -(v 0 : ℚ) - v 1 - v 2 + v 3 := by exact_mod_cast ha2.symm
        linarith
      have hq3 : (a3 : ℚ) = (-2 * (v 0 : ℚ) + v 1 + v 3) / 5 := by
        have : (5 : ℚ) * (a3 : ℚ) = -2 * (v 0 : ℚ) + v 1 + v 3 := by exact_mod_cast ha3.symm
        linarith
      rw [b5LinComb_basis12_eq, b5LinComb_basis12_eq]
      ext <;> simp [fvJ, hq0, hq1, hq2, hq3] <;> ring
    · refine ⟨b5LinComb b5Basis12 (fun i => match i with
        | ⟨0, _⟩ => -b0 | ⟨1, _⟩ => -b1 | ⟨2, _⟩ => -b2 | ⟨3, _⟩ => -b3), ⟨_, rfl⟩, ?_⟩
      have hq0 : (b0 : ℚ) = (-(v 0 : ℚ) - 2 * v 2 + 4 * v 3) / 5 := by
        have : (5 : ℚ) * (b0 : ℚ) = -(v 0 : ℚ) - 2 * v 2 + 4 * v 3 := by exact_mod_cast hb0.symm
        linarith
      have hq1 : (b1 : ℚ) = (-(v 1 : ℚ) - 4 * v 2 + 2 * v 3) / 5 := by
        have : (5 : ℚ) * (b1 : ℚ) = -(v 1 : ℚ) - 4 * v 2 + 2 * v 3 := by exact_mod_cast hb1.symm
        linarith
      have hq2 : (b2 : ℚ) = (-(v 0 : ℚ) + 2 * v 1 + v 2) / 5 := by
        have : (5 : ℚ) * (b2 : ℚ) = -(v 0 : ℚ) + 2 * v 1 + v 2 := by exact_mod_cast hb2.symm
        linarith
      have hq3 : (b3 : ℚ) = (-2 * (v 0 : ℚ) + v 1 + v 3) / 5 := by
        have : (5 : ℚ) * (b3 : ℚ) = -2 * (v 0 : ℚ) + v 1 + v 3 := by exact_mod_cast hb3.symm
        linarith
      rw [b5LinComb_basis12_eq, b5LinComb_basis12_eq]
      ext <;> simp [fvJ, hq0, hq1, hq2, hq3] <;> ring
  · rintro ⟨⟨_, ⟨w, rfl⟩, hxy⟩, _⟩
    have h1 : qNrd (b5LinComb b5Basis12 v) = 5 * (o5Nrd12Int w : ℚ) := by
      rw [hxy, qNrd_mul, qNrd_b5LinComb12]
      have hjb : qNrd (fvJ (-5 : ℚ)) = 5 := by simp [fvJ, qNrd]
      rw [hjb]
    rw [qNrd_b5LinComb12] at h1
    exact ⟨o5Nrd12Int w, by exact_mod_cast h1⟩

private lemma o5_normalizers (i : Fin 4) :
    (∃ v : Fin 4 → ℤ, fvJ (-5) * b5Basis52 i = b5LinComb b5Basis52 v * fvJ (-5)) ∧
    (∃ v : Fin 4 → ℤ, (2 : ℚ) • (fvT (-5) (5 / 3) (1 / 3) * b5Basis52 i) =
      b5LinComb b5Basis52 v * fvT (-5) (5 / 3) (1 / 3)) ∧
    (∃ v : Fin 4 → ℤ, fvJ (-5) * b5Basis12 i = b5LinComb b5Basis12 v * fvJ (-5)) ∧
    (∃ v : Fin 4 → ℤ, (2 : ℚ) • (fvT (-5) (1 / 3) (1 / 3) * b5Basis12 i) =
      b5LinComb b5Basis12 v * fvT (-5) (1 / 3) (1 / 3)) := by
  fin_cases i
  · refine ⟨⟨![1, 0, 0, 0], ?_⟩, ⟨![2, 0, 0, 0], ?_⟩, ⟨![1, 0, 0, 0], ?_⟩, ⟨![2, 0, 0, 0], ?_⟩⟩ <;>
      (try rw [b5LinComb_basis52_eq]) <;> (try rw [b5LinComb_basis12_eq]) <;>
      ext <;> simp [b5Basis52, b5Basis12, fvT, fvJ]
  · refine ⟨⟨![-1, -1, 0, 0], ?_⟩, ⟨![-2, -2, 1, 0], ?_⟩, ⟨![-1, -1, 0, 0], ?_⟩, ⟨![-2, -2, 1, 0], ?_⟩⟩ <;>
      (try rw [b5LinComb_basis52_eq]) <;> (try rw [b5LinComb_basis12_eq]) <;>
      ext <;> simp [b5Basis52, b5Basis12, fvA, fvT, fvJ] <;> norm_num
  · refine ⟨⟨![0, 0, -1, 0], ?_⟩, ⟨![0, 0, 2, 0], ?_⟩, ⟨![0, 0, -1, 0], ?_⟩, ⟨![0, 0, 2, 0], ?_⟩⟩ <;>
      (try rw [b5LinComb_basis52_eq]) <;> (try rw [b5LinComb_basis12_eq]) <;>
      ext <;> simp [b5Basis52, b5Basis12, fvT, fvJ] <;> norm_num
  · refine ⟨⟨![0, 0, 1, 1], ?_⟩, ⟨![-10, 0, -2, -2], ?_⟩, ⟨![0, 0, 1, 1], ?_⟩, ⟨![-2, 0, -2, -2], ?_⟩⟩ <;>
      (try rw [b5LinComb_basis52_eq]) <;> (try rw [b5LinComb_basis12_eq]) <;>
      ext <;> simp [b5Basis52, b5Basis12, fvA, fvT, fvJ] <;> norm_num

private lemma b5Gram52_det : (b5GramMatrix b5Basis52).det = 25 := by
  have hgram52 : b5GramMatrix b5Basis52 =
      !![(2 : ℚ), -1, 0, -5; -1, 2, 5, 0; 0, 5, 20, -10; -5, 0, -10, 20] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [b5GramMatrix, b5Basis52, fvA, fvT, qTrd] <;> norm_num
  rw [hgram52, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  norm_num

private lemma b5Gram12_det : (b5GramMatrix b5Basis12).det = 25 := by
  have hgram12 : b5GramMatrix b5Basis12 =
      !![(2 : ℚ), -1, 0, -1; -1, 2, 1, 0; 0, 1, 4, -2; -1, 0, -2, 4] := by
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [b5GramMatrix, b5Basis12, fvA, fvT, qTrd] <;> norm_num
  rw [hgram12, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  norm_num

private lemma o5_mod5_counts :
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} = 25 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} = 150 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} = 25 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} = 150 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heqv : {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} ≃
        {v : Fin 4 → Fin 5 // o5Nrd52Int (fun i => (v i : ℤ)) % 5 = 0} := by
      refine Equiv.subtypeEquivRight fun v => ?_
      rw [qNrd_b5LinComb52]
      constructor
      · rintro ⟨k, hk⟩; have h : o5Nrd52Int (fun i => (v i : ℤ)) = 5 * k := by exact_mod_cast hk
        omega
      · intro h; exact ⟨o5Nrd52Int (fun i => (v i : ℤ)) / 5, by exact_mod_cast (show o5Nrd52Int (fun i => (v i : ℤ)) = 5 * (o5Nrd52Int (fun i => (v i : ℤ)) / 5) by omega)⟩
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, card_fin5_4_eq]; decide
  · have heqv : {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} ≃
        {v : Fin 4 → Fin 5 // o5Nrd52Int (fun i => (v i : ℤ)) % 5 = 1} := by
      refine Equiv.subtypeEquivRight fun v => ?_
      rw [qNrd_b5LinComb52]
      constructor
      · rintro ⟨k, hk⟩; have h : o5Nrd52Int (fun i => (v i : ℤ)) = 1 + 5 * k := by exact_mod_cast hk
        omega
      · intro h; exact ⟨(o5Nrd52Int (fun i => (v i : ℤ)) - 1) / 5, by exact_mod_cast (show o5Nrd52Int (fun i => (v i : ℤ)) = 1 + 5 * ((o5Nrd52Int (fun i => (v i : ℤ)) - 1) / 5) by omega)⟩
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, card_fin5_4_eq]; decide
  · have heqv : {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} ≃
        {v : Fin 4 → Fin 5 // o5Nrd12Int (fun i => (v i : ℤ)) % 5 = 0} := by
      refine Equiv.subtypeEquivRight fun v => ?_
      rw [qNrd_b5LinComb12]
      constructor
      · rintro ⟨k, hk⟩; have h : o5Nrd12Int (fun i => (v i : ℤ)) = 5 * k := by exact_mod_cast hk
        omega
      · intro h; exact ⟨o5Nrd12Int (fun i => (v i : ℤ)) / 5, by exact_mod_cast (show o5Nrd12Int (fun i => (v i : ℤ)) = 5 * (o5Nrd12Int (fun i => (v i : ℤ)) / 5) by omega)⟩
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, card_fin5_4_eq]; decide
  · have heqv : {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} ≃
        {v : Fin 4 → Fin 5 // o5Nrd12Int (fun i => (v i : ℤ)) % 5 = 1} := by
      refine Equiv.subtypeEquivRight fun v => ?_
      rw [qNrd_b5LinComb12]
      constructor
      · rintro ⟨k, hk⟩; have h : o5Nrd12Int (fun i => (v i : ℤ)) = 1 + 5 * k := by exact_mod_cast hk
        omega
      · intro h; exact ⟨(o5Nrd12Int (fun i => (v i : ℤ)) - 1) / 5, by exact_mod_cast (show o5Nrd12Int (fun i => (v i : ℤ)) = 1 + 5 * ((o5Nrd12Int (fun i => (v i : ℤ)) - 1) / 5) by omega)⟩
    rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, card_fin5_4_eq]; decide

private lemma quat_b5_quad_ann (x : ℍ[ℚ, -3, -5]) :
    x ^ 2 - (qTrd x) • x + (qNrd x) • (1 : ℍ[ℚ, -3, -5]) = 0 := by
  rw [sq]; ext <;> simp [qTrd, qNrd] <;> ring

private lemma monic_quad_poly {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 - C b * X + C c : R[X]).Monic := by
  have hdeg : (X ^ 2 - C b * X + C c : R[X]).natDegree = 2 := by compute_degree!
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  simp

private lemma isIntegral_b5_of_int_trd_nrd (x : ℍ[ℚ, -3, -5]) {t n : ℤ}
    (ht : qTrd x = (t : ℚ)) (hn : qNrd x = (n : ℚ)) : IsIntegral ℤ x := by
  refine ⟨X ^ 2 - C t * X + C n, monic_quad_poly t n, ?_⟩
  change Polynomial.aeval x (X ^ 2 - C t * X + C n : ℤ[X]) = 0
  have hq := quat_b5_quad_ann x
  rw [ht, hn] at hq
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have h1 : (algebraMap ℤ ℍ[ℚ, -3, -5]) t * x = (t : ℚ) • x := by
    rw [show (algebraMap ℤ ℍ[ℚ, -3, -5]) t = (t : ℚ) • (1 : ℍ[ℚ, -3, -5]) by
      ext <;> simp, smul_mul_assoc, one_mul]
  have h2 : (algebraMap ℤ ℍ[ℚ, -3, -5]) n = (n : ℚ) • (1 : ℍ[ℚ, -3, -5]) := by
    ext <;> simp
  rw [h1, h2]
  exact hq

private lemma int_trd_nrd_b5_of_isIntegral (x : ℍ[ℚ, -3, -5]) (hx : IsIntegral ℤ x) :
    (∃ t : ℤ, qTrd x = (t : ℚ)) ∧ (∃ n : ℤ, qNrd x = (n : ℚ)) := by
  rcases hx with ⟨p, hp_monic, hp_eval⟩
  have hcomp : (algebraMap ℚ (ℍ[ℚ, -3, -5])).comp (Int.castRingHom ℚ) =
      algebraMap ℤ (ℍ[ℚ, -3, -5]) :=
    RingHom.ext_int _ _
  by_cases hsc : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0
  · rcases hsc with ⟨hi, hj, hk⟩
    have hx_eq : x = algebraMap ℚ (ℍ[ℚ, -3, -5]) x.re := by
      ext <;> simp [hi, hj, hk]
    have hp_re : Polynomial.eval₂ (Int.castRingHom ℚ) x.re p = 0 := by
      have h0 : algebraMap ℚ (ℍ[ℚ, -3, -5]) (Polynomial.eval₂ (Int.castRingHom ℚ) x.re p) = 0 := by
        rw [Polynomial.hom_eval₂, hcomp, ← hx_eq]
        exact hp_eval
      generalize Polynomial.eval₂ (Int.castRingHom ℚ) x.re p = r at h0 ⊢
      have hre := congrArg QuaternionAlgebra.re h0
      simpa using hre
    have hint_re : IsIntegral ℤ x.re := ⟨p, hp_monic, hp_re⟩
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_re
    have hreq : (r : ℚ) = x.re := hr
    exact ⟨⟨2 * r, by simp [qTrd, ← hreq]⟩,
      ⟨r ^ 2, by simp [qNrd, hi, hj, hk, ← hreq]⟩⟩
  · let m : ℚ[X] := X ^ 2 - C (qTrd x) * X + C (qNrd x)
    have hm_monic : m.Monic := monic_quad_poly (qTrd x) (qNrd x)
    have hm_deg : m.natDegree = 2 := by
      change (X ^ 2 - C (qTrd x) * X + C (qNrd x)).natDegree = 2
      compute_degree!
    have hm_eval : Polynomial.aeval x m = 0 := by
      have hq := quat_b5_quad_ann x
      simpa [m, Algebra.smul_def] using hq
    let q : ℚ[X] := p.map (Int.castRingHom ℚ)
    have hq_eval : Polynomial.aeval x q = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
      exact hp_eval
    have hdiv := Polynomial.modByMonic_add_div q m
    let r := q %ₘ m
    have hr_deg : r.degree < m.degree := Polynomial.degree_modByMonic_lt q hm_monic
    have hr_nat : r.natDegree < 2 := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hm_ne : m ≠ 0 := hm_monic.ne_zero
        have : r.natDegree < m.natDegree := by
          rwa [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hm_ne,
            Nat.cast_lt] at hr_deg
        omega
    have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) := by
      ext k
      match k with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        have hk : r.natDegree < k + 2 := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    have hr_eval : Polynomial.aeval x r = 0 := by
      have h1 := congrArg (Polynomial.aeval x) hdiv
      simp only [map_add, map_mul, hm_eval, zero_mul, add_zero, hq_eval] at h1
      exact h1
    rw [hr_eq] at hr_eval
    have hlin : (r.coeff 1) • x + (r.coeff 0) • (1 : ℍ[ℚ, -3, -5]) = 0 := by
      simpa [Algebra.smul_def] using hr_eval
    have hb0 : r.coeff 1 = 0 := by
      have hi := congrArg QuaternionAlgebra.imI hlin
      have hj := congrArg QuaternionAlgebra.imJ hlin
      have hk := congrArg QuaternionAlgebra.imK hlin
      simp at hi hj hk
      by_contra hne
      exact hsc ⟨hi.resolve_left hne, hj.resolve_left hne, hk.resolve_left hne⟩
    have hc0 : r.coeff 0 = 0 := by
      have hre := congrArg QuaternionAlgebra.re hlin
      simp [hb0] at hre
      exact hre
    have hr_zero : r = 0 := by rw [hr_eq, hb0, hc0]; simp
    have hdvd : m ∣ p.map (algebraMap ℤ ℚ) := by
      refine ⟨q /ₘ m, ?_⟩
      change p.map (Int.castRingHom ℚ) = m * (q /ₘ m)
      have h2 := hdiv.symm
      rw [show q %ₘ m = 0 from hr_zero, zero_add] at h2
      exact h2
    obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp_monic hdvd
    rw [hm_monic.leadingCoeff, map_one, mul_one] at hg'
    constructor
    · refine ⟨-(g'.coeff 1), ?_⟩
      have h1 := congrArg (fun f : ℚ[X] => f.coeff 1) hg'
      simp [m] at h1
      push_cast
      linarith
    · refine ⟨g'.coeff 0, ?_⟩
      have h0 := congrArg (fun f : ℚ[X] => f.coeff 0) hg'
      simp [m] at h0
      linarith

private lemma o5Order52_isIntegral : ∀ x ∈ O5Order52, IsIntegral ℤ x := by
  rintro _ ⟨v, rfl⟩
  refine isIntegral_b5_of_int_trd_nrd _
    (t := 2 * v 0 - v 1 - 5 * v 3) (n := o5Nrd52Int v) ?_ (qNrd_b5LinComb52 v)
  rw [b5LinComb_basis52_eq]
  simp only [qTrd]; push_cast; ring

private lemma o5Order12_isIntegral : ∀ x ∈ O5Order12, IsIntegral ℤ x := by
  rintro _ ⟨v, rfl⟩
  refine isIntegral_b5_of_int_trd_nrd _
    (t := 2 * v 0 - v 1 - v 3) (n := o5Nrd12Int v) ?_ (qNrd_b5LinComb12 v)
  rw [b5LinComb_basis12_eq]
  simp only [qTrd]; push_cast; ring

private lemma o5Order52_maximal :
    ∀ O' : Subring (ℍ[ℚ, -3, -5]), O5Order52 ≤ O' → (∀ x ∈ O', IsIntegral ℤ x) → O' = O5Order52 := by
  intro O' hle hint
  apply le_antisymm _ hle
  intro x hx
  have hstar_mem : ∀ j : Fin 4, star (b5Basis52 j) ∈ O5Order52 := by
    intro j
    fin_cases j
    · exact ⟨![1, 0, 0, 0], by rw [b5LinComb_basis52_eq]; ext <;> simp [b5Basis52]⟩
    · exact ⟨![-1, -1, 0, 0], by rw [b5LinComb_basis52_eq]; ext <;> simp [b5Basis52, fvA] <;> norm_num⟩
    · exact ⟨![0, 0, -1, 0], by rw [b5LinComb_basis52_eq]; ext <;> simp [b5Basis52, fvT] <;> norm_num⟩
    · exact ⟨![-5, 0, 0, -1], by rw [b5LinComb_basis52_eq]; ext <;> simp [b5Basis52, fvA, fvT] <;> norm_num⟩
  have hw_ex : ∀ j : Fin 4, ∃ z : ℤ, qTrd (x * star (b5Basis52 j)) = (z : ℚ) := fun j =>
    (int_trd_nrd_b5_of_isIntegral _ (hint _ (O'.mul_mem hx (hle (hstar_mem j))))).1
  choose w hw using hw_ex
  have h5x_mem : (5 : ℚ) • x ∈ O5Order52 := by
    refine ⟨![20 * w 0 + 10 * w 1 + 5 * w 3,
              10 * w 0 + 20 * w 1 - 5 * w 2,
              -5 * w 1 + 2 * w 2 + w 3,
              5 * w 0 + w 2 + 2 * w 3], ?_⟩
    have hw0 : (w 0 : ℚ) = qTrd (x * star (b5Basis52 0)) := (hw 0).symm
    have hw1 : (w 1 : ℚ) = qTrd (x * star (b5Basis52 1)) := (hw 1).symm
    have hw2 : (w 2 : ℚ) = qTrd (x * star (b5Basis52 2)) := (hw 2).symm
    have hw3 : (w 3 : ℚ) = qTrd (x * star (b5Basis52 3)) := (hw 3).symm
    rw [b5LinComb_basis52_eq]
    ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      hw0, hw1, hw2, hw3, b5Basis52, fvA, fvT, qTrd,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;> ring
  obtain ⟨n, hn⟩ := (int_trd_nrd_b5_of_isIntegral x (hint x hx)).2
  have h5x_nrd : qNrd ((5 : ℚ) • x) = 5 * ((5 * n : ℤ) : ℚ) := by
    have hscale : qNrd ((5 : ℚ) • x) = 25 * qNrd x := by simp [qNrd]; ring
    rw [hscale, hn]; push_cast; ring
  rcases ((o5_p5_52_iff ((5 : ℚ) • x) h5x_mem).mp ⟨5 * n, h5x_nrd⟩).1 with ⟨u, hu, hbu⟩
  have hu_nrd : qNrd u = 5 * (n : ℚ) := by
    have hmul : qNrd ((5 : ℚ) • x) = 5 * qNrd u := by
      rw [hbu, qNrd_mul]
      have hjb : qNrd (fvJ (-5 : ℚ)) = 5 := by simp [fvJ, qNrd]
      rw [hjb]
    rw [h5x_nrd] at hmul
    push_cast at hmul
    linarith
  rcases ((o5_p5_52_iff u hu).mp ⟨n, hu_nrd⟩).1 with ⟨u', hu', hbu'⟩
  have hx_eq : x = -u' := by
    have hb_sq : fvJ (-5 : ℚ) * fvJ (-5 : ℚ) = (-5 : ℚ) • (1 : ℍ[ℚ, -3, -5]) := by
      ext <;> simp [fvJ]
    have h5eq : (5 : ℚ) • x = (5 : ℚ) • (-u') := by
      calc (5 : ℚ) • x = fvJ (-5) * (fvJ (-5) * u') := by rw [hbu, hbu']
        _ = (fvJ (-5) * fvJ (-5)) * u' := by rw [mul_assoc]
        _ = ((-5 : ℚ) • (1 : ℍ[ℚ, -3, -5])) * u' := by rw [hb_sq]
        _ = (5 : ℚ) • (-u') := by simp [neg_smul]
    exact smul_right_injective (ℍ[ℚ, -3, -5]) (by norm_num : (5 : ℚ) ≠ 0) h5eq
  rw [hx_eq]
  exact O5Order52.neg_mem hu'

private lemma o5Order12_maximal :
    ∀ O' : Subring (ℍ[ℚ, -3, -5]), O5Order12 ≤ O' → (∀ x ∈ O', IsIntegral ℤ x) → O' = O5Order12 := by
  intro O' hle hint
  apply le_antisymm _ hle
  intro x hx
  have hstar_mem : ∀ j : Fin 4, star (b5Basis12 j) ∈ O5Order12 := by
    intro j
    fin_cases j
    · exact ⟨![1, 0, 0, 0], by rw [b5LinComb_basis12_eq]; ext <;> simp [b5Basis12]⟩
    · exact ⟨![-1, -1, 0, 0], by rw [b5LinComb_basis12_eq]; ext <;> simp [b5Basis12, fvA] <;> norm_num⟩
    · exact ⟨![0, 0, -1, 0], by rw [b5LinComb_basis12_eq]; ext <;> simp [b5Basis12, fvT] <;> norm_num⟩
    · exact ⟨![-1, 0, 0, -1], by rw [b5LinComb_basis12_eq]; ext <;> simp [b5Basis12, fvA, fvT] <;> norm_num⟩
  have hw_ex : ∀ j : Fin 4, ∃ z : ℤ, qTrd (x * star (b5Basis12 j)) = (z : ℚ) := fun j =>
    (int_trd_nrd_b5_of_isIntegral _ (hint _ (O'.mul_mem hx (hle (hstar_mem j))))).1
  choose w hw using hw_ex
  have h5x_mem : (5 : ℚ) • x ∈ O5Order12 := by
    refine ⟨![4 * w 0 + 2 * w 1 + w 3,
              2 * w 0 + 4 * w 1 - w 2,
              -w 1 + 2 * w 2 + w 3,
              w 0 + w 2 + 2 * w 3], ?_⟩
    have hw0 : (w 0 : ℚ) = qTrd (x * star (b5Basis12 0)) := (hw 0).symm
    have hw1 : (w 1 : ℚ) = qTrd (x * star (b5Basis12 1)) := (hw 1).symm
    have hw2 : (w 2 : ℚ) = qTrd (x * star (b5Basis12 2)) := (hw 2).symm
    have hw3 : (w 3 : ℚ) = qTrd (x * star (b5Basis12 3)) := (hw 3).symm
    rw [b5LinComb_basis12_eq]
    ext <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat,
      hw0, hw1, hw2, hw3, b5Basis12, fvA, fvT, qTrd,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul,
      QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one, smul_eq_mul] <;> ring
  obtain ⟨n, hn⟩ := (int_trd_nrd_b5_of_isIntegral x (hint x hx)).2
  have h5x_nrd : qNrd ((5 : ℚ) • x) = 5 * ((5 * n : ℤ) : ℚ) := by
    have hscale : qNrd ((5 : ℚ) • x) = 25 * qNrd x := by simp [qNrd]; ring
    rw [hscale, hn]; push_cast; ring
  rcases ((o5_p5_12_iff ((5 : ℚ) • x) h5x_mem).mp ⟨5 * n, h5x_nrd⟩).1 with ⟨u, hu, hbu⟩
  have hu_nrd : qNrd u = 5 * (n : ℚ) := by
    have hmul : qNrd ((5 : ℚ) • x) = 5 * qNrd u := by
      rw [hbu, qNrd_mul]
      have hjb : qNrd (fvJ (-5 : ℚ)) = 5 := by simp [fvJ, qNrd]
      rw [hjb]
    rw [h5x_nrd] at hmul
    push_cast at hmul
    linarith
  rcases ((o5_p5_12_iff u hu).mp ⟨n, hu_nrd⟩).1 with ⟨u', hu', hbu'⟩
  have hx_eq : x = -u' := by
    have hb_sq : fvJ (-5 : ℚ) * fvJ (-5 : ℚ) = (-5 : ℚ) • (1 : ℍ[ℚ, -3, -5]) := by
      ext <;> simp [fvJ]
    have h5eq : (5 : ℚ) • x = (5 : ℚ) • (-u') := by
      calc (5 : ℚ) • x = fvJ (-5) * (fvJ (-5) * u') := by rw [hbu, hbu']
        _ = (fvJ (-5) * fvJ (-5)) * u' := by rw [mul_assoc]
        _ = ((-5 : ℚ) • (1 : ℍ[ℚ, -3, -5])) * u' := by rw [hb_sq]
        _ = (5 : ℚ) • (-u') := by simp [neg_smul]
    exact smul_right_injective (ℍ[ℚ, -3, -5]) (by norm_num : (5 : ℚ) ≠ 0) h5eq
  rw [hx_eq]
  exact O5Order12.neg_mem hu'

/-- **Theorem 6.1(b)–(c) (`NEG-M23`, Genuine `B_5` Maximal Orders, Actual Gram Matrices &
    Two-Sided Ramified Ideal `𝔓_5`):**
    Directly inside Mathlib4's `QuaternionAlgebra ℚ (-3) 0 (-5)`:
    (1) `O5Order52` and `O5Order12` are genuine rank-4 integral `Subring`s spanned by
        `b5Basis52` and `b5Basis12` (`Function.Injective`, `∀ x ∈ O, IsIntegral ℤ x`),
    (2) **Literal Maximal `ℤ`-Order Theorem:** For EVERY `O' : Subring (ℍ[ℚ, -3, -5])`
        containing `O5Order52` (resp. `O5Order12`) whose elements are integral over `ℤ`
        (`∀ x ∈ O', IsIntegral ℤ x`), `O' = O5Order52` (resp. `O' = O5Order12`),
    (3) Their actual `star`-Gram matrices `b5GramMatrix b5Basis52` and `b5GramMatrix b5Basis12`
        have exact determinant `25 = 5^2`,
    (4) `b = fvJ (-5)` satisfies `b^2 = -5`, normalizes BOTH orders, and generates the unique
        two-sided ramified prime ideal `𝔓_5 = {x ∈ 𝒪_5 | 5 ∣ qNrd x} = b · 𝒪_5 = 𝒪_5 · b`
        satisfying `𝔓_5² ⊆ 5 · 𝒪_5` on BOTH `O5Order52` and `O5Order12`,
    (5) Both edge-inverters `t_{5/2}` and `t_{1/2}` normalize `𝒪_5[1/2]`, and
    (6) Exact mod-5 counts computed directly from `qNrd (b5LinComb basis v)` give
        `|𝔓_5 / 5 𝒪_5| = 25` (`|𝒪_5 / 𝔓_5| = 25 = |𝔽_25|`) and `|(𝒪_5 / 5 𝒪_5)^1| = 150`
        for BOTH orders, with tower index arithmetic `12 * 3 = 36`, `36 * 4 = 144`, `9 * 4 = 36`. -/
theorem b5_ramified_ideal_and_congruence_indices :
    Function.Injective (b5LinComb b5Basis52) ∧
    Function.Injective (b5LinComb b5Basis12) ∧
    (∃ O52 O12 : Subring (ℍ[ℚ, -3, -5]),
      (O52 : Set (ℍ[ℚ, -3, -5])) = Set.range (b5LinComb b5Basis52) ∧
      (O12 : Set (ℍ[ℚ, -3, -5])) = Set.range (b5LinComb b5Basis12) ∧
      (∀ x ∈ O52, IsIntegral ℤ x) ∧
      (∀ x ∈ O12, IsIntegral ℤ x) ∧
      (∀ O' : Subring (ℍ[ℚ, -3, -5]), O52 ≤ O' → (∀ x ∈ O', IsIntegral ℤ x) → O' = O52) ∧
      (∀ O' : Subring (ℍ[ℚ, -3, -5]), O12 ≤ O' → (∀ x ∈ O', IsIntegral ℤ x) → O' = O12) ∧
      fvJ (-5) ∈ O52 ∧ fvJ (-5) ∈ O12 ∧
      fvJ (-5) * fvJ (-5) = (-5 : ℚ) • (1 : ℍ[ℚ, -3, -5]) ∧
      (∀ x ∈ O52, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) ↔
        ((∃ y ∈ O52, x = fvJ (-5) * y) ∧ (∃ y ∈ O52, x = y * fvJ (-5)))) ∧
      (∀ x ∈ O12, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) ↔
        ((∃ y ∈ O12, x = fvJ (-5) * y) ∧ (∃ y ∈ O12, x = y * fvJ (-5)))) ∧
      (∀ x ∈ O52, ∀ y ∈ O52, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) → (∃ l : ℤ, qNrd y = 5 * (l : ℚ)) →
        ∃ z ∈ O52, x * y = (5 : ℚ) • z) ∧
      (∀ x ∈ O12, ∀ y ∈ O12, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) → (∃ l : ℤ, qNrd y = 5 * (l : ℚ)) →
        ∃ z ∈ O12, x * y = (5 : ℚ) • z) ∧
      (∀ i : Fin 4,
        (∃ v : Fin 4 → ℤ, fvJ (-5) * b5Basis52 i = b5LinComb b5Basis52 v * fvJ (-5)) ∧
        (∃ v : Fin 4 → ℤ, (2 : ℚ) • (fvT (-5) (5 / 3) (1 / 3) * b5Basis52 i) =
          b5LinComb b5Basis52 v * fvT (-5) (5 / 3) (1 / 3)) ∧
        (∃ v : Fin 4 → ℤ, fvJ (-5) * b5Basis12 i = b5LinComb b5Basis12 v * fvJ (-5)) ∧
        (∃ v : Fin 4 → ℤ, (2 : ℚ) • (fvT (-5) (1 / 3) (1 / 3) * b5Basis12 i) =
          b5LinComb b5Basis12 v * fvT (-5) (1 / 3) (1 / 3)))) ∧
    (b5GramMatrix b5Basis52).det = 25 ∧
    (b5GramMatrix b5Basis12).det = 25 ∧
    (∀ v : Fin 4 → ℤ, ∃ n : ℤ, qNrd (b5LinComb b5Basis52 v) = (n : ℚ)) ∧
    (∀ v : Fin 4 → ℤ, ∃ n : ℤ, qNrd (b5LinComb b5Basis12 v) = (n : ℚ)) ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} = 25 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} = 150 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} = 25 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} = 150 ∧
    (12 * 3 = 36 ∧ 36 * 4 = 144 ∧ 3 * 3 = 9 ∧ 9 * 4 = 36 ∧ 150 / 2 / 25 = 3) := by
  have hb_sq : fvJ (-5 : ℚ) * fvJ (-5 : ℚ) = (-5 : ℚ) • (1 : ℍ[ℚ, -3, -5]) := by
    ext <;> simp [fvJ]
  have hb52 : fvJ (-5 : ℚ) ∈ O5Order52 :=
    ⟨![-5, 0, -1, -2], by rw [b5LinComb_basis52_eq]; ext <;> simp [fvJ] <;> norm_num⟩
  have hb12 : fvJ (-5 : ℚ) ∈ O5Order12 :=
    ⟨![-1, 0, -1, -2], by rw [b5LinComb_basis12_eq]; ext <;> simp [fvJ] <;> norm_num⟩
  have hsq52 : ∀ x ∈ O5Order52, ∀ y ∈ O5Order52,
      (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) → (∃ l : ℤ, qNrd y = 5 * (l : ℚ)) →
      ∃ z ∈ O5Order52, x * y = (5 : ℚ) • z := by
    intro x hx y hy hnx hny
    rcases ((o5_p5_52_iff x hx).mp hnx).2 with ⟨u, hu, rfl⟩
    rcases ((o5_p5_52_iff y hy).mp hny).1 with ⟨w, hw, rfl⟩
    refine ⟨-(u * w), O5Order52.neg_mem (O5Order52.mul_mem hu hw), ?_⟩
    calc (u * fvJ (-5)) * (fvJ (-5) * w)
        = u * (fvJ (-5) * fvJ (-5)) * w := by simp only [mul_assoc]
      _ = u * ((-5 : ℚ) • (1 : ℍ[ℚ, -3, -5])) * w := by rw [hb_sq]
      _ = (5 : ℚ) • (-(u * w)) := by
          simp only [neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_neg]
  have hsq12 : ∀ x ∈ O5Order12, ∀ y ∈ O5Order12,
      (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) → (∃ l : ℤ, qNrd y = 5 * (l : ℚ)) →
      ∃ z ∈ O5Order12, x * y = (5 : ℚ) • z := by
    intro x hx y hy hnx hny
    rcases ((o5_p5_12_iff x hx).mp hnx).2 with ⟨u, hu, rfl⟩
    rcases ((o5_p5_12_iff y hy).mp hny).1 with ⟨w, hw, rfl⟩
    refine ⟨-(u * w), O5Order12.neg_mem (O5Order12.mul_mem hu hw), ?_⟩
    calc (u * fvJ (-5)) * (fvJ (-5) * w)
        = u * (fvJ (-5) * fvJ (-5)) * w := by simp only [mul_assoc]
      _ = u * ((-5 : ℚ) • (1 : ℍ[ℚ, -3, -5])) * w := by rw [hb_sq]
      _ = (5 : ℚ) • (-(u * w)) := by
          simp only [neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_one, smul_neg]
  rcases o5_mod5_counts with ⟨hc52_0, hc52_1, hc12_0, hc12_1⟩
  exact ⟨b5LinComb52_injective, b5LinComb12_injective,
    ⟨O5Order52, O5Order12, rfl, rfl, o5Order52_isIntegral, o5Order12_isIntegral,
      o5Order52_maximal, o5Order12_maximal, hb52, hb12, hb_sq, o5_p5_52_iff, o5_p5_12_iff,
      hsq52, hsq12, o5_normalizers⟩,
    b5Gram52_det, b5Gram12_det,
    fun v => ⟨o5Nrd52Int v, qNrd_b5LinComb52 v⟩,
    fun v => ⟨o5Nrd12Int v, qNrd_b5LinComb12 v⟩,
    hc52_0, hc52_1, hc12_0, hc12_1, by decide⟩

/-! ### 4. Truncated Tetrahedron `G_12` Quotient, Exact `12 × 12` `charpoly` & Minimal Polynomial (`thm:noborel`, `NEG-M18`) -/

/-- Decidable adjacency of the `12`-vertex Truncated Tetrahedron `G_12 = Y / ⟨g_2⟩`. -/
def g12AdjBool (u v : Fin 12) : Bool :=
  ((u.val + 1) % 12 == v.val) ||
  ((v.val + 1) % 12 == u.val) ||
  ((5 * (u.val + 10)) % 12 == v.val)

/-- Truncated Tetrahedron `G_12 = Cay(A_4, {s, r, r⁻¹})` as a canonical Mathlib4 `SimpleGraph (Fin 12)`. -/
def truncTetGraph : SimpleGraph (Fin 12) where
  Adj u v := g12AdjBool u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 12, g12AdjBool u v = true → g12AdjBool v u = true := by decide
    exact h⟩
  loopless := ⟨by
    have h : ∀ u : Fin 12, g12AdjBool u u ≠ true := by decide
    exact h⟩

instance : DecidableRel truncTetGraph.Adj := fun u v =>
  decidable_of_iff (g12AdjBool u v = true) Iff.rfl

/-- Bipartite-double quotient projection `Y = GP(12, 5) → G_12 = Y / ⟨g_2⟩`
    identifying `u_r ~ v_{(5r+2) mod 12}`. -/
def nauruToG12 (v : Fin 24) : Fin 12 :=
  if h : v.val < 12 then ⟨v.val, h⟩
  else ⟨(5 * (v.val - 12 + 10)) % 12, Nat.mod_lt _ (by decide)⟩

/-- `nauruToG12` is invariant under `g_2`, `2`-to-`1` onto `Fin 12`, and maps `nauruGraph` edges
    onto `truncTetGraph` edges (which is `3`-regular). -/
theorem nauru_bipartite_double_of_G12 :
    truncTetGraph.IsRegularOfDegree 3 ∧
    (∀ v : Fin 24, nauruToG12 (nauruInvG 2 v) = nauruToG12 v) ∧
    (∀ u v : Fin 24, nauruGraph.Adj u v → truncTetGraph.Adj (nauruToG12 u) (nauruToG12 v)) ∧
    (∀ x y : Fin 12, truncTetGraph.Adj x y ↔
      ∃ u v : Fin 24, nauruToG12 u = x ∧ nauruToG12 v = y ∧ nauruGraph.Adj u v) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro v
  have hdeg : truncTetGraph.degree v =
      (Finset.univ.filter (fun w : Fin 12 => g12AdjBool v w = true)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, truncTetGraph]
  rw [hdeg]
  revert v; decide

private def g12EigsList : List ℤ := [3, 2, 2, 2, 0, 0, -1, -1, -1, -2, -2, -2]
private def g12EigFn (i : Fin 12) : ℤ := g12EigsList.getD i.val 0

private def g12VList : List (List ℤ) := [
  [1, -2, -2, 4, 0, 1, -1, -1, -1, 0, 0, -1],
  [1, -1, -3, 3, 1, 0, 1, 0, 0, -1, 0, 0],
  [1, -3, -1, 3, -1, -1, 0, 1, 0, 1, 0, 1],
  [1, -3, 3, -1, -1, -1, 0, 0, 1, -1, 0, -1],
  [1, -2, 4, -2, 1, 0, -1, -1, -1, 0, -1, 0],
  [1, -1, 3, -3, 0, 1, 1, 0, 0, 1, 1, 1],
  [1, 3, -1, -3, 0, 1, 0, 1, 0, -1, -1, -1],
  [1, 3, -3, -1, 1, 0, 0, 0, 1, 1, 0, 0],
  [1, 4, -2, -2, -1, -1, -1, -1, -1, 0, 1, 1],
  [1, 2, 0, 0, -1, -1, 1, 0, 0, 0, -1, -1],
  [1, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0],
  [1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1]
]

private def g12WList : List (List ℤ) := [
  [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4],
  [-1, -3, -4, -4, -1, -3, -1, -1, 2, 6, 5, 5],
  [-1, -4, -3, -1, 2, -1, -3, -4, -1, 5, 6, 5],
  [2, -1, -1, -3, -1, -4, -4, -3, -1, 5, 5, 6],
  [-4, 8, -4, -4, 8, -4, -4, 8, -4, -4, 8, -4],
  [8, -4, -4, -4, -4, 8, 8, -4, -4, -4, -4, 8],
  [-4, 12, -4, -4, -4, 12, -4, -4, -4, 12, -4, -4],
  [-4, -4, 12, -4, -4, -4, 12, -4, -4, -4, 12, -4],
  [-4, -4, -4, 12, -4, -4, -4, 12, -4, -4, -4, 12],
  [6, -12, 6, -6, 0, 6, -6, 12, -6, 6, 0, -6],
  [6, 0, -6, 6, -12, 6, -6, 0, 6, -6, 12, -6],
  [-12, 6, 6, -6, 6, 0, 0, -6, 6, -6, -6, 12]
]

private def g12AdjLit : List (List ℤ) := [
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0]
]
private def g12DiagLit : List (List ℤ) := [
  [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]
]
private def g12Eye12ScaledLit : List (List ℤ) := [
  [48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48]
]
private def g12VListT : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [-2, -1, -3, -3, -2, -1, 3, 3, 4, 2, 0, 0],
  [-2, -3, -1, 3, 4, 3, -1, -3, -2, 0, 2, 0],
  [4, 3, 3, -1, -2, -3, -3, -1, -2, 0, 0, 2],
  [0, 1, -1, -1, 1, 0, 0, 1, -1, -1, 1, 0],
  [1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1],
  [-1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0],
  [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
  [-1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1],
  [0, -1, 1, -1, 0, 1, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1, -1, 0, 1, -1, 1, 0],
  [-1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1]
]
private def g12WListT : List (List ℤ) := [
  [4, -1, -1, 2, -4, 8, -4, -4, -4, 6, 6, -12],
  [4, -3, -4, -1, 8, -4, 12, -4, -4, -12, 0, 6],
  [4, -4, -3, -1, -4, -4, -4, 12, -4, 6, -6, 6],
  [4, -4, -1, -3, -4, -4, -4, -4, 12, -6, 6, -6],
  [4, -1, 2, -1, 8, -4, -4, -4, -4, 0, -12, 6],
  [4, -3, -1, -4, -4, 8, 12, -4, -4, 6, 6, 0],
  [4, -1, -3, -4, -4, 8, -4, 12, -4, -6, -6, 0],
  [4, -1, -4, -3, 8, -4, -4, -4, 12, 12, 0, -6],
  [4, 2, -1, -1, -4, -4, -4, -4, -4, -6, 6, 6],
  [4, 6, 5, 5, -4, -4, 12, -4, -4, 6, -6, -6],
  [4, 5, 6, 5, 8, -4, -4, 12, -4, 0, 12, -6],
  [4, 5, 5, 6, -4, 8, -4, -4, 12, -6, -6, 12]
]
private def g12AVLit : List (List ℤ) := [
  [3, -4, -4, 8, 0, 0, 1, 1, 1, 0, 0, 2],
  [3, -2, -6, 6, 0, 0, -1, 0, 0, 2, 0, 0],
  [3, -6, -2, 6, 0, 0, 0, -1, 0, -2, 0, -2],
  [3, -6, 6, -2, 0, 0, 0, 0, -1, 2, 0, 2],
  [3, -4, 8, -4, 0, 0, 1, 1, 1, 0, 2, 0],
  [3, -2, 6, -6, 0, 0, -1, 0, 0, -2, -2, -2],
  [3, 6, -2, -6, 0, 0, 0, -1, 0, 2, 2, 2],
  [3, 6, -6, -2, 0, 0, 0, 0, -1, -2, 0, 0],
  [3, 8, -4, -4, 0, 0, 1, 1, 1, 0, -2, -2],
  [3, 4, 0, 0, 0, 0, -1, 0, 0, 0, 2, 2],
  [3, 0, 4, 0, 0, 0, 0, -1, 0, 0, -2, 0],
  [3, 0, 0, 4, 0, 0, 0, 0, -1, 0, 0, -2]
]

private lemma g12Adj_eq_ofListMat :
    truncTetGraph.adjMatrix ℤ = ofListMat 12 g12AdjLit := by
  have hmk : mkListMat 12 (fun i j => if g12AdjBool i j then (1 : ℤ) else 0) = g12AdjLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  simp only [truncTetGraph, Matrix.of_apply]
  by_cases h : g12AdjBool i j = true <;> simp [h]

private lemma g12Diag_eq_ofListMat :
    Matrix.diagonal g12EigFn = ofListMat 12 g12DiagLit := by
  have hmk : mkListMat 12 (fun i j => if i = j then g12EigFn i else 0) = g12DiagLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.diagonal_apply]

private lemma g12Eye12Scaled_eq :
    (48 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) = ofListMat 12 g12Eye12ScaledLit := by
  have hmk : mkListMat 12 (fun i j => if i = j then (48 : ℤ) else 0) = g12Eye12ScaledLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.one_apply]

private lemma g12_AV_eq_VD :
    truncTetGraph.adjMatrix ℤ * ofListMat 12 g12VList =
      ofListMat 12 g12VList * Matrix.diagonal g12EigFn := by
  rw [g12Adj_eq_ofListMat, g12Diag_eq_ofListMat]
  have hL : ofListMat 12 g12AdjLit * ofListMat 12 g12VList = ofListMat 12 g12AVLit :=
    ofListMat_mul_eq_of_listMulT 12 g12AdjLit g12VList g12VListT g12AVLit rfl rfl rfl rfl
  have hR : ofListMat 12 g12VList * ofListMat 12 g12DiagLit = ofListMat 12 g12AVLit :=
    ofListMat_mul_eq_of_listMulT 12 g12VList g12DiagLit g12DiagLit g12AVLit rfl rfl rfl rfl
  rw [hL, hR]

private lemma g12_VW_eq_48 :
    ofListMat 12 g12VList * ofListMat 12 g12WList =
      (48 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  rw [g12Eye12Scaled_eq]
  exact ofListMat_mul_eq_of_listMulT 12 g12VList g12WList g12WListT g12Eye12ScaledLit
    rfl rfl rfl rfl

private lemma g12_WV_eq_48 :
    ofListMat 12 g12WList * ofListMat 12 g12VList =
      (48 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  rw [g12Eye12Scaled_eq]
  exact ofListMat_mul_eq_of_listMulT 12 g12WList g12VList g12VListT g12Eye12ScaledLit
    rfl rfl rfl rfl

/-- Theorem 6.2 (`thm:noborel`, `NEG-M18` spectral core): Exact `12 × 12` characteristic
    polynomial of the Truncated Tetrahedron `G_12 = Y / ⟨g_2⟩` over `ℤ`:
    `(X - 3)(X - 2)^3 X^2 (X + 1)^3 (X + 2)^3`, and exact minimal polynomial annihilation
    `A (A - 3I)(A + I)(A^2 - 4I) = 0`. -/
theorem truncTetGraph_charpoly_and_minpoly :
    (truncTetGraph.adjMatrix ℤ).charpoly =
      (X - C 3) * (X - C 2) ^ 3 * X ^ 2 * (X + C 1) ^ 3 * (X + C 2) ^ 3 ∧
    let A := truncTetGraph.adjMatrix ℤ
    A * (A - (3 : ℤ) • 1) * (A + 1) * (A * A - (4 : ℤ) • 1) = 0 := by
  constructor
  · rw [charpoly_eq_of_scaled_similarity (truncTetGraph.adjMatrix ℤ) (Matrix.diagonal g12EigFn)
      (ofListMat 12 g12VList) (ofListMat 12 g12WList) 48 (by decide)
      g12_AV_eq_VD g12_VW_eq_48 g12_WV_eq_48]
    rw [Matrix.charpoly_diagonal]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, g12EigFn, g12EigsList,
      List.getD, Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, map_neg, map_zero, map_one, map_ofNat, sub_neg_eq_add, sub_zero, mul_one]
    generalize (X - 3 : ℤ[X]) = p3m
    generalize (X - 2 : ℤ[X]) = p2m
    generalize (X + 2 : ℤ[X]) = p2p
    generalize (X + 1 : ℤ[X]) = p1p
    generalize (X : ℤ[X]) = px
    ring
  · intro A
    let D := Matrix.diagonal g12EigFn
    let V := ofListMat 12 g12VList
    let W := ofListMat 12 g12WList
    let P := A * (A - (3 : ℤ) • 1) * (A + 1) * (A * A - (4 : ℤ) • 1)
    have hD_ann : D * (D - (3 : ℤ) • 1) * (D + 1) * (D * D - (4 : ℤ) • 1) = 0 := by
      have hsm : ∀ c : ℤ, c • (1 : Matrix (Fin 12) (Fin 12) ℤ) = Matrix.diagonal (fun _ => c) := by
        intro c; ext i j; by_cases hij : i = j <;> simp [hij]
      have h1 : (1 : Matrix (Fin 12) (Fin 12) ℤ) = Matrix.diagonal (fun _ => (1 : ℤ)) :=
        Matrix.diagonal_one.symm
      rw [hsm 3, hsm 4, h1]
      simp only [D, Matrix.diagonal_sub, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
        revert i; decide
      · simp only [Matrix.diagonal_apply_ne _ hij, Matrix.zero_apply]
    have hAV : A * V = V * D := g12_AV_eq_VD
    have hP : P * V = V * (D * (D - (3 : ℤ) • 1) * (D + 1) * (D * D - (4 : ℤ) • 1)) := by
      have h1 : (A - (3 : ℤ) • 1) * V = V * (D - (3 : ℤ) • 1) := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hAV]
      have h2 : (A + 1) * V = V * (D + 1) := by
        simp only [add_mul, mul_add, one_mul, mul_one, hAV]
      have h3 : (A * A - (4 : ℤ) • 1) * V = V * (D * D - (4 : ℤ) • 1) := by
        simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
        rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hAV, Matrix.mul_assoc]
      calc P * V
          = A * (A - (3 : ℤ) • 1) * (A + 1) * ((A * A - (4 : ℤ) • 1) * V) := by simp only [P, Matrix.mul_assoc]
        _ = A * (A - (3 : ℤ) • 1) * ((A + 1) * V) * (D * D - (4 : ℤ) • 1) := by rw [h3]; simp only [Matrix.mul_assoc]
        _ = A * ((A - (3 : ℤ) • 1) * V) * (D + 1) * (D * D - (4 : ℤ) • 1) := by rw [h2]; simp only [Matrix.mul_assoc]
        _ = (A * V) * (D - (3 : ℤ) • 1) * (D + 1) * (D * D - (4 : ℤ) • 1) := by rw [h1]; simp only [Matrix.mul_assoc]
        _ = V * (D * (D - (3 : ℤ) • 1) * (D + 1) * (D * D - (4 : ℤ) • 1)) := by rw [hAV]; simp only [Matrix.mul_assoc]
    have h48 : (48 : ℤ) • P = 0 := by
      have hVW : V * W = (48 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := g12_VW_eq_48
      calc (48 : ℤ) • P
          = P * ((48 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) := by rw [Matrix.mul_smul, mul_one]
        _ = (P * V) * W := by rw [← hVW, ← Matrix.mul_assoc]
        _ = (V * (D * (D - (3 : ℤ) • 1) * (D + 1) * (D * D - (4 : ℤ) • 1))) * W := by rw [hP]
        _ = 0 := by rw [hD_ann, mul_zero, zero_mul]
    ext i j
    have hij : 48 * P i j = 0 := by
      have h := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℤ => M i j) h48
      simpa only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] using h
    change P i j = 0
    omega

end MorpheusPC2.CongruenceTwinDuality
