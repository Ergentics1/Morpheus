module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Canonical Finite Group Orders (`MorpheusMathlib.GroupOrders`)

Proves genuine Mathlib4 group-order theorems for the symmetry groups governing
Paper #15 (`PC-VIII`, `hexagon:2612.00249v1`):
- `|GL_3(𝔽_2)| = 168` (`Nat.card (GL (Fin 3) (ZMod 2)) = 168`)
- `|AGL_3(2)| = 1344` (`Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) = 1344`)
- `5 ∤ |GL_3(𝔽_2)|` and `5 ∤ |AGL_3(2)|`
- `|A_7| = 2520`, `|A_8| = 20160`, and `|S_8| = 40320`
-/

@[expose] public section

namespace MorpheusMathlib.GroupOrders

/-- Canonical group order `|GL_3(𝔽_2)| = 168`. -/
theorem card_GL3_ZMod2 : Nat.card (GL (Fin 3) (ZMod 2)) = 168 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Matrix.card_GL_field]
  simp [Fin.prod_univ_three]

/-- Equivalence between affine automorphisms of `k^n` and `(translation, linear equiv)`. -/
noncomputable def affineEquivProdLinearEquiv (k : Type*) [Field k] (n : ℕ) :
    ((Fin n → k) ≃ᵃ[k] (Fin n → k)) ≃ (Fin n → k) × ((Fin n → k) ≃ₗ[k] (Fin n → k)) where
  toFun e := (e 0, e.linear)
  invFun p := p.2.toAffineEquiv.trans (AffineEquiv.vaddConst k p.1)
  left_inv e := by
    apply AffineEquiv.ext
    intro x
    have h := e.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    change e.linear x + e 0 = e x
    exact h.symm
  right_inv p := by
    rcases p with ⟨t, L⟩
    apply Prod.ext
    · change L 0 + t = t
      simp
    · apply LinearEquiv.ext
      intro x
      rfl

/-- Equivalence between linear automorphisms of `k^n` and `GL_n(k)`. -/
noncomputable def linearEquivEquivGL (k : Type*) [Field k] (n : ℕ) :
    ((Fin n → k) ≃ₗ[k] (Fin n → k)) ≃ GL (Fin n) k :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin n → k)).symm.toEquiv.trans
    (Matrix.GeneralLinearGroup.toLin.symm.toEquiv)

/-- Canonical group order `|AGL_3(2)| = |Aff(𝔽_2^3)| = 8 * 168 = 1344`. -/
theorem card_AGL3_2 :
    Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) = 1344 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq :
      ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) ≃
        (Fin 3 → ZMod 2) × GL (Fin 3) (ZMod 2) :=
    (affineEquivProdLinearEquiv (ZMod 2) 3).trans
      (Equiv.prodCongr (Equiv.refl _) (linearEquivEquivGL (ZMod 2) 3))
  rw [Nat.card_congr heq, Nat.card_prod, card_GL3_ZMod2]
  have hvec : Nat.card (Fin 3 → ZMod 2) = 8 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rfl
  rw [hvec]

/-- `5 ∤ |GL_3(𝔽_2)| = 168` (blocks any `5`-cycle Galois group from embedding in `GL_3(𝔽_2)`). -/
theorem not_five_dvd_card_GL3_ZMod2 : ¬ (5 ∣ Nat.card (GL (Fin 3) (ZMod 2))) := by
  rw [card_GL3_ZMod2]
  decide

/-- `5 ∤ |AGL_3(2)| = 1344` (blocks any `5`-cycle Galois group from embedding in `AGL_3(2)`). -/
theorem not_five_dvd_card_AGL3_2 :
    ¬ (5 ∣ Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))) := by
  rw [card_AGL3_2]
  decide

/-- Canonical group order `|A_7| = 2520`, which IS divisible by `5`. -/
theorem card_A7_and_five_dvd :
    Fintype.card (alternatingGroup (Fin 7)) = 2520 ∧
    5 ∣ Fintype.card (alternatingGroup (Fin 7)) := by
  rw [card_alternatingGroup, Fintype.card_fin]
  decide

/-- Canonical group orders `|A_8| = 20160` and `|S_8| = 40320`. -/
theorem card_A8_and_S8 :
    Fintype.card (alternatingGroup (Fin 8)) = 20160 ∧
    Fintype.card (Equiv.Perm (Fin 8)) = 40320 := by
  rw [card_alternatingGroup, Fintype.card_perm, Fintype.card_fin]
  decide

end MorpheusMathlib.GroupOrders

end
