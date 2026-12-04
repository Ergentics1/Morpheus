module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic

/-!
# Morpheus Paper #08 (`PC-II`) — Universal Linear-Algebra & Smith Normal Form Foundations

Reusable Tier F1 theorems on Mathlib4's canonical `Matrix`, `LinearMap.range`, `AddEquiv`,
`ZMod`, `Matrix.charpoly`, and `Matrix.det` types:
1. **Unimodular Smith Normal Form Cokernel Theorem** (`cokernel_equiv_pi_zmod_of_unimodular` &
   `natCard_cokernel_of_unimodular`): if `U, V ∈ GL_n(ℤ)` satisfy `U * L * V = diag(d_i)` with
   `d_i > 0`, then the literal cokernel `(Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin` is isomorphic
   as an additive group (`≃+`) to `(i : Fin n) → ZMod (d i)` and has exact cardinality `∏ i, d i`.
2. **Scaled Rational Similarity Invariance** (`charpoly_eq_of_scaled_similarity` &
   `ihara_det_eq_of_scaled_similarity`): if `A, B, V, W : Matrix (Fin n) (Fin n) ℤ` satisfy
   `A * V = V * B`, `V * W = d • 1`, `W * V = d • 1` (`d ≠ 0`), then `A.charpoly = B.charpoly`
   in `Polynomial ℤ` AND for every `q : ℤ`, the Bass–Ihara determinant polynomial
   `det((1 : Matrix _ _ (Polynomial ℤ)) - X • A.map C + (C q * X ^ 2) • 1)` equals the
   corresponding determinant for `B` in `Polynomial ℤ`!
3. **Pure-Kernel `List (List ℤ)` Matrix Multiplication Bridge** (`ofListMat_mul_eq_of_listMul`):
   bridges fast list-based `rfl` matrix verification directly to Mathlib4 `Matrix (Fin n) (Fin n) ℤ`.

License: MIT.
-/

@[expose] public section

namespace MorpheusPC2.SpectralSNF

open Polynomial Matrix

/-! ### 1. Universal Unimodular Smith Normal Form Cokernel Isomorphism -/

/-- The canonical surjective additive homomorphism `(Fin n → ℤ) →+ ((i : Fin n) → ZMod (d i))`. -/
private def projZMod {n : ℕ} (d : Fin n → ℕ) :
    (Fin n → ℤ) →+ ((i : Fin n) → ZMod (d i)) where
  toFun x i := (x i : ZMod (d i))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma projZMod_surjective {n : ℕ} (d : Fin n → ℕ) :
    Function.Surjective (projZMod d) := by
  intro y
  have h : ∀ i : Fin n, ∃ z : ℤ, (z : ZMod (d i)) = y i := fun i =>
    ZMod.intCast_surjective (y i)
  choose x hx using h
  exact ⟨x, funext hx⟩

private lemma projZMod_ker_eq_range_diag {n : ℕ} (d : Fin n → ℕ) :
    (projZMod d).ker = (LinearMap.range (Matrix.diagonal (fun i => (d i : ℤ))).mulVecLin).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    Matrix.mulVecLin_apply]
  constructor
  · intro hx
    have hdvd : ∀ i : Fin n, (d i : ℤ) ∣ x i := by
      intro i
      have hi : (x i : ZMod (d i)) = 0 := congrFun hx i
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (d i)).mp hi
    choose y hy using hdvd
    refine ⟨y, funext fun i => ?_⟩
    simp only [Matrix.mulVec_diagonal]
    exact (hy i).symm
  · rintro ⟨y, rfl⟩
    ext i
    simp [projZMod, Matrix.mulVec_diagonal]

/-- **Universal Unimodular Smith Normal Form Cokernel Theorem (`Tier F1`):**
    For ANY `n × n` integer matrix `L` and unimodular `U, V` (`U * Uinv = Uinv * U = 1`,
    `V * Vinv = Vinv * V = 1`) with `U * L * V = diagonal (d ·)`, the literal Mathlib4 cokernel
    `(Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin` is isomorphic (`≃+`) to `(i : Fin n) → ZMod (d i)`. -/
theorem cokernel_equiv_pi_zmod_of_unimodular {n : ℕ}
    (L U Uinv V Vinv : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ)
    (hU1 : U * Uinv = 1) (hU2 : Uinv * U = 1)
    (hV1 : V * Vinv = 1) (_hV2 : Vinv * V = 1)
    (hSNF : U * L * V = Matrix.diagonal (fun i => (d i : ℤ))) :
    Nonempty (((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) ≃+ ((i : Fin n) → ZMod (d i))) := by
  let φ : (Fin n → ℤ) →+ ((i : Fin n) → ZMod (d i)) :=
    (projZMod d).comp U.mulVecLin.toAddMonoidHom
  have hsurj : Function.Surjective φ := by
    intro y
    rcases projZMod_surjective d y with ⟨z, rfl⟩
    refine ⟨Uinv.mulVec z, ?_⟩
    simp only [φ, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hker : φ.ker = (LinearMap.range L.mulVecLin).toAddSubgroup := by
    ext x
    change U.mulVec x ∈ (projZMod d).ker ↔ x ∈ LinearMap.range L.mulVecLin
    rw [projZMod_ker_eq_range_diag, Submodule.mem_toAddSubgroup, LinearMap.mem_range, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨V.mulVec y, ?_⟩
      have h1 : (U * L * V).mulVec y = U.mulVec x := by
        simpa [hSNF, Matrix.mulVecLin_apply] using hy
      have h2 : U.mulVec (L.mulVec (V.mulVec y)) = U.mulVec x := by
        simpa [Matrix.mul_assoc, Matrix.mulVec_mulVec] using h1
      calc L.mulVecLin (V *ᵥ y)
          = (1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ (L *ᵥ (V *ᵥ y)) := (Matrix.one_mulVec _).symm
        _ = (Uinv * U) *ᵥ (L *ᵥ (V *ᵥ y)) := by rw [hU2]
        _ = Uinv *ᵥ (U *ᵥ (L *ᵥ (V *ᵥ y))) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Uinv *ᵥ (U *ᵥ x) := by rw [h2]
        _ = x := by rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    · rintro ⟨w, hw⟩
      refine ⟨Vinv.mulVec w, ?_⟩
      simp only [Matrix.mulVecLin_apply] at hw ⊢
      calc Matrix.diagonal (fun i => (d i : ℤ)) *ᵥ (Vinv *ᵥ w)
          = (U * L * V) *ᵥ (Vinv *ᵥ w) := by rw [← hSNF]
        _ = U *ᵥ (L *ᵥ ((V * Vinv) *ᵥ w)) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = U *ᵥ (L *ᵥ w) := by rw [hV1, Matrix.one_mulVec]
        _ = U *ᵥ x := by rw [hw]
  have heq : (LinearMap.range L.mulVecLin).toAddSubgroup = φ.ker := hker.symm
  let e1 : ((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) ≃+
      ((Fin n → ℤ) ⧸ (LinearMap.range L.mulVecLin).toAddSubgroup) := AddEquiv.refl _
  let e2 : ((Fin n → ℤ) ⧸ (LinearMap.range L.mulVecLin).toAddSubgroup) ≃+ ((Fin n → ℤ) ⧸ φ.ker) :=
    QuotientAddGroup.quotientAddEquivOfEq heq
  let e3 : ((Fin n → ℤ) ⧸ φ.ker) ≃+ ((i : Fin n) → ZMod (d i)) :=
    QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
  exact ⟨(e1.trans e2).trans e3⟩

/-- **Exact Cokernel Cardinality from Unimodular Smith Normal Form (`Tier F1`):**
    Under the hypotheses of `cokernel_equiv_pi_zmod_of_unimodular` with `∀ i, d i ≠ 0`,
    `Nat.card ((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) = ∏ i, d i`. -/
theorem natCard_cokernel_of_unimodular {n : ℕ}
    (L U Uinv V Vinv : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ)
    (hd : ∀ i, d i ≠ 0)
    (hU1 : U * Uinv = 1) (hU2 : Uinv * U = 1)
    (hV1 : V * Vinv = 1) (hV2 : Vinv * V = 1)
    (hSNF : U * L * V = Matrix.diagonal (fun i => (d i : ℤ))) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) = ∏ i : Fin n, d i := by
  have : ∀ i : Fin n, NeZero (d i) := fun i => ⟨hd i⟩
  rcases cokernel_equiv_pi_zmod_of_unimodular L U Uinv V Vinv d hU1 hU2 hV1 hV2 hSNF with ⟨e⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [ZMod.card]

/-! ### 2. Universal Scaled Rational Similarity for `Matrix.charpoly` & Bass–Ihara Determinant -/

/-- Ring homomorphism lifting `Matrix (Fin n) (Fin n) ℤ` to `Matrix (Fin n) (Fin n) ℚ`. -/
private def toRatHom (n : ℕ) : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
  (Int.castRingHom ℚ).mapMatrix

private lemma toRatHom_smul {n : ℕ} (c : ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    toRatHom n (c • M) = (c : ℚ) • toRatHom n M := by
  ext i j
  change ((c * M i j : ℤ) : ℚ) = (c : ℚ) * (M i j : ℚ)
  push_cast
  rfl

/-- **Universal Scaled Similarity Theorem for `Matrix.charpoly` (`Tier F1`):**
    If `A * V = V * B`, `V * W = d • 1`, `W * V = d • 1` with `d ≠ 0` over `ℤ`, then
    `A.charpoly = B.charpoly` identically in `Polynomial ℤ`! -/
theorem charpoly_eq_of_scaled_similarity {n : ℕ}
    (A B V W : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hAV : A * V = V * B) (hVW : V * W = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hWV : W * V = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    A.charpoly = B.charpoly := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  let Vq : Matrix (Fin n) (Fin n) ℚ := toRatHom n V
  let Wq : Matrix (Fin n) (Fin n) ℚ := (d : ℚ)⁻¹ • toRatHom n W
  have hVWq : Vq * Wq = 1 := by
    have h1 : toRatHom n V * toRatHom n W = (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      have h := congrArg (toRatHom n) hVW
      rw [map_mul, toRatHom_smul, map_one] at h
      exact h
    simp only [Vq, Wq, Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hdq, one_smul]
  have hWVq : Wq * Vq = 1 := by
    have h1 : toRatHom n W * toRatHom n V = (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      have h := congrArg (toRatHom n) hWV
      rw [map_mul, toRatHom_smul, map_one] at h
      exact h
    simp only [Vq, Wq, Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ hdq, one_smul]
  have hAVq : toRatHom n A * Vq = Vq * toRatHom n B := by
    have h := congrArg (toRatHom n) hAV
    rw [map_mul, map_mul] at h
    exact h
  have hconj : toRatHom n A = Vq * toRatHom n B * Wq := by
    calc toRatHom n A = toRatHom n A * (Vq * Wq) := by rw [hVWq, mul_one]
      _ = (toRatHom n A * Vq) * Wq := by rw [Matrix.mul_assoc]
      _ = Vq * toRatHom n B * Wq := by rw [hAVq]
  have hchar_q : (toRatHom n A).charpoly = (toRatHom n B).charpoly := by
    rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWVq, one_mul]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hA_map : A.charpoly.map (Int.castRingHom ℚ) = (toRatHom n A).charpoly := by
    simpa [toRatHom, RingHom.mapMatrix_apply] using (Matrix.charpoly_map A (Int.castRingHom ℚ)).symm
  have hB_map : B.charpoly.map (Int.castRingHom ℚ) = (toRatHom n B).charpoly := by
    simpa [toRatHom, RingHom.mapMatrix_apply] using (Matrix.charpoly_map B (Int.castRingHom ℚ)).symm
  rw [hA_map, hB_map]
  exact hchar_q

/-- Bass–Ihara deformed matrix `I - X • A + q X^2 • I` over `Polynomial R`. -/
noncomputable def iharaMatrix {n : ℕ} {R : Type*} [CommRing R] (q : R)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (Polynomial R) :=
  (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • (Polynomial.C : R →+* Polynomial R).mapMatrix A +
    (Polynomial.C q * Polynomial.X ^ 2) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))

/-- **Universal Bass–Ihara Determinant Similarity Law (`Tier F1`):**
    Under scaled integer similarity `A * V = V * B`, `V * W = W * V = d • 1` (`d ≠ 0`),
    `det(I - X A + q X^2 I) = det(I - X B + q X^2 I)` identically in `Polynomial ℤ`! -/
theorem ihara_det_eq_of_scaled_similarity {n : ℕ} (q : ℤ)
    (A B V W : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hAV : A * V = V * B) (hVW : V * W = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (_hWV : W * V = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (iharaMatrix q A).det = (iharaMatrix q B).det := by
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hVWq : toRatHom n V * ((d : ℚ)⁻¹ • toRatHom n W) = 1 := by
    have h1 : toRatHom n V * toRatHom n W = (d : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
      have h := congrArg (toRatHom n) hVW
      rw [map_mul, toRatHom_smul, map_one] at h
      exact h
    simp only [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hdq, one_smul]
  let Cm := (Polynomial.C : ℚ →+* Polynomial ℚ).mapMatrix (m := Fin n)
  let Vp : Matrix (Fin n) (Fin n) (Polynomial ℚ) := Cm (toRatHom n V)
  let Wp : Matrix (Fin n) (Fin n) (Polynomial ℚ) := Cm ((d : ℚ)⁻¹ • toRatHom n W)
  have hVWp : Vp * Wp = 1 := by
    simp only [Vp, Wp, ← map_mul, hVWq, map_one]
  have hAVq : toRatHom n A * toRatHom n V = toRatHom n V * toRatHom n B := by
    have h := congrArg (toRatHom n) hAV
    rw [map_mul, map_mul] at h
    exact h
  have hAVp : Cm (toRatHom n A) * Vp = Vp * Cm (toRatHom n B) := by
    simp only [Vp, ← map_mul, hAVq]
  have hIhara_conj : iharaMatrix (q : ℚ) (toRatHom n A) * Vp =
      Vp * iharaMatrix (q : ℚ) (toRatHom n B) := by
    simp only [iharaMatrix, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    change Vp - Polynomial.X • (Cm (toRatHom n A) * Vp) + (Polynomial.C (q : ℚ) * Polynomial.X ^ 2) • Vp =
      Vp - Polynomial.X • (Vp * Cm (toRatHom n B)) + (Polynomial.C (q : ℚ) * Polynomial.X ^ 2) • Vp
    rw [hAVp]
  have hIhara_eq : iharaMatrix (q : ℚ) (toRatHom n A) =
      Vp * iharaMatrix (q : ℚ) (toRatHom n B) * Wp := by
    calc iharaMatrix (q : ℚ) (toRatHom n A)
        = iharaMatrix (q : ℚ) (toRatHom n A) * (Vp * Wp) := by rw [hVWp, mul_one]
      _ = (iharaMatrix (q : ℚ) (toRatHom n A) * Vp) * Wp := by rw [Matrix.mul_assoc]
      _ = Vp * iharaMatrix (q : ℚ) (toRatHom n B) * Wp := by rw [hIhara_conj]
  have hdet_q : (iharaMatrix (q : ℚ) (toRatHom n A)).det = (iharaMatrix (q : ℚ) (toRatHom n B)).det := by
    rw [hIhara_eq, Matrix.det_mul, Matrix.det_mul]
    have hdetVW : Vp.det * Wp.det = 1 := by rw [← Matrix.det_mul, hVWp, Matrix.det_one]
    calc Vp.det * (iharaMatrix (q : ℚ) (toRatHom n B)).det * Wp.det
        = (Vp.det * Wp.det) * (iharaMatrix (q : ℚ) (toRatHom n B)).det := by ring
      _ = (iharaMatrix (q : ℚ) (toRatHom n B)).det := by rw [hdetVW, one_mul]
  let φ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hφ_inj : Function.Injective φ :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hmap_ihara : ∀ M : Matrix (Fin n) (Fin n) ℤ,
      φ.mapMatrix (iharaMatrix q M) = iharaMatrix (q : ℚ) (toRatHom n M) := by
    intro M
    ext i j
    simp only [iharaMatrix, toRatHom, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      φ, Polynomial.coe_mapRingHom]
    split_ifs <;> simp
  apply hφ_inj
  rw [RingHom.map_det φ (iharaMatrix q A), RingHom.map_det φ (iharaMatrix q B),
    hmap_ihara A, hmap_ihara B]
  exact hdet_q

/-- Bass–Ihara determinant of a diagonal matrix `diagonal lam` equals `∏ i, (1 - lam_i X + q X^2)`. -/
theorem ihara_det_diagonal {n : ℕ} {R : Type*} [CommRing R] (q : R) (lam : Fin n → R) :
    (iharaMatrix q (Matrix.diagonal lam)).det =
      ∏ i : Fin n, (1 - Polynomial.C (lam i) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2) := by
  have hdiag : iharaMatrix q (Matrix.diagonal lam) =
      Matrix.diagonal (fun i =>
        1 - Polynomial.C (lam i) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [iharaMatrix, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply, Matrix.diagonal_apply_eq,
        smul_eq_mul]
      rw [mul_one, mul_comm Polynomial.X]
    · simp only [iharaMatrix, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_ne h, Matrix.map_apply, Matrix.diagonal_apply_ne _ h,
        smul_eq_mul, map_zero, mul_zero, sub_zero, add_zero]
  rw [hdiag, Matrix.det_diagonal]

/-! ### 3. Pure-Kernel `List (List ℤ)` Matrix Multiplication Bridge -/

/-- Safe entry extraction from a `List (List ℤ)` into `Matrix (Fin n) (Fin n) ℤ`. -/
def ofListMat (n : ℕ) (L : List (List ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (L.getD i.val []).getD j.val 0

/-- Construct an `n × n` `List (List ℤ)` table from an entry function `Fin n → Fin n → ℤ`. -/
def mkListMat (n : ℕ) (f : Fin n → Fin n → ℤ) : List (List ℤ) :=
  (List.finRange n).map fun i => (List.finRange n).map fun j => f i j

private lemma list_getD_eq_getElem {α : Type*} (xs : List α) (d : α) (i : ℕ) (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- Symbolic identity: `ofListMat n (mkListMat n f) = Matrix.of f` with zero `decide`. -/
theorem ofListMat_mkListMat (n : ℕ) (f : Fin n → Fin n → ℤ) :
    ofListMat n (mkListMat n f) = Matrix.of f := by
  ext i j
  have hi : i.val < (List.finRange n).length := by simp
  have hj : j.val < (List.finRange n).length := by simp
  have h1 : (List.finRange n)[i.val]? = some i := by
    rw [List.getElem?_eq_getElem hi, List.getElem_finRange]; rfl
  have h2 : (List.finRange n)[j.val]? = some j := by
    rw [List.getElem?_eq_getElem hj, List.getElem_finRange]; rfl
  simp only [ofListMat, mkListMat, Matrix.of_apply, List.getD_eq_getElem?_getD,
    List.getElem?_map, h1, h2, Option.map_some, Option.getD_some]

/-- Exact dot product of two integer lists with accumulator. -/
def listDotAcc : List ℤ → List ℤ → ℤ → ℤ
  | a :: as, b :: bs, acc => listDotAcc as bs (acc + a * b)
  | _, _, acc => acc

/-- Exact `n × n` transpose of a `List (List ℤ)` matrix via `mkListMat`. -/
def listTranspose (n : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  mkListMat n fun j i => (B.getD i.val []).getD j.val 0

/-- Fast list matrix multiplication `A * B^T` (evaluating `Bt` directly without re-transposing). -/
def listMatMulT (A Bt : List (List ℤ)) : List (List ℤ) :=
  A.map fun row => Bt.map fun col => listDotAcc row col 0

private lemma listDotAcc_eq_sum_aux (xs ys : List ℤ) (acc : ℤ) (hxy : xs.length = ys.length) :
    listDotAcc xs ys acc =
      acc + ∑ k : Fin xs.length, xs.getD k.val 0 * ys.getD k.val 0 := by
  induction xs generalizing ys acc with
  | nil =>
    cases ys with
    | nil => simp [listDotAcc]
    | cons _ _ => simp at hxy
  | cons a as ih =>
    cases ys with
    | nil => simp at hxy
    | cons b bs =>
      have hlen : as.length = bs.length := Nat.succ.inj hxy
      simp only [listDotAcc, ih bs (acc + a * b) hlen, List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      ring

/-- Soundness bridge: if `A` has `n` rows of length `n`, `listTranspose n B = Bt`, and
    `listMatMulT A Bt = C` (all verified by a single `rfl` on concrete literals!), then
    `ofListMat n A * ofListMat n B = ofListMat n C` as Mathlib4 `Matrix (Fin n) (Fin n) ℤ`. -/
theorem ofListMat_mul_eq_of_listMulT (n : ℕ) (A B Bt C : List (List ℤ))
    (hA_len : A.length = n)
    (hA_rows : A.all (fun r => r.length == n) = true)
    (hBt : listTranspose n B = Bt)
    (hMul : listMatMulT A Bt = C) :
    ofListMat n A * ofListMat n B = ofListMat n C := by
  have hA_rows' : ∀ r ∈ A, r.length = n := by
    intro r hr
    have := List.all_eq_true.mp hA_rows r hr
    exact beq_iff_eq.mp this
  have hBt_len : Bt.length = n := by
    rw [← hBt]; simp [listTranspose, mkListMat]
  have hBt_rows : ∀ c ∈ Bt, c.length = n := by
    intro c hc
    rw [← hBt] at hc
    simp only [listTranspose, mkListMat, List.mem_map] at hc
    rcases hc with ⟨_, _, rfl⟩
    simp
  have hBt_eq : ∀ i j : Fin n, (Bt.getD j.val []).getD i.val 0 = (B.getD i.val []).getD j.val 0 := by
    intro i j
    rw [← hBt]
    have hmat := congrFun (congrFun (ofListMat_mkListMat n (fun a b => (B.getD b.val []).getD a.val 0)) j) i
    simpa [listTranspose, ofListMat] using hmat
  ext i j
  rw [← hMul]
  simp only [ofListMat, Matrix.mul_apply, Matrix.of_apply, listMatMulT]
  have hi : i.val < A.length := by rw [hA_len]; exact i.isLt
  have hj : j.val < Bt.length := by rw [hBt_len]; exact j.isLt
  have hrow_eq : ((A.map fun row => Bt.map fun col => listDotAcc row col 0).getD i.val []) =
      Bt.map fun col => listDotAcc (A[i.val]'hi) col 0 := by
    rw [list_getD_eq_getElem _ _ _ (by simpa using hi), List.getElem_map]
  have hcol_eq : (Bt.map fun col => listDotAcc (A[i.val]'hi) col 0).getD j.val 0 =
      listDotAcc (A[i.val]'hi) (Bt[j.val]'hj) 0 := by
    rw [list_getD_eq_getElem _ _ _ (by simpa using hj), List.getElem_map]
  rw [hrow_eq, hcol_eq]
  have hrow_len : (A[i.val]'hi).length = n := hA_rows' _ (List.getElem_mem hi)
  have hcol_len : (Bt[j.val]'hj).length = n := hBt_rows _ (List.getElem_mem hj)
  rw [listDotAcc_eq_sum_aux _ _ 0 (hrow_len.trans hcol_len.symm), zero_add]
  have hsum : ∑ k : Fin (A[i.val]'hi).length,
      (A[i.val]'hi).getD k.val 0 * (Bt[j.val]'hj).getD k.val 0 =
      ∑ k : Fin n, (A[i.val]'hi).getD k.val 0 * (Bt[j.val]'hj).getD k.val 0 := by
    refine Fintype.sum_equiv (finCongr hrow_len) _ _ (fun k => rfl)
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hAi : A.getD i.val [] = A[i.val]'hi := list_getD_eq_getElem _ _ _ hi
  have hBj : Bt.getD j.val [] = Bt[j.val]'hj := list_getD_eq_getElem _ _ _ hj
  rw [hAi, ← hBj, hBt_eq k j]

/-! ### 4. Textbook Baker–Norine Divisorial Rank & Graph Gonality on `SimpleGraph V` -/

/-- An effective divisor `D : V → ℤ` has nonnegative chip count at every vertex. -/
def IsEffectiveDivisor {V : Type*} (D : V → ℤ) : Prop :=
  ∀ v : V, 0 ≤ D v

/-- Total degree of a divisor `D : V → ℤ` on a finite graph: `deg(D) = ∑ v, D v`. -/
def divisorDeg {V : Type*} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

/-- Discrete graph Laplacian action `(L_G f)(v) = ∑ w ∈ N_G(v), (f v - f w)`.
    Firing vertex `u` once (`f = 1_u`) transfers 1 chip from `u` to each neighbor `w ∈ N_G(u)`,
    sending `D ↦ D - L_G f`. -/
def graphLaplacianAction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (v : V) : ℤ :=
  ∑ w ∈ G.neighborFinset v, (f v - f w)

/-- Baker–Norine linear equivalence `D₁ ∼ D₂`: `D₂ = D₁ - L_G f` for some integer firing script `f : V → ℤ`. -/
def DivisorLinearlyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v : V, D₂ v = D₁ v - graphLaplacianAction G f v

/-- Baker–Norine rank `r_G(D) ≥ 1`: for every vertex `q : V`, `D` is linearly equivalent
    to an effective divisor `E` with `E q ≥ 1` (equivalently `D - (q)` is linearly equivalent
    to an effective divisor). -/
def HasPositiveDivisorRank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : V → ℤ) : Prop :=
  ∀ q : V, ∃ E : V → ℤ, IsEffectiveDivisor E ∧ DivisorLinearlyEquiv G D E ∧ 1 ≤ E q

/-- Baker–Norine divisorial graph gonality upper bound `gon(G) ≤ k`:
    existence of an effective divisor `D` of degree `k` and rank `r_G(D) ≥ 1`. -/
def HasDivisorialGonalityAtMost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℤ) : Prop :=
  ∃ D : V → ℤ, IsEffectiveDivisor D ∧ divisorDeg D = k ∧ HasPositiveDivisorRank G D

end MorpheusPC2.SpectralSNF
