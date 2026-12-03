module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Sylvester's Criterion & Hermite's Real-Root Theorem (`MorpheusMathlib.HermiteSylvester`)

Establishes two classical, completely general algebraic theorems natively over
Mathlib4's canonical types (`Matrix.PosDef`, `Matrix.det`, `Polynomial.Splits`,
`Polynomial.Separable`, `ℝ`, `ℂ`):

1. **Sylvester's Criterion** (`posDef_iff_leadingPrincipalMinors_pos`):
   A real symmetric `n × n` matrix `M` is positive definite if and only if all
   `n` of its leading principal minors are strictly positive.
2. **Exact `L D Lᵀ` Congruence Certificates** (`posDef_iff_of_ldlt`, `det_of_ldlt`):
   Given any unit-lower-triangular matrix `L` and diagonal `d` with
   `M = L * Matrix.diagonal d * Lᵀ`, we have `M.det = ∏ i, d i` and
   `M.PosDef ↔ ∀ i, 0 < d i`, enabling `O(n^3)` kernel-checked certification of
   positive definiteness and negative-index refutations without `n!`-term
   Leibniz expansion.
3. **Exact Newton–Girard Power-Sum Bridge** (`newtonPowerSum_eq_sum_pow`,
   `polyHermiteMatrix_map_eq_vandermonde`):
   Computes the exact integer power sums `S_m(f) = ∑_k x_k^m` and integer
   Hermite–Hankel matrix `H(f)_{i,j} = S_{i+j}(f)` directly from the
   coefficients of any monic polynomial `f ∈ ℤ[X]` of degree `n`, proving
   `H(f) = V(x)ᵀ * V(x)` over every commutative ring where `f` splits.
4. **Hermite's Real-Root Theorem (1856)** (`splits_real_and_separable_iff_hermiteMatrix_posDef`,
   `splits_real_and_separable_iff_leadingPrincipalMinors_pos`):
   For every monic `f ∈ ℤ[X]` of degree `n`, `f` splits into `n` distinct real
   roots over `ℝ` (`(f.map ℝ).Splits ∧ (f.map ℝ).Separable`) **if and only if**
   its Hermite matrix `H(f)` is positive definite, **if and only if** all `n`
   leading principal minors of `H(f)` are strictly positive.
-/

@[expose] public section

namespace MorpheusMathlib.HermiteSylvester

open Matrix Polynomial

-- ============================================================================
-- 1. Sylvester's Criterion for Real Symmetric Matrices
-- ============================================================================

private lemma det_map_intCast {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) :
    ((M.det : ℤ) : R) = (M.map (Int.castRingHom R)).det := by
  simpa [RingHom.mapMatrix_apply] using RingHom.map_det (Int.castRingHom R) M

private lemma fromBlocks_eq_submatrix_finSumFin {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let A : Matrix (Fin n) (Fin n) ℝ := M.submatrix (Fin.castLE (Nat.le_succ n)) (Fin.castLE (Nat.le_succ n))
    let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => M (Fin.castLE (Nat.le_succ n) i) (Fin.last n)
    let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => M (Fin.last n) (Fin.castLE (Nat.le_succ n) j)
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => M (Fin.last n) (Fin.last n)
    M.submatrix e e = Matrix.fromBlocks A B C D := by
  intro e A B C D
  have hcast : ∀ i : Fin n, Fin.castAdd 1 i = Fin.castLE (Nat.le_succ n) i :=
    fun i => Fin.ext rfl
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := Fin.ext (by simp)
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp [e, A, finSumFinEquiv_apply_left, hcast]
    | inr j =>
      fin_cases j
      simp [e, B, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast]
  | inr i =>
    fin_cases i
    cases j with
    | inl j =>
      simp [e, C, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hcast, hlast]
    | inr j =>
      fin_cases j
      simp [e, D, finSumFinEquiv_apply_right, hlast]

private lemma posDef_of_leadingPrincipalMinors_pos_aux :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      M.IsHermitian →
      (∀ (m : ℕ) (hm : m ≤ n), 0 < (M.submatrix (Fin.castLE hm) (Fin.castLE hm)).det) →
      M.PosDef
  | 0, M, hM, _ =>
    ⟨hM, fun x hx => False.elim (hx (Subsingleton.elim x 0))⟩
  | n + 1, M, hM, hminors => by
    have hMT : Mᵀ = M := hM
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let A : Matrix (Fin n) (Fin n) ℝ :=
      M.submatrix (Fin.castLE (Nat.le_succ n)) (Fin.castLE (Nat.le_succ n))
    let B : Matrix (Fin n) (Fin 1) ℝ :=
      Matrix.of fun i _ => M (Fin.castLE (Nat.le_succ n) i) (Fin.last n)
    let C : Matrix (Fin 1) (Fin n) ℝ :=
      Matrix.of fun _ j => M (Fin.last n) (Fin.castLE (Nat.le_succ n) j)
    let D : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.of fun _ _ => M (Fin.last n) (Fin.last n)
    have hA_symm : A.IsHermitian := by
      ext i j
      change M (Fin.castLE (Nat.le_succ n) j) (Fin.castLE (Nat.le_succ n) i) =
        M (Fin.castLE (Nat.le_succ n) i) (Fin.castLE (Nat.le_succ n) j)
      have := congrFun (congrFun hMT (Fin.castLE (Nat.le_succ n) i)) (Fin.castLE (Nat.le_succ n) j)
      exact this
    have hA_minors :
        ∀ (m : ℕ) (hm : m ≤ n), 0 < (A.submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
      intro m hm
      have hsub : A.submatrix (Fin.castLE hm) (Fin.castLE hm) =
          M.submatrix (Fin.castLE (Nat.le_trans hm (Nat.le_succ n)))
                      (Fin.castLE (Nat.le_trans hm (Nat.le_succ n))) := by
        ext i j; rfl
      rw [hsub]
      exact hminors m (Nat.le_trans hm (Nat.le_succ n))
    have hA_pd : A.PosDef := posDef_of_leadingPrincipalMinors_pos_aux n A hA_symm hA_minors
    have hA_det_pos : 0 < A.det := hA_pd.det_pos
    let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA_det_pos.ne')
    have hM_det_pos : 0 < M.det := by
      have hsub : M.submatrix (Fin.castLE (le_refl (n + 1))) (Fin.castLE (le_refl (n + 1))) = M := by
        ext i j; rfl
      have h := hminors (n + 1) (le_refl (n + 1))
      rwa [hsub] at h
    have hblocks : M.submatrix e e = Matrix.fromBlocks A B C D :=
      fromBlocks_eq_submatrix_finSumFin M
    have hdet_eq : M.det = A.det * (D - C * ⅟A * B).det := by
      calc M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
        _ = (Matrix.fromBlocks A B C D).det := by rw [hblocks]
        _ = A.det * (D - C * ⅟A * B).det := Matrix.det_fromBlocks₁₁ A B C D
    let b : Fin n → ℝ := fun i => B i 0
    have hC_eq : C = Bᵀ := by
      ext i j
      fin_cases i
      change M (Fin.last n) (Fin.castLE (Nat.le_succ n) j) =
        M (Fin.castLE (Nat.le_succ n) j) (Fin.last n)
      exact congrFun (congrFun hMT (Fin.castLE (Nat.le_succ n) j)) (Fin.last n)
    have hschur_pos : 0 < D 0 0 - b ⬝ᵥ (⅟A *ᵥ b) := by
      have hdet1 : (D - C * ⅟A * B).det = (D - C * ⅟A * B) 0 0 := by
        simp
      have hpos : 0 < (D - C * ⅟A * B).det := by
        by_contra hle
        push Not at hle
        have : M.det ≤ 0 := by
          rw [hdet_eq]
          exact mul_nonpos_of_nonneg_of_nonpos hA_det_pos.le hle
        linarith
      rw [hdet1] at hpos
      have hentry : (D - C * ⅟A * B) 0 0 = D 0 0 - b ⬝ᵥ (⅟A *ᵥ b) := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, hC_eq, Matrix.transpose_apply,
          dotProduct, Matrix.mulVec, b]
        congr 1
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rwa [hentry] at hpos
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM fun x hx => ?_
    let y : Fin n ⊕ Fin 1 → ℝ := x ∘ e
    let u : Fin n → ℝ := fun i => y (Sum.inl i)
    let c : ℝ := y (Sum.inr 0)
    have hquad_reindex : star x ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ y) := by
      rw [← hblocks]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, y]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp e]
      rfl
    have hquad_split :
        y ⬝ᵥ (Matrix.fromBlocks A B C D *ᵥ y) =
          u ⬝ᵥ (A *ᵥ u) + 2 * c * (u ⬝ᵥ b) + c ^ 2 * D 0 0 := by
      have hy_eq : y = Sum.elim u (fun _ => c) := by
        funext s
        cases s with
        | inl i => rfl
        | inr j => fin_cases j; rfl
      rw [hy_eq, Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
        hC_eq, Matrix.transpose_apply, b, Pi.add_apply]
      have h1 : ∑ i : Fin n, u i * (∑ j : Fin n, A i j * u j + B i 0 * c) =
          (∑ i : Fin n, u i * ∑ j : Fin n, A i j * u j) + c * ∑ i : Fin n, u i * B i 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have h2 : c * ((∑ j : Fin n, B j 0 * u j) + D 0 0 * c) =
          c * (∑ i : Fin n, u i * B i 0) + c ^ 2 * D 0 0 := by
        have hcomm : ∑ j : Fin n, B j 0 * u j = ∑ i : Fin n, u i * B i 0 := by
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm]
        ring
      rw [h1, h2]
      ring
    let z : Fin n → ℝ := u + c • (⅟A *ᵥ b)
    have hAT : Aᵀ = A := hA_symm
    have hAz : A *ᵥ z = A *ᵥ u + c • b := by
      simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mul_invOf_self,
        Matrix.one_mulVec]
    have hcross : (⅟A *ᵥ b) ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ b := by
      calc (⅟A *ᵥ b) ⬝ᵥ (A *ᵥ u)
          = (Aᵀ *ᵥ (⅟A *ᵥ b)) ⬝ᵥ u := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (A *ᵥ (⅟A *ᵥ b)) ⬝ᵥ u := by rw [hAT]
        _ = b ⬝ᵥ u := by rw [Matrix.mulVec_mulVec, mul_invOf_self, Matrix.one_mulVec]
        _ = u ⬝ᵥ b := dotProduct_comm b u
    have hcomplete :
        u ⬝ᵥ (A *ᵥ u) + 2 * c * (u ⬝ᵥ b) + c ^ 2 * D 0 0 =
          z ⬝ᵥ (A *ᵥ z) + c ^ 2 * (D 0 0 - b ⬝ᵥ (⅟A *ᵥ b)) := by
      have hz_exp : z ⬝ᵥ (A *ᵥ z) =
          u ⬝ᵥ (A *ᵥ u) + 2 * c * (u ⬝ᵥ b) + c ^ 2 * (b ⬝ᵥ (⅟A *ᵥ b)) := by
        rw [hAz]
        simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hcross, dotProduct_comm (⅟A *ᵥ b) b]
        ring
      linarith
    rw [hquad_reindex, hquad_split, hcomplete]
    by_cases hc : c = 0
    · have hu_ne : u ≠ 0 := by
        intro hu0
        apply hx
        funext k
        have hk : k = e (e.symm k) := (e.apply_symm_apply k).symm
        rw [hk]
        cases hs : e.symm k with
        | inl i =>
          have := congrFun hu0 i
          simpa [u, y, hs] using this
        | inr j =>
          fin_cases j
          simpa [c, y, hs] using hc
      have hz_eq : z = u := by simp [z, hc]
      rw [hc, hz_eq]
      have hpos := hA_pd.dotProduct_mulVec_pos hu_ne
      simpa [star_trivial] using hpos
    · have hz_nn : 0 ≤ z ⬝ᵥ (A *ᵥ z) := by
        by_cases hz0 : z = 0
        · simp [hz0]
        · have hpos := hA_pd.dotProduct_mulVec_pos hz0
          simpa [star_trivial] using hpos.le
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      have hterm_pos : 0 < c ^ 2 * (D 0 0 - b ⬝ᵥ (⅟A *ᵥ b)) := mul_pos hc2_pos hschur_pos
      linarith

/-- **Sylvester's Criterion**: A real symmetric `n × n` matrix `M` is positive definite
if and only if every `m × m` leading principal minor (`m ≤ n`) is strictly positive. -/
theorem posDef_iff_leadingPrincipalMinors_pos {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    M.PosDef ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        0 < (M.submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  constructor
  · intro hpd m hm
    exact (hpd.submatrix (Fin.castLE_injective hm)).det_pos
  · intro hminors
    exact posDef_of_leadingPrincipalMinors_pos_aux n M hM hminors

-- ============================================================================
-- 2. Exact `L * D * Lᵀ` Congruence Certificates (`O(n^3)` Kernel Verification)
-- ============================================================================

/-- Unit-lower-triangular matrix has determinant `1`. -/
theorem det_eq_one_of_unitLowerTriangular {R : Type*} [CommRing R] {n : ℕ}
    (L : Matrix (Fin n) (Fin n) R) (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1) :
    L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L hL]
  simp [hdiag]

/-- Exact determinant from a unit-lower-triangular `L * D * Lᵀ` factorization. -/
theorem det_of_ldlt {R : Type*} [CommRing R] {n : ℕ}
    (M L : Matrix (Fin n) (Fin n) R) (d : Fin n → R)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hfac : M = L * Matrix.diagonal d * Lᵀ) :
    M.det = ∏ i : Fin n, d i := by
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_eq_one_of_unitLowerTriangular L hL hdiag, Matrix.det_diagonal]
  simp

/-- Exact positive-definiteness criterion from a unit-lower-triangular `L * D * Lᵀ`
factorization over `ℝ`: `M.PosDef ↔ ∀ i, 0 < d i`. -/
theorem posDef_iff_of_ldlt {n : ℕ}
    (M L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hfac : M = L * Matrix.diagonal d * Lᵀ) :
    M.PosDef ↔ ∀ i : Fin n, 0 < d i := by
  have hL_det : L.det = 1 := det_eq_one_of_unitLowerTriangular L hL hdiag
  have hLT_unit : IsUnit Lᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, hL_det]
    exact isUnit_one
  have hfac' : M = star Lᵀ * Matrix.diagonal d * Lᵀ := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hfac
  rw [hfac', hLT_unit.posDef_star_left_conjugate_iff, Matrix.posDef_diagonal_iff]

/-- Rational `L * D * Lᵀ` certificate bridge directly to real `PosDef` and integer determinant. -/
theorem posDef_and_det_of_rat_ldlt {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hfac : M.map (Int.castRingHom ℚ) = L * Matrix.diagonal d * Lᵀ) :
    ((M.map (Int.castRingHom ℝ)).PosDef ↔ ∀ i : Fin n, 0 < d i) ∧
    (M.det : ℚ) = ∏ i : Fin n, d i := by
  let φ : ℚ →+* ℝ := Rat.castHom ℝ
  have hM_map : M.map (Int.castRingHom ℝ) = (M.map (Int.castRingHom ℚ)).map φ := by
    ext i j
    simp [φ]
  have hL_real : (L.map φ).IsLowerTriangular := fun i j hij => by
    simp [Matrix.map_apply, hL hij]
  have hdiag_real : ∀ i, (L.map φ) i i = 1 := fun i => by
    simp [Matrix.map_apply, hdiag i]
  have hfac_real :
      M.map (Int.castRingHom ℝ) = (L.map φ) * Matrix.diagonal (fun i => φ (d i)) * (L.map φ)ᵀ := by
    rw [hM_map, hfac]
    change φ.mapMatrix (L * Matrix.diagonal d * Lᵀ) = _
    rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
    congr 1
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  constructor
  · rw [posDef_iff_of_ldlt _ (L.map φ) (fun i => φ (d i)) hL_real hdiag_real hfac_real]
    simp only [φ, Rat.coe_castHom, Rat.cast_pos]
  · have hdet_q : (M.map (Int.castRingHom ℚ)).det = ∏ i : Fin n, d i :=
      det_of_ldlt _ L d hL hdiag hfac
    rw [det_map_intCast M, hdet_q]

-- ============================================================================
-- 3. Computable Newton–Girard Power Sums & Polynomial Hermite Matrix
-- ============================================================================

/-- Elementary symmetric coefficient `e_j(f) = (-1)^j * coeff(f, n - j)` for a monic
degree-`n` polynomial `f ∈ ℤ[X]` (zero for `j > n`). -/
def polyEsymmCoeff (f : Polynomial ℤ) (n j : ℕ) : ℤ :=
  if j ≤ n then (-1 : ℤ) ^ j * f.coeff (n - j) else 0

/-- Computable Newton power sums `S_m(f) = ∑_k x_k^m` directly from the integer
coefficients of a monic degree-`n` polynomial `f ∈ ℤ[X]`. -/
def newtonPowerSum (f : Polynomial ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => (n : ℤ)
  | k + 1 =>
    (-1 : ℤ) ^ (k + 2) * (k + 1 : ℤ) * polyEsymmCoeff f n (k + 1) -
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (j + 1) * polyEsymmCoeff f n (j + 1) * newtonPowerSum f n (k - j)

/-- Computable `n × n` integer Hermite–Hankel matrix `H(f)_{i,j} = S_{i+j}(f)`. -/
def polyHermiteMatrix (f : Polynomial ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => newtonPowerSum f n (i.1 + j.1)

/-- `polyHermiteMatrix f n` is symmetric over `ℤ` (and hence Hermitian over `ℝ`). -/
theorem polyHermiteMatrix_transpose (f : Polynomial ℤ) (n : ℕ) :
    (polyHermiteMatrix f n)ᵀ = polyHermiteMatrix f n := by
  ext i j
  simp [polyHermiteMatrix, add_comm]

theorem polyHermiteMatrix_real_isHermitian (f : Polynomial ℤ) (n : ℕ) :
    ((polyHermiteMatrix f n).map (Int.castRingHom ℝ)).IsHermitian := by
  ext i j
  simp [polyHermiteMatrix, add_comm]

/-- Vieta coefficient bridge: for any commutative ring `R` and tuple `x : Fin n → R`
with `f.map (Int.castRingHom R) = ∏ k, (X - C (x k))`, `polyEsymmCoeff f n j` casts
to `MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j)`. -/
theorem polyEsymmCoeff_cast_eq_esymm {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) (j : ℕ) :
    (polyEsymmCoeff f n j : R) = MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) := by
  have heval : MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) =
      (Finset.univ.val.map x).esymm j := by
    have h := MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin n) (R := R) (S := R) j x
    simpa [MvPolynomial.aeval_eq_eval] using h
  rw [heval]
  by_cases hj : j ≤ n
  · have hcard : Multiset.card (Finset.univ.val.map x) = n := by simp
    have hprod_eq :
        ((Finset.univ.val.map x).map fun t => X - C t).prod = ∏ k : Fin n, (X - C (x k)) := by
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
      rfl
    have hcoeff := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map x) (k := n - j)
      (by rw [hcard]; exact Nat.sub_le n j)
    rw [hcard, hprod_eq, ← hsplit, Polynomial.coeff_map, Int.coe_castRingHom,
      Nat.sub_sub_self hj] at hcoeff
    dsimp only at hcoeff
    simp only [polyEsymmCoeff, hj, ↓reduceIte, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    rw [hcoeff, ← mul_assoc, ← pow_add]
    have heven : Even (j + j) := ⟨j, rfl⟩
    rw [heven.neg_one_pow, one_mul]
  · simp only [polyEsymmCoeff, hj, ↓reduceIte, Int.cast_zero]
    symm
    have hgt : Multiset.card (Finset.univ.val.map x) < j := by
      simpa using Nat.lt_of_not_ge hj
    exact Multiset.esymm_of_card_lt hgt

/-- **Universal Newton–Girard Power-Sum Bridge**: for ANY commutative ring `R`, ANY
degree `n`, and ANY root tuple `x : Fin n → R` with `f_R = ∏ k, (X - C (x k))`,
`(newtonPowerSum f n m : R) = ∑ k : Fin n, (x k) ^ m` for every `m : ℕ`. -/
theorem newtonPowerSum_eq_sum_pow {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) :
    ∀ m : ℕ, (newtonPowerSum f n m : R) = ∑ k : Fin n, (x k) ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp [newtonPowerSum]
    | succ k =>
      have hN := congrArg (MvPolynomial.eval x)
        (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R (k + 1) (Nat.succ_pos k))
      have hpsum : MvPolynomial.eval x (MvPolynomial.psum (Fin n) R (k + 1)) =
          ∑ i : Fin n, (x i) ^ (k + 1) := by
        simp [MvPolynomial.psum, map_sum, map_pow]
      rw [hpsum] at hN
      rw [hN]
      simp only [newtonPowerSum, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_sum, map_sub, map_mul, map_pow, map_neg,
        map_one, map_natCast, map_sum]
      congr 1
      · rw [polyEsymmCoeff_cast_eq_esymm hsplit (k + 1)]
        have hexp : k + 2 = k + 1 + 1 := rfl
        rw [hexp]
        simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one]
      · refine Finset.sum_nbij (fun j => (j + 1, k - j)) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo]
          refine ⟨by omega, by omega, by omega⟩
        · intro j1 _ j2 _ h
          have h1 := (Prod.mk.inj h).1
          omega
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at ha
          refine ⟨a.1 - 1, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · ext
            · dsimp only; omega
            · dsimp only; omega
        · intro j hj
          simp only [Finset.mem_range] at hj
          have hlt : k - j < k + 1 := by omega
          rw [polyEsymmCoeff_cast_eq_esymm hsplit (j + 1), ih (k - j) hlt]
          simp [MvPolynomial.psum, map_sum, map_pow]

/-- **Hermite–Vandermonde Factorization**: whenever `f.map R = ∏ k, (X - C (x k))`,
`(polyHermiteMatrix f n).map R = (Matrix.vandermonde x)ᵀ * Matrix.vandermonde x`. -/
theorem polyHermiteMatrix_map_eq_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) :
    (polyHermiteMatrix f n).map (Int.castRingHom R) =
      (Matrix.vandermonde x)ᵀ * Matrix.vandermonde x := by
  ext i j
  rw [Matrix.map_apply, polyHermiteMatrix, Matrix.of_apply, Int.coe_castRingHom]
  dsimp only
  rw [newtonPowerSum_eq_sum_pow hsplit (i.1 + j.1), Matrix.vandermonde_transpose_mul_vandermonde]

/-- **Hermite Determinant = Vandermonde Determinant Squared (= Polynomial Discriminant)**. -/
theorem polyHermiteMatrix_det_eq_vandermonde_sq {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) :
    ((polyHermiteMatrix f n).det : R) = (Matrix.vandermonde x).det ^ 2 := by
  rw [det_map_intCast (polyHermiteMatrix f n), polyHermiteMatrix_map_eq_vandermonde hsplit,
    Matrix.det_mul, Matrix.det_transpose, sq]

-- ============================================================================
-- 4. Hermite's Real-Root Theorem (1856) — Complete `↔` Proof over `ℝ` & `ℂ`
-- ============================================================================

private lemma exists_rootTuple_of_splits {F : Type*} [Field F] {n : ℕ}
    {p : Polynomial F} (hp_monic : p.Monic) (hp_deg : p.natDegree = n) (hsplit : p.Splits) :
    ∃ x : Fin n → F, p = ∏ k : Fin n, (X - C (x k)) := by
  have hcard : p.roots.card = n := by
    rw [← hp_deg]
    exact (Polynomial.splits_iff_card_roots).mp hsplit
  have hprod : p = (p.roots.map fun a => X - C a).prod := by
    simpa [hp_monic.leadingCoeff] using hsplit.eq_prod_roots_of_monic hp_monic
  let L : List F := p.roots.toList
  have hlen : L.length = n := by
    simpa [L, Multiset.length_toList] using hcard
  refine ⟨fun k => L.get (Fin.cast hlen.symm k), ?_⟩
  rw [hprod]
  have hcoe : (L : Multiset F) = p.roots := Multiset.coe_toList p.roots
  rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
  rw [Finset.prod_eq_multiset_prod]
  have hlist :
      (Finset.univ.val.map fun k : Fin n => X - C (L.get (Fin.cast hlen.symm k))) =
        ((L.map fun a => X - C a) : Multiset (Polynomial F)) := by
    change ((List.finRange n).map fun k : Fin n => X - C (L.get (Fin.cast hlen.symm k)) :
        Multiset (Polynomial F)) = _
    congr 1
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp
  rw [hlist, Multiset.prod_coe]

private lemma prod_X_sub_C_roots {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) :
    (∏ k : Fin n, (X - C (x k))).roots = Finset.univ.val.map x := by
  have hprod : (∏ k : Fin n, (X - C (x k))) = ((Finset.univ.val.map x).map fun r => X - C r).prod := by
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [hprod]
  exact Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map x)

private lemma splits_and_separable_iff_exists_injective_roots {F : Type*} [Field F] {n : ℕ}
    {p : Polynomial F} (hp_monic : p.Monic) (hp_deg : p.natDegree = n) :
    (p.Splits ∧ p.Separable) ↔
      ∃ x : Fin n → F, Function.Injective x ∧ p = ∏ k : Fin n, (X - C (x k)) := by
  constructor
  · rintro ⟨hsplit, hsep⟩
    rcases exists_rootTuple_of_splits hp_monic hp_deg hsplit with ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have hnodup : p.roots.Nodup := Polynomial.nodup_roots hsep
    have hroots_eq : p.roots = Finset.univ.val.map x := by
      rw [hx]
      exact prod_X_sub_C_roots x
    rw [hroots_eq] at hnodup
    exact (Multiset.nodup_map_iff_inj_on (Finset.univ.nodup)).mp hnodup |> fun h i j hij =>
      h i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  · rintro ⟨x, hinj, hx⟩
    have hsplit : p.Splits := by
      rw [hx]
      exact Polynomial.Splits.prod fun k _ => Polynomial.Splits.X_sub_C (x k)
    have hroots_eq : p.roots = Finset.univ.val.map x := by
      rw [hx]
      exact prod_X_sub_C_roots x
    have hnodup : p.roots.Nodup := by
      rw [hroots_eq]
      exact Multiset.Nodup.map hinj Finset.univ.nodup
    exact ⟨hsplit, (Polynomial.nodup_roots_iff_of_splits hp_monic.ne_zero hsplit).mp hnodup⟩

/-- **Hermite's Real-Root Theorem (1856)**: A monic degree-`n` polynomial `f ∈ ℤ[X]` splits
into `n` distinct real roots over `ℝ` (`Splits ∧ Separable`) **if and only if** its
real Hermite matrix `(polyHermiteMatrix f n).map (Int.castRingHom ℝ)` is positive definite. -/
theorem splits_real_and_separable_iff_hermiteMatrix_posDef {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ↔
      ((polyHermiteMatrix f n).map (Int.castRingHom ℝ)).PosDef := by
  have hfR_monic : (f.map (Int.castRingHom ℝ)).Monic := hf_monic.map _
  have hfR_deg : (f.map (Int.castRingHom ℝ)).natDegree = n := by
    rw [hf_monic.natDegree_map, hf_deg]
  have hfC_monic : (f.map (Int.castRingHom ℂ)).Monic := hf_monic.map _
  have hfC_deg : (f.map (Int.castRingHom ℂ)).natDegree = n := by
    rw [hf_monic.natDegree_map, hf_deg]
  constructor
  · intro hsr
    rcases (splits_and_separable_iff_exists_injective_roots hfR_monic hfR_deg).mp hsr with
      ⟨x, hinj, hx⟩
    rw [polyHermiteMatrix_map_eq_vandermonde hx]
    have hdet_ne : (Matrix.vandermonde x).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hinj
    have hV_unit : IsUnit (Matrix.vandermonde x) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    have hinj_mul : Function.Injective (Matrix.vandermonde x).mulVec := by
      rcases hV_unit with ⟨U, hU⟩
      intro u v huv
      have := congrArg (fun t => (U⁻¹ : Matrix (Fin n) (Fin n) ℝ) *ᵥ t) huv
      simpa [← hU, Matrix.mulVec_mulVec] using this
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self (Matrix.vandermonde x) hinj_mul
  · intro hpd
    -- Factor f over ℂ (which is algebraically closed).
    rcases exists_rootTuple_of_splits hfC_monic hfC_deg (IsAlgClosed.splits _) with ⟨z, hz⟩
    have hH_det_pos : 0 < ((polyHermiteMatrix f n).map (Int.castRingHom ℝ)).det := hpd.det_pos
    have hH_det_ne_C : ((polyHermiteMatrix f n).det : ℂ) ≠ 0 := by
      have hne_R : ((polyHermiteMatrix f n).det : ℝ) ≠ 0 := by
        rw [det_map_intCast (polyHermiteMatrix f n)]
        exact hH_det_pos.ne'
      have hne_Z : (polyHermiteMatrix f n).det ≠ 0 := fun h0 => hne_R (by simp [h0])
      exact Int.cast_ne_zero.mpr hne_Z
    have hV_det_ne : (Matrix.vandermonde z).det ≠ 0 := by
      intro h0
      have hsq := polyHermiteMatrix_det_eq_vandermonde_sq hz
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
      exact hH_det_ne_C hsq
    have hz_inj : Function.Injective z := Matrix.det_vandermonde_ne_zero_iff.mp hV_det_ne
    -- Prove every complex root z k is real by contradiction via conjugate-symmetric interpolation.
    have hall_real : ∀ k : Fin n, (z k).im = 0 := by
      intro k0
      by_contra him_ne
      have hstar_ne : star (z k0) ≠ z k0 := by
        intro heq
        have := congrArg Complex.im heq
        simp only [Complex.star_def, Complex.conj_im] at this
        exact him_ne (by linarith)
      -- Because f ∈ ℤ[X], conjugation permutes the roots of f_ℂ.
      have hconj_root : ∀ k : Fin n, ∃ k' : Fin n, z k' = star (z k) := by
        intro k
        have heval0 : (f.map (Int.castRingHom ℂ)).eval (z k) = 0 := by
          rw [hz, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
        have hmap_conj : (f.map (Int.castRingHom ℂ)).map (starRingEnd ℂ) =
            f.map (Int.castRingHom ℂ) := by
          rw [Polynomial.map_map]
          congr 1
          exact RingHom.ext_int _ _
        have heval_star : (f.map (Int.castRingHom ℂ)).eval (star (z k)) = 0 := by
          rw [← hmap_conj, Complex.star_def, Polynomial.eval_map, Polynomial.eval₂_at_apply,
            heval0, map_zero]
        rw [hz, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval_star
        rcases heval_star with ⟨k', _, hk'⟩
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk'
        exact ⟨k', hk'.symm⟩
      choose conjIdx hconjIdx using hconj_root
      have hk1_ne : conjIdx k0 ≠ k0 := fun h => hstar_ne (by rw [← hconjIdx k0, h])
      have hconj_invol : ∀ k, conjIdx (conjIdx k) = k := fun k =>
        hz_inj (by rw [hconjIdx, hconjIdx, star_star])
      -- Target vector w: I at k0, -I at conjIdx k0, 0 elsewhere.
      let w : Fin n → ℂ := fun k =>
        if k = k0 then Complex.I else if k = conjIdx k0 then -Complex.I else 0
      have hw_conj : ∀ k : Fin n, star (w (conjIdx k)) = w k := by
        intro k
        by_cases hk : k = k0
        · subst hk
          simp [w, hk1_ne]
        · by_cases hk1 : k = conjIdx k0
          · subst hk1
            simp [w, hconj_invol k0, hk1_ne]
          · have hck0 : conjIdx k ≠ k0 := fun h => hk1 (by rw [← h, hconj_invol])
            have hck1 : conjIdx k ≠ conjIdx k0 := fun h => hk (by
              have := congrArg conjIdx h
              rwa [hconj_invol, hconj_invol] at this)
            simp [w, hk, hk1, hck0, hck1]
      -- Solve V(z) *ᵥ v = w uniquely over ℂ.
      let : Invertible (Matrix.vandermonde z) :=
        Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hV_det_ne)
      let v : Fin n → ℂ := ⅟(Matrix.vandermonde z) *ᵥ w
      have hVv : Matrix.vandermonde z *ᵥ v = w := by
        simp [v, Matrix.mulVec_mulVec]
      -- Show star v = v by evaluating V(z) *ᵥ (star v) = w and using injectivity of V(z).
      have hV_star : Matrix.vandermonde z *ᵥ (fun j => star (v j)) = w := by
        funext k
        have hstep : (Matrix.vandermonde z *ᵥ (fun j => star (v j))) k =
            star ((Matrix.vandermonde z *ᵥ v) (conjIdx k)) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, hconjIdx k,
            Complex.star_def, map_sum, map_mul, map_pow, Complex.conj_conj]
        rw [hstep, hVv, hw_conj k]
      have hv_real : ∀ j : Fin n, star (v j) = v j := by
        have hv_eq : (fun j => star (v j)) = v := by
          calc (fun j => star (v j))
              = ⅟(Matrix.vandermonde z) *ᵥ (Matrix.vandermonde z *ᵥ (fun j => star (v j))) := by
                  simp [Matrix.mulVec_mulVec]
            _ = ⅟(Matrix.vandermonde z) *ᵥ w := by rw [hV_star]
            _ = v := rfl
        exact congrFun hv_eq
      let vr : Fin n → ℝ := fun j => (v j).re
      have hvr_cast : ∀ j : Fin n, (vr j : ℂ) = v j := by
        intro j
        have hre := hv_real j
        have him0 : (v j).im = 0 := by
          have := congrArg Complex.im hre
          simp only [Complex.star_def, Complex.conj_im] at this
          linarith
        exact Complex.ext (by simp [vr]) (by simp [him0])
      -- Compute quadratic form vrᵀ H_ℝ vr via casting to ℂ: equals w ⬝ᵥ w = -2 < 0!
      have hquad_C : ((vr ⬝ᵥ ((polyHermiteMatrix f n).map (Int.castRingHom ℝ) *ᵥ vr) : ℝ) : ℂ) =
          w ⬝ᵥ w := by
        have hcast_lhs :
            ((vr ⬝ᵥ ((polyHermiteMatrix f n).map (Int.castRingHom ℝ) *ᵥ vr) : ℝ) : ℂ) =
              v ⬝ᵥ ((polyHermiteMatrix f n).map (Int.castRingHom ℂ) *ᵥ v) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Complex.ofReal_sum,
            Complex.ofReal_mul, hvr_cast, Int.coe_castRingHom, Complex.ofReal_intCast]
        rw [hcast_lhs, polyHermiteMatrix_map_eq_vandermonde hz, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hVv]
      have hww : w ⬝ᵥ w = (-2 : ℂ) := by
        have hsum_pair :
            ∑ k : Fin n, w k * w k = w k0 * w k0 + w (conjIdx k0) * w (conjIdx k0) := by
          rw [← Finset.sum_subset (s₁ := ({k0, conjIdx k0} : Finset (Fin n)))
            (Finset.subset_univ _)]
          · rw [Finset.sum_pair hk1_ne.symm]
          · intro k _ hk_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
            simp [w, hk_not.1, hk_not.2]
        change ∑ k : Fin n, w k * w k = (-2 : ℂ)
        rw [hsum_pair]
        simp only [w, ↓reduceIte, hk1_ne, neg_mul, mul_neg, neg_neg, Complex.I_mul_I]
        ring
      have hquad_neg : vr ⬝ᵥ ((polyHermiteMatrix f n).map (Int.castRingHom ℝ) *ᵥ vr) = -2 := by
        rw [hww] at hquad_C
        exact Complex.ofReal_injective (by simpa using hquad_C)
      have hquad_nn : 0 ≤ vr ⬝ᵥ ((polyHermiteMatrix f n).map (Int.castRingHom ℝ) *ᵥ vr) := by
        by_cases hvr0 : vr = 0
        · simp [hvr0]
        · have hpos := hpd.dotProduct_mulVec_pos hvr0
          simpa [star_trivial] using hpos.le
      linarith
    -- Every root z k is real, so x k := (z k).re gives an injective real factorization of f_ℝ!
    let x : Fin n → ℝ := fun k => (z k).re
    have hx_cast : ∀ k : Fin n, (x k : ℂ) = z k := fun k =>
      Complex.ext (by simp [x]) (by simp [hall_real k])
    have hx_inj : Function.Injective x := fun i j hij =>
      hz_inj (by rw [← hx_cast i, ← hx_cast j, hij])
    have hx_split : f.map (Int.castRingHom ℝ) = ∏ k : Fin n, (X - C (x k)) := by
      have hC_eq : (f.map (Int.castRingHom ℝ)).map (Complex.ofRealHom) =
          (∏ k : Fin n, (X - C (x k))).map (Complex.ofRealHom) := by
        have h1 : (f.map (Int.castRingHom ℝ)).map Complex.ofRealHom = f.map (Int.castRingHom ℂ) := by
          rw [Polynomial.map_map]; congr 1
        rw [h1, hz, Polynomial.map_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hx_cast k]
      exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hC_eq
    exact (splits_and_separable_iff_exists_injective_roots hfR_monic hfR_deg).mpr ⟨x, hx_inj, hx_split⟩

/-- **Master Hermite–Sylvester Theorem**: For every monic degree-`n` polynomial `f ∈ ℤ[X]`,
`f` splits into `n` distinct real roots over `ℝ` (`Splits ∧ Separable`) **if and only if**
all `n` leading principal minors of its integer Hermite matrix `polyHermiteMatrix f n`
are strictly positive! -/
theorem splits_real_and_separable_iff_leadingPrincipalMinors_pos {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        0 < ((polyHermiteMatrix f n).submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  rw [splits_real_and_separable_iff_hermiteMatrix_posDef hf_monic hf_deg,
    posDef_iff_leadingPrincipalMinors_pos _ (polyHermiteMatrix_real_isHermitian f n)]
  have hmap : ∀ (m : ℕ) (hm : m ≤ n),
      (((polyHermiteMatrix f n).submatrix (Fin.castLE hm) (Fin.castLE hm)).det : ℝ) =
        (((polyHermiteMatrix f n).map (Int.castRingHom ℝ)).submatrix
          (Fin.castLE hm) (Fin.castLE hm)).det := fun m hm => by
    rw [det_map_intCast ((polyHermiteMatrix f n).submatrix (Fin.castLE hm) (Fin.castLE hm))]
    rfl
  constructor
  · intro h m hm
    have hsub := h m hm
    rw [← hmap m hm] at hsub
    exact_mod_cast hsub
  · intro h m hm
    rw [← hmap m hm]
    exact_mod_cast h m hm

/-- **Master Rational `L D Lᵀ` Total-Reality Certification Bridge**: given a rational
unit-lower-triangular factorization `H_ℚ = L * diag(d) * Lᵀ` of `polyHermiteMatrix f n`,
`f` splits into `n` distinct real roots over `ℝ` **if and only if** every `d i > 0`
(and simultaneously `disc(f) = ∏ d i`)! -/
theorem splits_real_and_separable_iff_of_rat_ldlt {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (L : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1)
    (hfac : (polyHermiteMatrix f n).map (Int.castRingHom ℚ) = L * Matrix.diagonal d * Lᵀ) :
    (((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ↔
      ∀ i : Fin n, 0 < d i) ∧
    ((polyHermiteMatrix f n).det : ℚ) = ∏ i : Fin n, d i := by
  have h := posDef_and_det_of_rat_ldlt (polyHermiteMatrix f n) L d hL hdiag hfac
  exact ⟨(splits_real_and_separable_iff_hermiteMatrix_posDef hf_monic hf_deg).trans h.1, h.2⟩

/-- **Fraction-Free Integer Congruence `U * M * Uᵀ = diag(d)` Bridge**:
given an integer lower-triangular matrix `U` with nonzero diagonal (`∀ i, U i i ≠ 0`)
and an integer diagonal `d` satisfying the pure integer matrix identity
`U * M * Uᵀ = Matrix.diagonal d`, `M_ℝ` is positive definite **if and only if**
`∀ i, 0 < d i`, and `(∏ i, U i i)^2 * M.det = ∏ i, d i`.
Enables compact, millisecond pure-kernel `decide` verification of arbitrary-degree
Hermite–Sylvester certificates with zero fractions and zero scalar LCM blowup! -/
theorem posDef_and_det_of_int_congruence {n : ℕ}
    (M U : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hU : U.IsLowerTriangular) (hU_diag : ∀ i, U i i ≠ 0)
    (hfac : U * M * Uᵀ = Matrix.diagonal d) :
    ((M.map (Int.castRingHom ℝ)).PosDef ↔ ∀ i : Fin n, 0 < d i) ∧
    (∏ i : Fin n, U i i) ^ 2 * M.det = ∏ i : Fin n, d i := by
  have hdet_Z : (∏ i : Fin n, U i i) ^ 2 * M.det = ∏ i : Fin n, d i := by
    have h1 := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_of_isLowerTriangular U hU, Matrix.det_diagonal] at h1
    linarith [h1, sq (∏ i : Fin n, U i i)]
  let UR : Matrix (Fin n) (Fin n) ℝ := U.map (Int.castRingHom ℝ)
  have hUR_tri : UR.IsLowerTriangular := fun i j hij => by
    simp [UR, Matrix.map_apply, hU hij]
  have hUR_det_ne : UR.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular UR hUR_tri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simpa [UR] using hU_diag i
  have hURT_unit : IsUnit URᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hUR_det_ne
  have hfac_R :
      star URᵀ * M.map (Int.castRingHom ℝ) * URᵀ = Matrix.diagonal (fun i => (d i : ℝ)) := by
    have hmap := congrArg (Matrix.map · (Int.castRingHom ℝ)) hfac
    change (Int.castRingHom ℝ).mapMatrix (U * M * Uᵀ) =
      (Int.castRingHom ℝ).mapMatrix (Matrix.diagonal d) at hmap
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul] at hmap
    have hstar : star URᵀ = UR := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hdiag : (Matrix.diagonal d).map (Int.castRingHom ℝ) =
        Matrix.diagonal (fun i => (d i : ℝ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hstar, ← hdiag]
    exact hmap
  refine ⟨?_, hdet_Z⟩
  rw [← hURT_unit.posDef_star_left_conjugate_iff (x := M.map (Int.castRingHom ℝ)),
    hfac_R, Matrix.posDef_diagonal_iff]
  simp only [Int.cast_pos]

/-- **Master Fraction-Free Integer Congruence Hermite–Sylvester Bridge**:
given a pure integer identity `U * polyHermiteMatrix f n * Uᵀ = Matrix.diagonal d`
with lower-triangular `U` having nonzero diagonal (`∀ i, U i i ≠ 0`), `f` splits into
`n` distinct real roots over `ℝ` **if and only if** `∀ i, 0 < d i`, AND
`(∏ i, U i i)^2 * (polyHermiteMatrix f n).det = ∏ i, d i`. -/
theorem splits_real_and_separable_iff_of_int_congruence {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    (U : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (hU : U.IsLowerTriangular) (hU_diag : ∀ i, U i i ≠ 0)
    (hfac : U * polyHermiteMatrix f n * Uᵀ = Matrix.diagonal d) :
    (((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ↔
      ∀ i : Fin n, 0 < d i) ∧
    (∏ i : Fin n, U i i) ^ 2 * (polyHermiteMatrix f n).det = ∏ i : Fin n, d i := by
  have h := posDef_and_det_of_int_congruence (polyHermiteMatrix f n) U d hU hU_diag hfac
  exact ⟨(splits_real_and_separable_iff_hermiteMatrix_posDef hf_monic hf_deg).trans h.1, h.2⟩

-- ============================================================================
-- 5. Computable Coefficient-Vector Bridge for Kernel `decide` Certificates
-- ============================================================================

/-- Monic degree-`n` integer polynomial `X^n + ∑_{k < n} c_k X^k` built from its
lower-degree coefficient vector `c : Fin n → ℤ`. -/
noncomputable def polyOfCoeffs (n : ℕ) (c : Fin n → ℤ) : Polynomial ℤ :=
  X ^ n + ∑ k : Fin n, C (c k) * X ^ (k : ℕ)

theorem polyOfCoeffs_coeff (n : ℕ) (c : Fin n → ℤ) (k : ℕ) :
    (polyOfCoeffs n c).coeff k =
      if h : k < n then c ⟨k, h⟩ else if k = n then 1 else 0 := by
  rw [polyOfCoeffs, Polynomial.coeff_add, Polynomial.coeff_X_pow]
  have hsum_coeff : (∑ x : Fin n, C (c x) * X ^ (x : ℕ)).coeff k =
      ∑ x : Fin n, (C (c x) * X ^ (x : ℕ)).coeff k := by
    exact map_sum (Polynomial.lcoeff ℤ k) _ _
  rw [hsum_coeff]
  have hsum :
      (∑ x : Fin n, (C (c x) * X ^ (x : ℕ)).coeff k) =
        if h : k < n then c ⟨k, h⟩ else 0 := by
    have hterm : ∀ x : Fin n,
        (C (c x) * X ^ (x : ℕ)).coeff k = if (x : ℕ) = k then c x else 0 := fun x => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2
      · simp
      · omega
      · omega
      · simp
    simp_rw [hterm]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        have hne : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
        simp [hne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · exact Finset.sum_eq_zero fun b _ => by
        have hne : (b : ℕ) ≠ k := fun h => hk (h ▸ b.isLt)
        simp [hne]
  rw [hsum]
  split_ifs with hk hkn
  · omega
  · simp
  · simp
  · simp

theorem polyOfCoeffs_natDegree (n : ℕ) (c : Fin n → ℤ) :
    (polyOfCoeffs n c).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [polyOfCoeffs_coeff]
    have h1 : ¬ m < n := by omega
    have h2 : m ≠ n := by omega
    simp [h1, h2]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOfCoeffs_coeff]
    simp

theorem polyOfCoeffs_monic (n : ℕ) (c : Fin n → ℤ) :
    (polyOfCoeffs n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOfCoeffs_natDegree, polyOfCoeffs_coeff]
  simp

/-- Computable elementary symmetric coefficient from `c : Fin n → ℤ`. -/
def esymmOfFn (n : ℕ) (c : Fin n → ℤ) (j : ℕ) : ℤ :=
  if h0 : j = 0 then 1 else if h : j ≤ n then (-1 : ℤ) ^ j * c ⟨n - j, by omega⟩ else 0

theorem polyEsymmCoeff_polyOfCoeffs (n : ℕ) (c : Fin n → ℤ) (j : ℕ) :
    polyEsymmCoeff (polyOfCoeffs n c) n j = esymmOfFn n c j := by
  unfold polyEsymmCoeff esymmOfFn
  by_cases hj0 : j = 0
  · subst hj0
    simp [polyOfCoeffs_coeff]
  · by_cases hj : j ≤ n
    · have hlt : n - j < n := by omega
      simp [hj0, hj, polyOfCoeffs_coeff, hlt]
    · simp [hj0, hj]

/-- Computable Newton power sums directly from `c : Fin n → ℤ` (zero `Polynomial` dependency). -/
def newtonPowerSumOfFn (n : ℕ) (c : Fin n → ℤ) : ℕ → ℤ
  | 0 => (n : ℤ)
  | k + 1 =>
    (-1 : ℤ) ^ (k + 2) * (k + 1 : ℤ) * esymmOfFn n c (k + 1) -
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (j + 1) * esymmOfFn n c (j + 1) * newtonPowerSumOfFn n c (k - j)

theorem newtonPowerSum_polyOfCoeffs (n : ℕ) (c : Fin n → ℤ) (m : ℕ) :
    newtonPowerSum (polyOfCoeffs n c) n m = newtonPowerSumOfFn n c m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [newtonPowerSum, newtonPowerSumOfFn]
    | succ k =>
      simp only [newtonPowerSum, newtonPowerSumOfFn, polyEsymmCoeff_polyOfCoeffs]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [ih (k - j) (by omega)]

/-- Fully computable `n × n` integer Hermite–Hankel matrix from `c : Fin n → ℤ`. -/
def hermiteMatrixOfFn (n : ℕ) (c : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => newtonPowerSumOfFn n c (i.1 + j.1)

theorem polyHermiteMatrix_polyOfCoeffs (n : ℕ) (c : Fin n → ℤ) :
    polyHermiteMatrix (polyOfCoeffs n c) n = hermiteMatrixOfFn n c := by
  ext i j
  exact newtonPowerSum_polyOfCoeffs n c (i.1 + j.1)

/-- **Pure-Kernel `decide`-Ready Total-Reality & Exact-Discriminant Certificate Theorem**:
given `c : Fin n → ℤ`, lower-triangular `U`, diagonal `d`, and integer discriminant `D`
satisfying the decidable integer identities `U * hermiteMatrixOfFn n c * Uᵀ = diag(d)`
and `(∏ i, U i i)^2 * D = ∏ i, d i`, simultaneously certifies BOTH:
1. `((polyOfCoeffs n c).map ℝ).Splits ∧ ((polyOfCoeffs n c).map ℝ).Separable ↔ ∀ i, 0 < d i`,
2. `(polyHermiteMatrix (polyOfCoeffs n c) n).det = D`! -/
theorem splits_real_and_separable_and_det_of_coeffs_congruence {n : ℕ}
    (c : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (D : ℤ)
    (hU : ∀ i j : Fin n, i < j → U i j = 0)
    (hU_diag : ∀ i : Fin n, U i i ≠ 0)
    (hfac : U * hermiteMatrixOfFn n c * Uᵀ = Matrix.diagonal d)
    (hD : (∏ i : Fin n, U i i) ^ 2 * D = ∏ i : Fin n, d i) :
    ((((polyOfCoeffs n c).map (Int.castRingHom ℝ)).Splits ∧
      ((polyOfCoeffs n c).map (Int.castRingHom ℝ)).Separable) ↔
      ∀ i : Fin n, 0 < d i) ∧
    (polyHermiteMatrix (polyOfCoeffs n c) n).det = D := by
  have hfac' : U * polyHermiteMatrix (polyOfCoeffs n c) n * Uᵀ = Matrix.diagonal d := by
    rwa [polyHermiteMatrix_polyOfCoeffs]
  have hU_tri : U.IsLowerTriangular := fun i j hij => hU i j hij
  have h := splits_real_and_separable_iff_of_int_congruence
    (polyOfCoeffs_monic n c) (polyOfCoeffs_natDegree n c) U d hU_tri hU_diag hfac'
  refine ⟨h.1, ?_⟩
  have hprod_ne : (∏ i : Fin n, U i i) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ => hU_diag i)
  exact mul_left_cancel₀ hprod_ne (h.2.trans hD.symm)

-- ============================================================================
-- 6. O(n^3) Pure-Structural-List Sound Checker for Fast Kernel `decide`
-- ============================================================================

private lemma list_foldl_add {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private lemma list_foldl_mul {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]

private lemma sum_fin_eq_foldl_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ i : Fin n, f i.1 = (List.range n).foldl (fun acc k => acc + f k) 0 := by
  rw [list_foldl_add, zero_add]
  induction n with
  | zero => simp
  | succ k ih =>
    simp [Fin.sum_univ_castSucc, List.range_succ, ih]

private lemma prod_fin_eq_foldl_range (n : ℕ) (f : ℕ → ℤ) :
    ∏ i : Fin n, f i.1 = (List.range n).foldl (fun acc k => acc * f k) 1 := by
  rw [list_foldl_mul, one_mul]
  induction n with
  | zero => simp
  | succ k ih =>
    simp [Fin.prod_univ_castSucc, List.range_succ, ih]

private lemma sum_range_eq_foldl_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, f k = (List.range n).foldl (fun acc k => acc + f k) 0 := by
  rw [list_foldl_add, zero_add]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

/-- Structural-list elementary symmetric coefficient `e_j` from ascending lower-degree list `c`. -/
def esymmList (n : ℕ) (c : List ℤ) (j : ℕ) : ℤ :=
  if j == 0 then 1 else if j ≤ n then (-1 : ℤ) ^ j * c.getD (n - j) 0 else 0

private lemma esymmList_eq_esymmOfFn (n : ℕ) (c : List ℤ) (j : ℕ) :
    esymmList n c j = esymmOfFn n (fun i => c.getD i.1 0) j := by
  unfold esymmList esymmOfFn
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj : j ≤ n
    · simp [hj0, hj]
    · simp [hj0, hj]

/-- One structural step of Newton–Girard given previous power sums `s = [S_0, ..., S_k]`. -/
def newtonListStep (n : ℕ) (c : List ℤ) (s : List ℤ) (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k + 2) * (k + 1 : ℤ) * esymmList n c (k + 1) -
    (List.range k).foldl
      (fun acc j => acc + (-1 : ℤ) ^ (j + 1) * esymmList n c (j + 1) * s.getD (k - j) 0) 0

private lemma newtonListStep_sound (n : ℕ) (c s : List ℤ)
    (hs0 : s.getD 0 0 = (n : ℤ))
    (hstep : ∀ k < 2 * n - 1, s.getD (k + 1) 0 = newtonListStep n c s k) :
    ∀ k < 2 * n, s.getD k 0 = newtonPowerSumOfFn n (fun i => c.getD i.1 0) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      rw [hs0]
      simp [newtonPowerSumOfFn]
    | succ m =>
      have hm : m < 2 * n - 1 := by omega
      rw [hstep m hm, newtonListStep]
      simp only [newtonPowerSumOfFn, esymmList_eq_esymmOfFn, sum_range_eq_foldl_range]
      congr 1
      rw [list_foldl_add, list_foldl_add, zero_add, zero_add]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hjm : j < m := List.mem_range.mp hj
      rw [ih (m - j) (by omega) (by omega)]

/-- Flat, zero-`let`-duplication `O(n^3)` structural-list Boolean verifier for fraction-free
integer congruences `U * H(f) * Uᵀ = diag(d)` and `pU^2 * D = ∏ d_i`. Passing precomputed
literal witnesses `s` (Newton power sums), `UH = U * H(f)`, and `pU = ∏ U_ii` avoids all
recursive call-by-name `let` expansion in external kernels (`nanoda_bin`, `con-ron`). -/
def checkCongruenceList (n : ℕ) (c s : List ℤ) (U UH : List (List ℤ))
    (d : List ℤ) (pU D : ℤ) : Bool :=
  (s.getD 0 0 == (n : ℤ)) &&
  ((List.range (2 * n - 1)).all fun k =>
    s.getD (k + 1) 0 == newtonListStep n c s k) &&
  ((List.range n).all fun i =>
    (List.range n).all fun j => !(i < j) || (U.getD i []).getD j 0 == 0) &&
  ((List.range n).all fun i => (U.getD i []).getD i 0 != 0) &&
  ((List.range n).all fun i =>
    (List.range n).all fun k =>
      (List.range n).foldl (fun acc a => acc + (U.getD i []).getD a 0 * s.getD (a + k) 0) 0 ==
        (UH.getD i []).getD k 0) &&
  ((List.range n).all fun i =>
    (List.range n).all fun j =>
      (List.range n).foldl (fun acc k => acc + (UH.getD i []).getD k 0 * (U.getD j []).getD k 0) 0 ==
        (if i == j then d.getD i 0 else 0)) &&
  ((List.range n).foldl (fun acc i => acc * (U.getD i []).getD i 0) 1 == pU) &&
  (pU * pU * D == (List.range n).foldl (fun acc i => acc * d.getD i 0) 1)

/-- Monic degree-`n` polynomial constructed from ascending lower-degree list `c : List ℤ`. -/
noncomputable def polyOfAscList (n : ℕ) (c : List ℤ) : Polynomial ℤ :=
  polyOfCoeffs n (fun i => c.getD i.1 0)

/-- **Soundness of `checkCongruenceList` (`O(n^3)` Zero-Duplication Kernel `decide` Engine)**:
whenever `checkCongruenceList n c s U UH d pU D = true` (checkable by pure kernel `decide`
in milliseconds across Lean, `nanoda_bin`, and `con-ron`), it proves BOTH:
1. `((polyOfAscList n c).map ℝ).Splits ∧ ((polyOfAscList n c).map ℝ).Separable ↔ ∀ i : Fin n, 0 < d.getD i.1 0`
2. `(polyHermiteMatrix (polyOfAscList n c) n).det = D`! -/
theorem splits_real_and_separable_and_det_of_checkCongruenceList
    (n : ℕ) (c s : List ℤ) (U UH : List (List ℤ)) (d : List ℤ) (pU D : ℤ)
    (hok : checkCongruenceList n c s U UH d pU D = true) :
    ((((polyOfAscList n c).map (Int.castRingHom ℝ)).Splits ∧
      ((polyOfAscList n c).map (Int.castRingHom ℝ)).Separable) ↔
      ∀ i : Fin n, 0 < d.getD i.1 0) ∧
    (polyHermiteMatrix (polyOfAscList n c) n).det = D := by
  dsimp only [checkCongruenceList] at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hs0, hnewt⟩, htri⟩, hdiag⟩, huh⟩, hmul⟩, hpU⟩, hdet⟩
  let cFn : Fin n → ℤ := fun i => c.getD i.1 0
  let UMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (U.getD i.1 []).getD j.1 0
  let dFn : Fin n → ℤ := fun i => d.getD i.1 0
  have hs0' : s.getD 0 0 = (n : ℤ) := beq_iff_eq.mp hs0
  have hstep' : ∀ k < 2 * n - 1, s.getD (k + 1) 0 = newtonListStep n c s k := fun k hk =>
    beq_iff_eq.mp (List.all_eq_true.mp hnewt k (List.mem_range.mpr hk))
  have hs_eq : ∀ k < 2 * n, s.getD k 0 = newtonPowerSumOfFn n cFn k :=
    newtonListStep_sound n c s hs0' hstep'
  have hU_tri : ∀ i j : Fin n, i < j → UMat i j = 0 := by
    intro i j hij
    have hi : i.1 ∈ List.range n := List.mem_range.mpr i.isLt
    have hj : j.1 ∈ List.range n := List.mem_range.mpr j.isLt
    have h1 := List.all_eq_true.mp htri i.1 hi
    have h2 := List.all_eq_true.mp h1 j.1 hj
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h2
    have hlt : i.1 < j.1 := hij
    rcases h2 with hnot | heq
    · exact False.elim (hnot hlt)
    · exact heq
  have hU_diag : ∀ i : Fin n, UMat i i ≠ 0 := by
    intro i
    have hi : i.1 ∈ List.range n := List.mem_range.mpr i.isLt
    have h1 := List.all_eq_true.mp hdiag i.1 hi
    simpa [UMat] using h1
  have hgetH : ∀ (a k : Fin n),
      s.getD (a.1 + k.1) 0 = hermiteMatrixOfFn n cFn a k := fun a k =>
    hs_eq (a.1 + k.1) (by omega)
  have hsum_eq : ∀ (g : Fin n → ℤ) (f : ℕ → ℤ), (∀ k : Fin n, g k = f k.1) →
      ∑ k : Fin n, g k = (List.range n).foldl (fun acc k => acc + f k) 0 := fun g f hgf => by
    rw [Finset.sum_congr rfl (fun k _ => hgf k), sum_fin_eq_foldl_range]
  have hgetUH : ∀ (i k : Fin n),
      (UH.getD i.1 []).getD k.1 0 = (UMat * hermiteMatrixOfFn n cFn) i k := by
    intro i k
    have hi : i.1 ∈ List.range n := List.mem_range.mpr i.isLt
    have hk : k.1 ∈ List.range n := List.mem_range.mpr k.isLt
    have h1 := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp huh i.1 hi) k.1 hk)
    rw [← h1, Matrix.mul_apply]
    symm
    exact hsum_eq _ _ fun a => by
      simp only [UMat, Matrix.of_apply]
      rw [hgetH a k]
  have hfac : UMat * hermiteMatrixOfFn n cFn * UMatᵀ = Matrix.diagonal dFn := by
    ext i j
    have hi : i.1 ∈ List.range n := List.mem_range.mpr i.isLt
    have hj : j.1 ∈ List.range n := List.mem_range.mpr j.isLt
    have h2 := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hmul i.1 hi) j.1 hj)
    rw [Matrix.mul_apply]
    have hlhs :
        ∑ k : Fin n, (UMat * hermiteMatrixOfFn n cFn) i k * UMatᵀ k j =
          (List.range n).foldl (fun acc k =>
            acc + (UH.getD i.1 []).getD k 0 * (U.getD j.1 []).getD k 0) 0 :=
      hsum_eq _ _ fun k => by
        rw [← hgetUH i k]
        rfl
    rw [hlhs, h2]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal, dFn]
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [Matrix.diagonal, hij, hne]
  have hD : (∏ i : Fin n, UMat i i) ^ 2 * D = ∏ i : Fin n, dFn i := by
    have hpU' : (List.range n).foldl (fun acc i => acc * (U.getD i []).getD i 0) 1 = pU :=
      beq_iff_eq.mp hpU
    have hdet' : pU * pU * D = (List.range n).foldl (fun acc i => acc * d.getD i 0) 1 :=
      beq_iff_eq.mp hdet
    simp only [UMat, Matrix.of_apply, dFn]
    rw [prod_fin_eq_foldl_range n (fun i => (U.getD i []).getD i 0),
      prod_fin_eq_foldl_range n (fun i => d.getD i 0), hpU', sq]
    exact hdet'
  exact splits_real_and_separable_and_det_of_coeffs_congruence cFn UMat dFn D hU_tri hU_diag hfac hD

/-- Pure-structural-list Boolean check that all `n` pivots `d[0..n-1]` are strictly positive. -/
def allPosList (n : ℕ) (d : List ℤ) : Bool :=
  (List.range n).all fun i => decide (0 < d.getD i 0)

/-- Instant pure-kernel `decide` certification of **total reality + exact discriminant**. -/
theorem totallyReal_and_det_of_checkCongruenceList
    (n : ℕ) (c s : List ℤ) (U UH : List (List ℤ)) (d : List ℤ) (pU D : ℤ)
    (hok : checkCongruenceList n c s U UH d pU D = true)
    (hpos : allPosList n d = true) :
    (((polyOfAscList n c).map (Int.castRingHom ℝ)).Splits ∧
     ((polyOfAscList n c).map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix (polyOfAscList n c) n).det = D := by
  have h := splits_real_and_separable_and_det_of_checkCongruenceList n c s U UH d pU D hok
  refine ⟨h.1.mpr fun i => ?_, h.2⟩
  have hi := List.all_eq_true.mp hpos i.1 (List.mem_range.mpr i.isLt)
  exact of_decide_eq_true hi

/-- Instant pure-kernel `decide` certification of **non-total-reality + exact discriminant**
(e.g. `NEG-M51` positive-discriminant complex-root ghosts and `NEG-M52` false-positive traps). -/
theorem not_totallyReal_and_det_of_checkCongruenceList
    (n : ℕ) (c s : List ℤ) (U UH : List (List ℤ)) (d : List ℤ) (pU D : ℤ) (k : ℕ)
    (hk : k < n) (hok : checkCongruenceList n c s U UH d pU D = true)
    (hneg : decide (d.getD k 0 ≤ 0) = true) :
    ¬ (((polyOfAscList n c).map (Int.castRingHom ℝ)).Splits ∧
       ((polyOfAscList n c).map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix (polyOfAscList n c) n).det = D := by
  have h := splits_real_and_separable_and_det_of_checkCongruenceList n c s U UH d pU D hok
  refine ⟨fun htr => ?_, h.2⟩
  have hpos := h.1.mp htr ⟨k, hk⟩
  have hle : d.getD k 0 ≤ 0 := of_decide_eq_true hneg
  linarith

end MorpheusMathlib.HermiteSylvester

end
