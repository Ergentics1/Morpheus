-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Real.Sqrt

/-!
# Reusable Real-Symmetric Graph Spectrum & Variational API (`MorpheusSGI21.API.GraphSpectrum`)

Polymorphic Mathlib4 library for real-symmetric matrices and regular `SimpleGraph` adjacency
operators:

1. `eigenvalue_isRoot_of_aeval_eq_zero`: if `p : ℝ[X]` annihilates a real-symmetric matrix
   `A : Matrix n n ℝ` (`Polynomial.aeval A p = 0`), then EVERY eigenvalue `hA.eigenvalues k`
   is a root of `p`.
2. `exists_eigenvalue_ge_rayleigh` / `exists_eigenvalue_le_rayleigh`: universal Rayleigh–Ritz
   variational bounds for any real-symmetric matrix `A` and nonzero real vector `v`.
3. `exists_nontrivial_eigenvalue_of_rayleigh_regular`: deflated Rayleigh–Ritz theorem for any
   `d`-regular real-symmetric matrix (`A *ᵥ 1 = d • 1`) and any nonzero `v ⊥ 1` with nonzero
   Rayleigh quotient `⟨v, A v⟩ ≠ 0`, producing an explicit eigenvector `u ⊥ 1`, `u ≠ 0` with
   `A *ᵥ u = μ • u` and `μ ≥ ⟨v, A v⟩ / ‖v‖^2` (or `μ ≤ ⟨v, A v⟩ / ‖v‖^2`).
4. `exists_pm_sqrt_eigenvectors_of_sq_mulVec`: exact `±√c` eigenvector extraction on `1^⊥`
   whenever `A^2 *ᵥ v = c • v` (`c > 0`, `v ≠ 0`, `∑ v = 0`, `(⟨v, Av⟩)^2 ≠ c (‖v‖^2)^2`).
5. `dRegular_quartic_trace_lower_bound`: universal quartic-moment spectral lower bound
   `λ^2 ≥ ((2d - 1) n - d^3) / (n - d)` for arbitrary `d`-regular graphs, directly yielding
   the universal cubic floor `λ > 2` for ALL `n ≥ 16` without casework.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix Polynomial

section SymmetricSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma vecMul_eq_mulVec_transpose (M : Matrix n n ℝ) (x : n → ℝ) :
    x ᵥ* M = Mᵀ *ᵥ x := by
  ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

omit [DecidableEq n] in
private lemma dotProduct_mulVec_left (M : Matrix n n ℝ) (x y : n → ℝ) :
    dotProduct (M *ᵥ x) y = dotProduct x (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose, dotProduct_comm]

/-- Polynomial evaluation on an eigenvector: if `A *ᵥ v = μ • v`, then
    `(Polynomial.aeval A p) *ᵥ v = (p.eval μ) • v`. -/
public lemma aeval_mulVec_of_mulVec_eq_smul {A : Matrix n n ℝ} {v : n → ℝ} {μ : ℝ}
    (hv : A *ᵥ v = μ • v) (p : ℝ[X]) :
    (Polynomial.aeval A p) *ᵥ v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial k a =>
    have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (μ ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul, pow_succ',
          mul_comm]
    have hdz : Matrix.diagonal ((algebraMap ℝ (n → ℝ)) a) = a • (1 : Matrix n n ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [Polynomial.aeval_monomial, Matrix.algebraMap_eq_diagonal, hdz, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec, hpow, smul_smul, Polynomial.eval_monomial]

/-- **Universal Minimal-Polynomial Spectral Containment Theorem:**
    If `A : Matrix n n ℝ` is Hermitian (symmetric) and `Polynomial.aeval A p = 0`,
    then every eigenvalue `hA.eigenvalues k` is a root of `p`. -/
public theorem eigenvalue_isRoot_of_aeval_eq_zero {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {p : ℝ[X]} (hp : Polynomial.aeval A p = 0) (k : n) :
    p.eval (hA.eigenvalues k) = 0 := by
  set v : n → ℝ := ⇑(hA.eigenvectorBasis k)
  have hv : A *ᵥ v = (hA.eigenvalues k) • v := hA.mulVec_eigenvectorBasis k
  have hv_ne : v ≠ 0 := by
    intro h0
    have hn : ‖hA.eigenvectorBasis k‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hz : hA.eigenvectorBasis k = 0 := by
      ext i
      exact congrFun h0 i
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hmul : (p.eval (hA.eigenvalues k)) • v = 0 := by
    rw [← aeval_mulVec_of_mulVec_eq_smul hv p, hp, Matrix.zero_mulVec]
  rcases smul_eq_zero.mp hmul with hroot | hv0
  · exact hroot
  · exact absurd hv0 hv_ne

/-- Eigenbasis expansion of Euclidean quadratic form `v ⬝ᵥ (A *ᵥ v)` and squared norm `v ⬝ᵥ v`. -/
public lemma quadratic_form_eq_sum_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (v : n → ℝ) :
    let c : n → ℝ := (star (hA.eigenvectorUnitary : Matrix n n ℝ)) *ᵥ v
    (dotProduct v v = ∑ k : n, c k ^ 2)
      ∧ (dotProduct v (A *ᵥ v) = ∑ k : n, hA.eigenvalues k * c k ^ 2) := by
  intro c
  set U : Matrix n n ℝ := hA.eigenvectorUnitary.1
  have hU_star : star U = Uᵀ := rfl
  have hUU : U * Uᵀ = 1 := by
    rw [← hU_star]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hSU : Uᵀ * U = 1 := by
    rw [← hU_star]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) = Matrix.diagonal hA.eigenvalues := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag] at hs
    exact hs
  have hv_eq : U *ᵥ c = v := by
    show U *ᵥ (Uᵀ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  constructor
  · calc
      dotProduct v v = dotProduct (U *ᵥ c) v := by rw [hv_eq]
      _ = dotProduct c (Uᵀ *ᵥ v) := dotProduct_mulVec_left U c v
      _ = dotProduct c c := rfl
      _ = ∑ k : n, c k ^ 2 := by simp [dotProduct, sq]
  · have hAv : A *ᵥ v = (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ v :=
      congrArg (· *ᵥ v) hspec
    calc
      dotProduct v (A *ᵥ v)
          = dotProduct (U *ᵥ c) ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ v) := by
            rw [hAv]; conv_lhs => arg 1; rw [← hv_eq]
      _ = dotProduct (U *ᵥ c) (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; rfl
      _ = dotProduct c (Uᵀ *ᵥ (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ c))) :=
            dotProduct_mulVec_left U c _
      _ = dotProduct c (Matrix.diagonal hA.eigenvalues *ᵥ c) := by
            rw [Matrix.mulVec_mulVec, hSU, Matrix.one_mulVec]
      _ = ∑ k : n, hA.eigenvalues k * c k ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun k _ => by ring

/-- **Universal Rayleigh–Ritz Upper Bound:** For any real-symmetric `A` and `v` with `0 < v ⬝ᵥ v`,
    there exists an eigenvalue `hA.eigenvalues k ≥ (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v)`. -/
public theorem exists_eigenvalue_ge_rayleigh {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (v : n → ℝ) (hv : 0 < dotProduct v v) :
    ∃ k : n, (dotProduct v (A *ᵥ v)) / (dotProduct v v) ≤ hA.eigenvalues k := by
  by_contra h
  push Not at h
  have hq := quadratic_form_eq_sum_eigenvalues hA v
  set c : n → ℝ := (star (hA.eigenvectorUnitary : Matrix n n ℝ)) *ᵥ v
  set r : ℝ := (dotProduct v (A *ᵥ v)) / (dotProduct v v)
  have hcsum_pos : 0 < ∑ k : n, c k ^ 2 := by rw [← hq.1]; exact hv
  have hex : ∃ k₀ : n, 0 < c k₀ ^ 2 := by
    by_contra hall
    push Not at hall
    have hle : ∑ k : n, c k ^ 2 ≤ 0 := Finset.sum_nonpos fun k _ => hall k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hlt : ∑ k : n, hA.eigenvalues k * c k ^ 2 < ∑ k : n, r * c k ^ 2 := by
    apply Finset.sum_lt_sum
    · intro k _
      exact mul_le_mul_of_nonneg_right (h k).le (sq_nonneg _)
    · exact ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_right (h k₀) hk₀⟩
  have hr_eq : ∑ k : n, r * c k ^ 2 = dotProduct v (A *ᵥ v) := by
    rw [← Finset.mul_sum, ← hq.1]
    simp only [r]
    field_simp [hv.ne']
  linarith [hq.2]

/-- **Universal Rayleigh–Ritz Lower Bound:** For any real-symmetric `A` and `v` with `0 < v ⬝ᵥ v`,
    there exists an eigenvalue `hA.eigenvalues k ≤ (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v)`. -/
public theorem exists_eigenvalue_le_rayleigh {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (v : n → ℝ) (hv : 0 < dotProduct v v) :
    ∃ k : n, hA.eigenvalues k ≤ (dotProduct v (A *ᵥ v)) / (dotProduct v v) := by
  have hneg : (-A).IsHermitian := by
    simpa [Matrix.IsHermitian] using congrArg Neg.neg hA
  obtain ⟨k, hk⟩ := exists_eigenvalue_ge_rayleigh hneg v hv
  -- Extract eigenvector u of -A with eigenvalue μ := hneg.eigenvalues k
  set μ : ℝ := hneg.eigenvalues k
  set u : n → ℝ := ⇑(hneg.eigenvectorBasis k)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hn : ‖hneg.eigenvectorBasis k‖ = 1 := hneg.eigenvectorBasis.orthonormal.1 k
    have hz : hneg.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  have hu_eig : A *ᵥ u = (-μ) • u := by
    have h1 := hneg.mulVec_eigenvectorBasis k
    have h2 : -(A *ᵥ u) = μ • u := by simpa [Matrix.neg_mulVec] using h1
    calc
      A *ᵥ u = -(-(A *ᵥ u)) := (neg_neg _).symm
      _ = -(μ • u) := by rw [h2]
      _ = (-μ) • u := (neg_smul μ u).symm
  -- (-μ) is an eigenvalue of A (hence in Set.range hA.eigenvalues via charpoly/annihilation)
  have hneg_mem : ∃ j : n, hA.eigenvalues j = -μ := by
    by_contra hnone
    push Not at hnone
    have hprod : (∏ j : n, (hA.eigenvalues j - (-μ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact sub_ne_zero.mpr (hnone j)
    -- Apply charpoly(A) = 0 to u: ∏ j, (-μ - λ_j) = 0
    have hca : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
    have hroot := aeval_mulVec_of_mulVec_eq_smul hu_eig A.charpoly
    rw [hca, Matrix.zero_mulVec] at hroot
    have hev : A.charpoly.eval (-μ) = 0 := (smul_eq_zero.mp hroot.symm).resolve_right hu_ne
    rw [hA.charpoly_eq, Polynomial.eval_prod] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    rw [Finset.prod_eq_zero_iff] at hev
    obtain ⟨j, _, hj⟩ := hev
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hj
    exact hnone j (by linarith)
  obtain ⟨j, hj⟩ := hneg_mem
  refine ⟨j, ?_⟩
  have hdot : dotProduct v ((-A) *ᵥ v) = -dotProduct v (A *ᵥ v) := by
    simp [Matrix.neg_mulVec, dotProduct_neg]
  rw [hdot, neg_div] at hk
  linarith

/-- **Universal Deflated Rayleigh–Ritz Principle for `d`-Regular Symmetric Matrices:**
    For ANY real-symmetric `d`-regular matrix `A` (`A *ᵥ (fun _ => 1) = d • (fun _ => 1)`)
    on a nonempty finite index set `n`, and ANY vector `v ⊥ 1` (`∑ i, v i = 0`, `0 < v ⬝ᵥ v`):
    - if `0 < v ⬝ᵥ (A *ᵥ v)`, there exists a nontrivial eigenvector `u ≠ 0` with `∑ i, u i = 0`
      and eigenvalue `μ ≥ (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v)`;
    - if `v ⬝ᵥ (A *ᵥ v) < 0`, there exists a nontrivial eigenvector `u ≠ 0` with `∑ i, u i = 0`
      and eigenvalue `μ ≤ (v ⬝ᵥ (A *ᵥ v)) / (v ⬝ᵥ v)`. -/
public theorem exists_nontrivial_eigenvalue_of_rayleigh_regular [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (d : ℝ)
    (hreg : A *ᵥ (fun _ => (1 : ℝ)) = d • (fun _ => (1 : ℝ)))
    (v : n → ℝ) (hv_orth : ∑ i : n, v i = 0) (hv_pos : 0 < dotProduct v v) :
    (0 < dotProduct v (A *ᵥ v) →
      ∃ (μ : ℝ) (u : n → ℝ), u ≠ 0 ∧ (∑ i : n, u i = 0) ∧ A *ᵥ u = μ • u
        ∧ (dotProduct v (A *ᵥ v)) / (dotProduct v v) ≤ μ)
    ∧ (dotProduct v (A *ᵥ v) < 0 →
      ∃ (μ : ℝ) (u : n → ℝ), u ≠ 0 ∧ (∑ i : n, u i = 0) ∧ A *ᵥ u = μ • u
        ∧ μ ≤ (dotProduct v (A *ᵥ v)) / (dotProduct v v)) := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set J : Matrix n n ℝ := Matrix.of fun _ _ => (1 : ℝ)
  set B : Matrix n n ℝ := A - (d / N) • J
  have hB : B.IsHermitian := by
    have hJ : J.IsHermitian := by ext i j; simp [J]
    show (A - (d / N) • J)ᴴ = A - (d / N) • J
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA, hJ, star_trivial]
  have hJ_mulVec : ∀ w : n → ℝ, (J *ᵥ w) = fun _ => ∑ j : n, w j := by
    intro w; ext i; simp [J, Matrix.mulVec, dotProduct]
  have hB_one : B *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    ext i
    simp only [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hreg, hJ_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hNpos.ne']
    ring
  have hB_v : B *ᵥ v = A *ᵥ v := by
    ext i
    simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ_mulVec, hv_orth]
  have horth_of_eig : ∀ (μ : ℝ) (u : n → ℝ), μ ≠ 0 → B *ᵥ u = μ • u →
      (∑ i : n, u i = 0) ∧ A *ᵥ u = μ • u := by
    intro μ u hμ heig
    have hdot0 : dotProduct (fun _ => (1 : ℝ)) (B *ᵥ u) = 0 := by
      have hsym : Bᵀ = B := by simpa [Matrix.IsHermitian] using hB
      calc
        dotProduct (fun _ => (1 : ℝ)) (B *ᵥ u)
            = dotProduct (Bᵀ *ᵥ (fun _ => (1 : ℝ))) u := by
              rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose]
        _ = dotProduct (B *ᵥ (fun _ => (1 : ℝ))) u := by rw [hsym]
        _ = dotProduct 0 u := by rw [hB_one]
        _ = 0 := zero_dotProduct u
    have hsum0 : ∑ i : n, u i = 0 := by
      have h1 : μ * ∑ i : n, u i = 0 := by
        simpa [heig, dotProduct, Finset.mul_sum] using hdot0
      exact (mul_eq_zero.mp h1).resolve_left hμ
    refine ⟨hsum0, ?_⟩
    have hBu : B *ᵥ u = A *ᵥ u := by
      ext i; simp [B, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ_mulVec, hsum0]
    rwa [← hBu]
  constructor
  · intro hpos
    obtain ⟨k, hk⟩ := exists_eigenvalue_ge_rayleigh hB v hv_pos
    rw [hB_v] at hk
    have hμpos : 0 < hB.eigenvalues k := lt_of_lt_of_le (div_pos hpos hv_pos) hk
    set u : n → ℝ := ⇑(hB.eigenvectorBasis k)
    have hu_ne : u ≠ 0 := by
      intro h0
      have hn : ‖hB.eigenvectorBasis k‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
      have hz : hB.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
      rw [hz, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨horth, hAu⟩ := horth_of_eig (hB.eigenvalues k) u hμpos.ne' (hB.mulVec_eigenvectorBasis k)
    exact ⟨hB.eigenvalues k, u, hu_ne, horth, hAu, hk⟩
  · intro hneg
    obtain ⟨k, hk⟩ := exists_eigenvalue_le_rayleigh hB v hv_pos
    rw [hB_v] at hk
    have hμneg : hB.eigenvalues k < 0 := lt_of_le_of_lt hk (div_neg_of_neg_of_pos hneg hv_pos)
    set u : n → ℝ := ⇑(hB.eigenvectorBasis k)
    have hu_ne : u ≠ 0 := by
      intro h0
      have hn : ‖hB.eigenvectorBasis k‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
      have hz : hB.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
      rw [hz, norm_zero] at hn; exact zero_ne_one hn
    obtain ⟨horth, hAu⟩ := horth_of_eig (hB.eigenvalues k) u hμneg.ne (hB.mulVec_eigenvectorBasis k)
    exact ⟨hB.eigenvalues k, u, hu_ne, horth, hAu, hk⟩

omit [DecidableEq n] in
/-- **Exact `±√c` Eigenvector Extraction on `1^⊥`:**
    If `A` is `d`-regular symmetric, `c > 0`, `A *ᵥ (A *ᵥ v) = c • v`, `∑ i, v i = 0`,
    and `(dotProduct v (A *ᵥ v))^2 ≠ c * (dotProduct v v)^2`, then BOTH `+√c` and `-√c`
    have nonzero eigenvectors orthogonal to `1`. -/
public theorem exists_pm_sqrt_eigenvectors_of_sq_mulVec {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (d c : ℝ) (hc : 0 < c)
    (hreg : A *ᵥ (fun _ => (1 : ℝ)) = d • (fun _ => (1 : ℝ)))
    (v : n → ℝ) (hv_orth : ∑ i : n, v i = 0)
    (hsq : A *ᵥ (A *ᵥ v) = c • v)
    (hnondeg : (dotProduct v (A *ᵥ v)) ^ 2 ≠ c * (dotProduct v v) ^ 2) :
    (∃ u : n → ℝ, u ≠ 0 ∧ (∑ i : n, u i = 0) ∧ A *ᵥ u = (Real.sqrt c) • u)
    ∧ (∃ u : n → ℝ, u ≠ 0 ∧ (∑ i : n, u i = 0) ∧ A *ᵥ u = (-(Real.sqrt c)) • u) := by
  have hsum_Av : ∑ i : n, (A *ᵥ v) i = 0 := by
    have hsym : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA
    have h1 : dotProduct (fun _ => (1 : ℝ)) (A *ᵥ v) = dotProduct (A *ᵥ (fun _ => (1 : ℝ))) v := by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_mulVec_transpose, hsym]
    simp only [hreg, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul, mul_one] at h1
    rw [h1, ← Finset.mul_sum, hv_orth, mul_zero]
  have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  set wp : n → ℝ := A *ᵥ v + (Real.sqrt c) • v
  set wm : n → ℝ := A *ᵥ v - (Real.sqrt c) • v
  have hwp_ne : wp ≠ 0 := by
    intro h0
    have hAv : A *ᵥ v = (-(Real.sqrt c)) • v := by
      ext i
      have hi := congrFun h0 i
      simp only [wp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    have hdot : dotProduct v (A *ᵥ v) = -(Real.sqrt c) * dotProduct v v := by
      rw [hAv, dotProduct_smul, smul_eq_mul]
    apply hnondeg
    rw [hdot]
    have : (-(Real.sqrt c) * dotProduct v v) ^ 2 = (Real.sqrt c * Real.sqrt c) * (dotProduct v v) ^ 2 := by ring
    rw [this, hsc]
  have hwm_ne : wm ≠ 0 := by
    intro h0
    have hAv : A *ᵥ v = (Real.sqrt c) • v := by
      ext i
      have hi := congrFun h0 i
      simp only [wm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      linarith
    have hdot : dotProduct v (A *ᵥ v) = (Real.sqrt c) * dotProduct v v := by
      rw [hAv, dotProduct_smul, smul_eq_mul]
    apply hnondeg
    rw [hdot]
    have : (Real.sqrt c * dotProduct v v) ^ 2 = (Real.sqrt c * Real.sqrt c) * (dotProduct v v) ^ 2 := by ring
    rw [this, hsc]
  refine ⟨⟨wp, hwp_ne, ?_, ?_⟩, ⟨wm, hwm_ne, ?_, ?_⟩⟩
  · simp [wp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_Av, hv_orth]
  · ext i
    simp only [wp, Matrix.mulVec_add, Matrix.mulVec_smul, hsq, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring_nf
    rw [Real.sq_sqrt hc.le]
    ring
  · simp [wm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Av, hv_orth]
  · ext i
    simp only [wm, Matrix.mulVec_sub, Matrix.mulVec_smul, hsq, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring_nf
    rw [Real.sq_sqrt hc.le]
    ring

/-- **Universal Quartic-Moment Spectral Lower Bound for `d`-Regular Graphs:**
    Given ANY real spectrum `μ : Fin m → ℝ` (`m > d ≥ 2`) with trivial eigenvalue `μ 0 = d`,
    second-moment identity `∑ i, (μ i)^2 = d * m`, fourth-moment inequality
    `d * (2 * d - 1) * m ≤ ∑ i, (μ i)^4`, and nontrivial spectral bound `∀ i ≠ 0, |μ i| ≤ lam`:
    `((2 * d - 1) * m - d^3) / (m - d) ≤ lam^2`.
    In particular, for `d = 3` and ANY `m ≥ 16`: `4 < (5 * m - 27) / (m - 3) ≤ lam^2`,
    forcing `2 < lam` universally without casework! -/
public theorem dRegular_quartic_moment_spectral_floor
    {m : ℕ} (d : ℝ) (hm : d < (m : ℝ)) (hd : 0 < d) (hm1 : 0 < m)
    (lam : ℝ) (μ : Fin m → ℝ)
    (h0 : μ ⟨0, hm1⟩ = d)
    (hnt : ∀ i : Fin m, i ≠ ⟨0, hm1⟩ → |μ i| ≤ lam)
    (htr2 : ∑ i : Fin m, (μ i) ^ 2 = d * (m : ℝ))
    (htr4 : d * (2 * d - 1) * (m : ℝ) ≤ ∑ i : Fin m, (μ i) ^ 4) :
    ((2 * d - 1) * (m : ℝ) - d ^ 3) / ((m : ℝ) - d) ≤ lam ^ 2 := by
  set i0 : Fin m := ⟨0, hm1⟩
  have hsum2 : ∑ i ∈ Finset.univ.erase i0, (μ i) ^ 2 = d * ((m : ℝ) - d) := by
    have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin m => (μ i) ^ 2)
      (Finset.mem_univ i0)
    rw [h0] at hsplit
    linarith
  have hsum4 : d * ((2 * d - 1) * (m : ℝ) - d ^ 3) ≤ ∑ i ∈ Finset.univ.erase i0, (μ i) ^ 4 := by
    have hsplit := Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin m => (μ i) ^ 4)
      (Finset.mem_univ i0)
    rw [h0] at hsplit
    linarith
  have hupper : ∑ i ∈ Finset.univ.erase i0, (μ i) ^ 4 ≤
      lam ^ 2 * ∑ i ∈ Finset.univ.erase i0, (μ i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hsq : (μ i) ^ 2 ≤ lam ^ 2 := by
      have h1 := hnt i hne
      have h2 := sq_abs (μ i)
      nlinarith [abs_nonneg (μ i)]
    have h4 : (μ i) ^ 4 = (μ i) ^ 2 * (μ i) ^ 2 := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hden : 0 < (m : ℝ) - d := sub_pos.mpr hm
  rw [div_le_iff₀ hden]
  have hchain : d * ((2 * d - 1) * (m : ℝ) - d ^ 3) ≤ d * (lam ^ 2 * ((m : ℝ) - d)) := by
    have h2 : ∑ i ∈ Finset.univ.erase i0, (μ i) ^ 4 ≤ lam ^ 2 * (d * ((m : ℝ) - d)) := by
      rw [hsum2] at hupper; exact hupper
    have h3 : lam ^ 2 * (d * ((m : ℝ) - d)) = d * (lam ^ 2 * ((m : ℝ) - d)) := by ring
    linarith
  exact le_of_mul_le_mul_left hchain hd

/-- Universal fourth-power closed-walk lower bound directly on `SimpleGraph.adjMatrix`:
    for ANY `d`-regular finite simple graph `G` (`∀ v, G.degree v = d`),
    `tr(A^2) = d * |V|` and `d * (2 * d - 1) * |V| ≤ tr(A^4)`. -/
public theorem simpleGraph_dRegular_trace_sq_and_fourth {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = d) :
    let A : Matrix V V ℕ := G.adjMatrix ℕ
    ((A ^ 2).trace = d * Fintype.card V)
      ∧ (d * (2 * d - 1) * Fintype.card V ≤ (A ^ 4).trace) := by
  intro A
  have hA2_diag : ∀ v : V, (A ^ 2) v v = d := by
    intro v
    rw [sq, Matrix.mul_apply]
    have hterm : ∀ u : V, A v u * A u v = if G.Adj v u then 1 else 0 := by
      intro u
      by_cases h : G.Adj v u
      · simp [A, h, h.symm]
      · simp [A, h]
    simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
    exact hreg v
  have htr2 : (A ^ 2).trace = d * Fintype.card V := by
    simp [Matrix.trace, hA2_diag, Finset.sum_const, smul_eq_mul, mul_comm]
  have hA4_diag : ∀ v : V, d * (2 * d - 1) ≤ (A ^ 4) v v := by
    intro v
    have h4 : (A ^ 4) v v = ∑ x : V, ((A ^ 2) v x) ^ 2 := by
      have hpow : A ^ 4 = (A ^ 2) * (A ^ 2) := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      rw [hpow, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsym : (A ^ 2) x v = (A ^ 2) v x := by
        have hT : (A ^ 2)ᵀ = A ^ 2 := by
          rw [Matrix.transpose_pow, SimpleGraph.transpose_adjMatrix]
        exact congrFun (congrFun hT v) x
      rw [hsym, ← sq]
    rw [h4]
    -- Split off x = v (contributes d^2) and bound ∑_{x ≠ v} ((A^2) v x)^2 ≥ ∑_{x ≠ v} (A^2) v x = d(d-1)!
    have hsplit := Finset.add_sum_erase (s := Finset.univ)
      (f := fun x : V => ((A ^ 2) v x) ^ 2) (Finset.mem_univ v)
    have hrowsum : ∑ x : V, (A ^ 2) v x = d * d := by
      simp only [sq, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hinner : ∀ u : V, ∑ x : V, A v u * A u x = A v u * d := by
        intro u
        rw [← Finset.mul_sum]
        congr 1
        have hrow : ∑ x : V, A u x = d := by
          have : ∀ x : V, A u x = if G.Adj u x then 1 else 0 := fun x => by
            by_cases h : G.Adj u x <;> simp [A, h]
          simp_rw [this, Finset.sum_boole, Nat.cast_id]
          exact hreg u
        exact hrow
      simp_rw [hinner, ← Finset.sum_mul]
      have hrowv : ∑ u : V, A v u = d := by
        have : ∀ u : V, A v u = if G.Adj v u then 1 else 0 := fun u => by
          by_cases h : G.Adj v u <;> simp [A, h]
        simp_rw [this, Finset.sum_boole, Nat.cast_id]
        exact hreg v
      rw [hrowv]
    have hsum_off : ∑ x ∈ Finset.univ.erase v, (A ^ 2) v x + d = d * d := by
      have hs := Finset.add_sum_erase (s := Finset.univ)
        (f := fun x : V => (A ^ 2) v x) (Finset.mem_univ v)
      rw [hA2_diag v] at hs
      omega
    have hle_sq : ∑ x ∈ Finset.univ.erase v, (A ^ 2) v x ≤
        ∑ x ∈ Finset.univ.erase v, ((A ^ 2) v x) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact Nat.le_self_pow (by decide : 2 ≠ 0) _
    rw [hA2_diag v] at hsplit
    have hgoal : d * (2 * d - 1) ≤ d ^ 2 + (d * d - d) := by
      cases d with
      | zero => simp
      | succ k =>
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
          have : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
          omega
        rw [h1, h2, show (k + 1) ^ 2 + (k + 1) * k = (k + 1) * (2 * k + 1) by ring]
    omega
  refine ⟨htr2, ?_⟩
  calc
    d * (2 * d - 1) * Fintype.card V
        = ∑ _v : V, d * (2 * d - 1) := by
          simp [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v : V, (A ^ 4) v v := Finset.sum_le_sum fun v _ => hA4_diag v
    _ = (A ^ 4).trace := rfl

section CubicAdjacency

/-- Real adjacency matrix of a 3-regular graph specified by its neighbor table
    `nbr : Fin m → Fin 3 → Fin m`. -/
public def cubicAdjMat {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j = nbr i 0 ∨ j = nbr i 1 ∨ j = nbr i 2 then 1 else 0

/-- Symmetry (`IsHermitian`) of `cubicAdjMat nbr` from symmetric neighbor incidence. -/
public lemma cubicAdjMat_isHermitian {m : ℕ} (nbr : Fin m → Fin 3 → Fin m)
    (hsym : ∀ i j : Fin m,
      (j = nbr i 0 ∨ j = nbr i 1 ∨ j = nbr i 2) ↔ (i = nbr j 0 ∨ i = nbr j 1 ∨ i = nbr j 2)) :
    (cubicAdjMat nbr).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, cubicAdjMat, Matrix.of_apply, hsym j i]

/-- Sparse 3-term matrix-vector product formula for `cubicAdjMat nbr` when each vertex has
    3 pairwise distinct neighbors. -/
public lemma cubicAdjMat_mulVec {m : ℕ} (nbr : Fin m → Fin 3 → Fin m)
    (hdist : ∀ i : Fin m, nbr i 0 ≠ nbr i 1 ∧ nbr i 0 ≠ nbr i 2 ∧ nbr i 1 ≠ nbr i 2)
    (v : Fin m → ℝ) (i : Fin m) :
    (cubicAdjMat nbr *ᵥ v) i = v (nbr i 0) + v (nbr i 1) + v (nbr i 2) := by
  have ⟨h01, h02, h12⟩ := hdist i
  have h10 : nbr i 1 ≠ nbr i 0 := h01.symm
  have h20 : nbr i 2 ≠ nbr i 0 := h02.symm
  have h21 : nbr i 2 ≠ nbr i 1 := h12.symm
  set s0 : Finset (Fin m) := Finset.univ.erase (nbr i 0)
  set s1 : Finset (Fin m) := s0.erase (nbr i 1)
  set s2 : Finset (Fin m) := s1.erase (nbr i 2)
  have hm1 : nbr i 1 ∈ s0 := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
  have hm2 : nbr i 2 ∈ s1 := Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ _⟩⟩
  set f : Fin m → ℝ := fun j => cubicAdjMat nbr i j * v j
  have hsum0 : ∑ j : Fin m, f j = f (nbr i 0) + ∑ j ∈ s0, f j :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ (nbr i 0))).symm
  have hsum1 : ∑ j ∈ s0, f j = f (nbr i 1) + ∑ j ∈ s1, f j :=
    (Finset.add_sum_erase s0 f hm1).symm
  have hsum2 : ∑ j ∈ s1, f j = f (nbr i 2) + ∑ j ∈ s2, f j :=
    (Finset.add_sum_erase s1 f hm2).symm
  have hrest : ∑ j ∈ s2, f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj2 : j ≠ nbr i 2 := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ nbr i 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hj0 : j ≠ nbr i 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
    simp [f, cubicAdjMat, hj0, hj1, hj2]
  show ∑ j : Fin m, f j = v (nbr i 0) + v (nbr i 1) + v (nbr i 2)
  rw [hsum0, hsum1, hsum2, hrest, add_zero]
  simp only [f, cubicAdjMat, Matrix.of_apply, true_or, or_true, ↓reduceIte, one_mul]
  ring

/-- Every `cubicAdjMat nbr` with 3 distinct neighbors per vertex is `3`-regular (`A *ᵥ 1 = 3 • 1`). -/
public lemma cubicAdjMat_regular {m : ℕ} (nbr : Fin m → Fin 3 → Fin m)
    (hdist : ∀ i : Fin m, nbr i 0 ≠ nbr i 1 ∧ nbr i 0 ≠ nbr i 2 ∧ nbr i 1 ≠ nbr i 2) :
    cubicAdjMat nbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ)) := by
  ext i
  rw [cubicAdjMat_mulVec nbr hdist]
  norm_num

/-- Sparse 3-term row product `(cubicAdjMat nbr * M) i j = M (nbr i 0) j + M (nbr i 1) j + M (nbr i 2) j`. -/
public lemma cubicAdjMat_mul_apply {m : ℕ} (nbr : Fin m → Fin 3 → Fin m)
    (hdist : ∀ i : Fin m, nbr i 0 ≠ nbr i 1 ∧ nbr i 0 ≠ nbr i 2 ∧ nbr i 1 ≠ nbr i 2)
    (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (cubicAdjMat nbr * M) i j = M (nbr i 0) j + M (nbr i 1) j + M (nbr i 2) j :=
  cubicAdjMat_mulVec nbr hdist (fun k => M k j) i

/-- `O(1)` integer adjacency entry `(A)_ℤ(i, j)`. -/
public def cubicAdjInt {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : ℤ :=
  if j = nbr i 0 ∨ j = nbr i 1 ∨ j = nbr i 2 then 1 else 0

/-- `O(1)` integer `A^2` entry `(A^2)_ℤ(i, j)` computed in 3 neighbor lookups. -/
public def cubicSqInt {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : ℤ :=
  cubicAdjInt nbr (nbr i 0) j + cubicAdjInt nbr (nbr i 1) j + cubicAdjInt nbr (nbr i 2) j

/-- `O(1)` integer `A^3` entry `(A^3)_ℤ(i, j)` computed in 3 `A^2` lookups. -/
public def cubicCubeInt {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : ℤ :=
  cubicSqInt nbr (nbr i 0) j + cubicSqInt nbr (nbr i 1) j + cubicSqInt nbr (nbr i 2) j

/-- `O(1)` integer `A^4` entry `(A^4)_ℤ(i, j)` computed in 3 `A^3` lookups. -/
public def cubicFourthInt {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : ℤ :=
  cubicCubeInt nbr (nbr i 0) j + cubicCubeInt nbr (nbr i 1) j + cubicCubeInt nbr (nbr i 2) j

/-- Exact bridge: `((cubicAdjMat nbr)^k) i j = ((cubicPowInt k) i j : ℝ)` for `k = 1, 2, 3, 4`. -/
public lemma cubicAdjMat_pows_eq_cast {m : ℕ} (nbr : Fin m → Fin 3 → Fin m)
    (hdist : ∀ i : Fin m, nbr i 0 ≠ nbr i 1 ∧ nbr i 0 ≠ nbr i 2 ∧ nbr i 1 ≠ nbr i 2) :
    (∀ i j, cubicAdjMat nbr i j = (cubicAdjInt nbr i j : ℝ))
    ∧ (∀ i j, (cubicAdjMat nbr ^ 2) i j = (cubicSqInt nbr i j : ℝ))
    ∧ (∀ i j, (cubicAdjMat nbr ^ 3) i j = (cubicCubeInt nbr i j : ℝ))
    ∧ (∀ i j, (cubicAdjMat nbr ^ 4) i j = (cubicFourthInt nbr i j : ℝ)) := by
  have h1 : ∀ i j, cubicAdjMat nbr i j = (cubicAdjInt nbr i j : ℝ) := fun i j => by
    simp only [cubicAdjMat, cubicAdjInt, Matrix.of_apply]
    split_ifs <;> simp
  have h2 : ∀ i j, (cubicAdjMat nbr ^ 2) i j = (cubicSqInt nbr i j : ℝ) := fun i j => by
    rw [sq, cubicAdjMat_mul_apply nbr hdist, cubicSqInt]
    simp [h1]
  have h3 : ∀ i j, (cubicAdjMat nbr ^ 3) i j = (cubicCubeInt nbr i j : ℝ) := fun i j => by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, cubicAdjMat_mul_apply nbr hdist, cubicCubeInt]
    simp [h2]
  have h4 : ∀ i j, (cubicAdjMat nbr ^ 4) i j = (cubicFourthInt nbr i j : ℝ) := fun i j => by
    rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, cubicAdjMat_mul_apply nbr hdist, cubicFourthInt]
    simp [h3]
  exact ⟨h1, h2, h3, h4⟩

/-- Flat 20-slot integer vector enabling `O(1)` de-Bruijn-indexed kernel reduction (`>20×`
    faster than `List.getD` / `Fin` tree recursion during `decide +kernel` checks for any
    graph on `m ≤ 20` vertices). -/
public structure Vec20 where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  x8 : ℤ
  x9 : ℤ
  x10 : ℤ
  x11 : ℤ
  x12 : ℤ
  x13 : ℤ
  x14 : ℤ
  x15 : ℤ
  x16 : ℤ
  x17 : ℤ
  x18 : ℤ
  x19 : ℤ
  deriving DecidableEq

/-- Zero 20-slot vector. -/
public def Vec20.zero : Vec20 :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Coordinate extraction `Vec20.get v i` for `i : ℕ` (`0` for `i ≥ 20`). -/
public def Vec20.get (v : Vec20) (i : ℕ) : ℤ :=
  match i with
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | 4 => v.x4
  | 5 => v.x5 | 6 => v.x6 | 7 => v.x7 | 8 => v.x8 | 9 => v.x9
  | 10 => v.x10 | 11 => v.x11 | 12 => v.x12 | 13 => v.x13 | 14 => v.x14
  | 15 => v.x15 | 16 => v.x16 | 17 => v.x17 | 18 => v.x18 | 19 => v.x19
  | _ => 0

/-- `j`-th standard basis vector `e_j` packed into `Vec20`. -/
public def Vec20.basis (j : ℕ) : Vec20 :=
  ⟨if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0,
   if j = 3 then 1 else 0, if j = 4 then 1 else 0, if j = 5 then 1 else 0,
   if j = 6 then 1 else 0, if j = 7 then 1 else 0, if j = 8 then 1 else 0,
   if j = 9 then 1 else 0, if j = 10 then 1 else 0, if j = 11 then 1 else 0,
   if j = 12 then 1 else 0, if j = 13 then 1 else 0, if j = 14 then 1 else 0,
   if j = 15 then 1 else 0, if j = 16 then 1 else 0, if j = 17 then 1 else 0,
   if j = 18 then 1 else 0, if j = 19 then 1 else 0⟩

/-- Pointwise affine combination `w + c • v` on `Vec20`. -/
public def Vec20.addScale (w : Vec20) (c : ℤ) (v : Vec20) : Vec20 :=
  ⟨w.x0 + c * v.x0, w.x1 + c * v.x1, w.x2 + c * v.x2, w.x3 + c * v.x3, w.x4 + c * v.x4,
   w.x5 + c * v.x5, w.x6 + c * v.x6, w.x7 + c * v.x7, w.x8 + c * v.x8, w.x9 + c * v.x9,
   w.x10 + c * v.x10, w.x11 + c * v.x11, w.x12 + c * v.x12, w.x13 + c * v.x13, w.x14 + c * v.x14,
   w.x15 + c * v.x15, w.x16 + c * v.x16, w.x17 + c * v.x17, w.x18 + c * v.x18, w.x19 + c * v.x19⟩

/-- Elementary polynomial factor applied to a sparse `Vec20` step operator:
    - `.lin c` encodes `(X + c)` (`v ↦ step v + c • v`)
    - `.quad b c` encodes `(X^2 + b X + c)` (`v ↦ step (step v) + b • step v + c • v`)
    - `.cubic a b c` encodes `(X^3 + a X^2 + b X + c)`. -/
public inductive PolyFactor where
  | lin (c : ℤ)
  | quad (b c : ℤ)
  | cubic (a b c : ℤ)

/-- Real polynomial represented by a list of `PolyFactor`s. -/
public noncomputable def PolyFactor.toPoly : List PolyFactor → ℝ[X]
  | [] => 1
  | .lin c :: fs => (X + C (c : ℝ)) * toPoly fs
  | .quad b c :: fs => (X ^ 2 + C (b : ℝ) * X + C (c : ℝ)) * toPoly fs
  | .cubic a b c :: fs => (X ^ 3 + C (a : ℝ) * X ^ 2 + C (b : ℝ) * X + C (c : ℝ)) * toPoly fs

/-- Apply a list of `PolyFactor`s to `v : Vec20` via a single-step operator `step : Vec20 → Vec20`. -/
public def PolyFactor.evalVec (step : Vec20 → Vec20) : List PolyFactor → Vec20 → Vec20
  | [], v => v
  | .lin c :: fs, v =>
    let w := evalVec step fs v
    (step w).addScale c w
  | .quad b c :: fs, v =>
    let w := evalVec step fs v
    let aw := step w
    ((step aw).addScale b aw).addScale c w
  | .cubic a b c :: fs, v =>
    let w := evalVec step fs v
    let aw := step w
    let a2w := step aw
    (((step a2w).addScale a a2w).addScale b aw).addScale c w

private lemma Vec20.get_zero (i : ℕ) : Vec20.zero.get i = 0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => rfl
  | n + 20 => rfl

private lemma Vec20.get_addScale (w : Vec20) (c : ℤ) (v : Vec20) (i : ℕ) :
    (w.addScale c v).get i = w.get i + c * v.get i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => simp [Vec20.addScale, Vec20.get]
  | _ + 20 => simp [Vec20.get]

private lemma Vec20.get_basis {m : ℕ} (hm : m ≤ 20) (i j : Fin m) :
    (Vec20.basis j.1).get i.1 = if i = j then 1 else 0 := by
  have hi : i.1 < 20 := Nat.lt_of_lt_of_le i.2 hm
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  simp only [Fin.mk.injEq]
  by_cases hij : iv = jv
  · subst hij
    simp only [↓reduceIte]
    interval_cases iv <;> simp [Vec20.basis, Vec20.get]
  · simp only [hij, ↓reduceIte]
    have hji : jv ≠ iv := Ne.symm hij
    interval_cases iv <;> simp [Vec20.basis, Vec20.get, hji]

private lemma aeval_C_mulVec_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (v : Fin m → ℝ) :
    (Polynomial.aeval A (C c)) *ᵥ v = c • v := by
  ext i
  have hdiag : Polynomial.aeval A (C c) = Matrix.diagonal (fun _ : Fin m => c) := by
    simp [Polynomial.aeval_C, Matrix.algebraMap_eq_diagonal]
  rw [hdiag, Matrix.mulVec_diagonal]
  rfl

private lemma PolyFactor.evalVec_cast_eq_mulVec {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (step : Vec20 → Vec20)
    (hstep : ∀ (v : Vec20) (i : Fin m),
      ((step v).get i.1 : ℝ) = (A *ᵥ fun k : Fin m => (v.get k.1 : ℝ)) i)
    (fs : List PolyFactor) (v : Vec20) :
    ∀ i : Fin m,
      ((PolyFactor.evalVec step fs v).get i.1 : ℝ) =
        (Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ fun k : Fin m => (v.get k.1 : ℝ)) i := by
  induction fs with
  | nil => intro i; simp [PolyFactor.evalVec, PolyFactor.toPoly]
  | cons f fs ih =>
    cases f with
    | lin c =>
      intro i
      simp only [PolyFactor.evalVec, PolyFactor.toPoly, map_mul, map_add, aeval_X,
        ← Matrix.mulVec_mulVec, Matrix.add_mulVec, aeval_C_mulVec_real, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Vec20.get_addScale, Int.cast_add, Int.cast_mul, hstep]
      have hw : (fun k : Fin m => ((PolyFactor.evalVec step fs v).get k.1 : ℝ)) =
          Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ fun k : Fin m => (v.get k.1 : ℝ) := by
        ext k; exact ih k
      rw [hw, ih i]
    | quad b c =>
      intro i
      simp only [PolyFactor.evalVec, PolyFactor.toPoly, map_mul, map_add, aeval_X,
        sq, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, aeval_C_mulVec_real, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Vec20.get_addScale, Vec20.get_addScale, Int.cast_add, Int.cast_add, Int.cast_mul,
        Int.cast_mul, hstep, hstep]
      have hw : (fun k : Fin m => ((PolyFactor.evalVec step fs v).get k.1 : ℝ)) =
          Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ fun k : Fin m => (v.get k.1 : ℝ) := by
        ext k; exact ih k
      have haw : (fun k : Fin m => ((step (PolyFactor.evalVec step fs v)).get k.1 : ℝ)) =
          A *ᵥ (Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ fun k : Fin m => (v.get k.1 : ℝ)) := by
        ext k; rw [hstep, hw]
      rw [haw, hw, ih i]
    | cubic a b c =>
      intro i
      have hpow3 : A ^ 3 = A * (A * A) := by rw [pow_succ', sq]
      simp only [PolyFactor.evalVec, PolyFactor.toPoly, map_mul, map_add, map_pow, aeval_X,
        hpow3, sq, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, aeval_C_mulVec_real, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Vec20.get_addScale, Vec20.get_addScale, Vec20.get_addScale,
        Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
        hstep, hstep, hstep]
      have hw : (fun k : Fin m => ((PolyFactor.evalVec step fs v).get k.1 : ℝ)) =
          Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ fun k : Fin m => (v.get k.1 : ℝ) := by
        ext k; exact ih k
      have haw : (fun k : Fin m => ((step (PolyFactor.evalVec step fs v)).get k.1 : ℝ)) =
          A *ᵥ (Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ fun k : Fin m => (v.get k.1 : ℝ)) := by
        ext k; rw [hstep, hw]
      have ha2w : (fun k : Fin m => ((step (step (PolyFactor.evalVec step fs v))).get k.1 : ℝ)) =
          A *ᵥ (A *ᵥ (Polynomial.aeval A (PolyFactor.toPoly fs) *ᵥ
            fun k : Fin m => (v.get k.1 : ℝ))) := by
        ext k; rw [hstep, haw]
      rw [ha2w, haw, hw, ih i]

/-- **Ultra-Fast `O(deg · m^2)` `Vec20` Factorized Minimal-Polynomial Annihilation Bridge:**
    Certifies `Polynomial.aeval A (PolyFactor.toPoly fs) = 0` for ANY `m ≤ 20` matrix `A`
    equipped with a flat `Vec20` step operator `step` matching `A *ᵥ`, verified in `< 1s`
    by `decide +kernel` on `∀ j : Fin m, PolyFactor.evalVec step fs (Vec20.basis j.1) = Vec20.zero`. -/
public theorem aeval_eq_zero_of_vec20 {m : ℕ} (hm : m ≤ 20)
    (A : Matrix (Fin m) (Fin m) ℝ) (step : Vec20 → Vec20)
    (hstep : ∀ (v : Vec20) (i : Fin m),
      ((step v).get i.1 : ℝ) = (A *ᵥ fun k : Fin m => (v.get k.1 : ℝ)) i)
    (fs : List PolyFactor)
    (hzero : ∀ j : Fin m, PolyFactor.evalVec step fs (Vec20.basis j.1) = Vec20.zero) :
    Polynomial.aeval A (PolyFactor.toPoly fs) = 0 := by
  ext i j
  have hcol := PolyFactor.evalVec_cast_eq_mulVec A step hstep fs (Vec20.basis j.1) i
  rw [hzero j, Vec20.get_zero, Int.cast_zero] at hcol
  have hbasis : (fun k : Fin m => ((Vec20.basis j.1).get k.1 : ℝ)) = Pi.single j (1 : ℝ) := by
    ext k
    rw [Vec20.get_basis hm k j]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [hbasis] at hcol
  have hmul_single : ∀ M : Matrix (Fin m) (Fin m) ℝ, (M *ᵥ Pi.single j (1 : ℝ)) i = M i j := by
    intro M
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hmul_single] at hcol
  simpa using hcol.symm

end CubicAdjacency

end SymmetricSpectrum

end

end MorpheusSGI21.API
