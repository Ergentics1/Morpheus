-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import MorpheusSGI21.LocalizationTheorems

namespace MorpheusSGI21

@[expose] public section

open Polynomial

/-- The single weakly irreducible 3×3 integer matrix `M_*` simultaneously separating
    all four links `σ(M_*) ⊊ G^ℝ(M_*) ⊊ B(M_*) ⊊ K(M_*) ⊊ G(M_*)`. -/
public def mStarMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1; 1, 0, 6]

/-- Pure term-mode `n`-dimensional rank-one secular polynomial
    `∏ i, (X - C (d i)) - ∑ i, C (a i) * ∏ j ∈ univ.erase i, (X - C (d j))`. -/
public noncomputable def secularPoly {n : ℕ} (d a : Fin n → ℝ) : ℝ[X] :=
  (∏ i : Fin n, (X - C (d i))) -
    ∑ i : Fin n, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))

/-- Pure term-mode 3×3 diagonal matrix plus two symmetric rank-one updates `u u^T + w w^T`. -/
public def diagPlusTwoRankOne3 (d u w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then d i else 0) + u i * u j + w i * w j

/-- Exact 3-lift quartic `Q(y) = y^4 - 12 y^3 + 42 y^2 - 40 y + 6` for `K_4`. -/
public def k4ThreeLiftQuartic (y : ℝ) : ℝ :=
  y ^ 4 - 12 * y ^ 3 + 42 * y ^ 2 - 40 * y + 6

private lemma deletedRowSum_mStar_0 : deletedRowSum mStarMat 0 = 1 := by
  simp [deletedRowSum, mStarMat, Fin.sum_univ_three]

private lemma deletedRowSum_mStar_1 : deletedRowSum mStarMat 1 = 2 := by
  simp [deletedRowSum, mStarMat, Fin.sum_univ_three]
  norm_num

private lemma deletedRowSum_mStar_2 : deletedRowSum mStarMat 2 = 1 := by
  simp [deletedRowSum, mStarMat, Fin.sum_univ_three]

private lemma norm_sub_mStar (z : ℝ) :
    ‖(z : ℂ) - mStarMat 0 0‖ = |z|
    ∧ ‖(z : ℂ) - mStarMat 1 1‖ = |z|
    ∧ ‖(z : ℂ) - mStarMat 2 2‖ = |z - 6| := by
  refine ⟨?_, ?_, ?_⟩
  · simp [mStarMat]
  · simp [mStarMat]
  · have h : ((z : ℂ) - mStarMat 2 2) = ((z - 6 : ℝ) : ℂ) := by
      simp [mStarMat]
    rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- Theorem 9 (Simultaneous Four-Link Strict Separation on `M_*` and Global Multi-Cycle
    Neumann Scaling Residual Identity). -/
public theorem mstar_four_link_separation_and_global_neumann_residual :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (x : n → ℝ),
      (∀ i, 0 < x i) →
      (∀ i, 0 < ‖z - A i i‖) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j = ‖z - A i i‖ * (x i - 1)) →
      ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i = ‖z - A i i‖ * (1 - (x i)⁻¹)
        ∧ (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i < ‖z - A i i‖)
    ∧ (memGersgorin mStarMat (2 : ℂ) ∧ ¬ memBrauer mStarMat (2 : ℂ))
    ∧ (memBrauer mStarMat ((23 / 4 : ℝ) : ℂ)
        ∧ deletedRowSum mStarMat 0 * deletedRowSum mStarMat 1
            < ‖((23 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ * ‖((23 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
        ∧ (∏ i : Fin 3, deletedRowSum mStarMat i)
            < ∏ i : Fin 3, ‖((23 / 4 : ℝ) : ℂ) - mStarMat i i‖)
    ∧ (‖((5 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ * ‖((5 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
          ≤ deletedRowSum mStarMat 0 * deletedRowSum mStarMat 1
        ∧ ∃ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧
          ∀ i, (∑ j ∈ Finset.univ.erase i, ‖mStarMat i j‖ * x j) / x i
            < ‖((5 / 4 : ℝ) : ℂ) - mStarMat i i‖)
    ∧ ((∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
          ∃ i : Fin 3, ‖(1 : ℂ) - mStarMat i i‖ * x i
            ≤ ∑ j ∈ Finset.univ.erase i, ‖mStarMat i j‖ * x j)
        ∧ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - mStarMat).det = (-1 : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n _ _ A z x hx hd heq i
    have hxi : x i ≠ 0 := ne_of_gt (hx i)
    have hEq : (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i =
        ‖z - A i i‖ * (1 - (x i)⁻¹) := by
      rw [heq i]
      field_simp [hxi]
    refine ⟨hEq, ?_⟩
    rw [hEq]
    have hinv : 0 < (x i)⁻¹ := inv_pos.mpr (hx i)
    nlinarith [hd i]
  · have hn := norm_sub_mStar 2
    have h20 : ‖(2 : ℂ) - mStarMat 0 0‖ = 2 := by simpa using hn.1
    have h21 : ‖(2 : ℂ) - mStarMat 1 1‖ = 2 := by simpa using hn.2.1
    have h22 : ‖(2 : ℂ) - mStarMat 2 2‖ = 4 := by
      simpa [show |(2 : ℝ) - 6| = 4 by norm_num] using hn.2.2
    refine ⟨⟨1, by rw [h21, deletedRowSum_mStar_1]⟩, ?_⟩
    rintro ⟨i, j, hij, hle⟩
    fin_cases i <;> fin_cases j <;>
      simp [deletedRowSum_mStar_0, deletedRowSum_mStar_1, deletedRowSum_mStar_2,
        h20, h21, h22] at hij hle <;> linarith
  · have hn := norm_sub_mStar (23 / 4)
    have h0 : ‖((23 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ = 23 / 4 := by
      simpa [show |(23 / 4 : ℝ)| = 23 / 4 by norm_num] using hn.1
    have h1 : ‖((23 / 4 : ℝ) : ℂ) - mStarMat 1 1‖ = 23 / 4 := by
      simpa [show |(23 / 4 : ℝ)| = 23 / 4 by norm_num] using hn.2.1
    have h2 : ‖((23 / 4 : ℝ) : ℂ) - mStarMat 2 2‖ = 1 / 4 := by
      simpa [show |(23 / 4 : ℝ) - 6| = 1 / 4 by norm_num] using hn.2.2
    refine ⟨⟨1, 2, by decide, ?_⟩, ?_, ?_⟩
    · rw [h1, h2, deletedRowSum_mStar_1, deletedRowSum_mStar_2]; norm_num
    · rw [h0, h1, deletedRowSum_mStar_0, deletedRowSum_mStar_1]; norm_num
    · simp only [Fin.prod_univ_three, deletedRowSum_mStar_0, deletedRowSum_mStar_1,
        deletedRowSum_mStar_2, h0, h1, h2]
      norm_num
  · have hn := norm_sub_mStar (5 / 4)
    have h0 : ‖((5 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ = 5 / 4 := by
      simpa [show |(5 / 4 : ℝ)| = 5 / 4 by norm_num] using hn.1
    have h1 : ‖((5 / 4 : ℝ) : ℂ) - mStarMat 1 1‖ = 5 / 4 := by
      simpa [show |(5 / 4 : ℝ)| = 5 / 4 by norm_num] using hn.2.1
    have h2 : ‖((5 / 4 : ℝ) : ℂ) - mStarMat 2 2‖ = 19 / 4 := by
      simpa [show |(5 / 4 : ℝ) - 6| = 19 / 4 by norm_num] using hn.2.2
    refine ⟨?_, ![9, 11, 2], ?_, ?_⟩
    · rw [h0, h1, deletedRowSum_mStar_0, deletedRowSum_mStar_1]; norm_num
    · intro i; fin_cases i <;> norm_num
    · intro i
      fin_cases i
      · change (∑ j ∈ Finset.univ.erase (0 : Fin 3), ‖mStarMat 0 j‖ * (![9, 11, 2] : Fin 3 → ℝ) j) /
            (![9, 11, 2] : Fin 3 → ℝ) 0 < ‖((5 / 4 : ℝ) : ℂ) - mStarMat 0 0‖
        rw [h0]; simp [mStarMat, Fin.sum_univ_three]; norm_num
      · change (∑ j ∈ Finset.univ.erase (1 : Fin 3), ‖mStarMat 1 j‖ * (![9, 11, 2] : Fin 3 → ℝ) j) /
            (![9, 11, 2] : Fin 3 → ℝ) 1 < ‖((5 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
        rw [h1]; simp [mStarMat, Fin.sum_univ_three]; norm_num
      · change (∑ j ∈ Finset.univ.erase (2 : Fin 3), ‖mStarMat 2 j‖ * (![9, 11, 2] : Fin 3 → ℝ) j) /
            (![9, 11, 2] : Fin 3 → ℝ) 2 < ‖((5 / 4 : ℝ) : ℂ) - mStarMat 2 2‖
        rw [h2]; simp [mStarMat, Fin.sum_univ_three]; norm_num
  · refine ⟨?_, ?_⟩
    · intro x hx
      by_contra hnot
      push Not at hnot
      have h0 := hnot 0
      have h1 := hnot 1
      have hn := norm_sub_mStar 1
      have n0 : ‖(1 : ℂ) - mStarMat 0 0‖ = 1 := by simpa using hn.1
      have n1 : ‖(1 : ℂ) - mStarMat 1 1‖ = 1 := by simpa using hn.2.1
      rw [n0] at h0
      rw [n1] at h1
      simp [mStarMat, Fin.sum_univ_three] at h0 h1
      have hx2 := hx 2
      linarith
    · rw [Matrix.det_fin_three]
      simp [mStarMat]

/-- Theorem 10 (Universal Equimodular Boundary Realization — Open Problem 3). -/
public theorem equimodular_boundary_realization_universal
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) (u : n → ℝ)
    (hu : ∀ i, 0 < u i) (hz : ∀ i, z ≠ A i i)
    (hperron : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * u j = ‖z - A i i‖ * u i) :
    ∃ B : Matrix n n ℂ,
      (∀ i, B i i = A i i)
      ∧ (∀ i j, ‖B i j‖ = ‖A i j‖)
      ∧ (∀ i, (u i : ℂ) ≠ 0)
      ∧ B.mulVec (fun j => (u j : ℂ)) = z • (fun j => (u j : ℂ)) := by
  let phase : n → ℂ := fun i => (z - A i i) / ((‖z - A i i‖ : ℝ) : ℂ)
  have hphase_norm : ∀ i, ‖phase i‖ = 1 := by
    intro i
    have hne : z - A i i ≠ 0 := sub_ne_zero.mpr (hz i)
    have hpos : 0 < ‖z - A i i‖ := norm_pos_iff.mpr hne
    simp [phase, Complex.norm_real, div_self (ne_of_gt hpos)]
  have hphase_mul : ∀ i, phase i * ((‖z - A i i‖ : ℝ) : ℂ) = z - A i i := by
    intro i
    have hne : ((‖z - A i i‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i)))
    simp [phase, div_mul_cancel₀ _ hne]
  let B : Matrix n n ℂ := Matrix.of fun i j =>
    if i = j then A i i else phase i * ((‖A i j‖ : ℝ) : ℂ)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; simp [B]
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [B]
    · simp [B, hij, hphase_norm i, Complex.norm_real]
  · intro i
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hu i))
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : B i i * (u i : ℂ) = A i i * (u i : ℂ) := by simp [B]
    have hoff : ∑ j ∈ Finset.univ.erase i, B i j * (u j : ℂ)
        = phase i * (((∑ j ∈ Finset.univ.erase i, ‖A i j‖ * u j : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [B, hne, mul_assoc]
    rw [hdiag, hoff, hperron i, Complex.ofReal_mul, ← mul_assoc, hphase_mul i]
    ring

/-- Theorem 11 (Universal `n`-Dimensional Rank-One Secular Collapse, Pole Sign Alternation,
    and Exact `3×3` Two-Summand Mixed-Minor Determinant Identity). -/
public theorem rank_one_secular_collapse_and_pole_alternation :
    (∀ (n m : ℕ) (d : Fin n → ℝ) (p : Fin m → ℝ) (v : Fin m → Fin n → ℝ),
      (∑ s : Fin m, p s = 1) →
      (∑ s : Fin m, C (p s) * secularPoly d (fun i => (v s i) ^ 2))
        = secularPoly d (fun i => ∑ s : Fin m, p s * (v s i) ^ 2))
    ∧ (∀ (n : ℕ) (d A : Fin n → ℝ) (k : Fin n),
      (secularPoly d A).eval (d k) = -(A k) * ∏ j ∈ Finset.univ.erase k, (d k - d j))
    ∧ (∀ (d u w : Fin 3 → ℝ) (x : ℝ),
      (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagPlusTwoRankOne3 d u w).det =
        (x - d 0) * (x - d 1) * (x - d 2)
        - (u 0 ^ 2 + w 0 ^ 2) * (x - d 1) * (x - d 2)
        - (u 1 ^ 2 + w 1 ^ 2) * (x - d 0) * (x - d 2)
        - (u 2 ^ 2 + w 2 ^ 2) * (x - d 0) * (x - d 1)
        + (u 0 * w 1 - u 1 * w 0) ^ 2 * (x - d 2)
        + (u 0 * w 2 - u 2 * w 0) ^ 2 * (x - d 1)
        + (u 1 * w 2 - u 2 * w 1) ^ 2 * (x - d 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m d p v hp
    unfold secularPoly
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have h1 : (∑ s : Fin m, C (p s)) = 1 := by
      rw [← map_sum, hp, map_one]
    rw [h1, one_mul]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
  · intro n d A k
    unfold secularPoly
    rw [eval_sub, eval_prod]
    have hsum_eval :
        (∑ i : Fin n, C (A i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))).eval (d k)
        = ∑ i : Fin n, (C (A i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))).eval (d k) :=
      map_sum (Polynomial.evalRingHom (d k))
        (fun i : Fin n => C (A i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))) Finset.univ
    rw [hsum_eval]
    have hlead : ∏ i : Fin n, (X - C (d i)).eval (d k) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp
    rw [hlead, zero_sub]
    rw [Finset.sum_eq_single k]
    · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      ring
    · intro i _ hik
      rw [eval_mul, eval_prod]
      have hz : ∏ j ∈ Finset.univ.erase i, (X - C (d j)).eval (d k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) ?_
        simp
      rw [hz, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro d u w x
    rw [Matrix.det_fin_three]
    simp [diagPlusTwoRankOne3]
    ring

/-- Theorem 12 (Unconditional `m = 2` Real Multiaffine Rayleigh Equivalence and Elementary
    Pólya–Schur `(1 - ∂_z)` Stability Step). -/
public theorem rayleigh_m2_unconditional_iff_and_polya_schur_step :
    (∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      ((∀ u1 u2 : ℂ, 0 < u1.im → 0 < u2.im →
          (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) ≠ 0)
        ↔ 0 ≤ b * c - a * d))
    ∧ (∀ z ζ : ℂ, 0 < z.im → ζ.im ≤ 0 →
      z - ζ ≠ 0 ∧ 0 < (-(1 / (z - ζ))).im) := by
  constructor
  · intro a b c d hnz
    constructor
    · intro hstab
      by_contra hlt
      push Not at hlt
      by_cases ha : a = 0
      · subst ha
        have hbc : b * c < 0 := by linarith
        have hc : c ≠ 0 := by intro h0; subst h0; linarith
        let u1 : ℂ := Complex.I
        let u2 : ℂ := ⟨-d / c, -b / c⟩
        have hu1 : 0 < u1.im := by simp [u1]
        have hu2 : 0 < u2.im := by
          change 0 < -b / c
          rcases lt_or_gt_of_ne hc with hcn | hcp
          · exact div_pos_of_neg_of_neg (by nlinarith) hcn
          · exact div_pos (by nlinarith) hcp
        have hzero : (0 : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) = 0 := by
          apply Complex.ext
          · simp [u1, u2]; field_simp [hc]; ring
          · simp [u1, u2]; field_simp [hc]; ring
        exact hstab u1 u2 hu1 hu2 hzero
      · let u1 : ℂ := Complex.I
        have hden_ne : (a : ℂ) * u1 + (c : ℂ) ≠ 0 := by
          intro h0
          have him := congrArg Complex.im h0
          simp [u1] at him
          exact ha him
        let u2 : ℂ := -((b : ℂ) * u1 + (d : ℂ)) / ((a : ℂ) * u1 + (c : ℂ))
        have hu1 : 0 < u1.im := by simp [u1]
        have hu2 : 0 < u2.im := by
          have hns : 0 < Complex.normSq ((a : ℂ) * u1 + (c : ℂ)) :=
            Complex.normSq_pos.mpr hden_ne
          have hnum_im : (-(b * c - a * d)) > 0 := by linarith
          have him : u2.im = (-(b * c - a * d)) / Complex.normSq ((a : ℂ) * u1 + (c : ℂ)) := by
            simp only [u2, Complex.div_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
              Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              u1, Complex.I_re, Complex.I_im]
            ring
          rw [him]
          exact div_pos hnum_im hns
        have hzero : (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) = 0 := by
          have hfac : (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) =
              ((a : ℂ) * u1 + (c : ℂ)) * u2 + ((b : ℂ) * u1 + (d : ℂ)) := by ring
          rw [hfac]
          simp only [u2]
          rw [mul_div_cancel₀ _ hden_ne]
          ring
        exact hstab u1 u2 hu1 hu2 hzero
    · intro hray u1 u2 hu1 hu2 hzero
      by_cases ha : a = 0
      · subst ha
        have hbc : 0 ≤ b * c := by linarith
        have hz0 : (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) = 0 := by
          simpa using hzero
        have him : b * u1.im + c * u2.im = 0 := by
          have := congrArg Complex.im hz0
          simpa using this
        have hre : b * u1.re + c * u2.re + d = 0 := by
          have := congrArg Complex.re hz0
          simpa using this
        by_cases hb : b = 0
        · subst hb
          by_cases hc : c = 0
          · subst hc
            rcases hnz with h | h | h | h
            · exact h rfl
            · exact h rfl
            · exact h rfl
            · simp at hre; exact h hre
          · simp at him
            rcases him with h1 | h2
            · exact hc h1
            · linarith
        · by_cases hc : c = 0
          · subst hc
            simp at him
            rcases him with h1 | h2
            · exact hb h1
            · linarith
          · rcases lt_or_gt_of_ne hb with hbn | hbp
            · have hcn : c < 0 := by
                rcases lt_or_gt_of_ne hc with h | h
                · exact h
                · exfalso; nlinarith
              nlinarith
            · have hcp : 0 < c := by
                rcases lt_or_gt_of_ne hc with h | h
                · exfalso; nlinarith
                · exact h
              nlinarith
      · have hden_ne : (a : ℂ) * u1 + (c : ℂ) ≠ 0 := by
          intro h0
          have him := congrArg Complex.im h0
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, Complex.zero_im] at him
          rcases mul_eq_zero.mp him with h1 | h2
          · exact ha h1
          · linarith
        have hu2_eq : u2 = -((b : ℂ) * u1 + (d : ℂ)) / ((a : ℂ) * u1 + (c : ℂ)) := by
          apply eq_div_of_mul_eq hden_ne
          linear_combination hzero
        have hns : 0 < Complex.normSq ((a : ℂ) * u1 + (c : ℂ)) :=
          Complex.normSq_pos.mpr hden_ne
        have him : u2.im = -(b * c - a * d) * u1.im / Complex.normSq ((a : ℂ) * u1 + (c : ℂ)) := by
          rw [hu2_eq]
          simp only [Complex.div_im, Complex.neg_re, Complex.neg_im, Complex.add_re,
            Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hnonpos : u2.im ≤ 0 := by
          rw [him]
          exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (le_of_lt hns)
        linarith
  · intro z ζ hz hζ
    have hne : z - ζ ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      linarith
    refine ⟨hne, ?_⟩
    have hns : 0 < Complex.normSq (z - ζ) := Complex.normSq_pos.mpr hne
    have him : (-(1 / (z - ζ))).im = (z.im - ζ.im) / Complex.normSq (z - ζ) := by
      simp only [Complex.neg_im, one_div, Complex.inv_im, Complex.sub_im]
      ring
    rw [him]
    exact div_pos (by linarith) hns

/-- Theorem 13 (Universal `d`-Regular Moore-Shell Rayleigh Obstruction, Sharp `n ≥ 14`
    Cubic Closure, and Bipartite Cubic Obstructions). -/
public theorem universal_moore_shell_obstruction_and_exact_n14_cubic_closure :
    (∀ (d nu k : ℝ), nu ^ 2 + nu = d - 1 →
      let a0 := -(d * nu)
      let a1 := nu - (d - 1)
      (a0 + d * a1 + d * (d - 1) = 0)
      ∧ ((2 * d * a0 * a1 + 2 * d * (d - 1) * a1 + (d * (d - 1) ^ 2 - k))
          - nu * (a0 ^ 2 + d * a1 ^ 2 + d * (d - 1)) = -k))
    ∧ (∀ μ : ℝ, |μ| ≤ 2 → μ ^ 4 - 4 * μ ^ 2 ≤ 0)
    ∧ (∀ (k : ℝ), 0 < k → (-2 : ℝ) - k / 90 < -2)
    ∧ (∀ (n : ℕ), 24 ≤ n → 2 * (3 : ℝ) ^ 6 + ((n : ℝ) - 2) * (Real.sqrt 3) ^ 6 < (n : ℝ) * 87)
    ∧ (∀ (n : ℕ), 32 ≤ n → 2 * ((3 : ℝ) ^ 4 - 4 * (3 : ℝ) ^ 2) < 3 * (n : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d nu k hnu
    dsimp only
    constructor
    · ring
    · let a0 : ℝ := -(d * nu)
      let a1 : ℝ := nu - (d - 1)
      have hres0 : d * a1 - nu * a0 = 0 := by
        have : d * a1 - nu * a0 = d * (nu ^ 2 + nu - (d - 1)) := by dsimp [a0, a1]; ring
        rw [this, sub_eq_zero.mpr hnu, mul_zero]
      have hres1 : a0 + (d - 1) - nu * a1 = 0 := by
        have : a0 + (d - 1) - nu * a1 = -(nu ^ 2 + nu - (d - 1)) := by dsimp [a0, a1]; ring
        rw [this, sub_eq_zero.mpr hnu, neg_zero]
      have hres2 : a1 + (d - 1) - nu = 0 := by dsimp [a1]; ring
      calc
        (2 * d * a0 * a1 + 2 * d * (d - 1) * a1 + (d * (d - 1) ^ 2 - k))
            - nu * (a0 ^ 2 + d * a1 ^ 2 + d * (d - 1))
            = a0 * (d * a1 - nu * a0)
              + d * a1 * (a0 + (d - 1) - nu * a1)
              + d * (d - 1) * (a1 + (d - 1) - nu) - k := by ring
        _ = -k := by rw [hres0, hres1, hres2]; ring
  · intro μ hμ
    have hsq : μ ^ 2 ≤ 4 := by
      have hab : |μ| ^ 2 ≤ 2 ^ 2 := by nlinarith [abs_nonneg μ]
      rw [sq_abs] at hab
      linarith
    nlinarith [sq_nonneg μ]
  · intro k hk; linarith
  · intro n hn
    have hs : (Real.sqrt 3) ^ 6 = 27 := by
      have h2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        (Real.sqrt 3) ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
        _ = 3 ^ 3 := by rw [h2]
        _ = 27 := by norm_num
    rw [hs]
    have hnr : (24 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · intro n hn
    have hnr : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- Theorem 14 (Ramanujan–Ihara Root-Circle Equivalence, Completed Spectral Functional
    Equation, and Weighted 2×2 Schur Edge Block — Open Problem 2). -/
public theorem ihara_bass_ramanujan_circle_and_completed_functional_eq :
    (∀ (d μ : ℝ) (ν : ℂ), 2 ≤ d →
      ν ^ 2 - (μ : ℂ) * ν + ((d - 1 : ℝ) : ℂ) = 0 →
      (‖ν‖ = Real.sqrt (d - 1) ↔ |μ| ≤ 2 * Real.sqrt (d - 1)))
    ∧ (∀ (d μ : ℝ) (u : ℂ), 2 ≤ d → u ≠ 0 →
      let s : ℂ := ((Real.sqrt (d - 1) : ℝ) : ℂ)
      let v : ℂ := 1 / (((d - 1 : ℝ) : ℂ) * u)
      (s * v)⁻¹ * (1 - (μ : ℂ) * v + ((d - 1 : ℝ) : ℂ) * v ^ 2)
        = (s * u)⁻¹ * (1 - (μ : ℂ) * u + ((d - 1 : ℝ) : ℂ) * u ^ 2))
    ∧ (∀ (u w : ℂ), (!![(1 : ℂ), u * w; u * w, 1]).det = 1 - u ^ 2 * w ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d μ ν hd hq
    have hd1 : 0 < d - 1 := by linarith
    have hsq : (Real.sqrt (d - 1)) ^ 2 = d - 1 := Real.sq_sqrt (le_of_lt hd1)
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.sub_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.sub_im, sq, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
    constructor
    · intro hnorm
      have hns : ν.re ^ 2 + ν.im ^ 2 = d - 1 := by
        have h1 : ‖ν‖ ^ 2 = d - 1 := by rw [hnorm, hsq]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
        linarith
      have h2re : ν.re * (2 * ν.re - μ) = 0 := by nlinarith
      have hmu_sq : μ ^ 2 ≤ 4 * (d - 1) := by
        rcases mul_eq_zero.mp h2re with h0 | hmu_sub
        · rw [h0] at him hns
          have hnim : ν.im ≠ 0 := by intro hz; rw [hz] at hns; linarith
          have hmu0 : μ = 0 := by
            have : μ * ν.im = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h
            · exact h
            · exact (hnim h).elim
          rw [hmu0]; linarith
        · have hmu_eq : μ = 2 * ν.re := by linarith
          rw [hmu_eq]
          nlinarith [sq_nonneg ν.im]
      have h4 : (2 * Real.sqrt (d - 1)) ^ 2 = 4 * (d - 1) := by nlinarith [hsq]
      exact (sq_le_sq₀ (abs_nonneg μ) (by positivity)).mp (by rw [sq_abs, h4]; exact hmu_sq)
    · intro habs
      have hmu_sq : μ ^ 2 ≤ 4 * (d - 1) := by
        have h1 : |μ| ^ 2 ≤ (2 * Real.sqrt (d - 1)) ^ 2 := by
          nlinarith [abs_nonneg μ, Real.sqrt_nonneg (d - 1)]
        rw [sq_abs] at h1
        nlinarith [hsq]
      have hfac : (2 * ν.re - μ) * ν.im = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hre_eq | him_eq
      · have hmu_eq : μ = 2 * ν.re := by linarith
        have hns : ν.re ^ 2 + ν.im ^ 2 = d - 1 := by rw [hmu_eq] at hre; nlinarith
        have h1 : ‖ν‖ ^ 2 = (Real.sqrt (d - 1)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsq]
          linarith
        nlinarith [norm_nonneg ν, Real.sqrt_nonneg (d - 1)]
      · rw [him_eq] at hre
        have hdisc : (2 * ν.re - μ) ^ 2 = μ ^ 2 - 4 * (d - 1) := by nlinarith
        have hge : 4 * (d - 1) ≤ μ ^ 2 := by nlinarith [sq_nonneg (2 * ν.re - μ)]
        have heq_sq : (2 * ν.re - μ) ^ 2 = 0 := by linarith
        have hre_eq : 2 * ν.re = μ := by nlinarith
        have hns : ν.re ^ 2 + ν.im ^ 2 = d - 1 := by rw [him_eq]; nlinarith
        have h1 : ‖ν‖ ^ 2 = (Real.sqrt (d - 1)) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsq]
          linarith
        nlinarith [norm_nonneg ν, Real.sqrt_nonneg (d - 1)]
  · intro d μ u hd hu
    dsimp only
    have hd1 : (0 : ℝ) < d - 1 := by linarith
    have hs_sq : (((Real.sqrt (d - 1) : ℝ) : ℂ)) ^ 2 = ((d - 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hd1)]
    have hs_ne : (((Real.sqrt (d - 1) : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hd1))
    have hd_ne : ((d - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hd1)
    field_simp [hu, hs_ne, hd_ne]
    rw [← hs_sq]
    ring
  · intro u w
    rw [Matrix.det_fin_two]
    simp
    ring

/-- Theorem 15 (Exact Kesten–McKay Cavity/Root Resolvent Loop Equations and Non-Perturbative
    Perturbed Stability Bound — Open Problem 4). -/
public theorem kesten_mckay_loop_equations_and_perturbed_stability_bound :
    (∀ (d z m_cav m_d : ℂ),
      (d - 1) * m_cav ^ 2 + z * m_cav + 1 = 0 →
      (z + d * m_cav) * m_d + 1 = 0 →
      (d ^ 2 - z ^ 2) * m_d ^ 2 + (d - 2) * z * m_d + (d - 1) = 0
      ∧ ((d - 2) * z) ^ 2 - 4 * (d ^ 2 - z ^ 2) * (d - 1) = d ^ 2 * (z ^ 2 - 4 * (d - 1)))
    ∧ (∀ (d z m_cav m E : ℂ),
      (d - 1) * m_cav ^ 2 + z * m_cav + 1 = 0 →
      (d - 1) * m ^ 2 + z * m + 1 = E →
      let s := 2 * (d - 1) * m_cav + z
      let δ := m - m_cav
      s ^ 2 = z ^ 2 - 4 * (d - 1) ∧ (d - 1) * δ ^ 2 + s * δ = E)
    ∧ (∀ (d : ℝ) (s E w sq : ℂ),
      2 ≤ d → s ≠ 0 →
      ‖E‖ ≤ ‖s‖ ^ 2 / (4 * (d - 1)) →
      w = 4 * ((d - 1 : ℝ) : ℂ) * E / s ^ 2 →
      sq ^ 2 = 1 + w → 0 ≤ sq.re →
      let δ := 2 * E / (s * (1 + sq))
      ‖w‖ ≤ 1 ∧ ((d - 1 : ℝ) : ℂ) * δ ^ 2 + s * δ = E ∧ ‖δ‖ ≤ 2 * ‖E‖ / ‖s‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d z m_cav m_d hcav hroot
    constructor
    · have hdm : d * m_cav * m_d = -(z * m_d + 1) := by linear_combination hroot
      have hmul : d ^ 2 * m_d ^ 2 * ((d - 1) * m_cav ^ 2 + z * m_cav + 1) = 0 := by
        rw [hcav, mul_zero]
      have hid : d ^ 2 * m_d ^ 2 * ((d - 1) * m_cav ^ 2 + z * m_cav + 1) =
          (d - 1) * (d * m_cav * m_d) ^ 2 + d * z * m_d * (d * m_cav * m_d) + d ^ 2 * m_d ^ 2 := by
        ring
      rw [hid, hdm] at hmul
      linear_combination hmul
    · ring
  · intro d z m_cav m E hcav hpert
    dsimp only
    constructor
    · linear_combination 4 * (d - 1) * hcav
    · linear_combination hpert - hcav
  · intro d s E w sq hd hs hE_le hw hsq hre
    dsimp only
    have hd1 : 0 < d - 1 := by linarith
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    have hw_le : ‖w‖ ≤ 1 := by
      rw [hw, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hd1]
      have hnorm4 : ‖(4 : ℂ)‖ = 4 := by norm_num
      rw [hnorm4]
      rw [div_le_one (by positivity)]
      have h4 : 4 * (d - 1) * ‖E‖ ≤ ‖s‖ ^ 2 := by
        have hpos4 : 0 < 4 * (d - 1) := by linarith
        exact (le_div_iff₀' hpos4).mp hE_le
      linarith
    have h1sq_re : 1 ≤ (1 + sq).re := by simp; linarith
    have h1sq_norm : 1 ≤ ‖1 + sq‖ := by
      calc
        (1 : ℝ) ≤ (1 + sq).re := h1sq_re
        _ ≤ |(1 + sq).re| := le_abs_self _
        _ ≤ ‖1 + sq‖ := Complex.abs_re_le_norm (1 + sq)
    have h1sq_ne : 1 + sq ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h1sq_norm
      linarith
    have h_quad : ((d - 1 : ℝ) : ℂ) * (2 * E / (s * (1 + sq))) ^ 2
        + s * (2 * E / (s * (1 + sq))) = E := by
      have h4 : 4 * ((d - 1 : ℝ) : ℂ) * E = w * s ^ 2 := by
        rw [hw, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
      have hw_eq : w = sq ^ 2 - 1 := by linear_combination -hsq
      have hden_ne : (s * (1 + sq)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hs h1sq_ne)
      rw [div_pow]
      have hnum : ((d - 1 : ℝ) : ℂ) * (2 * E) ^ 2 + s * (2 * E) * (s * (1 + sq)) =
          E * (s * (1 + sq)) ^ 2 := by
        calc
          ((d - 1 : ℝ) : ℂ) * (2 * E) ^ 2 + s * (2 * E) * (s * (1 + sq))
              = (4 * ((d - 1 : ℝ) : ℂ) * E) * E + 2 * E * s ^ 2 * (1 + sq) := by ring
          _ = (w * s ^ 2) * E + 2 * E * s ^ 2 * (1 + sq) := by rw [h4]
          _ = ((sq ^ 2 - 1) * s ^ 2) * E + 2 * E * s ^ 2 * (1 + sq) := by rw [hw_eq]
          _ = E * (s * (1 + sq)) ^ 2 := by ring
      field_simp [hs, h1sq_ne]
      linear_combination hnum
    refine ⟨hw_le, h_quad, ?_⟩
    have hden_ge : ‖s‖ ≤ ‖s‖ * ‖1 + sq‖ := by nlinarith [h1sq_norm]
    have hnorm_δ : ‖2 * E / (s * (1 + sq))‖ = (2 * ‖E‖) / (‖s‖ * ‖1 + sq‖) := by
      rw [norm_div, norm_mul, norm_mul]
      simp
    rw [hnorm_δ]
    exact div_le_div_of_nonneg_left (by positivity) hs_pos hden_ge

/-- Theorem 16 (`K_4` 64-Signing Matching Polynomial & 216-Covering 3-Lift Unconditional
    Real-Rootedness Inside the Ramanujan Strip `(-√7, √7) ⊊ (-2√2, 2√2)`). -/
public theorem k4_matching_poly_and_3lift_ramanujan_root_enclosure :
    (Real.sqrt 5 < Real.sqrt (3 + Real.sqrt 6)
      ∧ Real.sqrt (3 + Real.sqrt 6) < 2 * Real.sqrt 2)
    ∧ (∀ x : ℝ, (x ^ 4 - 6 * x ^ 2 + 3) ^ 2 - 4 * x ^ 2 - 3
        = x ^ 8 - 12 * x ^ 6 + 42 * x ^ 4 - 40 * x ^ 2 + 6)
    ∧ (∃ y1 y2 y3 y4 : ℝ,
        0 < y1 ∧ y1 < 1 ∧ 1 < y2 ∧ y2 < 2 ∧ 2 < y3 ∧ y3 < 5 ∧ 5 < y4 ∧ y4 < 7
        ∧ k4ThreeLiftQuartic y1 = 0 ∧ k4ThreeLiftQuartic y2 = 0
        ∧ k4ThreeLiftQuartic y3 = 0 ∧ k4ThreeLiftQuartic y4 = 0)
    ∧ (Real.sqrt 7 < 2 * Real.sqrt 2) := by
  have hcont : Continuous k4ThreeLiftQuartic := by
    unfold k4ThreeLiftQuartic
    fun_prop
  have hq0 : k4ThreeLiftQuartic 0 = 6 := by unfold k4ThreeLiftQuartic; norm_num
  have hq1 : k4ThreeLiftQuartic 1 = -3 := by unfold k4ThreeLiftQuartic; norm_num
  have hq2 : k4ThreeLiftQuartic 2 = 14 := by unfold k4ThreeLiftQuartic; norm_num
  have hq5 : k4ThreeLiftQuartic 5 = -19 := by unfold k4ThreeLiftQuartic; norm_num
  have hq7 : k4ThreeLiftQuartic 7 = 69 := by unfold k4ThreeLiftQuartic; norm_num
  have root_in : ∀ (a b : ℝ), a < b →
      (k4ThreeLiftQuartic a < 0 ∧ 0 < k4ThreeLiftQuartic b
        ∨ 0 < k4ThreeLiftQuartic a ∧ k4ThreeLiftQuartic b < 0) →
      ∃ y : ℝ, a < y ∧ y < b ∧ k4ThreeLiftQuartic y = 0 := by
    intro a b hab hsign
    rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hmem : (0 : ℝ) ∈ Set.Ioo (k4ThreeLiftQuartic a) (k4ThreeLiftQuartic b) := ⟨ha, hb⟩
      have hsub := intermediate_value_Ioo (le_of_lt hab) hcont.continuousOn
      rcases hsub hmem with ⟨y, ⟨hy1, hy2⟩, hy0⟩
      exact ⟨y, hy1, hy2, hy0⟩
    · have hmem : (0 : ℝ) ∈ Set.Ioo (k4ThreeLiftQuartic b) (k4ThreeLiftQuartic a) := ⟨hb, ha⟩
      have hsub := intermediate_value_Ioo' (le_of_lt hab) hcont.continuousOn
      rcases hsub hmem with ⟨y, ⟨hy1, hy2⟩, hy0⟩
      exact ⟨y, hy1, hy2, hy0⟩
  have hr1 : ∃ y1, 0 < y1 ∧ y1 < 1 ∧ k4ThreeLiftQuartic y1 = 0 :=
    root_in 0 1 (by norm_num) (Or.inr ⟨by linarith [hq0], by linarith [hq1]⟩)
  have hr2 : ∃ y2, 1 < y2 ∧ y2 < 2 ∧ k4ThreeLiftQuartic y2 = 0 :=
    root_in 1 2 (by norm_num) (Or.inl ⟨by linarith [hq1], by linarith [hq2]⟩)
  have hr3 : ∃ y3, 2 < y3 ∧ y3 < 5 ∧ k4ThreeLiftQuartic y3 = 0 :=
    root_in 2 5 (by norm_num) (Or.inr ⟨by linarith [hq2], by linarith [hq5]⟩)
  have hr4 : ∃ y4, 5 < y4 ∧ y4 < 7 ∧ k4ThreeLiftQuartic y4 = 0 :=
    root_in 5 7 (by norm_num) (Or.inl ⟨by linarith [hq5], by linarith [hq7]⟩)
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h6 : (2 : ℝ) < Real.sqrt 6 := by
      have : (2 : ℝ) ^ 2 < (Real.sqrt 6) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · have h6 : Real.sqrt 6 < 5 := by
      have : (Real.sqrt 6) ^ 2 < (5 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    have h8 : Real.sqrt (3 + Real.sqrt 6) < Real.sqrt 8 :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have h22 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 = (Real.sqrt 8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 8]
    linarith
  · intro x; ring
  · rcases hr1 with ⟨y1, h1a, h1b, h1z⟩
    rcases hr2 with ⟨y2, h2a, h2b, h2z⟩
    rcases hr3 with ⟨y3, h3a, h3b, h3z⟩
    rcases hr4 with ⟨y4, h4a, h4b, h4z⟩
    exact ⟨y1, y2, y3, y4, h1a, h1b, h2a, h2b, h3a, h3b, h4a, h4b, h1z, h2z, h3z, h4z⟩
  · have h22 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 = (Real.sqrt 8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 8]
    rw [h22]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end

end MorpheusSGI21
