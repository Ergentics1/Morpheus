-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reusable Hermitian Spectral Resolvent & Exact Ward Identity API (`MorpheusSGI21.API.ResolventWard`)

Polymorphic Mathlib4 library over arbitrary finite index types `n` (`[Fintype n] [DecidableEq n]`)
and arbitrary Hermitian matrices `H : Matrix n n ℂ` (`hH : H.IsHermitian`):

1. Spectral resolvent `hermitianResolvent hH z = U * diag((λ_k - z)⁻¹) * Uᴴ` and normalized
   Stieltjes transform `normalizedStieltjes hH z = (1 / |n|) * tr(G(H, z))`.
2. Exact algebraic two-sided inverse `(H - zI) G(H, z) = I = G(H, z) (H - zI)` for `z.im ≠ 0`
   and universal first resolvent identity `G(z₁) - G(z₂) = (z₁ - z₂) G(z₁) G(z₂)`.
3. Exact row-wise Ward identity `∑ j, ‖G i j‖^2 = (G i i).im / z.im` and tracial Ward identity
   `(1 / |n|) ∑ i, ∑ j, ‖G i j‖^2 = (m_N(z)).im / z.im` for all `z.im > 0`.
4. Universal deterministic edge-exclusion theorem:
   `(m_N(E + iη)).im < 1 / (2 |n| η) → ∀ k, η < |λ_k(H) - E|`.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix

section Resolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral resolvent `G(H, z) = U * diag((λ_k - z)⁻¹) * Uᴴ` of an arbitrary Hermitian
    matrix `H : Matrix n n ℂ` at spectral parameter `z : ℂ`. -/
public noncomputable def hermitianResolvent {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) :
    Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ)
    * Matrix.diagonal (fun k : n => ((hH.eigenvalues k : ℂ) - z)⁻¹)
    * star (hH.eigenvectorUnitary : Matrix n n ℂ)

/-- Normalized Stieltjes transform `m_N(H, z) = (|n| : ℂ)⁻¹ * tr(G(H, z))`. -/
public noncomputable def normalizedStieltjes {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) : ℂ :=
  ((Fintype.card n : ℂ))⁻¹ * (hermitianResolvent hH z).trace

/-- For any real eigenvalue `λ` and any spectral parameter `z` with `z.im ≠ 0`,
    `((λ : ℂ) - z) ≠ 0`. -/
public lemma coe_real_sub_ne_zero_of_im_ne_zero (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (lam : ℂ) - z ≠ 0 := by
  intro h
  have him : ((lam : ℂ) - z).im = 0 := by rw [h]; simp
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
  exact hz him

/-- Exact imaginary part of `((λ : ℂ) - z)⁻¹`:
    `(((λ : ℂ) - z)⁻¹).im = z.im / ((λ - z.re)^2 + z.im^2)`. -/
public lemma inv_coe_real_sub_im (lam : ℝ) (z : ℂ) :
    (((lam : ℂ) - z)⁻¹).im = z.im / ((lam - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    neg_neg, mul_neg, neg_mul, neg_neg, sq]

/-- Exact squared norm of `((λ : ℂ) - z)⁻¹`:
    `‖((λ : ℂ) - z)⁻¹‖^2 = 1 / ((λ - z.re)^2 + z.im^2)`. -/
public lemma norm_sq_inv_coe_real_sub (lam : ℝ) (z : ℂ) :
    ‖((lam : ℂ) - z)⁻¹‖ ^ 2 = 1 / ((lam - z.re) ^ 2 + z.im ^ 2) := by
  rw [norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply, one_div]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul, neg_neg, sq]

/-- Scalar Ward identity on each eigenmode: for `z.im ≠ 0`,
    `‖((λ : ℂ) - z)⁻¹‖^2 = (((λ : ℂ) - z)⁻¹).im / z.im`. -/
public lemma scalar_ward_eigenmode (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖((lam : ℂ) - z)⁻¹‖ ^ 2 = (((lam : ℂ) - z)⁻¹).im / z.im := by
  rw [norm_sq_inv_coe_real_sub, inv_coe_real_sub_im]
  field_simp [hz]

/-- Unitary spectral decomposition of `H - z • 1`. -/
public lemma hermitian_sub_smul_one_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) :
    H - z • (1 : Matrix n n ℂ) =
      (hH.eigenvectorUnitary : Matrix n n ℂ)
        * Matrix.diagonal (fun k : n => (hH.eigenvalues k : ℂ) - z)
        * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hU : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hz1 : z • (1 : Matrix n n ℂ) =
      (hH.eigenvectorUnitary : Matrix n n ℂ)
        * Matrix.diagonal (fun _ : n => z)
        * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
    have hdz : Matrix.diagonal (fun _ : n => z) = z • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdz, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - Matrix.diagonal (fun _ : n => z)
      = Matrix.diagonal (fun k : n => (hH.eigenvalues k : ℂ) - z) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc
    H - z • (1 : Matrix n n ℂ)
        = (hH.eigenvectorUnitary : Matrix n n ℂ)
            * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
            * star (hH.eigenvectorUnitary : Matrix n n ℂ)
          - (hH.eigenvectorUnitary : Matrix n n ℂ)
            * Matrix.diagonal (fun _ : n => z)
            * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
          conv_lhs => rw [hspec, hz1]
    _ = (hH.eigenvectorUnitary : Matrix n n ℂ)
          * (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - Matrix.diagonal (fun _ : n => z))
          * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    _ = (hH.eigenvectorUnitary : Matrix n n ℂ)
          * Matrix.diagonal (fun k : n => (hH.eigenvalues k : ℂ) - z)
          * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
          rw [hdiag]

/-- Exact left inverse: `(H - z • 1) * G(H, z) = 1` for all `z.im ≠ 0`. -/
public theorem sub_smul_one_mul_hermitianResolvent {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (H - z • (1 : Matrix n n ℂ)) * hermitianResolvent hH z = 1 := by
  rw [hermitian_sub_smul_one_eq hH z, hermitianResolvent]
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hprod :
      Matrix.diagonal (fun k : n => (hH.eigenvalues k : ℂ) - z)
        * Matrix.diagonal (fun k : n => ((hH.eigenvalues k : ℂ) - z)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [mul_inv_cancel₀ (coe_real_sub_ne_zero_of_im_ne_zero (hH.eigenvalues i) hz)]
    · simp [hij]
  calc
    (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - z) * star U)
        * (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹) * star U)
        = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - z) * (star U * U)
          * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - z)
          * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹)) * star U := by
          rw [hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * star U := by rw [hprod, Matrix.mul_one]
    _ = 1 := hUU

/-- Exact right inverse: `G(H, z) * (H - z • 1) = 1` for all `z.im ≠ 0`. -/
public theorem hermitianResolvent_mul_sub_smul_one {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    hermitianResolvent hH z * (H - z • (1 : Matrix n n ℂ)) = 1 := by
  rw [hermitian_sub_smul_one_eq hH z, hermitianResolvent]
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hprod :
      Matrix.diagonal (fun k : n => ((hH.eigenvalues k : ℂ) - z)⁻¹)
        * Matrix.diagonal (fun k : n => (hH.eigenvalues k : ℂ) - z) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (coe_real_sub_ne_zero_of_im_ne_zero (hH.eigenvalues i) hz)]
    · simp [hij]
  calc
    (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹) * star U)
        * (U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - z) * star U)
        = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹) * (star U * U)
          * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - z) * star U := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹)
          * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ) - z)) * star U := by
          rw [hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * star U := by rw [hprod, Matrix.mul_one]
    _ = 1 := hUU

/-- Universal First Resolvent Identity:
    `G(H, z₁) - G(H, z₂) = (z₁ - z₂) • (G(H, z₁) * G(H, z₂))` for all `z₁.im ≠ 0, z₂.im ≠ 0`. -/
public theorem hermitianResolvent_sub_eq {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0) :
    hermitianResolvent hH z₁ - hermitianResolvent hH z₂ =
      (z₁ - z₂) • (hermitianResolvent hH z₁ * hermitianResolvent hH z₂) := by
  have h1 := hermitianResolvent_mul_sub_smul_one hH hz₁
  have h2 := sub_smul_one_mul_hermitianResolvent hH hz₂
  have hdiff : (H - z₂ • (1 : Matrix n n ℂ)) - (H - z₁ • (1 : Matrix n n ℂ)) =
      (z₁ - z₂) • (1 : Matrix n n ℂ) := by
    rw [sub_smul]; abel
  calc
    hermitianResolvent hH z₁ - hermitianResolvent hH z₂
        = hermitianResolvent hH z₁ * 1 - 1 * hermitianResolvent hH z₂ := by
          rw [Matrix.mul_one, Matrix.one_mul]
    _ = hermitianResolvent hH z₁ * ((H - z₂ • (1 : Matrix n n ℂ)) * hermitianResolvent hH z₂)
        - (hermitianResolvent hH z₁ * (H - z₁ • (1 : Matrix n n ℂ))) * hermitianResolvent hH z₂ := by
          rw [h2, h1]
    _ = hermitianResolvent hH z₁
        * ((H - z₂ • (1 : Matrix n n ℂ)) - (H - z₁ • (1 : Matrix n n ℂ)))
        * hermitianResolvent hH z₂ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
    _ = hermitianResolvent hH z₁ * ((z₁ - z₂) • (1 : Matrix n n ℂ)) * hermitianResolvent hH z₂ := by
          rw [hdiff]
    _ = (z₁ - z₂) • (hermitianResolvent hH z₁ * hermitianResolvent hH z₂) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- Exact spectral entry representation of the resolvent:
    `G(H, z) i j = ∑ k, U i k * ((λ_k - z)⁻¹ * star (U j k))`. -/
public lemma hermitianResolvent_apply {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (z : ℂ) (i j : n) :
    hermitianResolvent hH z i j =
      ∑ k : n, (hH.eigenvectorUnitary : Matrix n n ℂ) i k
        * (((hH.eigenvalues k : ℂ) - z)⁻¹
          * star ((hH.eigenvectorUnitary : Matrix n n ℂ) j k)) := by
  rw [hermitianResolvent, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_diagonal, Matrix.star_apply]
  ring

/-- Exact diagonal imaginary part of the resolvent:
    `(G(H, z) i i).im = ∑ k, ‖U i k‖^2 * (((λ_k - z)⁻¹).im)`. -/
public lemma hermitianResolvent_diag_im {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (z : ℂ) (i : n) :
    (hermitianResolvent hH z i i).im =
      ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖ ^ 2
        * (((hH.eigenvalues k : ℂ) - z)⁻¹).im := by
  rw [hermitianResolvent_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set u : ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) i k
  set w : ℂ := ((hH.eigenvalues k : ℂ) - z)⁻¹
  have hmul : u * (w * star u) = (u * star u) * w := by ring
  have hnorm : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, hnorm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

/-- Exact trace of the resolvent equals the sum over eigenvalues:
    `tr(G(H, z)) = ∑ k, ((λ_k - z)⁻¹)`. -/
public theorem hermitianResolvent_trace_eq_sum {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) :
    (hermitianResolvent hH z).trace = ∑ k : n, ((hH.eigenvalues k : ℂ) - z)⁻¹ := by
  rw [hermitianResolvent]
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  calc
    (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹) * star U).trace
        = (star U * (U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹))).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((star U * U) * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹)).trace := by
          rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun k => ((hH.eigenvalues k : ℂ) - z)⁻¹)).trace := by
          rw [hSU, Matrix.one_mul]
    _ = ∑ k : n, ((hH.eigenvalues k : ℂ) - z)⁻¹ := by
          simp [Matrix.trace]

/-- Exact imaginary part of the normalized Stieltjes transform `m_N(H, z)`:
    `(m_N(H, z)).im = (|n| : ℝ)⁻¹ * ∑ k, z.im / ((λ_k - z.re)^2 + z.im^2)`. -/
public theorem normalizedStieltjes_im_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) :
    (normalizedStieltjes hH z).im =
      (Fintype.card n : ℝ)⁻¹ * ∑ k : n, z.im / ((hH.eigenvalues k - z.re) ^ 2 + z.im ^ 2) := by
  rw [normalizedStieltjes, hermitianResolvent_trace_eq_sum]
  have hcoe : ((Fintype.card n : ℂ))⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hcoe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => inv_coe_real_sub_im (hH.eigenvalues k) z

/-- Exact product `G(H, z) * G(H, z)ᴴ = U * diag(‖(λ_k - z)⁻¹‖^2) * Uᴴ`. -/
public lemma hermitianResolvent_mul_conjTranspose {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) :
    hermitianResolvent hH z * (hermitianResolvent hH z)ᴴ =
      (hH.eigenvectorUnitary : Matrix n n ℂ)
        * Matrix.diagonal (fun k : n => ((‖((hH.eigenvalues k : ℂ) - z)⁻¹‖ ^ 2 : ℝ) : ℂ))
        * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  set D : Matrix n n ℂ := Matrix.diagonal (fun k : n => ((hH.eigenvalues k : ℂ) - z)⁻¹)
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hconj : (U * D * star U)ᴴ = U * Dᴴ * star U := by
    simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hDD : D * Dᴴ =
      Matrix.diagonal (fun k : n => ((‖((hH.eigenvalues k : ℂ) - z)⁻¹‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [hij]
  show (U * D * star U) * (U * D * star U)ᴴ = _
  rw [hconj]
  calc
    (U * D * star U) * (U * Dᴴ * star U)
        = U * D * (star U * U) * Dᴴ * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D * Dᴴ) * star U := by rw [hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun k : n => ((‖((hH.eigenvalues k : ℂ) - z)⁻¹‖ ^ 2 : ℝ) : ℂ))
          * star U := by rw [hDD]

/-- **Universal Exact Row-Wise Ward Identity:** For ANY Hermitian matrix `H : Matrix n n ℂ`,
    ANY spectral parameter `z : ℂ` with `z.im ≠ 0`, and ANY row `i : n`,
    `∑ j, ‖G(H, z) i j‖^2 = (G(H, z) i i).im / z.im`. -/
public theorem hermitianResolvent_ward_row {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 = (hermitianResolvent hH z i i).im / z.im := by
  have hdiag := congrArg (fun M : Matrix n n ℂ => (M i i).re)
    (hermitianResolvent_mul_conjTranspose hH z)
  have hlhs : ((hermitianResolvent hH z * (hermitianResolvent hH z)ᴴ) i i).re =
      ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hrhs :
      (((hH.eigenvectorUnitary : Matrix n n ℂ)
          * Matrix.diagonal (fun k : n => ((‖((hH.eigenvalues k : ℂ) - z)⁻¹‖ ^ 2 : ℝ) : ℂ))
          * star (hH.eigenvectorUnitary : Matrix n n ℂ)) i i).re =
      ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖ ^ 2
        * ‖((hH.eigenvalues k : ℂ) - z)⁻¹‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_diagonal, Matrix.star_apply]
    set u : ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) i k
    set c : ℝ := ‖((hH.eigenvalues k : ℂ) - z)⁻¹‖ ^ 2
    have hmul : (u * (c : ℂ)) * star u = (u * star u) * (c : ℂ) := by ring
    have hnorm : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hdiag
  rw [hdiag, hermitianResolvent_diag_im, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [scalar_ward_eigenmode (hH.eigenvalues k) hz, mul_div_assoc]

/-- **Universal Exact Tracial Ward Identity:** For ANY Hermitian matrix `H : Matrix n n ℂ`
    and ANY spectral parameter `z : ℂ` with `z.im ≠ 0`,
    `(|n| : ℝ)⁻¹ * ∑ i, ∑ j, ‖G(H, z) i j‖^2 = (m_N(H, z)).im / z.im`. -/
public theorem hermitianResolvent_ward_trace {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 =
      (normalizedStieltjes hH z).im / z.im := by
  have hsum : ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 =
      ((hermitianResolvent hH z).trace).im / z.im := by
    trans (∑ i : n, (hermitianResolvent hH z i i).im / z.im)
    · exact Finset.sum_congr rfl fun i _ => hermitianResolvent_ward_row hH hz i
    · rw [← Finset.sum_div, ← Complex.im_sum]
      rfl
  rw [hsum, normalizedStieltjes]
  have hcoe : ((Fintype.card n : ℂ))⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hcoe, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_div_assoc]

/-- **Universal Deterministic Spectral-Edge Exclusion Theorem:**
    For ANY Hermitian matrix `H : Matrix n n ℂ` (`Nonempty n`), ANY energy `E : ℝ`, and ANY
    resolution `η > 0`, if `(m_N(H, E + iη)).im < 1 / (2 * |n| * η)`, then `H` has NO
    eigenvalue inside the closed interval `[E - η, E + η]`. -/
public theorem eigenvalue_exclusion_of_stieltjes_im_lt [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η)
    (him : (normalizedStieltjes hH (E + η * Complex.I)).im < 1 / (2 * (Fintype.card n : ℝ) * η)) :
    ∀ k : n, η < |hH.eigenvalues k - E| := by
  intro k
  by_contra hle
  push Not at hle
  set z : ℂ := E + η * Complex.I
  have hzre : z.re = E := by simp [z]
  have hzim : z.im = η := by simp [z]
  have hNpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hterm_nonneg : ∀ j : n, 0 ≤ η / ((hH.eigenvalues j - E) ^ 2 + η ^ 2) := fun j =>
    div_nonneg hη.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsingle : η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) ≤
      ∑ j : n, η / ((hH.eigenvalues j - E) ^ 2 + η ^ 2) :=
    Finset.single_le_sum (fun j _ => hterm_nonneg j) (Finset.mem_univ k)
  have hsq : (hH.eigenvalues k - E) ^ 2 ≤ η ^ 2 := by
    nlinarith [sq_abs (hH.eigenvalues k - E), abs_nonneg (hH.eigenvalues k - E)]
  have hden_pos : 0 < (hH.eigenvalues k - E) ^ 2 + η ^ 2 := by positivity
  have hden_le : (hH.eigenvalues k - E) ^ 2 + η ^ 2 ≤ 2 * η ^ 2 := by linarith
  have hlow_k : 1 / (2 * η) ≤ η / ((hH.eigenvalues k - E) ^ 2 + η ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    nlinarith
  have hlow_m : 1 / (2 * (Fintype.card n : ℝ) * η) ≤ (normalizedStieltjes hH z).im := by
    rw [normalizedStieltjes_im_eq, hzre, hzim]
    have hmul : (Fintype.card n : ℝ)⁻¹ * (1 / (2 * η)) ≤
        (Fintype.card n : ℝ)⁻¹ * ∑ j : n, η / ((hH.eigenvalues j - E) ^ 2 + η ^ 2) :=
      mul_le_mul_of_nonneg_left (hlow_k.trans hsingle) (inv_nonneg.mpr hNpos.le)
    have heq : (Fintype.card n : ℝ)⁻¹ * (1 / (2 * η)) = 1 / (2 * (Fintype.card n : ℝ) * η) := by
      field_simp [hNpos.ne', hη.ne']
    linarith
  linarith

end Resolvent

end

end MorpheusSGI21.API
