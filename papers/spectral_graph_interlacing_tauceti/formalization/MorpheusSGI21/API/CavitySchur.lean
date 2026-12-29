-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.ResolventWard
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Finset.Card

/-!
# Cavity Schur Complement, Vertex Removal, & Arbitrary-Order Born Switching Expansion (`M-R2`)

Polymorphic Mathlib4 `v4.36.0` library (`MorpheusSGI21.API.CavitySchur`) over arbitrary finite
index types `n` (`[Fintype n] [DecidableEq n]`) and arbitrary Hermitian matrices `H : Matrix n n ℂ`,
discharging Milestone `M-R2` of Paper `#21` Open Problem 3 (`OF-1`):

1. **Exact Resolvent Bounds & Complex-Parameter Lipschitz Regularity:**
   - `hermitianResolvent_entry_norm_le`: `‖G(H, z) i j‖ ≤ |z.im|⁻¹` for all `i, j` and `z.im ≠ 0`.
   - `hermitianResolvent_entry_lipschitz` & `normalizedStieltjes_lipschitz`:
     `‖G(z₁) i j - G(z₂) i j‖ ≤ ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|)` and
     `‖m_n(z₁) - m_n(z₂)‖ ≤ ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|)`.
   - `hermitianResolvent_row_sum_norm_le`: Ward Cauchy–Schwarz row `L^1` bound
     `∑ j, ‖G(H, z) i j‖ ≤ √|n| * √((G(H, z) i i).im / z.im)`.
2. **Vertex/Subset Deletion `H^{(T)}` & Exact Block Schur-Complement Cavity Calculus:**
   - `deletedMatrix H T` (`IsHermitian` submatrix on `{j : n // j ∉ T}`).
   - `cavity_offdiag_col_identity` & `cavity_offdiag_row_identity`:
     `G_{ki} = -G_{ii} ∑_{j ≠ i} G^{(i)}_{kj} H_{ji}` and
     `G_{ik} = -G_{ii} ∑_{j ≠ i} H_{ij} G^{(i)}_{jk}`.
   - `schur_complement_cavity_identity`: exact Schur-complement inversion
     `G_{ii} * (H_{ii} - z - ∑_{j,k ≠ i} H_{ij} G^{(i)}_{jk} H_{ki}) = 1` and `G_{ii} ≠ 0`.
   - `resolvent_vertex_removal_identity`: exact rank-one vertex removal
     `G_{jk} - G^{(i)}_{jk} = G_{ji} * G_{ik} / G_{ii}` for all `j, k ≠ i`.
3. **Exact Universal Perturbation & Arbitrary-Order Born / Woodbury Switching Expansion:**
   - `resolvent_perturbation_left` & `resolvent_perturbation_right`:
     `G(H') - G(H) = -G(H) Δ G(H') = -G(H') Δ G(H)` for `Δ = H' - H`.
   - `resolvent_born_expansion`: exact `M`-th order telescoping Born series for ALL `M : ℕ`:
     `G(H') - G(H) = ∑_{r=1}^{M} (-1)^r (G(H) Δ)^r G(H) + (-1)^{M+1} (G(H) Δ)^{M+1} G(H')`.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix

section ResolventBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_inv_coe_real_sub_le (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖((lam : ℂ) - z)⁻¹‖ ≤ |z.im|⁻¹ := by
  have him : |z.im| ≤ ‖(lam : ℂ) - z‖ := by
    have h1 : ((lam : ℂ) - z).im = -z.im := by simp
    have h2 : |((lam : ℂ) - z).im| ≤ ‖(lam : ℂ) - z‖ := Complex.abs_im_le_norm _
    rwa [h1, abs_neg] at h2
  rw [norm_inv]
  exact inv_anti₀ (abs_pos.mpr hz) him

private lemma unitary_row_sq_sum {H : Matrix n n ℂ} (hH : H.IsHermitian) (i : n) :
    ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖ ^ 2 = 1 := by
  have hUU : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hdiag := congrArg (fun M : Matrix n n ℂ => (M i i).re) hUU
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum,
    Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re] at hdiag
  exact hdiag

private lemma unitary_row_inner_norm_le_one {H : Matrix n n ℂ} (hH : H.IsHermitian) (i j : n) :
    ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
      * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖ ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun k => ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖)
    (fun k => ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖)
  rw [unitary_row_sq_sum hH i, unitary_row_sq_sum hH j, mul_one] at hcs
  have hnn : 0 ≤ ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
      * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- **Universal Resolvent Entry Norm Bound:** For ANY Hermitian `H : Matrix n n ℂ`, ANY `z` with
    `z.im ≠ 0`, and ANY `i, j : n`, `‖G(H, z) i j‖ ≤ |z.im|⁻¹`. -/
public theorem hermitianResolvent_entry_norm_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i j : n) :
    ‖hermitianResolvent hH z i j‖ ≤ |z.im|⁻¹ := by
  rw [hermitianResolvent_apply]
  calc
    ‖∑ k : n, (hH.eigenvectorUnitary : Matrix n n ℂ) i k
        * (((hH.eigenvalues k : ℂ) - z)⁻¹
          * star ((hH.eigenvectorUnitary : Matrix n n ℂ) j k))‖
        ≤ ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k
            * (((hH.eigenvalues k : ℂ) - z)⁻¹
              * star ((hH.eigenvectorUnitary : Matrix n n ℂ) j k))‖ := norm_sum_le _ _
    _ = ∑ k : n, ‖((hH.eigenvalues k : ℂ) - z)⁻¹‖
          * (‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
            * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, norm_star]
          ring
    _ ≤ ∑ k : n, |z.im|⁻¹
          * (‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
            * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (norm_inv_coe_real_sub_le (hH.eigenvalues k) hz)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = |z.im|⁻¹ * ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
          * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖ := by
          rw [← Finset.mul_sum]
    _ ≤ |z.im|⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (unitary_row_inner_norm_le_one hH i j)
            (inv_nonneg.mpr (abs_nonneg _))
    _ = |z.im|⁻¹ := mul_one _

/-- **Universal Resolvent Entrywise Lipschitz Bound:**
    `‖G(H, z₁) i j - G(H, z₂) i j‖ ≤ ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|)`. -/
public theorem hermitianResolvent_entry_lipschitz {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0) (i j : n) :
    ‖hermitianResolvent hH z₁ i j - hermitianResolvent hH z₂ i j‖ ≤
      ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|) := by
  have hdiff : hermitianResolvent hH z₁ i j - hermitianResolvent hH z₂ i j =
      ∑ k : n, (hH.eigenvectorUnitary : Matrix n n ℂ) i k
        * ((((hH.eigenvalues k : ℂ) - z₁)⁻¹ - ((hH.eigenvalues k : ℂ) - z₂)⁻¹)
          * star ((hH.eigenvectorUnitary : Matrix n n ℂ) j k)) := by
    rw [hermitianResolvent_apply, hermitianResolvent_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hterm : ∀ k : n,
      ‖((hH.eigenvalues k : ℂ) - z₁)⁻¹ - ((hH.eigenvalues k : ℂ) - z₂)⁻¹‖ ≤
        ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|) := by
    intro k
    have h1 : (hH.eigenvalues k : ℂ) - z₁ ≠ 0 := coe_real_sub_ne_zero_of_im_ne_zero _ hz₁
    have h2 : (hH.eigenvalues k : ℂ) - z₂ ≠ 0 := coe_real_sub_ne_zero_of_im_ne_zero _ hz₂
    have halg : ((hH.eigenvalues k : ℂ) - z₁)⁻¹ - ((hH.eigenvalues k : ℂ) - z₂)⁻¹ =
        (z₁ - z₂) * ((hH.eigenvalues k : ℂ) - z₁)⁻¹ * ((hH.eigenvalues k : ℂ) - z₂)⁻¹ := by
      field_simp [h1, h2]; ring
    rw [halg, norm_mul, norm_mul, div_eq_mul_inv, mul_inv]
    have hb1 := norm_inv_coe_real_sub_le (hH.eigenvalues k) hz₁
    have hb2 := norm_inv_coe_real_sub_le (hH.eigenvalues k) hz₂
    calc
      ‖z₁ - z₂‖ * ‖((hH.eigenvalues k : ℂ) - z₁)⁻¹‖ * ‖((hH.eigenvalues k : ℂ) - z₂)⁻¹‖
          ≤ ‖z₁ - z₂‖ * |z₁.im|⁻¹ * |z₂.im|⁻¹ := by
            have h12 : ‖((hH.eigenvalues k : ℂ) - z₁)⁻¹‖ * ‖((hH.eigenvalues k : ℂ) - z₂)⁻¹‖ ≤
                |z₁.im|⁻¹ * |z₂.im|⁻¹ :=
              mul_le_mul hb1 hb2 (norm_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left h12 (norm_nonneg _)
      _ = ‖z₁ - z₂‖ * (|z₁.im|⁻¹ * |z₂.im|⁻¹) := by ring
  rw [hdiff]
  calc
    ‖∑ k : n, (hH.eigenvectorUnitary : Matrix n n ℂ) i k
        * ((((hH.eigenvalues k : ℂ) - z₁)⁻¹ - ((hH.eigenvalues k : ℂ) - z₂)⁻¹)
          * star ((hH.eigenvectorUnitary : Matrix n n ℂ) j k))‖
        ≤ ∑ k : n, ‖((hH.eigenvalues k : ℂ) - z₁)⁻¹ - ((hH.eigenvalues k : ℂ) - z₂)⁻¹‖
            * (‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
              * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖) := by
          refine (norm_sum_le _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, norm_mul, norm_star]; ring
    _ ≤ ∑ k : n, (‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|))
          * (‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
            * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact mul_le_mul_of_nonneg_right (hterm k) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|))
          * ∑ k : n, ‖(hH.eigenvectorUnitary : Matrix n n ℂ) i k‖
            * ‖(hH.eigenvectorUnitary : Matrix n n ℂ) j k‖ := by
          rw [← Finset.mul_sum]
    _ ≤ (‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|)) * 1 :=
          mul_le_mul_of_nonneg_left (unitary_row_inner_norm_le_one hH i j) (by positivity)
    _ = ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|) := mul_one _

/-- **Universal Normalized Stieltjes Transform Lipschitz Bound:**
    `‖m_n(H, z₁) - m_n(H, z₂)‖ ≤ ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|)`. -/
public theorem normalizedStieltjes_lipschitz [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0) :
    ‖normalizedStieltjes hH z₁ - normalizedStieltjes hH z₂‖ ≤
      ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|) := by
  have hNpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : normalizedStieltjes hH z₁ - normalizedStieltjes hH z₂ =
      ((Fintype.card n : ℂ))⁻¹ *
        ∑ i : n, (hermitianResolvent hH z₁ i i - hermitianResolvent hH z₂ i i) := by
    simp only [normalizedStieltjes, Matrix.trace, Matrix.diag, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (Fintype.card n : ℝ)⁻¹ * ‖∑ i : n, (hermitianResolvent hH z₁ i i - hermitianResolvent hH z₂ i i)‖
        ≤ (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ‖hermitianResolvent hH z₁ i i - hermitianResolvent hH z₂ i i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
    _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ _i : n, (‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          exact Finset.sum_le_sum fun i _ => hermitianResolvent_entry_lipschitz hH hz₁ hz₂ i i
    _ = ‖z₁ - z₂‖ / (|z₁.im| * |z₂.im|) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hNpos.ne', one_mul]

/-- **Ward Cauchy–Schwarz Row `L^1` Bound:** For `z.im > 0`,
    `∑ j, ‖G(H, z) i j‖ ≤ √|n| * √((G(H, z) i i).im / z.im)`. -/
public theorem hermitianResolvent_row_sum_norm_le {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (i : n) :
    ∑ j : n, ‖hermitianResolvent hH z i j‖ ≤
      Real.sqrt (Fintype.card n : ℝ) * Real.sqrt ((hermitianResolvent hH z i i).im / z.im) := by
  have hward := hermitianResolvent_ward_row hH hz.ne' i
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun _ => (1 : ℝ)) (fun j => ‖hermitianResolvent hH z i j‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  rw [hward] at hcs
  have hnn_im : 0 ≤ (hermitianResolvent hH z i i).im / z.im := by
    rw [← hward]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq_rhs : (Real.sqrt (Fintype.card n : ℝ)
      * Real.sqrt ((hermitianResolvent hH z i i).im / z.im)) ^ 2 =
      (Fintype.card n : ℝ) * ((hermitianResolvent hH z i i).im / z.im) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hnn_im]
  have hsum_nn : 0 ≤ ∑ j : n, ‖hermitianResolvent hH z i j‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card n : ℝ)
      * Real.sqrt ((hermitianResolvent hH z i i).im / z.im) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

end ResolventBounds

section VertexDeletionSchur

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Principal submatrix `H^{(T)}` obtained by deleting all indices in `T : Finset n`. -/
public def deletedMatrix (H : Matrix n n ℂ) (T : Finset n) :
    Matrix {j : n // j ∉ T} {j : n // j ∉ T} ℂ :=
  Matrix.of fun j k => H j.1 k.1

omit [Fintype n] [DecidableEq n] in
/-- Principal deletion preserves Hermiticity. -/
public lemma deletedMatrix_isHermitian {H : Matrix n n ℂ} (hH : H.IsHermitian) (T : Finset n) :
    (deletedMatrix H T).IsHermitian := by
  ext j k
  have hjk := congrFun (congrFun hH j.1) k.1
  simpa [deletedMatrix, Matrix.conjTranspose_apply] using hjk

/-- **Exact Off-Diagonal Cavity Column Identity:** For ANY Hermitian `H`, ANY vertex `i : n`,
    ANY `z` with `z.im ≠ 0`, and ANY `k ≠ i`:
    `G_{k i} = -G_{i i} * ∑_{j ≠ i} G^{(i)}_{k j} H_{j i}`. -/
public theorem cavity_offdiag_col_identity {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i : n) (k : {j : n // j ∉ ({i} : Finset n)}) :
    hermitianResolvent hH z k.1 i =
      -(hermitianResolvent hH z i i) *
        ∑ j : {j : n // j ∉ ({i} : Finset n)},
          hermitianResolvent (deletedMatrix_isHermitian hH {i}) z k j * H j.1 i := by
  let S := {x : n // x ∉ ({i} : Finset n)}
  let G := hermitianResolvent hH z
  let hHi := deletedMatrix_isHermitian hH {i}
  let Gi := hermitianResolvent hHi z
  let Mi : Matrix S S ℂ := deletedMatrix H {i} - z • (1 : Matrix S S ℂ)
  have hleft := sub_smul_one_mul_hermitianResolvent hH hz
  have hright_i : Gi * Mi = 1 := hermitianResolvent_mul_sub_smul_one hHi hz
  -- For each `j ≠ i`, the `(j, i)` entry of `(H - zI) G = I` is `0`.
  have hrow : ∀ j : S, ∑ m : S, Mi j m * G m.1 i = -(H j.1 i * G i i) := by
    intro j
    have hji_ne : j.1 ≠ i := by simpa using j.2
    have hent := congrFun (congrFun hleft j.1) i
    simp only [Matrix.mul_apply, Matrix.one_apply_ne hji_ne] at hent
    have hsplit :
        ∑ m : n, (H - z • (1 : Matrix n n ℂ)) j.1 m * G m i =
          (H - z • (1 : Matrix n n ℂ)) j.1 i * G i i +
            ∑ m ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) j.1 m * G m i :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hbij :
        ∑ m : S, Mi j m * G m.1 i =
          ∑ m ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) j.1 m * G m i := by
      refine Finset.sum_nbij' (fun m => m.1)
        (fun x => if hx : x = i then j else ⟨x, by simpa using hx⟩) ?_ ?_ ?_ ?_ ?_
      · intro m _
        exact Finset.mem_erase.mpr ⟨by simpa using m.2, Finset.mem_univ _⟩
      · intro x _
        exact Finset.mem_univ _
      · intro m _
        have hne : m.1 ≠ i := by simpa using m.2
        split_ifs with hx
        · exact absurd hx hne
        · rfl
      · intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        split_ifs with hxi
        · exact absurd hxi hne
        · rfl
      · intro m _
        by_cases hjm : j = m
        · subst hjm; simp [Mi, deletedMatrix]
        · have hjm' : j.1 ≠ m.1 := fun h => hjm (Subtype.ext h)
          simp [Mi, deletedMatrix, hjm, hjm']
    have hji_sub : (H - z • (1 : Matrix n n ℂ)) j.1 i = H j.1 i := by
      simp [Matrix.sub_apply, Matrix.one_apply_ne hji_ne]
    rw [hbij]
    rw [hsplit, hji_sub] at hent
    linear_combination hent
  -- Multiply on the left by `Gi` using `Gi * Mi = I`.
  calc
    G k.1 i = ∑ m : S, (1 : Matrix S S ℂ) k m * G m.1 i := by
          simp [Matrix.one_apply]
    _ = ∑ m : S, (Gi * Mi) k m * G m.1 i := by rw [hright_i]
    _ = ∑ j : S, Gi k j * ∑ m : S, Mi j m * G m.1 i := by
          simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ j : S, Gi k j * -(H j.1 i * G i i) := by
          refine Finset.sum_congr rfl fun j _ => by rw [hrow j]
    _ = -(G i i) * ∑ j : S, Gi k j * H j.1 i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- **Exact Off-Diagonal Cavity Row Identity:** For ANY Hermitian `H`, ANY vertex `i : n`,
    ANY `z` with `z.im ≠ 0`, and ANY `k ≠ i`:
    `G_{i k} = -G_{i i} * ∑_{j ≠ i} H_{i j} G^{(i)}_{j k}`. -/
public theorem cavity_offdiag_row_identity {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i : n) (k : {j : n // j ∉ ({i} : Finset n)}) :
    hermitianResolvent hH z i k.1 =
      -(hermitianResolvent hH z i i) *
        ∑ j : {j : n // j ∉ ({i} : Finset n)},
          H i j.1 * hermitianResolvent (deletedMatrix_isHermitian hH {i}) z j k := by
  let S := {x : n // x ∉ ({i} : Finset n)}
  let G := hermitianResolvent hH z
  let hHi := deletedMatrix_isHermitian hH {i}
  let Gi := hermitianResolvent hHi z
  let Mi : Matrix S S ℂ := deletedMatrix H {i} - z • (1 : Matrix S S ℂ)
  have hright := hermitianResolvent_mul_sub_smul_one hH hz
  have hleft_i : Mi * Gi = 1 := sub_smul_one_mul_hermitianResolvent hHi hz
  have hcol : ∀ j : S, ∑ m : S, G i m.1 * Mi m j = -(G i i * H i j.1) := by
    intro j
    have hij_ne : i ≠ j.1 := Ne.symm (by simpa using j.2)
    have hent := congrFun (congrFun hright i) j.1
    simp only [Matrix.mul_apply, Matrix.one_apply_ne hij_ne] at hent
    have hsplit :
        ∑ m : n, G i m * (H - z • (1 : Matrix n n ℂ)) m j.1 =
          G i i * (H - z • (1 : Matrix n n ℂ)) i j.1 +
            ∑ m ∈ Finset.univ.erase i, G i m * (H - z • (1 : Matrix n n ℂ)) m j.1 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hbij :
        ∑ m : S, G i m.1 * Mi m j =
          ∑ m ∈ Finset.univ.erase i, G i m * (H - z • (1 : Matrix n n ℂ)) m j.1 := by
      refine Finset.sum_nbij' (fun m => m.1)
        (fun x => if hx : x = i then j else ⟨x, by simpa using hx⟩) ?_ ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_erase.mpr ⟨by simpa using m.2, Finset.mem_univ _⟩
      · intro x _; exact Finset.mem_univ _
      · intro m _
        have hne : m.1 ≠ i := by simpa using m.2
        split_ifs with hx
        · exact absurd hx hne
        · rfl
      · intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        split_ifs with hxi
        · exact absurd hxi hne
        · rfl
      · intro m _
        by_cases hmj : m = j
        · subst hmj; simp [Mi, deletedMatrix]
        · have hmj' : m.1 ≠ j.1 := fun h => hmj (Subtype.ext h)
          simp [Mi, deletedMatrix, hmj, hmj']
    have hij_sub : (H - z • (1 : Matrix n n ℂ)) i j.1 = H i j.1 := by
      simp [Matrix.sub_apply, Matrix.one_apply_ne hij_ne]
    rw [hbij]
    rw [hsplit, hij_sub] at hent
    linear_combination hent
  calc
    G i k.1 = ∑ m : S, G i m.1 * (1 : Matrix S S ℂ) m k := by
          simp [Matrix.one_apply]
    _ = ∑ m : S, G i m.1 * (Mi * Gi) m k := by rw [hleft_i]
    _ = ∑ j : S, (∑ m : S, G i m.1 * Mi m j) * Gi j k := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ j : S, -(G i i * H i j.1) * Gi j k := by
          refine Finset.sum_congr rfl fun j _ => by rw [hcol j]
    _ = -(G i i) * ∑ j : S, H i j.1 * Gi j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- **Exact Universal Block Schur-Complement Cavity Identity:**
    For ANY finite Hermitian matrix `H : Matrix n n ℂ`, ANY vertex `i : n`, and ANY `z` with
    `z.im ≠ 0`:
    `G_{i i} * (H_{i i} - z - ∑_{j,k ≠ i} H_{i j} G^{(i)}_{j k} H_{k i}) = 1`
    (in particular `G_{i i} ≠ 0` and `(G_{i i})⁻¹ = H_{i i} - z - ∑_{j,k ≠ i} H_{i j} G^{(i)}_{j k} H_{k i}`). -/
public theorem schur_complement_cavity_identity {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    hermitianResolvent hH z i i *
      (H i i - z -
        ∑ k : {x : n // x ∉ ({i} : Finset n)},
          ∑ j : {x : n // x ∉ ({i} : Finset n)},
            H i k.1 * hermitianResolvent (deletedMatrix_isHermitian hH {i}) z k j * H j.1 i) = 1
      ∧ hermitianResolvent hH z i i ≠ 0 := by
  let S := {x : n // x ∉ ({i} : Finset n)}
  let G := hermitianResolvent hH z
  let hHi := deletedMatrix_isHermitian hH {i}
  let Gi := hermitianResolvent hHi z
  have hleft := sub_smul_one_mul_hermitianResolvent hH hz
  have hent := congrFun (congrFun hleft i) i
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hent
  have hsplit :
      ∑ k : n, (H - z • (1 : Matrix n n ℂ)) i k * G k i =
        (H - z • (1 : Matrix n n ℂ)) i i * G i i +
          ∑ k ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) i k * G k i :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hbij :
      ∑ k ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) i k * G k i =
        ∑ k : S, H i k.1 * G k.1 i := by
    by_cases hne_sub : Nonempty S
    · obtain ⟨k0⟩ := hne_sub
      refine Finset.sum_nbij' (fun x => if hx : x = i then k0 else ⟨x, by simpa using hx⟩)
        (fun k => k.1) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k _; exact Finset.mem_erase.mpr ⟨by simpa using k.2, Finset.mem_univ _⟩
      · intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        split_ifs with hxi
        · exact absurd hxi hne
        · rfl
      · intro k _
        have hne : k.1 ≠ i := by simpa using k.2
        split_ifs with hki
        · exact absurd hki hne
        · rfl
      · intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        have hix : i ≠ x := hne.symm
        simp [hne, Matrix.sub_apply, Matrix.one_apply_ne hix]
    · have hempty1 : Finset.univ.erase i = ∅ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
          not_not]
        by_contra hne
        exact hne_sub ⟨⟨x, by simpa using hne⟩⟩
      have hempty2 : (Finset.univ : Finset S) = ∅ := by
        ext x; exact False.elim (hne_sub ⟨x⟩)
      rw [hempty1, hempty2, Finset.sum_empty, Finset.sum_empty]
  have hdiag : (H - z • (1 : Matrix n n ℂ)) i i = H i i - z := by
    simp [Matrix.sub_apply]
  have hsubst :
      ∑ k : S, H i k.1 * G k.1 i =
        -(G i i) * ∑ k : S, ∑ j : S, H i k.1 * Gi k j * H j.1 i := by
    calc
      ∑ k : S, H i k.1 * G k.1 i
          = ∑ k : S, H i k.1 * (-(G i i) * ∑ j : S, Gi k j * H j.1 i) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hcol := cavity_offdiag_col_identity hH hz i k
            exact congrArg (H i k.1 * ·) hcol
      _ = -(G i i) * ∑ k : S, ∑ j : S, H i k.1 * Gi k j * H j.1 i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
  have hprod :
      G i i * (H i i - z - ∑ k : S, ∑ j : S, H i k.1 * Gi k j * H j.1 i) = 1 := by
    have hent' : (H - z • (1 : Matrix n n ℂ)) i i * G i i +
        ∑ k ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) i k * G k i = 1 := by
      simpa only [← hsplit] using hent
    rw [hdiag, hbij, hsubst] at hent'
    linear_combination hent'
  refine ⟨hprod, ?_⟩
  intro h0
  have h0' : G i i = 0 := h0
  rw [h0', zero_mul] at hprod
  exact zero_ne_one hprod

/-- **Exact Universal Rank-One Vertex-Removal Resolvent Identity:**
    For ANY finite Hermitian matrix `H : Matrix n n ℂ`, ANY `z` with `z.im ≠ 0`, ANY `i : n`,
    and ANY `j, k ≠ i`:
    `G_{j k} - G^{(i)}_{j k} = G_{j i} * G_{i k} / G_{i i}`. -/
public theorem resolvent_vertex_removal_identity {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (i : n)
    (j k : {x : n // x ∉ ({i} : Finset n)}) :
    hermitianResolvent hH z j.1 k.1 -
      hermitianResolvent (deletedMatrix_isHermitian hH {i}) z j k =
        hermitianResolvent hH z j.1 i * hermitianResolvent hH z i k.1 /
          hermitianResolvent hH z i i := by
  let S := {x : n // x ∉ ({i} : Finset n)}
  let G := hermitianResolvent hH z
  let hHi := deletedMatrix_isHermitian hH {i}
  let Gi := hermitianResolvent hHi z
  let Mi : Matrix S S ℂ := deletedMatrix H {i} - z • (1 : Matrix S S ℂ)
  have hGii_ne : G i i ≠ 0 := (schur_complement_cavity_identity hH hz i).2
  have hleft := sub_smul_one_mul_hermitianResolvent hH hz
  have hright_i : Gi * Mi = 1 := hermitianResolvent_mul_sub_smul_one hHi hz
  -- For each `l ≠ i`, the `(l, k)` entry of `(H - zI) G = I` splits into `i` plus `m ≠ i`.
  have hrow : ∀ l : S, ∑ m : S, Mi l m * G m.1 k.1 = (1 : Matrix S S ℂ) l k - H l.1 i * G i k.1 := by
    intro l
    have hli_ne : l.1 ≠ i := by simpa using l.2
    have hent := congrFun (congrFun hleft l.1) k.1
    simp only [Matrix.mul_apply] at hent
    have h1_eq : (1 : Matrix n n ℂ) l.1 k.1 = (1 : Matrix S S ℂ) l k := by
      by_cases hlk : l = k
      · subst hlk; simp
      · have hlk' : l.1 ≠ k.1 := fun h => hlk (Subtype.ext h)
        simp [hlk, hlk']
    have hsplit :
        ∑ m : n, (H - z • (1 : Matrix n n ℂ)) l.1 m * G m k.1 =
          (H - z • (1 : Matrix n n ℂ)) l.1 i * G i k.1 +
            ∑ m ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) l.1 m * G m k.1 :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    have hbij :
        ∑ m : S, Mi l m * G m.1 k.1 =
          ∑ m ∈ Finset.univ.erase i, (H - z • (1 : Matrix n n ℂ)) l.1 m * G m k.1 := by
      refine Finset.sum_nbij' (fun m => m.1)
        (fun x => if hx : x = i then l else ⟨x, by simpa using hx⟩) ?_ ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_erase.mpr ⟨by simpa using m.2, Finset.mem_univ _⟩
      · intro x _; exact Finset.mem_univ _
      · intro m _
        have hne : m.1 ≠ i := by simpa using m.2
        split_ifs with hx
        · exact absurd hx hne
        · rfl
      · intro x hx
        have hne : x ≠ i := (Finset.mem_erase.mp hx).1
        split_ifs with hxi
        · exact absurd hxi hne
        · rfl
      · intro m _
        by_cases hlm : l = m
        · subst hlm; simp [Mi, deletedMatrix]
        · have hlm' : l.1 ≠ m.1 := fun h => hlm (Subtype.ext h)
          simp [Mi, deletedMatrix, hlm, hlm']
    have hli_sub : (H - z • (1 : Matrix n n ℂ)) l.1 i = H l.1 i := by
      simp [Matrix.sub_apply, Matrix.one_apply_ne hli_ne]
    rw [hbij]
    rw [hsplit, hli_sub, h1_eq] at hent
    linear_combination hent
  have hGjk :
      G j.1 k.1 = Gi j k - (∑ l : S, Gi j l * H l.1 i) * G i k.1 := by
    calc
      G j.1 k.1 = ∑ m : S, (1 : Matrix S S ℂ) j m * G m.1 k.1 := by
            simp [Matrix.one_apply]
      _ = ∑ m : S, (Gi * Mi) j m * G m.1 k.1 := by rw [hright_i]
      _ = ∑ l : S, Gi j l * ∑ m : S, Mi l m * G m.1 k.1 := by
            simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      _ = ∑ l : S, Gi j l * ((1 : Matrix S S ℂ) l k - H l.1 i * G i k.1) := by
            refine Finset.sum_congr rfl fun l _ => by rw [hrow l]
      _ = (∑ l : S, Gi j l * (1 : Matrix S S ℂ) l k) -
            (∑ l : S, Gi j l * H l.1 i) * G i k.1 := by
            simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
      _ = Gi j k - (∑ l : S, Gi j l * H l.1 i) * G i k.1 := by
            simp [Matrix.one_apply]
  have hcol_j := cavity_offdiag_col_identity hH hz i j
  rw [eq_div_iff hGii_ne]
  have hstep : (G j.1 k.1 - Gi j k) * G i i =
      (-(G i i) * ∑ l : S, Gi j l * H l.1 i) * G i k.1 := by
    rw [hGjk]; ring
  rw [← hcol_j] at hstep
  exact hstep

end VertexDeletionSchur

section BornWoodbury

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Exact First-Order Resolvent Perturbation (Left Form):**
    For ANY two Hermitian matrices `H, H'` with `Δ = H' - H` and ANY `z.im ≠ 0`:
    `G(H', z) - G(H, z) = -(G(H, z) * (H' - H) * G(H', z))`. -/
public theorem resolvent_perturbation_left {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    hermitianResolvent hH' z - hermitianResolvent hH z =
      -(hermitianResolvent hH z * (H' - H) * hermitianResolvent hH' z) := by
  have h1 := hermitianResolvent_mul_sub_smul_one hH hz
  have h2 := sub_smul_one_mul_hermitianResolvent hH' hz
  have hdiff : (H - z • (1 : Matrix n n ℂ)) - (H' - z • (1 : Matrix n n ℂ)) = -(H' - H) := by
    abel
  calc
    hermitianResolvent hH' z - hermitianResolvent hH z
        = 1 * hermitianResolvent hH' z - hermitianResolvent hH z * 1 := by
          rw [Matrix.one_mul, Matrix.mul_one]
    _ = (hermitianResolvent hH z * (H - z • (1 : Matrix n n ℂ))) * hermitianResolvent hH' z
          - hermitianResolvent hH z * ((H' - z • (1 : Matrix n n ℂ)) * hermitianResolvent hH' z) := by
          rw [h1, h2]
    _ = hermitianResolvent hH z
          * ((H - z • (1 : Matrix n n ℂ)) - (H' - z • (1 : Matrix n n ℂ)))
          * hermitianResolvent hH' z := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul]
    _ = hermitianResolvent hH z * (-(H' - H)) * hermitianResolvent hH' z := by rw [hdiff]
    _ = -(hermitianResolvent hH z * (H' - H) * hermitianResolvent hH' z) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul]

/-- **Exact First-Order Resolvent Perturbation (Right Form):**
    `G(H', z) - G(H, z) = -(G(H', z) * (H' - H) * G(H, z))`. -/
public theorem resolvent_perturbation_right {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    hermitianResolvent hH' z - hermitianResolvent hH z =
      -(hermitianResolvent hH' z * (H' - H) * hermitianResolvent hH z) := by
  have h := resolvent_perturbation_left hH' hH hz
  have hsub : H - H' = -(H' - H) := by abel
  rw [hsub, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at h
  have hneg := congrArg Neg.neg h
  simpa [neg_sub] using hneg

/-- **Exact Arbitrary-Order Telescoping Born / Switching Resolvent Expansion:**
    For EVERY `M : ℕ`, EVERY pair of Hermitian matrices `H, H'` with `Δ = H' - H`, and EVERY
    `z` with `z.im ≠ 0` (with ZERO Neumann-radius hypothesis needed!):
    `G(H', z) - G(H, z) = ∑ r ∈ Finset.range M, (-1)^(r + 1) • ((G(H, z) * Δ)^(r + 1) * G(H, z))`
    `+ (-1)^(M + 1) • ((G(H, z) * Δ)^(M + 1) * G(H', z))`. -/
public theorem resolvent_born_expansion {H H' : Matrix n n ℂ}
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (M : ℕ) :
    let G := hermitianResolvent hH z
    let G' := hermitianResolvent hH' z
    let K := G * (H' - H)
    G' - G =
      (∑ r ∈ Finset.range M, ((-1 : ℂ) ^ (r + 1)) • (K ^ (r + 1) * G))
        + ((-1 : ℂ) ^ (M + 1)) • (K ^ (M + 1) * G') := by
  intro G G' K
  have hstep : G' - G = -(K * G') := by
    simpa [G, G', K, Matrix.mul_assoc] using resolvent_perturbation_left hH hH' hz
  have hG' : G' = G - K * G' := by
    have := congrArg (fun X => X + G) hstep
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_one, neg_smul, one_smul]
    exact hstep
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hpow : K ^ (M + 2) = K ^ (M + 1) * K := pow_succ K (M + 1)
    have hsplit : K ^ (M + 1) * G' = K ^ (M + 1) * G - K ^ (M + 2) * G' := by
      conv_lhs => rw [hG']
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hpow]
    have hsign : (-1 : ℂ) ^ (M + 2) = -((-1 : ℂ) ^ (M + 1)) := by
      rw [pow_succ]; ring
    rw [hsplit, smul_sub, hsign, neg_smul, sub_eq_add_neg]

end BornWoodbury

end

end MorpheusSGI21.API
