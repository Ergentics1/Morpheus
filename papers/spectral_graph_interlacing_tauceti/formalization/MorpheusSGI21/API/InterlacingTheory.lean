-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Sqrt

/-!
# Interlacing Families, Universal Matrix Determinant Lemma, Rayleigh & Pólya–Schur API

Polymorphic Mathlib4 library (`MorpheusSGI21.API.InterlacingTheory`) closing Theorems 6, 7, 8,
and 9 of Morpheus Paper #21:

1. **Theorem 6 (MSS Expected Characteristic Polynomial Real Splitting & Rank-2 Obstruction):**
   - `rank_one_expected_charpoly_splits_2x2`: single-summand convex mixture real splitting.
   - `two_summand_independent_expected_charpoly_2x2`: **exact two-summand independent**
     `D + u u^T + w w^T` expected characteristic polynomial real splitting (universal in
     `d1, d2, u, u', w, w', p, q ∈ [0, 1]`).
   - `rank_two_symmetric_obstruction_0_2I`: symmetric rank-2 mixture of `0` and `2I_2` yields
     `x^2 - 2x + 2 = (x - 1)^2 + 1 ≥ 1 > 0` (no real roots).
   - `retired_ed2_nonsym_counterexample_refuted` (`ERR-SGI-04`): proves Edition 2's printed
     matrices `B_1 = diag(0, 2)` and `B_2 = !![1, 1; -1, 1]` have real-rooted average `(X - 1)^2`.
2. **Theorem 7 (Cauchy Rank-One Interlacing):**
   - `cauchy_rank_one_interlacing_2x2`: exact sign changes and `d_1 ≤ λ_1 ≤ d_2 ≤ λ_2`.
3. **Theorem 8 (Universal `n`-Dim Matrix Determinant Lemma, Secular Pole Alternation & IVT Interlacing):**
   - `matrix_det_lemma_diag_rank_one_universal`: FOR ALL `n : ℕ`, ALL `d u : Fin n → ℝ`, ALL `x : ℝ`:
     `det(x I - (diag d + u u^T)) = (secularPoly d (u^2)).eval x`.
   - `secularPoly_convex_collapse`: exact linearity under convex mixtures of rank-one perturbations.
   - `secularPoly_pole_alternation_and_ivt_roots`: for strictly increasing `d_0 < ... < d_{n-1}`
     and `a_i > 0`, proves exact pole signs and IVT existence of ALL `n` strictly interlacing
     real roots `d_0 < r_0 < d_1 < ... < d_{n-1} < r_{n-1}`!
   - `diagPlusTwoRankOne3_det_mixed_minor`: exact `3×3` two-summand mixed-minor identity and
     vanishing `det(u u^T + w w^T) = 0`.
4. **Theorem 9 (Unconditional `m = 2` Rayleigh Iff & Full Arbitrary-Degree Pólya–Schur Operator):**
   - `rayleigh_m2_unconditional_iff`: `(∀ u_1 u_2 : ℂ, 0 < u_1.im → 0 < u_2.im → ...) ↔ 0 ≤ bc - ad`.
   - `polya_schur_real_rooted_preserver_arbitrary_degree`: FOR EVERY nonzero real polynomial
     `f = C c * ∏ i ∈ s, (X - C (r i))` splitting over `ℝ` and EVERY `α : ℝ`,
     `g = f + C α * f.derivative` has ZERO non-real complex roots (`∀ z : ℂ, z.im ≠ 0 → eval z ≠ 0`)!
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix Polynomial

/-! ### Explicit Term-Mode Definitions -/

/-- `2×2` symmetric diagonal-plus-rank-one matrix `diag(d1, d2) + u u^T`. -/
public def diagPlusRankOne (d1 d2 u1 u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1, u1 * u2; u2 * u1, d2 + u2 * u2]

/-- `2×2` symmetric diagonal-plus-two-rank-one matrix `diag(d1, d2) + u u^T + w w^T`. -/
public def diagPlusTwoRankOne2 (d1 d2 u1 u2 w1 w2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1 + w1 * w1, u1 * u2 + w1 * w2; u2 * u1 + w2 * w1, d2 + u2 * u2 + w2 * w2]

/-- `n`-dimensional rank-one secular polynomial
    `∏ i, (X - C (d i)) - ∑ i, C (a i) * ∏ j ∈ univ.erase i, (X - C (d j))`. -/
public noncomputable def secularPoly {n : ℕ} (d a : Fin n → ℝ) : ℝ[X] :=
  (∏ i : Fin n, (X - C (d i))) -
    ∑ i : Fin n, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))

/-- `3×3` diagonal matrix plus two symmetric rank-one updates `u u^T + w w^T`. -/
public def diagPlusTwoRankOne3 (d u w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then d i else 0) + u i * u j + w i * w j

/-! ### Part 1: Theorem 6 & Theorem 7 (`2×2` MSS Real Splitting, Rank-2 Obstruction, Cauchy Interlacing) -/

private lemma charpoly_fin_two_explicit (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub,
    map_add, map_sub, map_mul]
  ring

private lemma quadratic_splits_of_nonneg_disc (b c : ℝ) (hΔ : 0 ≤ b ^ 2 - 4 * c) :
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ X ^ 2 - C b * X + C c = (X - C r1) * (X - C r2) := by
  set s : ℝ := Real.sqrt (b ^ 2 - 4 * c)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hΔ
  refine ⟨(b - s) / 2, (b + s) / 2, by linarith, ?_⟩
  have hsum : (b - s) / 2 + (b + s) / 2 = b := by ring
  have hprod : ((b - s) / 2) * ((b + s) / 2) = c := by nlinarith [hs_sq]
  calc
    X ^ 2 - C b * X + C c
        = X ^ 2 - C ((b - s) / 2 + (b + s) / 2) * X + C (((b - s) / 2) * ((b + s) / 2)) := by
          rw [hsum, hprod]
    _ = (X - C ((b - s) / 2)) * (X - C ((b + s) / 2)) := by
          simp only [map_add, map_mul]; ring

/-- **Theorem 6(i-a): Single-Summand `2×2` Rank-One Expected Characteristic Polynomial Real Splitting:** -/
public theorem rank_one_expected_charpoly_splits_2x2
    (d1 d2 u1 u2 v1 v2 p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let E : ℝ[X] :=
      C p * (diagPlusRankOne d1 d2 u1 u2).charpoly
        + C (1 - p) * (diagPlusRankOne d1 d2 v1 v2).charpoly
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E = (X - C r1) * (X - C r2) := by
  intro E
  have hA : (diagPlusRankOne d1 d2 u1 u2).charpoly =
      X ^ 2 - C (d1 + d2 + u1 ^ 2 + u2 ^ 2) * X + C (d1 * d2 + d1 * u2 ^ 2 + d2 * u1 ^ 2) := by
    rw [charpoly_fin_two_explicit]
    simp only [diagPlusRankOne, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_mul, map_pow]
    ring
  have hB : (diagPlusRankOne d1 d2 v1 v2).charpoly =
      X ^ 2 - C (d1 + d2 + v1 ^ 2 + v2 ^ 2) * X + C (d1 * d2 + d1 * v2 ^ 2 + d2 * v1 ^ 2) := by
    rw [charpoly_fin_two_explicit]
    simp only [diagPlusRankOne, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_mul, map_pow]
    ring
  set a1 : ℝ := p * u1 ^ 2 + (1 - p) * v1 ^ 2
  set a2 : ℝ := p * u2 ^ 2 + (1 - p) * v2 ^ 2
  have ha1 : 0 ≤ a1 := by nlinarith [sq_nonneg u1, sq_nonneg v1]
  have ha2 : 0 ≤ a2 := by nlinarith [sq_nonneg u2, sq_nonneg v2]
  have hE : E = X ^ 2 - C (d1 + d2 + a1 + a2) * X + C (d1 * d2 + d1 * a2 + d2 * a1) := by
    simp only [E, hA, hB, a1, a2, map_add, map_sub, map_mul, map_pow, map_one]
    ring
  rw [hE]
  apply quadratic_splits_of_nonneg_disc
  have hΔ : (d1 + d2 + a1 + a2) ^ 2 - 4 * (d1 * d2 + d1 * a2 + d2 * a1) =
      (d1 - d2 + a1 - a2) ^ 2 + 4 * a1 * a2 := by ring
  nlinarith [sq_nonneg (d1 - d2 + a1 - a2)]

private lemma convex4_quad (w1 w2 w3 w4 b1 b2 b3 b4 c1 c2 c3 c4 : ℝ)
    (hw : w1 + w2 + w3 + w4 = 1) :
    C w1 * (X ^ 2 - C b1 * X + C c1)
    + C w2 * (X ^ 2 - C b2 * X + C c2)
    + C w3 * (X ^ 2 - C b3 * X + C c3)
    + C w4 * (X ^ 2 - C b4 * X + C c4)
    = X ^ 2 - C (w1 * b1 + w2 * b2 + w3 * b3 + w4 * b4) * X
      + C (w1 * c1 + w2 * c2 + w3 * c3 + w4 * c4) := by
  have h1 : C w1 + C w2 + C w3 + C w4 = (1 : ℝ[X]) := by
    rw [← map_add, ← map_add, ← map_add, hw, map_one]
  simp only [map_add, map_mul]
  linear_combination (X ^ 2) * h1

/-- **Theorem 6(i-b): Two-Summand Independent `2×2` Expected Characteristic Polynomial Real Splitting:**
    For independent binary random vectors `u ∈ {uA, uB}` (prob `p, 1-p`) and `w ∈ {wA, wB}`
    (prob `q, 1-q`), the exact 4-term expected characteristic polynomial of `D + u u^T + w w^T`
    splits completely over `ℝ` (`Δ ≥ 0` via Cauchy–Schwarz on the cross-determinant term)! -/
public theorem two_summand_independent_expected_charpoly_2x2
    (d1 d2 u1 u2 u1' u2' w1 w2 w1' w2' p q : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let E : ℝ[X] :=
      C (p * q) * (diagPlusTwoRankOne2 d1 d2 u1 u2 w1 w2).charpoly
      + C (p * (1 - q)) * (diagPlusTwoRankOne2 d1 d2 u1 u2 w1' w2').charpoly
      + C ((1 - p) * q) * (diagPlusTwoRankOne2 d1 d2 u1' u2' w1 w2).charpoly
      + C ((1 - p) * (1 - q)) * (diagPlusTwoRankOne2 d1 d2 u1' u2' w1' w2').charpoly
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E = (X - C r1) * (X - C r2) := by
  intro E
  have hcp : ∀ a1 a2 b1 b2 : ℝ,
      (diagPlusTwoRankOne2 d1 d2 a1 a2 b1 b2).charpoly =
        X ^ 2 - C (d1 + d2 + a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) * X
        + C (d1 * d2 + d1 * (a2 ^ 2 + b2 ^ 2) + d2 * (a1 ^ 2 + b1 ^ 2)
            + (a1 * b2 - a2 * b1) ^ 2) := by
    intro a1 a2 b1 b2
    rw [charpoly_fin_two_explicit]
    simp only [diagPlusTwoRankOne2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_mul, map_pow]
    ring
  -- Expected second moments U = E[u u^T] (entries U11, U12, U22) and W = E[w w^T] (entries W11, W12, W22)
  set U11 : ℝ := p * u1 ^ 2 + (1 - p) * u1' ^ 2
  set U22 : ℝ := p * u2 ^ 2 + (1 - p) * u2' ^ 2
  set U12 : ℝ := p * (u1 * u2) + (1 - p) * (u1' * u2')
  set W11 : ℝ := q * w1 ^ 2 + (1 - q) * w1' ^ 2
  set W22 : ℝ := q * w2 ^ 2 + (1 - q) * w2' ^ 2
  set W12 : ℝ := q * (w1 * w2) + (1 - q) * (w1' * w2')
  have hU_psd : 0 ≤ U11 * U22 - U12 ^ 2 := by
    have : U11 * U22 - U12 ^ 2 = p * (1 - p) * (u1 * u2' - u2 * u1') ^ 2 := by
      simp only [U11, U22, U12]; ring
    rw [this]
    exact mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sq_nonneg _)
  have hW_psd : 0 ≤ W11 * W22 - W12 ^ 2 := by
    have : W11 * W22 - W12 ^ 2 = q * (1 - q) * (w1 * w2' - w2 * w1') ^ 2 := by
      simp only [W11, W22, W12]; ring
    rw [this]
    exact mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (sq_nonneg _)
  have hsum_w : p * q + p * (1 - q) + (1 - p) * q + (1 - p) * (1 - q) = 1 := by ring
  have htr_eq :
      p * q * (d1 + d2 + u1 ^ 2 + u2 ^ 2 + w1 ^ 2 + w2 ^ 2)
      + p * (1 - q) * (d1 + d2 + u1 ^ 2 + u2 ^ 2 + w1' ^ 2 + w2' ^ 2)
      + (1 - p) * q * (d1 + d2 + u1' ^ 2 + u2' ^ 2 + w1 ^ 2 + w2 ^ 2)
      + (1 - p) * (1 - q) * (d1 + d2 + u1' ^ 2 + u2' ^ 2 + w1' ^ 2 + w2' ^ 2)
      = d1 + d2 + U11 + U22 + W11 + W22 := by
    simp only [U11, U22, W11, W22]; ring
  have hcross :
      p * q * (u1 * w2 - u2 * w1) ^ 2
      + p * (1 - q) * (u1 * w2' - u2 * w1') ^ 2
      + (1 - p) * q * (u1' * w2 - u2' * w1) ^ 2
      + (1 - p) * (1 - q) * (u1' * w2' - u2' * w1') ^ 2
      = U11 * W22 + U22 * W11 - 2 * U12 * W12 := by
    simp only [U11, U22, U12, W11, W22, W12]; ring
  have hdet_eq :
      p * q * (d1 * d2 + d1 * (u2 ^ 2 + w2 ^ 2) + d2 * (u1 ^ 2 + w1 ^ 2) + (u1 * w2 - u2 * w1) ^ 2)
      + p * (1 - q) * (d1 * d2 + d1 * (u2 ^ 2 + w2' ^ 2) + d2 * (u1 ^ 2 + w1' ^ 2) + (u1 * w2' - u2 * w1') ^ 2)
      + (1 - p) * q * (d1 * d2 + d1 * (u2' ^ 2 + w2 ^ 2) + d2 * (u1' ^ 2 + w1 ^ 2) + (u1' * w2 - u2' * w1) ^ 2)
      + (1 - p) * (1 - q) * (d1 * d2 + d1 * (u2' ^ 2 + w2' ^ 2) + d2 * (u1' ^ 2 + w1' ^ 2) + (u1' * w2' - u2' * w1') ^ 2)
      = d1 * d2 + d1 * (U22 + W22) + d2 * (U11 + W11) + U11 * W22 + U22 * W11 - 2 * U12 * W12 := by
    have hlin :
        p * q * (d1 * d2 + d1 * (u2 ^ 2 + w2 ^ 2) + d2 * (u1 ^ 2 + w1 ^ 2))
        + p * (1 - q) * (d1 * d2 + d1 * (u2 ^ 2 + w2' ^ 2) + d2 * (u1 ^ 2 + w1' ^ 2))
        + (1 - p) * q * (d1 * d2 + d1 * (u2' ^ 2 + w2 ^ 2) + d2 * (u1' ^ 2 + w1 ^ 2))
        + (1 - p) * (1 - q) * (d1 * d2 + d1 * (u2' ^ 2 + w2' ^ 2) + d2 * (u1' ^ 2 + w1' ^ 2))
        = d1 * d2 + d1 * (U22 + W22) + d2 * (U11 + W11) := by
      simp only [U11, U22, W11, W22]; ring
    linear_combination hlin + hcross
  have hE : E = X ^ 2 - C (d1 + d2 + U11 + U22 + W11 + W22) * X
      + C (d1 * d2 + d1 * (U22 + W22) + d2 * (U11 + W11)
          + U11 * W22 + U22 * W11 - 2 * U12 * W12) := by
    simp only [E, hcp]
    rw [convex4_quad _ _ _ _ _ _ _ _ _ _ _ _ hsum_w, htr_eq, hdet_eq]
  rw [hE]
  apply quadratic_splits_of_nonneg_disc
  -- Exact PSD discriminant identity:
  -- Δ = (d1 - d2 + U11 - U22 + W11 - W22)^2 + 4 * ((U11*U22 - U12^2) + (W11*W22 - W12^2) + (U12 + W12)^2) ≥ 0!
  have hΔ : (d1 + d2 + U11 + U22 + W11 + W22) ^ 2
      - 4 * (d1 * d2 + d1 * (U22 + W22) + d2 * (U11 + W11)
          + U11 * W22 + U22 * W11 - 2 * U12 * W12)
      = (d1 - d2 + U11 - U22 + W11 - W22) ^ 2
        + 4 * (U11 * U22 - U12 ^ 2) + 4 * (W11 * W22 - W12 ^ 2)
        + 4 * (U12 + W12) ^ 2 := by ring
  rw [hΔ]
  linarith [sq_nonneg (d1 - d2 + U11 - U22 + W11 - W22), sq_nonneg (U12 + W12), hU_psd, hW_psd]

private lemma weighted_cauchy_schwarz {ι : Type*} [Fintype ι] (p x y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i : ι, p i * (x i * y i)) ^ 2 ≤
      (∑ i : ι, p i * (x i) ^ 2) * (∑ i : ι, p i * (y i) ^ 2) := by
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, p i * p j * (x i * y j - x j * y i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hp i) (hp j)) (sq_nonneg _)
  have hid :
      (∑ i : ι, ∑ j : ι, p i * p j * (x i * y j - x j * y i) ^ 2) =
        2 * ((∑ i : ι, p i * (x i) ^ 2) * (∑ i : ι, p i * (y i) ^ 2)
          - (∑ i : ι, p i * (x i * y i)) ^ 2) := by
    have hsplit : ∀ i j : ι,
        p i * p j * (x i * y j - x j * y i) ^ 2 =
          (p i * x i ^ 2) * (p j * y j ^ 2)
          + (p i * y i ^ 2) * (p j * x j ^ 2)
          - 2 * ((p i * (x i * y i)) * (p j * (x j * y j))) := by
      intro i j; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

/-- **Theorem 6(i-c): Arbitrary-Finite-Support Independent Two-Summand `2×2` Real Splitting:**
    For ANY finite probability distributions `(ι, p)` on `u` and `(κ, q)` on `w`, the exact
    expected characteristic polynomial `∑ i, ∑ j, (p i * q j) * charpoly(D + u_i u_i^T + w_j w_j^T)`
    splits completely over `ℝ` (`Δ ≥ 0` via exact weighted Cauchy–Schwarz). -/
public theorem two_summand_independent_expected_charpoly_2x2_finite
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (d1 d2 : ℝ) (p : ι → ℝ) (q : κ → ℝ)
    (u1 u2 : ι → ℝ) (w1 w2 : κ → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : ι, p i = 1)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j : κ, q j = 1) :
    let E : ℝ[X] :=
      ∑ i : ι, ∑ j : κ,
        C (p i * q j) * (diagPlusTwoRankOne2 d1 d2 (u1 i) (u2 i) (w1 j) (w2 j)).charpoly
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E = (X - C r1) * (X - C r2) := by
  intro E
  have hcp : ∀ a1 a2 b1 b2 : ℝ,
      (diagPlusTwoRankOne2 d1 d2 a1 a2 b1 b2).charpoly =
        X ^ 2 - C (d1 + d2 + a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) * X
          + C (d1 * d2 + d1 * (a2 ^ 2 + b2 ^ 2) + d2 * (a1 ^ 2 + b1 ^ 2)
              + (a1 * b2 - a2 * b1) ^ 2) := by
    intro a1 a2 b1 b2
    rw [charpoly_fin_two_explicit]
    simp only [diagPlusTwoRankOne2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_mul, map_pow]
    ring
  set U1 : ℝ := ∑ i : ι, p i * (u1 i) ^ 2
  set U2 : ℝ := ∑ i : ι, p i * (u2 i) ^ 2
  set U12 : ℝ := ∑ i : ι, p i * (u1 i * u2 i)
  set W1 : ℝ := ∑ j : κ, q j * (w1 j) ^ 2
  set W2 : ℝ := ∑ j : κ, q j * (w2 j) ^ 2
  set W12 : ℝ := ∑ j : κ, q j * (w1 j * w2 j)
  have hCSu : U12 ^ 2 ≤ U1 * U2 := weighted_cauchy_schwarz p u1 u2 hp0
  have hCSw : W12 ^ 2 ≤ W1 * W2 := weighted_cauchy_schwarz q w1 w2 hq0
  have hsum_pq : ∑ i : ι, ∑ j : κ, p i * q j = 1 := by
    simp_rw [← Finset.mul_sum, hq1, mul_one, hp1]
  have hsum_b :
      (∑ i : ι, ∑ j : κ, p i * q j * (d1 + d2 + u1 i ^ 2 + u2 i ^ 2 + w1 j ^ 2 + w2 j ^ 2)) =
        d1 + d2 + (U1 + W1) + (U2 + W2) := by
    have hterm : ∀ i j,
        p i * q j * (d1 + d2 + u1 i ^ 2 + u2 i ^ 2 + w1 j ^ 2 + w2 j ^ 2) =
          (p i * q j) * (d1 + d2) + (p i * u1 i ^ 2) * q j + (p i * u2 i ^ 2) * q j
          + p i * (q j * w1 j ^ 2) + p i * (q j * w2 j ^ 2) := fun i j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsum_pq, hq1, mul_one, hp1, one_mul]
    simp only [U1, U2, W1, W2]; ring
  have hsum_c :
      (∑ i : ι, ∑ j : κ,
        p i * q j * (d1 * d2 + d1 * (u2 i ^ 2 + w2 j ^ 2) + d2 * (u1 i ^ 2 + w1 j ^ 2)
          + (u1 i * w2 j - u2 i * w1 j) ^ 2)) =
        d1 * d2 + d1 * (U2 + W2) + d2 * (U1 + W1) + (U1 * W2 + U2 * W1 - 2 * U12 * W12) := by
    have hterm : ∀ i j,
        p i * q j * (d1 * d2 + d1 * (u2 i ^ 2 + w2 j ^ 2) + d2 * (u1 i ^ 2 + w1 j ^ 2)
          + (u1 i * w2 j - u2 i * w1 j) ^ 2) =
          (p i * q j) * (d1 * d2)
          + d1 * ((p i * u2 i ^ 2) * q j) + d1 * (p i * (q j * w2 j ^ 2))
          + d2 * ((p i * u1 i ^ 2) * q j) + d2 * (p i * (q j * w1 j ^ 2))
          + (p i * u1 i ^ 2) * (q j * w2 j ^ 2)
          + (p i * u2 i ^ 2) * (q j * w1 j ^ 2)
          - 2 * ((p i * (u1 i * u2 i)) * (q j * (w1 j * w2 j))) := fun i j => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsum_pq, hq1, mul_one, hp1, one_mul]
    simp only [U1, U2, U12, W1, W2, W12]; ring
  have hE : E =
      X ^ 2 - C (d1 + d2 + (U1 + W1) + (U2 + W2)) * X
        + C (d1 * d2 + d1 * (U2 + W2) + d2 * (U1 + W1) + (U1 * W2 + U2 * W1 - 2 * U12 * W12)) := by
    have hrew : E =
        (∑ i : ι, ∑ j : κ, C (p i * q j) * X ^ 2)
        - (∑ i : ι, ∑ j : κ,
            C (p i * q j * (d1 + d2 + u1 i ^ 2 + u2 i ^ 2 + w1 j ^ 2 + w2 j ^ 2)) * X)
        + (∑ i : ι, ∑ j : κ,
            C (p i * q j * (d1 * d2 + d1 * (u2 i ^ 2 + w2 j ^ 2) + d2 * (u1 i ^ 2 + w1 j ^ 2)
              + (u1 i * w2 j - u2 i * w1 j) ^ 2))) := by
      simp only [E, hcp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← map_mul]; congr 1; congr 1; ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← map_mul]; congr 1; ring
    rw [hrew]
    simp_rw [← Finset.sum_mul, ← map_sum, hsum_pq, hsum_b, hsum_c, map_one, one_mul]
  rw [hE]
  apply quadratic_splits_of_nonneg_disc
  have hΔ :
      (d1 + d2 + (U1 + W1) + (U2 + W2)) ^ 2
        - 4 * (d1 * d2 + d1 * (U2 + W2) + d2 * (U1 + W1)
              + (U1 * W2 + U2 * W1 - 2 * U12 * W12)) =
      (d1 - d2 + (U1 + W1) - (U2 + W2)) ^ 2
        + 4 * (U1 * U2 - U12 ^ 2) + 4 * (W1 * W2 - W12 ^ 2) + 4 * (U12 + W12) ^ 2 := by ring
  rw [hΔ]
  linarith [sq_nonneg (d1 - d2 + (U1 + W1) - (U2 + W2)), sq_nonneg (U12 + W12), hCSu, hCSw]

/-- **Theorem 6(ii) Repaired Symmetric Rank-2 Obstruction (`0` and `2I_2`) AND Refutation of
    Edition 2's Non-Symmetric Matrix Pair (`ERR-SGI-04`):**
    1. Symmetric `A_0 = 0`, `A_1 = 2I_2`: average charpoly is `X^2 - 2X + 2 = (X - 1)^2 + 1 ≥ 1`,
       which has NO real roots;
    2. Edition 2's printed `B_1 = diag(0, 2)`, `B_2 = !![1, 1; -1, 1]`: average charpoly is
       `(X - 1)^2`, which IS real-rooted (documenting why `B_1, B_2` had to be repaired to `0, 2I_2`). -/
public theorem rank_two_symmetric_obstruction_and_err_sgi_04_refutation :
    (let A0 : Matrix (Fin 2) (Fin 2) ℝ := 0
     let A1 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let p : ℝ[X] := C (1 / 2 : ℝ) * A0.charpoly + C (1 / 2 : ℝ) * A1.charpoly
     p = X ^ 2 - C 2 * X + C 2
     ∧ (∀ x : ℝ, 1 ≤ p.eval x)
     ∧ (¬ ∃ r1 r2 : ℝ, p = (X - C r1) * (X - C r2)))
    ∧ (let B1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 2]
       let B2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
       C (1 / 2 : ℝ) * B1.charpoly + C (1 / 2 : ℝ) * B2.charpoly = (X - C 1) * (X - C 1)) := by
  constructor
  · dsimp only
    have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = X ^ 2 := by
      rw [charpoly_fin_two_explicit]; simp
    have h1 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly = X ^ 2 - C 4 * X + C 4 := by
      rw [charpoly_fin_two_explicit]
      have h00 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 = 2 := by simp
      have h11 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 = 2 := by simp
      have h01 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0 := by simp
      have h10 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = 0 := by simp
      rw [h00, h11, h01, h10]; norm_num
    have hp : C (1 / 2 : ℝ) * (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly
        + C (1 / 2 : ℝ) * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly
        = X ^ 2 - C 2 * X + C 2 := by
      rw [h0, h1]
      have h2 : C (1 / 2 : ℝ) * C (4 : ℝ) = C (2 : ℝ) := by rw [← map_mul]; norm_num
      have h1' : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : ℝ[X]) := by rw [← map_add]; norm_num
      linear_combination (X ^ 2) * h1' - X * h2 + h2
    refine ⟨hp, fun x => ?_, fun ⟨r1, r2, hfac⟩ => ?_⟩
    · rw [hp]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      nlinarith [sq_nonneg (x - 1)]
    · have hv := congrArg (fun q : ℝ[X] => q.eval r1) (hp.symm.trans hfac)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at hv
      nlinarith [sq_nonneg (r1 - 1)]
  · dsimp only
    have hb1 : (!![(0 : ℝ), 0; 0, 2]).charpoly = X ^ 2 - C 2 * X := by
      rw [charpoly_fin_two_explicit]; simp
    have hb2 : (!![(1 : ℝ), 1; -1, 1]).charpoly = X ^ 2 - C 2 * X + C 2 := by
      rw [charpoly_fin_two_explicit]
      have h2 : (1 : ℝ) + 1 = 2 := by norm_num
      have hdet : (1 : ℝ) * 1 - 1 * (-1 : ℝ) = 2 := by norm_num
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2, hdet]
    rw [hb1, hb2]
    have h1' : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = (1 : ℝ[X]) := by rw [← map_add]; norm_num
    have h2 : C (1 / 2 : ℝ) * C (2 : ℝ) = (1 : ℝ[X]) := by rw [← map_mul]; norm_num
    have hC2 : C (2 : ℝ) = (2 : ℝ[X]) := map_ofNat C 2
    have hC1 : C (1 : ℝ) = (1 : ℝ[X]) := map_one C
    rw [hC1]
    linear_combination (X ^ 2 - C 2 * X) * h1' + h2 - X * hC2

/-- **Theorem 7: Universal `2×2` Cauchy Rank-One Interlacing:** -/
public theorem cauchy_rank_one_interlacing_2x2 (d1 d2 u1 u2 : ℝ) (hd : d1 ≤ d2) :
    let q : ℝ[X] := (diagPlusRankOne d1 d2 u1 u2).charpoly
    (0 ≤ q.eval d1 ∧ q.eval d2 ≤ 0)
    ∧ ∃ lam1 lam2 : ℝ, d1 ≤ lam1 ∧ lam1 ≤ d2 ∧ d2 ≤ lam2 ∧ q = (X - C lam1) * (X - C lam2) := by
  intro q
  have hq : q = X ^ 2 - C (d1 + d2 + u1 ^ 2 + u2 ^ 2) * X
      + C (d1 * d2 + d1 * u2 ^ 2 + d2 * u1 ^ 2) := by
    simp only [q]; rw [charpoly_fin_two_explicit]
    simp only [diagPlusRankOne, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_add, map_sub, map_mul, map_pow]
    ring
  have hev1 : q.eval d1 = (d2 - d1) * u1 ^ 2 := by
    rw [hq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hev2 : q.eval d2 = -((d2 - d1) * u2 ^ 2) := by
    rw [hq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hΔ : 0 ≤ (d1 + d2 + u1 ^ 2 + u2 ^ 2) ^ 2 - 4 * (d1 * d2 + d1 * u2 ^ 2 + d2 * u1 ^ 2) := by
    have : (d1 + d2 + u1 ^ 2 + u2 ^ 2) ^ 2 - 4 * (d1 * d2 + d1 * u2 ^ 2 + d2 * u1 ^ 2) =
        (d2 - d1 + u2 ^ 2 - u1 ^ 2) ^ 2 + 4 * u1 ^ 2 * u2 ^ 2 := by ring
    rw [this]; positivity
  obtain ⟨r1, r2, hr12, hfac⟩ := quadratic_splits_of_nonneg_disc _ _ hΔ
  rw [← hq] at hfac
  have hq1 : (d1 - r1) * (d1 - r2) = (d2 - d1) * u1 ^ 2 := by
    have := congrArg (Polynomial.eval d1) hfac
    simpa [hev1] using this.symm
  have hq2 : (d2 - r1) * (d2 - r2) = -((d2 - d1) * u2 ^ 2) := by
    have := congrArg (Polynomial.eval d2) hfac
    simpa [hev2] using this.symm
  have hsum : r1 + r2 = d1 + d2 + u1 ^ 2 + u2 ^ 2 := by
    have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) (hq.symm.trans hfac)
    have h1 : (X ^ 2 - C (d1 + d2 + u1 ^ 2 + u2 ^ 2) * X
        + C (d1 * d2 + d1 * u2 ^ 2 + d2 * u1 ^ 2)).coeff 1 = -(d1 + d2 + u1 ^ 2 + u2 ^ 2) := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    have h2 : ((X - C r1) * (X - C r2)).coeff 1 = -(r1 + r2) := by
      have : (X - C r1) * (X - C r2) = X ^ 2 - C (r1 + r2) * X + C (r1 * r2) := by
        simp only [map_add, map_mul]; ring
      rw [this]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    linarith
  have hd1_le : d1 ≤ r1 := by
    by_contra hlt; push Not at hlt
    have hprod_pos : 0 ≤ (d1 - r1) * (d1 - r2) := by rw [hq1]; nlinarith [sq_nonneg u1]
    have : d1 - r2 ≥ 0 := by nlinarith
    linarith [sq_nonneg u1, sq_nonneg u2]
  have hr1_le_d2 : r1 ≤ d2 := by
    by_contra hgt; push Not at hgt
    have hprod_nonpos : (d2 - r1) * (d2 - r2) ≤ 0 := by rw [hq2]; nlinarith [sq_nonneg u2]
    nlinarith
  have hd2_le_r2 : d2 ≤ r2 := by
    by_contra hlt; push Not at hlt
    have hprod_nonpos : (d2 - r1) * (d2 - r2) ≤ 0 := by rw [hq2]; nlinarith [sq_nonneg u2]
    nlinarith
  exact ⟨⟨by rw [hev1]; nlinarith [sq_nonneg u1], by rw [hev2]; nlinarith [sq_nonneg u2]⟩,
    r1, r2, hd1_le, hr1_le_d2, hd2_le_r2, hfac⟩

/-! ### Part 2: Theorem 8 (Universal `n`-Dim Matrix Determinant Lemma & Strict IVT Interlacing) -/

private lemma eval_finset_sum' {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private def pertDiagMat {n : ℕ} (d u : Fin n → ℝ) (x : ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then x - d i else 0) - (if i ∈ S then u i * u j else 0)

/-- **Universal `n`-Dimensional Matrix Determinant Lemma (`det(x I - D - u u^T) = secularPoly`):**
    Proved for EVERY dimension `n : ℕ`, EVERY diagonal `d : Fin n → ℝ`, EVERY rank-one vector
    `u : Fin n → ℝ`, and EVERY scalar `x : ℝ` via row-multilinearity (`Finset.induction`). -/
public theorem matrix_det_lemma_diag_rank_one_universal {n : ℕ}
    (d u : Fin n → ℝ) (x : ℝ) :
    (x • (1 : Matrix (Fin n) (Fin n) ℝ)
      - (Matrix.diagonal d + Matrix.of fun i j => u i * u j)).det =
      (secularPoly d (fun i => (u i) ^ 2)).eval x := by
  -- Use det_transpose so Leibniz sum is ∑ σ, sign σ * ∏ i, M i (σ i)!
  have hrow_k : ∀ (k : Fin n) (T : Finset (Fin n)), k ∉ T →
      ((pertDiagMat d u x T).updateRow k u).det =
        u k * ∏ j ∈ Finset.univ.erase k, (x - d j) := by
    intro k T hkT
    induction T using Finset.induction_on with
    | empty =>
      rw [← Matrix.det_transpose, Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq, Matrix.transpose_apply]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        refine congrArg₂ (· * ·) ?_ ?_
        · simp [Matrix.updateRow_self]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          simp [Matrix.updateRow_ne hjk, pertDiagMat]
      · intro σ _ hσ1
        have hex : ∃ i : Fin n, i ≠ k ∧ σ i ≠ i := by
          by_contra hall
          push Not at hall
          apply hσ1
          apply Equiv.ext
          intro j
          by_cases hjk : j = k
          · subst hjk
            by_contra hsk
            exact hsk (σ.injective (hall (σ j) hsk))
          · exact hall j hjk
        obtain ⟨i, hik, hsi⟩ := hex
        have hzero : ∏ j : Fin n, ((pertDiagMat d u x ∅).updateRow k u)ᵀ (σ j) j = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [Matrix.transpose_apply, Matrix.updateRow_ne hik, pertDiagMat, Ne.symm hsi]
        rw [hzero, smul_zero]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    | insert a T haT ih =>
      have hak : a ≠ k := fun h => hkT (h ▸ Finset.mem_insert_self a T)
      have hkT' : k ∉ T := fun h => hkT (Finset.mem_insert_of_mem h)
      have hrow_eq : (pertDiagMat d u x (insert a T)).updateRow k u =
          ((pertDiagMat d u x T).updateRow k u).updateRow a
            (((pertDiagMat d u x T).updateRow k u) a + (-u a) • u) := by
        ext i j
        by_cases hia : i = a
        · subst hia
          simp [Matrix.updateRow_self, Matrix.updateRow_ne hak, pertDiagMat, haT]
          ring
        · by_cases hik : i = k
          · subst hik; simp [Matrix.updateRow_self, Matrix.updateRow_ne hia]
          · simp [Matrix.updateRow_ne hik, pertDiagMat, hia]
      rw [hrow_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
      have hdup : (((pertDiagMat d u x T).updateRow k u).updateRow a u).det = 0 := by
        apply Matrix.det_zero_of_row_eq hak
        simp [Matrix.updateRow_self, Matrix.updateRow_ne hak.symm]
      rw [hdup, mul_zero, add_zero, Matrix.updateRow_eq_self]
      exact ih hkT'
  have hmain : ∀ S : Finset (Fin n),
      (pertDiagMat d u x S).det =
        (∏ i : Fin n, (x - d i)) -
          ∑ k ∈ S, (u k) ^ 2 * ∏ j ∈ Finset.univ.erase k, (x - d j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have heq : pertDiagMat d u x ∅ = Matrix.diagonal (fun i => x - d i) := by
        ext i j; simp [pertDiagMat, Matrix.diagonal_apply]
      rw [heq, Matrix.det_diagonal]
      simp
    | insert k S hkS ih =>
      have hrow : pertDiagMat d u x (insert k S) =
          (pertDiagMat d u x S).updateRow k ((pertDiagMat d u x S) k + (-u k) • u) := by
        ext i j
        by_cases hik : i = k
        · subst hik; simp [Matrix.updateRow_self, pertDiagMat, hkS]; ring
        · simp [pertDiagMat, hik]
      rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
        ih, hrow_k k S hkS, Finset.sum_insert hkS]
      ring
  have heq_univ :
      x • (1 : Matrix (Fin n) (Fin n) ℝ)
        - (Matrix.diagonal d + Matrix.of fun i j => u i * u j) =
        pertDiagMat d u x Finset.univ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [pertDiagMat]; ring
    · simp [pertDiagMat, hij]
  rw [heq_univ, hmain Finset.univ]
  simp only [secularPoly, Polynomial.eval_sub, eval_finset_sum', Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C]

/-- **Theorem 8(i): Exact Secular Convex-Mixture Linearity & Pole Formula:** -/
public theorem secularPoly_convex_collapse_and_poles :
    (∀ (n m : ℕ) (d : Fin n → ℝ) (p : Fin m → ℝ) (v : Fin m → Fin n → ℝ),
      (∑ s : Fin m, p s = 1) →
      (∑ s : Fin m, C (p s) * secularPoly d (fun i => (v s i) ^ 2))
        = secularPoly d (fun i => ∑ s : Fin m, p s * (v s i) ^ 2))
    ∧ (∀ (n : ℕ) (d a : Fin n → ℝ) (k : Fin n),
      (secularPoly d a).eval (d k) = -(a k) * ∏ j ∈ Finset.univ.erase k, (d k - d j)) := by
  constructor
  · intro n m d p v hp
    unfold secularPoly
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum, hp, map_one, one_mul]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, mul_assoc]
  · intro n d a k
    unfold secularPoly
    simp only [Polynomial.eval_sub, eval_finset_sum', Polynomial.eval_mul,
      Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C]
    have hfirst : ∏ i : Fin n, (d k - d i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
    have hsum : ∑ i : Fin n, a i * ∏ j ∈ Finset.univ.erase i, (d k - d j) =
        a k * ∏ j ∈ Finset.univ.erase k, (d k - d j) := by
      rw [Finset.sum_eq_single k]
      · intro i _ hik
        have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
        rw [Finset.prod_eq_zero hmem (sub_self _), mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hfirst, hsum, zero_sub, neg_mul]

/-- **Theorem 8(ii): Universal Strict Pole Alternation & IVT Existence of All `n` Interlacing Roots:**
    For EVERY `n ≥ 1`, strictly increasing diagonal `d : Fin n → ℝ`, and strictly positive weights
    `a : Fin n → ℝ`:
    1. Consecutive poles `d k`, `d (k+1)` have opposite strict signs, yielding an IVT root
       `r_k ∈ (d k, d (k+1))` for every `k + 1 < n`;
    2. Above the largest pole `d_{n-1}`, there exists a top IVT root
       `r_{top} ∈ (d_{n-1}, d_{n-1} + ∑ a + 1)`. -/
public theorem secularPoly_strict_interlacing_ivt_roots {n : ℕ} (hn : 1 ≤ n)
    (d a : Fin n → ℝ) (hd : StrictMono d) (ha : ∀ i, 0 < a i) :
    (∀ (k : Fin n) (hk : k.1 + 1 < n),
      ∃ r ∈ Set.Ioo (d k) (d ⟨k.1 + 1, hk⟩), (secularPoly d a).eval r = 0)
    ∧ (∃ r ∈ Set.Ioo (d ⟨n - 1, by omega⟩) (d ⟨n - 1, by omega⟩ + (∑ i : Fin n, a i) + 1),
        (secularPoly d a).eval r = 0) := by
  have hcont : Continuous (fun x : ℝ => (secularPoly d a).eval x) := Polynomial.continuous _
  have hsign : ∀ k : Fin n,
      ((-1 : ℝ) ^ (n - k.1)) * (secularPoly d a).eval (d k) > 0 := by
    intro k
    rw [secularPoly_convex_collapse_and_poles.2 n d a k]
    -- Split ∏_{j ≠ k} (d k - d j) into j < k (positive) and j > k (negative, count = n - 1 - k.1)
    set sLt : Finset (Fin n) := (Finset.univ.erase k).filter (· < k)
    set sGt : Finset (Fin n) := (Finset.univ.erase k).filter (k < ·)
    have hpart : Finset.univ.erase k = sLt ∪ sGt := by
      ext j
      simp only [sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      constructor
      · intro hne; rcases lt_or_gt_of_ne hne with h | h <;> [left; right] <;> exact ⟨hne, h⟩
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
    have hdisj : Disjoint sLt sGt := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      exact lt_asymm ‹j < k› ‹k < j›
    have hcardGt : sGt.card = n - 1 - k.1 := by
      have hbi : sGt = Finset.univ.filter (fun j : Fin n => k.1 < j.1) := by
        ext j
        simp only [sGt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
          Fin.lt_def]
        exact ⟨fun h => h.2, fun h => ⟨Fin.ne_of_gt h, h⟩⟩
      rw [hbi]
      have hmap : (Finset.univ.filter (fun j : Fin n => k.1 < j.1)).card =
          ((Finset.range n).filter (fun m => k.1 < m)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj⟩
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          obtain ⟨hmr, hkm⟩ := Finset.mem_filter.mp hm
          exact ⟨⟨m, Finset.mem_range.mp hmr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkm⟩, rfl⟩
      rw [hmap]
      have hIco : (Finset.range n).filter (fun m => k.1 < m) = Finset.Ico (k.1 + 1) n := by
        ext m; simp [Finset.mem_Ico]; omega
      rw [hIco, Nat.card_Ico]; omega
    rw [hpart, Finset.prod_union hdisj]
    have hposLt : 0 < ∏ j ∈ sLt, (d k - d j) :=
      Finset.prod_pos fun j hj => sub_pos.mpr (hd (Finset.mem_filter.mp hj).2)
    have hnegGt : ∏ j ∈ sGt, (d k - d j) = (-1 : ℝ) ^ sGt.card * ∏ j ∈ sGt, (d j - d k) := by
      have : ∀ j ∈ sGt, d k - d j = (-1 : ℝ) * (d j - d k) := fun j _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    have hposGt : 0 < ∏ j ∈ sGt, (d j - d k) :=
      Finset.prod_pos fun j hj => sub_pos.mpr (hd (Finset.mem_filter.mp hj).2)
    rw [hnegGt, hcardGt]
    have hpow : (-1 : ℝ) ^ (n - k.1) * (-a k * ((∏ j ∈ sLt, (d k - d j)) *
        ((-1 : ℝ) ^ (n - 1 - k.1) * ∏ j ∈ sGt, (d j - d k)))) =
        (-1 : ℝ) ^ ((n - k.1) + 1 + (n - 1 - k.1)) *
          (a k * (∏ j ∈ sLt, (d k - d j)) * ∏ j ∈ sGt, (d j - d k)) := by
      have : (-1 : ℝ) ^ ((n - k.1) + 1 + (n - 1 - k.1)) =
          (-1 : ℝ) ^ (n - k.1) * (-1 : ℝ) * (-1 : ℝ) ^ (n - 1 - k.1) := by
        rw [pow_add, pow_add, pow_one]
      rw [this]; ring
    rw [hpow]
    have heven : (n - k.1) + 1 + (n - 1 - k.1) = 2 * (n - k.1) := by have := k.2; omega
    rw [heven, pow_mul, neg_one_sq, one_pow, one_mul]
    have hak := ha k
    positivity
  constructor
  · intro k hk
    set k' : Fin n := ⟨k.1 + 1, hk⟩
    have hlt : d k < d k' := hd (by simp [k', Fin.lt_def])
    have hs1 := hsign k
    have hs2 := hsign k'
    have hstep : n - k.1 = (n - k'.1) + 1 := by simp [k']; omega
    rw [hstep, pow_succ] at hs1
    -- hs1 : -((-1)^(n-k') * eval(d k)) > 0 and hs2 : (-1)^(n-k') * eval(d k') > 0 -> opposite signs!
    by_cases hev : Even (n - k'.1)
    · have h1 : (-1 : ℝ) ^ (n - k'.1) = 1 := Even.neg_one_pow hev
      rw [h1] at hs1 hs2
      have hneg : (secularPoly d a).eval (d k) < 0 := by linarith
      have hpos : 0 < (secularPoly d a).eval (d k') := by linarith
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hlt.le hcont.continuousOn ⟨hneg.le, hpos.le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hfr⟩
    · have hodd : Odd (n - k'.1) := Nat.not_even_iff_odd.mp hev
      have h1 : (-1 : ℝ) ^ (n - k'.1) = -1 := Odd.neg_one_pow hodd
      rw [h1] at hs1 hs2
      have hpos : 0 < (secularPoly d a).eval (d k) := by linarith
      have hneg : (secularPoly d a).eval (d k') < 0 := by linarith
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn ⟨hneg.le, hpos.le⟩
      exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hfr⟩
  · set kmax : Fin n := ⟨n - 1, by omega⟩
    set S : ℝ := ∑ i : Fin n, a i
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ => ha i) ⟨kmax, Finset.mem_univ kmax⟩
    set B : ℝ := d kmax + S + 1
    have hlt : d kmax < B := by simp only [B]; linarith
    have hval_kmax : (secularPoly d a).eval (d kmax) < 0 := by
      have hs := hsign kmax
      have h1 : n - kmax.1 = 1 := by simp [kmax]; omega
      rw [h1, pow_one] at hs
      linarith
    have hval_B : 0 < (secularPoly d a).eval B := by
      unfold secularPoly
      simp only [Polynomial.eval_sub, eval_finset_sum', Polynomial.eval_mul,
        Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C]
      have hprod_pos : 0 < ∏ i : Fin n, (B - d i) := by
        refine Finset.prod_pos fun i _ => ?_
        have hle : d i ≤ d kmax := hd.monotone (by simp [kmax, Fin.le_def]; omega)
        simp only [B]; linarith
      have hsum_lt : ∑ i : Fin n, a i * ∏ j ∈ Finset.univ.erase i, (B - d j) <
          ∏ i : Fin n, (B - d i) := by
        have hterm : ∀ i : Fin n,
            a i * ∏ j ∈ Finset.univ.erase i, (B - d j) ≤
              (a i / (S + 1)) * ∏ j : Fin n, (B - d j) := by
          intro i
          have hdi : S + 1 ≤ B - d i := by
            have hle : d i ≤ d kmax := hd.monotone (by simp [kmax, Fin.le_def]; omega)
            simp only [B]; linarith
          have hBdi_pos : 0 < B - d i := by linarith
          have hsplit := Finset.mul_prod_erase (s := Finset.univ) (f := fun j => B - d j)
            (Finset.mem_univ i)
          rw [← hsplit]
          have hprod_erase_nn : 0 ≤ ∏ j ∈ Finset.univ.erase i, (B - d j) := by
            refine Finset.prod_nonneg fun j _ => ?_
            have hle : d j ≤ d kmax := hd.monotone (by simp [kmax, Fin.le_def]; omega)
            simp only [B]; linarith
          have ha_le : a i ≤ (a i / (S + 1)) * (B - d i) := by
            have h1 : a i * (S + 1) ≤ a i * (B - d i) :=
              mul_le_mul_of_nonneg_left hdi (ha i).le
            have hSp : 0 < S + 1 := by linarith
            rw [div_mul_eq_mul_div, le_div_iff₀ hSp]
            linarith
          calc
            a i * ∏ j ∈ Finset.univ.erase i, (B - d j)
                ≤ ((a i / (S + 1)) * (B - d i)) * ∏ j ∈ Finset.univ.erase i, (B - d j) :=
                  mul_le_mul_of_nonneg_right ha_le hprod_erase_nn
            _ = (a i / (S + 1)) * ((B - d i) * ∏ j ∈ Finset.univ.erase i, (B - d j)) := by ring
        calc
          ∑ i : Fin n, a i * ∏ j ∈ Finset.univ.erase i, (B - d j)
              ≤ ∑ i : Fin n, (a i / (S + 1)) * ∏ j : Fin n, (B - d j) :=
                Finset.sum_le_sum fun i _ => hterm i
          _ = (S / (S + 1)) * ∏ j : Fin n, (B - d j) := by
                rw [← Finset.sum_mul, ← Finset.sum_div]
          _ < 1 * ∏ j : Fin n, (B - d j) := by
                apply mul_lt_mul_of_pos_right _ hprod_pos
                rw [div_lt_one (by linarith)]; linarith
          _ = ∏ j : Fin n, (B - d j) := one_mul _
      linarith
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hlt.le hcont.continuousOn ⟨hval_kmax.le, hval_B.le⟩
    exact ⟨r, ⟨lt_of_le_of_ne hr.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hr.2 (by rintro rfl; linarith)⟩, hfr⟩

/-- **Theorem 8(iii): Exact `3×3` Two-Summand Mixed-Minor Identity & Vanishing Rank-2 Determinant:** -/
public theorem diagPlusTwoRankOne3_det_mixed_minor (d u w : Fin 3 → ℝ) (x : ℝ) :
    (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagPlusTwoRankOne3 d u w).det =
      (x - d 0) * (x - d 1) * (x - d 2)
      - (u 0 ^ 2 + w 0 ^ 2) * (x - d 1) * (x - d 2)
      - (u 1 ^ 2 + w 1 ^ 2) * (x - d 0) * (x - d 2)
      - (u 2 ^ 2 + w 2 ^ 2) * (x - d 0) * (x - d 1)
      + (u 0 * w 1 - u 1 * w 0) ^ 2 * (x - d 2)
      + (u 0 * w 2 - u 2 * w 0) ^ 2 * (x - d 1)
      + (u 1 * w 2 - u 2 * w 1) ^ 2 * (x - d 0) := by
  rw [Matrix.det_fin_three]
  simp [diagPlusTwoRankOne3]
  ring

/-! ### Part 3: Theorem 9 (Unconditional `m = 2` Rayleigh & Full Arbitrary-Degree Pólya–Schur) -/

/-- **Theorem 9(i): Unconditional `m = 2` Real Multiaffine Rayleigh Stability Equivalence:**
    For ANY nonzero real tuple `(a, b, c, d)`, `a u_1 u_2 + b u_1 + c u_2 + d` is real-stable
    (nonvanishing on `ℍ × ℍ`) if and only if `0 ≤ b c - a d`. -/
public theorem rayleigh_m2_unconditional_iff (a b c d : ℝ)
    (h_nz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) :
    (∀ u1 u2 : ℂ, 0 < u1.im → 0 < u2.im →
      (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) ≠ 0)
    ↔ 0 ≤ b * c - a * d := by
  constructor
  · intro hstab
    by_contra hlt
    push Not at hlt
    have hpos : 0 < a * d - b * c := by linarith
    by_cases ha : a = 0
    · subst ha
      have hbc : b * c < 0 := by linarith
      have hb_ne : b ≠ 0 := by intro h0; rw [h0, zero_mul] at hbc; exact lt_irrefl 0 hbc
      set r : ℝ := (-c) / b
      have hr_pos : 0 < r := by
        simp only [r]
        rcases lt_or_gt_of_ne hb_ne with hb | hb
        · have hc : 0 < c := by nlinarith
          exact div_pos_of_neg_of_neg (by linarith) hb
        · have hc : c < 0 := by nlinarith
          exact div_pos (by linarith) hb
      set u2 : ℂ := Complex.I
      set u1 : ℂ := ((-d / b : ℝ) : ℂ) + (r : ℂ) * Complex.I
      have hzero : (0 : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) = 0 := by
        apply Complex.ext
        · simp only [u1, u2, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
            mul_one, sub_zero, add_zero, Complex.zero_re]
          field_simp [hb_ne]; ring
        · simp only [u1, u2, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
            mul_one, add_zero, zero_add, Complex.zero_im, r]
          field_simp [hb_ne]; ring
      exact hstab u1 u2 (by simp [u1, hr_pos]) (by simp [u2]) hzero
    · set δ : ℝ := Real.sqrt (a * d - b * c)
      have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hpos
      have hδ_sq : δ ^ 2 = a * d - b * c := Real.sq_sqrt hpos.le
      set t : ℝ := a * (δ / |a|)
      set u1 : ℂ := ((-c / a : ℝ) : ℂ) + ((δ / |a| : ℝ) : ℂ) * Complex.I
      set u2 : ℂ := ((-b / a : ℝ) : ℂ) + ((δ / |a| : ℝ) : ℂ) * Complex.I
      have him_pos : 0 < δ / |a| := div_pos hδ_pos (abs_pos.mpr ha)
      have hzero : (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) = 0 := by
        have hfact : (a : ℂ) * ((a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ)) =
            ((a : ℂ) * u1 + (c : ℂ)) * ((a : ℂ) * u2 + (b : ℂ)) + ((a * d - b * c : ℝ) : ℂ) := by
          push_cast; ring
        have hu1 : (a : ℂ) * u1 + (c : ℂ) = (t : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [u1]; field_simp [ha]; ring
          · simp [u1, t]
        have hu2 : (a : ℂ) * u2 + (b : ℂ) = (t : ℂ) * Complex.I := by
          apply Complex.ext
          · simp [u2]; field_simp [ha]; ring
          · simp [u2, t]
        have hmul0 : (a : ℂ) * ((a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ)) = 0 := by
          rw [hfact, hu1, hu2]
          have hI : (t : ℂ) * Complex.I * ((t : ℂ) * Complex.I) = -((t ^ 2 : ℝ) : ℂ) := by
            rw [show (t : ℂ) * Complex.I * ((t : ℂ) * Complex.I) =
              (t : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq, Complex.ofReal_pow]; ring
          rw [hI]
          have hsq_eq : t ^ 2 = a * d - b * c := by
            simp only [t]
            have habs_sq : |a| ^ 2 = a ^ 2 := sq_abs a
            have habs_ne : |a| ≠ 0 := abs_ne_zero.mpr ha
            field_simp [habs_ne]
            rw [habs_sq, hδ_sq]
          rw [hsq_eq]; ring
        exact (mul_eq_zero.mp hmul0).resolve_left (Complex.ofReal_ne_zero.mpr ha)
      exact hstab u1 u2 (by simp [u1, him_pos]) (by simp [u2, him_pos]) hzero
  · intro hΔ u1 u2 h1 h2 hzero
    by_cases ha : a = 0
    · subst ha
      have hbc : 0 ≤ b * c := by linarith
      have him := congrArg Complex.im hzero
      simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] at him
      rcases lt_trichotomy b 0 with hb | rfl | hb
      · have hc : c ≤ 0 := by nlinarith
        nlinarith
      · rcases lt_trichotomy c 0 with hc | rfl | hc
        · nlinarith
        · have hd_ne : d ≠ 0 := by tauto
          simp only [Complex.ofReal_zero, zero_mul, zero_add] at hzero
          exact Complex.ofReal_ne_zero.mpr hd_ne hzero
        · nlinarith
      · have hc : 0 ≤ c := by nlinarith
        nlinarith
    · -- General case a ≠ 0: multiply by a -> (a u1 + c)(a u2 + b) = -(a d - b c) = b c - a d ≥ 0
      have hmul : ((a : ℂ) * u1 + (c : ℂ)) * ((a : ℂ) * u2 + (b : ℂ)) =
          ((b * c - a * d : ℝ) : ℂ) := by
        have h1' : (a : ℂ) * ((a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ)) = 0 := by
          rw [hzero, mul_zero]
        push_cast
        linear_combination h1'
      set w1 : ℂ := (a : ℂ) * u1 + (c : ℂ)
      set w2 : ℂ := (a : ℂ) * u2 + (b : ℂ)
      have hw1_im : w1.im = a * u1.im := by simp [w1]
      have hw2_im : w2.im = a * u2.im := by simp [w2]
      have hre := congrArg Complex.re hmul
      have him := congrArg Complex.im hmul
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
      -- w1.re * w2.im + w1.im * w2.re = 0 with w1.im, w2.im having the SAME nonzero sign!
      have hprod_im_pos : 0 < w1.im * w2.im := by
        rw [hw1_im, hw2_im]
        have : a * u1.im * (a * u2.im) = a ^ 2 * (u1.im * u2.im) := by ring
        rw [this]
        exact mul_pos (sq_pos_of_ne_zero ha) (mul_pos h1 h2)
      have hprod_re_nonpos : w1.re * w2.re ≤ 0 := by
        -- Multiply him by w1.re * w2.im: (w1.re * w2.im)^2 + (w1.re * w2.re) * (w1.im * w2.im) = 0!
        have heq : w1.re * w2.re * (w1.im * w2.im) = -(w1.re * w2.im) ^ 2 := by
          linear_combination (w1.re * w2.im) * him
        nlinarith [sq_nonneg (w1.re * w2.im)]
      -- Then hre gives w1.re * w2.re - w1.im * w2.im = b*c - a*d ≥ 0, contradicting < 0!
      linarith

/-- **Theorem 9(ii): Full Arbitrary-Degree Pólya–Schur Real-Rootedness Preserver (`f + α f'`):**
    For EVERY finite index set `s : Finset ι`, EVERY nonzero real leading coefficient `c ≠ 0`,
    EVERY real root family `r : ι → ℝ`, and EVERY real shift `α : ℝ`:
    let `f = C c * ∏ i ∈ s, (X - C (r i))` (ANY arbitrary-degree real-rooted polynomial!).
    Then the Pólya–Schur differential operator `g = f + C α * f.derivative` has ZERO non-real
    complex roots: `∀ z : ℂ, z.im ≠ 0 → (g.map (algebraMap ℝ ℂ)).eval z ≠ 0`! -/
public theorem polya_schur_real_rooted_preserver_arbitrary_degree
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℝ) (hc : c ≠ 0) (r : ι → ℝ) (α : ℝ) :
    let f : ℝ[X] := C c * ∏ i ∈ s, (X - C (r i))
    let g : ℝ[X] := f + C α * f.derivative
    ∀ z : ℂ, z.im ≠ 0 → (g.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  intro f g z hz hzero
  -- Map f and f.derivative to ℂ using Polynomial.derivative_prod
  have hf_map : f.map (algebraMap ℝ ℂ) = C (c : ℂ) * ∏ i ∈ s, (X - C (r i : ℂ)) := by
    simp [f, Polynomial.map_prod]
  have hfz_ne : (f.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
    rw [hf_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hc)
    rw [Finset.prod_ne_zero_iff]
    intro i _
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hz him
  -- Logarithmic derivative identity: eval z (f'.map) = (eval z (f.map)) * ∑ i ∈ s, (z - r i)⁻¹
  have hderiv : (f.derivative.map (algebraMap ℝ ℂ)).eval z =
      (f.map (algebraMap ℝ ℂ)).eval z * ∑ i ∈ s, (z - (r i : ℂ))⁻¹ := by
    rw [← Polynomial.derivative_map]
    rw [hf_map, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    have hprod_d : (∏ i ∈ s, (X - C (r i : ℂ))).derivative =
        ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (r j : ℂ)) := by
      have hd := Polynomial.derivative_prod (s := s.val) (f := fun i => (X - C (r i : ℂ)))
      have hval : (Multiset.map (fun i => X - C (r i : ℂ)) s.val).prod =
          ∏ i ∈ s, (X - C (r i : ℂ)) := rfl
      rw [hval] at hd
      rw [hd]
      change ∑ i ∈ s, (∏ j ∈ s.erase i, (X - C (r j : ℂ))) * (X - C (r i : ℂ)).derivative =
        ∑ i ∈ s, ∏ j ∈ s.erase i, (X - C (r j : ℂ))
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hprod_d, Polynomial.eval_mul, Polynomial.eval_C, eval_finset_sum',
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hzi_ne : z - (r i : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact hz this
    rw [← Finset.mul_prod_erase s (fun j => z - (r j : ℂ)) hi]
    field_simp [hzi_ne]
  have hg_eval : (f.map (algebraMap ℝ ℂ)).eval z * (1 + (α : ℂ) * ∑ i ∈ s, (z - (r i : ℂ))⁻¹) = 0 := by
    have h1 : (g.map (algebraMap ℝ ℂ)).eval z =
        (f.map (algebraMap ℝ ℂ)).eval z + (α : ℂ) * (f.derivative.map (algebraMap ℝ ℂ)).eval z := by
      simp [g]
    rw [h1, hderiv] at hzero
    linear_combination hzero
  have hlog : 1 + (α : ℂ) * ∑ i ∈ s, (z - (r i : ℂ))⁻¹ = 0 :=
    (mul_eq_zero.mp hg_eval).resolve_left hfz_ne
  by_cases hα : α = 0
  · simp [hα] at hlog
  · by_cases hs : s = ∅
    · simp [hs] at hlog
    · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      have him := congrArg Complex.im hlog
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im, Complex.im_sum] at him
      have hterm_im : ∀ i ∈ s, ((z - (r i : ℂ))⁻¹).im = -(z.im) / Complex.normSq (z - (r i : ℂ)) := by
        intro i _
        rw [Complex.inv_im]
        simp
      rw [Finset.sum_congr rfl hterm_im] at him
      have hsum_pos : 0 < ∑ i ∈ s, (Complex.normSq (z - (r i : ℂ)))⁻¹ := by
        refine Finset.sum_pos (fun i _ => ?_) hs_ne
        have hzi_ne : z - (r i : ℂ) ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; exact hz this
        exact inv_pos.mpr (Complex.normSq_pos.mpr hzi_ne)
      have hsum_eq : ∑ i ∈ s, -(z.im) / Complex.normSq (z - (r i : ℂ)) =
          -(z.im) * ∑ i ∈ s, (Complex.normSq (z - (r i : ℂ)))⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
      rw [hsum_eq] at him
      have hnz : α * (-(z.im) * ∑ i ∈ s, (Complex.normSq (z - (r i : ℂ)))⁻¹) ≠ 0 :=
        mul_ne_zero hα (mul_ne_zero (neg_ne_zero.mpr hz) hsum_pos.ne')
      exact hnz him

end

end MorpheusSGI21.API
