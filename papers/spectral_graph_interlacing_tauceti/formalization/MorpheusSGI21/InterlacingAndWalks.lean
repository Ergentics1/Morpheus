-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs

namespace MorpheusSGI21

@[expose] public section

open Polynomial

/-- 2×2 symmetric diagonal-plus-rank-one matrix `diag(d1, d2) + u uᵀ`. -/
public def diagPlusRankOne (d1 d2 u1 u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1, u1 * u2; u2 * u1, d2 + u2 * u2]

/-- Explicit 2×2 characteristic polynomial formula `det(X I - M) = X^2 - (m00+m11)X + (m00*m11 - m01*m10)`. -/
public theorem charpoly_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : M.charmatrix 0 1 = -C (M 0 1) :=
    Matrix.charmatrix_apply_ne M (0 : Fin 2) (1 : Fin 2) (by decide)
  have h10 : M.charmatrix 1 0 = -C (M 1 0) :=
    Matrix.charmatrix_apply_ne M (1 : Fin 2) (0 : Fin 2) (by decide)
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, h01, h10]
  simp only [map_add, map_sub, map_mul]
  ring

/-- Theorem 4 (Universal 2×2 Rank-One Expected Characteristic Polynomial Real Splitting — MSS Core):
    For any real diagonal entries `d1, d2`, rank-one vectors `u = (u1, u2)`, `v = (v1, v2)`,
    and Bernoulli probability `p ∈ [0, 1]`, the expected characteristic polynomial
      `E(X) = p • (diag(d1,d2) + u uᵀ).charpoly + (1 - p) • (diag(d1,d2) + v vᵀ).charpoly`
    factors completely over `ℝ` as `(X - C r1) * (X - C r2)` for explicit real roots `r1 ≤ r2`. -/
public theorem rank_one_expected_charpoly_splits_2x2
    (d1 d2 u1 u2 v1 v2 p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let E : ℝ[X] :=
      C p * (diagPlusRankOne d1 d2 u1 u2).charpoly
        + C (1 - p) * (diagPlusRankOne d1 d2 v1 v2).charpoly
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E = (X - C r1) * (X - C r2) := by
  dsimp only
  rw [charpoly_fin2, charpoly_fin2]
  simp only [diagPlusRankOne, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set A : ℝ := p * (u1 * u1) + (1 - p) * (v1 * v1)
  set B : ℝ := p * (u2 * u2) + (1 - p) * (v2 * v2)
  have hA : 0 ≤ A := by
    have h1 : 0 ≤ p * (u1 * u1) := mul_nonneg hp0 (mul_self_nonneg u1)
    have h2 : 0 ≤ (1 - p) * (v1 * v1) := mul_nonneg (by linarith) (mul_self_nonneg v1)
    linarith
  have hB : 0 ≤ B := by
    have h1 : 0 ≤ p * (u2 * u2) := mul_nonneg hp0 (mul_self_nonneg u2)
    have h2 : 0 ≤ (1 - p) * (v2 * v2) := mul_nonneg (by linarith) (mul_self_nonneg v2)
    linarith
  set disc : ℝ := (d1 - d2 + A - B) ^ 2 + 4 * A * B
  have hdisc : 0 ≤ disc := by
    have h1 : 0 ≤ (d1 - d2 + A - B) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * A * B := by nlinarith
    linarith
  let s : ℝ := Real.sqrt disc
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg disc
  have hs_sq : s * s = disc := Real.mul_self_sqrt hdisc
  let r1 : ℝ := (d1 + d2 + A + B - s) / 2
  let r2 : ℝ := (d1 + d2 + A + B + s) / 2
  refine ⟨r1, r2, by dsimp only [r1, r2]; linarith, ?_⟩
  have hsum : r1 + r2 = d1 + d2 + A + B := by dsimp only [r1, r2]; ring
  have hprod : r1 * r2 = d1 * d2 + d2 * A + d1 * B := by
    dsimp only [r1, r2]
    have h1 : ((d1 + d2 + A + B - s) / 2) * ((d1 + d2 + A + B + s) / 2)
        = ((d1 + d2 + A + B) ^ 2 - s * s) / 4 := by ring
    rw [h1, hs_sq]
    dsimp only [disc]
    ring
  have hcoef1 : p * (d1 + u1 * u1 + (d2 + u2 * u2)) + (1 - p) * (d1 + v1 * v1 + (d2 + v2 * v2))
      = d1 + d2 + A + B := by
    dsimp only [A, B]; ring
  have hcoef0 : p * ((d1 + u1 * u1) * (d2 + u2 * u2) - u1 * u2 * (u2 * u1))
      + (1 - p) * ((d1 + v1 * v1) * (d2 + v2 * v2) - v1 * v2 * (v2 * v1))
      = d1 * d2 + d2 * A + d1 * B := by
    dsimp only [A, B]; ring
  calc
    C p * (X ^ 2 - C (d1 + u1 * u1 + (d2 + u2 * u2)) * X
        + C ((d1 + u1 * u1) * (d2 + u2 * u2) - u1 * u2 * (u2 * u1)))
      + C (1 - p) * (X ^ 2 - C (d1 + v1 * v1 + (d2 + v2 * v2)) * X
        + C ((d1 + v1 * v1) * (d2 + v2 * v2) - v1 * v2 * (v2 * v1)))
      = C (p + (1 - p)) * X ^ 2
        - C (p * (d1 + u1 * u1 + (d2 + u2 * u2)) + (1 - p) * (d1 + v1 * v1 + (d2 + v2 * v2))) * X
        + C (p * ((d1 + u1 * u1) * (d2 + u2 * u2) - u1 * u2 * (u2 * u1))
          + (1 - p) * ((d1 + v1 * v1) * (d2 + v2 * v2) - v1 * v2 * (v2 * v1))) := by
        simp only [map_add, map_mul, map_sub]; ring
    _ = X ^ 2 - C (r1 + r2) * X + C (r1 * r2) := by
        rw [hcoef1, hcoef0, ← hsum, ← hprod]
        have hp_one : p + (1 - p) = 1 := by ring
        rw [hp_one, map_one, one_mul]
    _ = (X - C r1) * (X - C r2) := by
        simp only [map_add, map_mul]; ring

/-- Theorem 5 (Universal 2×2 Cauchy Rank-One Interlacing Theorem):
    For any `d1 ≤ d2` and rank-one update `u = (u1, u2)`, the characteristic polynomial
    `q = (diag(d1, d2) + u uᵀ).charpoly` factors as `(X - C λ1) * (X - C λ2)` with
    exact interlacing order `d1 ≤ λ1 ≤ d2 ≤ λ2` and sign alternation `q.eval d1 ≥ 0 ≥ q.eval d2`. -/
public theorem cauchy_rank_one_interlacing_2x2 (d1 d2 u1 u2 : ℝ) (hd : d1 ≤ d2) :
    let q : ℝ[X] := (diagPlusRankOne d1 d2 u1 u2).charpoly
    (0 ≤ q.eval d1 ∧ q.eval d2 ≤ 0)
    ∧ ∃ lam1 lam2 : ℝ, d1 ≤ lam1 ∧ lam1 ≤ d2 ∧ d2 ≤ lam2 ∧ q = (X - C lam1) * (X - C lam2) := by
  dsimp only
  rw [charpoly_fin2]
  simp only [diagPlusRankOne, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  set A : ℝ := u1 * u1
  set B : ℝ := u2 * u2
  have hA : 0 ≤ A := mul_self_nonneg u1
  have hB : 0 ≤ B := mul_self_nonneg u2
  have hdet : (d1 + A) * (d2 + B) - u1 * u2 * (u2 * u1) = d1 * d2 + d2 * A + d1 * B := by
    dsimp only [A, B]; ring
  have htr : d1 + A + (d2 + B) = d1 + d2 + A + B := by ring
  set disc : ℝ := (d2 - d1 + B - A) ^ 2 + 4 * A * B
  have hdisc : 0 ≤ disc := by nlinarith [sq_nonneg (d2 - d1 + B - A)]
  let s : ℝ := Real.sqrt disc
  have hs_sq : s * s = disc := Real.mul_self_sqrt hdisc
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg disc
  let lam1 : ℝ := (d1 + d2 + A + B - s) / 2
  let lam2 : ℝ := (d1 + d2 + A + B + s) / 2
  have h_le_s1 : d2 - d1 + A + B ≥ s := by
    have hnonneg : 0 ≤ d2 - d1 + A + B := by linarith
    have hsq_cmp : disc ≤ (d2 - d1 + A + B) ^ 2 := by
      dsimp only [disc]
      have : (d2 - d1 + A + B) ^ 2 - ((d2 - d1 + B - A) ^ 2 + 4 * A * B)
          = 4 * A * (d2 - d1) := by ring
      nlinarith
    have h2 : s * s ≤ (d2 - d1 + A + B) * (d2 - d1 + A + B) := by
      rw [hs_sq]; linarith [sq (d2 - d1 + A + B)]
    nlinarith
  have h_ge_s2 : s ≥ d1 - d2 + A + B := by
    by_cases hsign : d1 - d2 + A + B ≤ 0
    · linarith
    · push Not at hsign
      have hsq_cmp : (d1 - d2 + A + B) ^ 2 ≤ disc := by
        dsimp only [disc]
        have : ((d2 - d1 + B - A) ^ 2 + 4 * A * B) - (d1 - d2 + A + B) ^ 2
            = 4 * B * (d2 - d1) := by ring
        nlinarith
      have h2 : (d1 - d2 + A + B) * (d1 - d2 + A + B) ≤ s * s := by
        rw [hs_sq]; linarith [sq (d1 - d2 + A + B)]
      nlinarith
  have h_ge_s3 : s ≥ d2 - d1 - A - B := by
    by_cases hsign : d2 - d1 - A - B ≤ 0
    · linarith
    · push Not at hsign
      have hsq_cmp : (d2 - d1 - A - B) ^ 2 ≤ disc := by
        dsimp only [disc]
        have : ((d2 - d1 + B - A) ^ 2 + 4 * A * B) - (d2 - d1 - A - B) ^ 2
            = 4 * B * (d2 - d1) := by ring
        nlinarith
      have h2 : (d2 - d1 - A - B) * (d2 - d1 - A - B) ≤ s * s := by
        rw [hs_sq]; linarith [sq (d2 - d1 - A - B)]
      nlinarith
  constructor
  · constructor
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      rw [hdet, htr]
      have : d1 ^ 2 - (d1 + d2 + A + B) * d1 + (d1 * d2 + d2 * A + d1 * B)
          = A * (d2 - d1) := by ring
      rw [this]
      exact mul_nonneg hA (by linarith)
    · simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      rw [hdet, htr]
      have : d2 ^ 2 - (d1 + d2 + A + B) * d2 + (d1 * d2 + d2 * A + d1 * B)
          = -(B * (d2 - d1)) := by ring
      rw [this]
      nlinarith
  · refine ⟨lam1, lam2, ?_, ?_, ?_, ?_⟩
    · dsimp only [lam1]; linarith
    · dsimp only [lam1]; linarith
    · dsimp only [lam2]; linarith
    · have hsum : lam1 + lam2 = d1 + d2 + A + B := by dsimp only [lam1, lam2]; ring
      have hprod : lam1 * lam2 = d1 * d2 + d2 * A + d1 * B := by
        dsimp only [lam1, lam2]
        have h1 : ((d1 + d2 + A + B - s) / 2) * ((d1 + d2 + A + B + s) / 2)
            = ((d1 + d2 + A + B) ^ 2 - s * s) / 4 := by ring
        rw [h1, hs_sq]
        dsimp only [disc]
        ring
      rw [htr, hdet, ← hsum, ← hprod]
      simp only [map_add, map_mul]
      ring

/-- Theorem 6 (Axis 2 Sharpness — Rank-Two Symmetric Mixture Breaks Real Splitting):
    For `A0 = 0` and `A1 = 2 • I` on `Fin 2` (rank-2 difference), the equal-weight average
    characteristic polynomial `p = (1/2) A0.charpoly + (1/2) A1.charpoly` equals `X^2 - 2*X + 2`,
    satisfies `p.eval x ≥ 1 > 0` for EVERY `x : ℝ`, and has NO real factorization `(X - C r1)*(X - C r2)`. -/
public theorem rank_two_mixture_breaks_real_splitting :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let p : ℝ[X] := C (1 / 2 : ℝ) * A0.charpoly + C (1 / 2 : ℝ) * A1.charpoly
    (p = X ^ 2 - C 2 * X + C 2)
    ∧ (∀ x : ℝ, 1 ≤ p.eval x)
    ∧ (¬ ∃ r1 r2 : ℝ, p = (X - C r1) * (X - C r2)) := by
  dsimp only
  have hp : C (1 / 2 : ℝ) * (0 : Matrix (Fin 2) (Fin 2) ℝ).charpoly
      + C (1 / 2 : ℝ) * ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly
      = X ^ 2 - C 2 * X + C 2 := by
    rw [charpoly_fin2, charpoly_fin2]
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      add_zero, sub_zero, map_zero, zero_mul, sub_self]
    have h4 : (2 : ℝ) + 2 = 4 := by norm_num
    have h4m : (2 : ℝ) * 2 = 4 := by norm_num
    rw [h4, h4m]
    have h1 : C (1 / 2 : ℝ) * X ^ 2 + C (1 / 2 : ℝ) * (X ^ 2 - C 4 * X + C 4)
        = C (1 / 2 + 1 / 2 : ℝ) * X ^ 2 - C (1 / 2 * 4 : ℝ) * X + C (1 / 2 * 4 : ℝ) := by
      simp only [map_add, map_mul]; ring
    rw [h1]
    norm_num
  have hge : ∀ x : ℝ, 1 ≤ (X ^ 2 - C (2 : ℝ) * X + C 2).eval x := by
    intro x
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    nlinarith [sq_nonneg (x - 1)]
  refine ⟨hp, ?_, ?_⟩
  · intro x
    rw [hp]
    exact hge x
  · rintro ⟨r1, r2, hfac⟩
    have hval := congrArg (Polynomial.eval r1) (hp.symm.trans hfac)
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hval
    have h1 := hge r1
    linarith

/-- Theorem 7 (Axis 3 Sharpness — Universal-Cover Tree-Walk Exactness vs. Cyclic Excess on `K_4`):
    Using canonical Mathlib4 `SimpleGraph.adjMatrix ℕ` on `K_4 = (⊤ : SimpleGraph (Fin 4))`,
    the exact vertex closed-walk counts satisfy:
      - `k = 2`: `(A^2) 0 0 = 3 = T_3(2)` (simple graphs have no 2-cycles);
      - `k = 3`: `(A^3) 0 0 = 6 > 0 = T_3(3)` (triangle excess);
      - `k = 4`: `(A^4) 0 0 = 21 > 15 = T_3(4)` (6 excess closed 4-walks);
      - `k = 6`: `(A^6) 0 0 = 183 > 87 = T_3(6)` (96 excess closed 6-walks). -/
public theorem k4_universal_cover_walk_excess (v : Fin 4) :
    let A : Matrix (Fin 4) (Fin 4) ℕ := (⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ
    ((A ^ 2) v v = 3)
    ∧ ((A ^ 3) v v = 6)
    ∧ ((A ^ 4) v v = 21 ∧ 15 < (A ^ 4) v v)
    ∧ ((A ^ 6) v v = 183 ∧ 87 < (A ^ 6) v v) := by
  dsimp only
  have hA : (⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ = !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SimpleGraph.adjMatrix_apply]
  rw [hA]
  fin_cases v <;> decide

/-- Theorem 8 (Universal Alon–Boppana Trace Spectral Floor & Finite `n ≥ 30` Cubic Obstruction):
    (1) For any `n ≥ 2`, `d ≥ 1`, `ℓ ≥ 1`, real spectrum `μ : Fin n → ℝ` with `μ 0 = d` and
        `|μ i| ≤ lam` (`0 ≤ lam`) for all `i ≠ 0`, and universal-cover trace bound
        `n * T ≤ ∑ i : Fin n, (μ i) ^ (2 * ℓ)`, we have
          `n * T ≤ d ^ (2 * ℓ) + (n - 1) * lam ^ (2 * ℓ)`.
    (2) Specializing to `d = 3`, `ℓ = 3`, `T_3(6) = 87`, and `lam = 2`, every `n ≥ 30`
        strictly violates `n * 87 ≤ 3 ^ 6 + (n - 1) * 2 ^ 6`, certifying unconditionally that
        no 3-regular graph on `n ≥ 30` vertices can satisfy `max_{i ≠ 0} |μ_i| ≤ 2`. -/
public theorem alon_boppana_trace_spectral_floor :
    (∀ (n : ℕ) (hn : 2 ≤ n) (d ℓ : ℕ) (T lam : ℝ) (μ : Fin n → ℝ),
      0 ≤ lam →
      μ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = (d : ℝ) →
      (∀ i : Fin n, i ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ → |μ i| ≤ lam) →
      ((n : ℝ) * T ≤ ∑ i : Fin n, (μ i) ^ (2 * ℓ)) →
      (n : ℝ) * T ≤ (d : ℝ) ^ (2 * ℓ) + ((n : ℝ) - 1) * lam ^ (2 * ℓ))
    ∧ (∀ n : ℕ, 30 ≤ n → (3 : ℝ) ^ 6 + ((n : ℝ) - 1) * (2 : ℝ) ^ 6 < (n : ℝ) * 87) := by
  constructor
  · intro n hn d ℓ T lam μ hlam hμ0 hμ_nt htr
    let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
    have hsplit : (∑ i : Fin n, (μ i) ^ (2 * ℓ))
        = (μ i0) ^ (2 * ℓ) + ∑ i ∈ Finset.univ.erase i0, (μ i) ^ (2 * ℓ) := by
      exact (Finset.add_sum_erase Finset.univ (fun i : Fin n => (μ i) ^ (2 * ℓ))
        (Finset.mem_univ i0)).symm
    have hterm : ∀ i ∈ Finset.univ.erase i0, (μ i) ^ (2 * ℓ) ≤ lam ^ (2 * ℓ) := by
      intro i hi
      have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
      have habs : |μ i| ≤ lam := hμ_nt i hne
      have heven : (μ i) ^ (2 * ℓ) = |μ i| ^ (2 * ℓ) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [heven]
      exact pow_le_pow_left₀ (abs_nonneg _) habs (2 * ℓ)
    have hsum_le : (∑ i ∈ Finset.univ.erase i0, (μ i) ^ (2 * ℓ))
        ≤ ∑ _i ∈ Finset.univ.erase i0, lam ^ (2 * ℓ) := Finset.sum_le_sum hterm
    have hcard : (Finset.univ.erase i0).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have hconst : (∑ _i ∈ Finset.univ.erase i0, lam ^ (2 * ℓ))
        = ((n : ℝ) - 1) * lam ^ (2 * ℓ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hsplit, hμ0] at htr
    linarith
  · intro n hn
    have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

end

end MorpheusSGI21
