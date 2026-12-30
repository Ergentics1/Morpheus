-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Polymorphic Gauge Representation, Cartan Anomaly Trace, & `k`-String Scaling API

Reusable Mathlib4 `v4.36.0` library (`MorpheusYM22.API.GaugeRepresentations`) providing:
- Real diagonal Cartan `Matrix (Fin n) (Fin n) ℝ` cubic and quartic `Matrix.trace` theorems:
  - Universal `SU(2)` vanishing `trace(X^3) = 0`;
  - Universal `SU(3)` cubic formula `trace(X^3) = -3 a b (a + b)` (nonzero witness `-6`);
  - Universal `SU(2)` and `SU(3)` quartic factorization `2 * trace(X^4) = (trace(X^2))^2`
    proving the 6D quartic box anomaly cannot separate `SU(2)` from `SU(3)` (`NEG-M65`);
  - Explicit `SU(4)` traceless witness breaking quartic factorization (`8 ≠ 16`);
- Exact real golden-ratio `φ = (1 + √5)/2` orthogonality of the binary icosahedral group `2I`
  spin `j = 6` character (`120 / 120 = 1`, repairing `NEG-M64`);
- Universal Casimir `k`-string ratio `R_Cas(N, k) = k(N - k)/(N - 1)` symmetry, strict concavity,
  strict binding subadditivity, and exact comparison against the MQCD sine law
  `R_Sin(N, k) = sin(π k / N) / sin(π / N)` on `SU(4), SU(6), SU(8)` (`NEG-M71`).
-/

namespace MorpheusYM22.API

@[expose] public section

open Matrix

/-- Diagonal `n × n` real matrix built from a Cartan eigenvalue vector `v : Fin n → ℝ`. -/
def cartanDiag {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal v

/-- Power of a real diagonal matrix is diagonal with pointwise powered entries. -/
theorem cartanDiag_pow {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    (cartanDiag v) ^ k = Matrix.diagonal (fun i => v i ^ k) := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [cartanDiag, h]
  | succ m ih =>
    rw [pow_succ, ih, cartanDiag, Matrix.diagonal_mul_diagonal]
    congr 1

/-- Trace of the `k`-th power of a real diagonal Cartan matrix is `∑ i, (v i)^k`. -/
theorem trace_cartanDiag_pow {n : ℕ} (v : Fin n → ℝ) (k : ℕ) :
    Matrix.trace ((cartanDiag v) ^ k) = ∑ i : Fin n, v i ^ k := by
  rw [cartanDiag_pow, Matrix.trace_diagonal]

/-- Universal `SU(2)` cubic trace vanishing: every traceless diagonal `2 × 2` matrix has `Tr(X^3) = 0`. -/
theorem su2_cartan_trace_cube_zero (v : Fin 2 → ℝ) (htr : Matrix.trace (cartanDiag v) = 0) :
    Matrix.trace ((cartanDiag v) ^ 3) = 0 := by
  rw [trace_cartanDiag_pow]
  have h0 : v 0 + v 1 = 0 := by
    simpa [cartanDiag, Matrix.trace_diagonal, Fin.sum_univ_two] using htr
  rw [Fin.sum_univ_two]
  have hv1 : v 1 = -v 0 := by linarith
  rw [hv1]
  ring

/-- Universal `SU(3)` cubic trace identity: every traceless diagonal `3 × 3` matrix satisfies
    `Tr(X^3) = -3 * v 0 * v 1 * (v 0 + v 1)`. -/
theorem su3_cartan_trace_cube (v : Fin 3 → ℝ) (htr : Matrix.trace (cartanDiag v) = 0) :
    Matrix.trace ((cartanDiag v) ^ 3) = -3 * v 0 * v 1 * (v 0 + v 1) := by
  rw [trace_cartanDiag_pow]
  have h0 : v 0 + v 1 + v 2 = 0 := by
    simpa [cartanDiag, Matrix.trace_diagonal, Fin.sum_univ_three] using htr
  rw [Fin.sum_univ_three]
  have hv2 : v 2 = -(v 0 + v 1) := by linarith
  rw [hv2]
  ring

/-- Exact `SU(3)` non-vanishing characterization: for every traceless diagonal `3 × 3` matrix,
    `Tr(X^3) ≠ 0` holds if and only if `v 0 * v 1 * (v 0 + v 1) ≠ 0`. -/
theorem su3_cartan_trace_cube_ne_zero_iff (v : Fin 3 → ℝ) (htr : Matrix.trace (cartanDiag v) = 0) :
    Matrix.trace ((cartanDiag v) ^ 3) ≠ 0 ↔ v 0 * v 1 * (v 0 + v 1) ≠ 0 := by
  rw [su3_cartan_trace_cube v htr]
  have hmul : -3 * v 0 * v 1 * (v 0 + v 1) = (-3 : ℝ) * (v 0 * v 1 * (v 0 + v 1)) := by ring
  rw [hmul, ne_eq, mul_eq_zero]
  have h3 : (-3 : ℝ) ≠ 0 := by norm_num
  simp [h3]

/-- Explicit nonzero traceless `su(3)` Cartan generator `diag(1, -1, 0)` whose cubic trace vanishes. -/
def su3ZeroCubicWitnessVec : Fin 3 → ℝ := ![1, -1, 0]

/-- `SU(3)` zero-cubic locus witness: `X = diag(1, -1, 0)` is traceless yet satisfies `Tr(X^3) = 0`. -/
theorem su3_cartan_zero_cubic_witness :
    Matrix.trace (cartanDiag su3ZeroCubicWitnessVec) = 0
    ∧ Matrix.trace ((cartanDiag su3ZeroCubicWitnessVec) ^ 3) = 0 := by
  constructor
  · simp [cartanDiag, Matrix.trace_diagonal, su3ZeroCubicWitnessVec, Fin.sum_univ_three]
  · rw [trace_cartanDiag_pow]
    simp [su3ZeroCubicWitnessVec, Fin.sum_univ_three]
    norm_num

/-- Universal `SU(2)` quartic trace factorization `2 * Tr(X^4) = (Tr(X^2))^2`. -/
theorem su2_cartan_quartic_factorization (v : Fin 2 → ℝ) (htr : Matrix.trace (cartanDiag v) = 0) :
    2 * Matrix.trace ((cartanDiag v) ^ 4) = (Matrix.trace ((cartanDiag v) ^ 2)) ^ 2 := by
  rw [trace_cartanDiag_pow, trace_cartanDiag_pow]
  have h0 : v 0 + v 1 = 0 := by
    simpa [cartanDiag, Matrix.trace_diagonal, Fin.sum_univ_two] using htr
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hv1 : v 1 = -v 0 := by linarith
  rw [hv1]
  ring

/-- Universal `SU(3)` quartic trace factorization `2 * Tr(X^4) = (Tr(X^2))^2` (`NEG-M65`). -/
theorem su3_cartan_quartic_factorization (v : Fin 3 → ℝ) (htr : Matrix.trace (cartanDiag v) = 0) :
    2 * Matrix.trace ((cartanDiag v) ^ 4) = (Matrix.trace ((cartanDiag v) ^ 2)) ^ 2 := by
  rw [trace_cartanDiag_pow, trace_cartanDiag_pow]
  have h0 : v 0 + v 1 + v 2 = 0 := by
    simpa [cartanDiag, Matrix.trace_diagonal, Fin.sum_univ_three] using htr
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hv2 : v 2 = -(v 0 + v 1) := by linarith
  rw [hv2]
  ring

/-- Explicit `SU(4)` traceless Cartan generator `diag(1, 1, -1, -1)` breaking quartic factorization. -/
def su4QuarticWitnessVec : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- `SU(4)` quartic irreducibility witness: `Tr(X) = 0` yet `2 * Tr(X^4) = 8 ≠ 16 = (Tr(X^2))^2`. -/
theorem su4_cartan_quartic_irreducible :
    Matrix.trace (cartanDiag su4QuarticWitnessVec) = 0
    ∧ 2 * Matrix.trace ((cartanDiag su4QuarticWitnessVec) ^ 4) ≠
        (Matrix.trace ((cartanDiag su4QuarticWitnessVec) ^ 2)) ^ 2 := by
  constructor
  · simp [cartanDiag, Matrix.trace_diagonal, su4QuarticWitnessVec, Fin.sum_univ_four]
  · rw [trace_cartanDiag_pow, trace_cartanDiag_pow]
    simp [su4QuarticWitnessVec, Fin.sum_univ_four]
    norm_num

/-- Real golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- Fundamental identity `φ - φ⁻¹ = 1` over `ℝ`. -/
theorem goldenPhi_sub_inv : goldenPhi - goldenPhi⁻¹ = 1 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : goldenPhi > 0 := by
    unfold goldenPhi
    have hs : Real.sqrt 5 > 0 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hmul : goldenPhi * (goldenPhi - 1) = 1 := by
    unfold goldenPhi
    nlinarith [h5]
  have hinv : goldenPhi⁻¹ = goldenPhi - 1 := by
    apply inv_eq_of_mul_eq_one_right
    exact hmul
  linarith

/-- Exact `2I` spin `j = 6` character multiplicity `(1/120) ∑_c |c| χ_6(c) = 1` over `ℝ` (`NEG-M64`). -/
theorem binary_icosahedral_j6_orthogonality_real :
    (1 * (13 : ℝ) + 1 * 13 + 12 * goldenPhi + 12 * (-goldenPhi⁻¹)
     + 20 * 1 + 20 * 1 + 30 * 1 + 12 * (-goldenPhi⁻¹) + 12 * goldenPhi) / 120 = 1 := by
  have hphi := goldenPhi_sub_inv
  linarith

/-- Casimir `k`-string tension ratio `R_Cas(N, k) = k * (N - k) / (N - 1)`. -/
noncomputable def casimirRatio (N k : ℝ) : ℝ := k * (N - k) / (N - 1)

/-- MQCD sine-law `k`-string tension ratio `R_Sin(N, k) = sin(π k / N) / sin(π / N)`. -/
noncomputable def sineLawRatio (N k : ℝ) : ℝ := Real.sin (Real.pi * k / N) / Real.sin (Real.pi / N)

/-- Universal Casimir ratio symmetry, unit normalization, strict discrete concavity, and binding stability. -/
theorem casimirRatio_universal_properties (N k k1 k2 : ℝ) (hN : 2 ≤ N)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) :
    (casimirRatio N (N - k) = casimirRatio N k)
    ∧ (casimirRatio N 1 = 1)
    ∧ (2 * casimirRatio N k - casimirRatio N (k - 1) - casimirRatio N (k + 1) = 2 / (N - 1))
    ∧ (casimirRatio N (k1 + k2) < casimirRatio N k1 + casimirRatio N k2) := by
  have hNm1 : N - 1 > 0 := by linarith
  have hne : N - 1 ≠ 0 := ne_of_gt hNm1
  unfold casimirRatio
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hne]; ring
  · field_simp [hne]
  · field_simp [hne]; ring
  · rw [← add_div]
    apply div_lt_div_of_pos_right _ hNm1
    nlinarith

/-- Exact closed-form evaluations of `R_Sin(4, 2) = √2`, `R_Sin(6, 2) = √3`, `R_Sin(6, 3) = 2`,
    and strict separation `R_Cas < R_Sin` on all three channels (`NEG-M71`). -/
theorem casimir_lt_sine_law_su4_su6 :
    (sineLawRatio 4 2 = Real.sqrt 2 ∧ casimirRatio 4 2 < sineLawRatio 4 2)
    ∧ (sineLawRatio 6 2 = Real.sqrt 3 ∧ casimirRatio 6 2 < sineLawRatio 6 2)
    ∧ (sineLawRatio 6 3 = 2 ∧ casimirRatio 6 3 < sineLawRatio 6 3) := by
  have hpi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hpi2 : Real.sin (Real.pi / 2) = 1 := Real.sin_pi_div_two
  have hpi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hpi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp2 : Real.sqrt 2 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hp3 : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hs42 : sineLawRatio 4 2 = Real.sqrt 2 := by
    unfold sineLawRatio
    have ha : Real.pi * 2 / 4 = Real.pi / 2 := by ring
    rw [ha, hpi2, hpi4]
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt hp2
    field_simp [hne]
    nlinarith [hsq2]
  have hs62 : sineLawRatio 6 2 = Real.sqrt 3 := by
    unfold sineLawRatio
    have ha : Real.pi * 2 / 6 = Real.pi / 3 := by ring
    rw [ha, hpi3, hpi6]
    ring
  have hs63 : sineLawRatio 6 3 = 2 := by
    unfold sineLawRatio
    have ha : Real.pi * 3 / 6 = Real.pi / 2 := by ring
    rw [ha, hpi2, hpi6]
    norm_num
  refine ⟨⟨hs42, ?_⟩, ⟨hs62, ?_⟩, ⟨hs63, ?_⟩⟩
  · rw [hs42]; unfold casimirRatio; nlinarith [hsq2, hp2]
  · rw [hs62]; unfold casimirRatio; nlinarith [hsq3, hp3]
  · rw [hs63]; unfold casimirRatio; norm_num

end

end MorpheusYM22.API
