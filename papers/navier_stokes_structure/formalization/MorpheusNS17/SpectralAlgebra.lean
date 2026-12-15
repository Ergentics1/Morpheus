-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Morpheus Paper #17 — Core 3D Euclidean & Leray Definitions (`MorpheusNS17.SpectralAlgebra`)

Shared `Fin 3 → ℝ` and `Matrix (Fin 3) (Fin 3) ℝ` definitions and Euclidean norm /
Cauchy–Schwarz lemmas imported by `MorpheusNS17.DoubleRieszK12`,
`MorpheusNS17.PressureHessianKernel`, and `MorpheusNS17.CurvedNavierSlip`.
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators Matrix

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

/-- Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def eucNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (normSq3 v)

/-- Euclidean inner product on `Fin 3 → ℝ`. -/
noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Squared Frobenius norm on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def frobNormSq3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Orthogonal tangential projector `P(k) = I₃ - ‖k‖⁻² k kᵀ` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def lerayProj (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (normSq3 k)⁻¹ • Matrix.vecMulVec k k

lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  unfold normSq3
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

lemma normSq3_eq_zero_iff (v : Fin 3 → ℝ) : normSq3 v = 0 ↔ v = 0 := by
  unfold normSq3
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    simp [h]

lemma normSq3_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < normSq3 v :=
  lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm (mt (normSq3_eq_zero_iff v).mp hv))

lemma eucNorm_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < eucNorm v :=
  Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hv)

lemma frobNormSq3_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobNormSq3 A := by
  unfold frobNormSq3
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq3_eq_zero_iff (A : Matrix (Fin 3) (Fin 3) ℝ) : frobNormSq3 A = 0 ↔ A = 0 := by
  unfold frobNormSq3
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin 3, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l))).mp h i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (A i l))).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h
    simp [h]

lemma cauchy_schwarz_dot3 (u v : Fin 3 → ℝ) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  unfold dot3 normSq3
  simp only [Fin.sum_univ_three]
  have h :
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
             sq_nonneg (u 0 * v 2 - u 2 * v 0),
             sq_nonneg (u 1 * v 2 - u 2 * v 1)]

lemma abs_dot3_le_eucNorm_mul (u v : Fin 3 → ℝ) :
    |dot3 u v| ≤ eucNorm u * eucNorm v := by
  have hsq : |dot3 u v| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm, eucNorm,
        Real.sq_sqrt (normSq3_nonneg u), Real.sq_sqrt (normSq3_nonneg v)]
    exact cauchy_schwarz_dot3 u v
  have hrhs : 0 ≤ eucNorm u * eucNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (dot3 u v)]

end MorpheusNS17
