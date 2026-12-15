-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import MorpheusNS17.SpectralAlgebra

/-!
# Morpheus Paper #17 — Real Multivariable Calculus on the 3D Double-Riesz Kernel `K₁₂` (`MorpheusNS17.DoubleRieszK12`)

Actual real-analytic partial derivatives (`HasDerivAt` / `deriv`) and Mean Value Theorem
bounds directly on `K₁₂(x, y, z) = 3 x y / (x² + y² + z²)^{5/2}` over `ℝ³ \ {0}`:
13. Exact real gradient `(∂₀ K₁₂, ∂₁ K₁₂, ∂₂ K₁₂)`, exact `‖∇K₁₂‖²`, sharp pointwise ceiling
    `9 / 2`, and exact attainment at `(1, 1, 0)` (Theorem 11.2(2), Eq. 11.3, `NEG-NS2`).
14. Real second-derivative harmonicity `∂₀² K₁₂ + ∂₁² K₁₂ + ∂₂² K₁₂ = 0` on `ℝ³ \ {0}`.
15. Global uniform 3D finite-chord Hörmander ceiling `|K₁₂(r₀ - h) - K₁₂(r₀)| ≤ 21 ‖h‖ / ‖r₀‖⁴`
    for all `0 < ‖h‖ ≤ ‖r₀‖ / 2` proved directly on `K₁₂` via real MVT, plus exact attainment
    at `r₀ = (1, 1, 0) / √2`, `h = r₀ / 2` (Eq. 11.4, `NEG-NS1`).
16. Exact `3 × 3` real second-derivative Hessian matrix `∇² K₁₂`: Schwarz symmetry, zero trace,
    sharp Frobenius ceiling `(3/2) √218 r⁻⁵`, sharp radial ceiling `18 r⁻⁵` via Euler's
    homogeneous identity `pᵀ (∇² K₁₂) p = 12 K₁₂(p)`, and exact `Matrix.mulVec` eigenvectors
    for `(18, -21/2, -15/2)` at `r₀ = (1, 1, 0) / √2` (Eq. 11.5).
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators Matrix

/-- 3D double-Riesz singular-integral kernel `K₁₂(p) = 3 p₀ p₁ / ‖p‖⁵` on `Fin 3 → ℝ`. -/
noncomputable def k12 (p : Fin 3 → ℝ) : ℝ :=
  3 * p 0 * p 1 / (Real.sqrt (normSq3 p)) ^ 5

/-- Coordinate partial derivative `∂₀ f(p)` via canonical Mathlib4 `deriv`. -/
noncomputable def pd0 (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f ![t, p 1, p 2]) (p 0)

/-- Coordinate partial derivative `∂₁ f(p)` via canonical Mathlib4 `deriv`. -/
noncomputable def pd1 (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f ![p 0, t, p 2]) (p 1)

/-- Coordinate partial derivative `∂₂ f(p)` via canonical Mathlib4 `deriv`. -/
noncomputable def pd2 (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f ![p 0, p 1, t]) (p 2)

/-- Actual `3 × 3` real second-partial-derivative Hessian matrix of `f` at `p`. -/
noncomputable def hessMatrix (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![pd0 (pd0 f) p, pd0 (pd1 f) p, pd0 (pd2 f) p;
     pd1 (pd0 f) p, pd1 (pd1 f) p, pd1 (pd2 f) p;
     pd2 (pd0 f) p, pd2 (pd1 f) p, pd2 (pd2 f) p]

private lemma normSq3_vec3 (x y z : ℝ) : normSq3 ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [normSq3, Fin.sum_univ_three]

private lemma vec3_eta (p : Fin 3 → ℝ) : ![p 0, p 1, p 2] = p := by
  funext i
  fin_cases i <;> rfl

private lemma hasDerivAt_div_sqrt_pow {N R : ℝ → ℝ} {t N' R' : ℝ} (n : ℕ)
    (hN : HasDerivAt N N' t) (hR : HasDerivAt R R' t) (hRpos : 0 < R t) :
    HasDerivAt (fun s => N s / (Real.sqrt (R s)) ^ n)
      ((2 * N' * R t - (n : ℝ) * N t * R') / (2 * (Real.sqrt (R t)) ^ (n + 2))) t := by
  have hsqrt : HasDerivAt (fun s => Real.sqrt (R s)) (R' / (2 * Real.sqrt (R t))) t :=
    hR.sqrt (ne_of_gt hRpos)
  have hpow : HasDerivAt (fun s => (Real.sqrt (R s)) ^ n)
      ((n : ℝ) * (Real.sqrt (R t)) ^ (n - 1) * (R' / (2 * Real.sqrt (R t)))) t :=
    hsqrt.fun_pow n
  have hsq_pos : 0 < Real.sqrt (R t) := Real.sqrt_pos.mpr hRpos
  have hsq_ne : Real.sqrt (R t) ≠ 0 := ne_of_gt hsq_pos
  have hden_ne : (Real.sqrt (R t)) ^ n ≠ 0 := pow_ne_zero n hsq_ne
  have hdiv := hN.fun_div hpow hden_ne
  convert hdiv using 1
  set s : ℝ := Real.sqrt (R t)
  have hs2 : s ^ 2 = R t := Real.sq_sqrt (le_of_lt hRpos)
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_zero, mul_one, hs2]
    field_simp [ne_of_gt hRpos]
    ring
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : s ^ (m + 1 + 2) = s ^ m * s ^ 3 := by ring
    have h2 : s ^ (m + 1) = s ^ m * s := pow_succ s m
    have hm_ne : s ^ m ≠ 0 := pow_ne_zero m hsq_ne
    rw [← hs2, h1, h2]
    field_simp [hsq_ne, hm_ne]

private lemma hasDerivAt_normSq3_x (x y z : ℝ) :
    HasDerivAt (fun t => normSq3 ![t, y, z]) (2 * x) x := by
  simp_rw [normSq3_vec3]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have h2 := (h1.add_const (y ^ 2)).add_const (z ^ 2)
  simpa using h2

private lemma hasDerivAt_normSq3_y (x y z : ℝ) :
    HasDerivAt (fun t => normSq3 ![x, t, z]) (2 * y) y := by
  simp_rw [normSq3_vec3]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y ^ (2 - 1)) y := hasDerivAt_pow 2 y
  have h2 := (h1.const_add (x ^ 2)).add_const (z ^ 2)
  simpa using h2

private lemma hasDerivAt_normSq3_z (x y z : ℝ) :
    HasDerivAt (fun t => normSq3 ![x, y, t]) (2 * z) z := by
  simp_rw [normSq3_vec3]
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
  have h2 := h1.const_add (x ^ 2 + y ^ 2)
  simpa [add_assoc] using h2

private lemma k12_pd0_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd0 k12 p = 3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by
    rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hN : HasDerivAt (fun t : ℝ => 3 * t * p 1) (3 * p 1) (p 0) := by
    have := ((hasDerivAt_id (p 0)).const_mul (3 : ℝ)).mul_const (p 1)
    simpa using this
  have hR := hasDerivAt_normSq3_x (p 0) (p 1) (p 2)
  have hd := hasDerivAt_div_sqrt_pow 5 hN hR hRpos
  have heq : (fun t => k12 ![t, p 1, p 2]) = fun t => 3 * t * p 1 / (Real.sqrt (normSq3 ![t, p 1, p 2])) ^ 5 := by
    funext t; simp [k12]
  change deriv (fun t => k12 ![t, p 1, p 2]) (p 0) = _
  rw [heq, hd.deriv, vec3_eta]
  ring

private lemma k12_pd1_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd1 k12 p = 3 * p 0 * (normSq3 p - 5 * (p 1) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by
    rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hN : HasDerivAt (fun t : ℝ => 3 * p 0 * t) (3 * p 0) (p 1) := by
    have := (hasDerivAt_id (p 1)).const_mul (3 * p 0)
    simpa using this
  have hR := hasDerivAt_normSq3_y (p 0) (p 1) (p 2)
  have hd := hasDerivAt_div_sqrt_pow 5 hN hR hRpos
  have heq : (fun t => k12 ![p 0, t, p 2]) = fun t => 3 * p 0 * t / (Real.sqrt (normSq3 ![p 0, t, p 2])) ^ 5 := by
    funext t; simp [k12]
  change deriv (fun t => k12 ![p 0, t, p 2]) (p 1) = _
  rw [heq, hd.deriv, vec3_eta]
  ring

private lemma k12_pd2_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd2 k12 p = -15 * p 0 * p 1 * p 2 / (Real.sqrt (normSq3 p)) ^ 7 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by
    rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hN : HasDerivAt (fun _ : ℝ => 3 * p 0 * p 1) 0 (p 2) := hasDerivAt_const (p 2) _
  have hR := hasDerivAt_normSq3_z (p 0) (p 1) (p 2)
  have hd := hasDerivAt_div_sqrt_pow 5 hN hR hRpos
  have heq : (fun t => k12 ![p 0, p 1, t]) = fun t => 3 * p 0 * p 1 / (Real.sqrt (normSq3 ![p 0, p 1, t])) ^ 5 := by
    funext t; simp [k12]
  change deriv (fun t => k12 ![p 0, p 1, t]) (p 2) = _
  rw [heq, hd.deriv, vec3_eta]
  ring

/-- 13. Real multivariable `deriv` gradient of `K₁₂`, exact squared norm, sharp pointwise
ceiling `9 / 2`, and exact attainment at `(1, 1, 0)` (Theorem 11.2(2), Eq. 11.3, `NEG-NS2`). -/
theorem k12_analytic_gradient_and_sharp_nine_halves (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    (pd0 k12 p = 3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 ∧
     pd1 k12 p = 3 * p 0 * (normSq3 p - 5 * (p 1) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 ∧
     pd2 k12 p = -15 * p 0 * p 1 * p 2 / (Real.sqrt (normSq3 p)) ^ 7) ∧
    ((pd0 k12 p) ^ 2 + (pd1 k12 p) ^ 2 + (pd2 k12 p) ^ 2 =
      9 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) / (normSq3 p) ^ 6) ∧
    ((pd0 k12 p) ^ 2 + (pd1 k12 p) ^ 2 + (pd2 k12 p) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 / (normSq3 p) ^ 4) ∧
    (let q : Fin 3 → ℝ := ![1, 1, 0]
     (pd0 k12 q) ^ 2 + (pd1 k12 q) ^ 2 + (pd2 k12 q) ^ 2 = (9 / 2 : ℝ) ^ 2 / (normSq3 q) ^ 4) := by
  have h0 := k12_pd0_eq hp
  have h1 := k12_pd1_eq hp
  have h2 := k12_pd2_eq hp
  have hr2_pos : 0 < normSq3 p := normSq3_pos_of_ne_zero hp
  have hr_pos : 0 < Real.sqrt (normSq3 p) := Real.sqrt_pos.mpr hr2_pos
  have hsq2 : (Real.sqrt (normSq3 p)) ^ 2 = normSq3 p := Real.sq_sqrt (le_of_lt hr2_pos)
  have hpow14 : (Real.sqrt (normSq3 p)) ^ 14 = (normSq3 p) ^ 7 := by
    have : (Real.sqrt (normSq3 p)) ^ 14 = ((Real.sqrt (normSq3 p)) ^ 2) ^ 7 := by ring
    rw [this, hsq2]
  have hr2_def : normSq3 p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    simp [normSq3, Fin.sum_univ_three]
  have hgrad_sq : (pd0 k12 p) ^ 2 + (pd1 k12 p) ^ 2 + (pd2 k12 p) ^ 2 =
      9 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) / (normSq3 p) ^ 6 := by
    rw [h0, h1, h2]
    have hden_ne : (Real.sqrt (normSq3 p)) ^ 7 ≠ 0 := pow_ne_zero 7 (ne_of_gt hr_pos)
    have hr2_ne : normSq3 p ≠ 0 := ne_of_gt hr2_pos
    field_simp [hden_ne, hr2_ne]
    rw [hpow14, hr2_def]
    ring
  have hbound : (pd0 k12 p) ^ 2 + (pd1 k12 p) ^ 2 + (pd2 k12 p) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 / (normSq3 p) ^ 4 := by
    rw [hgrad_sq]
    have hden6 : 0 < (normSq3 p) ^ 6 := pow_pos hr2_pos 6
    have hden4 : 0 < (normSq3 p) ^ 4 := pow_pos hr2_pos 4
    rw [div_le_div_iff₀ hden6 hden4]
    have hsos :
        81 * (normSq3 p) ^ 2 - 36 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) =
        126 * ((p 0) ^ 2 + (p 1) ^ 2) * (p 2) ^ 2 + 81 * (p 2) ^ 4 + 45 * ((p 0) ^ 2 - (p 1) ^ 2) ^ 2 := by
      rw [hr2_def]; ring
    have hnn : 0 ≤ 81 * (normSq3 p) ^ 2 - 36 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) := by
      rw [hsos]; positivity
    have hle : 9 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) ≤
        (9 / 2 : ℝ) ^ 2 * (normSq3 p) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hden4)
    calc 9 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) * (normSq3 p) ^ 4
        ≤ (9 / 2 : ℝ) ^ 2 * (normSq3 p) ^ 2 * (normSq3 p) ^ 4 := this
      _ = (9 / 2 : ℝ) ^ 2 * (normSq3 p) ^ 6 := by ring
  refine ⟨⟨h0, h1, h2⟩, hgrad_sq, hbound, ?_⟩
  dsimp only
  have hq : (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have hq0 := k12_pd0_eq hq
  have hq1 := k12_pd1_eq hq
  have hq2 := k12_pd2_eq hq
  have hqn : normSq3 (![1, 1, 0] : Fin 3 → ℝ) = 2 := by simp [normSq3, Fin.sum_univ_three]; norm_num
  have hq14 : (Real.sqrt 2) ^ 14 = 128 := by
    have : (Real.sqrt 2) ^ 14 = ((Real.sqrt 2) ^ 2) ^ 7 := by ring
    rw [this, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hq0, hq1, hq2, hqn]
  have hsq2_ne : (Real.sqrt 2) ^ 7 ≠ 0 := pow_ne_zero 7 (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hsq2_ne]
  rw [hq14]
  norm_num

private lemma eventually_slice0_ne_zero {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in nhds (p 0), (![t, p 1, p 2] : Fin 3 → ℝ) ≠ 0 := by
  have hcont : ContinuousAt (fun t : ℝ => normSq3 ![t, p 1, p 2]) (p 0) :=
    (hasDerivAt_normSq3_x (p 0) (p 1) (p 2)).continuousAt
  have hpos : 0 < normSq3 ![p 0, p 1, p 2] := by
    rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev := hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with t ht h0
  rw [h0] at ht
  simp [normSq3] at ht

private lemma eventually_slice1_ne_zero {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in nhds (p 1), (![p 0, t, p 2] : Fin 3 → ℝ) ≠ 0 := by
  have hcont : ContinuousAt (fun t : ℝ => normSq3 ![p 0, t, p 2]) (p 1) :=
    (hasDerivAt_normSq3_y (p 0) (p 1) (p 2)).continuousAt
  have hpos : 0 < normSq3 ![p 0, p 1, p 2] := by
    rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev := hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with t ht h0
  rw [h0] at ht
  simp [normSq3] at ht

private lemma eventually_slice2_ne_zero {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in nhds (p 2), (![p 0, p 1, t] : Fin 3 → ℝ) ≠ 0 := by
  have hcont : ContinuousAt (fun t : ℝ => normSq3 ![p 0, p 1, t]) (p 2) :=
    (hasDerivAt_normSq3_z (p 0) (p 1) (p 2)).continuousAt
  have hpos : 0 < normSq3 ![p 0, p 1, p 2] := by
    rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev := hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with t ht h0
  rw [h0] at ht
  simp [normSq3] at ht

private lemma k12_h00_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd0 (pd0 k12) p = 3 * p 0 * p 1 * (-15 * normSq3 p + 35 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd0 k12 ![t, p 1, p 2]) =ᶠ[nhds (p 0)]
      (fun t => 3 * p 1 * (normSq3 ![t, p 1, p 2] - 5 * t ^ 2) / (Real.sqrt (normSq3 ![t, p 1, p 2])) ^ 7) := by
    filter_upwards [eventually_slice0_ne_zero hp] with t ht
    simpa using k12_pd0_eq ht
  have hN : HasDerivAt (fun t => 3 * p 1 * (normSq3 ![t, p 1, p 2] - 5 * t ^ 2))
      (3 * p 1 * (2 * p 0 - 5 * (2 * p 0))) (p 0) := by
    have hsq : HasDerivAt (fun t : ℝ => 5 * t ^ 2) (5 * (2 * p 0 ^ (2 - 1))) (p 0) :=
      (hasDerivAt_pow 2 (p 0)).const_mul 5
    have hsub := (hasDerivAt_normSq3_x (p 0) (p 1) (p 2)).fun_sub hsq
    simpa using hsub.const_mul (3 * p 1)
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_x (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd0 k12 ![t, p 1, p 2]) (p 0) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h11_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd1 (pd1 k12) p = 3 * p 0 * p 1 * (-15 * normSq3 p + 35 * (p 1) ^ 2) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd1 k12 ![p 0, t, p 2]) =ᶠ[nhds (p 1)]
      (fun t => 3 * p 0 * (normSq3 ![p 0, t, p 2] - 5 * t ^ 2) / (Real.sqrt (normSq3 ![p 0, t, p 2])) ^ 7) := by
    filter_upwards [eventually_slice1_ne_zero hp] with t ht
    simpa using k12_pd1_eq ht
  have hN : HasDerivAt (fun t => 3 * p 0 * (normSq3 ![p 0, t, p 2] - 5 * t ^ 2))
      (3 * p 0 * (2 * p 1 - 5 * (2 * p 1))) (p 1) := by
    have hsq : HasDerivAt (fun t : ℝ => 5 * t ^ 2) (5 * (2 * p 1 ^ (2 - 1))) (p 1) :=
      (hasDerivAt_pow 2 (p 1)).const_mul 5
    have hsub := (hasDerivAt_normSq3_y (p 0) (p 1) (p 2)).fun_sub hsq
    simpa using hsub.const_mul (3 * p 0)
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_y (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd1 k12 ![p 0, t, p 2]) (p 1) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h22_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd2 (pd2 k12) p = 3 * p 0 * p 1 * (-5 * normSq3 p + 35 * (p 2) ^ 2) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd2 k12 ![p 0, p 1, t]) =ᶠ[nhds (p 2)]
      (fun t => -15 * p 0 * p 1 * t / (Real.sqrt (normSq3 ![p 0, p 1, t])) ^ 7) := by
    filter_upwards [eventually_slice2_ne_zero hp] with t ht
    simpa using k12_pd2_eq ht
  have hN : HasDerivAt (fun t : ℝ => -15 * p 0 * p 1 * t) (-15 * p 0 * p 1) (p 2) := by
    simpa using (hasDerivAt_id (p 2)).const_mul (-15 * p 0 * p 1)
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_z (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd2 k12 ![p 0, p 1, t]) (p 2) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h01_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd0 (pd1 k12) p =
      3 * ((normSq3 p) ^ 2 - 5 * ((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 35 * (p 0) ^ 2 * (p 1) ^ 2) /
        (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd1 k12 ![t, p 1, p 2]) =ᶠ[nhds (p 0)]
      (fun t => 3 * t * (normSq3 ![t, p 1, p 2] - 5 * (p 1) ^ 2) / (Real.sqrt (normSq3 ![t, p 1, p 2])) ^ 7) := by
    filter_upwards [eventually_slice0_ne_zero hp] with t ht
    simpa using k12_pd1_eq ht
  have hN : HasDerivAt (fun t : ℝ => 3 * t * (normSq3 ![t, p 1, p 2] - 5 * (p 1) ^ 2))
      (3 * (normSq3 ![p 0, p 1, p 2] - 5 * (p 1) ^ 2) + 3 * p 0 * (2 * p 0)) (p 0) := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 (p 0) := by
      simpa using (hasDerivAt_id (p 0)).const_mul (3 : ℝ)
    have h2 := (hasDerivAt_normSq3_x (p 0) (p 1) (p 2)).sub_const (5 * (p 1) ^ 2)
    simpa using h1.fun_mul h2
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_x (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd1 k12 ![t, p 1, p 2]) (p 0) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h10_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd1 (pd0 k12) p =
      3 * ((normSq3 p) ^ 2 - 5 * ((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 35 * (p 0) ^ 2 * (p 1) ^ 2) /
        (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd0 k12 ![p 0, t, p 2]) =ᶠ[nhds (p 1)]
      (fun t => 3 * t * (normSq3 ![p 0, t, p 2] - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 ![p 0, t, p 2])) ^ 7) := by
    filter_upwards [eventually_slice1_ne_zero hp] with t ht
    simpa using k12_pd0_eq ht
  have hN : HasDerivAt (fun t : ℝ => 3 * t * (normSq3 ![p 0, t, p 2] - 5 * (p 0) ^ 2))
      (3 * (normSq3 ![p 0, p 1, p 2] - 5 * (p 0) ^ 2) + 3 * p 1 * (2 * p 1)) (p 1) := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 (p 1) := by
      simpa using (hasDerivAt_id (p 1)).const_mul (3 : ℝ)
    have h2 := (hasDerivAt_normSq3_y (p 0) (p 1) (p 2)).sub_const (5 * (p 0) ^ 2)
    simpa using h1.fun_mul h2
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_y (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd0 k12 ![p 0, t, p 2]) (p 1) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h02_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd0 (pd2 k12) p = 15 * p 1 * p 2 * (7 * (p 0) ^ 2 - normSq3 p) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd2 k12 ![t, p 1, p 2]) =ᶠ[nhds (p 0)]
      (fun t => -15 * t * p 1 * p 2 / (Real.sqrt (normSq3 ![t, p 1, p 2])) ^ 7) := by
    filter_upwards [eventually_slice0_ne_zero hp] with t ht
    simpa using k12_pd2_eq ht
  have hN : HasDerivAt (fun t : ℝ => -15 * t * p 1 * p 2) (-15 * p 1 * p 2) (p 0) := by
    have := (((hasDerivAt_id (p 0)).const_mul (-15 : ℝ)).mul_const (p 1)).mul_const (p 2)
    simpa using this
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_x (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd2 k12 ![t, p 1, p 2]) (p 0) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h20_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd2 (pd0 k12) p = 15 * p 1 * p 2 * (7 * (p 0) ^ 2 - normSq3 p) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd0 k12 ![p 0, p 1, t]) =ᶠ[nhds (p 2)]
      (fun t => 3 * p 1 * (normSq3 ![p 0, p 1, t] - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 ![p 0, p 1, t])) ^ 7) := by
    filter_upwards [eventually_slice2_ne_zero hp] with t ht
    simpa using k12_pd0_eq ht
  have hN : HasDerivAt (fun t : ℝ => 3 * p 1 * (normSq3 ![p 0, p 1, t] - 5 * (p 0) ^ 2))
      (3 * p 1 * (2 * p 2)) (p 2) := by
    have h2 := (hasDerivAt_normSq3_z (p 0) (p 1) (p 2)).sub_const (5 * (p 0) ^ 2)
    simpa using h2.const_mul (3 * p 1)
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_z (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd0 k12 ![p 0, p 1, t]) (p 2) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h12_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd1 (pd2 k12) p = 15 * p 0 * p 2 * (7 * (p 1) ^ 2 - normSq3 p) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd2 k12 ![p 0, t, p 2]) =ᶠ[nhds (p 1)]
      (fun t => -15 * p 0 * t * p 2 / (Real.sqrt (normSq3 ![p 0, t, p 2])) ^ 7) := by
    filter_upwards [eventually_slice1_ne_zero hp] with t ht
    simpa using k12_pd2_eq ht
  have hN : HasDerivAt (fun t : ℝ => -15 * p 0 * t * p 2) (-15 * p 0 * p 2) (p 1) := by
    have := ((hasDerivAt_id (p 1)).const_mul (-15 * p 0)).mul_const (p 2)
    simpa using this
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_y (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd2 k12 ![p 0, t, p 2]) (p 1) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

private lemma k12_h21_eq {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pd2 (pd1 k12) p = 15 * p 0 * p 2 * (7 * (p 1) ^ 2 - normSq3 p) / (Real.sqrt (normSq3 p)) ^ 9 := by
  have hRpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta]; exact normSq3_pos_of_ne_zero hp
  have hev : (fun t => pd1 k12 ![p 0, p 1, t]) =ᶠ[nhds (p 2)]
      (fun t => 3 * p 0 * (normSq3 ![p 0, p 1, t] - 5 * (p 1) ^ 2) / (Real.sqrt (normSq3 ![p 0, p 1, t])) ^ 7) := by
    filter_upwards [eventually_slice2_ne_zero hp] with t ht
    simpa using k12_pd1_eq ht
  have hN : HasDerivAt (fun t : ℝ => 3 * p 0 * (normSq3 ![p 0, p 1, t] - 5 * (p 1) ^ 2))
      (3 * p 0 * (2 * p 2)) (p 2) := by
    have h2 := (hasDerivAt_normSq3_z (p 0) (p 1) (p 2)).sub_const (5 * (p 1) ^ 2)
    simpa using h2.const_mul (3 * p 0)
  have hd := hasDerivAt_div_sqrt_pow 7 hN (hasDerivAt_normSq3_z (p 0) (p 1) (p 2)) hRpos
  change deriv (fun t => pd1 k12 ![p 0, p 1, t]) (p 2) = _
  rw [hev.deriv_eq, hd.deriv, vec3_eta]
  ring

/-- 14. Actual real second-derivative harmonicity `Δ K₁₂ = 0` on `ℝ³ \ {0}` (Theorem 11.2(2)). -/
theorem k12_analytic_harmonic (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    pd0 (pd0 k12) p + pd1 (pd1 k12) p + pd2 (pd2 k12) p = 0 := by
  rw [k12_h00_eq hp, k12_h11_eq hp, k12_h22_eq hp]
  have hr2_def : normSq3 p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    simp [normSq3, Fin.sum_univ_three]
  rw [← add_div, ← add_div]
  have hnum : 3 * p 0 * p 1 * (-15 * normSq3 p + 35 * (p 0) ^ 2) +
      3 * p 0 * p 1 * (-15 * normSq3 p + 35 * (p 1) ^ 2) +
      3 * p 0 * p 1 * (-5 * normSq3 p + 35 * (p 2) ^ 2) = 0 := by
    rw [hr2_def]; ring
  rw [hnum, zero_div]

private lemma reverse_triangle_eucNorm (r₀ h : Fin 3 → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    eucNorm r₀ - t * eucNorm h ≤ eucNorm (r₀ - t • h) := by
  by_cases hneg : eucNorm r₀ - t * eucNorm h ≤ 0
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · push Not at hneg
    have hrhs_nn : 0 ≤ eucNorm (r₀ - t • h) := Real.sqrt_nonneg _
    have hsq_le : (eucNorm r₀ - t * eucNorm h) ^ 2 ≤ (eucNorm (r₀ - t • h)) ^ 2 := by
      have hrh2 : (eucNorm (r₀ - t • h)) ^ 2 = normSq3 (r₀ - t • h) :=
        Real.sq_sqrt (normSq3_nonneg (r₀ - t • h))
      have hr2 : (eucNorm r₀) ^ 2 = normSq3 r₀ := Real.sq_sqrt (normSq3_nonneg r₀)
      have hh2 : (eucNorm h) ^ 2 = normSq3 h := Real.sq_sqrt (normSq3_nonneg h)
      have hcs := abs_dot3_le_eucNorm_mul r₀ h
      have hdot_le : dot3 r₀ h ≤ eucNorm r₀ * eucNorm h := le_trans (le_abs_self _) hcs
      have hexp : normSq3 (r₀ - t • h) = normSq3 r₀ - 2 * t * dot3 r₀ h + t ^ 2 * normSq3 h := by
        unfold normSq3 dot3
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
        ring
      rw [hrh2, hexp, ← hr2, ← hh2]
      nlinarith
    nlinarith

/-- 15. Sharp global uniform 3D Hörmander finite-chord ceiling `C_H = 21` proved directly on
`K₁₂(r₀ - h) - K₁₂(r₀)` via real-calculus MVT along `t ↦ r₀ - t • h`, with exact attainment
at `r₀ = (1, 1, 0) / √2`, `h = r₀ / 2` (Theorem 11.2(2), Eq. 11.4, `NEG-NS1`). -/
theorem k12_sharp_global_finite_chord_21 (r₀ h : Fin 3 → ℝ)
    (hr₀ : r₀ ≠ 0) (hh : eucNorm h ≤ eucNorm r₀ / 2) :
    |k12 (r₀ - h) - k12 r₀| ≤ 21 * eucNorm h / (eucNorm r₀) ^ 4 ∧
    (let r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
     let h_star : Fin 3 → ℝ := (1 / 2 : ℝ) • r_star
     eucNorm r_star = 1 ∧ eucNorm h_star = 1 / 2 ∧
     |k12 (r_star - h_star) - k12 r_star| = 21 * eucNorm h_star / (eucNorm r_star) ^ 4) := by
  constructor
  · set r : ℝ := eucNorm r₀
    set δ : ℝ := eucNorm h
    have hr_pos : 0 < r := eucNorm_pos_of_ne_zero hr₀
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    let γ : ℝ → Fin 3 → ℝ := fun t => r₀ - t • h
    let g : ℝ → ℝ := fun t => k12 (γ t)
    let Φ : ℝ → ℝ := fun t => (3 / 2 : ℝ) * (r - t * δ)⁻¹ ^ 3
    have hγ_lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, r - t * δ ≤ eucNorm (γ t) := fun t ht =>
      reverse_triangle_eucNorm r₀ h t ht.1
    have hlin_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r - t * δ := fun t ht => by
      nlinarith [ht.1, ht.2]
    have hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht hzero => by
      have hpos := lt_of_lt_of_le (hlin_pos t ht) (hγ_lower t ht)
      rw [hzero] at hpos
      simp [eucNorm, normSq3] at hpos
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (-dot3 ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)] h) t := by
      intro t ht
      have hRpos : 0 < normSq3 (γ t) := normSq3_pos_of_ne_zero (hγ_ne t ht)
      have hN : HasDerivAt (fun s : ℝ => 3 * (γ s 0) * (γ s 1))
          (3 * (-h 0) * (γ t 1) + 3 * (γ t 0) * (-h 1)) t := by
        have hx : HasDerivAt (fun s : ℝ => r₀ 0 - s * h 0) (-h 0) t := by
          have := (hasDerivAt_const t (r₀ 0)).fun_sub ((hasDerivAt_id t).mul_const (h 0))
          simpa using this
        have hy : HasDerivAt (fun s : ℝ => r₀ 1 - s * h 1) (-h 1) t := by
          have := (hasDerivAt_const t (r₀ 1)).fun_sub ((hasDerivAt_id t).mul_const (h 1))
          simpa using this
        simpa [γ] using (hx.const_mul (3 : ℝ)).fun_mul hy
      have hR : HasDerivAt (fun s : ℝ => normSq3 (γ s)) (-2 * dot3 (γ t) h) t := by
        have hc : ∀ i : Fin 3, HasDerivAt (fun s : ℝ => (r₀ i - s * h i) ^ 2)
            (-2 * (γ t i * h i)) t := fun i => by
          have hi : HasDerivAt (fun s : ℝ => r₀ i - s * h i) (-h i) t := by
            have := (hasDerivAt_const t (r₀ i)).fun_sub ((hasDerivAt_id t).mul_const (h i))
            simpa using this
          simpa [γ, pow_one, mul_comm, mul_left_comm, mul_assoc] using hi.fun_pow 2
        have hsum : HasDerivAt (fun s : ℝ => (r₀ 0 - s * h 0) ^ 2 + (r₀ 1 - s * h 1) ^ 2 + (r₀ 2 - s * h 2) ^ 2)
            (-2 * (γ t 0 * h 0) + -2 * (γ t 1 * h 1) + -2 * (γ t 2 * h 2)) t :=
          ((hc 0).fun_add (hc 1)).fun_add (hc 2)
        have hfn : (fun s : ℝ => normSq3 (γ s)) =
            fun s => (r₀ 0 - s * h 0) ^ 2 + (r₀ 1 - s * h 1) ^ 2 + (r₀ 2 - s * h 2) ^ 2 := by
          funext s; simp [normSq3, γ, Fin.sum_univ_three]
        rw [hfn]
        convert hsum using 1
        simp [dot3, Fin.sum_univ_three]; ring
      have hd := hasDerivAt_div_sqrt_pow 5 hN hR hRpos
      have h0 := k12_pd0_eq (hγ_ne t ht)
      have h1 := k12_pd1_eq (hγ_ne t ht)
      have h2 := k12_pd2_eq (hγ_ne t ht)
      have hgeq : g = fun s => 3 * (γ s 0) * (γ s 1) / (Real.sqrt (normSq3 (γ s))) ^ 5 := rfl
      rw [hgeq]
      convert hd using 1
      rw [h0, h1, h2]
      unfold dot3
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt Φ ((9 / 2 : ℝ) * δ / (r - t * δ) ^ 4) t := by
      intro t ht
      have hpos := hlin_pos t ht
      have hne := ne_of_gt hpos
      have hlin : HasDerivAt (fun s : ℝ => r - s * δ) (-δ) t := by
        have := (hasDerivAt_const t r).fun_sub ((hasDerivAt_id t).mul_const δ)
        simpa using this
      have hinv : HasDerivAt (fun s : ℝ => (r - s * δ)⁻¹) (-(-δ) / (r - t * δ) ^ 2) t :=
        hlin.fun_inv hne
      have hpow : HasDerivAt (fun s : ℝ => (r - s * δ)⁻¹ ^ 3)
          (3 * (r - t * δ)⁻¹ ^ (3 - 1) * (-(-δ) / (r - t * δ) ^ 2)) t := hinv.fun_pow 3
      have hΦeq : Φ = fun s => (3 / 2 : ℝ) * (r - s * δ)⁻¹ ^ 3 := rfl
      rw [hΦeq]
      convert hpow.const_mul (3 / 2 : ℝ) using 1
      set w : ℝ := r - t * δ
      have hw : w ≠ 0 := hne
      simp only [Nat.reduceSub, neg_neg, inv_pow]
      field_simp [hw]
      ring
    have hderiv_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(-dot3 ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)] h)| ≤
          (9 / 2 : ℝ) * δ / (r - t * δ) ^ 4 := by
      intro t ht
      rw [abs_neg]
      have hcs := abs_dot3_le_eucNorm_mul ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)] h
      have hgrad := (k12_analytic_gradient_and_sharp_nine_halves (γ t) (hγ_ne t ht)).2.2.1
      have hgn : eucNorm ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)] ≤
          (9 / 2 : ℝ) / (eucNorm (γ t)) ^ 4 := by
        have hpos_rhs : 0 ≤ (9 / 2 : ℝ) / (eucNorm (γ t)) ^ 4 := by positivity
        have hsq_le : (eucNorm ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)]) ^ 2 ≤
            ((9 / 2 : ℝ) / (eucNorm (γ t)) ^ 4) ^ 2 := by
          rw [eucNorm, Real.sq_sqrt (normSq3_nonneg _), div_pow]
          have hpow8 : ((eucNorm (γ t)) ^ 4) ^ 2 = (normSq3 (γ t)) ^ 4 := by
            rw [eucNorm, show (Real.sqrt (normSq3 (γ t)) ^ 4) ^ 2 = ((Real.sqrt (normSq3 (γ t))) ^ 2) ^ 4 by ring,
              Real.sq_sqrt (normSq3_nonneg _)]
          rw [hpow8]
          simpa [normSq3, Fin.sum_univ_three] using hgrad
        nlinarith [Real.sqrt_nonneg (normSq3 ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)])]
      have hrad : (9 / 2 : ℝ) / (eucNorm (γ t)) ^ 4 ≤ (9 / 2 : ℝ) / (r - t * δ) ^ 4 := by
        have hlow := hγ_lower t ht
        have hp1 := hlin_pos t ht
        have hpow_le : (r - t * δ) ^ 4 ≤ (eucNorm (γ t)) ^ 4 :=
          pow_le_pow_left₀ (le_of_lt hp1) hlow 4
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hp1 4) hpow_le
      calc |dot3 ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)] h|
          ≤ eucNorm ![pd0 k12 (γ t), pd1 k12 (γ t), pd2 k12 (γ t)] * δ := hcs
        _ ≤ ((9 / 2 : ℝ) / (r - t * δ) ^ 4) * δ :=
          mul_le_mul_of_nonneg_right (le_trans hgn hrad) hδ_nn
        _ = (9 / 2 : ℝ) * δ / (r - t * δ) ^ 4 := by ring
    have hupper : g 1 - g 0 ≤ Φ 1 - Φ 0 := by
      have hmono : MonotoneOn (fun t => Φ t - g t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
        · exact fun t ht => ((hΦ_deriv t ht).fun_sub (hg_deriv t ht)).continuousAt.continuousWithinAt
        · exact fun t ht => ((hΦ_deriv t (interior_subset ht)).fun_sub (hg_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [((hΦ_deriv t ht').fun_sub (hg_deriv t ht')).deriv]
          have hb := (abs_le.mp (hderiv_bound t ht')).2
          linarith
      have hle := hmono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩ (by norm_num)
      linarith
    have hlower : -(Φ 1 - Φ 0) ≤ g 1 - g 0 := by
      have hmono : MonotoneOn (fun t => Φ t + g t) (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
        · exact fun t ht => ((hΦ_deriv t ht).fun_add (hg_deriv t ht)).continuousAt.continuousWithinAt
        · exact fun t ht => ((hΦ_deriv t (interior_subset ht)).fun_add (hg_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [((hΦ_deriv t ht').fun_add (hg_deriv t ht')).deriv]
          have hb := (abs_le.mp (hderiv_bound t ht')).1
          linarith
      have hle := hmono ⟨le_refl 0, by norm_num⟩ ⟨by norm_num, le_refl 1⟩ (by norm_num)
      linarith
    have habs : |g 1 - g 0| ≤ Φ 1 - Φ 0 := abs_le.mpr ⟨hlower, hupper⟩
    have hg1 : g 1 = k12 (r₀ - h) := by simp [g, γ]
    have hg0 : g 0 = k12 r₀ := by simp [g, γ]
    rw [← hg1, ← hg0]
    refine le_trans habs ?_
    have hrd_pos : 0 < r - δ := by linarith
    have hΦ_diff : Φ 1 - Φ 0 = 3 * δ * (3 * r ^ 2 - 3 * r * δ + δ ^ 2) / (2 * r ^ 3 * (r - δ) ^ 3) := by
      simp only [Φ, one_mul, zero_mul, sub_zero]
      field_simp [ne_of_gt hr_pos, ne_of_gt hrd_pos]
      ring
    rw [hΦ_diff]
    have hden1 : 0 < 2 * r ^ 3 * (r - δ) ^ 3 := by positivity
    have hden2 : 0 < r ^ 4 := pow_pos hr_pos 4
    rw [div_le_div_iff₀ hden1 hden2]
    set u : ℝ := r - 2 * δ
    have hu_nn : 0 ≤ u := by linarith
    have hcert :
        42 * (r - δ) ^ 3 - 3 * r * (3 * r ^ 2 - 3 * r * δ + δ ^ 2) =
        3 * u * (11 * u ^ 2 + 27 * u * δ + 17 * δ ^ 2) := by
      simp only [u]; ring
    have hcert_nn : 0 ≤ 42 * (r - δ) ^ 3 - 3 * r * (3 * r ^ 2 - 3 * r * δ + δ ^ 2) := by
      rw [hcert]; positivity
    have hmul : 3 * δ * (3 * r ^ 2 - 3 * r * δ + δ ^ 2) * r ^ 4 ≤
        21 * δ * (2 * r ^ 3 * (r - δ) ^ 3) := by
      have hfac : 21 * δ * (2 * r ^ 3 * (r - δ) ^ 3) - 3 * δ * (3 * r ^ 2 - 3 * r * δ + δ ^ 2) * r ^ 4 =
          δ * r ^ 3 * (42 * (r - δ) ^ 3 - 3 * r * (3 * r ^ 2 - 3 * r * δ + δ ^ 2)) := by ring
      have : 0 ≤ δ * r ^ 3 * (42 * (r - δ) ^ 3 - 3 * r * (3 * r ^ 2 - 3 * r * δ + δ ^ 2)) :=
        mul_nonneg (mul_nonneg hδ_nn (pow_nonneg (le_of_lt hr_pos) 3)) hcert_nn
      linarith
    exact hmul
  · dsimp only
    set r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    set h_star : Fin 3 → ℝ := (1 / 2 : ℝ) • r_star
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hr_sq : normSq3 r_star = 1 := by
      simp [normSq3, r_star, Fin.sum_univ_three]
      norm_num
    have hr_euc : eucNorm r_star = 1 := by simp [eucNorm, hr_sq]
    have hh_sq : normSq3 h_star = 1 / 4 := by
      simp [normSq3, h_star, r_star, Fin.sum_univ_three]
      field_simp [hne2]
      nlinarith [hsq2]
    have hh_euc : eucNorm h_star = 1 / 2 := by
      rw [eucNorm, hh_sq]
      have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have hdiff_sq : normSq3 (r_star - h_star) = 1 / 4 := by
      simp [normSq3, h_star, r_star, Fin.sum_univ_three]
      field_simp [hne2]
      nlinarith [hsq2]
    have hk_r : k12 r_star = 3 / 2 := by
      unfold k12
      rw [hr_sq, Real.sqrt_one, one_pow, div_one]
      simp only [r_star, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hne2]
      nlinarith [hsq2]
    have hk_half : k12 (r_star - h_star) = 12 := by
      unfold k12
      rw [hdiff_sq]
      have hsqrt4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        have : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [hsqrt4]
      simp only [h_star, r_star, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hne2]
      nlinarith [hsq2]
    refine ⟨hr_euc, hh_euc, ?_⟩
    rw [hk_half, hk_r, hr_euc, hh_euc]
    norm_num

private lemma k12_hess_at_rstar :
    let r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    let H₀ := hessMatrix k12 r_star
    frobNormSq3 H₀ = 981 / 2 ∧
    H₀.mulVec ![1, 1, 0] = (18 : ℝ) • ![1, 1, 0] ∧
    H₀.mulVec ![1, -1, 0] = (-21 / 2 : ℝ) • ![1, -1, 0] ∧
    H₀.mulVec ![0, 0, 1] = (-15 / 2 : ℝ) • ![0, 0, 1] := by
  dsimp only
  set r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
  have hsq2_2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hr_star_sq : normSq3 r_star = 1 := by
    simp [normSq3, r_star, Fin.sum_univ_three]
    norm_num
  have hr_star_ne : r_star ≠ 0 := by
    intro h0; rw [h0] at hr_star_sq; simp [normSq3] at hr_star_sq
  have he00 : pd0 (pd0 k12) r_star = 15 / 4 := by
    rw [k12_h00_eq hr_star_ne, hr_star_sq, Real.sqrt_one, one_pow, div_one]
    simp only [r_star, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne2]; nlinarith [hsq2_2]
  have he11 : pd1 (pd1 k12) r_star = 15 / 4 := by
    rw [k12_h11_eq hr_star_ne, hr_star_sq, Real.sqrt_one, one_pow, div_one]
    simp only [r_star, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne2]; nlinarith [hsq2_2]
  have he22 : pd2 (pd2 k12) r_star = -15 / 2 := by
    rw [k12_h22_eq hr_star_ne, hr_star_sq, Real.sqrt_one, one_pow, div_one]
    simp only [r_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hne2]; nlinarith [hsq2_2]
  have he01 : pd0 (pd1 k12) r_star = 57 / 4 := by
    rw [k12_h01_eq hr_star_ne, hr_star_sq]
    simp only [r_star, Real.sqrt_one, one_pow, div_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne2]; nlinarith [hsq2_2]
  have he10 : pd1 (pd0 k12) r_star = 57 / 4 := by
    rw [k12_h10_eq hr_star_ne, hr_star_sq]
    simp only [r_star, Real.sqrt_one, one_pow, div_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hne2]; nlinarith [hsq2_2]
  have he02 : pd0 (pd2 k12) r_star = 0 := by
    rw [k12_h02_eq hr_star_ne]; simp [r_star]
  have he20 : pd2 (pd0 k12) r_star = 0 := by
    rw [k12_h20_eq hr_star_ne]; simp [r_star]
  have he12 : pd1 (pd2 k12) r_star = 0 := by
    rw [k12_h12_eq hr_star_ne]; simp [r_star]
  have he21 : pd2 (pd1 k12) r_star = 0 := by
    rw [k12_h21_eq hr_star_ne]; simp [r_star]
  have hH₀_mat : hessMatrix k12 r_star = !![(15 / 4 : ℝ), 57 / 4, 0; 57 / 4, 15 / 4, 0; 0, 0, -15 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hessMatrix, he00, he11, he22, he01, he10, he02, he20, he12, he21]
  rw [hH₀_mat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [frobNormSq3, Fin.sum_univ_three]; norm_num
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- 16. Actual `3 × 3` real second-derivative Hessian matrix `∇² K₁₂`: Schwarz symmetry, zero trace,
sharp Frobenius ceiling `(981 / 2) / ‖p‖¹⁰`, Euler radial identity `pᵀ (∇² K₁₂) p = 12 K₁₂(p)` &
sharp radial ceiling `18 / ‖p‖³`, and exact `Matrix.mulVec` eigenvectors `(18, -21/2, -15/2)` at
`r₀ = (1, 1, 0) / √2` (Theorem 11.2(2), Eq. 11.5). -/
theorem k12_analytic_hessian_frob_radial_and_spectrum (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let H := hessMatrix k12 p
    H.transpose = H ∧
    H.trace = 0 ∧
    frobNormSq3 H ≤ (981 / 2 : ℝ) / (normSq3 p) ^ 5 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, p i * H i j * p j = 12 * k12 p) ∧
    |∑ i : Fin 3, ∑ j : Fin 3, p i * H i j * p j| ≤ 18 / (eucNorm p) ^ 3 ∧
    (let r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
     let H₀ := hessMatrix k12 r_star
     frobNormSq3 H₀ = 981 / 2 ∧
     H₀.mulVec ![1, 1, 0] = (18 : ℝ) • ![1, 1, 0] ∧
     H₀.mulVec ![1, -1, 0] = (-21 / 2 : ℝ) • ![1, -1, 0] ∧
     H₀.mulVec ![0, 0, 1] = (-15 / 2 : ℝ) • ![0, 0, 1]) := by
  dsimp only
  have h00 := k12_h00_eq hp
  have h11 := k12_h11_eq hp
  have h22 := k12_h22_eq hp
  have h01 := k12_h01_eq hp
  have h10 := k12_h10_eq hp
  have h02 := k12_h02_eq hp
  have h20 := k12_h20_eq hp
  have h12 := k12_h12_eq hp
  have h21 := k12_h21_eq hp
  have hr2_pos : 0 < normSq3 p := normSq3_pos_of_ne_zero hp
  have hr_pos : 0 < Real.sqrt (normSq3 p) := Real.sqrt_pos.mpr hr2_pos
  have hsq2 : (Real.sqrt (normSq3 p)) ^ 2 = normSq3 p := Real.sq_sqrt (le_of_lt hr2_pos)
  have hpow18 : (Real.sqrt (normSq3 p)) ^ 18 = (normSq3 p) ^ 9 := by
    have : (Real.sqrt (normSq3 p)) ^ 18 = ((Real.sqrt (normSq3 p)) ^ 2) ^ 9 := by ring
    rw [this, hsq2]
  have hr2_def : normSq3 p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    simp [normSq3, Fin.sum_univ_three]
  have hsym : (hessMatrix k12 p).transpose = hessMatrix k12 p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hessMatrix, h01, h10, h02, h20, h12, h21]
  have htr : (hessMatrix k12 p).trace = 0 := by
    have hhar := k12_analytic_harmonic p hp
    simpa [hessMatrix, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hhar
  have hfrob : frobNormSq3 (hessMatrix k12 p) ≤ (981 / 2 : ℝ) / (normSq3 p) ^ 5 := by
    have hden9 : (Real.sqrt (normSq3 p)) ^ 9 ≠ 0 := pow_ne_zero 9 (ne_of_gt hr_pos)
    have hfrob_eq : frobNormSq3 (hessMatrix k12 p) =
        9 * (2 * (normSq3 p) ^ 2 + 30 * ((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 90 * (p 0) ^ 2 * (p 1) ^ 2) /
          (normSq3 p) ^ 7 := by
      have hexp : frobNormSq3 (hessMatrix k12 p) =
          (pd0 (pd0 k12) p) ^ 2 + (pd0 (pd1 k12) p) ^ 2 + (pd0 (pd2 k12) p) ^ 2 +
          (pd1 (pd0 k12) p) ^ 2 + (pd1 (pd1 k12) p) ^ 2 + (pd1 (pd2 k12) p) ^ 2 +
          (pd2 (pd0 k12) p) ^ 2 + (pd2 (pd1 k12) p) ^ 2 + (pd2 (pd2 k12) p) ^ 2 := by
        simp [frobNormSq3, hessMatrix, Fin.sum_univ_three]
        ring
      rw [hexp, h00, h11, h22, h01, h10, h02, h20, h12, h21]
      field_simp [hden9, ne_of_gt hr2_pos]
      rw [hpow18, hr2_def]
      ring
    rw [hfrob_eq]
    have hd7 : 0 < (normSq3 p) ^ 7 := pow_pos hr2_pos 7
    have hd5 : 0 < (normSq3 p) ^ 5 := pow_pos hr2_pos 5
    rw [div_le_div_iff₀ hd7 hd5]
    set Q : ℝ := 2 * (normSq3 p) ^ 2 + 30 * ((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 90 * (p 0) ^ 2 * (p 1) ^ 2
    have hsos : 109 * (normSq3 p) ^ 2 - 2 * Q =
        150 * ((p 0) ^ 2 + (p 1) ^ 2) * (p 2) ^ 2 + 105 * (p 2) ^ 4 + 45 * ((p 0) ^ 2 - (p 1) ^ 2) ^ 2 := by
      simp only [Q]; rw [hr2_def]; ring
    have hnn : 0 ≤ 109 * (normSq3 p) ^ 2 - 2 * Q := by rw [hsos]; positivity
    have hle : 9 * Q ≤ (981 / 2 : ℝ) * (normSq3 p) ^ 2 := by linarith
    have := mul_le_mul_of_nonneg_right hle (le_of_lt hd5)
    calc 9 * Q * (normSq3 p) ^ 5 ≤ (981 / 2 : ℝ) * (normSq3 p) ^ 2 * (normSq3 p) ^ 5 := this
      _ = (981 / 2 : ℝ) * (normSq3 p) ^ 7 := by ring
  have heuler : ∑ i : Fin 3, ∑ j : Fin 3, p i * hessMatrix k12 p i j * p j = 12 * k12 p := by
    have hexp : ∑ i : Fin 3, ∑ j : Fin 3, p i * hessMatrix k12 p i j * p j =
        p 0 * pd0 (pd0 k12) p * p 0 + p 0 * pd0 (pd1 k12) p * p 1 + p 0 * pd0 (pd2 k12) p * p 2 +
        p 1 * pd1 (pd0 k12) p * p 0 + p 1 * pd1 (pd1 k12) p * p 1 + p 1 * pd1 (pd2 k12) p * p 2 +
        p 2 * pd2 (pd0 k12) p * p 0 + p 2 * pd2 (pd1 k12) p * p 1 + p 2 * pd2 (pd2 k12) p * p 2 := by
      simp [hessMatrix, Fin.sum_univ_three]
      ring
    rw [hexp, h00, h11, h22, h01, h10, h02, h20, h12, h21, k12]
    have hden9 : (Real.sqrt (normSq3 p)) ^ 9 ≠ 0 := pow_ne_zero 9 (ne_of_gt hr_pos)
    have hden5 : (Real.sqrt (normSq3 p)) ^ 5 ≠ 0 := pow_ne_zero 5 (ne_of_gt hr_pos)
    field_simp [hden9, hden5]
    have hpow4 : (Real.sqrt (normSq3 p)) ^ 4 = (normSq3 p) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq2]
    rw [hpow4, hr2_def]
    ring
  have hrad : |∑ i : Fin 3, ∑ j : Fin 3, p i * hessMatrix k12 p i j * p j| ≤ 18 / (eucNorm p) ^ 3 := by
    rw [heuler]
    unfold k12 eucNorm
    have hr5_pos : 0 < (Real.sqrt (normSq3 p)) ^ 5 := pow_pos hr_pos 5
    have hr3_pos : 0 < (Real.sqrt (normSq3 p)) ^ 3 := pow_pos hr_pos 3
    have hrew : 12 * (3 * p 0 * p 1 / (Real.sqrt (normSq3 p)) ^ 5) =
        (36 * p 0 * p 1) / (Real.sqrt (normSq3 p)) ^ 5 := by ring
    rw [hrew, abs_div, abs_of_pos hr5_pos, div_le_div_iff₀ hr5_pos hr3_pos]
    have hbound_xy : |36 * p 0 * p 1| ≤ 18 * normSq3 p := by
      rw [abs_le]
      constructor
      · have : 18 * normSq3 p + 36 * p 0 * p 1 = 18 * (p 0 + p 1) ^ 2 + 18 * (p 2) ^ 2 := by
          rw [hr2_def]; ring
        nlinarith [sq_nonneg (p 0 + p 1), sq_nonneg (p 2)]
      · have : 18 * normSq3 p - 36 * p 0 * p 1 = 18 * (p 0 - p 1) ^ 2 + 18 * (p 2) ^ 2 := by
          rw [hr2_def]; ring
        nlinarith [sq_nonneg (p 0 - p 1), sq_nonneg (p 2)]
    have hpow_rel : (Real.sqrt (normSq3 p)) ^ 5 = normSq3 p * (Real.sqrt (normSq3 p)) ^ 3 := by
      calc (Real.sqrt (normSq3 p)) ^ 5
          = (Real.sqrt (normSq3 p)) ^ 2 * (Real.sqrt (normSq3 p)) ^ 3 := by ring
        _ = normSq3 p * (Real.sqrt (normSq3 p)) ^ 3 := by rw [hsq2]
    rw [hpow_rel]
    calc |36 * p 0 * p 1| * (Real.sqrt (normSq3 p)) ^ 3
        ≤ (18 * normSq3 p) * (Real.sqrt (normSq3 p)) ^ 3 :=
          mul_le_mul_of_nonneg_right hbound_xy (le_of_lt hr3_pos)
      _ = 18 * (normSq3 p * (Real.sqrt (normSq3 p)) ^ 3) := by ring
  exact ⟨hsym, htr, hfrob, heuler, hrad, k12_hess_at_rstar⟩

end MorpheusNS17
