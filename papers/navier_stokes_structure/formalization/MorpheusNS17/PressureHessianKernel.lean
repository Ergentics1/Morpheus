-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import MorpheusNS17.DoubleRieszK12

/-!
# Morpheus Paper #17 — Full 3D Pressure-Hessian Calderón–Zygmund Kernel (`MorpheusNS17.PressureHessianKernel`)

Elevates the 3D double-Riesz kernel calculus to the complete symmetric traceless
`3 × 3` pressure-Hessian Calderón–Zygmund kernel matrix
`K_{ij}(p) = (3 p_i p_j - δ_{ij} ‖p‖²) / ‖p‖⁵` over `ℝ³ \ {0}`:
1. Real multivariable divergence-freeness `∑_j ∂_j K_{ij} = 0`, real second-derivative
   harmonicity `Δ K_{ij} = 0` for all `i, j ∈ Fin 3`, symmetry, zero trace, and exact
   `O(3)` sphere-cancellation symmetries.
2. Exact sharp parametric global 3D Hörmander theorem for EVERY separation ratio `α ∈ (0, 1)`
   proved via chord Fundamental Theorem of Calculus (`intervalIntegral`):
   - Off-diagonal `K_{0,1}`: `C_H^{off}(α) = (3 / 2) (3 - 3α + α²) / (1 - α)³` (`= 21` at `α = 1/2`),
   - Diagonal `K_{0,0}`: `C_H^{diag}(α) = 2 (3 - 3α + α²) / (1 - α)³` (`= 28` at `α = 1/2`),
   with exact attainment for every `α ∈ (0, 1)`.
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators Matrix

/-- Complete `3 × 3` 3D pressure-Hessian Calderón–Zygmund kernel
`K_{ij}(p) = (3 p_i p_j - δ_{ij} ‖p‖²) / ‖p‖⁵` on `Fin 3 → ℝ`. -/
noncomputable def pressureKernel (i j : Fin 3) (p : Fin 3 → ℝ) : ℝ :=
  (3 * p i * p j - (if i = j then normSq3 p else 0)) / (Real.sqrt (normSq3 p)) ^ 5

private lemma vec3_eta_pk (p : Fin 3 → ℝ) : ![p 0, p 1, p 2] = p := by
  funext i; fin_cases i <;> rfl

private lemma normSq3_vec3_pk (x y z : ℝ) : normSq3 ![x, y, z] = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp [normSq3, Fin.sum_univ_three]

private lemma eucNorm_sq_eq (p : Fin 3 → ℝ) : (eucNorm p) ^ 2 = normSq3 p :=
  Real.sq_sqrt (normSq3_nonneg p)

private lemma hasDerivAt_div_sqrt_pow_pk {N R : ℝ → ℝ} {t N' R' : ℝ} (n : ℕ)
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
  have hdiv := hN.fun_div hpow (pow_ne_zero n hsq_ne)
  have hsq_sq : (Real.sqrt (R t)) ^ 2 = R t := Real.sq_sqrt hRpos.le
  convert hdiv using 1
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_zero, hsq_sq]
    field_simp [ne_of_gt hRpos]
    ring
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have h1 : (Real.sqrt (R t)) ^ (m + 1 + 2) = (Real.sqrt (R t)) ^ m * (Real.sqrt (R t)) ^ 3 := by
      ring
    have h2 : ((Real.sqrt (R t)) ^ (m + 1)) ^ 2 = (Real.sqrt (R t)) ^ (2 * m) * (Real.sqrt (R t)) ^ 2 := by
      ring
    have h3 : (Real.sqrt (R t)) ^ (m + 1) = (Real.sqrt (R t)) ^ m * Real.sqrt (R t) := by
      ring
    rw [h1, h2, h3]
    have hpow_ne : (Real.sqrt (R t)) ^ m ≠ 0 := pow_ne_zero m hsq_ne
    have hpow2_ne : (Real.sqrt (R t)) ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) hsq_ne
    have hsq_m : (Real.sqrt (R t)) ^ (2 * m) = ((Real.sqrt (R t)) ^ m) ^ 2 := by ring
    rw [hsq_m, ← hsq_sq]
    field_simp [hsq_ne, hpow_ne]
    rw [Real.sqrt_sq hsq_pos.le]

private lemma hasDerivAt_normSq3_x_pk (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => normSq3 ![t, y, z]) (2 * x) x := by
  have h : (fun t : ℝ => normSq3 ![t, y, z]) = (fun t : ℝ => t ^ 2 + (y ^ 2 + z ^ 2)) := by
    funext t; rw [normSq3_vec3_pk]; ring
  rw [h]
  simpa using ((hasDerivAt_id x).fun_pow 2).add_const (y ^ 2 + z ^ 2)

private lemma hasDerivAt_normSq3_y_pk (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => normSq3 ![x, t, z]) (2 * y) y := by
  have h : (fun t : ℝ => normSq3 ![x, t, z]) = (fun t : ℝ => t ^ 2 + (x ^ 2 + z ^ 2)) := by
    funext t; rw [normSq3_vec3_pk]; ring
  rw [h]
  simpa using ((hasDerivAt_id y).fun_pow 2).add_const (x ^ 2 + z ^ 2)

private lemma hasDerivAt_normSq3_z_pk (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => normSq3 ![x, y, t]) (2 * z) z := by
  have h : (fun t : ℝ => normSq3 ![x, y, t]) = (fun t : ℝ => t ^ 2 + (x ^ 2 + y ^ 2)) := by
    funext t; rw [normSq3_vec3_pk]; ring
  rw [h]
  simpa using ((hasDerivAt_id z).fun_pow 2).add_const (x ^ 2 + y ^ 2)

private lemma ev_slice0_ne {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in nhds (p 0), (![t, p 1, p 2] : Fin 3 → ℝ) ≠ 0 := by
  have hcont : Continuous (fun t : ℝ => normSq3 ![t, p 1, p 2]) := by
    have h : (fun t : ℝ => normSq3 ![t, p 1, p 2]) = fun t => t ^ 2 + ((p 1) ^ 2 + (p 2) ^ 2) := by
      funext t; rw [normSq3_vec3_pk]; ring
    rw [h]; fun_prop
  have hpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta_pk]; exact normSq3_pos_of_ne_zero hp
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with t ht h0
  rw [h0] at ht
  simp [normSq3] at ht

private lemma ev_slice1_ne {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in nhds (p 1), (![p 0, t, p 2] : Fin 3 → ℝ) ≠ 0 := by
  have hcont : Continuous (fun t : ℝ => normSq3 ![p 0, t, p 2]) := by
    have h : (fun t : ℝ => normSq3 ![p 0, t, p 2]) = fun t => t ^ 2 + ((p 0) ^ 2 + (p 2) ^ 2) := by
      funext t; rw [normSq3_vec3_pk]; ring
    rw [h]; fun_prop
  have hpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta_pk]; exact normSq3_pos_of_ne_zero hp
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with t ht h0
  rw [h0] at ht
  simp [normSq3] at ht

private lemma ev_slice2_ne {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in nhds (p 2), (![p 0, p 1, t] : Fin 3 → ℝ) ≠ 0 := by
  have hcont : Continuous (fun t : ℝ => normSq3 ![p 0, p 1, t]) := by
    have h : (fun t : ℝ => normSq3 ![p 0, p 1, t]) = fun t => t ^ 2 + ((p 0) ^ 2 + (p 1) ^ 2) := by
      funext t; rw [normSq3_vec3_pk]; ring
    rw [h]; fun_prop
  have hpos : 0 < normSq3 ![p 0, p 1, p 2] := by rw [vec3_eta_pk]; exact normSq3_pos_of_ne_zero hp
  filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with t ht h0
  rw [h0] at ht
  simp [normSq3] at ht

private lemma hasDerivAt_coord0 (k : Fin 3) (p : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => (![t, p 1, p 2] : Fin 3 → ℝ) k)
      (if k = 0 then (1 : ℝ) else 0) (p 0) := by
  match k with
  | 0 => exact hasDerivAt_id (p 0)
  | 1 => exact hasDerivAt_const (p 0) (p 1)
  | 2 => exact hasDerivAt_const (p 0) (p 2)

private lemma hasDerivAt_coord1 (k : Fin 3) (p : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => (![p 0, t, p 2] : Fin 3 → ℝ) k)
      (if k = 1 then (1 : ℝ) else 0) (p 1) := by
  match k with
  | 0 => exact hasDerivAt_const (p 1) (p 0)
  | 1 => exact hasDerivAt_id (p 1)
  | 2 => exact hasDerivAt_const (p 1) (p 2)

private lemma hasDerivAt_coord2 (k : Fin 3) (p : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => (![p 0, p 1, t] : Fin 3 → ℝ) k)
      (if k = 2 then (1 : ℝ) else 0) (p 2) := by
  match k with
  | 0 => exact hasDerivAt_const (p 2) (p 0)
  | 1 => exact hasDerivAt_const (p 2) (p 1)
  | 2 => exact hasDerivAt_id (p 2)

/-- Coordinate partial derivative `∂_m f(p)` indexed by `m : Fin 3`. -/
private noncomputable def pdIdx (m : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  match m with
  | 0 => pd0 f p
  | 1 => pd1 f p
  | 2 => pd2 f p

/-- Generic first-derivative helper along a single coordinate slice `sl`. -/
private lemma hasDerivAt_pressureKernel_slice (i j m : Fin 3) (p : Fin 3 → ℝ) (hp : p ≠ 0)
    (sl : ℝ → Fin 3 → ℝ) (t0 : ℝ) (hsl0 : sl t0 = p) (ht0 : p m = t0)
    (hR : HasDerivAt (fun t => normSq3 (sl t)) (2 * t0) t0)
    (hpi : HasDerivAt (fun t => sl t i) (if i = m then (1 : ℝ) else 0) t0)
    (hpj : HasDerivAt (fun t => sl t j) (if j = m then (1 : ℝ) else 0) t0) :
    HasDerivAt (fun t => pressureKernel i j (sl t))
      (((3 * ((if i = m then p j else 0) + (if j = m then p i else 0)) -
          2 * (if i = j then p m else 0)) * normSq3 p -
        5 * (3 * p i * p j - (if i = j then normSq3 p else 0)) * p m) /
        (Real.sqrt (normSq3 p)) ^ 7) t0 := by
  have hRpos : 0 < normSq3 (sl t0) := by rw [hsl0]; exact normSq3_pos_of_ne_zero hp
  have hprod : HasDerivAt (fun t => 3 * sl t i * sl t j)
      (3 * ((if i = m then p j else 0) + (if j = m then p i else 0))) t0 := by
    have h1 := (hpi.const_mul (3 : ℝ)).fun_mul hpj
    convert h1 using 1
    rw [hsl0]
    by_cases him : i = m <;> by_cases hjm : j = m <;> simp [him, hjm]; ring
  have hdiag : HasDerivAt (fun t => if i = j then normSq3 (sl t) else 0)
      (if i = j then 2 * t0 else 0) t0 := by
    by_cases hij : i = j <;> simp [hij, hR, hasDerivAt_const]
  have hd := hasDerivAt_div_sqrt_pow_pk 5 (hprod.fun_sub hdiag) hR hRpos
  convert hd using 1
  · rfl
  · rw [hsl0, ht0]
    by_cases hij : i = j <;> simp [hij] <;> ring

/-- Exact closed-form formula for the first partial derivative `∂_m K_{ij}(p)` for ALL `i, j, m : Fin 3`. -/
private lemma pressureKernel_pd_eq (i j m : Fin 3) {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pdIdx m (pressureKernel i j) p =
      ((3 * ((if i = m then p j else 0) + (if j = m then p i else 0)) -
          2 * (if i = j then p m else 0)) * normSq3 p -
        5 * (3 * p i * p j - (if i = j then normSq3 p else 0)) * p m) /
        (Real.sqrt (normSq3 p)) ^ 7 := by
  match m with
  | 0 =>
    exact (hasDerivAt_pressureKernel_slice i j 0 p hp (fun t => ![t, p 1, p 2]) (p 0)
      (vec3_eta_pk p) rfl (hasDerivAt_normSq3_x_pk (p 0) (p 1) (p 2))
      (hasDerivAt_coord0 i p) (hasDerivAt_coord0 j p)).deriv
  | 1 =>
    exact (hasDerivAt_pressureKernel_slice i j 1 p hp (fun t => ![p 0, t, p 2]) (p 1)
      (vec3_eta_pk p) rfl (hasDerivAt_normSq3_y_pk (p 0) (p 1) (p 2))
      (hasDerivAt_coord1 i p) (hasDerivAt_coord1 j p)).deriv
  | 2 =>
    exact (hasDerivAt_pressureKernel_slice i j 2 p hp (fun t => ![p 0, p 1, t]) (p 2)
      (vec3_eta_pk p) rfl (hasDerivAt_normSq3_z_pk (p 0) (p 1) (p 2))
      (hasDerivAt_coord2 i p) (hasDerivAt_coord2 j p)).deriv

/-- Generic second-derivative helper along a single coordinate slice `sl`. -/
private lemma hasDerivAt_pressureKernel_pd_slice (i j m : Fin 3) (p : Fin 3 → ℝ) (hp : p ≠ 0)
    (sl : ℝ → Fin 3 → ℝ) (t0 : ℝ) (hsl0 : sl t0 = p) (ht0 : p m = t0)
    (hR : HasDerivAt (fun t => normSq3 (sl t)) (2 * t0) t0)
    (hpi : HasDerivAt (fun t => sl t i) (if i = m then (1 : ℝ) else 0) t0)
    (hpj : HasDerivAt (fun t => sl t j) (if j = m then (1 : ℝ) else 0) t0)
    (hpm : HasDerivAt (fun t => sl t m) (1 : ℝ) t0) :
    HasDerivAt
      (fun t => ((3 * ((if i = m then sl t j else 0) + (if j = m then sl t i else 0)) -
          2 * (if i = j then sl t m else 0)) * normSq3 (sl t) -
        5 * (3 * sl t i * sl t j - (if i = j then normSq3 (sl t) else 0)) * sl t m) /
        (Real.sqrt (normSq3 (sl t))) ^ 7)
      ((3 * (2 * (if i = m then if j = m then (1 : ℝ) else 0 else 0) +
             (if i = j then (1 : ℝ) else 0)) * (normSq3 p) ^ 2 -
        15 * (2 * ((if i = m then p j else 0) + (if j = m then p i else 0)) * p m +
              p i * p j + (if i = j then (p m) ^ 2 else 0)) * normSq3 p +
        105 * p i * p j * (p m) ^ 2) / (Real.sqrt (normSq3 p)) ^ 9) t0 := by
  have hA1 : HasDerivAt (fun t => if i = m then sl t j else 0)
      (if i = m then if j = m then (1 : ℝ) else 0 else 0) t0 := by
    by_cases him : i = m <;> simp [him, hpj, hasDerivAt_const]
  have hA2 : HasDerivAt (fun t => if j = m then sl t i else 0)
      (if j = m then if i = m then (1 : ℝ) else 0 else 0) t0 := by
    by_cases hjm : j = m <;> simp [hjm, hpi, hasDerivAt_const]
  have hA3 : HasDerivAt (fun t => if i = j then sl t m else 0)
      (if i = j then (1 : ℝ) else 0) t0 := by
    by_cases hij : i = j <;> simp [hij, hpm, hasDerivAt_const]
  have hA := ((hA1.fun_add hA2).const_mul (3 : ℝ)).fun_sub (hA3.const_mul (2 : ℝ))
  have hB := hA.fun_mul hR
  have hC1 : HasDerivAt (fun t => 3 * sl t i * sl t j)
      ((3 * (if i = m then (1 : ℝ) else 0)) * sl t0 j + 3 * sl t0 i * (if j = m then (1 : ℝ) else 0)) t0 :=
    (hpi.const_mul (3 : ℝ)).fun_mul hpj
  have hC2 : HasDerivAt (fun t => if i = j then normSq3 (sl t) else 0)
      (if i = j then 2 * t0 else 0) t0 := by
    by_cases hij : i = j <;> simp [hij, hR, hasDerivAt_const]
  have hC := ((hC1.fun_sub hC2).const_mul (5 : ℝ)).fun_mul hpm
  have hN := hB.fun_sub hC
  have hRpos' : 0 < normSq3 (sl t0) := by rw [hsl0]; exact normSq3_pos_of_ne_zero hp
  have hd := hasDerivAt_div_sqrt_pow_pk 7 hN hR hRpos'
  convert hd using 1
  simp only [hsl0, ht0]
  by_cases hij : i = j <;> by_cases him : i = m <;> by_cases hjm : j = m
  · subst hij; subst him; simp; ring
  · subst hij; subst him; exact absurd rfl hjm
  · subst hij; simp [him]; ring
  · subst hij; simp [him]; ring
  · subst him; subst hjm; exact absurd rfl hij
  · subst him; simp [hij, hjm]; ring
  · subst hjm; simp [hij]; ring
  · simp [hij, him, hjm]; ring

/-- Exact closed-form formula for the pure second partial derivative `∂_m² K_{ij}(p)` for ALL `i, j, m : Fin 3`. -/
private lemma pressureKernel_pd2_eq (i j m : Fin 3) {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    pdIdx m (pdIdx m (pressureKernel i j)) p =
      (3 * (2 * (if i = m then if j = m then (1 : ℝ) else 0 else 0) +
            (if i = j then (1 : ℝ) else 0)) * (normSq3 p) ^ 2 -
       15 * (2 * ((if i = m then p j else 0) + (if j = m then p i else 0)) * p m +
             p i * p j + (if i = j then (p m) ^ 2 else 0)) * normSq3 p +
       105 * p i * p j * (p m) ^ 2) / (Real.sqrt (normSq3 p)) ^ 9 := by
  match m with
  | 0 =>
    have hev : (fun t => pd0 (pressureKernel i j) ![t, p 1, p 2]) =ᶠ[nhds (p 0)]
        (fun t => ((3 * ((if i = 0 then (![t, p 1, p 2] : Fin 3 → ℝ) j else 0) +
              (if j = 0 then (![t, p 1, p 2] : Fin 3 → ℝ) i else 0)) -
            2 * (if i = j then (![t, p 1, p 2] : Fin 3 → ℝ) 0 else 0)) * normSq3 ![t, p 1, p 2] -
          5 * (3 * (![t, p 1, p 2] : Fin 3 → ℝ) i * (![t, p 1, p 2] : Fin 3 → ℝ) j -
            (if i = j then normSq3 ![t, p 1, p 2] else 0)) * (![t, p 1, p 2] : Fin 3 → ℝ) 0) /
          (Real.sqrt (normSq3 ![t, p 1, p 2])) ^ 7) := by
      filter_upwards [ev_slice0_ne hp] with t ht
      exact pressureKernel_pd_eq i j 0 ht
    have hd := hasDerivAt_pressureKernel_pd_slice i j 0 p hp (fun t => ![t, p 1, p 2]) (p 0)
      (vec3_eta_pk p) rfl (hasDerivAt_normSq3_x_pk (p 0) (p 1) (p 2))
      (hasDerivAt_coord0 i p) (hasDerivAt_coord0 j p) (hasDerivAt_coord0 0 p)
    change deriv (fun t => pd0 (pressureKernel i j) ![t, p 1, p 2]) (p 0) = _
    rw [hev.deriv_eq, hd.deriv]
  | 1 =>
    have hev : (fun t => pd1 (pressureKernel i j) ![p 0, t, p 2]) =ᶠ[nhds (p 1)]
        (fun t => ((3 * ((if i = 1 then (![p 0, t, p 2] : Fin 3 → ℝ) j else 0) +
              (if j = 1 then (![p 0, t, p 2] : Fin 3 → ℝ) i else 0)) -
            2 * (if i = j then (![p 0, t, p 2] : Fin 3 → ℝ) 1 else 0)) * normSq3 ![p 0, t, p 2] -
          5 * (3 * (![p 0, t, p 2] : Fin 3 → ℝ) i * (![p 0, t, p 2] : Fin 3 → ℝ) j -
            (if i = j then normSq3 ![p 0, t, p 2] else 0)) * (![p 0, t, p 2] : Fin 3 → ℝ) 1) /
          (Real.sqrt (normSq3 ![p 0, t, p 2])) ^ 7) := by
      filter_upwards [ev_slice1_ne hp] with t ht
      exact pressureKernel_pd_eq i j 1 ht
    have hd := hasDerivAt_pressureKernel_pd_slice i j 1 p hp (fun t => ![p 0, t, p 2]) (p 1)
      (vec3_eta_pk p) rfl (hasDerivAt_normSq3_y_pk (p 0) (p 1) (p 2))
      (hasDerivAt_coord1 i p) (hasDerivAt_coord1 j p) (hasDerivAt_coord1 1 p)
    change deriv (fun t => pd1 (pressureKernel i j) ![p 0, t, p 2]) (p 1) = _
    rw [hev.deriv_eq, hd.deriv]
  | 2 =>
    have hev : (fun t => pd2 (pressureKernel i j) ![p 0, p 1, t]) =ᶠ[nhds (p 2)]
        (fun t => ((3 * ((if i = 2 then (![p 0, p 1, t] : Fin 3 → ℝ) j else 0) +
              (if j = 2 then (![p 0, p 1, t] : Fin 3 → ℝ) i else 0)) -
            2 * (if i = j then (![p 0, p 1, t] : Fin 3 → ℝ) 2 else 0)) * normSq3 ![p 0, p 1, t] -
          5 * (3 * (![p 0, p 1, t] : Fin 3 → ℝ) i * (![p 0, p 1, t] : Fin 3 → ℝ) j -
            (if i = j then normSq3 ![p 0, p 1, t] else 0)) * (![p 0, p 1, t] : Fin 3 → ℝ) 2) /
          (Real.sqrt (normSq3 ![p 0, p 1, t])) ^ 7) := by
      filter_upwards [ev_slice2_ne hp] with t ht
      exact pressureKernel_pd_eq i j 2 ht
    have hd := hasDerivAt_pressureKernel_pd_slice i j 2 p hp (fun t => ![p 0, p 1, t]) (p 2)
      (vec3_eta_pk p) rfl (hasDerivAt_normSq3_z_pk (p 0) (p 1) (p 2))
      (hasDerivAt_coord2 i p) (hasDerivAt_coord2 j p) (hasDerivAt_coord2 2 p)
    change deriv (fun t => pd2 (pressureKernel i j) ![p 0, p 1, t]) (p 2) = _
    rw [hev.deriv_eq, hd.deriv]

/-- 1. Complete `3 × 3` 3D pressure-Hessian Calderón–Zygmund kernel `K_{ij}(p)`:
symmetry, zero trace, exact real divergence-freeness `∑_j ∂_j K_{ij} = 0`,
exact real second-derivative harmonicity `Δ K_{ij} = 0` for all `i, j ∈ Fin 3`,
and exact `O(3)` sphere-cancellation symmetries (odd reflection for `i ≠ j` and
cyclic coordinate sum `0` for `i = j`). -/
theorem pressure_hessian_kernel_harmonic_div_free_and_cancellation (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    (∀ i j : Fin 3, pressureKernel i j p = pressureKernel j i p) ∧
    (∑ i : Fin 3, pressureKernel i i p = 0) ∧
    (∀ i : Fin 3, pd0 (pressureKernel i 0) p + pd1 (pressureKernel i 1) p +
        pd2 (pressureKernel i 2) p = 0) ∧
    (∀ i j : Fin 3, pd0 (pd0 (pressureKernel i j)) p + pd1 (pd1 (pressureKernel i j)) p +
        pd2 (pd2 (pressureKernel i j)) p = 0) ∧
    (∀ i j : Fin 3, i ≠ j →
      pressureKernel i j (fun k => if k = i then -p k else p k) = -pressureKernel i j p) ∧
    (∀ i : Fin 3,
      pressureKernel i i ![p 0, p 1, p 2] + pressureKernel i i ![p 1, p 2, p 0] +
        pressureKernel i i ![p 2, p 0, p 1] = 0) := by
  have hr2 : normSq3 p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    simp [normSq3, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    unfold pressureKernel
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      ring
  · simp only [Fin.sum_univ_three, pressureKernel, ↓reduceIte]
    rw [← add_div, ← add_div, hr2]
    have hnum : (3 * p 0 * p 0 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) +
        (3 * p 1 * p 1 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) +
        (3 * p 2 * p 2 - (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) = 0 := by ring
    rw [hnum, zero_div]
  · intro i
    have h0 := pressureKernel_pd_eq i 0 0 hp
    have h1 := pressureKernel_pd_eq i 1 1 hp
    have h2 := pressureKernel_pd_eq i 2 2 hp
    change pdIdx 0 (pressureKernel i 0) p + pdIdx 1 (pressureKernel i 1) p +
        pdIdx 2 (pressureKernel i 2) p = 0
    rw [h0, h1, h2, ← add_div, ← add_div, hr2]
    have hnum :
        ((3 * ((if i = 0 then p 0 else 0) + p i) - 2 * (if i = 0 then p 0 else 0)) *
            (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) -
          5 * (3 * p i * p 0 - (if i = 0 then p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 else 0)) * p 0) +
        ((3 * ((if i = 1 then p 1 else 0) + p i) - 2 * (if i = 1 then p 1 else 0)) *
            (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) -
          5 * (3 * p i * p 1 - (if i = 1 then p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 else 0)) * p 1) +
        ((3 * ((if i = 2 then p 2 else 0) + p i) - 2 * (if i = 2 then p 2 else 0)) *
            (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) -
          5 * (3 * p i * p 2 - (if i = 2 then p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 else 0)) * p 2) = 0 := by
      match i with
      | 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]; ring
      | 1 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
      | 2 => simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
    simp only [↓reduceIte]
    rw [hnum, zero_div]
  · intro i j
    have h0 := pressureKernel_pd2_eq i j 0 hp
    have h1 := pressureKernel_pd2_eq i j 1 hp
    have h2 := pressureKernel_pd2_eq i j 2 hp
    change pdIdx 0 (pdIdx 0 (pressureKernel i j)) p +
        pdIdx 1 (pdIdx 1 (pressureKernel i j)) p +
        pdIdx 2 (pdIdx 2 (pressureKernel i j)) p = 0
    rw [h0, h1, h2, ← add_div, ← add_div]
    match i, j with
    | 0, 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, hr2]; ring
    | 0, 1 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, hr2]; ring
    | 0, 2 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hr2]; ring
    | 1, 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, hr2]; ring
    | 1, 1 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, hr2]; ring
    | 1, 2 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hr2]; ring
    | 2, 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hr2]; ring
    | 2, 1 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hr2]; ring
    | 2, 2 => simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hr2]; ring
  · intro i j hij
    have hnorm : normSq3 (fun k => if k = i then -p k else p k) = normSq3 p := by
      simp only [normSq3, Fin.sum_univ_three]
      match i with
      | 0 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]; ring
      | 1 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
      | 2 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
    unfold pressureKernel
    have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji, hnorm]
    ring
  · intro i
    have hcyc1 : normSq3 ![p 1, p 2, p 0] = normSq3 p := by
      rw [normSq3_vec3_pk, hr2]; ring
    have hcyc2 : normSq3 ![p 2, p 0, p 1] = normSq3 p := by
      rw [normSq3_vec3_pk, hr2]; ring
    have hcyc0 : normSq3 ![p 0, p 1, p 2] = normSq3 p := by rw [vec3_eta_pk]
    unfold pressureKernel
    simp only [↓reduceIte, hcyc0, hcyc1, hcyc2]
    rw [← add_div, ← add_div, hr2]
    have hnum : (3 * (![p 0, p 1, p 2] : Fin 3 → ℝ) i * (![p 0, p 1, p 2] : Fin 3 → ℝ) i -
          (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) +
        (3 * (![p 1, p 2, p 0] : Fin 3 → ℝ) i * (![p 1, p 2, p 0] : Fin 3 → ℝ) i -
          (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) +
        (3 * (![p 2, p 0, p 1] : Fin 3 → ℝ) i * (![p 2, p 0, p 1] : Fin 3 → ℝ) i -
          (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2)) = 0 := by
      match i with
      | 0 => simp; ring
      | 1 => simp; ring
      | 2 => simp; ring
    rw [hnum, zero_div]

/-- Sharp pointwise gradient bound for diagonal `K_{0,0}`: `‖∇ K_{0,0}(p)‖² ≤ 36 / ‖p‖⁸`. -/
private lemma k00_grad_sq_le {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    (pd0 (pressureKernel 0 0) p) ^ 2 + (pd1 (pressureKernel 0 0) p) ^ 2 +
      (pd2 (pressureKernel 0 0) p) ^ 2 ≤ 36 / (normSq3 p) ^ 4 := by
  have h0 : pd0 (pressureKernel 0 0) p =
      3 * p 0 * (3 * normSq3 p - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 := by
    have h := pressureKernel_pd_eq 0 0 0 hp
    simp only [pdIdx, ↓reduceIte] at h
    rw [h]; ring
  have h1 : pd1 (pressureKernel 0 0) p =
      3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 := by
    have h := pressureKernel_pd_eq 0 0 1 hp
    simp only [pdIdx, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide] at h
    rw [h]; ring
  have h2 : pd2 (pressureKernel 0 0) p =
      3 * p 2 * (normSq3 p - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 := by
    have h := pressureKernel_pd_eq 0 0 2 hp
    simp only [pdIdx, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide] at h
    rw [h]; ring
  rw [h0, h1, h2]
  have hr2_pos : 0 < normSq3 p := normSq3_pos_of_ne_zero hp
  have hsq14 : ((Real.sqrt (normSq3 p)) ^ 7) ^ 2 = (normSq3 p) ^ 7 := by
    calc ((Real.sqrt (normSq3 p)) ^ 7) ^ 2
        = ((Real.sqrt (normSq3 p)) ^ 2) ^ 7 := by ring
      _ = (normSq3 p) ^ 7 := by rw [Real.sq_sqrt hr2_pos.le]
  have hr2_def : normSq3 p = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    simp [normSq3, Fin.sum_univ_three]
  rw [div_pow, div_pow, div_pow, hsq14, ← add_div, ← add_div]
  have hnum : (3 * p 0 * (3 * normSq3 p - 5 * (p 0) ^ 2)) ^ 2 +
      (3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2)) ^ 2 +
      (3 * p 2 * (normSq3 p - 5 * (p 0) ^ 2)) ^ 2 ≤ 36 * (normSq3 p) ^ 3 := by
    have hdiff : 36 * (normSq3 p) ^ 3 -
        ((3 * p 0 * (3 * normSq3 p - 5 * (p 0) ^ 2)) ^ 2 +
         (3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2)) ^ 2 +
         (3 * p 2 * (normSq3 p - 5 * (p 0) ^ 2)) ^ 2) =
        9 * ((p 1) ^ 2 + (p 2) ^ 2) * (3 * normSq3 p + 5 * (p 0) ^ 2) * normSq3 p := by
      rw [hr2_def]; ring
    have hnonneg : 0 ≤ 9 * ((p 1) ^ 2 + (p 2) ^ 2) * (3 * normSq3 p + 5 * (p 0) ^ 2) * normSq3 p := by
      positivity
    linarith
  rw [div_le_div_iff₀ (pow_pos hr2_pos 7) (pow_pos hr2_pos 4)]
  calc ((3 * p 0 * (3 * normSq3 p - 5 * (p 0) ^ 2)) ^ 2 +
        (3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2)) ^ 2 +
        (3 * p 2 * (normSq3 p - 5 * (p 0) ^ 2)) ^ 2) * (normSq3 p) ^ 4
      ≤ (36 * (normSq3 p) ^ 3) * (normSq3 p) ^ 4 :=
        mul_le_mul_of_nonneg_right hnum (pow_nonneg hr2_pos.le 4)
    _ = 36 * (normSq3 p) ^ 7 := by ring

/-- Exact chord-FTC integral of `M / (1 - t α)⁴` over `[0, 1]`. -/
private lemma chord_ftc_integral_bound {α M : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ t in (0 : ℝ)..1, M / (1 - t * α) ^ 4 =
      (M / 3) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => M / (3 * α) / (1 - s * α) ^ 3) (M / (1 - t * α) ^ 4) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpos : 0 < 1 - t * α := by nlinarith [ht.1, ht.2]
    have hne : 1 - t * α ≠ 0 := ne_of_gt hpos
    have h1 : HasDerivAt (fun s : ℝ => 1 - s * α) (-α) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).mul_const α)
    have h3 : HasDerivAt (fun s : ℝ => (1 - s * α) ^ 3) (3 * (1 - t * α) ^ 2 * (-α)) t := by
      simpa using h1.fun_pow 3
    have hinv := (h3.fun_inv (pow_ne_zero 3 hne)).const_mul (M / (3 * α))
    convert hinv using 1
    · funext s; ring
    · field_simp [ne_of_gt hα0, hne]
  have hcont : ContinuousOn (fun t : ℝ => M / (1 - t * α) ^ 4) (Set.uIcc 0 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hne : 1 - t * α ≠ 0 := ne_of_gt (by nlinarith [ht.1, ht.2])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 4 hne))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have h1a : 1 - α ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hα0, h1a]
  ring

/-- Universal chord-FTC parametric Hörmander engine for any component `K_{ij}` satisfying a sharp
gradient ceiling `‖∇ K_{ij}(p)‖² ≤ M² / ‖p‖⁸`. -/
private lemma pressureKernel_chord_ftc_hormander (i j : Fin 3) {M α : ℝ} (hM : 0 ≤ M)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hgrad : ∀ q : Fin 3 → ℝ, q ≠ 0 →
      (pd0 (pressureKernel i j) q) ^ 2 + (pd1 (pressureKernel i j) q) ^ 2 +
        (pd2 (pressureKernel i j) q) ^ 2 ≤ M ^ 2 / (normSq3 q) ^ 4)
    {r₀ h : Fin 3 → ℝ} (hr₀ : r₀ ≠ 0) (hh : eucNorm h ≤ α * eucNorm r₀) :
    |pressureKernel i j (r₀ - h) - pressureKernel i j r₀| ≤
      ((M / 3) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3) * eucNorm h / (eucNorm r₀) ^ 4 := by
  let seg : ℝ → Fin 3 → ℝ := fun t k => r₀ k - t * h k
  have hr₀_pos : 0 < eucNorm r₀ := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hr₀)
  have hh_nonneg : 0 ≤ eucNorm h := Real.sqrt_nonneg _
  have hseg_lower : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t * α) * eucNorm r₀ ≤ eucNorm (seg t) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hcs : |dot3 r₀ h| ≤ eucNorm r₀ * eucNorm h := by
      have hsq : (dot3 r₀ h) ^ 2 ≤ normSq3 r₀ * normSq3 h := by
        simp only [dot3, normSq3, Fin.sum_univ_three]
        nlinarith [sq_nonneg (r₀ 0 * h 1 - r₀ 1 * h 0),
          sq_nonneg (r₀ 0 * h 2 - r₀ 2 * h 0),
          sq_nonneg (r₀ 1 * h 2 - r₀ 2 * h 1)]
      have hrhs : 0 ≤ eucNorm r₀ * eucNorm h := mul_nonneg hr₀_pos.le hh_nonneg
      rw [← abs_of_nonneg hrhs, ← sq_le_sq]
      calc (dot3 r₀ h) ^ 2 ≤ normSq3 r₀ * normSq3 h := hsq
        _ = (eucNorm r₀ * eucNorm h) ^ 2 := by
            rw [mul_pow, eucNorm_sq_eq, eucNorm_sq_eq]
    have hns : normSq3 (seg t) = normSq3 r₀ - 2 * t * dot3 r₀ h + t ^ 2 * normSq3 h := by
      simp only [seg, normSq3, dot3, Fin.sum_univ_three]; ring
    have hdot_le : dot3 r₀ h ≤ eucNorm r₀ * eucNorm h := le_trans (le_abs_self _) hcs
    have htri : (eucNorm r₀ - t * eucNorm h) ^ 2 ≤ normSq3 (seg t) := by
      rw [hns, ← eucNorm_sq_eq r₀, ← eucNorm_sq_eq h]
      nlinarith
    have h1 : (1 - t * α) * eucNorm r₀ ≤ eucNorm r₀ - t * eucNorm h := by nlinarith
    have h1ta_pos : 0 < 1 - t * α := by nlinarith [ht.1, ht.2]
    have hnonneg : 0 ≤ (1 - t * α) * eucNorm r₀ := mul_nonneg h1ta_pos.le hr₀_pos.le
    exact le_trans h1 (Real.le_sqrt_of_sq_le htri)
  have hseg_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ≠ 0 := by
    intro t ht h0
    have hpos : 0 < (1 - t * α) * eucNorm r₀ := mul_pos (by nlinarith [ht.1, ht.2]) hr₀_pos
    have hle := hseg_lower t ht
    rw [h0] at hle
    have : eucNorm (0 : Fin 3 → ℝ) = 0 := by simp [eucNorm, normSq3]
    linarith
  -- Compute exact derivative of `t ↦ pressureKernel i j (seg t)` on `[0, 1]`.
  let φ : ℝ → ℝ := fun t => pressureKernel i j (seg t)
  let φ' : ℝ → ℝ := fun t =>
    -(pd0 (pressureKernel i j) (seg t) * h 0 +
      pd1 (pressureKernel i j) (seg t) * h 1 +
      pd2 (pressureKernel i j) (seg t) * h 2)
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hne : seg t ≠ 0 := hseg_ne t ht
    have hRpos : 0 < normSq3 (seg t) := normSq3_pos_of_ne_zero hne
    have hR : HasDerivAt (fun s => normSq3 (seg s)) (-2 * dot3 (seg t) h) t := by
      have hfun : (fun s => normSq3 (seg s)) = fun s =>
          (r₀ 0 - s * h 0) ^ 2 + (r₀ 1 - s * h 1) ^ 2 + (r₀ 2 - s * h 2) ^ 2 := by
        funext s; simp [seg, normSq3, Fin.sum_univ_three]
      rw [hfun]
      have hd0 : HasDerivAt (fun s => (r₀ 0 - s * h 0) ^ 2) (2 * (r₀ 0 - t * h 0) * (-h 0)) t := by
        simpa using ((hasDerivAt_const t (r₀ 0)).fun_sub ((hasDerivAt_id t).mul_const (h 0))).fun_pow 2
      have hd1 : HasDerivAt (fun s => (r₀ 1 - s * h 1) ^ 2) (2 * (r₀ 1 - t * h 1) * (-h 1)) t := by
        simpa using ((hasDerivAt_const t (r₀ 1)).fun_sub ((hasDerivAt_id t).mul_const (h 1))).fun_pow 2
      have hd2 : HasDerivAt (fun s => (r₀ 2 - s * h 2) ^ 2) (2 * (r₀ 2 - t * h 2) * (-h 2)) t := by
        simpa using ((hasDerivAt_const t (r₀ 2)).fun_sub ((hasDerivAt_id t).mul_const (h 2))).fun_pow 2
      convert (hd0.fun_add hd1).fun_add hd2 using 1
      simp only [seg, dot3, Fin.sum_univ_three]; ring
    have hsi : HasDerivAt (fun s => seg s i) (-h i) t := by
      simpa using (hasDerivAt_const t (r₀ i)).fun_sub ((hasDerivAt_id t).mul_const (h i))
    have hsj : HasDerivAt (fun s => seg s j) (-h j) t := by
      simpa using (hasDerivAt_const t (r₀ j)).fun_sub ((hasDerivAt_id t).mul_const (h j))
    have hN1 : HasDerivAt (fun s => 3 * seg s i * seg s j)
        (-3 * (h i * seg t j + seg t i * h j)) t := by
      have := (hsi.const_mul (3 : ℝ)).fun_mul hsj
      convert this using 1; ring
    have hN2 : HasDerivAt (fun s => if i = j then normSq3 (seg s) else 0)
        (if i = j then -2 * dot3 (seg t) h else 0) t := by
      by_cases hij : i = j
      · simpa only [hij, ↓reduceIte] using hR
      · simpa only [hij, ↓reduceIte] using hasDerivAt_const t (0 : ℝ)
    have hd := hasDerivAt_div_sqrt_pow_pk 5 (hN1.fun_sub hN2) hR hRpos
    convert hd using 1
    · rfl
    · have hp0 := pressureKernel_pd_eq i j 0 hne
      have hp1 := pressureKernel_pd_eq i j 1 hne
      have hp2 := pressureKernel_pd_eq i j 2 hne
      change -(pdIdx 0 (pressureKernel i j) (seg t) * h 0 +
        pdIdx 1 (pressureKernel i j) (seg t) * h 1 +
        pdIdx 2 (pressureKernel i j) (seg t) * h 2) = _
      rw [hp0, hp1, hp2]
      simp only [dot3, Fin.sum_univ_three]
      match i, j with
      | 0, 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide]; ring
      | 0, 1 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
      | 0, 2 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
      | 1, 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
      | 1, 1 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]; ring
      | 1, 2 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
      | 2, 0 => simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
      | 2, 1 => simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
      | 2, 2 => simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]; ring
  -- `φ'` is continuous on `[0, 1]` because its explicit rational/sqrt formula has positive denominator.
  have hφ'_cont : ContinuousOn φ' (Set.uIcc 0 1) := by
    have hRcont : Continuous (fun s => normSq3 (seg s)) := by
      have hfun : (fun s => normSq3 (seg s)) = fun s =>
          (r₀ 0 - s * h 0) ^ 2 + (r₀ 1 - s * h 1) ^ 2 + (r₀ 2 - s * h 2) ^ 2 := by
        funext s; simp [seg, normSq3, Fin.sum_univ_three]
      rw [hfun]; fun_prop
    have hpd_cont : ∀ m : Fin 3, ContinuousOn (fun s => pdIdx m (pressureKernel i j) (seg s)) (Set.Icc 0 1) := by
      intro m
      let num : ℝ → ℝ := fun s =>
        ((3 * ((if i = m then seg s j else 0) + (if j = m then seg s i else 0)) -
            2 * (if i = j then seg s m else 0)) * normSq3 (seg s) -
          5 * (3 * seg s i * seg s j - (if i = j then normSq3 (seg s) else 0)) * seg s m)
      have hnum_cont : Continuous num := by
        have hs : ∀ k : Fin 3, Continuous (fun s => seg s k) := fun k => by
          dsimp only [seg]; fun_prop
        have hc1 : Continuous (fun s => if i = m then seg s j else 0) := by
          by_cases h : i = m <;> simp only [h, ↓reduceIte]
          · exact hs j
          · exact continuous_const
        have hc2 : Continuous (fun s => if j = m then seg s i else 0) := by
          by_cases h : j = m <;> simp only [h, ↓reduceIte]
          · exact hs i
          · exact continuous_const
        have hc3 : Continuous (fun s => if i = j then seg s m else 0) := by
          by_cases h : i = j <;> simp only [h, ↓reduceIte]
          · exact hs m
          · exact continuous_const
        have hc4 : Continuous (fun s => if i = j then normSq3 (seg s) else 0) := by
          by_cases h : i = j <;> simp only [h, ↓reduceIte]
          · exact hRcont
          · exact continuous_const
        dsimp only [num]
        exact (((((hc1.add hc2).const_mul 3).sub (hc3.const_mul 2)).mul hRcont).sub
          (((((hs i).const_mul 3).mul (hs j)).sub hc4).const_mul 5 |>.mul (hs m)))
      have hden_cont : ContinuousOn (fun s => num s / (Real.sqrt (normSq3 (seg s))) ^ 7) (Set.Icc 0 1) := by
        intro s hs
        have hpos : 0 < normSq3 (seg s) := normSq3_pos_of_ne_zero (hseg_ne s hs)
        have hne : (Real.sqrt (normSq3 (seg s))) ^ 7 ≠ 0 :=
          pow_ne_zero 7 (ne_of_gt (Real.sqrt_pos.mpr hpos))
        have hsqrt_cont : ContinuousAt (fun x => (Real.sqrt (normSq3 (seg x))) ^ 7) s :=
          (hRcont.sqrt.pow 7).continuousAt
        exact ContinuousAt.continuousWithinAt (hnum_cont.continuousAt.div hsqrt_cont hne)
      refine hden_cont.congr (fun s hs => ?_)
      exact pressureKernel_pd_eq i j m (hseg_ne s hs)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hc0 := (hpd_cont 0).mul (continuousOn_const (c := h 0))
    have hc1 := (hpd_cont 1).mul (continuousOn_const (c := h 1))
    have hc2 := (hpd_cont 2).mul (continuousOn_const (c := h 2))
    exact ((hc0.add hc1).add hc2).neg
  -- Apply FTC: `K(r₀ - h) - K(r₀) = ∫_0^1 φ'(t) dt`.
  have hftc : pressureKernel i j (r₀ - h) - pressureKernel i j r₀ = ∫ t in (0 : ℝ)..1, φ' t := by
    have h1 : φ 1 = pressureKernel i j (r₀ - h) := by
      have : seg 1 = r₀ - h := by funext k; simp [seg]
      simp [φ, this]
    have h0 : φ 0 = pressureKernel i j r₀ := by
      have : seg 0 = r₀ := by funext k; simp [seg]
      simp [φ, this]
    rw [← h1, ← h0, intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_cont.intervalIntegrable]
  -- Pointwise bound `|φ'(t)| ≤ (M * ‖h‖ / ‖r₀‖⁴) / (1 - t α)⁴` on `[0, 1]`.
  let C := M * eucNorm h / (eucNorm r₀) ^ 4
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t| ≤ C / (1 - t * α) ^ 4 := by
    intro t ht
    have hne : seg t ≠ 0 := hseg_ne t ht
    have hcs : (φ' t) ^ 2 ≤
        ((pd0 (pressureKernel i j) (seg t)) ^ 2 + (pd1 (pressureKernel i j) (seg t)) ^ 2 +
          (pd2 (pressureKernel i j) (seg t)) ^ 2) * normSq3 h := by
      simp only [φ', normSq3, Fin.sum_univ_three]
      nlinarith [sq_nonneg (pd0 (pressureKernel i j) (seg t) * h 1 - pd1 (pressureKernel i j) (seg t) * h 0),
        sq_nonneg (pd0 (pressureKernel i j) (seg t) * h 2 - pd2 (pressureKernel i j) (seg t) * h 0),
        sq_nonneg (pd1 (pressureKernel i j) (seg t) * h 2 - pd2 (pressureKernel i j) (seg t) * h 1)]
    have hg := hgrad (seg t) hne
    have hnorm_pos : 0 < eucNorm (seg t) := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hne)
    have hbound_sq : (φ' t) ^ 2 ≤ (M * eucNorm h / (eucNorm (seg t)) ^ 4) ^ 2 := by
      calc (φ' t) ^ 2
          ≤ (M ^ 2 / (normSq3 (seg t)) ^ 4) * normSq3 h :=
            le_trans hcs (mul_le_mul_of_nonneg_right hg (normSq3_nonneg h))
        _ = (M * eucNorm h / (eucNorm (seg t)) ^ 4) ^ 2 := by
            rw [div_pow, mul_pow, eucNorm_sq_eq h]
            have : ((eucNorm (seg t)) ^ 4) ^ 2 = (normSq3 (seg t)) ^ 4 := by
              calc ((eucNorm (seg t)) ^ 4) ^ 2 = ((eucNorm (seg t)) ^ 2) ^ 4 := by ring
                _ = (normSq3 (seg t)) ^ 4 := by rw [eucNorm_sq_eq]
            rw [this]; ring
    have hMh_nonneg : 0 ≤ M * eucNorm h := mul_nonneg hM hh_nonneg
    have habs_le : |φ' t| ≤ M * eucNorm h / (eucNorm (seg t)) ^ 4 := by
      have hrhs : 0 ≤ M * eucNorm h / (eucNorm (seg t)) ^ 4 :=
        div_nonneg hMh_nonneg (pow_nonneg hnorm_pos.le 4)
      rw [← abs_of_nonneg hrhs, ← sq_le_sq]; exact hbound_sq
    have hlow := hseg_lower t ht
    have hlow_pos : 0 < (1 - t * α) * eucNorm r₀ := mul_pos (by nlinarith [ht.1, ht.2]) hr₀_pos
    have hpow_le : ((1 - t * α) * eucNorm r₀) ^ 4 ≤ (eucNorm (seg t)) ^ 4 :=
      pow_le_pow_left₀ hlow_pos.le hlow 4
    have hdiv_le : M * eucNorm h / (eucNorm (seg t)) ^ 4 ≤
        M * eucNorm h / ((1 - t * α) * eucNorm r₀) ^ 4 :=
      div_le_div_of_nonneg_left hMh_nonneg (pow_pos hlow_pos 4) hpow_le
    refine le_trans (le_trans habs_le hdiv_le) ?_
    dsimp only [C]
    rw [mul_pow, div_div, mul_comm ((eucNorm r₀) ^ 4)]
  -- Integrate the pointwise bound over `[0, 1]` and apply `chord_ftc_integral_bound`.
  have hrhs_cont : ContinuousOn (fun t : ℝ => C / (1 - t * α) ^ 4) (Set.uIcc 0 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hne : 1 - t * α ≠ 0 := ne_of_gt (by nlinarith [ht.1, ht.2])
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact pow_ne_zero 4 hne))
  rw [hftc]
  calc |∫ t in (0 : ℝ)..1, φ' t|
      ≤ ∫ t in (0 : ℝ)..1, |φ' t| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ ∫ t in (0 : ℝ)..1, C / (1 - t * α) ^ 4 :=
        intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
          (hφ'_cont.abs.intervalIntegrable) (hrhs_cont.intervalIntegrable) hpt
    _ = (C / 3) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3 := chord_ftc_integral_bound hα0 hα1
    _ = ((M / 3) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3) * eucNorm h / (eucNorm r₀) ^ 4 := by
        dsimp only [C]; ring

/-- 2. Exact sharp parametric global 3D Hörmander theorem for EVERY separation ratio `α ∈ (0, 1)`
on both off-diagonal `K_{0,1}` (`C_off(α) = (3/2)(3 - 3α + α²)/(1 - α)³`, `= 21` at `α = 1/2`)
and diagonal `K_{0,0}` (`C_diag(α) = 2(3 - 3α + α²)/(1 - α)³`, `= 28` at `α = 1/2`),
with exact attainment witnesses for EVERY `α ∈ (0, 1)`. -/
theorem pressure_hessian_sharp_parametric_hormander (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ r₀ h : Fin 3 → ℝ, r₀ ≠ 0 → eucNorm h ≤ α * eucNorm r₀ →
      |pressureKernel 0 1 (r₀ - h) - pressureKernel 0 1 r₀| ≤
        ((3 / 2 : ℝ) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3) * eucNorm h / (eucNorm r₀) ^ 4 ∧
      |pressureKernel 0 0 (r₀ - h) - pressureKernel 0 0 r₀| ≤
        (2 * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3) * eucNorm h / (eucNorm r₀) ^ 4) ∧
    (∃ r₀ h : Fin 3 → ℝ, r₀ ≠ 0 ∧ eucNorm h = α * eucNorm r₀ ∧
      |pressureKernel 0 1 (r₀ - h) - pressureKernel 0 1 r₀| =
        ((3 / 2 : ℝ) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3) * eucNorm h / (eucNorm r₀) ^ 4) ∧
    (∃ r₀ h : Fin 3 → ℝ, r₀ ≠ 0 ∧ eucNorm h = α * eucNorm r₀ ∧
      |pressureKernel 0 0 (r₀ - h) - pressureKernel 0 0 r₀| =
        (2 * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3) * eucNorm h / (eucNorm r₀) ^ 4) := by
  have hk01_eq : pressureKernel 0 1 = k12 := by
    funext p; simp [pressureKernel, k12]
  have hk01_grad : ∀ q : Fin 3 → ℝ, q ≠ 0 →
      (pd0 (pressureKernel 0 1) q) ^ 2 + (pd1 (pressureKernel 0 1) q) ^ 2 +
        (pd2 (pressureKernel 0 1) q) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 / (normSq3 q) ^ 4 := by
    intro q hq
    rw [hk01_eq]
    have h := (k12_analytic_gradient_and_sharp_nine_halves q hq).2.2.1
    convert h using 1
  have hk00_grad : ∀ q : Fin 3 → ℝ, q ≠ 0 →
      (pd0 (pressureKernel 0 0) q) ^ 2 + (pd1 (pressureKernel 0 0) q) ^ 2 +
        (pd2 (pressureKernel 0 0) q) ^ 2 ≤ (6 : ℝ) ^ 2 / (normSq3 q) ^ 4 := by
    intro q hq
    have h := k00_grad_sq_le hq
    convert h using 1
    norm_num
  have h1a_pos : 0 < 1 - α := by linarith
  have h1a_ne : 1 - α ≠ 0 := ne_of_gt h1a_pos
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
  refine ⟨?_, ?_, ?_⟩
  · intro r₀ h hr₀ hh
    constructor
    · have := pressureKernel_chord_ftc_hormander 0 1 (by norm_num : (0 : ℝ) ≤ 9 / 2) hα0 hα1 hk01_grad hr₀ hh
      convert this using 1; ring
    · have := pressureKernel_chord_ftc_hormander 0 0 (by norm_num : (0 : ℝ) ≤ 6) hα0 hα1 hk00_grad hr₀ hh
      convert this using 1; ring
  · -- Off-diagonal attainment at `r₀ = (1/√2, 1/√2, 0)`, `h = α • r₀`.
    let r₀ : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
    let h : Fin 3 → ℝ := ![α / Real.sqrt 2, α / Real.sqrt 2, 0]
    have hr₀_ne : r₀ ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [r₀] at this
    have hr₀_ns : normSq3 r₀ = 1 := by
      simp [r₀, normSq3, Fin.sum_univ_three]
      field_simp [hs2_ne]; linarith
    have hr₀_n : eucNorm r₀ = 1 := by simp [eucNorm, hr₀_ns]
    have hh_ns : normSq3 h = α ^ 2 := by
      simp [h, normSq3, Fin.sum_univ_three]
      field_simp [hs2_ne]; ring_nf; linarith
    have hh_n : eucNorm h = α := by
      rw [eucNorm, hh_ns, Real.sqrt_sq hα0.le]
    have hdiff_ns : normSq3 (r₀ - h) = (1 - α) ^ 2 := by
      simp [r₀, h, normSq3, Fin.sum_univ_three]
      field_simp [hs2_ne]; nlinarith
    have hdiff_sq : Real.sqrt (normSq3 (r₀ - h)) = 1 - α := by
      rw [hdiff_ns, Real.sqrt_sq h1a_pos.le]
    refine ⟨r₀, h, hr₀_ne, by rw [hh_n, hr₀_n, mul_one], ?_⟩
    have hv1 : pressureKernel 0 1 r₀ = 3 / 2 := by
      simp only [pressureKernel, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, hr₀_ns, Real.sqrt_one,
        one_pow, div_one, sub_zero, r₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hs2_ne]; linarith
    have hv2 : pressureKernel 0 1 (r₀ - h) = (3 / 2) / (1 - α) ^ 3 := by
      simp only [pressureKernel, show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, hdiff_sq, sub_zero,
        Pi.sub_apply, r₀, h, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hs2_ne, h1a_ne]
      nlinarith
    rw [hv1, hv2, hh_n, hr₀_n]
    have hval : (3 / 2 : ℝ) / (1 - α) ^ 3 - 3 / 2 =
        (3 / 2) * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3 * α / 1 ^ 4 := by
      field_simp [h1a_ne]; ring
    rw [hval, abs_of_nonneg]
    have hq_pos : 0 < 3 - 3 * α + α ^ 2 := by nlinarith [sq_nonneg (α - 3 / 2)]
    positivity
  · -- Diagonal attainment at `r₀ = (1, 0, 0)`, `h = α • r₀`.
    let r₀ : Fin 3 → ℝ := ![1, 0, 0]
    let h : Fin 3 → ℝ := ![α, 0, 0]
    have hr₀_ne : r₀ ≠ 0 := by
      intro h0
      have := congrFun h0 0
      simp [r₀] at this
    have hr₀_ns : normSq3 r₀ = 1 := by simp [r₀, normSq3, Fin.sum_univ_three]
    have hr₀_n : eucNorm r₀ = 1 := by simp [eucNorm, hr₀_ns]
    have hh_ns : normSq3 h = α ^ 2 := by simp [h, normSq3, Fin.sum_univ_three]
    have hh_n : eucNorm h = α := by rw [eucNorm, hh_ns, Real.sqrt_sq hα0.le]
    have hdiff_ns : normSq3 (r₀ - h) = (1 - α) ^ 2 := by
      simp [r₀, h, normSq3, Fin.sum_univ_three]
    have hdiff_sq : Real.sqrt (normSq3 (r₀ - h)) = 1 - α := by
      rw [hdiff_ns, Real.sqrt_sq h1a_pos.le]
    refine ⟨r₀, h, hr₀_ne, by rw [hh_n, hr₀_n, mul_one], ?_⟩
    have hv1 : pressureKernel 0 0 r₀ = 2 := by
      simp [pressureKernel, hr₀_ns, r₀]; norm_num
    have hv2 : pressureKernel 0 0 (r₀ - h) = 2 / (1 - α) ^ 3 := by
      unfold pressureKernel
      rw [hdiff_sq, hdiff_ns]
      simp only [↓reduceIte, Pi.sub_apply, r₀, h, Matrix.cons_val_zero]
      field_simp [h1a_ne]; ring
    rw [hv1, hv2, hh_n, hr₀_n]
    have hval : (2 : ℝ) / (1 - α) ^ 3 - 2 =
        2 * (3 - 3 * α + α ^ 2) / (1 - α) ^ 3 * α / 1 ^ 4 := by
      field_simp [h1a_ne]; ring
    rw [hval, abs_of_nonneg]
    have hq_pos : 0 < 3 - 3 * α + α ^ 2 := by nlinarith [sq_nonneg (α - 3 / 2)]
    positivity

end MorpheusNS17
