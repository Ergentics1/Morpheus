-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Morpheus Paper #18 Five-Pillar Unconditional Frontiers (Theorems 13–17)

Universal Lean `4.36.0` + Mathlib4 (`v4.36.0`) real/complex/series/calculus/matrix
theorems backing all Five Pillars of Paper #18 (`hexagon:2612.04851`):

- **Target 13 (Pillar I):** Coupled 2-frequency `(φ, √2)` algebraic field-norm Diophantine
  lower bound `1 / (2 φ (|k1| + |k2|)³) ≤ |k1 φ + k2 √2|` (via 5-adic descent over `ℤ`)
  plus exact Eulerian `HasSum` identities for multi-harmonic Melnikov (`∑ n rⁿ = r/(1-r)²`)
  and Chirikov overlap (`∑ n⁴ rⁿ = r(1+11r+11r²+r³)/(1-r)⁵`).
- **Target 14 (Pillar II):** Exact `HasSum` coexact 1-form `S³` spectral Sobolev constant
  `(1/(3π²)) ∑_{k≥0} ((k+2)² - 1)/(k+2)⁴ = (15 - π²)/270 > 0` (from `hasSum_zeta_two` and
  `hasSum_zeta_four`), unconditional near-helical dissipation cone rate `> 0`, and
  exact `HasDerivAt` supercritical Riccati ODE finite-time blowup at `T_* = (1/(2ν)) ln(y₀/(y₀-2ν))`.
- **Target 15 (Pillar III):** Universal `3×3` Schur partial-correlation strict bound `|r_{12·3}| < 1`,
  strict Borel–Écalle instanton hierarchy `0 < e^{-2S/g²} < e^{-S/g²} < 1`, `HasDerivAt` Sen (2013)
  log-corrected black-hole entropy monotonicity, and shifted-contour Fredholm strict positivity.
- **Target 16 (Pillar IV):** Exact `3D` Bethe percolation threshold `p_c = 1/(z_c - 1)`
  (subcritical uniqueness `q_* = 1` for `p ≤ p_c` and IVT existence of `q_* ∈ (0, 1)` with
  `P_∞(p) = 1 - q_*^{z_c} > 0` for `p_c < p < 1`) plus `HasDerivAt` Volterra–Poncelet
  damped oscillatory ODE verification.
- **Target 17 (Pillar V):** Universal `Matrix.det` Log-Cholesky `3×3` SPD `det(L Lᵀ) = (abc)² > 0`,
  missing-mask SOS minor, `2×2` diagonal-`V` cancellation-free determinant / SOS quadratic /
  cross-study `Ψ(s,t)` / rank-1 `W_s (a, l)ᵀ` identities, unimodal log-det/quadratic coupling
  `n (ln(S/n) + 1) ≤ n ln D + S/D`, universal `Finset` Moore–Skelboe certified interval
  Branch-and-Bound global optimality, and Baumann (1988) optimal mean-value inequality over `ℝ`.
-/

namespace MorpheusP18

@[expose] public section

-- ============================================================================
-- Shared Pillar V Definitions (mirrored identically in Challenge / Solution)
-- ============================================================================

/-- Lower-triangular `3×3` Log-Cholesky factor `L(a, b, c, d, e, f)`. -/
public def logCholeskyL3 (a b c d e f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, 0, 0; d, b, 0; e, f, c]

-- ============================================================================
-- Private Helpers for Pillar I (5-adic descent + Eulerian HasSum series)
-- ============================================================================

private lemma nat_mod5_sq_zero {n : ℕ} (h : (n * n) % 5 = 0) : n % 5 = 0 := by
  have hsq : ((n % 5) * (n % 5)) % 5 = 0 := by
    rw [← Nat.mul_mod]
    exact h
  have hm : n % 5 < 5 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 5 <;> simp_all

private lemma nat_sq_eq_five_sq_zero :
    ∀ s x y : ℕ, x + y ≤ s → x * x = 5 * (y * y) → x = 0 ∧ y = 0 := by
  intro s
  induction s with
  | zero =>
    intro x y hle _
    exact ⟨by omega, by omega⟩
  | succ s ih =>
    intro x y hle heq
    have hx5 : x % 5 = 0 := nat_mod5_sq_zero (by rw [heq]; omega)
    let x' := x / 5
    have hx_eq : x = 5 * x' := by omega
    have hy5_eq : y * y = 5 * (x' * x') := by
      have : (5 * x') * (5 * x') = 5 * (y * y) := by rwa [← hx_eq]
      nlinarith
    have hy5 : y % 5 = 0 := nat_mod5_sq_zero (by rw [hy5_eq]; omega)
    let y' := y / 5
    have hy_eq : y = 5 * y' := by omega
    have hx'_eq : x' * x' = 5 * (y' * y') := by
      have : (5 * y') * (5 * y') = 5 * (x' * x') := by rwa [← hy_eq]
      nlinarith
    rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
    · exact ⟨by omega, by omega⟩
    · have hlt : x' + y' ≤ s := by omega
      have hz := ih x' y' hlt hx'_eq
      exact ⟨by omega, by omega⟩

private lemma int_biquadratic_norm_ne_zero (k1 k2 : ℤ) (hnz : k1 ≠ 0 ∨ k2 ≠ 0) :
    k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4 ≠ 0 := by
  intro heq
  have hsq : (k1 ^ 2 - 3 * k2 ^ 2) * (k1 ^ 2 - 3 * k2 ^ 2) = 5 * ((k2 ^ 2) * (k2 ^ 2)) := by
    linarith [show (k1 ^ 2 - 3 * k2 ^ 2) * (k1 ^ 2 - 3 * k2 ^ 2) - 5 * ((k2 ^ 2) * (k2 ^ 2)) =
        k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4 by ring]
  let x := k1 ^ 2 - 3 * k2 ^ 2
  let y := k2 ^ 2
  have hnat : x.natAbs * x.natAbs = 5 * (y.natAbs * y.natAbs) := by
    have h1 : ((x.natAbs * x.natAbs : ℕ) : ℤ) = x * x := Int.natAbs_mul_self
    have h2 : ((5 * (y.natAbs * y.natAbs) : ℕ) : ℤ) = 5 * (y * y) := by
      rw [Int.natCast_mul, Int.natAbs_mul_self]; rfl
    exact Int.natCast_inj.mp (by rw [h1, h2]; exact hsq)
  have hz := nat_sq_eq_five_sq_zero (x.natAbs + y.natAbs) x.natAbs y.natAbs (le_refl _) hnat
  have hy0 : k2 ^ 2 = 0 := Int.natAbs_eq_zero.mp hz.2
  have hx0 : k1 ^ 2 - 3 * k2 ^ 2 = 0 := Int.natAbs_eq_zero.mp hz.1
  have hk20 : k2 = 0 := mul_self_eq_zero.mp (by nlinarith)
  have hk10 : k1 = 0 := mul_self_eq_zero.mp (by nlinarith)
  rcases hnz with h1 | h2
  · exact h1 hk10
  · exact h2 hk20

private lemma hasSum_eulerian_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2)
    ∧ HasSum (fun n : ℕ => (n : ℝ) ^ 4 * r ^ n)
        (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) := by
  have h1mr : 1 - r ≠ 0 := by linarith
  have hS0 : HasSum (fun n : ℕ => r ^ n) (1 / (1 - r)) := by
    simpa [one_div] using hasSum_geometric_of_lt_one hr0 hr1
  -- Summability of n^d * r^n via Mathlib's `summable_pow_mul_geometric_of_norm_lt_one`
  have hsumm : ∀ d : ℕ, Summable (fun n : ℕ => (n : ℝ) ^ d * r ^ n) := by
    intro d
    by_cases hr_eq : r = 0
    · subst hr_eq
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
    · have hnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; exact hr1
      exact summable_pow_mul_geometric_of_norm_lt_one d hnorm
  -- Helper: from HasSum (n^k r^n) = S_k for k < d, derive S_d via telescoping (1-r) S_d
  have hstep : ∀ d : ℕ, 1 ≤ d →
      ∀ (S : ℝ),
        HasSum (fun n : ℕ => ((n + 1 : ℝ) ^ d - (n : ℝ) ^ d) * r ^ (n + 1)) ((1 - r) * S) →
        HasSum (fun n : ℕ => (n : ℝ) ^ d * r ^ n) S := by
    intro d hd S hdiff
    have hsum_d := hsumm d
    obtain ⟨T, hT⟩ := hsum_d
    have hshift : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ (n + 1)) T := by
      have hs := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (n : ℝ) ^ d * r ^ n)).mpr hT
      have hd0 : d ≠ 0 := by omega
      simpa [Finset.sum_range_one, zero_pow hd0] using hs
    have hmul : HasSum (fun n : ℕ => (n : ℝ) ^ d * r ^ (n + 1)) (r * T) := by
      have hm := hT.mul_left r
      have hfn : (fun n : ℕ => r * ((n : ℝ) ^ d * r ^ n)) =
          (fun n : ℕ => (n : ℝ) ^ d * r ^ (n + 1)) := by
        ext n; ring
      rwa [hfn] at hm
    have hsub : HasSum (fun n : ℕ => ((n + 1 : ℝ) ^ d - (n : ℝ) ^ d) * r ^ (n + 1))
        ((1 - r) * T) := by
      have h1 := hshift.sub hmul
      have hfn : (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ (n + 1) - (n : ℝ) ^ d * r ^ (n + 1)) =
          (fun n : ℕ => ((n + 1 : ℝ) ^ d - (n : ℝ) ^ d) * r ^ (n + 1)) := by
        ext n; ring
      rw [hfn] at h1
      simpa [show T - r * T = (1 - r) * T by ring] using h1
    have heq : (1 - r) * T = (1 - r) * S := hsub.unique hdiff
    have hTS : T = S := mul_left_cancel₀ h1mr heq
    rwa [← hTS]
  -- d = 1: (n+1)^1 - n^1 = 1
  have hS1 : HasSum (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) (r / (1 - r) ^ 2) := by
    apply hstep 1 (by omega)
    have h := hS0.mul_left r
    have hfn : (fun n : ℕ => r * r ^ n) =
        (fun n : ℕ => ((n + 1 : ℝ) ^ 1 - (n : ℝ) ^ 1) * r ^ (n + 1)) := by
      ext n; ring
    rw [hfn] at h
    convert h using 1
    field_simp [h1mr]
  -- d = 2: (n+1)^2 - n^2 = 2n + 1
  have hS2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) (r * (1 + r) / (1 - r) ^ 3) := by
    apply hstep 2 (by omega)
    have h := ((hS1.mul_left 2).add hS0).mul_left r
    have hfn : (fun n : ℕ => r * (2 * ((n : ℝ) ^ 1 * r ^ n) + r ^ n)) =
        (fun n : ℕ => ((n + 1 : ℝ) ^ 2 - (n : ℝ) ^ 2) * r ^ (n + 1)) := by
      ext n; ring
    rw [hfn] at h
    convert h using 1
    field_simp [h1mr]; ring
  -- d = 3: (n+1)^3 - n^3 = 3n^2 + 3n + 1
  have hS3 : HasSum (fun n : ℕ => (n : ℝ) ^ 3 * r ^ n)
      (r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4) := by
    apply hstep 3 (by omega)
    have h := (((hS2.mul_left 3).add (hS1.mul_left 3)).add hS0).mul_left r
    have hfn : (fun n : ℕ => r * (3 * ((n : ℝ) ^ 2 * r ^ n) + 3 * ((n : ℝ) ^ 1 * r ^ n) + r ^ n)) =
        (fun n : ℕ => ((n + 1 : ℝ) ^ 3 - (n : ℝ) ^ 3) * r ^ (n + 1)) := by
      ext n; ring
    rw [hfn] at h
    convert h using 1
    field_simp [h1mr]; ring
  -- d = 4: (n+1)^4 - n^4 = 4n^3 + 6n^2 + 4n + 1
  have hS4 : HasSum (fun n : ℕ => (n : ℝ) ^ 4 * r ^ n)
      (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) := by
    apply hstep 4 (by omega)
    have h := ((((hS3.mul_left 4).add (hS2.mul_left 6)).add (hS1.mul_left 4)).add hS0).mul_left r
    have hfn : (fun n : ℕ =>
          r * (4 * ((n : ℝ) ^ 3 * r ^ n) + 6 * ((n : ℝ) ^ 2 * r ^ n)
               + 4 * ((n : ℝ) ^ 1 * r ^ n) + r ^ n)) =
        (fun n : ℕ => ((n + 1 : ℝ) ^ 4 - (n : ℝ) ^ 4) * r ^ (n + 1)) := by
      ext n; ring
    rw [hfn] at h
    convert h using 1
    field_simp [h1mr]; ring
  exact ⟨by simpa only [pow_one] using hS1, hS4⟩

-- ============================================================================
-- Target 13 (Pillar I): Coupled 2-Frequency (φ, √2) Diophantine & Melnikov Overlap
-- ============================================================================

public theorem p18_coupled_bryuno_diophantine_and_melnikov_overlap_real
    (k1 k2 : ℤ) (hnz : k1 ≠ 0 ∨ k2 ≠ 0) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    (1 / (2 * phi * ((|k1| + |k2| : ℤ) : ℝ) ^ 3) ≤ |(k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2|)
    ∧ HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2)
    ∧ HasSum (fun n : ℕ => (n : ℝ) ^ 4 * r ^ n)
        (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) := by
  intro phi
  obtain ⟨hS1, hS4⟩ := hasSum_eulerian_series hr0 hr1
  refine ⟨?_, hS1, hS4⟩
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by
    have h : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [hsq5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hsqrt5_lt : Real.sqrt 5 < 5 / 2 := by
    have h : (Real.sqrt 5) ^ 2 < (5 / 2 : ℝ) ^ 2 := by rw [hsq5]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    have h : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
    have h : (Real.sqrt 2) ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [hsq2]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hphi_gt : (3 / 2 : ℝ) < phi := by dsimp [phi]; linarith
  have hphi_gt_s2 : Real.sqrt 2 < phi := by linarith
  have hphi_bar_bound : |1 - phi| < Real.sqrt 2 := by
    have h1 : 1 - phi = (1 - Real.sqrt 5) / 2 := by dsimp [phi]; ring
    rw [h1, abs_lt]
    constructor <;> linarith
  -- Exact Galois norm identity over ℝ:
  -- (k1 φ + k2 √2)(k1 φ - k2 √2)(k1 (1-φ) + k2 √2)(k1 (1-φ) - k2 √2) = k1^4 - 6 k1^2 k2^2 + 4 k2^4
  have hnorm_id :
      ((k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2)
      * ((k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2)
      * ((k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2)
      * ((k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2)
      = ((k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4 : ℤ) : ℝ) := by
    have hphi_sq : phi ^ 2 = phi + 1 := by
      dsimp [phi]
      nlinarith [hsq5]
    have hphi_prod : phi * (1 - phi) = -1 := by linarith
    push_cast
    calc
      ((k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2)
        * ((k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2)
        * ((k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2)
        * ((k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2)
          = ((k1 : ℝ) ^ 2 * phi ^ 2 - (k2 : ℝ) ^ 2 * Real.sqrt 2 ^ 2)
            * ((k1 : ℝ) ^ 2 * (1 - phi) ^ 2 - (k2 : ℝ) ^ 2 * Real.sqrt 2 ^ 2) := by ring
      _ = ((k1 : ℝ) ^ 2 * (phi + 1) - (k2 : ℝ) ^ 2 * 2)
            * ((k1 : ℝ) ^ 2 * (2 - phi) - (k2 : ℝ) ^ 2 * 2) := by
          rw [hsq2, hphi_sq]
          have h1mp : (1 - phi) ^ 2 = 2 - phi := by linarith
          rw [h1mp]
      _ = (k1 : ℝ) ^ 4 * ((phi + 1) * (2 - phi))
            - 2 * (k1 : ℝ) ^ 2 * (k2 : ℝ) ^ 2 * ((phi + 1) + (2 - phi))
            + 4 * (k2 : ℝ) ^ 4 := by ring
      _ = (k1 : ℝ) ^ 4 - 6 * (k1 : ℝ) ^ 2 * (k2 : ℝ) ^ 2 + 4 * (k2 : ℝ) ^ 4 := by
          have hmul : (phi + 1) * (2 - phi) = 1 := by linarith [hphi_sq]
          rw [hmul]
          ring
  have hnorm_ge1 : (1 : ℝ) ≤ |((k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4 : ℤ) : ℝ)| := by
    have hne : k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4 ≠ 0 :=
      int_biquadratic_norm_ne_zero k1 k2 hnz
    have habs_int : (1 : ℤ) ≤ |k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4| :=
      Int.one_le_abs hne
    exact_mod_cast habs_int
  let L : ℝ := ((|k1| + |k2| : ℤ) : ℝ)
  have hL_eq : L = |(k1 : ℝ)| + |(k2 : ℝ)| := by
    dsimp [L]; push_cast; rfl
  have hL_pos : 0 < L := by
    have hpos_z : (0 : ℤ) < |k1| + |k2| := by
      rcases hnz with h1 | h2
      · have := abs_pos.mpr h1; have := abs_nonneg k2; omega
      · have := abs_pos.mpr h2; have := abs_nonneg k1; omega
    dsimp [L]
    exact_mod_cast hpos_z
  have hc1 : |(k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2| ≤ phi * L := by
    calc
      |(k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2|
          ≤ |(k1 : ℝ) * phi| + |(k2 : ℝ) * Real.sqrt 2| := abs_sub _ _
      _ = |(k1 : ℝ)| * |phi| + |(k2 : ℝ)| * |Real.sqrt 2| := by rw [abs_mul, abs_mul]
      _ = |(k1 : ℝ)| * phi + |(k2 : ℝ)| * Real.sqrt 2 := by
          rw [abs_of_pos (by linarith : 0 < phi), abs_of_pos (by linarith : 0 < Real.sqrt 2)]
      _ ≤ |(k1 : ℝ)| * phi + |(k2 : ℝ)| * phi := by
          gcongr
      _ = phi * L := by rw [hL_eq]; ring
  have hc2 : |(k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2| ≤ Real.sqrt 2 * L := by
    calc
      |(k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2|
          ≤ |(k1 : ℝ) * (1 - phi)| + |(k2 : ℝ) * Real.sqrt 2| := abs_add_le _ _
      _ = |(k1 : ℝ)| * |1 - phi| + |(k2 : ℝ)| * |Real.sqrt 2| := by rw [abs_mul, abs_mul]
      _ = |(k1 : ℝ)| * |1 - phi| + |(k2 : ℝ)| * Real.sqrt 2 := by
          rw [abs_of_pos (by linarith : 0 < Real.sqrt 2)]
      _ ≤ |(k1 : ℝ)| * Real.sqrt 2 + |(k2 : ℝ)| * Real.sqrt 2 := by
          gcongr
      _ = Real.sqrt 2 * L := by rw [hL_eq]; ring
  have hc3 : |(k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2| ≤ Real.sqrt 2 * L := by
    calc
      |(k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2|
          ≤ |(k1 : ℝ) * (1 - phi)| + |(k2 : ℝ) * Real.sqrt 2| := abs_sub _ _
      _ = |(k1 : ℝ)| * |1 - phi| + |(k2 : ℝ)| * |Real.sqrt 2| := by rw [abs_mul, abs_mul]
      _ = |(k1 : ℝ)| * |1 - phi| + |(k2 : ℝ)| * Real.sqrt 2 := by
          rw [abs_of_pos (by linarith : 0 < Real.sqrt 2)]
      _ ≤ |(k1 : ℝ)| * Real.sqrt 2 + |(k2 : ℝ)| * Real.sqrt 2 := by
          gcongr
      _ = Real.sqrt 2 * L := by rw [hL_eq]; ring
  have hprod_bound :
      |(k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2|
        * |(k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2|
        * |(k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2|
      ≤ 2 * phi * L ^ 3 := by
    have h12 : |(k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2|
        * |(k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2|
        ≤ (phi * L) * (Real.sqrt 2 * L) :=
      mul_le_mul hc1 hc2 (abs_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 hc3 (abs_nonneg _) (by positivity)
    have hrhs : (phi * L) * (Real.sqrt 2 * L) * (Real.sqrt 2 * L) = 2 * phi * L ^ 3 := by
      calc
        (phi * L) * (Real.sqrt 2 * L) * (Real.sqrt 2 * L)
            = Real.sqrt 2 ^ 2 * phi * L ^ 3 := by ring
        _ = 2 * phi * L ^ 3 := by rw [hsq2]
    linarith
  have hden_pos : 0 < 2 * phi * L ^ 3 := by positivity
  rw [div_le_iff₀ hden_pos]
  have h1le : (1 : ℝ) ≤ |(k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2|
      * (|(k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2|
          * |(k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2|
          * |(k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2|) := by
    have habs_mul :
        |(k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2|
          * (|(k1 : ℝ) * phi - (k2 : ℝ) * Real.sqrt 2|
              * |(k1 : ℝ) * (1 - phi) + (k2 : ℝ) * Real.sqrt 2|
              * |(k1 : ℝ) * (1 - phi) - (k2 : ℝ) * Real.sqrt 2|)
        = |((k1 ^ 4 - 6 * k1 ^ 2 * k2 ^ 2 + 4 * k2 ^ 4 : ℤ) : ℝ)| := by
      rw [← hnorm_id, abs_mul, abs_mul, abs_mul]
      ring
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left hprod_bound
    (abs_nonneg ((k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2))
  linarith

-- ============================================================================
-- Target 14 (Pillar II): Exact S³ Sobolev Constant, Near-Helical Cone, & Riccati Blowup
-- ============================================================================

public theorem p18_near_helical_s3_sobolev_cone_and_riccati_blowup_real
    (nu w0 sigma y0 t : ℝ)
    (hnu : 0 < nu) (hw0 : 0 < w0)
    (hcone : sigma < nu / (Real.sqrt ((15 - Real.pi ^ 2) / 270) * w0))
    (hy0 : 2 * nu < y0)
    (ht_lt : t < (1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu))) :
    HasSum (fun k : ℕ => (((k + 2 : ℝ) ^ 2 - 1) / ((3 * Real.pi ^ 2) * (k + 2 : ℝ) ^ 4)))
        ((15 - Real.pi ^ 2) / 270)
    ∧ (0 < (15 - Real.pi ^ 2) / 270)
    ∧ (0 < 8 * (nu - Real.sqrt ((15 - Real.pi ^ 2) / 270) * sigma * w0))
    ∧ (let ySol : ℝ → ℝ := fun s => 2 * nu * y0 / (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * s))
       let tStar : ℝ := (1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu))
       0 < tStar
       ∧ ySol 0 = y0
       ∧ (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * tStar) = 0)
       ∧ HasDerivAt ySol ((ySol t) ^ 2 - 2 * nu * ySol t) t) := by
  -- 1. Exact S^3 coexact 1-form spectral Sobolev constant via hasSum_zeta_two & hasSum_zeta_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hcs3_pos : 0 < (15 - Real.pi ^ 2) / 270 := by
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith
    linarith
  have hseries : HasSum
      (fun k : ℕ => (((k + 2 : ℝ) ^ 2 - 1) / ((3 * Real.pi ^ 2) * (k + 2 : ℝ) ^ 4)))
      ((15 - Real.pi ^ 2) / 270) := by
    have hdiff : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 - (1 : ℝ) / (n : ℝ) ^ 4)
        (Real.pi ^ 2 / 6 - Real.pi ^ 4 / 90) :=
      hasSum_zeta_two.sub hasSum_zeta_four
    have hshift := (hasSum_nat_add_iff' 2
      (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 - (1 : ℝ) / (n : ℝ) ^ 4)).mpr hdiff
    have h01 : ∑ i ∈ Finset.range 2, ((1 : ℝ) / (i : ℝ) ^ 2 - (1 : ℝ) / (i : ℝ) ^ 4) = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, sub_zero] at hshift
    have hscaled := hshift.mul_left (1 / (3 * Real.pi ^ 2))
    have hfn :
        (fun k : ℕ => (1 / (3 * Real.pi ^ 2)) *
          ((1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 4))
        = (fun k : ℕ => (((k + 2 : ℝ) ^ 2 - 1) / ((3 * Real.pi ^ 2) * (k + 2 : ℝ) ^ 4))) := by
      ext k
      have hk_ne : ((k : ℝ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp [hk_ne, hpi_pos.ne']
    rw [hfn] at hscaled
    convert hscaled using 1
    field_simp [hpi_pos.ne']
    ring
  -- 2. Near-helical cone strictly positive dissipation rate
  have hcs3_sqrt_pos : 0 < Real.sqrt ((15 - Real.pi ^ 2) / 270) := Real.sqrt_pos.mpr hcs3_pos
  have hcw_pos : 0 < Real.sqrt ((15 - Real.pi ^ 2) / 270) * w0 := mul_pos hcs3_sqrt_pos hw0
  have hrate_pos : 0 < 8 * (nu - Real.sqrt ((15 - Real.pi ^ 2) / 270) * sigma * w0) := by
    have hmul : sigma * (Real.sqrt ((15 - Real.pi ^ 2) / 270) * w0) < nu :=
      (lt_div_iff₀ hcw_pos).mp hcone
    nlinarith
  -- 3. Supercritical Riccati ODE blowup y' = y^2 - 2 nu y
  refine ⟨hseries, hcs3_pos, hrate_pos, ?_⟩
  dsimp only
  have hdiff_pos : 0 < y0 - 2 * nu := by linarith
  have hy0_pos : 0 < y0 := by linarith
  have hratio_gt1 : 1 < y0 / (y0 - 2 * nu) := (one_lt_div hdiff_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log (y0 / (y0 - 2 * nu)) := Real.log_pos hratio_gt1
  have htStar_pos : 0 < (1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu)) := by positivity
  have hySol0 : 2 * nu * y0 / (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * 0)) = y0 := by
    simp only [mul_zero, Real.exp_zero, mul_one]
    have h2nu_ne : 2 * nu ≠ 0 := by linarith
    field_simp [h2nu_ne]
    ring
  have hden_star :
      y0 - (y0 - 2 * nu) * Real.exp (2 * nu * ((1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu))))
      = 0 := by
    have h2nu_ne : 2 * nu ≠ 0 := by linarith
    have hexp_arg :
        2 * nu * ((1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu))) = Real.log (y0 / (y0 - 2 * nu)) := by
      field_simp [h2nu_ne]
    rw [hexp_arg, Real.exp_log (div_pos hy0_pos hdiff_pos)]
    field_simp [hdiff_pos.ne']
    ring
  have hden_t_pos : 0 < y0 - (y0 - 2 * nu) * Real.exp (2 * nu * t) := by
    have h2nut_lt : 2 * nu * t < Real.log (y0 / (y0 - 2 * nu)) := by
      have h2nu_pos : 0 < 2 * nu := by linarith
      have hmul := mul_lt_mul_of_pos_left ht_lt h2nu_pos
      have h2nu_ne : 2 * nu ≠ 0 := by linarith
      have hsimp : 2 * nu * ((1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu)))
          = Real.log (y0 / (y0 - 2 * nu)) := by field_simp [h2nu_ne]
      linarith
    have hexp_lt : Real.exp (2 * nu * t) < y0 / (y0 - 2 * nu) := by
      calc
        Real.exp (2 * nu * t) < Real.exp (Real.log (y0 / (y0 - 2 * nu))) :=
          Real.exp_lt_exp.mpr h2nut_lt
        _ = y0 / (y0 - 2 * nu) := Real.exp_log (div_pos hy0_pos hdiff_pos)
    have hmul := (lt_div_iff₀ hdiff_pos).mp hexp_lt
    linarith
  have hderiv : HasDerivAt (fun s => 2 * nu * y0 / (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * s)))
      ((2 * nu * y0 / (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * t))) ^ 2
        - 2 * nu * (2 * nu * y0 / (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * t)))) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * nu * s) (2 * nu) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * nu)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (2 * nu * s))
        (Real.exp (2 * nu * t) * (2 * nu)) t := hlin.exp
    have hden : HasDerivAt (fun s : ℝ => y0 - (y0 - 2 * nu) * Real.exp (2 * nu * s))
        (-((y0 - 2 * nu) * (Real.exp (2 * nu * t) * (2 * nu)))) t :=
      (hexp.const_mul (y0 - 2 * nu)).const_sub y0
    have hquot := (hasDerivAt_const t (2 * nu * y0)).div hden hden_t_pos.ne'
    convert hquot using 1
    field_simp [hden_t_pos.ne']
    ring
  exact ⟨htStar_pos, hySol0, hden_star, hderiv⟩

-- ============================================================================
-- Target 15 (Pillar III): Schur Partial Correlation & Resurgent Horizon Gluing
-- ============================================================================

public theorem p18_schur_partial_corr_escoufier_and_resurgent_gluing_real
    (a b c A cLog sInst gS r delta : ℝ)
    (ha : |a| < 1) (hb : |b| < 1)
    (hdet : 0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c)
    (hA : 0 < A) (hSen : 0 < A + 4 * cLog)
    (hsInst : 0 < sInst) (hgS : 0 < gS)
    (hr : r ≠ 0) (hdelta : delta ≠ 0) :
    (|(c - a * b) / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))| < 1)
    ∧ (0 < Real.exp (-2 * sInst / gS ^ 2)
      ∧ Real.exp (-2 * sInst / gS ^ 2) < Real.exp (-sInst / gS ^ 2)
      ∧ Real.exp (-sInst / gS ^ 2) < 1)
    ∧ (HasDerivAt (fun x : ℝ => x / 4 + cLog * Real.log x) ((A + 4 * cLog) / (4 * A)) A
      ∧ 0 < (A + 4 * cLog) / (4 * A))
    ∧ (0 < Complex.normSq (1 - (r : ℂ) * (1 + (delta : ℂ) * Complex.I))) := by
  have ha2 : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
  have hb2 : b ^ 2 < 1 := by nlinarith [abs_lt.mp hb]
  have hprod_pos : 0 < (1 - a ^ 2) * (1 - b ^ 2) := mul_pos (by linarith) (by linarith)
  have hschur : (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 =
      1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c := by ring
  have hsq_lt : (c - a * b) ^ 2 < (1 - a ^ 2) * (1 - b ^ 2) := by linarith
  have hpart_lt : |(c - a * b) / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))| < 1 := by
    have hsqrt_pos : 0 < Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2)) := Real.sqrt_pos.mpr hprod_pos
    rw [abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
    have h1 : |c - a * b| ^ 2 < (Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hprod_pos.le]
      exact hsq_lt
    nlinarith [abs_nonneg (c - a * b)]
  have hinst : 0 < Real.exp (-2 * sInst / gS ^ 2)
      ∧ Real.exp (-2 * sInst / gS ^ 2) < Real.exp (-sInst / gS ^ 2)
      ∧ Real.exp (-sInst / gS ^ 2) < 1 := by
    have hg2 : 0 < gS ^ 2 := sq_pos_of_pos hgS
    have hratio : 0 < sInst / gS ^ 2 := div_pos hsInst hg2
    refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr ?_, Real.exp_lt_one_iff.mpr ?_⟩
    · have : -2 * sInst / gS ^ 2 = -2 * (sInst / gS ^ 2) := by ring
      have : -sInst / gS ^ 2 = -(sInst / gS ^ 2) := by ring
      linarith
    · have : -sInst / gS ^ 2 = -(sInst / gS ^ 2) := by ring
      linarith
  have hsen_deriv : HasDerivAt (fun x : ℝ => x / 4 + cLog * Real.log x)
      ((A + 4 * cLog) / (4 * A)) A := by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) A := by
      simpa using (hasDerivAt_id A).div_const 4
    have h2 : HasDerivAt (fun x : ℝ => cLog * Real.log x) (cLog * A⁻¹) A :=
      (Real.hasDerivAt_log hA.ne').const_mul cLog
    convert h1.add h2 using 1
    field_simp [hA.ne']
  have hsen_pos : 0 < (A + 4 * cLog) / (4 * A) := div_pos hSen (by linarith)
  have hcontour : 0 < Complex.normSq (1 - (r : ℂ) * (1 + (delta : ℂ) * Complex.I)) := by
    have hre : (1 - (r : ℂ) * (1 + (delta : ℂ) * Complex.I)).re = 1 - r := by simp
    have him : (1 - (r : ℂ) * (1 + (delta : ℂ) * Complex.I)).im = -(r * delta) := by simp
    rw [Complex.normSq_apply, hre, him]
    have hsq1 : 0 ≤ (1 - r) * (1 - r) := mul_self_nonneg (1 - r)
    have hsq2 : 0 < (-(r * delta)) * (-(r * delta)) := by
      have hrd : r * delta ≠ 0 := mul_ne_zero hr hdelta
      have hrew : (-(r * delta)) * (-(r * delta)) = (r * delta) ^ 2 := by ring
      rw [hrew]
      exact sq_pos_of_ne_zero hrd
    linarith
  exact ⟨hpart_lt, hinst, ⟨hsen_deriv, hsen_pos⟩, hcontour⟩

-- ============================================================================
-- Target 16 (Pillar IV): 3D Bethe Percolation Threshold & Volterra–Poncelet ODE
-- ============================================================================

public theorem p18_bethe_percolation_threshold_and_volterra_ode_real
    (zc : ℕ) (hzc : 3 ≤ zc) (p k alpha gamma aEff c1 c2 z : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 0 < k) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hwave : (2 * k - alpha) ^ 2 < 8 * gamma) :
    let m := zc - 1
    let pc : ℝ := 1 / ((zc : ℝ) - 1)
    (p ≤ pc → ∀ q : ℝ, 0 ≤ q → q < 1 → (1 - p) + p * q ^ m ≠ q)
    ∧ (pc < p → ∃ q ∈ Set.Ioo (0 : ℝ) 1, (1 - p) + p * q ^ m = q ∧ 0 < 1 - q ^ zc)
    ∧ (let sigma : ℝ := (2 * k + alpha) / 2
       let omega : ℝ := Real.sqrt (8 * gamma - (2 * k - alpha) ^ 2) / 2
       let qEq : ℝ := -alpha * aEff / (k * alpha + gamma)
       let qSol : ℝ → ℝ := fun s =>
         qEq + Real.exp (-sigma * s) * (c1 * Real.cos (omega * s) + c2 * Real.sin (omega * s))
       let dqSol : ℝ → ℝ := fun s =>
         Real.exp (-sigma * s) *
           ((-sigma * c1 + omega * c2) * Real.cos (omega * s)
            + (-sigma * c2 - omega * c1) * Real.sin (omega * s))
       HasDerivAt qSol (dqSol z) z
       ∧ HasDerivAt dqSol
           (-(2 * k + alpha) * dqSol z - 2 * (k * alpha + gamma) * qSol z - 2 * alpha * aEff) z) := by
  intro m pc
  have hm_ge2 : 2 ≤ m := by omega
  have hm_cast : (m : ℝ) = (zc : ℝ) - 1 := by
    dsimp [m]
    have h1 : 1 ≤ zc := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  -- Geometric sum factorization over ℝ: (1 - p) + p * q^m - q = (1 - q) * (1 - p * ∑_{j < m} q^j)
  have hfact : ∀ q : ℝ,
      (1 - p) + p * q ^ m - q = (1 - q) * (1 - p * ∑ j ∈ Finset.range m, q ^ j) := by
    intro q
    have hgeom : (1 - q) * ∑ j ∈ Finset.range m, q ^ j = 1 - q ^ m := by
      have h := geom_sum_mul q m
      linarith
    calc
      (1 - p) + p * q ^ m - q = (1 - q) - p * (1 - q ^ m) := by ring
      _ = (1 - q) - p * ((1 - q) * ∑ j ∈ Finset.range m, q ^ j) := by rw [← hgeom]
      _ = (1 - q) * (1 - p * ∑ j ∈ Finset.range m, q ^ j) := by ring
  refine ⟨?_, ?_, ?_⟩
  · -- Subcritical p ≤ 1/(zc - 1): no root q ∈ [0, 1)
    intro hp_sub q hq0 hq1 heq
    have hsub0 : (1 - p) + p * q ^ m - q = 0 := sub_eq_zero.mpr heq
    rw [hfact q] at hsub0
    have h1mq_pos : 0 < 1 - q := by linarith
    have hsum_lt : ∑ j ∈ Finset.range m, q ^ j < (m : ℝ) := by
      have h1in : 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      have hlt_one : q ^ 1 < (1 : ℝ) := by simpa using hq1
      have hle_all : ∀ j ∈ Finset.range m, q ^ j ≤ (1 : ℝ) := fun j _ => pow_le_one₀ hq0 hq1.le
      calc
        ∑ j ∈ Finset.range m, q ^ j
            < ∑ _j ∈ Finset.range m, (1 : ℝ) :=
          Finset.sum_lt_sum hle_all ⟨1, h1in, hlt_one⟩
        _ = (m : ℝ) := by simp
    have hpm_le1 : p * (m : ℝ) ≤ 1 := by
      have hle : p ≤ 1 / (m : ℝ) := by simpa [pc, hm_cast] using hp_sub
      exact (le_div_iff₀ hm_pos).mp hle
    have hfac_pos : 0 < 1 - p * ∑ j ∈ Finset.range m, q ^ j := by
      have hpm_lt : p * ∑ j ∈ Finset.range m, q ^ j < p * (m : ℝ) :=
        mul_lt_mul_of_pos_left hsum_lt hp0
      linarith
    have hpos : 0 < (1 - q) * (1 - p * ∑ j ∈ Finset.range m, q ^ j) := mul_pos h1mq_pos hfac_pos
    linarith
  · -- Supercritical 1/(zc - 1) < p < 1: IVT gives q ∈ (0, 1) with g_p(q) = q and P_∞(p) = 1 - q^zc > 0
    intro hp_sup
    let h : ℝ → ℝ := fun q => 1 - p * ∑ j ∈ Finset.range m, q ^ j
    have hcont : ContinuousOn h (Set.Icc 0 1) := by
      have hc : Continuous h := by
        dsimp [h]
        continuity
      exact hc.continuousOn
    have hh0 : 0 < h 0 := by
      have hsum0 : ∑ j ∈ Finset.range m, (0 : ℝ) ^ j = 1 := by
        obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [hk_eq, Finset.sum_range_succ']
        simp [zero_pow (Nat.succ_ne_zero _)]
      dsimp [h]
      rw [hsum0]
      linarith
    have hh1 : h 1 < 0 := by
      have hsum1 : ∑ j ∈ Finset.range m, (1 : ℝ) ^ j = (m : ℝ) := by simp
      dsimp [h]
      rw [hsum1]
      have hgt : 1 / (m : ℝ) < p := by simpa [pc, hm_cast] using hp_sup
      have hpm : 1 < p * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hgt
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (h 1) (h 0) := ⟨hh1.le, hh0.le⟩
    obtain ⟨q, hq_icc, hq_zero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont h0_mem
    have hq_ne0 : q ≠ 0 := by intro h0; subst h0; linarith
    have hq_ne1 : q ≠ 1 := by intro h1; subst h1; linarith
    have hq_oo : q ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hq_icc.1 (Ne.symm hq_ne0), lt_of_le_of_ne hq_icc.2 hq_ne1⟩
    have hfix : (1 - p) + p * q ^ m = q := by
      have hsub0 : (1 - p) + p * q ^ m - q = 0 := by
        rw [hfact q]
        dsimp [h] at hq_zero
        rw [hq_zero, mul_zero]
      linarith
    have hpinf : 0 < 1 - q ^ zc := by
      have hqzc_lt : q ^ zc < 1 := pow_lt_one₀ hq_oo.1.le hq_oo.2 (by omega)
      linarith
    exact ⟨q, hq_oo, hfix, hpinf⟩
  · -- Volterra–Poncelet damped oscillatory ODE HasDerivAt verification
    dsimp only
    let sigma : ℝ := (2 * k + alpha) / 2
    let omega : ℝ := Real.sqrt (8 * gamma - (2 * k - alpha) ^ 2) / 2
    let qEq : ℝ := -alpha * aEff / (k * alpha + gamma)
    have hka_pos : 0 < k * alpha + gamma := by positivity
    have hom_sq : omega ^ 2 = (8 * gamma - (2 * k - alpha) ^ 2) / 4 := by
      dsimp [omega]
      rw [div_pow, Real.sq_sqrt (by linarith)]
      norm_num
    have hchar : sigma ^ 2 + omega ^ 2 = 2 * (k * alpha + gamma) := by
      rw [hom_sq]; dsimp [sigma]; ring
    have hlin_s : HasDerivAt (fun s : ℝ => -sigma * s) (-sigma) z := by
      simpa using (hasDerivAt_id z).const_mul (-sigma)
    have hexp_d : HasDerivAt (fun s : ℝ => Real.exp (-sigma * s))
        (Real.exp (-sigma * z) * (-sigma)) z := hlin_s.exp
    have hlin_w : HasDerivAt (fun s : ℝ => omega * s) omega z := by
      simpa using (hasDerivAt_id z).const_mul omega
    have hcos_d : HasDerivAt (fun s : ℝ => Real.cos (omega * s))
        (-Real.sin (omega * z) * omega) z := hlin_w.cos
    have hsin_d : HasDerivAt (fun s : ℝ => Real.sin (omega * s))
        (Real.cos (omega * z) * omega) z := hlin_w.sin
    have hd1 : HasDerivAt
        (fun s => qEq + Real.exp (-sigma * s) * (c1 * Real.cos (omega * s) + c2 * Real.sin (omega * s)))
        (Real.exp (-sigma * z) *
          ((-sigma * c1 + omega * c2) * Real.cos (omega * z)
            + (-sigma * c2 - omega * c1) * Real.sin (omega * z))) z := by
      have hcomb : HasDerivAt
          (fun s => c1 * Real.cos (omega * s) + c2 * Real.sin (omega * s))
          (c1 * (-Real.sin (omega * z) * omega) + c2 * (Real.cos (omega * z) * omega)) z :=
        (hcos_d.const_mul c1).add (hsin_d.const_mul c2)
      have hprod := hexp_d.mul hcomb
      have hadd := hprod.const_add qEq
      exact hadd.congr_deriv (by ring)
    have hd2 : HasDerivAt
        (fun s => Real.exp (-sigma * s) *
          ((-sigma * c1 + omega * c2) * Real.cos (omega * s)
            + (-sigma * c2 - omega * c1) * Real.sin (omega * s)))
        (-(2 * k + alpha) *
            (Real.exp (-sigma * z) *
              ((-sigma * c1 + omega * c2) * Real.cos (omega * z)
                + (-sigma * c2 - omega * c1) * Real.sin (omega * z)))
          - 2 * (k * alpha + gamma) *
            (qEq + Real.exp (-sigma * z) * (c1 * Real.cos (omega * z) + c2 * Real.sin (omega * z)))
          - 2 * alpha * aEff) z := by
      let a1 := -sigma * c1 + omega * c2
      let a2 := -sigma * c2 - omega * c1
      have hcomb : HasDerivAt
          (fun s => a1 * Real.cos (omega * s) + a2 * Real.sin (omega * s))
          (a1 * (-Real.sin (omega * z) * omega) + a2 * (Real.cos (omega * z) * omega)) z :=
        (hcos_d.const_mul a1).add (hsin_d.const_mul a2)
      have hprod := hexp_d.mul hcomb
      have hqeq_mul : 2 * (k * alpha + gamma) * qEq = -2 * alpha * aEff := by
        dsimp [qEq]
        field_simp [hka_pos.ne']
      have h2sig : 2 * sigma = 2 * k + alpha := by dsimp [sigma]; ring
      refine hprod.congr_deriv ?_
      dsimp [a1, a2]
      calc
        Real.exp (-sigma * z) * (-sigma) *
            ((-sigma * c1 + omega * c2) * Real.cos (omega * z) +
              (-sigma * c2 - omega * c1) * Real.sin (omega * z))
          + Real.exp (-sigma * z) *
            ((-sigma * c1 + omega * c2) * (-Real.sin (omega * z) * omega) +
              (-sigma * c2 - omega * c1) * (Real.cos (omega * z) * omega))
            = -(2 * sigma) *
                (Real.exp (-sigma * z) *
                  ((-sigma * c1 + omega * c2) * Real.cos (omega * z)
                    + (-sigma * c2 - omega * c1) * Real.sin (omega * z)))
              - (sigma ^ 2 + omega ^ 2) *
                (Real.exp (-sigma * z) * (c1 * Real.cos (omega * z) + c2 * Real.sin (omega * z))) := by
              ring
        _ = -(2 * k + alpha) *
              (Real.exp (-sigma * z) *
                ((-sigma * c1 + omega * c2) * Real.cos (omega * z)
                  + (-sigma * c2 - omega * c1) * Real.sin (omega * z)))
            - 2 * (k * alpha + gamma) *
              (qEq + Real.exp (-sigma * z) * (c1 * Real.cos (omega * z) + c2 * Real.sin (omega * z)))
            - 2 * alpha * aEff := by
              rw [h2sig, hchar]
              linarith [hqeq_mul]
    exact ⟨hd1, hd2⟩

-- ============================================================================
-- Target 17 (Pillar V): 3×3 Log-Cholesky Matrix.det, Cancellation-Free Identities,
-- Unimodal Log-Det Coupling, & Certified Interval Branch-and-Bound over ℝ
-- ============================================================================

public theorem p18_log_cholesky_det_cancellation_free_and_certified_bnb_real
    (a b c d e f v0 v1 vs0 vs1 vt0 vt1 r0 r1 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hv0 : 0 < v0) (hv1 : 0 < v1) (hvs0 : 0 < vs0) (hvs1 : 0 < vs1) (hvt0 : 0 < vt0) (hvt1 : 0 < vt1) :
    -- 1. Universal 3x3 Log-Cholesky Matrix.det(L * Lᵀ) = (a * b * c)^2 > 0 & missing-data SOS minor
    (Matrix.det (logCholeskyL3 a b c d e f * (logCholeskyL3 a b c d e f).transpose) = (a * b * c) ^ 2
      ∧ 0 < (a * b * c) ^ 2
      ∧ (d ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2 + c ^ 2) - (d * e + b * f) ^ 2
          = (d * f - b * e) ^ 2 + (d * c) ^ 2 + (b * c) ^ 2)
    -- 2. Cancellation-free 2x2 diagonal-V determinant, SOS quadratic, cross-study Psi, & W_s*(a,d)
    ∧ ((v0 + a ^ 2) * (v1 + b ^ 2 + d ^ 2) - (a * d) ^ 2
          = v0 * v1 + v0 * (b ^ 2 + d ^ 2) + v1 * a ^ 2 + a ^ 2 * b ^ 2
      ∧ 0 < (v0 + a ^ 2) * (v1 + b ^ 2 + d ^ 2) - (a * d) ^ 2
      ∧ 0 ≤ (v1 + b ^ 2 + d ^ 2) * r0 ^ 2 - 2 * a * d * r0 * r1 + (v0 + a ^ 2) * r1 ^ 2
      ∧ (vs1 + b ^ 2 + d ^ 2) * (vt0 + a ^ 2) + (vt1 + b ^ 2 + d ^ 2) * (vs0 + a ^ 2) - 2 * (a * d) ^ 2
          = vs1 * vt0 + vt1 * vs0 + (vs1 + vt1) * a ^ 2 + (vs0 + vt0) * (b ^ 2 + d ^ 2) + 2 * a ^ 2 * b ^ 2
      ∧ 0 < (vs1 + b ^ 2 + d ^ 2) * (vt0 + a ^ 2) + (vt1 + b ^ 2 + d ^ 2) * (vs0 + a ^ 2) - 2 * (a * d) ^ 2)
    -- 3. Exact unimodal log-determinant / quadratic coupling lower bound over ℝ
    ∧ (∀ n S D : ℝ, 0 < n → 0 < S → 0 < D →
        n * (Real.log (S / n) + 1) ≤ n * Real.log D + S / D)
    -- 4. Universal Finset Moore–Skelboe certified interval Branch-and-Bound global optimality over ℝ
    ∧ (∀ (α β : Type) (obj : α → ℝ) (dom : α → Prop)
        (boxMem : β → α → Prop) (boxUb : β → ℝ)
        (pruned active : Finset β) (bestLB globalUB : ℝ),
        bestLB ≤ globalUB →
        (∀ x, dom x → ∃ box, (box ∈ pruned ∨ box ∈ active) ∧ boxMem box x) →
        (∀ box ∈ pruned, (∀ x, boxMem box x → obj x ≤ boxUb box) ∧ boxUb box < bestLB) →
        (∀ box ∈ active, (∀ x, boxMem box x → obj x ≤ boxUb box) ∧ boxUb box ≤ globalUB) →
        (∀ x, dom x → obj x ≤ globalUB)
          ∧ (∀ box ∈ pruned, ∀ x, boxMem box x → obj x < bestLB))
    -- 5. Baumann (1988) optimal mean-value inequality over ℝ
    ∧ (∀ lo hi ctr x g glo ghi : ℝ,
        lo ≤ ctr → ctr ≤ hi → lo ≤ x → x ≤ hi → glo ≤ g → g ≤ ghi →
        g * (x - ctr) ≤ max (max 0 (ghi * (hi - ctr))) (glo * (lo - ctr))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by positivity, by ring⟩
    rw [Matrix.det_mul, Matrix.det_transpose]
    have hdetL : Matrix.det (logCholeskyL3 a b c d e f) = a * b * c := by
      simp [logCholeskyL3, Matrix.det_fin_three]
    rw [hdetL]
    ring
  · refine ⟨by ring, ?_, ?_, by ring, ?_⟩
    · have hid : (v0 + a ^ 2) * (v1 + b ^ 2 + d ^ 2) - (a * d) ^ 2
          = v0 * v1 + v0 * (b ^ 2 + d ^ 2) + v1 * a ^ 2 + a ^ 2 * b ^ 2 := by ring
      rw [hid]
      positivity
    · have hid : (v1 + b ^ 2 + d ^ 2) * r0 ^ 2 - 2 * a * d * r0 * r1 + (v0 + a ^ 2) * r1 ^ 2
          = v1 * r0 ^ 2 + v0 * r1 ^ 2 + b ^ 2 * r0 ^ 2 + (d * r0 - a * r1) ^ 2 := by ring
      rw [hid]
      positivity
    · have hid : (vs1 + b ^ 2 + d ^ 2) * (vt0 + a ^ 2)
          + (vt1 + b ^ 2 + d ^ 2) * (vs0 + a ^ 2) - 2 * (a * d) ^ 2
          = vs1 * vt0 + vt1 * vs0 + (vs1 + vt1) * a ^ 2
            + (vs0 + vt0) * (b ^ 2 + d ^ 2) + 2 * a ^ 2 * b ^ 2 := by ring
      rw [hid]
      positivity
  · intro n S D hn hS hD
    have hratio : 0 < (S / n) / D := div_pos (div_pos hS hn) hD
    have hlog_le : Real.log ((S / n) / D) ≤ (S / n) / D - 1 :=
      Real.log_le_sub_one_of_pos hratio
    rw [Real.log_div (div_pos hS hn).ne' hD.ne'] at hlog_le
    have hmul := mul_le_mul_of_nonneg_left hlog_le hn.le
    have hsimp : n * ((S / n) / D - 1) = S / D - n := by
      field_simp [hn.ne', hD.ne']
    linarith
  · intro α β obj dom boxMem boxUb pruned active bestLB globalUB hlb hcov hpr hact
    constructor
    · intro x hx
      obtain ⟨box, hmem, hxb⟩ := hcov x hx
      rcases hmem with hp | ha'
      · have hbp := hpr box hp
        linarith [hbp.1 x hxb, hbp.2]
      · have hba := hact box ha'
        linarith [hba.1 x hxb, hba.2]
    · intro box hb x hxb
      have hbp := hpr box hb
      linarith [hbp.1 x hxb, hbp.2]
  · intro lo hi ctr x g glo ghi hlc hch hlx hxh hglo hghi
    rcases le_total ctr x with hcx | hxc
    · have hxc_nn : 0 ≤ x - ctr := by linarith
      have h1 : g * (x - ctr) ≤ ghi * (x - ctr) := mul_le_mul_of_nonneg_right hghi hxc_nn
      rcases le_total 0 ghi with hghi_nn | hghi_np
      · have h2 : ghi * (x - ctr) ≤ ghi * (hi - ctr) :=
          mul_le_mul_of_nonneg_left (by linarith) hghi_nn
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right 0 _) (le_max_left _ _))
      · have h2 : ghi * (x - ctr) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hghi_np hxc_nn
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left 0 _) (le_max_left _ _))
    · have hcx_nn : 0 ≤ ctr - x := by linarith
      have heq : g * (x - ctr) = (-g) * (ctr - x) := by ring
      have h1 : (-g) * (ctr - x) ≤ (-glo) * (ctr - x) :=
        mul_le_mul_of_nonneg_right (by linarith) hcx_nn
      rcases le_total 0 (-glo) with hng_nn | hng_np
      · have h2 : (-glo) * (ctr - x) ≤ (-glo) * (ctr - lo) :=
          mul_le_mul_of_nonneg_left (by linarith) hng_nn
        have heq2 : (-glo) * (ctr - lo) = glo * (lo - ctr) := by ring
        rw [heq]
        exact le_trans (le_trans h1 (heq2 ▸ h2)) (le_max_right _ _)
      · have h2 : (-glo) * (ctr - x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hng_np hcx_nn
        rw [heq]
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left 0 _) (le_max_left _ _))

end

end MorpheusP18
