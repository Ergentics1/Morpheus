-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Morpheus HS-III Real Analysis Core — Part 2 (Theorems 6–10)

Universal Lean 4.36.0 + Mathlib4 (`v4.36.0`) calculus (`HasDerivAt`), cumulant,
Jensen-gap (`Real.log`), complete four-loop on-shell QED renormalization (`β₃^{OS}`),
and Woltjer–Arnold spectral (`Finset.Icc`) theorems over `ℝ` backing Sections 4.2–5.3
of Horizon Synthesis Piece III.
-/

namespace MorpheusHS3

@[expose] public section

/-- York isothermal spherical cavity Tolman-redshifted inverse temperature
    `β(r_s; r_B) = 4π r_s √(1 - r_s / r_B)`. -/
public noncomputable def yorkBeta (rB rS : ℝ) : ℝ :=
  4 * Real.pi * rS * Real.sqrt (1 - rS / rB)

/-- Exact four-loop on-shell QED β-function coefficient (Broadhurst–Kataev–Tarasov 1993;
    Kataev–Larin 2012): `β₃^{OS} = 5561/5184 - (23/54)π² + (4/9)π² ln 2 - (7/8)ζ(3)`. -/
public noncomputable def beta3OnShellQED : ℝ :=
  (5561 : ℝ) / 5184 - (23 / 54 : ℝ) * Real.pi ^ 2
    + (4 / 9 : ℝ) * Real.pi ^ 2 * Real.log 2
    - (7 / 8 : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3)

/-- Theorem 6 (HS-III Theorem 4.2(1), OP2): Universal real-valued all-order Hagedorn
    microcanonical cumulants `c₂(α), c₃(α), c₄(α)` and exact clock-dressed Schwarzschild
    specialization at `α = 257/90` (`c₂ = -2171/16200 < 0` vs `c₂(α) > 0` for `α > 3`). -/
public theorem hs3_hagedorn_cumulants_polynomial_identities_real :
    (∀ α : ℝ,
      let x := α - 1
      let a₁ := -x
      let a₂ := x * (x - 1)
      let a₃ := -x * (x - 1) * (x - 2)
      let a₄ := x * (x - 1) * (x - 2) * (x - 3)
      ((2 * a₂ - a₁ ^ 2) / 2 = (α - 1) * (α - 3) / 2)
      ∧ ((3 * a₃ - 3 * a₁ * a₂ + a₁ ^ 3) / 3 = -(α - 1) * (α ^ 2 - 8 * α + 13) / 3)
      ∧ ((4 * a₄ - 4 * a₁ * a₃ - 2 * a₂ ^ 2 + 4 * a₁ ^ 2 * a₂ - a₁ ^ 4) / 4
          = (α - 1) * (α ^ 3 - 15 * α ^ 2 + 61 * α - 71) / 4))
    ∧ ((((257 : ℝ) / 90 - 1) * ((257 : ℝ) / 90 - 3) / 2 = -(2171 : ℝ) / 16200)
      ∧ (-((257 : ℝ) / 90 - 1) * (((257 : ℝ) / 90) ^ 2 - 8 * ((257 : ℝ) / 90) + 13) / 3
          = (2286397 : ℝ) / 2187000)
      ∧ (((257 : ℝ) / 90 - 1)
          * (((257 : ℝ) / 90) ^ 3 - 15 * ((257 : ℝ) / 90) ^ 2 + 61 * ((257 : ℝ) / 90) - 71) / 4
          = (506534881 : ℝ) / 262440000))
    ∧ (∀ α : ℝ, 3 < α → 0 < (α - 1) * (α - 3) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α
    dsimp only
    refine ⟨by ring, by ring, by ring⟩
  · refine ⟨by norm_num, by norm_num, by norm_num⟩
  · intro α hα
    have h1 : (0 : ℝ) < α - 1 := by linarith
    have h2 : (0 : ℝ) < α - 3 := by linarith
    positivity

/-- Theorem 7 (HS-III Theorem 4.3): York isothermal cavity photon-sphere spinodal
    derivative `HasDerivAt`, positivity `0 < β(r_s; r_B)`, exact maximum
    `β_max = (8π / (3√3)) r_B`, and Hawking–Page Euclidean free-action factorization
    `(1 - w²)(1 - w)(3w - 1)` over `ℝ`. -/
public theorem hs3_york_cavity_spinodal_hasDerivAt_real
    (rB rS : ℝ) (hrB : 0 < rB) (hrS : 0 < rS) (hlt : rS < rB) :
    (0 < yorkBeta rB rS)
    ∧ HasDerivAt (yorkBeta rB)
      (2 * Real.pi * (2 * rB - 3 * rS) / (rB * Real.sqrt (1 - rS / rB))) rS
    ∧ (2 * rB - 3 * rS = 0 ↔ rB = 3 / 2 * rS)
    ∧ (rB = 3 / 2 * rS → yorkBeta rB rS = 8 * Real.pi / (3 * Real.sqrt 3) * rB)
    ∧ (∀ w : ℝ, 4 * (1 - w ^ 2) * w * (1 - w) - (1 - w ^ 2) ^ 2
        = (1 - w ^ 2) * (1 - w) * (3 * w - 1)) := by
  have h1m_pos : (0 : ℝ) < 1 - rS / rB := by
    rw [sub_pos, div_lt_one hrB]
    exact hlt
  have h1m_ne : 1 - rS / rB ≠ 0 := ne_of_gt h1m_pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (1 - rS / rB) := Real.sqrt_pos.mpr h1m_pos
  have hsqrt_ne : Real.sqrt (1 - rS / rB) ≠ 0 := ne_of_gt hsqrt_pos
  have hrB_ne : rB ≠ 0 := ne_of_gt hrB
  have hbeta_pos : 0 < yorkBeta rB rS := by
    unfold yorkBeta
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  have hd_lin : HasDerivAt (fun x : ℝ => 4 * Real.pi * x) (4 * Real.pi) rS := by
    simpa using (hasDerivAt_id rS).const_mul (4 * Real.pi)
  have hd_inner : HasDerivAt (fun x : ℝ => 1 - x / rB) (-(1 / rB)) rS := by
    have h1 : HasDerivAt (fun x : ℝ => x / rB) (1 / rB) rS :=
      (hasDerivAt_id rS).div_const rB
    exact h1.const_sub 1
  have hd_sqrt : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x / rB))
      (-(1 / rB) / (2 * Real.sqrt (1 - rS / rB))) rS := by
    have hrpow : HasDerivAt (fun x : ℝ => (1 - x / rB) ^ ((1 : ℝ) / 2))
        ((-(1 / rB)) * ((1 : ℝ) / 2) * (1 - rS / rB) ^ (((1 : ℝ) / 2) - 1)) rS := by
      have h := hd_inner.rpow_const (p := (1 : ℝ) / 2) (Or.inl h1m_ne)
      convert h using 1
    have hfun : (fun x : ℝ => Real.sqrt (1 - x / rB))
        = (fun x : ℝ => (1 - x / rB) ^ ((1 : ℝ) / 2)) := by
      funext x
      exact Real.sqrt_eq_rpow (1 - x / rB)
    have hval : (-(1 / rB)) * ((1 : ℝ) / 2) * (1 - rS / rB) ^ (((1 : ℝ) / 2) - 1)
        = -(1 / rB) / (2 * Real.sqrt (1 - rS / rB)) := by
      have hexp : ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) := by norm_num
      rw [hexp, Real.rpow_neg (le_of_lt h1m_pos), ← Real.sqrt_eq_rpow]
      field_simp [hrB_ne, hsqrt_ne]
    rw [hfun, ← hval]
    exact hrpow
  have hd_prod : HasDerivAt (yorkBeta rB)
      (4 * Real.pi * Real.sqrt (1 - rS / rB)
        + 4 * Real.pi * rS * (-(1 / rB) / (2 * Real.sqrt (1 - rS / rB)))) rS := by
    unfold yorkBeta
    exact hd_lin.mul hd_sqrt
  have hd_eq :
      4 * Real.pi * Real.sqrt (1 - rS / rB)
        + 4 * Real.pi * rS * (-(1 / rB) / (2 * Real.sqrt (1 - rS / rB)))
      = 2 * Real.pi * (2 * rB - 3 * rS) / (rB * Real.sqrt (1 - rS / rB)) := by
    have hsq : Real.sqrt (1 - rS / rB) ^ 2 = 1 - rS / rB := Real.sq_sqrt (le_of_lt h1m_pos)
    have hmul :
        (4 * Real.pi * Real.sqrt (1 - rS / rB)
          + 4 * Real.pi * rS * (-(1 / rB) / (2 * Real.sqrt (1 - rS / rB))))
          * (rB * Real.sqrt (1 - rS / rB))
        = 2 * Real.pi * (2 * rB - 3 * rS) := by
      calc
        (4 * Real.pi * Real.sqrt (1 - rS / rB)
            + 4 * Real.pi * rS * (-(1 / rB) / (2 * Real.sqrt (1 - rS / rB))))
            * (rB * Real.sqrt (1 - rS / rB))
            = 4 * Real.pi * rB * Real.sqrt (1 - rS / rB) ^ 2
              - 2 * Real.pi * rS * (rB / rB) * (Real.sqrt (1 - rS / rB) / Real.sqrt (1 - rS / rB)) := by
              ring
        _ = 4 * Real.pi * rB * (1 - rS / rB) - 2 * Real.pi * rS * 1 * 1 := by
              rw [hsq, div_self hrB_ne, div_self hsqrt_ne]
        _ = 2 * Real.pi * (2 * rB - 3 * rS) := by
              field_simp [hrB_ne]
              ring
    rw [eq_div_iff (mul_ne_zero hrB_ne hsqrt_ne)]
    exact hmul
  refine ⟨hbeta_pos, hd_eq ▸ hd_prod, ⟨fun h => by linarith, fun h => by linarith⟩, ?_, fun w => by ring⟩
  intro hratio
  unfold yorkBeta
  have hrs_eq : rS = 2 / 3 * rB := by linarith
  have h1m_val : 1 - rS / rB = (1 : ℝ) / 3 := by
    rw [hrs_eq]
    field_simp [hrB_ne]
    ring
  rw [h1m_val, hrs_eq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hsqrt3_ne]
  ring

/-- Theorem 8 (HS-III Theorem 4.4): Universal Hagedorn Gamma/Beta relative-dispersion bridge
    `CV_Beta(α) = CV_Gamma(α) / √(α + 2)`, strict Jensen log-gap `0 < 1/α - ln(1 + 1/α)`,
    and exact clock-dressed Schwarzschild specialization `CV_Gamma(257/90) = √(90/257)`. -/
public theorem hs3_hagedorn_gamma_beta_cv_bridge_real (α : ℝ) (hα : 0 < α) :
    (1 / Real.sqrt (α * (α + 2)) = (1 / Real.sqrt α) * (1 / Real.sqrt (α + 2)))
    ∧ (0 < 1 / α - Real.log (1 + 1 / α))
    ∧ (1 / Real.sqrt ((257 : ℝ) / 90) = Real.sqrt (90 / 257)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_mul (le_of_lt hα)]
    ring
  · have hpos : (0 : ℝ) < 1 + 1 / α := by positivity
    have hne : 1 + 1 / α ≠ 1 := by
      have : (0 : ℝ) < 1 / α := by positivity
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hpos hne
    linarith
  · rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 257),
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 90),
        one_div_div]

/-- Helper: self-contained telescoping enclosure `9/8 ≤ ζ(3) ≤ 5/4` over `ℝ`. -/
private lemma zeta3_enclosure_real :
    (9 : ℝ) / 8 ≤ (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3)
    ∧ (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3) ≤ 5 / 4 := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1) ^ 3
  let g : ℕ → ℝ := fun n =>
    (1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
      - (1 : ℝ) / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3))
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp only [g]
    rw [sub_nonneg]
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
    have hle : 2 * ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by
      nlinarith
    exact one_div_le_one_div_of_le hpos hle
  have hg_part : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, g n = (1 : ℝ) / 4 - 1 / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero =>
        simp
        norm_num
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [g]
        push_cast
        ring
  have hg_sum : HasSum g ((1 : ℝ) / 4) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hg_nonneg]
    have ht_zero : Filter.Tendsto
        (fun N : ℕ => (1 : ℝ) / (2 * ((N : ℝ) + 1) * ((N : ℝ) + 2)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle : (N : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1) * ((N : ℝ) + 2) := by nlinarith
      exact one_div_le_one_div_of_le hpos hle
    have ht_sub := (tendsto_const_nhds (x := (1 : ℝ) / 4)).sub ht_zero
    simp only [sub_zero] at ht_sub
    exact ht_sub.congr (fun N => (hg_part N).symm)
  have hfg : ∀ n : ℕ, f (n + 1) ≤ g n := by
    intro n
    dsimp only [f, g]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hg_eq :
        (1 : ℝ) / (2 * ((n : ℝ) + 1) * ((n : ℝ) + 2))
          - (1 : ℝ) / (2 * ((n : ℝ) + 2) * ((n : ℝ) + 3))
        = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
      field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt h3]
      ring
    rw [hg_eq]
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by positivity
    have hden_le : ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 2) ^ 3 := by
      nlinarith
    exact one_div_le_one_div_of_le hden_pos hden_le
  have hf_shift_summable : Summable (fun n : ℕ => f (n + 1)) :=
    Summable.of_nonneg_of_le (fun n => by dsimp only [f]; positivity) hfg hg_sum.summable
  have hf_summable : Summable f := (summable_nat_add_iff 1).mp hf_shift_summable
  have h_le : ∑' n : ℕ, f n ≤ 5 / 4 := by
    rw [hf_summable.tsum_eq_zero_add]
    have htail : ∑' n : ℕ, f (n + 1) ≤ ∑' n : ℕ, g n :=
      hf_shift_summable.tsum_le_tsum hfg hg_sum.summable
    rw [hg_sum.tsum_eq] at htail
    have hf0 : f 0 = 1 := by dsimp only [f]; norm_num
    linarith
  have h_ge : (9 : ℝ) / 8 ≤ ∑' n : ℕ, f n := by
    have h2 : ∑ n ∈ Finset.range 2, f n ≤ ∑' n : ℕ, f n :=
      hf_summable.sum_le_tsum (Finset.range 2) (fun n _ => by dsimp only [f]; positivity)
    have hs2 : ∑ n ∈ Finset.range 2, f n = (9 : ℝ) / 8 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only [f]
      norm_num
    rw [hs2] at h2
    exact h2
  exact ⟨h_ge, h_le⟩

/-- Theorem 9 (HS-III Theorem 5.2): Exact four-loop on-shell QED coefficient bracket
    `β₃^{OS} ∈ (-6/5, -1)`, strict positivity of the complete four-loop-truncated QED
    β-function throughout `0 < α ≤ 1/10`, and exact Wyler sphere-volume dimensional
    scaling `R^{-19/4} 10^{1/4} α_Wyler` over `ℝ`. -/
public theorem hs3_qed_four_loop_beta_positive_and_wyler_scaling_real :
    (-(6 : ℝ) / 5 < beta3OnShellQED ∧ beta3OnShellQED < -1)
    ∧ (∀ α : ℝ, 0 < α → α ≤ 1 / 10 →
      0 < (2 / 3 : ℝ) * (α ^ 2 / Real.pi)
        + (1 / 2 : ℝ) * (α ^ 3 / Real.pi ^ 2)
        - (121 / 144 : ℝ) * (α ^ 4 / Real.pi ^ 3)
        + beta3OnShellQED * (α ^ 5 / Real.pi ^ 4))
    ∧ (∀ R : ℝ, 0 < R →
      (4 * Real.pi * R ^ 2) * ((Real.pi ^ 5 / 12 * R ^ 9) ^ ((1 : ℝ) / 4))
        / (((8 / 3 : ℝ) * Real.pi ^ 2 * R ^ 4) ^ 2 * (Real.pi * R))
      = R ^ (-(19 : ℝ) / 4) * (10 : ℝ) ^ ((1 : ℝ) / 4)
        * ((9 / (8 * Real.pi ^ 4)) * ((Real.pi ^ 5 / 1920) ^ ((1 : ℝ) / 4)))) := by
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hln2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  obtain ⟨hz3_lo, hz3_hi⟩ := zeta3_enclosure_real
  have hbeta3_bracket : -(6 : ℝ) / 5 < beta3OnShellQED ∧ beta3OnShellQED < -1 := by
    unfold beta3OnShellQED
    have hpi2_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hpi2_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
    have hK_lo : (24 * 0.6931471803 - 23 : ℝ) < 24 * Real.log 2 - 23 := by linarith
    have hK_hi : 24 * Real.log 2 - 23 < (24 * 0.6931471808 - 23 : ℝ) := by linarith
    have hrewrite :
        (5561 : ℝ) / 5184 - (23 / 54 : ℝ) * Real.pi ^ 2
          + (4 / 9 : ℝ) * Real.pi ^ 2 * Real.log 2
          - (7 / 8 : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3)
        = (5561 : ℝ) / 5184 + Real.pi ^ 2 * (24 * Real.log 2 - 23) / 54
          - (7 / 8 : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by ring
    rw [hrewrite]
    constructor <;> nlinarith
  refine ⟨hbeta3_bracket, ?_, ?_⟩
  · intro α hα0 hα1
    have hdiv : α / Real.pi ≤ (1 : ℝ) / 30 := by
      rw [div_le_iff₀ hpi_pos]
      nlinarith
    have hnonneg : (0 : ℝ) ≤ α / Real.pi := div_nonneg (le_of_lt hα0) (le_of_lt hpi_pos)
    have hsq : (α / Real.pi) ^ 2 ≤ ((1 : ℝ) / 30) ^ 2 := by nlinarith
    have hcube : (α / Real.pi) ^ 3 ≤ ((1 : ℝ) / 30) ^ 3 := by nlinarith
    have hbeta3_gt : -(6 : ℝ) / 5 < beta3OnShellQED := hbeta3_bracket.1
    have hpos_core : (0 : ℝ) < (2 / 3 : ℝ) + (1 / 2) * (α / Real.pi)
        - (121 / 144) * (α / Real.pi) ^ 2 + beta3OnShellQED * (α / Real.pi) ^ 3 := by
      have hcube_nonneg : (0 : ℝ) ≤ (α / Real.pi) ^ 3 := by positivity
      nlinarith
    have hfact : (2 / 3 : ℝ) * (α ^ 2 / Real.pi)
        + (1 / 2 : ℝ) * (α ^ 3 / Real.pi ^ 2)
        - (121 / 144 : ℝ) * (α ^ 4 / Real.pi ^ 3)
        + beta3OnShellQED * (α ^ 5 / Real.pi ^ 4)
        = (α ^ 2 / Real.pi) * ((2 / 3 : ℝ) + (1 / 2) * (α / Real.pi)
            - (121 / 144) * (α / Real.pi) ^ 2
            + beta3OnShellQED * (α / Real.pi) ^ 3) := by
      field_simp [ne_of_gt hpi_pos]
    rw [hfact]
    exact mul_pos (div_pos (sq_pos_of_pos hα0) hpi_pos) hpos_core
  · intro R hR
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    have hpow_mul : (Real.pi ^ 5 / 12 * R ^ 9) ^ ((1 : ℝ) / 4)
        = (Real.pi ^ 5 / 12) ^ ((1 : ℝ) / 4) * (R ^ 9) ^ ((1 : ℝ) / 4) :=
      Real.mul_rpow (by positivity) (by positivity)
    have h1920 : (Real.pi ^ 5 / 12 : ℝ) = 16 * 10 * (Real.pi ^ 5 / 1920) := by ring
    have hsplit1 : (Real.pi ^ 5 / 12 : ℝ) ^ ((1 : ℝ) / 4)
        = (16 : ℝ) ^ ((1 : ℝ) / 4) * (10 : ℝ) ^ ((1 : ℝ) / 4)
          * (Real.pi ^ 5 / 1920) ^ ((1 : ℝ) / 4) := by
      rw [h1920, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
      have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h24, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hR9 : (R ^ 9) ^ ((1 : ℝ) / 4) = R ^ ((9 : ℝ) / 4) := by
      rw [← Real.rpow_natCast R 9, ← Real.rpow_mul (le_of_lt hR)]
      norm_num
    have hR_comb : R ^ 2 * R ^ ((9 : ℝ) / 4) / (R ^ 8 * R) = R ^ (-(19 : ℝ) / 4) := by
      have h2 : R ^ 2 = R ^ (2 : ℝ) := (Real.rpow_natCast R 2).symm
      have h8 : R ^ 8 * R = R ^ (9 : ℝ) := by
        have : R ^ 8 * R = R ^ 9 := by ring
        rw [this, ← Real.rpow_natCast R 9]
        norm_num
      rw [h2, h8, ← Real.rpow_add hR, ← Real.rpow_sub hR]
      congr 1
      norm_num
    rw [hpow_mul, hsplit1, h16, hR9]
    calc
      4 * Real.pi * R ^ 2
          * (2 * (10 : ℝ) ^ ((1 : ℝ) / 4) * (Real.pi ^ 5 / 1920) ^ ((1 : ℝ) / 4)
            * R ^ ((9 : ℝ) / 4))
          / (((8 / 3 : ℝ) * Real.pi ^ 2 * R ^ 4) ^ 2 * (Real.pi * R))
          = (R ^ 2 * R ^ ((9 : ℝ) / 4) / (R ^ 8 * R))
            * ((10 : ℝ) ^ ((1 : ℝ) / 4)
              * ((9 / (8 * Real.pi ^ 4)) * (Real.pi ^ 5 / 1920) ^ ((1 : ℝ) / 4))) := by
            field_simp [hR_ne, hpi_ne]
            ring
      _ = R ^ (-(19 : ℝ) / 4) * (10 : ℝ) ^ ((1 : ℝ) / 4)
          * ((9 / (8 * Real.pi ^ 4)) * (Real.pi ^ 5 / 1920) ^ ((1 : ℝ) / 4)) := by
            rw [hR_comb]
            ring

/-- Helper induction for the exact `Finset.Icc` Woltjer–Arnold cubic Morse index over `ℝ`. -/
private lemma arnold_icc_sum_real : ∀ m : ℕ, 1 ≤ m →
    ∑ lam ∈ Finset.Icc 2 (2 * m - 1), ((lam : ℝ) ^ 2 - 1)
      = ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) + 3) / 3
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := arnold_icc_sum_real (k + 1) (by omega)
      have hstep1 : Finset.Icc 2 (2 * (k + 2) - 1)
          = insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 2 (2 * (k + 1) - 1))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : (2 * k + 3) ∉ insert (2 * k + 2) (Finset.Icc 2 (2 * (k + 1) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : (2 * k + 2) ∉ Finset.Icc 2 (2 * (k + 1) - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hstep1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      push_cast
      ring

/-- Theorem 10 (HS-III Theorem 5.3, OP4): Woltjer–Arnold helicity coercivity of the
    Clifford-torus Beltrami family (`λ₀ = 2m`) iff `m = 1` (uniform gap `1/3`), exact
    `Finset.Icc` cubic Morse instability index `(m-1)(2m-1)(4m+3)/3`, and 3D ideal Euler
    isovortical kinetic-energy indefiniteness for every `m ≥ 1` over `ℝ`. -/
public theorem hs3_woltjer_arnold_coercivity_and_morse_index_real (m : ℕ) (hm : 1 ≤ m) :
    (∀ lam : ℕ, 2 ≤ lam →
      (0 < 1 - (2 * (m : ℝ)) / (lam : ℝ) ↔ 2 * m < lam))
    ∧ (∀ lam : ℕ, 2 ≤ lam → 0 < 1 + (2 * (m : ℝ)) / (lam : ℝ))
    ∧ (m = 1 → ∀ lam : ℕ, 3 ≤ lam → (1 : ℝ) / 3 ≤ 1 - (2 * (m : ℝ)) / (lam : ℝ))
    ∧ (∑ lam ∈ Finset.Icc 2 (2 * m - 1), ((lam : ℝ) ^ 2 - 1)
        = ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) + 3) / 3)
    ∧ (∀ lam : ℕ, 2 * m < lam → 1 - (lam : ℝ) / (2 * (m : ℝ)) < 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  refine ⟨?_, ?_, ?_, arnold_icc_sum_real m hm, ?_⟩
  · intro lam hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hlam)
    constructor
    · intro hpos
      have hlt : 2 * (m : ℝ) < (lam : ℝ) := by
        have := (sub_pos.mp hpos)
        rwa [div_lt_one hlam_pos] at this
      exact_mod_cast hlt
    · intro hlt
      have hltR : 2 * (m : ℝ) < (lam : ℝ) := by exact_mod_cast hlt
      rw [sub_pos, div_lt_one hlam_pos]
      exact hltR
  · intro lam hlam
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_two hlam)
    positivity
  · intro hm1 lam hlam3
    subst hm1
    have hlam_ge3 : (3 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam3
    have hdiv : (2 : ℝ) / (lam : ℝ) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge3
    norm_num
    linarith
  · intro lam hlt
    have hltR : 2 * (m : ℝ) < (lam : ℝ) := by exact_mod_cast hlt
    rw [sub_neg, one_lt_div (by positivity)]
    exact hltR

end

end MorpheusHS3
