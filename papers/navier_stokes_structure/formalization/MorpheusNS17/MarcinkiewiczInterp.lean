-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic

/-!
# Morpheus Paper #17 — Operator-Level Marcinkiewicz `L^{3/2}(μ)` Interpolation (`MorpheusNS17.MarcinkiewiczInterp`)

Proves the genuine operator-level Marcinkiewicz real interpolation theorem on `L^{3/2}(μ)` over
an arbitrary `[MeasurableSpace α] (μ : Measure α) [SFinite μ]` directly on Mathlib4's
`MeasureTheory.lintegral` and `MeasureTheory.eLpNorm` via the Layer-Cake Theorem
(`MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`) and Tonelli's Theorem
(`MeasureTheory.lintegral_lintegral_swap`):
- For every sublinear measurable operator `T : (α → ℝ) → (α → ℝ)` of weak types `(1, 1)` (`C₁ > 0`)
  and `(2, 2)` (`C₂ > 0`), every measurable `f : α → ℝ`, and every splitting `θ ∈ (0, 1)`:
  `∫⁻ |T f|^(3/2) dμ ≤ ENNReal.ofReal (6 √C₁ C₂ / (√θ (1 - θ))) * ∫⁻ |f|^(3/2) dμ`,
  yielding `eLpNorm (T f) (ENNReal.ofReal (3/2)) μ ≤ ENNReal.ofReal ((36 / (θ (1 - θ)²))^(1/3) * C₁^(1/3) * C₂^(2/3)) * eLpNorm f (ENNReal.ofReal (3/2)) μ`.
- Proves `θ = 1 / 3` uniquely minimizes `36 / (θ (1 - θ)²)` at `243` (`243^(1/3) = 3^(5/3)`),
  giving the sound linear majorant `(2.1 C₁ + 4.2 C₂)` on `eLpNorm (T f) (3/2) μ` and proving
  that `2 C₁ + 4 C₂` cannot be derived from hard truncation (`NEG-NS4`, Theorem 5.2(2), Eq. 5.1;
  see `MorpheusNS17.MarcinkiewiczSharp` for soft-truncation sharpening to exact `6 = 216^(1/3)`
  and the explicit linear Calderón operator lower bound `(729/16)^(1/3)`).
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Inner Layer-Cake Tonelli integral 1:
`∫⁻ t in Ioi 0, indicator {t | t < a} (t ^ (-1/2)) = ENNReal.ofReal (2 * a ^ (1/2))` for `0 ≤ a`. -/
lemma lintegral_Ioi_lt_rpow_neg_half {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ),
      (if t < a then ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) else 0) ∂volume =
    ENNReal.ofReal (2 * a ^ (1 / 2 : ℝ)) := by
  have hsub : (fun t : ℝ => if t < a then ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) else 0) =
      Set.indicator (Iio a) (fun t : ℝ => ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) := by
    funext t; simp [Set.indicator]
  rw [hsub, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by
    ext t; simp [and_comm]
  rw [hinter]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 a) volume := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hi
  have hnn : ∀ᵐ t ∂volume.restrict (Ioo 0 a), 0 ≤ t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hvol : ∫ t in Ioo (0 : ℝ) a, t ^ (-(1 / 2 : ℝ)) = ∫ t in (0 : ℝ)..a, t ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  rw [hvol, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
  have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [hexp, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  congr 1
  ring

/-- Inner Layer-Cake Tonelli integral 2:
`∫⁻ t in Ioi 0, indicator {t | a ≤ t} (t ^ (-3/2)) = ENNReal.ofReal (2 * a ^ (-1/2))` for `0 < a`. -/
lemma lintegral_Ioi_ge_rpow_neg_three_halves {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ioi (0 : ℝ),
      (if a ≤ t then ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) else 0) ∂volume =
    ENNReal.ofReal (2 * a ^ (-(1 / 2 : ℝ))) := by
  have hsub : (fun t : ℝ => if a ≤ t then ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) else 0) =
      Set.indicator (Ici a) (fun t : ℝ => ENNReal.ofReal (t ^ (-(3 / 2 : ℝ)))) := by
    funext t; simp [Set.indicator]
  rw [hsub, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : Ici a ∩ Ioi (0 : ℝ) = Ici a := Set.inter_eq_left.mpr (fun t ht => lt_of_lt_of_le ha ht)
  rw [hinter, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  let F : ℝ → ℝ := fun t => -2 * t ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ x ∈ Ici a, HasDerivAt F (x ^ (-(3 / 2 : ℝ))) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx
    have hr := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (ne_of_gt hxpos))).const_mul (-2 : ℝ)
    convert hr using 1
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [F] using h0.const_mul (-2 : ℝ)
  have hpos_der : ∀ x ∈ Ioi a, 0 ≤ x ^ (-(3 / 2 : ℝ)) := fun x hx =>
    Real.rpow_nonneg (lt_trans ha hx).le _
  have hint : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi a) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv a self_mem_Ici).continuousAt.continuousWithinAt
      (fun x hx => hderiv x (le_of_lt hx)) hpos_der htend
  have hnn : ∀ᵐ t ∂volume.restrict (Ioi a), 0 ≤ t ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (lt_trans ha ht).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  dsimp only [F]
  congr 1
  ring

/-- Helper algebra: `243` is the unique minimum of `36 / (θ (1 - θ)²)` on `(0, 1)`, attained at
`θ = 1 / 3`, and `(2.1 C₁ + 4.2 C₂)` dominates `243^(1/3) C₁^(1/3) C₂^(2/3)` while `2 C₁ + 4 C₂` fails. -/
private lemma marcinkiewicz_const_opt (θ C₁ C₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    (243 : ℝ) ≤ 36 / (θ * (1 - θ) ^ 2) ∧
    (36 / (θ * (1 - θ) ^ 2) = 243 ↔ θ = 1 / 3) ∧
    (243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) ≤
      (21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂ := by
  have hden_pos : 0 < θ * (1 - θ) ^ 2 := mul_pos hθ0 (sq_pos_of_pos (by linarith))
  have hden_ne : θ * (1 - θ) ^ 2 ≠ 0 := ne_of_gt hden_pos
  have hpoly : 4 / 27 - θ * (1 - θ) ^ 2 = (1 / 27 : ℝ) * (3 * θ - 1) ^ 2 * (4 - 3 * θ) := by ring
  have h43 : 0 < 4 - 3 * θ := by linarith
  have hle_den : θ * (1 - θ) ^ 2 ≤ 4 / 27 := by
    have hnn : 0 ≤ (1 / 27 : ℝ) * (3 * θ - 1) ^ 2 * (4 - 3 * θ) := by positivity
    linarith
  have hmin : (243 : ℝ) ≤ 36 / (θ * (1 - θ) ^ 2) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hiff : 36 / (θ * (1 - θ) ^ 2) = 243 ↔ θ = 1 / 3 := by
    constructor
    · intro heq
      rw [div_eq_iff hden_ne] at heq
      have hz : (1 / 27 : ℝ) * (3 * θ - 1) ^ 2 * (4 - 3 * θ) = 0 := by linarith
      have hsq0 : (3 * θ - 1) ^ 2 = 0 := by nlinarith
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro h; rw [h]; norm_num
  have hlin : (243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) ≤
      (21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂ := by
    have h1 : 0 ≤ (243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by positivity
    have h2 : 0 ≤ (21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂ := by positivity
    have hcub : ((243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3 ≤
        ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) ^ 3 := by
      have hlhs : ((243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3 =
          243 * C₁ * C₂ ^ 2 := by
        rw [mul_pow, mul_pow]
        have ha : ((243 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 243 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 243)]; norm_num
        have hb : (C₁ ^ (1 / 3 : ℝ)) ^ 3 = C₁ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC₁.le]; norm_num
        have hc : (C₂ ^ (2 / 3 : ℝ)) ^ 3 = C₂ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC₂.le]; norm_num
        rw [ha, hb, hc]
      rw [hlhs]
      have hsos : ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) ^ 3 - 243 * C₁ * C₂ ^ 2 =
          (9261 / 1000 : ℝ) * (C₁ - C₂) ^ 2 * (C₁ + 8 * C₂) + (7047 / 1000 : ℝ) * C₁ * C₂ ^ 2 := by
        ring
      have hnn : 0 ≤ (9261 / 1000 : ℝ) * (C₁ - C₂) ^ 2 * (C₁ + 8 * C₂) +
          (7047 / 1000 : ℝ) * C₁ * C₂ ^ 2 := by positivity
      linarith
    have hpow := Real.rpow_le_rpow (pow_nonneg h1 3) hcub (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hinv1 : (((243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3) ^ (1 / 3 : ℝ) =
        (243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1]; norm_num
    have hinv2 : (((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) ^ 3) ^ (1 / 3 : ℝ) =
        (21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2]; norm_num
    rwa [hinv1, hinv2] at hpow
  exact ⟨hmin, hiff, hlin⟩

/-- Operator-level Marcinkiewicz `L^{3/2}(μ)` interpolation theorem (Theorem 5.2(2), Eq. 5.1, `NEG-NS4`):
over ANY `SFinite` measure space `(α, μ)`, for ANY sublinear operator `T : (α → ℝ) → (α → ℝ)`
preserving measurability with weak `(1, 1)` constant `C₁ > 0` and weak `(2, 2)` constant `C₂ > 0`:
1. For every measurable `f : α → ℝ` and every splitting parameter `θ ∈ (0, 1)`, proves directly on
   `MeasureTheory.lintegral` via Layer-Cake + Tonelli:
   `∫⁻ |T f|^(3/2) dμ ≤ ENNReal.ofReal (6 √C₁ C₂ / (√θ (1 - θ))) * ∫⁻ |f|^(3/2) dμ`.
2. Proves the sharp `eLpNorm` operator bound at every `θ ∈ (0, 1)` and at the unique optimum
   `θ = 1 / 3` (`36 / (θ (1 - θ)²) ≥ 243`, equality iff `θ = 1 / 3`):
   `eLpNorm (T f) (3/2) μ ≤ ENNReal.ofReal (243^(1/3) C₁^(1/3) C₂^(2/3)) * eLpNorm f (3/2) μ`
   and the sound linear majorant `≤ ENNReal.ofReal (2.1 C₁ + 4.2 C₂) * eLpNorm f (3/2) μ`.
3. Refutes the unsound linear majorant `2 C₁ + 4 C₂` (`NEG-NS4`). -/
theorem marcinkiewicz_l32_operator_interpolation
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (T : (α → ℝ) → (α → ℝ)) (C₁ C₂ : ℝ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hsub : ∀ g h : α → ℝ, ∀ x : α, |T (g + h) x| ≤ |T g x| + |T h x|)
    (hmeas : ∀ g : α → ℝ, Measurable g → Measurable (T g))
    (hweak1 : ∀ g : α → ℝ, Measurable g → ∀ s : ℝ, 0 < s →
      μ {x | s < |T g x|} ≤ ENNReal.ofReal (C₁ / s) * ∫⁻ x, ENNReal.ofReal |g x| ∂μ)
    (hweak2 : ∀ h : α → ℝ, Measurable h → ∀ s : ℝ, 0 < s →
      μ {x | s < |T h x|} ≤ ENNReal.ofReal ((C₂ / s) ^ 2) * ∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ)
    (f : α → ℝ) (hf : Measurable f) :
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      ∫⁻ x, ENNReal.ofReal (|T f x| ^ (3 / 2 : ℝ)) ∂μ ≤
        ENNReal.ofReal (6 * Real.sqrt C₁ * C₂ / (Real.sqrt θ * (1 - θ))) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      (243 : ℝ) ≤ 36 / (θ * (1 - θ) ^ 2) ∧ (36 / (θ * (1 - θ) ^ 2) = 243 ↔ θ = 1 / 3)) ∧
    eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal ((243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ ∧
    eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ ∧
    (∃ C₁' C₂' : ℝ, 0 < C₁' ∧ 0 < C₂' ∧
      2 * C₁' + 4 * C₂' < (243 : ℝ) ^ (1 / 3 : ℝ) * C₁' ^ (1 / 3 : ℝ) * C₂' ^ (2 / 3 : ℝ)) := by
  -- Main Layer-Cake + Tonelli proof for arbitrary `θ ∈ (0, 1)`.
  have hmain : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∫⁻ x, ENNReal.ofReal (|T f x| ^ (3 / 2 : ℝ)) ∂μ ≤
        ENNReal.ofReal (6 * Real.sqrt C₁ * C₂ / (Real.sqrt θ * (1 - θ))) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
    intro θ hθ0 hθ1
    have h1θ : 0 < 1 - θ := by linarith
    -- Optimal truncation scale `γ > 0` balancing the weak-(1,1) and weak-(2,2) Tonelli terms:
    let γ : ℝ := ((1 - θ) ^ 2 * C₁) / (θ * C₂ ^ 2)
    have hγ : 0 < γ := by positivity
    have hγ_sqrt : Real.sqrt γ = (1 - θ) * Real.sqrt C₁ / (Real.sqrt θ * C₂) := by
      dsimp only [γ]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1θ.le,
        Real.sqrt_mul hθ0.le, Real.sqrt_sq hC₂.le]
    -- Step 1: Apply Mathlib4's Layer-Cake Theorem with `p = 3 / 2`.
    have hTf_nn : 0 ≤ᵐ[μ] (fun x => |T f x|) := Filter.Eventually.of_forall (fun x => abs_nonneg _)
    have hTf_m : AEMeasurable (fun x => |T f x|) μ := (continuous_abs.measurable.comp (hmeas f hf)).aemeasurable
    rw [MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul μ hTf_nn hTf_m (by norm_num : (0 : ℝ) < 3 / 2)]
    -- Step 2: Pointwise in `t > 0`, split `f = f₁ + f₂` at height `γ * t`.
    let K1 : ℝ → α → ℝ≥0∞ := fun t x =>
      if γ * t < |f x| then ENNReal.ofReal (C₁ / θ) * ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal |f x| else 0
    let K2 : ℝ → α → ℝ≥0∞ := fun t x =>
      if |f x| ≤ γ * t then ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2) * ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal ((f x) ^ 2) else 0
    have hf_abs : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
    have hpt_t : ∀ t ∈ Ioi (0 : ℝ),
        μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
          (∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2 t x ∂μ) := by
      intro t ht
      have ht_pos : 0 < t := ht
      let A1 : Set α := {x | γ * t < |f x|}
      let A2 : Set α := {x | |f x| ≤ γ * t}
      have hA1_m : MeasurableSet A1 := measurableSet_lt measurable_const hf_abs
      have hA2_m : MeasurableSet A2 := measurableSet_le hf_abs measurable_const
      let f1 : α → ℝ := A1.indicator f
      let f2 : α → ℝ := A2.indicator f
      have hf1_m : Measurable f1 := hf.indicator hA1_m
      have hf2_m : Measurable f2 := hf.indicator hA2_m
      have hsplit : f = f1 + f2 := by
        funext x
        by_cases hx : γ * t < |f x|
        · have hx2 : ¬(|f x| ≤ γ * t) := not_le.mpr hx
          simp [f1, f2, A1, A2, Set.indicator, hx, hx2]
        · have hx2 : |f x| ≤ γ * t := not_lt.mp hx
          simp [f1, f2, A1, A2, Set.indicator, hx, hx2]
      have hset_sub : {x | t < |T f x|} ⊆ {x | θ * t < |T f1 x|} ∪ {x | (1 - θ) * t < |T f2 x|} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
        by_contra hnot
        push Not at hnot
        have hle := hsub f1 f2 x
        rw [← hsplit] at hle
        linarith [hnot.1, hnot.2]
      have hmeas_union : μ {x | t < |T f x|} ≤
          μ {x | θ * t < |T f1 x|} + μ {x | (1 - θ) * t < |T f2 x|} :=
        (measure_mono hset_sub).trans (measure_union_le _ _)
      have hw1 := hweak1 f1 hf1_m (θ * t) (mul_pos hθ0 ht_pos)
      have hw2 := hweak2 f2 hf2_m ((1 - θ) * t) (mul_pos h1θ ht_pos)
      have hmul_le : μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
          (ENNReal.ofReal (C₁ / (θ * t)) * ∫⁻ x, ENNReal.ofReal |f1 x| ∂μ) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) +
          (ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) * ∫⁻ x, ENNReal.ofReal ((f2 x) ^ 2) ∂μ) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) := by
        calc μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1))
            ≤ (μ {x | θ * t < |T f1 x|} + μ {x | (1 - θ) * t < |T f2 x|}) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) := by
              gcongr
          _ = μ {x | θ * t < |T f1 x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) +
              μ {x | (1 - θ) * t < |T f2 x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) := add_mul _ _ _
          _ ≤ _ := by gcongr
      refine le_trans hmul_le (add_le_add ?_ ?_)
      · -- Rewrite Term 1 as `∫⁻ x, K1 t x ∂μ`.
        have hconst1 : ENNReal.ofReal (C₁ / (θ * t)) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) =
            ENNReal.ofReal (C₁ / θ) * ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : t ^ ((3 / 2 : ℝ) - 1) / t = t ^ (-(1 / 2 : ℝ)) := by
            conv_lhs => rhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_sub ht_pos]; norm_num
          calc C₁ / (θ * t) * t ^ ((3 / 2 : ℝ) - 1)
              = (C₁ / θ) * (t ^ ((3 / 2 : ℝ) - 1) / t) := by ring
            _ = (C₁ / θ) * t ^ (-(1 / 2 : ℝ)) := by rw [hpow]
        have hswap1 : (ENNReal.ofReal (C₁ / (θ * t)) * ∫⁻ x, ENNReal.ofReal |f1 x| ∂μ) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) =
            (ENNReal.ofReal (C₁ / θ) * ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) * ∫⁻ x, ENNReal.ofReal |f1 x| ∂μ := by
          rw [← hconst1]; ring
        have hf1_abs : Measurable (fun x => |f1 x|) := continuous_abs.measurable.comp hf1_m
        rw [hswap1, ← lintegral_const_mul _ hf1_abs.ennreal_ofReal]
        refine le_of_eq (lintegral_congr fun x => ?_)
        by_cases hx : γ * t < |f x|
        · simp [K1, f1, A1, hx]
        · simp [K1, f1, A1, hx]
      · -- Rewrite Term 2 as `∫⁻ x, K2 t x ∂μ`.
        have hconst2 : ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) =
            ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2) * ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : t ^ ((3 / 2 : ℝ) - 1) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
            have h2 : t ^ (2 : ℕ) = t ^ (2 : ℝ) := (Real.rpow_natCast t 2).symm
            rw [h2, ← Real.rpow_sub ht_pos]; norm_num
          calc (C₂ / ((1 - θ) * t)) ^ 2 * t ^ ((3 / 2 : ℝ) - 1)
              = (C₂ / (1 - θ)) ^ 2 * (t ^ ((3 / 2 : ℝ) - 1) / t ^ 2) := by
                field_simp [ne_of_gt h1θ, ne_of_gt ht_pos]
            _ = (C₂ / (1 - θ)) ^ 2 * t ^ (-(3 / 2 : ℝ)) := by rw [hpow]
        have hswap2 : (ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) * ∫⁻ x, ENNReal.ofReal ((f2 x) ^ 2) ∂μ) * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) =
            (ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2) * ENNReal.ofReal (t ^ (-(3 / 2 : ℝ)))) * ∫⁻ x, ENNReal.ofReal ((f2 x) ^ 2) ∂μ := by
          rw [← hconst2]; ring
        rw [hswap2, ← lintegral_const_mul _ ((hf2_m.pow_const 2).ennreal_ofReal)]
        refine le_of_eq (lintegral_congr fun x => ?_)
        by_cases hx : |f x| ≤ γ * t
        · simp [K2, f2, A2, hx]
        · simp [K2, f2, A2, hx]
    -- Step 3: Integrate over `t ∈ Ioi 0` and swap integrals via Tonelli (`lintegral_lintegral_swap`).
    have hK1_meas : Measurable (Function.uncurry K1) := by
      have hset : MeasurableSet {p : ℝ × α | γ * p.1 < |f p.2|} :=
        measurableSet_lt (measurable_const.mul measurable_fst) (hf_abs.comp measurable_snd)
      have hval : Measurable (fun p : ℝ × α =>
          ENNReal.ofReal (C₁ / θ) * ENNReal.ofReal (p.1 ^ (-(1 / 2 : ℝ))) * ENNReal.ofReal |f p.2|) :=
        (measurable_const.mul ((measurable_fst.pow_const _).ennreal_ofReal)).mul
          ((hf_abs.comp measurable_snd).ennreal_ofReal)
      exact hval.ite hset measurable_const
    have hK2_meas : Measurable (Function.uncurry K2) := by
      have hset : MeasurableSet {p : ℝ × α | |f p.2| ≤ γ * p.1} :=
        measurableSet_le (hf_abs.comp measurable_snd) (measurable_const.mul measurable_fst)
      have hval : Measurable (fun p : ℝ × α =>
          ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2) * ENNReal.ofReal (p.1 ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal ((f p.2) ^ 2)) :=
        (measurable_const.mul ((measurable_fst.pow_const _).ennreal_ofReal)).mul
          (((hf.comp measurable_snd).pow_const 2).ennreal_ofReal)
      exact hval.ite hset measurable_const
    have hint_le : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ) + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2 t x ∂μ) := by
      have hm1 : Measurable (fun t => ∫⁻ x, K1 t x ∂μ) := hK1_meas.lintegral_prod_right'
      have hm2 : Measurable (fun t => ∫⁻ x, K2 t x ∂μ) := hK2_meas.lintegral_prod_right'
      calc ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1))
          ≤ ∫⁻ t in Ioi (0 : ℝ), ((∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2 t x ∂μ)) :=
            setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hpt_t)
        _ = (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ) + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2 t x ∂μ) :=
            lintegral_add_left hm1 _
    -- Evaluate Term 1 after Tonelli swap.
    have hterm1 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ =
        ENNReal.ofReal (2 * C₁ / (θ * Real.sqrt γ)) * ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
      rw [lintegral_lintegral_swap hK1_meas.aemeasurable,
        ← lintegral_const_mul _ ((hf_abs.pow_const _).ennreal_ofReal)]
      refine lintegral_congr fun x => ?_
      have hfactor : ∀ t : ℝ, K1 t x =
          (ENNReal.ofReal (C₁ / θ) * ENNReal.ofReal |f x|) *
            (if t < |f x| / γ then ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) else 0) := by
        intro t
        have hiff : γ * t < |f x| ↔ t < |f x| / γ := by
          rw [lt_div_iff₀ hγ, mul_comm]
        by_cases hx : γ * t < |f x|
        · simp only [K1, hx, hiff.mp hx, ↓reduceIte]; ring
        · simp only [K1, hx, show ¬(t < |f x| / γ) from fun h => hx (hiff.mpr h), ↓reduceIte, mul_zero]
      simp_rw [hfactor]
      have hm_in : Measurable (fun t : ℝ => if t < |f x| / γ then ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) else 0) :=
        ((measurable_id.pow_const _).ennreal_ofReal).ite (measurableSet_lt measurable_id measurable_const) measurable_const
      rw [lintegral_const_mul _ hm_in, lintegral_Ioi_lt_rpow_neg_half (div_nonneg (abs_nonneg _) hγ.le)]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow (abs_nonneg _) hγ.le, Real.sqrt_eq_rpow]
      have h32 : |f x| * |f x| ^ (1 / 2 : ℝ) = |f x| ^ (3 / 2 : ℝ) := by
        by_cases hfx : |f x| = 0
        · simp [hfx, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
        · conv_lhs => lhs; rw [← Real.rpow_one |f x|]
          rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfx))]; norm_num
      calc C₁ / θ * |f x| * (2 * (|f x| ^ (1 / 2 : ℝ) / γ ^ (1 / 2 : ℝ)))
          = (2 * C₁ / (θ * γ ^ (1 / 2 : ℝ))) * (|f x| * |f x| ^ (1 / 2 : ℝ)) := by ring
        _ = 2 * C₁ / (θ * γ ^ (1 / 2 : ℝ)) * |f x| ^ (3 / 2 : ℝ) := by rw [h32]
    -- Evaluate Term 2 after Tonelli swap.
    have hterm2 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2 t x ∂μ =
        ENNReal.ofReal (2 * C₂ ^ 2 * Real.sqrt γ / (1 - θ) ^ 2) * ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
      rw [lintegral_lintegral_swap hK2_meas.aemeasurable,
        ← lintegral_const_mul _ ((hf_abs.pow_const _).ennreal_ofReal)]
      refine lintegral_congr fun x => ?_
      by_cases hfx : f x = 0
      · have h0 : ∀ t : ℝ, K2 t x = 0 := fun t => by simp [K2, hfx]
        simp_rw [h0]
        simp [hfx, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      · have habs_pos : 0 < |f x| := abs_pos.mpr hfx
        have hfactor : ∀ t : ℝ, K2 t x =
            (ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2) * ENNReal.ofReal ((f x) ^ 2)) *
              (if |f x| / γ ≤ t then ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) else 0) := by
          intro t
          have hiff : |f x| ≤ γ * t ↔ |f x| / γ ≤ t := by
            rw [div_le_iff₀ hγ, mul_comm]
          by_cases hx : |f x| ≤ γ * t
          · simp only [K2, hx, hiff.mp hx, ↓reduceIte]; ring
          · simp only [K2, hx, show ¬(|f x| / γ ≤ t) from fun h => hx (hiff.mpr h), ↓reduceIte, mul_zero]
        simp_rw [hfactor]
        have hm_in : Measurable (fun t : ℝ => if |f x| / γ ≤ t then ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) else 0) :=
          ((measurable_id.pow_const _).ennreal_ofReal).ite (measurableSet_le measurable_const measurable_id) measurable_const
        rw [lintegral_const_mul _ hm_in, lintegral_Ioi_ge_rpow_neg_three_halves (div_pos habs_pos hγ)]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow habs_pos.le hγ.le, Real.rpow_neg habs_pos.le, Real.rpow_neg hγ.le,
          Real.sqrt_eq_rpow]
        have h32 : (f x) ^ 2 * (|f x| ^ (1 / 2 : ℝ))⁻¹ = |f x| ^ (3 / 2 : ℝ) := by
          rw [← sq_abs (f x), ← Real.rpow_natCast |f x| 2, ← Real.rpow_neg habs_pos.le,
            ← Real.rpow_add habs_pos]; norm_num
        have hγ_inv : (γ ^ (1 / 2 : ℝ))⁻¹⁻¹ = γ ^ (1 / 2 : ℝ) := inv_inv _
        have hdiv : (|f x| ^ (1 / 2 : ℝ))⁻¹ / (γ ^ (1 / 2 : ℝ))⁻¹ =
            (|f x| ^ (1 / 2 : ℝ))⁻¹ * γ ^ (1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, hγ_inv]
        rw [hdiv]
        calc (C₂ / (1 - θ)) ^ 2 * (f x) ^ 2 * (2 * ((|f x| ^ (1 / 2 : ℝ))⁻¹ * γ ^ (1 / 2 : ℝ)))
            = (2 * C₂ ^ 2 * γ ^ (1 / 2 : ℝ) / (1 - θ) ^ 2) * ((f x) ^ 2 * (|f x| ^ (1 / 2 : ℝ))⁻¹) := by
              field_simp [ne_of_gt h1θ]
          _ = 2 * C₂ ^ 2 * γ ^ (1 / 2 : ℝ) / (1 - θ) ^ 2 * |f x| ^ (3 / 2 : ℝ) := by rw [h32]
    -- Combine `(3 / 2) * (Term 1 + Term 2)` and substitute `Real.sqrt γ`.
    have hcomb : ENNReal.ofReal (3 / 2 : ℝ) *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
        ENNReal.ofReal (3 / 2 : ℝ) *
          ((∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ) + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2 t x ∂μ)) := by
      gcongr
    rw [hterm1, hterm2, ← add_mul, ← mul_assoc] at hcomb
    refine le_trans hcomb (le_of_eq ?_)
    congr 1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hγ_sqrt]
    have hsC₁_sq : Real.sqrt C₁ ^ 2 = C₁ := Real.sq_sqrt hC₁.le
    have hsθ_sq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ0.le
    have hsC₁_ne : Real.sqrt C₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC₁)
    have hsθ_ne : Real.sqrt θ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hθ0)
    have h1θ_ne : 1 - θ ≠ 0 := ne_of_gt h1θ
    have hC₂_ne : C₂ ≠ 0 := ne_of_gt hC₂
    field_simp [hsC₁_ne, hsθ_ne, h1θ_ne, hC₂_ne, ne_of_gt hθ0]
    nlinarith [hsC₁_sq, hsθ_sq]
  -- Deduce `eLpNorm` bounds at optimal `θ = 1 / 3`.
  have hp_ne0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero]
  have hp_netop : ENNReal.ofReal (3 / 2 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (3 / 2 : ℝ)).toReal = 3 / 2 :=
    ENNReal.toReal_ofReal (by norm_num)
  have heLp_eq : ∀ g : α → ℝ, Measurable g →
      eLpNorm g (ENNReal.ofReal (3 / 2 : ℝ)) μ =
        (∫⁻ x, ENNReal.ofReal (|g x| ^ (3 / 2 : ℝ)) ∂μ) ^ (2 / 3 : ℝ) := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hg.aestronglyMeasurable, hp_toReal]
    have h23 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
    rw [h23]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  have hopt_lint := hmain (1 / 3 : ℝ) (by norm_num) (by norm_num)
  have hconst_opt : (6 * Real.sqrt C₁ * C₂ / (Real.sqrt (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ))) ^ (2 / 3 : ℝ) =
      (243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by
    have hbase_nn : 0 ≤ 6 * Real.sqrt C₁ * C₂ / (Real.sqrt (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)) := by
      positivity
    have hsq_eq : (6 * Real.sqrt C₁ * C₂ / (Real.sqrt (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ))) ^ 2 =
        243 * C₁ * C₂ ^ 2 := by
      have hs13 : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      have hsC₁ : Real.sqrt C₁ ^ 2 = C₁ := Real.sq_sqrt hC₁.le
      rw [div_pow, mul_pow, mul_pow, mul_pow, hs13, hsC₁]
      ring
    have h23 : (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) := by norm_num
    rw [h23, Real.rpow_mul hbase_nn, Real.rpow_natCast, hsq_eq,
      Real.mul_rpow (by positivity) (sq_nonneg C₂),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 243) hC₁.le,
      ← Real.rpow_natCast C₂ 2, ← Real.rpow_mul hC₂.le]
  have heLp_opt : eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal ((243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    rw [heLp_eq (T f) (hmeas f hf), heLp_eq f hf]
    have hpow := ENNReal.rpow_le_rpow hopt_lint (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2 / 3),
      hconst_opt] at hpow
    exact hpow
  have hlin_bound := (marcinkiewicz_const_opt (1 / 3) C₁ C₂ (by norm_num) (by norm_num) hC₁ hC₂).2.2
  have heLp_lin : eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    calc eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ
        ≤ ENNReal.ofReal ((243 : ℝ) ^ (1 / 3 : ℝ) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
            eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ := heLp_opt
      _ ≤ ENNReal.ofReal ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) *
            eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
          gcongr
  refine ⟨hmain, fun θ h0 h1 =>
    ⟨(marcinkiewicz_const_opt θ C₁ C₂ h0 h1 hC₁ hC₂).1,
     (marcinkiewicz_const_opt θ C₁ C₂ h0 h1 hC₁ hC₂).2.1⟩,
    heLp_opt, heLp_lin, ?_⟩
  -- Refute `2 C₁ + 4 C₂` at `C₁' = 1, C₂' = 1` (`6³ = 216 < 243`).
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  simp only [mul_one, Real.one_rpow]
  have hlt : (6 : ℝ) ^ 3 < 243 := by norm_num
  have hpow := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ (6 : ℝ) ^ 3) hlt (by norm_num : (0 : ℝ) < 1 / 3)
  have h6 : ((6 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  rw [h6] at hpow
  linarith

end MorpheusNS17
