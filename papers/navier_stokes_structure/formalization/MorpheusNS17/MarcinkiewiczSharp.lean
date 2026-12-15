-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusNS17.MarcinkiewiczInterp

/-!
# Morpheus Paper #17 — Soft-Truncation Sharp `L^{3/2}` Bound (`K = 6`) (`MorpheusNS17.MarcinkiewiczSharp`)

Upgrades the `L^{3/2}(μ)` Marcinkiewicz real interpolation theorem between weak types `(1, 1)`
(`C₁ > 0`) and `(2, 2)` (`C₂ > 0`) over arbitrary `[SFinite μ]` by replacing 1-parameter hard
truncation (whose optimal constant hits the strict floor `243^(1/3) = 3^(5/3) ≈ 6.2403`) with
Calderón–Peetre continuous soft truncation `h_t = max(-γt, min(γt, f))`, `g_t = f - h_t`.

This lowers the Tonelli inner integrals from `(2, 2)` to `(4/3, 8/3)` and achieves the exact
universal `L^{3/2}` constant **`6 = 216^(1/3)`** at `θ = 1 / 3`:
`eLpNorm (T f) (3/2) μ ≤ 6 * C₁^(1/3) * C₂^(2/3) * eLpNorm f (3/2) μ ≤ (2 C₁ + 4 C₂) * eLpNorm f (3/2) μ`.
The classical linear majorant `2 C₁ + 4 C₂` follows directly from the exact cubic identity
`(2 C₁ + 4 C₂)³ - 216 C₁ C₂² = 8 (C₁ - C₂)² (C₁ + 8 C₂) ≥ 0`.
See `MorpheusNS17.CalderonLowerBound` for the matching constructive linear operator lower bound
`(729/16)^(1/3)`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Inner soft-truncation integral:
`∫⁻ t in Ioi 0, indicator {t | t < a} (t ^ (1/2)) = ENNReal.ofReal ((2/3) * a ^ (3/2))` for `0 ≤ a`. -/
lemma lintegral_Ioi_lt_rpow_half {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioi (0 : ℝ),
      (if t < a then ENNReal.ofReal (t ^ (1 / 2 : ℝ)) else 0) ∂volume =
    ENNReal.ofReal ((2 / 3 : ℝ) * a ^ (3 / 2 : ℝ)) := by
  have hsub : (fun t : ℝ => if t < a then ENNReal.ofReal (t ^ (1 / 2 : ℝ)) else 0) =
      Set.indicator (Iio a) (fun t : ℝ => ENNReal.ofReal (t ^ (1 / 2 : ℝ))) := by
    funext t; simp [Set.indicator]
  rw [hsub, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by ext t; simp [and_comm]
  rw [hinter]
  have hint : IntegrableOn (fun t : ℝ => t ^ (1 / 2 : ℝ)) (Ioo 0 a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hnn : ∀ᵐ t ∂volume.restrict (Ioo 0 a), 0 ≤ t ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hvol : ∫ t in Ioo (0 : ℝ) a, t ^ (1 / 2 : ℝ) = ∫ t in (0 : ℝ)..a, t ^ (1 / 2 : ℝ) := by
    rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  rw [hvol, integral_rpow (Or.inl (by norm_num))]
  congr 1
  rw [Real.zero_rpow (by norm_num)]
  have hexp : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [hexp]; ring

/-- Inner soft-truncation Term-1 integral:
`∫⁻ t in Ioi 0, indicator {t | t < a / γ} ((a - γ t) t ^ (-1/2)) = ENNReal.ofReal ((4/3) a^(3/2) / √γ)`. -/
lemma lintegral_Ioi_lt_soft_term1 {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) :
    ∫⁻ t in Ioi (0 : ℝ),
      (if t < a / γ then ENNReal.ofReal ((a - γ * t) * t ^ (-(1 / 2 : ℝ))) else 0) ∂volume =
    ENNReal.ofReal ((4 / 3 : ℝ) * a ^ (3 / 2 : ℝ) / Real.sqrt γ) := by
  let b : ℝ := a / γ
  have hb : 0 ≤ b := div_nonneg ha hγ.le
  have hsub : (fun t : ℝ =>
        if t < b then ENNReal.ofReal ((a - γ * t) * t ^ (-(1 / 2 : ℝ))) else 0) =
      Set.indicator (Iio b)
        (fun t : ℝ => ENNReal.ofReal ((a - γ * t) * t ^ (-(1 / 2 : ℝ)))) := by
    funext t; simp [Set.indicator]
  rw [hsub, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio b ∩ Ioi (0 : ℝ) = Ioo 0 b := by ext t; simp [and_comm]
  rw [hinter]
  have hrew : ∀ t ∈ Ioo (0 : ℝ) b,
      (a - γ * t) * t ^ (-(1 / 2 : ℝ)) = a * t ^ (-(1 / 2 : ℝ)) - γ * t ^ (1 / 2 : ℝ) := by
    intro t ht
    have hmul : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht.1]; norm_num
    linear_combination -γ * hmul
  have hint1 : IntegrableOn (fun t : ℝ => a * t ^ (-(1 / 2 : ℝ))) (Ioo 0 b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul a
  have hint2 : IntegrableOn (fun t : ℝ => γ * t ^ (1 / 2 : ℝ)) (Ioo 0 b) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul γ
  have hint : IntegrableOn (fun t : ℝ => (a - γ * t) * t ^ (-(1 / 2 : ℝ))) (Ioo 0 b) volume := by
    refine (hint1.sub hint2).congr_fun ?_ measurableSet_Ioo
    intro t ht; exact (hrew t ht).symm
  have hnn : ∀ᵐ t ∂volume.restrict (Ioo 0 b), 0 ≤ (a - γ * t) * t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlt : γ * t < a := by
      have h1 : t < a / γ := ht.2
      rwa [lt_div_iff₀ hγ, mul_comm] at h1
    exact mul_nonneg (by linarith) (Real.rpow_nonneg ht.1.le _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hcong : ∫ t in Ioo (0 : ℝ) b, (a - γ * t) * t ^ (-(1 / 2 : ℝ)) =
      ∫ t in Ioo (0 : ℝ) b, (a * t ^ (-(1 / 2 : ℝ)) - γ * t ^ (1 / 2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioo hrew
  rw [hcong, integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
  have hi1 : ∫ t in Ioo (0 : ℝ) b, t ^ (-(1 / 2 : ℝ)) = 2 * b ^ (1 / 2 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
    have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [hexp]; ring
  have hi2 : ∫ t in Ioo (0 : ℝ) b, t ^ (1 / 2 : ℝ) = (2 / 3 : ℝ) * b ^ (3 / 2 : ℝ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]
    have hexp : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [hexp]; ring
  rw [hi1, hi2]
  congr 1
  dsimp only [b]
  rw [Real.div_rpow ha hγ.le, Real.div_rpow ha hγ.le, Real.sqrt_eq_rpow]
  have ha32 : a * a ^ (1 / 2 : ℝ) = a ^ (3 / 2 : ℝ) := by
    by_cases ha0 : a = 0
    · simp [ha0, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    · conv_lhs => lhs; rw [← Real.rpow_one a]
      rw [← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm ha0))]; norm_num
  have hγ32 : γ ^ (3 / 2 : ℝ) = γ * γ ^ (1 / 2 : ℝ) := by
    conv_rhs => lhs; rw [← Real.rpow_one γ]
    rw [← Real.rpow_add hγ]; norm_num
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hγh_ne : γ ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hγ _)
  rw [hγ32]
  field_simp [hγ_ne, hγh_ne]
  linear_combination 6 * ha32

private lemma soft_trunc_abs_h (v c : ℝ) (hc : 0 ≤ c) :
    |max (-c) (min c v)| = min |v| c := by
  by_cases h1 : c ≤ v
  · have hv0 : 0 ≤ v := le_trans hc h1
    rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg hc, abs_of_nonneg hv0,
      min_eq_right h1]
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : -c ≤ v
    · rw [max_eq_right h2, min_eq_left (abs_le.mpr ⟨h2, h1.le⟩)]
    · push Not at h2
      have hvn : v < 0 := by linarith
      rw [max_eq_left h2.le, abs_neg, abs_of_nonneg hc, abs_of_neg hvn, min_eq_right (by linarith)]

private lemma soft_trunc_abs_g (v c : ℝ) (hc : 0 ≤ c) :
    |v - max (-c) (min c v)| = max (|v| - c) 0 := by
  by_cases h1 : c ≤ v
  · have hv0 : 0 ≤ v := le_trans hc h1
    rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg hv0, max_eq_left (by linarith)]
  · push Not at h1
    rw [min_eq_right h1.le]
    by_cases h2 : -c ≤ v
    · rw [max_eq_right h2, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h2, h1.le⟩))]
    · push Not at h2
      have hvn : v < 0 := by linarith
      rw [max_eq_left h2.le, sub_neg_eq_add, abs_of_neg (by linarith), abs_of_neg hvn,
        max_eq_left (by linarith)]
      ring

/-- Soft (Calderón–Peetre continuous) truncation Marcinkiewicz `L^{3/2}(μ)` interpolation theorem:
for EVERY `[SFinite μ]` and EVERY subadditive weak-`(1,1)` (`C₁`) / weak-`(2,2)` (`C₂`) operator
`T`, continuous soft truncation achieves the exact universal `L^{3/2}` constant `6 = 216^(1/3)` at
`θ = 1 / 3` and proves the classical linear majorant `2 C₁ + 4 C₂`, strictly improving on the
hard-truncation floor `243^(1/3)`. -/
theorem marcinkiewicz_l32_soft_truncation_six
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (T : (α → ℝ) → (α → ℝ))
    (hsub : ∀ g h x, |T (g + h) x| ≤ |T g x| + |T h x|)
    (hmeas : ∀ g : α → ℝ, Measurable g → Measurable (T g))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hw1 : ∀ g : α → ℝ, Measurable g → ∀ t : ℝ, 0 < t →
      μ {x | t < |T g x|} ≤
        ENNReal.ofReal (C₁ / t) * ∫⁻ x, ENNReal.ofReal |g x| ∂μ)
    (hw2 : ∀ g : α → ℝ, Measurable g → ∀ t : ℝ, 0 < t →
      μ {x | t < |T g x|} ≤
        ENNReal.ofReal ((C₂ / t) ^ 2) * ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ)
    (f : α → ℝ) (hf : Measurable f) :
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      ∫⁻ x, ENNReal.ofReal (|T f x| ^ (3 / 2 : ℝ)) ∂μ ≤
        ENNReal.ofReal (4 * Real.sqrt 2 * Real.sqrt C₁ * C₂ / (Real.sqrt θ * (1 - θ))) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ) ∧
    (eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal (6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ) ∧
    (eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal (2 * C₁ + 4 * C₂) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ) ∧
    ((6 : ℝ) < (243 : ℝ) ^ (1 / 3 : ℝ)) := by
  have hTf_abs : Measurable (fun x => |T f x|) := continuous_abs.measurable.comp (hmeas f hf)
  have hf_abs : Measurable (fun x => |f x|) := continuous_abs.measurable.comp hf
  have hlayer : ∫⁻ x, ENNReal.ofReal (|T f x| ^ (3 / 2 : ℝ)) ∂μ =
      ENNReal.ofReal (3 / 2 : ℝ) *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) := by
    have hlc := lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (f := fun x => |T f x|) (ae_of_all μ fun x => abs_nonneg (T f x))
      hTf_abs.aemeasurable (by norm_num : (0 : ℝ) < 3 / 2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hlc
  have hmain : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∫⁻ x, ENNReal.ofReal (|T f x| ^ (3 / 2 : ℝ)) ∂μ ≤
        ENNReal.ofReal (4 * Real.sqrt 2 * Real.sqrt C₁ * C₂ / (Real.sqrt θ * (1 - θ))) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
    intro θ hθ0 hθ1
    have h1θ : 0 < 1 - θ := by linarith
    let γ : ℝ := C₁ * (1 - θ) ^ 2 / (2 * θ * C₂ ^ 2)
    have hγ : 0 < γ := by positivity
    have hγ_sqrt : Real.sqrt γ = Real.sqrt C₁ * (1 - θ) / (Real.sqrt 2 * Real.sqrt θ * C₂) := by
      have hsq : (Real.sqrt C₁ * (1 - θ) / (Real.sqrt 2 * Real.sqrt θ * C₂)) ^ 2 = γ := by
        dsimp only [γ]
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₁.le,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hθ0.le]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [hlayer]
    let K1 : ℝ → α → ℝ≥0∞ := fun t x =>
      if t < |f x| / γ then
        ENNReal.ofReal (C₁ / θ) * ENNReal.ofReal ((|f x| - γ * t) * t ^ (-(1 / 2 : ℝ)))
      else 0
    let K2a : ℝ → α → ℝ≥0∞ := fun t x =>
      if t < |f x| / γ then
        ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2 * γ ^ 2) * ENNReal.ofReal (t ^ (1 / 2 : ℝ))
      else 0
    let K2b : ℝ → α → ℝ≥0∞ := fun t x =>
      if |f x| / γ ≤ t then
        ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2 * (f x) ^ 2) * ENNReal.ofReal (t ^ (-(3 / 2 : ℝ)))
      else 0
    have hpt : ∀ t ∈ Ioi (0 : ℝ),
        μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
          (∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ) + (∫⁻ x, K2b t x ∂μ) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hγt : 0 ≤ γ * t := by positivity
      let h : α → ℝ := fun x => max (-(γ * t)) (min (γ * t) (f x))
      let g : α → ℝ := fun x => f x - h x
      have hh_meas : Measurable h := measurable_const.max (measurable_const.min hf)
      have hg_meas : Measurable g := hf.sub hh_meas
      have hf_eq : f = g + h := by funext x; simp [g]
      have hinc : {x | t < |T f x|} ⊆ {x | θ * t < |T g x|} ∪ {x | (1 - θ) * t < |T h x|} := by
        intro x hx
        have htri : |T f x| ≤ |T g x| + |T h x| := by rw [hf_eq]; exact hsub g h x
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
        have : |T f x| ≤ t := by linarith
        exact not_lt_of_ge this hx
      have hμ : μ {x | t < |T f x|} ≤
          ENNReal.ofReal (C₁ / (θ * t)) * (∫⁻ x, ENNReal.ofReal |g x| ∂μ) +
          ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) * (∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ) :=
        calc μ {x | t < |T f x|}
            ≤ μ ({x | θ * t < |T g x|} ∪ {x | (1 - θ) * t < |T h x|}) := measure_mono hinc
          _ ≤ μ {x | θ * t < |T g x|} + μ {x | (1 - θ) * t < |T h x|} := measure_union_le _ _
          _ ≤ ENNReal.ofReal (C₁ / (θ * t)) * (∫⁻ x, ENNReal.ofReal |g x| ∂μ) +
              ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) * (∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ) :=
            add_le_add (hw1 g hg_meas (θ * t) (mul_pos hθ0 ht0))
              (hw2 h hh_meas ((1 - θ) * t) (mul_pos h1θ ht0))
      have h1 : ENNReal.ofReal (C₁ / (θ * t)) * (∫⁻ x, ENNReal.ofReal |g x| ∂μ) *
            ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) = ∫⁻ x, K1 t x ∂μ := by
        have hg_abs : Measurable (fun x => |g x|) := continuous_abs.measurable.comp hg_meas
        rw [mul_right_comm, ← lintegral_const_mul _ hg_abs.ennreal_ofReal]
        refine lintegral_congr fun x => ?_
        have hgx : |g x| = max (|f x| - γ * t) 0 := soft_trunc_abs_g (f x) (γ * t) hγt
        rw [hgx]
        by_cases hx : t < |f x| / γ
        · have hgt : γ * t < |f x| := by rwa [lt_div_iff₀ hγ, mul_comm] at hx
          simp only [K1, hx, ↓reduceIte, max_eq_left (by linarith : 0 ≤ |f x| - γ * t)]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : t ^ ((3 / 2 : ℝ) - 1) / t = t ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht0]; norm_num
          calc C₁ / (θ * t) * t ^ ((3 / 2 : ℝ) - 1) * (|f x| - γ * t)
              = (C₁ / θ) * ((|f x| - γ * t) * (t ^ ((3 / 2 : ℝ) - 1) / t)) := by ring
            _ = C₁ / θ * ((|f x| - γ * t) * t ^ (-(1 / 2 : ℝ))) := by rw [hpow]
        · have hle : |f x| ≤ γ * t := by
            have : |f x| / γ ≤ t := not_lt.mp hx
            rwa [div_le_iff₀ hγ, mul_comm] at this
          simp only [K1, hx, ↓reduceIte, max_eq_right (by linarith : |f x| - γ * t ≤ 0),
            ENNReal.ofReal_zero, mul_zero]
      have h2 : ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) *
            (∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ) *
            ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) =
          (∫⁻ x, K2a t x ∂μ) + (∫⁻ x, K2b t x ∂μ) := by
        have hK2a_m : Measurable (K2a t) :=
          measurable_const.ite (measurableSet_lt measurable_const (hf_abs.div_const γ)) measurable_const
        rw [← lintegral_add_left hK2a_m, mul_right_comm,
          ← lintegral_const_mul _ ((hh_meas.pow_const 2).ennreal_ofReal)]
        refine lintegral_congr fun x => ?_
        have hhx : (h x) ^ 2 = (min |f x| (γ * t)) ^ 2 := by
          rw [← sq_abs (h x), soft_trunc_abs_h (f x) (γ * t) hγt]
        rw [hhx]
        by_cases hx : t < |f x| / γ
        · have hgt : γ * t < |f x| := by rwa [lt_div_iff₀ hγ, mul_comm] at hx
          have hnot : ¬(|f x| / γ ≤ t) := not_le.mpr hx
          simp only [K2a, K2b, hx, hnot, ↓reduceIte, add_zero, min_eq_right hgt.le]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : t ^ ((3 / 2 : ℝ) - 1) = t ^ (1 / 2 : ℝ) := by norm_num
          rw [hpow]; field_simp [ne_of_gt ht0, ne_of_gt h1θ]
        · have hle : |f x| / γ ≤ t := not_lt.mp hx
          have hle' : |f x| ≤ γ * t := by rwa [div_le_iff₀ hγ, mul_comm] at hle
          simp only [K2a, K2b, hx, hle, ↓reduceIte, zero_add, min_eq_left hle', sq_abs]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : t ^ ((3 / 2 : ℝ) - 1) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg ht0.le,
              ← Real.rpow_add ht0]; norm_num
          calc (C₂ / ((1 - θ) * t)) ^ 2 * t ^ ((3 / 2 : ℝ) - 1) * (f x) ^ 2
              = (C₂ / (1 - θ)) ^ 2 * (f x) ^ 2 * (t ^ ((3 / 2 : ℝ) - 1) / t ^ 2) := by
                field_simp [ne_of_gt ht0, ne_of_gt h1θ]
            _ = (C₂ / (1 - θ)) ^ 2 * (f x) ^ 2 * t ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      calc μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1))
          ≤ (ENNReal.ofReal (C₁ / (θ * t)) * (∫⁻ x, ENNReal.ofReal |g x| ∂μ) +
              ENNReal.ofReal ((C₂ / ((1 - θ) * t)) ^ 2) *
                (∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ)) *
              ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) := by gcongr
        _ = (∫⁻ x, K1 t x ∂μ) + ((∫⁻ x, K2a t x ∂μ) + (∫⁻ x, K2b t x ∂μ)) := by
            rw [add_mul, h1, h2]
        _ = (∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ) + (∫⁻ x, K2b t x ∂μ) := by
            rw [add_assoc]
    have hS_lt : MeasurableSet {p : ℝ × α | p.1 < |f p.2| / γ} :=
      measurableSet_lt measurable_fst ((hf_abs.comp measurable_snd).div_const γ)
    have hS_ge : MeasurableSet {p : ℝ × α | |f p.2| / γ ≤ p.1} :=
      measurableSet_le ((hf_abs.comp measurable_snd).div_const γ) measurable_fst
    have hK1_meas : Measurable (Function.uncurry K1) :=
      (measurable_const.mul
        ((((hf_abs.comp measurable_snd).sub (measurable_const.mul measurable_fst)).mul
          (measurable_fst.pow_const _)).ennreal_ofReal)).ite hS_lt measurable_const
    have hK2a_meas : Measurable (Function.uncurry K2a) :=
      (measurable_const.mul ((measurable_fst.pow_const _).ennreal_ofReal)).ite hS_lt measurable_const
    have hK2b_meas : Measurable (Function.uncurry K2b) :=
      (((measurable_const.mul ((hf.comp measurable_snd).pow_const 2)).ennreal_ofReal).mul
        ((measurable_fst.pow_const _).ennreal_ofReal)).ite hS_ge measurable_const
    have hK1_t : Measurable (fun t : ℝ => ∫⁻ x, K1 t x ∂μ) := hK1_meas.lintegral_prod_right'
    have hK2a_t : Measurable (fun t : ℝ => ∫⁻ x, K2a t x ∂μ) := hK2a_meas.lintegral_prod_right'
    have hK12_t : Measurable (fun t : ℝ => (∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ)) :=
      hK1_t.add hK2a_t
    have hint_le : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ) +
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2a t x ∂μ) +
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2b t x ∂μ) := by
      have hstep : ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
          ∫⁻ t in Ioi (0 : ℝ), ((∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ) + (∫⁻ x, K2b t x ∂μ)) :=
        setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)
      have hsplit1 : ∫⁻ t in Ioi (0 : ℝ), ((∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ) + (∫⁻ x, K2b t x ∂μ)) =
          (∫⁻ t in Ioi (0 : ℝ), ((∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ))) +
          (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2b t x ∂μ) :=
        lintegral_add_left hK12_t _
      have hsplit2 : ∫⁻ t in Ioi (0 : ℝ), ((∫⁻ x, K1 t x ∂μ) + (∫⁻ x, K2a t x ∂μ)) =
          (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ) + (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2a t x ∂μ) :=
        lintegral_add_left hK1_t _
      rw [hsplit1, hsplit2] at hstep
      exact hstep
    have hterm1 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ =
        ENNReal.ofReal ((4 / 3 : ℝ) * C₁ / (θ * Real.sqrt γ)) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
      rw [lintegral_lintegral_swap hK1_meas.aemeasurable,
        ← lintegral_const_mul _ ((hf_abs.pow_const _).ennreal_ofReal)]
      refine lintegral_congr fun x => ?_
      have hfactor : ∀ t : ℝ, K1 t x = ENNReal.ofReal (C₁ / θ) *
          (if t < |f x| / γ then ENNReal.ofReal ((|f x| - γ * t) * t ^ (-(1 / 2 : ℝ))) else 0) := by
        intro t; by_cases hx : t < |f x| / γ <;> simp [K1, hx]
      simp_rw [hfactor]
      have hm_in : Measurable (fun t : ℝ =>
          if t < |f x| / γ then ENNReal.ofReal ((|f x| - γ * t) * t ^ (-(1 / 2 : ℝ))) else 0) :=
        (((measurable_const.sub (measurable_const.mul measurable_id)).mul
          (measurable_id.pow_const _)).ennreal_ofReal).ite
          (measurableSet_lt measurable_id measurable_const) measurable_const
      rw [lintegral_const_mul _ hm_in, lintegral_Ioi_lt_soft_term1 (abs_nonneg (f x)) hγ,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hterm2a : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2a t x ∂μ =
        ENNReal.ofReal ((2 / 3 : ℝ) * C₂ ^ 2 * Real.sqrt γ / (1 - θ) ^ 2) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
      rw [lintegral_lintegral_swap hK2a_meas.aemeasurable,
        ← lintegral_const_mul _ ((hf_abs.pow_const _).ennreal_ofReal)]
      refine lintegral_congr fun x => ?_
      have hfactor : ∀ t : ℝ, K2a t x = ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2 * γ ^ 2) *
          (if t < |f x| / γ then ENNReal.ofReal (t ^ (1 / 2 : ℝ)) else 0) := by
        intro t; by_cases hx : t < |f x| / γ <;> simp [K2a, hx]
      simp_rw [hfactor]
      have hm_in : Measurable (fun t : ℝ =>
          if t < |f x| / γ then ENNReal.ofReal (t ^ (1 / 2 : ℝ)) else 0) :=
        ((measurable_id.pow_const _).ennreal_ofReal).ite
          (measurableSet_lt measurable_id measurable_const) measurable_const
      rw [lintegral_const_mul _ hm_in, lintegral_Ioi_lt_rpow_half (div_nonneg (abs_nonneg _) hγ.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow (abs_nonneg _) hγ.le, Real.sqrt_eq_rpow]
      have hγ32 : γ ^ (3 / 2 : ℝ) = γ * γ ^ (1 / 2 : ℝ) := by
        conv_rhs => lhs; rw [← Real.rpow_one γ]
        rw [← Real.rpow_add hγ]; norm_num
      have hγ_sq : γ ^ 2 = γ * (γ ^ (1 / 2 : ℝ) * γ ^ (1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hγ]; norm_num; ring
      rw [hγ32, hγ_sq]
      field_simp [ne_of_gt hγ, ne_of_gt (Real.rpow_pos_of_pos hγ (1 / 2 : ℝ)), ne_of_gt h1θ]
    have hterm2b : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2b t x ∂μ =
        ENNReal.ofReal (2 * C₂ ^ 2 * Real.sqrt γ / (1 - θ) ^ 2) *
          ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂μ := by
      rw [lintegral_lintegral_swap hK2b_meas.aemeasurable,
        ← lintegral_const_mul _ ((hf_abs.pow_const _).ennreal_ofReal)]
      refine lintegral_congr fun x => ?_
      by_cases hfx : f x = 0
      · have h0 : ∀ t : ℝ, K2b t x = 0 := fun t => by simp [K2b, hfx]
        simp_rw [h0]
        simp [hfx, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      · have habs_pos : 0 < |f x| := abs_pos.mpr hfx
        have hfactor : ∀ t : ℝ, K2b t x = ENNReal.ofReal ((C₂ / (1 - θ)) ^ 2 * (f x) ^ 2) *
            (if |f x| / γ ≤ t then ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) else 0) := by
          intro t; by_cases hx : |f x| / γ ≤ t <;> simp [K2b, hx]
        simp_rw [hfactor]
        have hm_in : Measurable (fun t : ℝ =>
            if |f x| / γ ≤ t then ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) else 0) :=
          ((measurable_id.pow_const _).ennreal_ofReal).ite
            (measurableSet_le measurable_const measurable_id) measurable_const
        rw [lintegral_const_mul _ hm_in, lintegral_Ioi_ge_rpow_neg_three_halves (div_pos habs_pos hγ),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.div_rpow habs_pos.le hγ.le, Real.rpow_neg habs_pos.le, Real.rpow_neg hγ.le,
          Real.sqrt_eq_rpow]
        have h32 : (f x) ^ 2 * (|f x| ^ (1 / 2 : ℝ))⁻¹ = |f x| ^ (3 / 2 : ℝ) := by
          rw [← sq_abs (f x), ← Real.rpow_natCast |f x| 2, ← Real.rpow_neg habs_pos.le,
            ← Real.rpow_add habs_pos]; norm_num
        have hdiv : (|f x| ^ (1 / 2 : ℝ))⁻¹ / (γ ^ (1 / 2 : ℝ))⁻¹ =
            (|f x| ^ (1 / 2 : ℝ))⁻¹ * γ ^ (1 / 2 : ℝ) := by
          rw [div_eq_mul_inv, inv_inv]
        rw [hdiv]
        calc (C₂ / (1 - θ)) ^ 2 * (f x) ^ 2 * (2 * ((|f x| ^ (1 / 2 : ℝ))⁻¹ * γ ^ (1 / 2 : ℝ)))
            = (2 * C₂ ^ 2 * γ ^ (1 / 2 : ℝ) / (1 - θ) ^ 2) * ((f x) ^ 2 * (|f x| ^ (1 / 2 : ℝ))⁻¹) := by
              field_simp [ne_of_gt h1θ]
          _ = 2 * C₂ ^ 2 * γ ^ (1 / 2 : ℝ) / (1 - θ) ^ 2 * |f x| ^ (3 / 2 : ℝ) := by rw [h32]
    have hcomb : ENNReal.ofReal (3 / 2 : ℝ) *
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < |T f x|} * ENNReal.ofReal (t ^ ((3 / 2 : ℝ) - 1)) ≤
        ENNReal.ofReal (3 / 2 : ℝ) *
          ((∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K1 t x ∂μ) +
           (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2a t x ∂μ) +
           (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K2b t x ∂μ)) := by gcongr
    rw [hterm1, hterm2a, hterm2b, ← add_mul, ← add_mul, ← mul_assoc] at hcomb
    refine le_trans hcomb (le_of_eq ?_)
    congr 1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hγ_sqrt]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsC₁_sq : Real.sqrt C₁ ^ 2 = C₁ := Real.sq_sqrt hC₁.le
    have hsθ_sq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ0.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
      ne_of_gt (Real.sqrt_pos.mpr hC₁), ne_of_gt (Real.sqrt_pos.mpr hθ0),
      ne_of_gt h1θ, ne_of_gt hC₂, ne_of_gt hθ0]
    rw [hs2_sq, hsC₁_sq, hsθ_sq]; ring
  have hp_ne0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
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
  have hconst_six :
      (4 * Real.sqrt 2 * Real.sqrt C₁ * C₂ / (Real.sqrt (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ))) ^ (2 / 3 : ℝ) =
        6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by
    have hbase_nn :
        0 ≤ 4 * Real.sqrt 2 * Real.sqrt C₁ * C₂ / (Real.sqrt (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ)) := by
      positivity
    have hsq_eq :
        (4 * Real.sqrt 2 * Real.sqrt C₁ * C₂ / (Real.sqrt (1 / 3 : ℝ) * (1 - 1 / 3 : ℝ))) ^ 2 =
          216 * C₁ * C₂ ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs13 : Real.sqrt (1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
      have hsC₁ : Real.sqrt C₁ ^ 2 = C₁ := Real.sq_sqrt hC₁.le
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hs2, hs13, hsC₁]
      ring
    have h23 : (2 / 3 : ℝ) = (2 : ℕ) * (1 / 3 : ℝ) := by norm_num
    have h216 : (216 : ℝ) ^ (1 / 3 : ℝ) = 6 := by
      have h63 : (216 : ℝ) = (6 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h63, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    rw [h23, Real.rpow_mul hbase_nn, Real.rpow_natCast, hsq_eq,
      Real.mul_rpow (by positivity) (sq_nonneg C₂),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 216) hC₁.le, h216,
      ← Real.rpow_natCast C₂ 2, ← Real.rpow_mul hC₂.le]
  have heLp_six : eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal (6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ := by
    rw [heLp_eq (T f) (hmeas f hf), heLp_eq f hf]
    have hpow := ENNReal.rpow_le_rpow hopt_lint (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2 / 3),
      hconst_six] at hpow
    exact hpow
  have hamgm : 6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) ≤ 2 * C₁ + 4 * C₂ := by
    have hcube : (6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3 ≤ (2 * C₁ + 4 * C₂) ^ 3 := by
      have hlhs : (6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3 = 216 * C₁ * C₂ ^ 2 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (C₁ ^ (1 / 3 : ℝ)) 3,
          ← Real.rpow_mul hC₁.le, ← Real.rpow_natCast (C₂ ^ (2 / 3 : ℝ)) 3,
          ← Real.rpow_mul hC₂.le]
        norm_num
      rw [hlhs]
      have hdiff : (2 * C₁ + 4 * C₂) ^ 3 - 216 * C₁ * C₂ ^ 2 =
          8 * (C₁ - C₂) ^ 2 * (C₁ + 8 * C₂) := by ring
      have hnn : 0 ≤ 8 * (C₁ - C₂) ^ 2 * (C₁ + 8 * C₂) := by positivity
      linarith
    have h13 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hr1 : ((6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3) ^ (1 / 3 : ℝ) =
        6 * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hr2 : ((2 * C₁ + 4 * C₂) ^ 3) ^ (1 / 3 : ℝ) = 2 * C₁ + 4 * C₂ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hr1, hr2] at h13
    exact h13
  have heLp_lin : eLpNorm (T f) (ENNReal.ofReal (3 / 2 : ℝ)) μ ≤
      ENNReal.ofReal (2 * C₁ + 4 * C₂) * eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) μ :=
    le_trans heLp_six (by gcongr)
  have hlt : (6 : ℝ) < (243 : ℝ) ^ (1 / 3 : ℝ) := by
    have h6 : ((6 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 6 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
    rw [← h6]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hmain, heLp_six, heLp_lin, hlt⟩

end MorpheusNS17
