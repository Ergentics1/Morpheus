-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Contracting
public import MorpheusNS17.LeiLinModeSpace

/-!
# Morpheus Paper #17 — Global-in-Time Existence & Uniqueness of 3D Navier–Stokes Mild Solutions in `𝒳⁻¹(𝕋³)` (`MorpheusNS17.LeiLinNavierStokes`)

Proves genuine global-in-time existence and uniqueness of divergence-free mild solutions to the
3D incompressible Navier–Stokes equations on `𝕋³` in the critical Lei–Lin (2011) Fourier Wiener
space `L∞(0, T; 𝒳⁻¹(𝕋³)) ∩ L¹(0, T; 𝒳¹(𝕋³))` for EVERY viscosity `ν > 0`, EVERY horizon `T ≥ 0`,
and EVERY divergence-free initial velocity `u₀ ∈ 𝒳⁻¹(𝕋³)` satisfying the `T`-independent critical
smallness condition `‖u₀‖_{𝒳⁻¹} < ν / 8`.

Uses `MorpheusNS17.LeiLinModeSpace` (`ModeSpace ν T hν hT k`, `lp.completeSpace`, `heatFlow`,
`exp_conv_l1_le`) together with Mathlib4's Banach Fixed-Point Theorem
(`ContractingWith.exists_fixedPoint'`) on the closed complete divergence-free ball `B_R` of radius
`R = (ν / 2) * (1 - √(1 - 8 ‖u₀‖_{𝒳⁻¹} / ν)) < ν / 2`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped Topology ENNReal

section DuhamelAndFixedPoint

/-- For `u, v ∈ lp (ModeSpace ν T hν hT) 1` with `u` divergence-free,
for every mode `k : NZ3`, the Fourier convolution series `s ↦ ∑' p, nsConvTerm (u s) (v s) k p`
is Bochner integrable on `Icc 0 T` with `2 * |k|⁻¹ * ∫₀ᵀ ‖B(u(s), v(s))_k‖ ds ≤ ν⁻¹ ∑'_{p+q=k} ‖u p‖ ‖v q‖`,
and `p ↦ ‖nsConvTerm (u s) (v s) k p‖` is summable for almost every `s ∈ Icc 0 T`. -/
lemma nsBilinear_integrable_and_bound {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0) (k : NZ3) :
    (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      Summable (fun p : NZ3 => ‖nsConvTerm (evalAt u s) (evalAt v s) k p‖)) ∧
    IntegrableOn (fun s => nsBilinear (evalAt u s) (evalAt v s) k) (Icc (0 : ℝ) T) volume ∧
    2 * ((kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖) ≤
      ν⁻¹ * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 := by
  let F : NZ3 → ℝ → Vec3C := fun p s => nsConvTerm (evalAt u s) (evalAt v s) k p
  have hF_cont : ∀ p : NZ3, Continuous (F p) := by
    intro p
    dsimp only [F, nsConvTerm]
    split_ifs with h
    · have hdot : Continuous (fun s => kDotC (k.1 - p.1) (evalAt u s p)) := by
        unfold kDotC
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i).comp (u p).eval_continuous)
      exact hdot.smul (v ⟨k.1 - p.1, h⟩).eval_continuous
    · exact continuous_const
  have hF_pt_le : ∀ p : NZ3, ∀ s : ℝ,
      ‖F p s‖ ≤ kNorm k * (if h : k.1 - p.1 ≠ 0 then ‖evalAt u s p‖ * ‖evalAt v s ⟨k.1 - p.1, h⟩‖ else 0) := by
    intro p s
    dsimp only [F, nsConvTerm]
    split_ifs with h
    · rw [norm_smul, kDotC_sub]
      have h0 : kDotC p.1 (evalAt u s p) = 0 := hdiv p (clampIcc hT s)
      rw [h0, sub_zero]
      have hcs := norm_kDotC_le k (evalAt u s p)
      have hmul := mul_le_mul_of_nonneg_right hcs (norm_nonneg (evalAt v s ⟨k.1 - p.1, h⟩))
      linarith [mul_assoc (kNorm k) ‖evalAt u s p‖ ‖evalAt v s ⟨k.1 - p.1, h⟩‖]
    · simp
  have hF_int_le : ∀ p : NZ3,
      ∫ s in (0 : ℝ)..T, ‖F p s‖ ≤
        (kNorm k / (2 * ν)) * (if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0) := by
    intro p
    split_ifs with h
    · have hmono := intervalIntegral.integral_mono_on hT
        ((hF_cont p).norm.intervalIntegrable (μ := volume) 0 T)
        ((((u p).eval_continuous.norm.mul (v ⟨k.1 - p.1, h⟩).eval_continuous.norm).const_mul (kNorm k)).intervalIntegrable (μ := volume) 0 T)
        (fun s _ => by simpa [evalAt, h] using hF_pt_le p s)
      rw [intervalIntegral.integral_const_mul] at hmono
      have hmono' : ∫ s in (0 : ℝ)..T, ‖F p s‖ ≤
          kNorm k * ∫ s in (0 : ℝ)..T, ‖evalAt u s p‖ * ‖evalAt v s ⟨k.1 - p.1, h⟩‖ := by
        simpa [evalAt, Pi.mul_apply] using hmono
      have h2 := two_mul_int_norm_prod_le u v p ⟨k.1 - p.1, h⟩
      have hkpos := kNorm_pos k
      have h1 : ∫ s in (0 : ℝ)..T, ‖evalAt u s p‖ * ‖evalAt v s ⟨k.1 - p.1, h⟩‖ ≤
          (2 * ν)⁻¹ * (‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖) := by
        have hdiv : (2 * ν)⁻¹ * (‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖) = (ν⁻¹ * ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖) / 2 := by
          field_simp [ne_of_gt hν]
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hkpos.le
      have halg : kNorm k * ((2 * ν)⁻¹ * (‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖)) =
          (kNorm k / (2 * ν)) * (‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖) := by ring
      linarith
    · have hzero : ∀ s, ‖F p s‖ = 0 := fun s => by simp [F, nsConvTerm, h]
      simp [hzero]
  have hconv_k := (tsum_conv_nonneg_le (fun p => norm_nonneg (u p)) (fun q => norm_nonneg (v q))
    (lp1_summable_norm u) (lp1_summable_norm v)).1 k
  have hsum_int : Summable (fun p : NZ3 => ∫ s in (0 : ℝ)..T, ‖F p s‖) :=
    Summable.of_nonneg_of_le
      (fun p => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _)
      hF_int_le (hconv_k.mul_left (kNorm k / (2 * ν)))
  have hF_enorm_m : ∀ p : NZ3, Measurable (fun s : ℝ => ‖F p s‖ₑ) := fun p => by
    have heq : (fun s : ℝ => ‖F p s‖ₑ) = fun s => ENNReal.ofReal ‖F p s‖ := by
      funext s; exact (ofReal_norm (F p s)).symm
    rw [heq]; exact (hF_cont p).norm.measurable.ennreal_ofReal
  have henorm_eq : ∀ p : NZ3,
      ∫⁻ s in Icc (0 : ℝ) T, ‖F p s‖ₑ ∂volume = ENNReal.ofReal (∫ s in (0 : ℝ)..T, ‖F p s‖) := by
    intro p
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hF_cont p).norm.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
    exact lintegral_congr fun s => (ofReal_norm (F p s)).symm
  have htsum_ne_top : ∑' p : NZ3, ∫⁻ s in Icc (0 : ℝ) T, ‖F p s‖ₑ ∂volume ≠ ∞ := by
    simp_rw [henorm_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun p => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _) hsum_int]
    exact ENNReal.ofReal_ne_top
  have hlint_swap : ∫⁻ s in Icc (0 : ℝ) T, ∑' p : NZ3, ‖F p s‖ₑ ∂volume ≠ ∞ := by
    rw [lintegral_tsum fun p => (hF_enorm_m p).aemeasurable]
    exact htsum_ne_top
  have hae_fin : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), (∑' p : NZ3, ‖F p s‖ₑ) < ∞ :=
    ae_lt_top (Measurable.tsum hF_enorm_m) hlint_swap
  have hae_sum : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), Summable (fun p : NZ3 => ‖F p s‖) := by
    filter_upwards [hae_fin] with s hs
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hs.ne)
  have hsum_meas : AEStronglyMeasurable (fun s => ∑' p : NZ3, F p s) (volume.restrict (Icc (0 : ℝ) T)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset NZ3))
      (f := fun S : Finset NZ3 => fun s => ∑ p ∈ S, F p s)
      (fun S => (continuous_finsetSum S fun p _ => hF_cont p).aestronglyMeasurable) ?_
    filter_upwards [hae_sum] with s hs
    exact (hs.of_norm).hasSum
  have hleray_cont : Continuous (fun w : Vec3C => (-Complex.I) • lerayProjC k w) := by
    have hdot_c : Continuous (fun w : Vec3C => kDotC k.1 w) := by
      unfold kDotC
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i)
    have hproj_c : Continuous (fun w : Vec3C => lerayProjC k w) :=
      continuous_id.sub ((hdot_c.div_const (kSq k : ℂ)).smul continuous_const)
    exact hproj_c.const_smul (-Complex.I)
  have hB_meas : AEStronglyMeasurable (fun s => nsBilinear (evalAt u s) (evalAt v s) k)
      (volume.restrict (Icc (0 : ℝ) T)) :=
    hleray_cont.comp_aestronglyMeasurable hsum_meas
  have hB_enorm_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ‖nsBilinear (evalAt u s) (evalAt v s) k‖ₑ ≤ ∑' p : NZ3, ‖F p s‖ₑ := by
    filter_upwards [hae_sum] with s hs
    have h1 : ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ≤ ∑' p : NZ3, ‖F p s‖ := by
      unfold nsBilinear
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact le_trans (norm_lerayProjC_le k _) (norm_tsum_le_tsum_norm hs)
    have h2 : ENNReal.ofReal ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ≤
        ENNReal.ofReal (∑' p : NZ3, ‖F p s‖) := ENNReal.ofReal_le_ofReal h1
    rw [ofReal_norm, ENNReal.ofReal_tsum_of_nonneg (fun p => norm_nonneg _) hs] at h2
    simpa [ofReal_norm] using h2
  have hB_int : IntegrableOn (fun s => nsBilinear (evalAt u s) (evalAt v s) k) (Icc (0 : ℝ) T) volume :=
    ⟨hB_meas, lt_of_le_of_lt (lintegral_mono_ae hB_enorm_ae) (lt_top_iff_ne_top.mpr hlint_swap)⟩
  have hB_int_bound : ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ≤
      ∑' p : NZ3, ∫ s in (0 : ℝ)..T, ‖F p s‖ := by
    have hnn_rhs : 0 ≤ ∑' p : NZ3, ∫ s in (0 : ℝ)..T, ‖F p s‖ :=
      tsum_nonneg fun p => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hB_int.norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg
        (fun p => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _) hsum_int]
    have h1 : (∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ∂volume) =
        ∫⁻ s in Icc (0 : ℝ) T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ₑ ∂volume :=
      lintegral_congr fun s => ofReal_norm _
    rw [h1]
    calc ∫⁻ s in Icc (0 : ℝ) T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ₑ ∂volume
        ≤ ∫⁻ s in Icc (0 : ℝ) T, ∑' p : NZ3, ‖F p s‖ₑ ∂volume := lintegral_mono_ae hB_enorm_ae
      _ = ∑' p : NZ3, ∫⁻ s in Icc (0 : ℝ) T, ‖F p s‖ₑ ∂volume :=
          lintegral_tsum fun p => (hF_enorm_m p).aemeasurable
      _ = ∑' p : NZ3, ENNReal.ofReal (∫ s in (0 : ℝ)..T, ‖F p s‖) := by simp_rw [henorm_eq]
  have htsum_F_le : ∑' p : NZ3, (∫ s in (0 : ℝ)..T, ‖F p s‖) ≤
      (kNorm k / (2 * ν)) * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 := by
    rw [← tsum_mul_left]
    exact hsum_int.tsum_le_tsum hF_int_le (hconv_k.mul_left (kNorm k / (2 * ν)))
  have hfinal : 2 * ((kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖) ≤
      ν⁻¹ * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 := by
    have hkpos := kNorm_pos k
    have hle := le_trans hB_int_bound htsum_F_le
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * (kNorm k)⁻¹ by positivity)
    have hsimp : 2 * (kNorm k)⁻¹ * (kNorm k / (2 * ν)) = ν⁻¹ := by
      field_simp [ne_of_gt hkpos, ne_of_gt hν]
    rw [← mul_assoc (2 * (kNorm k)⁻¹), hsimp, mul_assoc (2 : ℝ)] at hmul
    exact hmul
  exact ⟨hae_sum, hB_int, hfinal⟩

/-- Continuous `ℝ`-linear functional `w ↦ kDotC k w` for commuting `k ·` across Bochner integrals. -/
noncomputable def kDotCLM (k : Fin 3 → ℤ) : Vec3C →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := kDotC k
      map_add' := kDotC_add k
      map_smul' := fun r w => by simp [kDotC_rsmul, Complex.real_smul] }
    (Real.sqrt (∑ i : Fin 3, ((k i : ℝ) ^ 2)))
    (fun w => by
      by_cases hk : k = 0
      · subst hk; simp [kDotC]
      · exact norm_kDotC_le ⟨k, hk⟩ w)

lemma kDotCLM_apply (k : Fin 3 → ℤ) (w : Vec3C) : kDotCLM k w = kDotC k w := rfl

/-- Raw Duhamel mode trajectory `t ↦ ∫ s in 0..t, exp(-ν ‖k‖² (t - s)) • B(u(s), v(s))_k`. -/
noncomputable def duhamelFun {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1) (k : NZ3) (t : ℝ) : Vec3C :=
  ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) • nsBilinear (evalAt u s) (evalAt v s) k

lemma duhamelFun_continuousOn {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0) (k : NZ3) :
    ContinuousOn (duhamelFun u v k) (Icc (0 : ℝ) T) := by
  have hB_int := (nsBilinear_integrable_and_bound u v hdiv k).2.1
  have hrew : ∀ t ∈ Icc (0 : ℝ) T,
      duhamelFun u v k t =
        (Real.exp (-(ν * kSq k * t)) : ℝ) •
          ∫ s in (0 : ℝ)..t, (Real.exp (ν * kSq k * s) : ℝ) • nsBilinear (evalAt u s) (evalAt v s) k := by
    intro t _
    unfold duhamelFun
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [smul_smul, ← Real.exp_add]; congr 2; ring
  refine ContinuousOn.congr ?_ hrew
  have hexp_c : ContinuousOn (fun t : ℝ => Real.exp (-(ν * kSq k * t))) (Icc (0 : ℝ) T) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))).continuousOn
  have hint_eB : IntegrableOn
      (fun s => (Real.exp (ν * kSq k * s) : ℝ) • nsBilinear (evalAt u s) (evalAt v s) k)
      (uIcc (0 : ℝ) T) volume := by
    rw [uIcc_of_le hT]
    have hce : Continuous (fun s : ℝ => Real.exp (ν * kSq k * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    refine Integrable.mono' (hB_int.norm.const_mul (Real.exp (ν * kSq k * T)))
      (hce.aestronglyMeasurable.smul hB_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.2]))
      (norm_nonneg (nsBilinear (evalAt u s) (evalAt v s) k))
  exact hexp_c.smul (by simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint_eB)

lemma duhamelFun_divFree {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0)
    (k : NZ3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    kDotC k.1 (duhamelFun u v k t) = 0 := by
  have hB_int := (nsBilinear_integrable_and_bound u v hdiv k).2.1
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have hint_eB : IntegrableOn
      (fun s => (Real.exp (-(ν * kSq k * (t - s))) : ℝ) • nsBilinear (evalAt u s) (evalAt v s) k)
      (Ioc (0 : ℝ) t) volume := by
    have hB_t := hB_int.mono_set (Ioc_subset_Icc_self.trans hsub)
    have hce : Continuous (fun s : ℝ => Real.exp (-(ν * kSq k * (t - s)))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    refine Integrable.mono' (hB_t.norm.const_mul 1)
      (hce.aestronglyMeasurable.smul hB_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
    have hle0 : -(ν * kSq k * (t - s)) ≤ 0 := by
      have : 0 ≤ ν * kSq k * (t - s) := mul_nonneg hνk.le (sub_nonneg.mpr hs.2)
      linarith
    simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hle0)
      (norm_nonneg (nsBilinear (evalAt u s) (evalAt v s) k))
  rw [← kDotCLM_apply, duhamelFun, intervalIntegral.integral_of_le ht.1,
    ← (kDotCLM k.1).integral_comp_comm hint_eB]
  have hzero : ∀ s : ℝ, kDotCLM k.1
      ((Real.exp (-(ν * kSq k * (t - s))) : ℝ) • nsBilinear (evalAt u s) (evalAt v s) k) = 0 := by
    intro s
    rw [kDotCLM_apply, kDotC_rsmul]
    unfold nsBilinear
    rw [kDotC_smul, kDotC_lerayProjC, mul_zero, mul_zero]
  simp [hzero]

noncomputable def duhamelMode {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0) (k : NZ3) :
    ModeSpace ν T hν hT k :=
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Icc (0 : ℝ) T => duhamelFun u v k t.1,
     (duhamelFun_continuousOn u v hdiv k).comp_continuous continuous_subtype_val (fun t => t.2)⟩⟩

lemma duhamelMode_norm_le {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0) (k : NZ3) :
    ‖duhamelMode u v hdiv k‖ ≤
      ν⁻¹ * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 := by
  have hB_all := nsBilinear_integrable_and_bound u v hdiv k
  have hB_int := hB_all.2.1
  have hB_bound := hB_all.2.2
  rw [ModeSpace.norm_def]
  have hpt_norm : ∀ t ∈ Icc (0 : ℝ) T,
      ‖duhamelFun u v k t‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(ν * kSq k * (t - s))) *
          ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    intro t ht
    unfold duhamelFun
    calc ‖∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (evalAt u s) (evalAt v s) k‖
        ≤ ∫ s in (0 : ℝ)..t, ‖(Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (evalAt u s) (evalAt v s) k‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in (0 : ℝ)..t, Real.exp (-(ν * kSq k * (t - s))) *
            ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsup : ‖(duhamelMode u v hdiv k).toBCF‖ ≤
      ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    refine (BoundedContinuousFunction.norm_le
      (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)).mpr fun t => ?_
    simp only [duhamelMode, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have h1 := hpt_norm t.1 t.2
    have hsub : Icc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right t.2.2
    have hBn_t : IntegrableOn (fun s => ‖nsBilinear (evalAt u s) (evalAt v s) k‖) (Icc (0 : ℝ) t.1) volume :=
      (hB_int.mono_set hsub).norm
    have hB_int_t : IntervalIntegrable (fun s => ‖nsBilinear (evalAt u s) (evalAt v s) k‖) volume 0 t.1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr hBn_t
    have hce_t : IntervalIntegrable (fun s => Real.exp (-(ν * kSq k * (t.1 - s))) *
        ‖nsBilinear (evalAt u s) (evalAt v s) k‖) volume 0 t.1 := by
      have hc : Continuous (fun s => Real.exp (-(ν * kSq k * (t.1 - s)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
      refine Integrable.mono' (hBn_t.norm.const_mul 1)
        (hc.aestronglyMeasurable.mul hBn_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      have hle0 : -(ν * kSq k * (t.1 - s)) ≤ 0 := by
        have : 0 ≤ ν * kSq k * (t.1 - s) := mul_nonneg hνk.le (sub_nonneg.mpr hs.2)
        linarith
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hle0)
        (norm_nonneg ‖nsBilinear (evalAt u s) (evalAt v s) k‖)
    have h2 : ∫ s in (0 : ℝ)..t.1, Real.exp (-(ν * kSq k * (t.1 - s))) *
          ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ≤
        ∫ s in (0 : ℝ)..t.1, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
      refine intervalIntegral.integral_mono_on t.2.1 hce_t hB_int_t fun s hs => ?_
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      have hexp : Real.exp (-(ν * kSq k * (t.1 - s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [norm_nonneg (nsBilinear (evalAt u s) (evalAt v s) k)]
    have h3 : ∫ s in (0 : ℝ)..t.1, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ≤
        ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set (hB_int.mono_set Ioc_subset_Icc_self).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 t.2.2⟩)
    exact le_trans (le_trans h1 h2) h3
  have hl1 : ∫ t in (0 : ℝ)..T, ‖(duhamelMode u v hdiv k).toBCF (clampIcc hT t)‖ ≤
      (ν * kSq k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    have hton := exp_conv_l1_le (mul_pos hν (kSq_pos k)) hT
      (fun s _ => norm_nonneg (nsBilinear (evalAt u s) (evalAt v s) k)) hB_int.norm
    have hinner_cont := exp_conv_continuousOn (mul_pos hν (kSq_pos k)) hT hB_int.norm
    have hle_int : ∫ t in (0 : ℝ)..T, ‖(duhamelMode u v hdiv k).toBCF (clampIcc hT t)‖ ≤
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          Real.exp (-(ν * kSq k * (t - s))) * ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
      refine intervalIntegral.integral_mono_on hT
        ((duhamelMode u v hdiv k).norm_eval_intervalIntegrable 0 T)
        (hinner_cont.intervalIntegrable_of_Icc hT) fun t ht => ?_
      rw [clampIcc_of_mem hT ht]
      exact hpt_norm t ht
    exact le_trans hle_int hton
  have h1 : (kNorm k)⁻¹ * ‖(duhamelMode u v hdiv k).toBCF‖ ≤
      (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ :=
    mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr (kNorm_pos k).le)
  have h2 : ν * kNorm k * ∫ t in (0 : ℝ)..T, ‖(duhamelMode u v hdiv k).toBCF (clampIcc hT t)‖ ≤
      (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    have hmul := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hν.le (kNorm_pos k).le)
    have hsimp : ν * kNorm k * ((ν * kSq k)⁻¹ *
          ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖) =
        (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
      rw [← kNorm_sq k]
      field_simp [ne_of_gt hν, ne_of_gt (kNorm_pos k)]
    linarith
  linarith

noncomputable def duhamelOp {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0) :
    lp (ModeSpace ν T hν hT) 1 :=
  ⟨duhamelMode u v hdiv, by
    change Memℓp (duhamelMode u v hdiv) 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    have hconv := tsum_conv_nonneg_le (fun p => norm_nonneg (u p)) (fun q => norm_nonneg (v q))
      (lp1_summable_norm u) (lp1_summable_norm v)
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (duhamelMode_norm_le u v hdiv) (hconv.2.1.mul_left ν⁻¹)⟩

lemma norm_duhamelOp_le {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0) :
    ‖duhamelOp u v hdiv‖ ≤ ν⁻¹ * ‖u‖ * ‖v‖ := by
  rw [lp1_norm_eq, lp1_norm_eq, lp1_norm_eq]
  have hconv := tsum_conv_nonneg_le (fun p => norm_nonneg (u p)) (fun q => norm_nonneg (v q))
    (lp1_summable_norm u) (lp1_summable_norm v)
  have hsum_d := lp1_summable_norm (duhamelOp u v hdiv)
  calc ∑' k : NZ3, ‖duhamelMode u v hdiv k‖
      ≤ ∑' k : NZ3, ν⁻¹ * (∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0) :=
        hsum_d.tsum_le_tsum (duhamelMode_norm_le u v hdiv) (hconv.2.1.mul_left ν⁻¹)
    _ = ν⁻¹ * ∑' k : NZ3, ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 :=
        tsum_mul_left
    _ ≤ ν⁻¹ * ((∑' p : NZ3, ‖u p‖) * (∑' q : NZ3, ‖v q‖)) :=
        mul_le_mul_of_nonneg_left hconv.2.2 (inv_nonneg.mpr hν.le)
    _ = ν⁻¹ * (∑' p : NZ3, ‖u p‖) * (∑' q : NZ3, ‖v q‖) := (mul_assoc _ _ _).symm

/-- Bilinear difference identity `𝒟(u, u) - 𝒟(v, v) = 𝒟(u - v, u) + 𝒟(v, u - v)` for
divergence-free `u, v ∈ lp (ModeSpace ν T hν hT) 1`. -/
lemma duhamelOp_sub_self {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1)
    (hdiv_u : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0)
    (hdiv_v : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0)
    (hdiv_sub : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 (((u - v) p).toBCF t) = 0) :
    duhamelOp u u hdiv_u - duhamelOp v v hdiv_v =
      duhamelOp (u - v) u hdiv_sub + duhamelOp v (u - v) hdiv_v := by
  refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
  rw [lp_toBCF_sub, lp_toBCF_add]
  change duhamelFun u u k t.1 - duhamelFun v v k t.1 =
    duhamelFun (u - v) u k t.1 + duhamelFun v (u - v) k t.1
  unfold duhamelFun
  have hI_uu := nsBilinear_integrable_and_bound u u hdiv_u k
  have hI_vv := nsBilinear_integrable_and_bound v v hdiv_v k
  have hI_du := nsBilinear_integrable_and_bound (u - v) u hdiv_sub k
  have hI_vd := nsBilinear_integrable_and_bound v (u - v) hdiv_v k
  have mk_ii : ∀ {w₁ w₂ : lp (ModeSpace ν T hν hT) 1},
      IntegrableOn (fun s => nsBilinear (evalAt w₁ s) (evalAt w₂ s) k) (Icc (0 : ℝ) T) volume →
      IntervalIntegrable
        (fun s => (Real.exp (-(ν * kSq k * (t.1 - s))) : ℝ) • nsBilinear (evalAt w₁ s) (evalAt w₂ s) k)
        volume 0 t.1 := by
    intro w₁ w₂ hB
    have hsub : Icc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right t.2.2
    have hB_t := hB.mono_set hsub
    have hce : Continuous (fun s : ℝ => Real.exp (-(ν * kSq k * (t.1 - s)))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
    refine Integrable.mono' (hB_t.norm.const_mul 1)
      (hce.aestronglyMeasurable.smul hB_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
    have hle0 : -(ν * kSq k * (t.1 - s)) ≤ 0 := by
      have : 0 ≤ ν * kSq k * (t.1 - s) := mul_nonneg hνk.le (sub_nonneg.mpr hs.2)
      linarith
    simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hle0)
      (norm_nonneg (nsBilinear (evalAt w₁ s) (evalAt w₂ s) k))
  rw [← intervalIntegral.integral_sub (mk_ii hI_uu.2.1) (mk_ii hI_vv.2.1),
    ← intervalIntegral.integral_add (mk_ii hI_du.2.1) (mk_ii hI_vd.2.1)]
  rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [← ae_restrict_iff' measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  have h1 := ae_restrict_of_ae_restrict_of_subset hsub hI_uu.1
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub hI_vv.1
  have h3 := ae_restrict_of_ae_restrict_of_subset hsub hI_du.1
  have h4 := ae_restrict_of_ae_restrict_of_subset hsub hI_vd.1
  filter_upwards [h1, h2, h3, h4] with s hsuu hsvv hsdu hsvdu
  rw [← smul_sub, ← smul_add]
  congr 1
  have hsuu' := hsuu.of_norm
  have hsvv' := hsvv.of_norm
  have hsdu' := hsdu.of_norm
  have hsvdu' := hsvdu.of_norm
  unfold nsBilinear
  rw [← smul_sub, ← smul_add, ← lerayProjC_sub, ← lerayProjC_add,
    ← hsuu'.tsum_sub hsvv', ← hsdu'.tsum_add hsvdu']
  congr 2
  refine tsum_congr fun p => ?_
  unfold nsConvTerm
  split_ifs with h
  · have hu_sub : evalAt (u - v) s p = evalAt u s p - evalAt v s p := lp_toBCF_sub u v p (clampIcc hT s)
    have hv_sub : evalAt (u - v) s ⟨k.1 - p.1, h⟩ =
        evalAt u s ⟨k.1 - p.1, h⟩ - evalAt v s ⟨k.1 - p.1, h⟩ :=
      lp_toBCF_sub u v ⟨k.1 - p.1, h⟩ (clampIcc hT s)
    have hdot_sub : kDotC (k.1 - p.1) (evalAt u s p - evalAt v s p) =
        kDotC (k.1 - p.1) (evalAt u s p) - kDotC (k.1 - p.1) (evalAt v s p) := by
      simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hu_sub, hv_sub, hdot_sub, sub_smul, smul_sub]
    abel
  · simp

/-- **Theorem 5.3 (Global-in-Time Existence & Uniqueness of 3D Incompressible Navier–Stokes
Mild Solutions in the Critical Lei–Lin Wiener Space `𝒳⁻¹(𝕋³)`):**
For EVERY viscosity `ν > 0`, EVERY finite horizon `T ≥ 0`, and EVERY divergence-free initial
velocity `u₀ : NZ3 → Vec3C` with `Summable (fun k => (kNorm k)⁻¹ * ‖u₀ k‖)` satisfying the
`T`-independent critical smallness condition `‖u₀‖_{𝒳⁻¹} < ν / 8`:
Let `R := (ν / 2) * (1 - √(1 - 8 ‖u₀‖_{𝒳⁻¹} / ν))` (so `0 ≤ R < ν / 2`).
1. **Global Existence:** There exists a continuous divergence-free mild solution `u` on `[0, T]`
   satisfying the exact 3D Navier–Stokes Duhamel integral equation with space-time norm `≤ R < ν / 2`
   and pointwise bound `‖u(t)‖_{𝒳⁻¹} ≤ R` for every `t ∈ [0, T]`.
2. **Global Uniqueness:** Any two continuous divergence-free mild solutions `u, v` on `[0, T]`
   with space-time norm `< ν / 2` coincide identically (`u k t = v k t` for all `k, t`). -/
theorem lei_lin_3d_ns_global_mild_existence_uniqueness
    (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : NZ3 → Vec3C)
    (hdiv₀ : ∀ k : NZ3, kDotC k.1 (u₀ k) = 0)
    (hu₀_sum : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u₀ k‖))
    (hsmall : chiNormM1 u₀ < ν / 8) :
    let R : ℝ := (ν / 2) * (1 - Real.sqrt (1 - 8 * chiNormM1 u₀ / ν))
    0 ≤ R ∧ R < ν / 2 ∧
    (∃ u : NZ3 → ℝ → Vec3C,
      (∀ k : NZ3, ContinuousOn (u k) (Icc (0 : ℝ) T)) ∧
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0) ∧
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
        u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
          ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (fun p => u p s) (fun p => u p s) k) ∧
      Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖) ∧
      (∑' k : NZ3,
        ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖)) ≤ R ∧
      (∀ t ∈ Icc (0 : ℝ) T, chiNormM1 (fun k => u k t) ≤ R)) ∧
    (∀ u v : NZ3 → ℝ → Vec3C,
      (∀ k : NZ3, ContinuousOn (u k) (Icc (0 : ℝ) T)) →
      (∀ k : NZ3, ContinuousOn (v k) (Icc (0 : ℝ) T)) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (v k t) = 0) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
        u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
          ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (fun p => u p s) (fun p => u p s) k) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
        v k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
          ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (fun p => v p s) (fun p => v p s) k) →
      Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖) →
      Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖) →
      (∑' k : NZ3,
        ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖)) < ν / 2 →
      (∑' k : NZ3,
        ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖)) < ν / 2 →
      ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, u k t = v k t) := by
  intro R
  have hchi0_nn : 0 ≤ chiNormM1 u₀ :=
    tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
  have hrad_pos : 0 < 1 - 8 * chiNormM1 u₀ / ν := by
    have hlt : 8 * chiNormM1 u₀ / ν < 1 := by rw [div_lt_one hν]; linarith
    linarith
  have hrad_le1 : 1 - 8 * chiNormM1 u₀ / ν ≤ 1 := by
    have hnn : 0 ≤ 8 * chiNormM1 u₀ / ν := div_nonneg (by linarith) hν.le
    linarith
  set s : ℝ := Real.sqrt (1 - 8 * chiNormM1 u₀ / ν)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr hrad_le1
  have hs_sq : s ^ 2 = 1 - 8 * chiNormM1 u₀ / ν := Real.sq_sqrt hrad_pos.le
  have hR_eq : R = (ν / 2) * (1 - s) := rfl
  have hR_nn : 0 ≤ R := mul_nonneg (by linarith) (by linarith)
  have hR_lt : R < ν / 2 := by rw [hR_eq]; nlinarith
  have hR_quad : 2 * chiNormM1 u₀ + ν⁻¹ * R ^ 2 = R := by
    rw [hR_eq]
    have h1 : 8 * chiNormM1 u₀ = ν * (1 - s ^ 2) := by
      have := congrArg (fun x => ν * x) hs_sq
      field_simp [ne_of_gt hν] at this ⊢; linarith
    field_simp [ne_of_gt hν]
    nlinarith [h1]
  let X := lp (ModeSpace ν T hν hT) 1
  let DivSet : Set X := { u | ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((u k).toBCF t) = 0 }
  let BR : Set X := DivSet ∩ Metric.closedBall (0 : X) R
  have hDiv_closed : IsClosed DivSet := by
    have hEq : DivSet = ⋂ k : NZ3, ⋂ t : Icc (0 : ℝ) T,
        { u : X | kDotC k.1 ((u k).toBCF t) = 0 } := by
      ext u; simp only [DivSet, mem_ofPred_eq, mem_iInter]
    rw [hEq]
    refine isClosed_iInter fun k => isClosed_iInter fun t => ?_
    have hcont_eval : Continuous (fun u : X => kDotC k.1 ((u k).toBCF t)) := by
      have hlip : LipschitzWith ⟨kNorm k ^ 2, sq_nonneg _⟩
          (fun u : X => kDotC k.1 ((u k).toBCF t)) := by
        refine LipschitzWith.of_dist_le_mul fun u v => ?_
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : kDotC k.1 ((u k).toBCF t) - kDotC k.1 ((v k).toBCF t) =
            kDotC k.1 (((u - v) k).toBCF t) := by
          rw [lp_toBCF_sub]
          simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hsub]
        change ‖kDotC k.1 (((u - v) k).toBCF t)‖ ≤ kNorm k ^ 2 * ‖u - v‖
        have h1 : ‖kDotC k.1 (((u - v) k).toBCF t)‖ ≤ kNorm k * ‖((u - v) k).toBCF t‖ :=
          norm_kDotC_le k _
        have h2 : ‖((u - v) k).toBCF t‖ ≤ ‖((u - v) k).toBCF‖ :=
          ((u - v) k).toBCF.norm_coe_le_norm t
        have h3 : ‖((u - v) k).toBCF‖ ≤ kNorm k * ‖(u - v) k‖ := ModeSpace.bcf_norm_le _
        have h4 : ‖(u - v) k‖ ≤ ‖u - v‖ := lp.norm_apply_le_norm (by norm_num) (u - v) k
        have hk := kNorm_pos k
        nlinarith [sq_nonneg (kNorm k)]
      exact hlip.continuous
    exact isClosed_eq hcont_eval continuous_const
  have hBR_closed : IsClosed BR := hDiv_closed.inter Metric.isClosed_closedBall
  have hBR_complete : IsComplete BR := hBR_closed.isComplete
  classical
  let Φ : X → X := fun u =>
    if h : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((u p).toBCF t) = 0 then
      heatFlow hν hT u₀ hu₀_sum + duhamelOp u u h
    else 0
  have hMapsTo : MapsTo Φ BR BR := by
    intro u ⟨hu_div, hu_ball⟩
    have hΦ_eq : Φ u = heatFlow hν hT u₀ hu₀_sum + duhamelOp u u hu_div := dite_eq_left hu_div
    rw [hΦ_eq]
    refine ⟨?_, ?_⟩
    · intro k t
      rw [lp_toBCF_add, kDotC_add]
      have h1 : kDotC k.1 ((heatFlow hν hT u₀ hu₀_sum k).toBCF t) = 0 := by
        simp only [heatFlow, heatMode, BoundedContinuousFunction.mkOfCompact_apply,
          ContinuousMap.coe_mk, kDotC_rsmul, hdiv₀ k, mul_zero]
      have h2 : kDotC k.1 ((duhamelOp u u hu_div k).toBCF t) = 0 :=
        duhamelFun_divFree u u hu_div k t.2
      rw [h1, h2, add_zero]
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hu_le : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball
      have h1 := norm_add_le (heatFlow hν hT u₀ hu₀_sum) (duhamelOp u u hu_div)
      have h2 := norm_heatFlow_le hν hT u₀ hu₀_sum
      have h3 := norm_duhamelOp_le u u hu_div
      have hsq : ‖u‖ * ‖u‖ ≤ R ^ 2 := by
        rw [sq]; exact mul_le_mul hu_le hu_le (norm_nonneg u) hR_nn
      have h4 : ν⁻¹ * ‖u‖ * ‖u‖ ≤ ν⁻¹ * R ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hν.le)
      linarith
  let K : NNReal := ⟨2 * R / ν, div_nonneg (by linarith) hν.le⟩
  have hK_lt1 : K < 1 := by
    change 2 * R / ν < 1; rw [div_lt_one hν]; linarith
  have hContract : ContractingWith K (hMapsTo.restrict Φ BR BR) := by
    refine ⟨hK_lt1, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (Φ u.1) (Φ v.1) ≤ (2 * R / ν) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    have hu_div := u.2.1
    have hv_div := v.2.1
    have hsub_div : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 (((u.1 - v.1) p).toBCF t) = 0 := by
      intro p t
      rw [lp_toBCF_sub]
      have hdot_sub : kDotC p.1 ((u.1 p).toBCF t - (v.1 p).toBCF t) =
          kDotC p.1 ((u.1 p).toBCF t) - kDotC p.1 ((v.1 p).toBCF t) := by
        simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hdot_sub, hu_div p t, hv_div p t, sub_self]
    have hΦu : Φ u.1 = heatFlow hν hT u₀ hu₀_sum + duhamelOp u.1 u.1 hu_div := dite_eq_left hu_div
    have hΦv : Φ v.1 = heatFlow hν hT u₀ hu₀_sum + duhamelOp v.1 v.1 hv_div := dite_eq_left hv_div
    rw [hΦu, hΦv, add_sub_add_left_eq_sub, duhamelOp_sub_self u.1 v.1 hu_div hv_div hsub_div]
    have h1 := norm_add_le (duhamelOp (u.1 - v.1) u.1 hsub_div) (duhamelOp v.1 (u.1 - v.1) hv_div)
    have h2 := norm_duhamelOp_le (u.1 - v.1) u.1 hsub_div
    have h3 := norm_duhamelOp_le v.1 (u.1 - v.1) hv_div
    have hu_le : ‖u.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using u.2.2
    have hv_le : ‖v.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using v.2.2
    have hnn_d : 0 ≤ ‖u.1 - v.1‖ := norm_nonneg _
    have hnn_ν : 0 ≤ ν⁻¹ := inv_nonneg.mpr hν.le
    have ha : ν⁻¹ * ‖u.1 - v.1‖ * ‖u.1‖ ≤ ν⁻¹ * ‖u.1 - v.1‖ * R :=
      mul_le_mul_of_nonneg_left hu_le (mul_nonneg hnn_ν hnn_d)
    have hb : ν⁻¹ * ‖v.1‖ * ‖u.1 - v.1‖ ≤ ν⁻¹ * R * ‖u.1 - v.1‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_le hnn_ν) hnn_d
    have heq : (2 * R / ν) * ‖u.1 - v.1‖ = ν⁻¹ * ‖u.1 - v.1‖ * R + ν⁻¹ * R * ‖u.1 - v.1‖ := by
      field_simp [ne_of_gt hν]; ring
    linarith
  have h0_mem : (0 : X) ∈ BR := by
    refine ⟨fun k t => ?_, ?_⟩
    · rw [lp_toBCF_zero]; exact kDotC_zero k.1
    · simpa [Metric.mem_closedBall] using hR_nn
  obtain ⟨uStar, huStar_mem, huStar_fix, -, -⟩ :=
    hContract.exists_fixedPoint' hBR_complete hMapsTo h0_mem (edist_ne_top 0 (Φ 0))
  have huStar_div : ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((uStar k).toBCF t) = 0 := huStar_mem.1
  have huStar_norm : ‖uStar‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using huStar_mem.2
  have huStar_eq : uStar = heatFlow hν hT u₀ hu₀_sum + duhamelOp uStar uStar huStar_div := by
    have hfix : Φ uStar = uStar := huStar_fix
    dsimp only [Φ] at hfix
    rw [dite_eq_left huStar_div] at hfix
    exact hfix.symm
  have hstar_mode : (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖evalAt uStar t.1 k‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖evalAt uStar s k‖) =
      (fun k : NZ3 => ‖uStar k‖) := by
    funext k
    rw [ModeSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
    congr 2
    refine iSup_congr fun t => ?_
    unfold evalAt; rw [clampIcc_of_mem hT t.2]
  have hExist : ∃ u : NZ3 → ℝ → Vec3C,
      (∀ k : NZ3, ContinuousOn (u k) (Icc (0 : ℝ) T)) ∧
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0) ∧
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
        u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
          ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (fun p => u p s) (fun p => u p s) k) ∧
      Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖) ∧
      (∑' k : NZ3,
        ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖)) ≤ R ∧
      (∀ t ∈ Icc (0 : ℝ) T, chiNormM1 (fun k => u k t) ≤ R) := by
    refine ⟨fun k t => evalAt uStar t k, fun k => (uStar k).eval_continuous.continuousOn,
      fun k t _ => huStar_div k (clampIcc hT t), ?_,
      hstar_mode ▸ lp1_summable_norm uStar,
      hstar_mode ▸ (lp1_norm_eq uStar ▸ huStar_norm), ?_⟩
    · intro k t ht
      dsimp only
      have hmode := congrArg (fun x : X => (x k).toBCF ⟨t, ht⟩) huStar_eq
      rw [lp_toBCF_add] at hmode
      have heval_l : evalAt uStar t k = (uStar k).toBCF ⟨t, ht⟩ := by
        unfold evalAt; rw [clampIcc_of_mem hT ht]
      rw [heval_l, hmode]
      rfl
    · intro t _
      have hpt : ∀ k : NZ3, (kNorm k)⁻¹ * ‖evalAt uStar t k‖ ≤ ‖uStar k‖ := by
        intro k
        rw [ModeSpace.norm_def]
        have h1 : ‖evalAt uStar t k‖ ≤ ‖(uStar k).toBCF‖ :=
          (uStar k).toBCF.norm_coe_le_norm (clampIcc hT t)
        have h2 : 0 ≤ ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖(uStar k).toBCF (clampIcc hT s)‖ :=
          mul_nonneg (mul_nonneg hν.le (kNorm_pos k).le)
            (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)
        have hinv : 0 ≤ (kNorm k)⁻¹ := inv_nonneg.mpr (kNorm_pos k).le
        nlinarith
      have hsum_t : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖evalAt uStar t k‖) :=
        Summable.of_nonneg_of_le
          (fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _))
          hpt (lp1_summable_norm uStar)
      calc chiNormM1 (fun k => evalAt uStar t k)
          ≤ ∑' k : NZ3, ‖uStar k‖ := hsum_t.tsum_le_tsum hpt (lp1_summable_norm uStar)
        _ = ‖uStar‖ := (lp1_norm_eq uStar).symm
        _ ≤ R := huStar_norm
  have hUniq : ∀ u v : NZ3 → ℝ → Vec3C,
      (∀ k : NZ3, ContinuousOn (u k) (Icc (0 : ℝ) T)) →
      (∀ k : NZ3, ContinuousOn (v k) (Icc (0 : ℝ) T)) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (v k t) = 0) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
        u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
          ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (fun p => u p s) (fun p => u p s) k) →
      (∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
        v k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
          ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (fun p => v p s) (fun p => v p s) k) →
      Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖) →
      Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖) →
      (∑' k : NZ3,
        ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖)) < ν / 2 →
      (∑' k : NZ3,
        ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖)) < ν / 2 →
      ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, u k t = v k t := by
    intro u v hcu hcv hdu hdv hmild_u hmild_v hsum_u hsum_v hlt_u hlt_v
    have lift_mode_norm : ∀ (w : NZ3 → ℝ → Vec3C) (hcw : ∀ k, ContinuousOn (w k) (Icc (0 : ℝ) T)) (k : NZ3),
        ‖(⟨BoundedContinuousFunction.mkOfCompact
          ⟨fun t : Icc (0 : ℝ) T => w k t.1,
           (hcw k).comp_continuous continuous_subtype_val (fun t => t.2)⟩⟩ :
            ModeSpace ν T hν hT k)‖ =
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖) +
          ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖w k s‖ := by
      intro w hcw k
      rw [ModeSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
      congr 2
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [clampIcc_of_mem hT (uIcc_of_le hT ▸ hs)]; rfl
    let lift : (w : NZ3 → ℝ → Vec3C) → (∀ k, ContinuousOn (w k) (Icc (0 : ℝ) T)) →
        Summable (fun k : NZ3 =>
          (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖) +
            ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖w k s‖) → X :=
      fun w hcw hsw =>
        ⟨fun k => ⟨BoundedContinuousFunction.mkOfCompact
            ⟨fun t : Icc (0 : ℝ) T => w k t.1,
             (hcw k).comp_continuous continuous_subtype_val (fun t => t.2)⟩⟩, by
          change Memℓp _ 1
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp only [ENNReal.toReal_one, Real.rpow_one]
          simpa [lift_mode_norm w hcw] using hsw⟩
    let ux : X := lift u hcu hsum_u
    let vx : X := lift v hcv hsum_v
    have hux_norm : ‖ux‖ < ν / 2 := by rw [lp1_norm_eq]; simpa [ux, lift, lift_mode_norm u hcu] using hlt_u
    have hvx_norm : ‖vx‖ < ν / 2 := by rw [lp1_norm_eq]; simpa [vx, lift, lift_mode_norm v hcv] using hlt_v
    have hdux : ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((ux k).toBCF t) = 0 := fun k t => hdu k t.1 t.2
    have hdvx : ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((vx k).toBCF t) = 0 := fun k t => hdv k t.1 t.2
    have hdsub : ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 (((ux - vx) k).toBCF t) = 0 := by
      intro k t
      rw [lp_toBCF_sub]
      have hdot_sub : kDotC k.1 ((ux k).toBCF t - (vx k).toBCF t) =
          kDotC k.1 ((ux k).toBCF t) - kDotC k.1 ((vx k).toBCF t) := by
        simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hdot_sub, hdux k t, hdvx k t, sub_self]
    have hux_fix : ux = heatFlow hν hT u₀ hu₀_sum + duhamelOp ux ux hdux := by
      refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
      rw [lp_toBCF_add]
      change u k t.1 = (Real.exp (-(ν * kSq k * t.1)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t.1, (Real.exp (-(ν * kSq k * (t.1 - s))) : ℝ) •
          nsBilinear (evalAt ux s) (evalAt ux s) k
      rw [hmild_u k t.1 t.2]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hsIcc : s ∈ Icc (0 : ℝ) T := Icc_subset_Icc_right t.2.2 (uIcc_of_le t.2.1 ▸ hs)
      have hev : evalAt ux s = fun p => u p s := by
        funext p; unfold evalAt; rw [clampIcc_of_mem hT hsIcc]; rfl
      rw [hev]
    have hvx_fix : vx = heatFlow hν hT u₀ hu₀_sum + duhamelOp vx vx hdvx := by
      refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
      rw [lp_toBCF_add]
      change v k t.1 = (Real.exp (-(ν * kSq k * t.1)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t.1, (Real.exp (-(ν * kSq k * (t.1 - s))) : ℝ) •
          nsBilinear (evalAt vx s) (evalAt vx s) k
      rw [hmild_v k t.1 t.2]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hsIcc : s ∈ Icc (0 : ℝ) T := Icc_subset_Icc_right t.2.2 (uIcc_of_le t.2.1 ▸ hs)
      have hev : evalAt vx s = fun p => v p s := by
        funext p; unfold evalAt; rw [clampIcc_of_mem hT hsIcc]; rfl
      rw [hev]
    have hdiff_eq : ux - vx = duhamelOp (ux - vx) ux hdsub + duhamelOp vx (ux - vx) hdvx := by
      conv_lhs => rw [hux_fix, hvx_fix]
      rw [add_sub_add_left_eq_sub]
      exact duhamelOp_sub_self ux vx hdux hdvx hdsub
    have hnorm_le : ‖ux - vx‖ ≤ (ν⁻¹ * (‖ux‖ + ‖vx‖)) * ‖ux - vx‖ := by
      calc ‖ux - vx‖
          = ‖duhamelOp (ux - vx) ux hdsub + duhamelOp vx (ux - vx) hdvx‖ := by
            conv_lhs => rw [hdiff_eq]
        _ ≤ ‖duhamelOp (ux - vx) ux hdsub‖ + ‖duhamelOp vx (ux - vx) hdvx‖ := norm_add_le _ _
        _ ≤ ν⁻¹ * ‖ux - vx‖ * ‖ux‖ + ν⁻¹ * ‖vx‖ * ‖ux - vx‖ :=
            add_le_add (norm_duhamelOp_le (ux - vx) ux hdsub) (norm_duhamelOp_le vx (ux - vx) hdvx)
        _ = (ν⁻¹ * (‖ux‖ + ‖vx‖)) * ‖ux - vx‖ := by ring
    have hcoeff_lt : ν⁻¹ * (‖ux‖ + ‖vx‖) < 1 := by
      have hsum_lt : ‖ux‖ + ‖vx‖ < ν := by linarith
      have hmul := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hν)
      rwa [inv_mul_cancel₀ (ne_of_gt hν)] at hmul
    have hnorm0 : ‖ux - vx‖ = 0 := by nlinarith [norm_nonneg (ux - vx)]
    have hEqX : ux = vx := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    intro k t ht
    exact congrArg (fun x : X => (x k).toBCF ⟨t, ht⟩) hEqX
  exact ⟨hR_nn, hR_lt, hExist, hUniq⟩

end DuhamelAndFixedPoint

end MorpheusNS17
