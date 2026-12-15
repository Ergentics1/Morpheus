-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusNS17.LeiLinNavierStokes

/-!
# Morpheus Paper #17 — Unconditional Global Uniqueness in Full Chemin–Lerner Space `E_T` (`MorpheusNS17.LeiLinPeriodic`)

Eliminates the `< ν / 2` ball restriction on 3D incompressible Navier–Stokes mild-solution
uniqueness in the critical Lei–Lin (2011) space on `𝕋³`:

- For EVERY viscosity `ν > 0`, EVERY horizon `T ≥ 0`, and EVERY initial datum `u₀`, ANY two
  continuous divergence-free mild solutions `u, v` belonging to the FULL Chemin–Lerner space `E_T`
  (`∑_k (‖k‖⁻¹ sup_{[0,T]} ‖u_k‖ + ν ‖k‖ ∫₀ᵀ ‖u_k‖) < ∞`) coincide identically on ALL of `[0, T]`
  with NO `< ν / 2` cap and NO smallness assumption on `u`, `v`, or `u₀`.
- Proof: split `u, v` at a single finite frequency cutoff `F : Finset NZ3` so both high-frequency
  tails have `E_T`-norm `< ν / 8`; bound the low-frequency interactions via the scale-invariant
  geometric-mean estimate `∫₀^δ ‖w_p‖ ≤ √(δ / ν) ‖w_p‖_{ModeSpace}` (in which `‖p‖` cancels
  identically), yielding contraction `‖u - v‖_{E_δ} ≤ (1 / 2) ‖u - v‖_{E_δ}` on every subinterval
  of uniform length `δ = ν / (64 (M_F + 1)²)`; conclude on `[0, T]` by finite induction.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Scale-invariant geometric-mean estimate on `[0, δ]`:
`∫ s in 0..δ, ‖w_p(s)‖ ≤ √(δ / ν) * ‖w p‖` (wavevector norm `‖p‖` cancels identically). -/
private lemma int_norm_le_sqrt_mul_modeNorm {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (w : lp (ModeSpace ν δ hν hδ) 1) (p : NZ3) :
    ∫ s in (0 : ℝ)..δ, ‖evalAt w s p‖ ≤ Real.sqrt (δ / ν) * ‖w p‖ := by
  set I : ℝ := ∫ s in (0 : ℝ)..δ, ‖evalAt w s p‖
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg hδ fun _ _ => norm_nonneg _
  have hp := kNorm_pos p
  have h1 : ν * kNorm p * I ≤ ‖w p‖ := by
    rw [ModeSpace.norm_def]
    have hnn : 0 ≤ (kNorm p)⁻¹ * ‖(w p).toBCF‖ := mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _)
    dsimp only [I, evalAt]; linarith
  have hI_le1 : I ≤ (ν * kNorm p)⁻¹ * ‖w p‖ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_pos hν hp).le)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (mul_pos hν hp)), one_mul] at hmul
  have hI_le2 : I ≤ δ * kNorm p * ‖w p‖ := by
    have hint : I ≤ δ * ‖(w p).toBCF‖ := by
      have hle := intervalIntegral.integral_mono_on hδ ((w p).norm_eval_intervalIntegrable 0 δ)
        intervalIntegrable_const (fun s _ => (w p).toBCF.norm_coe_le_norm (clampIcc hδ s))
      simpa [I, evalAt, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
    have hmul := mul_le_mul_of_nonneg_left (ModeSpace.bcf_norm_le (w p)) hδ
    linarith
  have hsq : I ^ 2 ≤ (Real.sqrt (δ / ν) * ‖w p‖) ^ 2 := by
    have hprod := mul_le_mul hI_le1 hI_le2 hI_nn (by positivity)
    have hrhs : (ν * kNorm p)⁻¹ * ‖w p‖ * (δ * kNorm p * ‖w p‖) =
        (Real.sqrt (δ / ν) * ‖w p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hδ hν.le)]
      field_simp [ne_of_gt hν, ne_of_gt hp]
    linarith
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hI_nn, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hsr

/-- Modewise Duhamel bound directly from `∫₀^δ ‖nsBilinear‖` (`sup + L¹ ≤ 2 |k|⁻¹ ∫ ‖B‖`). -/
private lemma duhamelMode_norm_le_two_int {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (u v : lp (ModeSpace ν δ hν hδ) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 ((u p).toBCF t) = 0) (k : NZ3) :
    ‖duhamelMode u v hdiv k‖ ≤
      2 * ((kNorm k)⁻¹ * ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖) := by
  have hB_int := (nsBilinear_integrable_and_bound u v hdiv k).2.1
  rw [ModeSpace.norm_def]
  have hpt_norm : ∀ t ∈ Icc (0 : ℝ) δ, ‖duhamelFun u v k t‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-(ν * kSq k * (t - s))) *
        ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    intro t ht; unfold duhamelFun
    calc ‖∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (evalAt u s) (evalAt v s) k‖
        ≤ ∫ s in (0 : ℝ)..t, ‖(Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
            nsBilinear (evalAt u s) (evalAt v s) k‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in (0 : ℝ)..t, Real.exp (-(ν * kSq k * (t - s))) *
            ‖nsBilinear (evalAt u s) (evalAt v s) k‖ :=
          intervalIntegral.integral_congr fun s _ => by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hsup : ‖(duhamelMode u v hdiv k).toBCF‖ ≤
      ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    refine (BoundedContinuousFunction.norm_le
      (intervalIntegral.integral_nonneg hδ fun _ _ => norm_nonneg _)).mpr fun t => ?_
    simp only [duhamelMode, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have hBn_t := (hB_int.mono_set (Icc_subset_Icc_right t.2.2)).norm
    have hB_int_t := (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr hBn_t
    have hce_t : IntervalIntegrable (fun s => Real.exp (-(ν * kSq k * (t.1 - s))) *
        ‖nsBilinear (evalAt u s) (evalAt v s) k‖) volume 0 t.1 := by
      have hc : Continuous (fun s => Real.exp (-(ν * kSq k * (t.1 - s)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
      refine Integrable.mono' (hBn_t.norm.const_mul 1) (hc.aestronglyMeasurable.mul hBn_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (norm_nonneg _)
    have h2 := intervalIntegral.integral_mono_on t.2.1 hce_t hB_int_t fun s hs => by
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      have hexp : Real.exp (-(ν * kSq k * (t.1 - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
      nlinarith [norm_nonneg (nsBilinear (evalAt u s) (evalAt v s) k)]
    have h3 : ∫ s in (0 : ℝ)..t.1, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ ≤
        ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
      rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le hδ]
      exact setIntegral_mono_set (hB_int.mono_set Ioc_subset_Icc_self).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 t.2.2⟩)
    exact le_trans (le_trans (hpt_norm t.1 t.2) h2) h3
  have hl1 : ∫ t in (0 : ℝ)..δ, ‖(duhamelMode u v hdiv k).toBCF (clampIcc hδ t)‖ ≤
      (ν * kSq k)⁻¹ * ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    have hton := exp_conv_l1_le (mul_pos hν (kSq_pos k)) hδ
      (fun s _ => norm_nonneg (nsBilinear (evalAt u s) (evalAt v s) k)) hB_int.norm
    have hle_int := intervalIntegral.integral_mono_on hδ
      ((duhamelMode u v hdiv k).norm_eval_intervalIntegrable 0 δ)
      ((exp_conv_continuousOn (mul_pos hν (kSq_pos k)) hδ hB_int.norm).intervalIntegrable_of_Icc hδ)
      fun t ht => by rw [clampIcc_of_mem hδ ht]; exact hpt_norm t ht
    exact le_trans hle_int hton
  have h1 := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr (kNorm_pos k).le)
  have h2 : ν * kNorm k * ∫ t in (0 : ℝ)..δ, ‖(duhamelMode u v hdiv k).toBCF (clampIcc hδ t)‖ ≤
      (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
    have hmul := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hν.le (kNorm_pos k).le)
    have hsimp : ν * kNorm k * ((ν * kSq k)⁻¹ *
          ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖) =
        (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..δ, ‖nsBilinear (evalAt u s) (evalAt v s) k‖ := by
      rw [← kNorm_sq k]; field_simp [ne_of_gt hν, ne_of_gt (kNorm_pos k)]
    linarith
  linarith

private noncomputable def maskLP {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (P : NZ3 → Prop) [DecidablePred P] (u : lp (ModeSpace ν δ hν hδ) 1) :
    lp (ModeSpace ν δ hν hδ) 1 :=
  ⟨fun k => if P k then u k else 0, by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => by split_ifs <;> simp [norm_nonneg]) (lp1_summable_norm u)⟩

private lemma maskLP_add_compl {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (P : NZ3 → Prop) [DecidablePred P] (u : lp (ModeSpace ν δ hν hδ) 1) :
    maskLP P u + maskLP (fun k => ¬P k) u = u := by
  refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
  rw [lp_toBCF_add]
  change (if P k then u k else 0).toBCF t + (if ¬P k then u k else 0).toBCF t = (u k).toBCF t
  by_cases hk : P k <;> simp [hk]

private lemma duhamelOp_add_right {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (w a b : lp (ModeSpace ν δ hν hδ) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 ((w p).toBCF t) = 0) :
    duhamelOp w (a + b) hdiv = duhamelOp w a hdiv + duhamelOp w b hdiv := by
  refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
  rw [lp_toBCF_add]
  change duhamelFun w (a + b) k t.1 = duhamelFun w a k t.1 + duhamelFun w b k t.1
  unfold duhamelFun
  have hI_a := nsBilinear_integrable_and_bound w a hdiv k
  have hI_b := nsBilinear_integrable_and_bound w b hdiv k
  have mk_ii : ∀ {v : lp (ModeSpace ν δ hν hδ) 1},
      IntegrableOn (fun s => nsBilinear (evalAt w s) (evalAt v s) k) (Icc (0 : ℝ) δ) volume →
      IntervalIntegrable
        (fun s => (Real.exp (-(ν * kSq k * (t.1 - s))) : ℝ) • nsBilinear (evalAt w s) (evalAt v s) k)
        volume 0 t.1 := by
    intro v hB
    have hB_t := hB.mono_set (Icc_subset_Icc_right t.2.2)
    have hce : Continuous (fun s : ℝ => Real.exp (-(ν * kSq k * (t.1 - s)))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
    refine Integrable.mono' (hB_t.norm.const_mul 1) (hce.aestronglyMeasurable.smul hB_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
    simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (norm_nonneg _)
  rw [← intervalIntegral.integral_add (mk_ii hI_a.2.1) (mk_ii hI_b.2.1),
    intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [← ae_restrict_iff' measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) δ := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hI_a.1,
    ae_restrict_of_ae_restrict_of_subset hsub hI_b.1] with s hsa hsb
  rw [← smul_add]; congr 1
  unfold nsBilinear
  rw [← smul_add, ← lerayProjC_add, ← hsa.of_norm.tsum_add hsb.of_norm]
  congr 2; refine tsum_congr fun p => ?_
  unfold nsConvTerm; split_ifs with h
  · have : evalAt (a + b) s ⟨k.1 - p.1, h⟩ = evalAt a s ⟨k.1 - p.1, h⟩ + evalAt b s ⟨k.1 - p.1, h⟩ :=
      lp_toBCF_add a b ⟨k.1 - p.1, h⟩ (clampIcc hδ s)
    rw [this, smul_add]
  · simp

private lemma duhamelOp_add_left {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (a b w : lp (ModeSpace ν δ hν hδ) 1)
    (hdiv_a : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 ((a p).toBCF t) = 0)
    (hdiv_b : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 ((b p).toBCF t) = 0)
    (hdiv_ab : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 (((a + b) p).toBCF t) = 0) :
    duhamelOp (a + b) w hdiv_ab = duhamelOp a w hdiv_a + duhamelOp b w hdiv_b := by
  refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
  rw [lp_toBCF_add]
  change duhamelFun (a + b) w k t.1 = duhamelFun a w k t.1 + duhamelFun b w k t.1
  unfold duhamelFun
  have hI_a := nsBilinear_integrable_and_bound a w hdiv_a k
  have hI_b := nsBilinear_integrable_and_bound b w hdiv_b k
  have mk_ii : ∀ {u : lp (ModeSpace ν δ hν hδ) 1},
      IntegrableOn (fun s => nsBilinear (evalAt u s) (evalAt w s) k) (Icc (0 : ℝ) δ) volume →
      IntervalIntegrable
        (fun s => (Real.exp (-(ν * kSq k * (t.1 - s))) : ℝ) • nsBilinear (evalAt u s) (evalAt w s) k)
        volume 0 t.1 := by
    intro u hB
    have hB_t := hB.mono_set (Icc_subset_Icc_right t.2.2)
    have hce : Continuous (fun s : ℝ => Real.exp (-(ν * kSq k * (t.1 - s)))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
    refine Integrable.mono' (hB_t.norm.const_mul 1) (hce.aestronglyMeasurable.smul hB_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
    simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (norm_nonneg _)
  rw [← intervalIntegral.integral_add (mk_ii hI_a.2.1) (mk_ii hI_b.2.1),
    intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  rw [← ae_restrict_iff' measurableSet_Ioc]
  have hsub : Ioc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) δ := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hI_a.1,
    ae_restrict_of_ae_restrict_of_subset hsub hI_b.1] with s hsa hsb
  rw [← smul_add]; congr 1
  unfold nsBilinear
  rw [← smul_add, ← lerayProjC_add, ← hsa.of_norm.tsum_add hsb.of_norm]
  congr 2; refine tsum_congr fun p => ?_
  unfold nsConvTerm; split_ifs with h
  · have : evalAt (a + b) s p = evalAt a s p + evalAt b s p := lp_toBCF_add a b p (clampIcc hδ s)
    rw [this, kDotC_add, add_smul]
  · simp

/-- Shared shift-summability lemma for `k ↦ if h : k - q ≠ 0 then ‖w ⟨k - q, h⟩‖ else 0`. -/
private lemma summable_shift_modeNorm {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (w : lp (ModeSpace ν δ hν hδ) 1) (q : NZ3) :
    Summable (fun k : NZ3 => if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ else 0) ∧
    (∑' k : NZ3, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ else 0) ≤ ‖w‖ := by
  classical
  let φ : NZ3 → ℝ := fun k => if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ else 0
  have hnn : ∀ k, 0 ≤ φ k := fun k => by dsimp only [φ]; split_ifs <;> positivity
  have hfin : ∀ S : Finset NZ3, ∑ k ∈ S, φ k ≤ ∑' p : NZ3, ‖w p‖ := by
    intro S
    let S' : Finset NZ3 := S.filter (fun k => k.1 - q.1 ≠ 0)
    have h1 : ∑ k ∈ S, φ k = ∑ k ∈ S', φ k := by
      refine (Finset.sum_subset (Finset.filter_subset _ S) fun k hkS hk => ?_).symm
      have hnot : ¬(k.1 - q.1 ≠ 0) := fun h => hk (Finset.mem_filter.mpr ⟨hkS, h⟩)
      simp [φ, hnot]
    let toP : {k : NZ3 // k ∈ S'} → NZ3 := fun k => ⟨k.1.1 - q.1, (Finset.mem_filter.mp k.2).2⟩
    let img : Finset NZ3 := S'.attach.image toP
    have hbij : ∑ k ∈ S', φ k = ∑ p ∈ img, ‖w p‖ := by
      rw [← Finset.sum_attach S' φ]
      have himg : ∑ p ∈ img, ‖w p‖ = ∑ k ∈ S'.attach, ‖w (toP k)‖ :=
        Finset.sum_image fun x _ y _ heq => by
          apply Subtype.ext; ext i
          have hi := congrFun (congrArg Subtype.val heq) i; dsimp [toP] at hi; linarith
      rw [himg]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.1.1 - q.1 ≠ 0 := (Finset.mem_filter.mp k.2).2
      simp [φ, toP, hk]
    rw [h1, hbij]
    exact (lp1_summable_norm w).sum_le_tsum img fun p _ => norm_nonneg _
  rw [lp1_norm_eq]
  exact ⟨summable_of_sum_le hnn hfin, Real.tsum_le_of_sum_le hnn hfin⟩

/-- Low-frequency right-argument Duhamel bound: if `b` is supported on `F : Finset NZ3`,
`‖duhamelOp w b‖ ≤ 2 √(δ / ν) * ‖w‖ * ∑ q ∈ F, ‖(b q).toBCF‖`. -/
private lemma norm_duhamelOp_low_right {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (F : Finset NZ3) (w b : lp (ModeSpace ν δ hν hδ) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 ((w p).toBCF t) = 0)
    (hsupp : ∀ q : NZ3, q ∉ F → b q = 0) :
    ‖duhamelOp w b hdiv‖ ≤
      2 * Real.sqrt (δ / ν) * ‖w‖ * (∑ q ∈ F, ‖(b q).toBCF‖) := by
  classical
  have hmode : ∀ k : NZ3, ‖duhamelMode w b hdiv k‖ ≤
      2 * Real.sqrt (δ / ν) *
        ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 := by
    intro k
    have hB_int := (nsBilinear_integrable_and_bound w b hdiv k).2.1
    have hpt : ∀ s ∈ Icc (0 : ℝ) δ, ‖nsBilinear (evalAt w s) (evalAt b s) k‖ ≤
        kNorm k * ∑ q ∈ F,
          if h : k.1 - q.1 ≠ 0 then ‖evalAt w s ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 := by
      intro s _
      let S : Finset NZ3 := F.biUnion fun q =>
        if h : k.1 - q.1 ≠ 0 then {⟨k.1 - q.1, h⟩} else ∅
      have hdisj : Set.PairwiseDisjoint (F : Set NZ3) (fun q =>
          if h : k.1 - q.1 ≠ 0 then ({⟨k.1 - q.1, h⟩} : Finset NZ3) else ∅) := by
        intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        dsimp only at hp1 hp2
        split_ifs at hp1 with h1 <;> split_ifs at hp2 with h2
        · rw [Finset.mem_singleton] at hp1 hp2
          apply hne; ext i
          have h1i := congrFun (congrArg Subtype.val hp1) i
          have h2i := congrFun (congrArg Subtype.val hp2) i
          dsimp at h1i h2i; linarith
        · exact (Finset.notMem_empty p hp2).elim
        · exact (Finset.notMem_empty p hp1).elim
        · exact (Finset.notMem_empty p hp1).elim
      have hzero : ∀ p : NZ3, p ∉ S → nsConvTerm (evalAt w s) (evalAt b s) k p = 0 := by
        intro p hp
        unfold nsConvTerm; split_ifs with h
        · have hnotF : ⟨k.1 - p.1, h⟩ ∉ F := by
            intro hF; apply hp
            simp only [S, Finset.mem_biUnion]
            refine ⟨⟨k.1 - p.1, h⟩, hF, ?_⟩
            have hne : k.1 - (k.1 - p.1) ≠ 0 := by simpa [sub_sub_cancel] using p.2
            rw [dite_eq_left hne, Finset.mem_singleton]
            ext i; simp [sub_sub_cancel]
          have hb0 : evalAt b s ⟨k.1 - p.1, h⟩ = 0 := by
            unfold evalAt; rw [hsupp _ hnotF]; rfl
          rw [hb0, smul_zero]
        · rfl
      unfold nsBilinear
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine le_trans (norm_lerayProjC_le k _) ?_
      rw [tsum_eq_sum (s := S) (fun p hp => hzero p hp)]
      refine le_trans (norm_sum_le S _) ?_
      have hsum_eq : ∑ p ∈ S, ‖nsConvTerm (evalAt w s) (evalAt b s) k p‖ =
          ∑ q ∈ F, ∑ p ∈ (if h : k.1 - q.1 ≠ 0 then ({⟨k.1 - q.1, h⟩} : Finset NZ3) else ∅),
            ‖nsConvTerm (evalAt w s) (evalAt b s) k p‖ :=
        Finset.sum_biUnion hdisj
      rw [hsum_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      split_ifs with h
      · simp only [Finset.sum_singleton]
        unfold nsConvTerm
        have hkp : k.1 - (k.1 - q.1) ≠ 0 := by simpa [sub_sub_cancel] using q.2
        rw [dite_eq_left hkp, norm_smul, kDotC_sub]
        have hd0 : kDotC (k.1 - q.1) (evalAt w s ⟨k.1 - q.1, h⟩) = 0 := hdiv ⟨k.1 - q.1, h⟩ (clampIcc hδ s)
        rw [hd0, sub_zero]
        have hq_eq : (⟨k.1 - (k.1 - q.1), hkp⟩ : NZ3) = q := by ext i; simp [sub_sub_cancel]
        rw [hq_eq]
        have h1 := norm_kDotC_le k (evalAt w s ⟨k.1 - q.1, h⟩)
        have h2 : ‖evalAt b s q‖ ≤ ‖(b q).toBCF‖ := (b q).toBCF.norm_coe_le_norm (clampIcc hδ s)
        have h3 := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (kNorm_pos k).le (norm_nonneg _))
        linarith [mul_assoc (kNorm k) ‖evalAt w s ⟨k.1 - q.1, h⟩‖ ‖(b q).toBCF‖]
      · simp
    have hint_q : ∀ q ∈ F, IntervalIntegrable
        (fun s => if h : k.1 - q.1 ≠ 0 then ‖evalAt w s ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0) volume 0 δ := by
      intro q _; split_ifs with h
      · exact ((w ⟨k.1 - q.1, h⟩).norm_eval_intervalIntegrable 0 δ).mul_const _
      · exact intervalIntegrable_const
    have hint_rhs : IntervalIntegrable
        (fun s => kNorm k * ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖evalAt w s ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0)
        volume 0 δ := by
      have hsum : IntervalIntegrable
          (fun s => ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖evalAt w s ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0)
          volume 0 δ := by
        convert IntervalIntegrable.sum F hint_q using 1; funext s; simp
      exact hsum.const_mul (kNorm k)
    have hmono := intervalIntegral.integral_mono_on hδ
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ).mpr hB_int.norm) hint_rhs hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_q] at hmono
    have hterm_le : ∑ q ∈ F, (∫ s in (0 : ℝ)..δ,
          if h : k.1 - q.1 ≠ 0 then ‖evalAt w s ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0) ≤
        Real.sqrt (δ / ν) * ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ => ?_
      split_ifs with h
      · rw [intervalIntegral.integral_mul_const]
        have hmul := mul_le_mul_of_nonneg_right (int_norm_le_sqrt_mul_modeNorm w ⟨k.1 - q.1, h⟩) (norm_nonneg (b q).toBCF)
        linarith
      · simp
    have h2m := duhamelMode_norm_le_two_int w b hdiv k
    have hmul := mul_le_mul_of_nonneg_left (le_trans hmono (mul_le_mul_of_nonneg_left hterm_le (kNorm_pos k).le))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (kNorm_pos k).le))
    have hsimp : 2 * (kNorm k)⁻¹ * (kNorm k * (Real.sqrt (δ / ν) *
        ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0)) =
        2 * Real.sqrt (δ / ν) *
        ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 := by
      field_simp [ne_of_gt (kNorm_pos k)]
    linarith
  have hsum_q : ∀ q ∈ F, Summable (fun k : NZ3 =>
      if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0) ∧
      (∑' k : NZ3, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0) ≤
        ‖w‖ * ‖(b q).toBCF‖ := by
    intro q _
    have hsh := summable_shift_modeNorm w q
    have hrew : (fun k : NZ3 => if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0) =
        fun k => (if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ else 0) * ‖(b q).toBCF‖ := by
      funext k; split_ifs <;> ring
    rw [hrew]
    refine ⟨hsh.1.mul_right _, ?_⟩
    rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hsh.2 (norm_nonneg _)
  rw [lp1_norm_eq]
  have hsum_rhs : Summable (fun k : NZ3 => 2 * Real.sqrt (δ / ν) *
      ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0) :=
    (summable_sum fun q hq => (hsum_q q hq).1).mul_left _
  calc ∑' k : NZ3, ‖duhamelOp w b hdiv k‖
      ≤ ∑' k : NZ3, 2 * Real.sqrt (δ / ν) *
          ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 :=
        (lp1_summable_norm _).tsum_le_tsum hmode hsum_rhs
    _ = 2 * Real.sqrt (δ / ν) *
          ∑' k : NZ3, ∑ q ∈ F, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 :=
        tsum_mul_left
    _ = 2 * Real.sqrt (δ / ν) *
          ∑ q ∈ F, ∑' k : NZ3, if h : k.1 - q.1 ≠ 0 then ‖w ⟨k.1 - q.1, h⟩‖ * ‖(b q).toBCF‖ else 0 := by
        rw [Summable.tsum_finsetSum fun q hq => (hsum_q q hq).1]
    _ ≤ 2 * Real.sqrt (δ / ν) * ∑ q ∈ F, (‖w‖ * ‖(b q).toBCF‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq => (hsum_q q hq).2) (by positivity)
    _ = 2 * Real.sqrt (δ / ν) * ‖w‖ * ∑ q ∈ F, ‖(b q).toBCF‖ := by rw [← Finset.mul_sum]; ring

/-- Symmetric low-frequency left-argument Duhamel bound: if `b` is supported on `F : Finset NZ3`,
`‖duhamelOp b w‖ ≤ 2 √(δ / ν) * (∑ p ∈ F, ‖(b p).toBCF‖) * ‖w‖`. -/
private lemma norm_duhamelOp_low_left {ν δ : ℝ} {hν : 0 < ν} {hδ : 0 ≤ δ}
    (F : Finset NZ3) (b w : lp (ModeSpace ν δ hν hδ) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) δ, kDotC p.1 ((b p).toBCF t) = 0)
    (hsupp : ∀ p : NZ3, p ∉ F → b p = 0) :
    ‖duhamelOp b w hdiv‖ ≤
      2 * Real.sqrt (δ / ν) * (∑ p ∈ F, ‖(b p).toBCF‖) * ‖w‖ := by
  classical
  have hmode : ∀ k : NZ3, ‖duhamelMode b w hdiv k‖ ≤
      2 * Real.sqrt (δ / ν) *
        ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
    intro k
    have hB_int := (nsBilinear_integrable_and_bound b w hdiv k).2.1
    have hpt : ∀ s ∈ Icc (0 : ℝ) δ, ‖nsBilinear (evalAt b s) (evalAt w s) k‖ ≤
        kNorm k * ∑ p ∈ F,
          if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ else 0 := by
      intro s _
      have hzero : ∀ p : NZ3, p ∉ F → nsConvTerm (evalAt b s) (evalAt w s) k p = 0 := by
        intro p hp; unfold nsConvTerm; split_ifs with h
        · have hb0 : evalAt b s p = 0 := by unfold evalAt; rw [hsupp p hp]; rfl
          rw [hb0, kDotC_zero, zero_smul]
        · rfl
      unfold nsBilinear
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine le_trans (norm_lerayProjC_le k _) ?_
      rw [tsum_eq_sum (s := F) hzero]
      refine le_trans (norm_sum_le F _) ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
      unfold nsConvTerm; split_ifs with h
      · rw [norm_smul, kDotC_sub]
        have hd0 : kDotC p.1 (evalAt b s p) = 0 := hdiv p (clampIcc hδ s)
        rw [hd0, sub_zero]
        have h1 := norm_kDotC_le k (evalAt b s p)
        have h2 : ‖evalAt b s p‖ ≤ ‖(b p).toBCF‖ := (b p).toBCF.norm_coe_le_norm (clampIcc hδ s)
        have h3 : ‖kDotC k.1 (evalAt b s p)‖ ≤ kNorm k * ‖(b p).toBCF‖ :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (kNorm_pos k).le)
        have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (evalAt w s ⟨k.1 - p.1, h⟩))
        linarith [mul_assoc (kNorm k) ‖(b p).toBCF‖ ‖evalAt w s ⟨k.1 - p.1, h⟩‖]
      · simp
    have hint_p : ∀ p ∈ F, IntervalIntegrable
        (fun s => if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ else 0) volume 0 δ := by
      intro p _; split_ifs with h
      · exact ((w ⟨k.1 - p.1, h⟩).norm_eval_intervalIntegrable 0 δ).const_mul _
      · exact intervalIntegrable_const
    have hint_rhs : IntervalIntegrable
        (fun s => kNorm k * ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ else 0)
        volume 0 δ := by
      have hsum : IntervalIntegrable
          (fun s => ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ else 0)
          volume 0 δ := by
        convert IntervalIntegrable.sum F hint_p using 1; funext s; simp
      exact hsum.const_mul (kNorm k)
    have hmono := intervalIntegral.integral_mono_on hδ
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hδ).mpr hB_int.norm) hint_rhs hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hint_p] at hmono
    have hterm_le : ∑ p ∈ F, (∫ s in (0 : ℝ)..δ,
          if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ else 0) ≤
        Real.sqrt (δ / ν) * ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with h
      · rw [intervalIntegral.integral_const_mul]
        have hmul := mul_le_mul_of_nonneg_left (int_norm_le_sqrt_mul_modeNorm w ⟨k.1 - p.1, h⟩) (norm_nonneg (b p).toBCF)
        linarith
      · simp
    have h2m := duhamelMode_norm_le_two_int b w hdiv k
    have hmul := mul_le_mul_of_nonneg_left (le_trans hmono (mul_le_mul_of_nonneg_left hterm_le (kNorm_pos k).le))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (kNorm_pos k).le))
    have hsimp : 2 * (kNorm k)⁻¹ * (kNorm k * (Real.sqrt (δ / ν) *
        ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0)) =
        2 * Real.sqrt (δ / ν) *
        ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
      field_simp [ne_of_gt (kNorm_pos k)]
    linarith
  have hsum_p : ∀ p ∈ F, Summable (fun k : NZ3 =>
      if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0) ∧
      (∑' k : NZ3, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0) ≤
        ‖(b p).toBCF‖ * ‖w‖ := by
    intro p _
    have hsh := summable_shift_modeNorm w p
    have hrew : (fun k : NZ3 => if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0) =
        fun k => ‖(b p).toBCF‖ * (if h : k.1 - p.1 ≠ 0 then ‖w ⟨k.1 - p.1, h⟩‖ else 0) := by
      funext k; split_ifs <;> ring
    rw [hrew]
    refine ⟨hsh.1.mul_left _, ?_⟩
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hsh.2 (norm_nonneg _)
  rw [lp1_norm_eq]
  have hsum_rhs : Summable (fun k : NZ3 => 2 * Real.sqrt (δ / ν) *
      ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0) :=
    (summable_sum fun p hp => (hsum_p p hp).1).mul_left _
  calc ∑' k : NZ3, ‖duhamelOp b w hdiv k‖
      ≤ ∑' k : NZ3, 2 * Real.sqrt (δ / ν) *
          ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 :=
        (lp1_summable_norm _).tsum_le_tsum hmode hsum_rhs
    _ = 2 * Real.sqrt (δ / ν) *
          ∑' k : NZ3, ∑ p ∈ F, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 :=
        tsum_mul_left
    _ = 2 * Real.sqrt (δ / ν) *
          ∑ p ∈ F, ∑' k : NZ3, if h : k.1 - p.1 ≠ 0 then ‖(b p).toBCF‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
        rw [Summable.tsum_finsetSum fun p hp => (hsum_p p hp).1]
    _ ≤ 2 * Real.sqrt (δ / ν) * ∑ p ∈ F, (‖(b p).toBCF‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => (hsum_p p hp).2) (by positivity)
    _ = 2 * Real.sqrt (δ / ν) * (∑ p ∈ F, ‖(b p).toBCF‖) * ‖w‖ := by rw [← Finset.sum_mul]; ring

/-- Helper: lift a continuous trajectory on `[0, T]` with finite `E_T` norm to a shifted window
`[t₀, t₀ + δ'] ⊆ [0, T]` in `lp (ModeSpace ν δ') 1`, with modewise norm dominated by `E_T`. -/
private noncomputable def shiftLift {ν T δ' : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (hδ' : 0 ≤ δ')
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hle : t₀ + δ' ≤ T)
    (w : NZ3 → ℝ → Vec3C) (hcw : ∀ k, ContinuousOn (w k) (Icc (0 : ℝ) T))
    (hsw : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖w k s‖)) :
    lp (ModeSpace ν δ' hν hδ') 1 :=
  ⟨fun k => ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun r : Icc (0 : ℝ) δ' => w k (t₀ + r.1),
       (hcw k).comp_continuous (continuous_const.add continuous_subtype_val)
         (fun r => ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)⟩⟩, by
    change Memℓp _ 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hsw
    rw [ModeSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
    simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
    have hsup_le : (⨆ r : Icc (0 : ℝ) δ', ‖w k (t₀ + r.1)‖) ≤ ⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖ := by
      have : Nonempty (Icc (0 : ℝ) δ') := ⟨⟨0, le_rfl, hδ'⟩⟩
      refine ciSup_le fun r => ?_
      have hc : Continuous (fun t : Icc (0 : ℝ) T => ‖w k t.1‖) :=
        ((hcw k).comp_continuous continuous_subtype_val fun t => t.2).norm
      have hbdd : BddAbove (range fun t : Icc (0 : ℝ) T => ‖w k t.1‖) := by
        simpa [Set.image_univ] using (isCompact_univ.image hc).bddAbove
      exact le_ciSup hbdd ⟨t₀ + r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩
    have hint_le : ∫ s in (0 : ℝ)..δ', ‖w k (t₀ + (clampIcc hδ' s).1)‖ ≤ ∫ s in (0 : ℝ)..T, ‖w k s‖ := by
      have h1 : ∫ s in (0 : ℝ)..δ', ‖w k (t₀ + (clampIcc hδ' s).1)‖ = ∫ s in (0 : ℝ)..δ', ‖w k (s + t₀)‖ :=
        intervalIntegral.integral_congr fun s hs => by rw [clampIcc_of_mem hδ' (uIcc_of_le hδ' ▸ hs), add_comm]
      rw [h1, intervalIntegral.integral_comp_add_right (fun s => ‖w k s‖) t₀, zero_add, add_comm,
        intervalIntegral.integral_of_le (by linarith : t₀ ≤ t₀ + δ'), intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set ((hcw k).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (Filter.Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt ht₀ hs.1, le_trans hs.2 hle⟩)
    have hinv := inv_nonneg.mpr (kNorm_pos k).le
    have hνk := mul_nonneg hν.le (kNorm_pos k).le
    nlinarith⟩

private lemma shiftLift_modeNorm_le {ν T δ' : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (hδ' : 0 ≤ δ')
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hle : t₀ + δ' ≤ T)
    (w : NZ3 → ℝ → Vec3C) (hcw : ∀ k, ContinuousOn (w k) (Icc (0 : ℝ) T))
    (hsw : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖w k s‖)) (k : NZ3) :
    ‖shiftLift hν hT hδ' t₀ ht₀ hle w hcw hsw k‖ ≤
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖w k s‖ := by
  rw [ModeSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
  simp only [shiftLift, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  have hsup_le : (⨆ r : Icc (0 : ℝ) δ', ‖w k (t₀ + r.1)‖) ≤ ⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖ := by
    have : Nonempty (Icc (0 : ℝ) δ') := ⟨⟨0, le_rfl, hδ'⟩⟩
    refine ciSup_le fun r => ?_
    have hc : Continuous (fun t : Icc (0 : ℝ) T => ‖w k t.1‖) :=
      ((hcw k).comp_continuous continuous_subtype_val fun t => t.2).norm
    have hbdd : BddAbove (range fun t : Icc (0 : ℝ) T => ‖w k t.1‖) := by
      simpa [Set.image_univ] using (isCompact_univ.image hc).bddAbove
    exact le_ciSup hbdd ⟨t₀ + r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩
  have hint_le : ∫ s in (0 : ℝ)..δ', ‖w k (t₀ + (clampIcc hδ' s).1)‖ ≤ ∫ s in (0 : ℝ)..T, ‖w k s‖ := by
    have h1 : ∫ s in (0 : ℝ)..δ', ‖w k (t₀ + (clampIcc hδ' s).1)‖ = ∫ s in (0 : ℝ)..δ', ‖w k (s + t₀)‖ :=
      intervalIntegral.integral_congr fun s hs => by rw [clampIcc_of_mem hδ' (uIcc_of_le hδ' ▸ hs), add_comm]
    rw [h1, intervalIntegral.integral_comp_add_right (fun s => ‖w k s‖) t₀, zero_add, add_comm,
      intervalIntegral.integral_of_le (by linarith : t₀ ≤ t₀ + δ'), intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set ((hcw k).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun s hs => ⟨lt_of_le_of_lt ht₀ hs.1, le_trans hs.2 hle⟩)
  have hinv := inv_nonneg.mpr (kNorm_pos k).le
  have hνk := mul_nonneg hν.le (kNorm_pos k).le
  nlinarith

private lemma evalAt_shiftLift {ν T δ' : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (hδ' : 0 ≤ δ')
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (hle : t₀ + δ' ≤ T)
    (w : NZ3 → ℝ → Vec3C) (hcw : ∀ k, ContinuousOn (w k) (Icc (0 : ℝ) T))
    (hsum : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖w k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖w k s‖))
    (r : ℝ) (p : NZ3) :
    evalAt (shiftLift hν hT hδ' t₀ ht₀ hle w hcw hsum) r p = w p (t₀ + (clampIcc hδ' r).1) := rfl

/-- Single-step propagation lemma extracted cleanly to keep elaboration context compact:
equality of mild solutions `u, v ∈ E_T` on `[0, t₀]` propagates to `[0, t₀ + δ']` whenever
`F` makes both high-frequency tails `< ν / 8` and `2 √(δ' / ν) * M_F ≤ 1 / 4`. -/
private lemma uncond_uniq_step
    {ν T t₀ δ' : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) (ht₀ : 0 ≤ t₀) (hδ' : 0 ≤ δ') (hleT : t₀ + δ' ≤ T)
    (u₀ : NZ3 → Vec3C) (u v : NZ3 → ℝ → Vec3C)
    (hcu : ∀ k, ContinuousOn (u k) (Icc (0 : ℝ) T))
    (hcv : ∀ k, ContinuousOn (v k) (Icc (0 : ℝ) T))
    (hdu : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0)
    (hdv : ∀ k, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (v k t) = 0)
    (hmild_u : ∀ k, ∀ t ∈ Icc (0 : ℝ) T,
      u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
          nsBilinear (fun p => u p s) (fun p => u p s) k)
    (hmild_v : ∀ k, ∀ t ∈ Icc (0 : ℝ) T,
      v k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
          nsBilinear (fun p => v p s) (fun p => v p s) k)
    (hsum_u : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖))
    (hsum_v : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖))
    (F : Finset NZ3)
    (hFu : (∑' k : NZ3, if k ∉ F then
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖ else 0) < ν / 8)
    (hFv : (∑' k : NZ3, if k ∉ F then
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖ else 0) < ν / 8)
    (hsqrt_le : 2 * Real.sqrt (δ' / ν) *
      ((∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖u q t.1‖) + (∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖v q t.1‖)) ≤ 1 / 4)
    (hprev : ∀ k : NZ3, ∀ s ∈ Icc (0 : ℝ) t₀, u k s = v k s) :
    ∀ k : NZ3, ∀ s ∈ Icc (0 : ℝ) (t₀ + δ'), u k s = v k s := by
  classical
  let uT := shiftLift hν hT hT 0 le_rfl (by linarith) u hcu hsum_u
  let vT := shiftLift hν hT hT 0 le_rfl (by linarith) v hcv hsum_v
  have hduT : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((uT p).toBCF t) = 0 := fun p t => by
    simpa [uT, shiftLift] using hdu p t.1 t.2
  have hdvT : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((vT p).toBCF t) = 0 := fun p t => by
    simpa [vT, shiftLift] using hdv p t.1 t.2
  let ux := shiftLift hν hT hδ' t₀ ht₀ hleT u hcu hsum_u
  let vx := shiftLift hν hT hδ' t₀ ht₀ hleT v hcv hsum_v
  have hdux : ∀ p : NZ3, ∀ r : Icc (0 : ℝ) δ', kDotC p.1 ((ux p).toBCF r) = 0 := fun p r =>
    hdu p (t₀ + r.1) ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  have hdvx : ∀ p : NZ3, ∀ r : Icc (0 : ℝ) δ', kDotC p.1 ((vx p).toBCF r) = 0 := fun p r =>
    hdv p (t₀ + r.1) ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  have hdsub : ∀ p : NZ3, ∀ r : Icc (0 : ℝ) δ', kDotC p.1 (((ux - vx) p).toBCF r) = 0 := by
    intro p r; rw [lp_toBCF_sub]
    simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ x : Fin 3, (p.1 x : ℂ) * (ux p).toBCF r x = 0 := hdux p r
    have h2 : ∑ x : Fin 3, (p.1 x : ℂ) * (vx p).toBCF r x = 0 := hdvx p r
    rw [h1, h2, sub_self]
  have hdiff_eq : ux - vx = duhamelOp ux ux hdux - duhamelOp vx vx hdvx := by
    refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun r => ?_))
    rw [lp_toBCF_sub, lp_toBCF_sub]
    change u k (t₀ + r.1) - v k (t₀ + r.1) = duhamelFun ux ux k r.1 - duhamelFun vx vx k r.1
    have htr : t₀ + r.1 ∈ Icc (0 : ℝ) T := ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
    rw [hmild_u k (t₀ + r.1) htr, hmild_v k (t₀ + r.1) htr, add_sub_add_left_eq_sub]
    have hBu_int : IntegrableOn (fun s => nsBilinear (fun p => u p s) (fun p => u p s) k) (Icc (0 : ℝ) T) volume := by
      refine (nsBilinear_integrable_and_bound uT uT hduT k).2.1.congr_fun (fun s hs => ?_) measurableSet_Icc
      dsimp only
      have hev : evalAt uT s = fun p => u p s := funext fun p => by
        dsimp only [uT]; rw [evalAt_shiftLift, clampIcc_of_mem hT hs, zero_add]
      rw [hev]
    have hBv_int : IntegrableOn (fun s => nsBilinear (fun p => v p s) (fun p => v p s) k) (Icc (0 : ℝ) T) volume := by
      refine (nsBilinear_integrable_and_bound vT vT hdvT k).2.1.congr_fun (fun s hs => ?_) measurableSet_Icc
      dsimp only
      have hev : evalAt vT s = fun p => v p s := funext fun p => by
        dsimp only [vT]; rw [evalAt_shiftLift, clampIcc_of_mem hT hs, zero_add]
      rw [hev]
    have mk_ii : ∀ {f : ℝ → Vec3C} {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t₀ + r.1 →
        IntegrableOn f (Icc (0 : ℝ) T) volume →
        IntervalIntegrable (fun s => (Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • f s) volume a b := by
      intro f a b ha hab hb hf
      have hf_ab := hf.mono_set (Icc_subset_Icc ha (le_trans hb htr.2))
      have hce : Continuous (fun s => Real.exp (-(ν * kSq k * (t₀ + r.1 - s)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr ?_
      refine Integrable.mono' (hf_ab.norm.const_mul 1) (hce.aestronglyMeasurable.smul hf_ab.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2, hb])) (norm_nonneg _)
    rw [← intervalIntegral.integral_sub (mk_ii le_rfl htr.1 le_rfl hBu_int) (mk_ii le_rfl htr.1 le_rfl hBv_int)]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((mk_ii le_rfl ht₀ (by linarith [r.2.1]) hBu_int).sub (mk_ii le_rfl ht₀ (by linarith [r.2.1]) hBv_int))
      ((mk_ii ht₀ (by linarith [r.2.1]) le_rfl hBu_int).sub (mk_ii ht₀ (by linarith [r.2.1]) le_rfl hBv_int))]
    have hzero_prev : ∫ s in (0 : ℝ)..t₀,
        ((Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => u p s) (fun p => u p s) k -
         (Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => v p s) (fun p => v p s) k) = 0 := by
      have hcon : ∫ s in (0 : ℝ)..t₀,
          ((Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => u p s) (fun p => u p s) k -
           (Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => v p s) (fun p => v p s) k) =
          ∫ _ in (0 : ℝ)..t₀, (0 : Vec3C) :=
        intervalIntegral.integral_congr fun s hs => by
          have hfun : (fun p => u p s) = (fun p => v p s) := funext fun p => hprev p s (uIcc_of_le ht₀ ▸ hs)
          rw [hfun, sub_self]
      rw [hcon, intervalIntegral.integral_zero]
    rw [hzero_prev, zero_add]
    have hshift : ∫ s in t₀..(t₀ + r.1),
          ((Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => u p s) (fun p => u p s) k -
           (Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => v p s) (fun p => v p s) k) =
        ∫ τ in (0 : ℝ)..r.1,
          ((Real.exp (-(ν * kSq k * (r.1 - τ))) : ℝ) • nsBilinear (evalAt ux τ) (evalAt ux τ) k -
           (Real.exp (-(ν * kSq k * (r.1 - τ))) : ℝ) • nsBilinear (evalAt vx τ) (evalAt vx τ) k) := by
      have htr_eq := intervalIntegral.integral_comp_add_right
        (fun s => (Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => u p s) (fun p => u p s) k -
          (Real.exp (-(ν * kSq k * (t₀ + r.1 - s))) : ℝ) • nsBilinear (fun p => v p s) (fun p => v p s) k)
        (a := (0 : ℝ)) (b := r.1) t₀
      simp only [zero_add, add_comm r.1 t₀] at htr_eq
      rw [← htr_eq]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτI : τ ∈ Icc (0 : ℝ) δ' := Icc_subset_Icc_right r.2.2 (uIcc_of_le r.2.1 ▸ hτ)
      have hevu : evalAt ux τ = fun p => u p (τ + t₀) := funext fun p => by
        dsimp only [ux]; rw [evalAt_shiftLift, clampIcc_of_mem hδ' hτI, add_comm]
      have hevv : evalAt vx τ = fun p => v p (τ + t₀) := funext fun p => by
        dsimp only [vx]; rw [evalAt_shiftLift, clampIcc_of_mem hδ' hτI, add_comm]
      rw [hevu, hevv, show t₀ + r.1 - (τ + t₀) = r.1 - τ by ring]
    rw [hshift, intervalIntegral.integral_sub]
    · rfl
    · have h_t := (nsBilinear_integrable_and_bound ux ux hdux k).2.1.mono_set (Icc_subset_Icc_right r.2.2)
      have hce : Continuous (fun τ => Real.exp (-(ν * kSq k * (r.1 - τ)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr ?_
      refine Integrable.mono' (h_t.norm.const_mul 1) (hce.aestronglyMeasurable.smul h_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hτ.2])) (norm_nonneg _)
    · have h_t := (nsBilinear_integrable_and_bound vx vx hdvx k).2.1.mono_set (Icc_subset_Icc_right r.2.2)
      have hce : Continuous (fun τ => Real.exp (-(ν * kSq k * (r.1 - τ)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le r.2.1).mpr ?_
      refine Integrable.mono' (h_t.norm.const_mul 1) (hce.aestronglyMeasurable.smul h_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hνk : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hτ.2])) (norm_nonneg _)
  let uLo := maskLP (fun k => k ∈ F) ux
  let uHi := maskLP (fun k => k ∉ F) ux
  let vLo := maskLP (fun k => k ∈ F) vx
  let vHi := maskLP (fun k => k ∉ F) vx
  have hdvLo : ∀ p : NZ3, ∀ r : Icc (0 : ℝ) δ', kDotC p.1 ((vLo p).toBCF r) = 0 := by
    intro p r; change kDotC p.1 ((if p ∈ F then vx p else 0).toBCF r) = 0
    split_ifs <;> simp [hdvx, kDotC_zero]
  have hdvHi : ∀ p : NZ3, ∀ r : Icc (0 : ℝ) δ', kDotC p.1 ((vHi p).toBCF r) = 0 := by
    intro p r; change kDotC p.1 ((if p ∉ F then vx p else 0).toBCF r) = 0
    split_ifs <;> simp [hdvx, kDotC_zero]
  have hdecomp : ux - vx =
      (duhamelOp (ux - vx) uLo hdsub + duhamelOp (ux - vx) uHi hdsub) +
      (duhamelOp vLo (ux - vx) hdvLo + duhamelOp vHi (ux - vx) hdvHi) := by
    conv_lhs => rw [hdiff_eq, duhamelOp_sub_self ux vx hdux hdvx hdsub]
    have h1 : duhamelOp (ux - vx) ux hdsub = duhamelOp (ux - vx) uLo hdsub + duhamelOp (ux - vx) uHi hdsub := by
      refine Eq.trans ?_ (duhamelOp_add_right (ux - vx) uLo uHi hdsub)
      congr 1; exact (maskLP_add_compl (fun k => k ∈ F) ux).symm
    have h2 : duhamelOp vx (ux - vx) hdvx = duhamelOp vLo (ux - vx) hdvLo + duhamelOp vHi (ux - vx) hdvHi := by
      have hv_eq : vLo + vHi = vx := maskLP_add_compl (fun k => k ∈ F) vx
      have hdv_add : ∀ p : NZ3, ∀ r : Icc (0 : ℝ) δ', kDotC p.1 (((vLo + vHi) p).toBCF r) = 0 := by
        rw [hv_eq]; exact hdvx
      refine (Eq.trans ?_ (duhamelOp_add_left vLo vHi (ux - vx) hdvLo hdvHi hdv_add))
      refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun r => ?_))
      change duhamelFun vx (ux - vx) k r.1 = duhamelFun (vLo + vHi) (ux - vx) k r.1; rw [hv_eq]
    rw [h1, h2]
  have hmu_nn : ∀ k : NZ3, 0 ≤ (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
      ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖ := fun k => by
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    have h1 : 0 ≤ ⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖u k s‖ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
    have hk := kNorm_pos k; positivity
  have hmv_nn : ∀ k : NZ3, 0 ≤ (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) +
      ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖ := fun k => by
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    have h1 : 0 ≤ ⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖v k s‖ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
    have hk := kNorm_pos k; positivity
  have huHi_lt : ‖uHi‖ ≤ ν / 8 := by
    rw [lp1_norm_eq]
    have hsum_tail : Summable (fun k : NZ3 => if k ∉ F then
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖ else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hmu_nn k])
        (fun k => by split_ifs <;> linarith [hmu_nn k]) hsum_u
    have hle := (lp1_summable_norm uHi).tsum_le_tsum (fun k => by
      change ‖(if k ∉ F then ux k else 0 : ModeSpace ν δ' hν hδ' k)‖ ≤ _
      by_cases hk : k ∈ F
      · simp [hk]
      · simp only [hk, not_false_eq_true, ↓reduceIte]
        exact shiftLift_modeNorm_le hν hT hδ' t₀ ht₀ hleT u hcu hsum_u k) hsum_tail
    linarith
  have hvHi_lt : ‖vHi‖ ≤ ν / 8 := by
    rw [lp1_norm_eq]
    have hsum_tail : Summable (fun k : NZ3 => if k ∉ F then
        (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖ else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hmv_nn k])
        (fun k => by split_ifs <;> linarith [hmv_nn k]) hsum_v
    have hle := (lp1_summable_norm vHi).tsum_le_tsum (fun k => by
      change ‖(if k ∉ F then vx k else 0 : ModeSpace ν δ' hν hδ' k)‖ ≤ _
      by_cases hk : k ∈ F
      · simp [hk]
      · simp only [hk, not_false_eq_true, ↓reduceIte]
        exact shiftLift_modeNorm_le hν hT hδ' t₀ ht₀ hleT v hcv hsum_v k) hsum_tail
    linarith
  have hlow_sum : (∑ q ∈ F, ‖(uLo q).toBCF‖) + (∑ q ∈ F, ‖(vLo q).toBCF‖) ≤
      (∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖u q t.1‖) + (∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖v q t.1‖) := by
    have huL : ∑ q ∈ F, ‖(uLo q).toBCF‖ ≤ ∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖u q t.1‖ := by
      refine Finset.sum_le_sum fun q hq => ?_
      have heq : uLo q = ux q := by change (if q ∈ F then ux q else 0) = ux q; simp [hq]
      rw [heq, BoundedContinuousFunction.norm_eq_iSup_norm]
      simp only [ux, shiftLift, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      have : Nonempty (Icc (0 : ℝ) δ') := ⟨⟨0, le_rfl, hδ'⟩⟩
      refine ciSup_le fun r => ?_
      have hc : Continuous (fun t : Icc (0 : ℝ) T => ‖u q t.1‖) :=
        ((hcu q).comp_continuous continuous_subtype_val fun t => t.2).norm
      have hbdd : BddAbove (range fun t : Icc (0 : ℝ) T => ‖u q t.1‖) := by
        simpa [Set.image_univ] using (isCompact_univ.image hc).bddAbove
      exact le_ciSup hbdd ⟨t₀ + r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩
    have hvL : ∑ q ∈ F, ‖(vLo q).toBCF‖ ≤ ∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖v q t.1‖ := by
      refine Finset.sum_le_sum fun q hq => ?_
      have heq : vLo q = vx q := by change (if q ∈ F then vx q else 0) = vx q; simp [hq]
      rw [heq, BoundedContinuousFunction.norm_eq_iSup_norm]
      simp only [vx, shiftLift, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      have : Nonempty (Icc (0 : ℝ) δ') := ⟨⟨0, le_rfl, hδ'⟩⟩
      refine ciSup_le fun r => ?_
      have hc : Continuous (fun t : Icc (0 : ℝ) T => ‖v q t.1‖) :=
        ((hcv q).comp_continuous continuous_subtype_val fun t => t.2).norm
      have hbdd : BddAbove (range fun t : Icc (0 : ℝ) T => ‖v q t.1‖) := by
        simpa [Set.image_univ] using (isCompact_univ.image hc).bddAbove
      exact le_ciSup hbdd ⟨t₀ + r.1, ⟨by linarith [r.2.1], by linarith [r.2.2]⟩⟩
    linarith
  have hb1 := norm_duhamelOp_low_right F (ux - vx) uLo hdsub (fun q hq => by
    change (if q ∈ F then ux q else 0) = 0; simp [hq])
  have hb2 := norm_duhamelOp_le (ux - vx) uHi hdsub
  have hb3 := norm_duhamelOp_low_left F vLo (ux - vx) hdvLo (fun q hq => by
    change (if q ∈ F then vx q else 0) = 0; simp [hq])
  have hb4 := norm_duhamelOp_le vHi (ux - vx) hdvHi
  have hnorm_half : ‖ux - vx‖ ≤ (1 / 2 : ℝ) * ‖ux - vx‖ := by
    have htri : ‖ux - vx‖ ≤
        ‖duhamelOp (ux - vx) uLo hdsub‖ + ‖duhamelOp (ux - vx) uHi hdsub‖ +
        ‖duhamelOp vLo (ux - vx) hdvLo‖ + ‖duhamelOp vHi (ux - vx) hdvHi‖ := by
      conv_lhs => rw [hdecomp]
      linarith [norm_add_le (duhamelOp (ux - vx) uLo hdsub + duhamelOp (ux - vx) uHi hdsub)
        (duhamelOp vLo (ux - vx) hdvLo + duhamelOp vHi (ux - vx) hdvHi),
        norm_add_le (duhamelOp (ux - vx) uLo hdsub) (duhamelOp (ux - vx) uHi hdsub),
        norm_add_le (duhamelOp vLo (ux - vx) hdvLo) (duhamelOp vHi (ux - vx) hdvHi)]
    have hhi1 : ν⁻¹ * ‖ux - vx‖ * ‖uHi‖ ≤ (1 / 8 : ℝ) * ‖ux - vx‖ := by
      have h := mul_le_mul_of_nonneg_left huHi_lt (mul_nonneg (inv_nonneg.mpr hν.le) (norm_nonneg (ux - vx)))
      have hs : ν⁻¹ * ‖ux - vx‖ * (ν / 8) = (1 / 8 : ℝ) * ‖ux - vx‖ := by field_simp [ne_of_gt hν]
      linarith
    have hhi2 : ν⁻¹ * ‖vHi‖ * ‖ux - vx‖ ≤ (1 / 8 : ℝ) * ‖ux - vx‖ := by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvHi_lt (inv_nonneg.mpr hν.le)) (norm_nonneg (ux - vx))
      have hs : ν⁻¹ * (ν / 8) * ‖ux - vx‖ = (1 / 8 : ℝ) * ‖ux - vx‖ := by field_simp [ne_of_gt hν]
      linarith
    have hlo : 2 * Real.sqrt (δ' / ν) * ‖ux - vx‖ * (∑ q ∈ F, ‖(uLo q).toBCF‖) +
        2 * Real.sqrt (δ' / ν) * (∑ q ∈ F, ‖(vLo q).toBCF‖) * ‖ux - vx‖ ≤
        (1 / 4 : ℝ) * ‖ux - vx‖ := by
      have hfact : 2 * Real.sqrt (δ' / ν) * ‖ux - vx‖ * (∑ q ∈ F, ‖(uLo q).toBCF‖) +
          2 * Real.sqrt (δ' / ν) * (∑ q ∈ F, ‖(vLo q).toBCF‖) * ‖ux - vx‖ =
          (2 * Real.sqrt (δ' / ν) * ((∑ q ∈ F, ‖(uLo q).toBCF‖) + (∑ q ∈ F, ‖(vLo q).toBCF‖))) * ‖ux - vx‖ := by ring
      rw [hfact]
      exact mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hlow_sum (by positivity)) hsqrt_le) (norm_nonneg _)
    linarith
  have hEqX : ux = vx := sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (ux - vx)]))
  intro k s hs
  by_cases hst : s ≤ t₀
  · exact hprev k s ⟨hs.1, hst⟩
  · have hr : s - t₀ ∈ Icc (0 : ℝ) δ' := ⟨by linarith, by linarith [hs.2]⟩
    have hpt := congrArg (fun x : lp (ModeSpace ν δ' hν hδ') 1 => (x k).toBCF ⟨s - t₀, hr⟩) hEqX
    simpa [ux, vx, shiftLift, add_sub_cancel] using hpt

/-- **Unconditional Global Uniqueness in the FULL Chemin–Lerner Space `E_T`:**
For EVERY `ν > 0`, EVERY horizon `T ≥ 0`, and EVERY initial velocity `u₀`, ANY two continuous
divergence-free mild solutions `u, v` of the 3D incompressible Navier–Stokes equations belonging
to the full Chemin–Lerner space `E_T` coincide identically on `[0, T]` (`u k t = v k t`), with
NO `< ν / 2` ball restriction and NO smallness assumption on `u`, `v`, or `u₀`. -/
theorem lei_lin_3d_ns_unconditional_mild_uniqueness
    (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : NZ3 → Vec3C)
    (u v : NZ3 → ℝ → Vec3C)
    (hcu : ∀ k : NZ3, ContinuousOn (u k) (Icc (0 : ℝ) T))
    (hcv : ∀ k : NZ3, ContinuousOn (v k) (Icc (0 : ℝ) T))
    (hdu : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0)
    (hdv : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (v k t) = 0)
    (hmild_u : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
      u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
          nsBilinear (fun p => u p s) (fun p => u p s) k)
    (hmild_v : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
      v k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
          nsBilinear (fun p => v p s) (fun p => v p s) k)
    (hsum_u : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖))
    (hsum_v : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖)) :
    ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, u k t = v k t := by
  classical
  let mu : NZ3 → ℝ := fun k =>
    (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖
  let mv : NZ3 → ℝ := fun k =>
    (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖) + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖v k s‖
  have hmu_nn : ∀ k, 0 ≤ mu k := fun k => by
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    have h1 : 0 ≤ ⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖u k s‖ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
    have hk := kNorm_pos k; positivity
  have hmv_nn : ∀ k, 0 ≤ mv k := fun k => by
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    have h1 : 0 ≤ ⨆ t : Icc (0 : ℝ) T, ‖v k t.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖v k s‖ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
    have hk := kNorm_pos k; positivity
  have htail_ex : ∃ F : Finset NZ3,
      (∑' k : NZ3, if k ∉ F then mu k else 0) < ν / 8 ∧
      (∑' k : NZ3, if k ∉ F then mv k else 0) < ν / 8 := by
    have hcomb : Summable (fun k : NZ3 => mu k + mv k) := hsum_u.add hsum_v
    have htend : Tendsto (fun s : Finset NZ3 => ∑ k ∈ s, (mu k + mv k)) atTop
        (𝓝 (∑' k : NZ3, (mu k + mv k))) := hcomb.hasSum
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨F, hF⟩ := htend (ν / 8) (by positivity)
    have hdist := hF F le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hcomb.sum_le_tsum F fun k _ => add_nonneg (hmu_nn k) (hmv_nn k)))] at hdist
    have hsplit : ∑' k : NZ3, (if k ∉ F then mu k + mv k else 0) =
        (∑' k : NZ3, (mu k + mv k)) - ∑ k ∈ F, (mu k + mv k) := by
      have h1 : ∑' k : NZ3, (if k ∈ F then mu k + mv k else 0) = ∑ k ∈ F, (mu k + mv k) := by
        rw [tsum_eq_sum (s := F) fun k hk => by simp [hk]]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      have hs1 : Summable (fun k : NZ3 => if k ∈ F then mu k + mv k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hmu_nn k, hmv_nn k])
          (fun k => by split_ifs <;> linarith [hmu_nn k, hmv_nn k]) hcomb
      have hs2 : Summable (fun k : NZ3 => if k ∉ F then mu k + mv k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hmu_nn k, hmv_nn k])
          (fun k => by split_ifs <;> linarith [hmu_nn k, hmv_nn k]) hcomb
      have hadd := hs1.tsum_add hs2
      have hsum_id : (fun k : NZ3 => (if k ∈ F then mu k + mv k else 0) + (if k ∉ F then mu k + mv k else 0)) =
          fun k => mu k + mv k := by funext k; by_cases hk : k ∈ F <;> simp [hk]
      rw [hsum_id, h1] at hadd; linarith
    have hsu : Summable (fun k : NZ3 => if k ∉ F then mu k else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hmu_nn k])
        (fun k => by split_ifs <;> linarith [hmu_nn k]) hsum_u
    have hsv : Summable (fun k : NZ3 => if k ∉ F then mv k else 0) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> linarith [hmv_nn k])
        (fun k => by split_ifs <;> linarith [hmv_nn k]) hsum_v
    have hsu_v : Summable (fun k : NZ3 => if k ∉ F then mu k + mv k else 0) :=
      (hsu.add hsv).congr fun k => by by_cases hk : k ∈ F <;> simp [hk]
    have htu := hsu.tsum_le_tsum (fun k => by split_ifs <;> linarith [hmv_nn k]) hsu_v
    have htv := hsv.tsum_le_tsum (fun k => by split_ifs <;> linarith [hmu_nn k]) hsu_v
    exact ⟨F, by linarith, by linarith⟩
  obtain ⟨F, hFu, hFv⟩ := htail_ex
  let MF : ℝ := (∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖u q t.1‖) + (∑ q ∈ F, ⨆ t : Icc (0 : ℝ) T, ‖v q t.1‖)
  have hMF_nn : 0 ≤ MF := by
    have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
      (Finset.sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => norm_nonneg _)
  let δ : ℝ := ν / (64 * (MF + 1) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hsqrt_le : ∀ {δ' : ℝ}, 0 ≤ δ' → δ' ≤ δ → 2 * Real.sqrt (δ' / ν) * MF ≤ 1 / 4 := by
    intro δ' _ hδ'_le
    have h1 : δ' / ν ≤ 1 / (64 * (MF + 1) ^ 2) := by
      have h := div_le_div_of_nonneg_right hδ'_le hν.le
      have hsimp : δ / ν = 1 / (64 * (MF + 1) ^ 2) := by dsimp only [δ]; field_simp [ne_of_gt hν]
      linarith
    have h2 : Real.sqrt (δ' / ν) ≤ 1 / (8 * (MF + 1)) := by
      have hsr := Real.sqrt_le_sqrt h1
      have hsq : Real.sqrt (1 / (64 * (MF + 1) ^ 2)) = 1 / (8 * (MF + 1)) := by
        have halg : (1 : ℝ) / (64 * (MF + 1) ^ 2) = (1 / (8 * (MF + 1))) ^ 2 := by
          have hMF1 : MF + 1 ≠ 0 := by linarith
          field_simp [hMF1]; ring
        rw [halg, Real.sqrt_sq (by positivity)]
      linarith
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)) hMF_nn
    have h3 : 2 * (1 / (8 * (MF + 1))) * MF ≤ 1 / 4 := by
      have halg : (2 : ℝ) * (1 / (8 * (MF + 1))) * MF = (MF / (MF + 1)) / 4 := by
        have hMF1 : MF + 1 ≠ 0 := by linarith
        field_simp [hMF1]; ring
      rw [halg]
      have : MF / (MF + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    linarith
  have hind : ∀ n : ℕ, ∀ k : NZ3, ∀ s ∈ Icc (0 : ℝ) (min ((n : ℝ) * δ) T), u k s = v k s := by
    intro n
    induction n with
    | zero =>
      intro k s hs
      have hs0 : s = 0 := le_antisymm (le_trans hs.2 (by simp)) hs.1
      subst hs0; rw [hmild_u k 0 ⟨le_rfl, hT⟩, hmild_v k 0 ⟨le_rfl, hT⟩]; simp
    | succ n ih =>
      let t₀ : ℝ := min ((n : ℝ) * δ) T
      let t₁ : ℝ := min (((n + 1 : ℕ) : ℝ) * δ) T
      have ht₀_nn : 0 ≤ t₀ := le_min (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le) hT
      have hδ'_nn : 0 ≤ t₁ - t₀ := by
        dsimp only [t₀, t₁]; push_cast
        exact sub_nonneg.mpr (min_le_min_right T (by nlinarith))
      have hδ'_le : t₁ - t₀ ≤ δ := by
        dsimp only [t₀, t₁]; push_cast
        by_cases h1 : (n : ℝ) * δ ≤ T
        · rw [min_eq_left h1]; linarith [min_le_left (((n : ℝ) + 1) * δ) T]
        · rw [min_eq_right (le_of_not_ge h1), min_eq_right (by linarith)]; linarith
      have hleT : t₀ + (t₁ - t₀) ≤ T := by simp [t₁]
      have hnext := uncond_uniq_step hν hT ht₀_nn hδ'_nn hleT u₀ u v hcu hcv hdu hdv
        hmild_u hmild_v hsum_u hsum_v F hFu hFv (hsqrt_le hδ'_nn hδ'_le) ih
      simpa [t₁, add_sub_cancel] using hnext
  intro k t ht
  let N : ℕ := ⌈T / δ⌉₊
  have hNT : T ≤ (N : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
  exact hind N k t ⟨ht.1, le_min (le_trans ht.2 hNT) ht.2⟩

end MorpheusNS17
