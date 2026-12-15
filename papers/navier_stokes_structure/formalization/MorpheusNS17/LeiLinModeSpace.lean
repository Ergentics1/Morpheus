-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import MorpheusNS17.LeiLinSpace

/-!
# Morpheus Paper #17 — Critical Lei–Lin Space-Time Banach Space `lp (ModeSpace ν T) 1` (`MorpheusNS17.LeiLinModeSpace`)

Internal Banach-space infrastructure backing `MorpheusNS17.LeiLinNavierStokes`:
1. Per-mode trajectory Banach space `ModeSpace ν T hν hT k` of continuous trajectories
   `C([0, T], ℂ³)` with weighted norm `‖f‖_k = ‖k‖⁻¹ ‖f‖_∞ + ν ‖k‖ ∫₀ᵀ ‖f(s)‖ ds`, proved
   `CompleteSpace` via bilipschitz equivalence with `BoundedContinuousFunction (Icc 0 T) Vec3C`.
2. Triangle-domain exponential Tonelli estimate `exp_conv_l1_le` and continuity `exp_conv_continuousOn`.
3. Linear heat flow `heatFlow ∈ lp (ModeSpace ν T hν hT) 1` (`‖heatFlow u₀‖ ≤ 2 ‖u₀‖_{𝒳⁻¹}`) and
   per-mode AM–GM space-time product bound `two_mul_int_norm_prod_le`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Continuous clamping map `ℝ → Icc 0 T`, equal to the identity on `Icc 0 T`. -/
def clampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min s T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩⟩

lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    clampIcc hT s = ⟨s, hs⟩ := by
  ext
  simp [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

/-- Per-mode trajectory space `C([0, T], ℂ³)` with critical Lei–Lin weighted norm
`‖f‖_k = ‖k‖⁻¹ ‖f‖_∞ + ν ‖k‖ ∫₀ᵀ ‖f(s)‖ ds`. -/
structure ModeSpace (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (k : NZ3) where
  toBCF : BoundedContinuousFunction (Icc (0 : ℝ) T) Vec3C

namespace ModeSpace

variable {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T} {k : NZ3}

@[ext]
lemma ext {f g : ModeSpace ν T hν hT k} (h : f.toBCF = g.toBCF) : f = g := by
  cases f; cases g; congr

noncomputable instance : Zero (ModeSpace ν T hν hT k) := ⟨⟨0⟩⟩
noncomputable instance : Add (ModeSpace ν T hν hT k) := ⟨fun f g => ⟨f.toBCF + g.toBCF⟩⟩
noncomputable instance : Neg (ModeSpace ν T hν hT k) := ⟨fun f => ⟨-f.toBCF⟩⟩
noncomputable instance : Sub (ModeSpace ν T hν hT k) := ⟨fun f g => ⟨f.toBCF - g.toBCF⟩⟩

@[simp] lemma toBCF_zero : (0 : ModeSpace ν T hν hT k).toBCF = 0 := rfl
@[simp] lemma toBCF_add (f g : ModeSpace ν T hν hT k) : (f + g).toBCF = f.toBCF + g.toBCF := rfl
@[simp] lemma toBCF_neg (f : ModeSpace ν T hν hT k) : (-f).toBCF = -f.toBCF := rfl
@[simp] lemma toBCF_sub (f g : ModeSpace ν T hν hT k) : (f - g).toBCF = f.toBCF - g.toBCF := rfl

noncomputable instance : AddCommGroup (ModeSpace ν T hν hT k) where
  add_assoc a b c := ModeSpace.ext (add_assoc _ _ _)
  zero_add a := ModeSpace.ext (zero_add _)
  add_zero a := ModeSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ModeSpace.ext (neg_add_cancel _)
  add_comm a b := ModeSpace.ext (add_comm _ _)
  sub_eq_add_neg a b := ModeSpace.ext (sub_eq_add_neg _ _)

lemma eval_continuous (f : ModeSpace ν T hν hT k) :
    Continuous (fun s : ℝ => f.toBCF (clampIcc hT s)) :=
  f.toBCF.continuous.comp (continuous_clampIcc hT)

lemma norm_eval_intervalIntegrable (f : ModeSpace ν T hν hT k) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ‖f.toBCF (clampIcc hT s)‖) volume a b :=
  (f.eval_continuous.norm).intervalIntegrable a b

/-- The weighted critical mode norm `‖k‖⁻¹ ‖f‖_∞ + ν ‖k‖ ∫₀ᵀ ‖f(s)‖ ds`. -/
noncomputable def mNorm (f : ModeSpace ν T hν hT k) : ℝ :=
  (kNorm k)⁻¹ * ‖f.toBCF‖ + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖f.toBCF (clampIcc hT s)‖

lemma mNorm_eq_zero (f : ModeSpace ν T hν hT k) : f.mNorm = 0 → f = 0 := by
  intro h0
  unfold mNorm at h0
  have h1 : 0 ≤ (kNorm k)⁻¹ * ‖f.toBCF‖ := mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
  have h2 : 0 ≤ ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖f.toBCF (clampIcc hT s)‖ :=
    mul_nonneg (mul_nonneg hν.le (kNorm_pos k).le)
      (intervalIntegral.integral_nonneg hT (fun s _ => norm_nonneg _))
  have h10 : (kNorm k)⁻¹ * ‖f.toBCF‖ = 0 := by linarith
  have hinv_ne : (kNorm k)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (kNorm_pos k))
  have hbcf0 : ‖f.toBCF‖ = 0 := (mul_eq_zero.mp h10).resolve_left hinv_ne
  exact ModeSpace.ext (norm_eq_zero.mp hbcf0)

lemma mNorm_add_le (f g : ModeSpace ν T hν hT k) : (f + g).mNorm ≤ f.mNorm + g.mNorm := by
  unfold mNorm
  have hsup : ‖(f + g).toBCF‖ ≤ ‖f.toBCF‖ + ‖g.toBCF‖ := norm_add_le f.toBCF g.toBCF
  have hint : ∫ s in (0 : ℝ)..T, ‖(f + g).toBCF (clampIcc hT s)‖ ≤
      (∫ s in (0 : ℝ)..T, ‖f.toBCF (clampIcc hT s)‖) +
      (∫ s in (0 : ℝ)..T, ‖g.toBCF (clampIcc hT s)‖) := by
    rw [← intervalIntegral.integral_add (f.norm_eval_intervalIntegrable 0 T)
      (g.norm_eval_intervalIntegrable 0 T)]
    refine intervalIntegral.integral_mono_on hT ((f + g).norm_eval_intervalIntegrable 0 T)
      ((f.norm_eval_intervalIntegrable 0 T).add (g.norm_eval_intervalIntegrable 0 T)) fun s _ => ?_
    exact norm_add_le (f.toBCF (clampIcc hT s)) (g.toBCF (clampIcc hT s))
  have h1 : 0 ≤ (kNorm k)⁻¹ := inv_nonneg.mpr (kNorm_pos k).le
  have h2 : 0 ≤ ν * kNorm k := mul_nonneg hν.le (kNorm_pos k).le
  nlinarith

lemma mNorm_neg (f : ModeSpace ν T hν hT k) : (-f).mNorm = f.mNorm := by
  unfold mNorm
  have h1 : ‖(-f).toBCF‖ = ‖f.toBCF‖ := norm_neg f.toBCF
  have h2 : (fun s : ℝ => ‖(-f).toBCF (clampIcc hT s)‖) =
      (fun s : ℝ => ‖f.toBCF (clampIcc hT s)‖) := by
    funext s; exact norm_neg (f.toBCF (clampIcc hT s))
  rw [h1, h2]

noncomputable instance : NormedAddCommGroup (ModeSpace ν T hν hT k) where
  norm := mNorm
  dist := fun f g => (f - g).mNorm
  dist_self f := by simp [mNorm]
  dist_comm f g := by rw [← neg_sub g f, mNorm_neg]
  dist_triangle f g h := by
    have hsub : f - h = (f - g) + (g - h) := by abel
    rw [hsub]
    exact mNorm_add_le _ _
  eq_of_dist_eq_zero {f g} h := sub_eq_zero.mp (mNorm_eq_zero _ h)
  dist_eq f g := by
    have h : -f + g = -(f - g) := by abel
    rw [h, mNorm_neg]

lemma norm_def (f : ModeSpace ν T hν hT k) :
    ‖f‖ = (kNorm k)⁻¹ * ‖f.toBCF‖ + ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖f.toBCF (clampIcc hT s)‖ :=
  rfl

lemma bcf_norm_le (f : ModeSpace ν T hν hT k) : ‖f.toBCF‖ ≤ kNorm k * ‖f‖ := by
  rw [norm_def]
  have h2 : 0 ≤ ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖f.toBCF (clampIcc hT s)‖ :=
    mul_nonneg (mul_nonneg hν.le (kNorm_pos k).le)
      (intervalIntegral.integral_nonneg hT (fun s _ => norm_nonneg _))
  have hkpos := kNorm_pos k
  have hmul : kNorm k * ((kNorm k)⁻¹ * ‖f.toBCF‖) = ‖f.toBCF‖ := by
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hkpos), one_mul]
  nlinarith

lemma norm_le_bcf_norm (f : ModeSpace ν T hν hT k) :
    ‖f‖ ≤ ((kNorm k)⁻¹ + ν * kNorm k * T) * ‖f.toBCF‖ := by
  rw [norm_def]
  have hint : ∫ s in (0 : ℝ)..T, ‖f.toBCF (clampIcc hT s)‖ ≤ T * ‖f.toBCF‖ := by
    have hle := intervalIntegral.integral_mono_on hT (f.norm_eval_intervalIntegrable 0 T)
      intervalIntegrable_const (fun s _ => f.toBCF.norm_coe_le_norm (clampIcc hT s))
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle
  have hνk : 0 ≤ ν * kNorm k := mul_nonneg hν.le (kNorm_pos k).le
  nlinarith

lemma dist_bcf_le (f g : ModeSpace ν T hν hT k) :
    dist f.toBCF g.toBCF ≤ kNorm k * dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact bcf_norm_le (f - g)

lemma dist_le_dist_bcf (f g : ModeSpace ν T hν hT k) :
    dist f g ≤ ((kNorm k)⁻¹ + ν * kNorm k * T) * dist f.toBCF g.toBCF := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_le_bcf_norm (f - g)

instance : CompleteSpace (ModeSpace ν T hν hT k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hlip : LipschitzWith ⟨kNorm k, (kNorm_pos k).le⟩ (fun f : ModeSpace ν T hν hT k => f.toBCF) :=
    LipschitzWith.of_dist_le_mul dist_bcf_le
  have hcu : CauchySeq (fun n => (u n).toBCF) := hlip.uniformContinuous.comp_cauchySeq hu
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcu
  refine ⟨⟨g⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hg ⊢
  intro ε hε
  set C : ℝ := (kNorm k)⁻¹ + ν * kNorm k * T
  have hCpos : 0 < C := by
    have h1 : 0 < (kNorm k)⁻¹ := inv_pos.mpr (kNorm_pos k)
    have h2 : 0 ≤ ν * kNorm k * T := mul_nonneg (mul_nonneg hν.le (kNorm_pos k).le) hT
    linarith
  obtain ⟨N, hN⟩ := hg (ε / C) (div_pos hε hCpos)
  refine ⟨N, fun n hn => ?_⟩
  have hdist := dist_le_dist_bcf (u n) ⟨g⟩
  have hlt := hN n hn
  have hmul : C * dist (u n).toBCF g < C * (ε / C) := mul_lt_mul_of_pos_left hlt hCpos
  rw [mul_div_cancel₀ _ (ne_of_gt hCpos)] at hmul
  exact lt_of_le_of_lt hdist hmul

end ModeSpace

/-- Shared continuity lemma: for `c > 0`, `T ≥ 0`, and `IntegrableOn g (Icc 0 T) volume`,
`t ↦ ∫ s in 0..t, exp(-c(t - s)) * g s` is continuous on `Icc 0 T`. -/
lemma exp_conv_continuousOn {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Icc (0 : ℝ) T) volume) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s) (Icc (0 : ℝ) T) := by
  have hrew : ∀ t ∈ Icc (0 : ℝ) T,
      (∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s) =
        Real.exp (-(c * t)) * ∫ s in (0 : ℝ)..t, Real.exp (c * s) * g s := by
    intro t _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ContinuousOn.congr ?_ hrew
  have hexp_c : ContinuousOn (fun t : ℝ => Real.exp (-(c * t))) (Icc (0 : ℝ) T) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))).continuousOn
  have hint_eg : IntegrableOn (fun s => Real.exp (c * s) * g s) (uIcc (0 : ℝ) T) volume := by
    rw [uIcc_of_le hT]
    have hce : Continuous (fun s : ℝ => Real.exp (c * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    refine Integrable.mono' (hg_int.norm.const_mul (Real.exp (c * T)))
      (hce.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (norm_nonneg (g s))
  exact hexp_c.mul (by simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint_eg)

/-- Auxiliary triangle-domain exponential Tonelli bound:
for `c > 0`, `T ≥ 0`, and nonnegative `IntegrableOn g (Icc 0 T) volume`,
`∫ t in 0..T, (∫ s in 0..t, exp(-c (t - s)) * g s) ≤ c⁻¹ * ∫ s in 0..T, g s`. -/
lemma exp_conv_l1_le {c T : ℝ} (hc : 0 < c) (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ g s)
    (hg_int : IntegrableOn g (Icc (0 : ℝ) T) volume) :
    ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s) ≤
      c⁻¹ * ∫ s in (0 : ℝ)..T, g s := by
  have hg_nn_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), 0 ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs using hg_nn s hs
  let g₀ : ℝ → ℝ := (Icc (0 : ℝ) T).indicator (hg_int.aestronglyMeasurable.mk g)
  have hg₀_meas : Measurable g₀ :=
    (hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable).indicator measurableSet_Icc
  have hg_ae : g =ᵐ[volume.restrict (Icc (0 : ℝ) T)] g₀ := by
    filter_upwards [hg_int.aestronglyMeasurable.ae_eq_mk, ae_restrict_mem measurableSet_Icc] with s h1 h2
    simpa [g₀, h2] using h1
  have hinner_int : ∀ t ∈ Icc (0 : ℝ) T,
      IntegrableOn (fun s => Real.exp (-(c * (t - s))) * g s) (Icc (0 : ℝ) t) volume := by
    intro t ht
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hg_t := hg_int.mono_set hsub
    have hcont : Continuous (fun s => Real.exp (-(c * (t - s)))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    refine Integrable.mono' (hg_t.norm.const_mul 1) (hcont.aestronglyMeasurable.mul hg_t.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (-(c * (t - s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
    simpa using mul_le_mul_of_nonneg_right hexp_le (norm_nonneg (g s))
  let K : ℝ → ℝ → ℝ≥0∞ := fun t s =>
    if s ≤ t then ENNReal.ofReal (Real.exp (-(c * (t - s)))) * ENNReal.ofReal (g₀ s) else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
    have hexp_m : Measurable (fun p : ℝ × ℝ => Real.exp (-(c * (p.1 - p.2)))) :=
      Real.continuous_exp.measurable.comp
        (measurable_neg.comp (measurable_const.mul (measurable_fst.sub measurable_snd)))
    exact ((hexp_m.ennreal_ofReal).mul ((hg₀_meas.comp measurable_snd).ennreal_ofReal)).ite hset measurable_const
  have hinner_eq : ∀ t ∈ Icc (0 : ℝ) T,
      ENNReal.ofReal (∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s) =
        ∫⁻ s in Icc (0 : ℝ) T, K t s ∂volume := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    have hnn_t : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) t), 0 ≤ Real.exp (-(c * (t - s))) * g s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact mul_nonneg (Real.exp_pos _).le (hg_nn s ⟨hs.1, le_trans hs.2 ht.2⟩)
    rw [ofReal_integral_eq_lintegral_ofReal (hinner_int t ht) hnn_t]
    have hsub_ind : (fun s : ℝ => K t s) =
        (Iic t).indicator (fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * (t - s)))) * ENNReal.ofReal (g₀ s)) := by
      funext s; simp [K, Set.indicator]
    rw [hsub_ind, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have hinter : Iic t ∩ Icc (0 : ℝ) T = Icc (0 : ℝ) t := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]; constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, le_trans h2 ht.2⟩
    rw [hinter]
    refine lintegral_congr_ae ?_
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hg_ae_t := ae_restrict_of_ae_restrict_of_subset hsub hg_ae
    filter_upwards [hg_ae_t] with s hs
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hs]
  have htonelli : ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ s in Icc (0 : ℝ) T, K t s ∂volume ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal (g₀ s) ∂volume := by
    rw [lintegral_lintegral_swap hK_meas.aemeasurable, ← lintegral_const_mul _ hg₀_meas.ennreal_ofReal]
    refine setLIntegral_mono_ae' measurableSet_Icc (Filter.Eventually.of_forall fun s hs => ?_)
    have hfactor : ∀ t : ℝ, K t s =
        ENNReal.ofReal (g₀ s) * (if s ≤ t then ENNReal.ofReal (Real.exp (-(c * (t - s)))) else 0) := by
      intro t; by_cases hst : s ≤ t <;> simp [K, hst, mul_comm]
    simp_rw [hfactor]
    have hm_t : Measurable (fun t : ℝ => if s ≤ t then ENNReal.ofReal (Real.exp (-(c * (t - s)))) else 0) :=
      ((Real.continuous_exp.measurable.comp
        (measurable_neg.comp (measurable_const.mul (measurable_id.sub measurable_const)))).ennreal_ofReal).ite
        (measurableSet_le measurable_const measurable_id) measurable_const
    rw [lintegral_const_mul _ hm_t, mul_comm (ENNReal.ofReal (g₀ s))]
    gcongr
    have hind : (fun t : ℝ => if s ≤ t then ENNReal.ofReal (Real.exp (-(c * (t - s)))) else 0) =
        (Ici s).indicator (fun t : ℝ => ENNReal.ofReal (Real.exp (-(c * (t - s))))) := by
      funext t; simp [Set.indicator]
    rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hinter : Ici s ∩ Icc (0 : ℝ) T = Icc s T := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans hs.1 h1, h2⟩
    rw [hinter]
    have hcont_e : Continuous (fun t : ℝ => Real.exp (-(c * (t - s)))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    have hint_e : IntegrableOn (fun t : ℝ => Real.exp (-(c * (t - s)))) (Icc s T) volume :=
      hcont_e.integrableOn_Icc
    have hnn_e : ∀ᵐ t ∂volume.restrict (Icc s T), 0 ≤ Real.exp (-(c * (t - s))) :=
      Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_e hnn_e, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hs.2]
    have hderiv : ∀ t ∈ uIcc s T,
        HasDerivAt (fun r : ℝ => -c⁻¹ * Real.exp (-(c * (r - s)))) (Real.exp (-(c * (t - s)))) t := by
      intro t _
      have h1 : HasDerivAt (fun r : ℝ => -(c * (r - s))) (-c) t := by
        simpa using (((hasDerivAt_id t).sub_const s).const_mul c).fun_neg
      have h2 := (h1.exp).const_mul (-c⁻¹)
      convert h2 using 1
      field_simp [ne_of_gt hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_e.intervalIntegrable s T)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_pos : 0 < Real.exp (-(c * (T - s))) := Real.exp_pos _
    have hzero : -(c * (s - s)) = 0 := by ring
    rw [hzero, Real.exp_zero]
    have hinv_pos : 0 < c⁻¹ := inv_pos.mpr hc
    nlinarith
  have houter_int : IntegrableOn (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s) (Icc (0 : ℝ) T) volume :=
    (exp_conv_continuousOn hc hT hg_int).integrableOn_Icc
  have houter_nn : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact intervalIntegral.integral_nonneg ht.1 fun s hs =>
      mul_nonneg (Real.exp_pos _).le (hg_nn s ⟨hs.1, le_trans hs.2 ht.2⟩)
  have hlhs_enn : ENNReal.ofReal (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, Real.exp (-(c * (t - s))) * g s) =
      ∫⁻ t in Icc (0 : ℝ) T, ∫⁻ s in Icc (0 : ℝ) T, K t s ∂volume := by
    rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal houter_int houter_nn]
    exact setLIntegral_congr_fun measurableSet_Icc hinner_eq
  have hrhs_enn : ENNReal.ofReal (c⁻¹ * ∫ s in (0 : ℝ)..T, g s) =
      ENNReal.ofReal c⁻¹ * ∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal (g₀ s) ∂volume := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), intervalIntegral.integral_of_le hT,
      ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal hg_int hg_nn_ae]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hg_ae] with s hs; rw [hs]
  have hrhs_nn : 0 ≤ c⁻¹ * ∫ s in (0 : ℝ)..T, g s :=
    mul_nonneg (inv_nonneg.mpr hc.le) (intervalIntegral.integral_nonneg hT hg_nn)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn, hlhs_enn, hrhs_enn]
  exact htonelli

/-- The linear heat flow `(S u₀)_k(t) = exp(-ν ‖k‖² t) • u₀ k` in `ModeSpace`. -/
noncomputable def heatMode {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : NZ3 → Vec3C) (k : NZ3) : ModeSpace ν T hν hT k :=
  ⟨BoundedContinuousFunction.mkOfCompact
    ⟨fun t : Icc (0 : ℝ) T => (Real.exp (-(ν * kSq k * t.1)) : ℝ) • u₀ k,
     ((Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul continuous_subtype_val))).smul continuous_const)⟩⟩

lemma heatMode_norm_le {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : NZ3 → Vec3C) (k : NZ3) :
    ‖heatMode hν hT u₀ k‖ ≤ 2 * ((kNorm k)⁻¹ * ‖u₀ k‖) := by
  rw [ModeSpace.norm_def]
  have hsup : ‖(heatMode hν hT u₀ k).toBCF‖ ≤ ‖u₀ k‖ := by
    refine (BoundedContinuousFunction.norm_le (norm_nonneg (u₀ k))).mpr fun t => ?_
    simp only [heatMode, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnn : 0 ≤ ν * kSq k * t.1 := mul_nonneg (mul_nonneg hν.le (kSq_pos k).le) t.2.1
    have hexp : Real.exp (-(ν * kSq k * t.1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith [norm_nonneg (u₀ k)]
  have hint : ∫ s in (0 : ℝ)..T, ‖(heatMode hν hT u₀ k).toBCF (clampIcc hT s)‖ ≤
      (ν * kSq k)⁻¹ * ‖u₀ k‖ := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) T,
        ‖(heatMode hν hT u₀ k).toBCF (clampIcc hT s)‖ = Real.exp (-(ν * kSq k * s)) * ‖u₀ k‖ := by
      intro s hs
      rw [clampIcc_of_mem hT hs]
      simp [heatMode, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have heq : ∫ s in (0 : ℝ)..T, ‖(heatMode hν hT u₀ k).toBCF (clampIcc hT s)‖ =
        (∫ s in (0 : ℝ)..T, Real.exp (-(ν * kSq k * s))) * ‖u₀ k‖ := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun s hs => hpt s (uIcc_of_le hT ▸ hs)
    rw [heq]
    have hc : 0 < ν * kSq k := mul_pos hν (kSq_pos k)
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun r : ℝ => -(ν * kSq k)⁻¹ * Real.exp (-(ν * kSq k * r)))
          (Real.exp (-(ν * kSq k * s))) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ => -(ν * kSq k * r)) (-(ν * kSq k)) s := by
        simpa using ((hasDerivAt_id s).const_mul (ν * kSq k)).fun_neg
      have h2 := (h1.exp).const_mul (-(ν * kSq k)⁻¹)
      convert h2 using 1
      field_simp [ne_of_gt hν, ne_of_gt (kSq_pos k)]
    have hce : Continuous (fun r : ℝ => Real.exp (-(ν * kSq k * r))) :=
      Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hce.intervalIntegrable 0 T)]
    have hexp_pos : 0 < Real.exp (-(ν * kSq k * T)) := Real.exp_pos _
    have hzero : -(ν * kSq k * 0) = 0 := by ring
    rw [hzero, Real.exp_zero]
    have hinv_pos : 0 < (ν * kSq k)⁻¹ := inv_pos.mpr hc
    have h1 : -(ν * kSq k)⁻¹ * Real.exp (-(ν * kSq k * T)) - -(ν * kSq k)⁻¹ * 1 ≤ (ν * kSq k)⁻¹ := by
      nlinarith
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (u₀ k))
  have h1 : (kNorm k)⁻¹ * ‖(heatMode hν hT u₀ k).toBCF‖ ≤ (kNorm k)⁻¹ * ‖u₀ k‖ :=
    mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr (kNorm_pos k).le)
  have h2 : ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖(heatMode hν hT u₀ k).toBCF (clampIcc hT s)‖ ≤
      (kNorm k)⁻¹ * ‖u₀ k‖ := by
    have hνk : 0 ≤ ν * kNorm k := mul_nonneg hν.le (kNorm_pos k).le
    have hle := mul_le_mul_of_nonneg_left hint hνk
    have hsimp : ν * kNorm k * ((ν * kSq k)⁻¹ * ‖u₀ k‖) = (kNorm k)⁻¹ * ‖u₀ k‖ := by
      rw [← kNorm_sq k]
      field_simp [ne_of_gt hν, ne_of_gt (kNorm_pos k)]
    linarith
  linarith

noncomputable def heatFlow {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : NZ3 → Vec3C) (hu₀ : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u₀ k‖)) :
    lp (ModeSpace ν T hν hT) 1 :=
  ⟨heatMode hν hT u₀, by
    change Memℓp (heatMode hν hT u₀) 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (heatMode_norm_le hν hT u₀) (hu₀.mul_left 2)⟩

lemma norm_heatFlow_le {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (u₀ : NZ3 → Vec3C) (hu₀ : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u₀ k‖)) :
    ‖heatFlow hν hT u₀ hu₀‖ ≤ 2 * chiNormM1 u₀ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  have hsum : Summable (fun k : NZ3 => ‖heatMode hν hT u₀ k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (heatMode_norm_le hν hT u₀) (hu₀.mul_left 2)
  calc ∑' k : NZ3, ‖heatMode hν hT u₀ k‖
      ≤ ∑' k : NZ3, 2 * ((kNorm k)⁻¹ * ‖u₀ k‖) :=
        hsum.tsum_le_tsum (heatMode_norm_le hν hT u₀) (hu₀.mul_left 2)
    _ = 2 * chiNormM1 u₀ := tsum_mul_left

/-- Space-time evaluation of `u ∈ lp (ModeSpace ν T hν hT) 1` at time `s ∈ ℝ` via clamping. -/
noncomputable def evalAt {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u : lp (ModeSpace ν T hν hT) 1) (s : ℝ) (k : NZ3) : Vec3C :=
  (u k).toBCF (clampIcc hT s)

lemma lp1_norm_eq {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u : lp (ModeSpace ν T hν hT) 1) : ‖u‖ = ∑' k : NZ3, ‖u k‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

lemma lp1_summable_norm {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u : lp (ModeSpace ν T hν hT) 1) : Summable (fun k : NZ3 => ‖u k‖) := by
  have h := (lp.memℓp u).summable (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)
  simpa using h

lemma lp_toBCF_sub {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1) (k : NZ3) (t : Icc (0 : ℝ) T) :
    ((u - v) k).toBCF t = (u k).toBCF t - (v k).toBCF t := by
  rw [lp.coeFn_sub, Pi.sub_apply, ModeSpace.toBCF_sub]; rfl

lemma lp_toBCF_add {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1) (k : NZ3) (t : Icc (0 : ℝ) T) :
    ((u + v) k).toBCF t = (u k).toBCF t + (v k).toBCF t := by
  rw [lp.coeFn_add, Pi.add_apply, ModeSpace.toBCF_add]; rfl

lemma lp_toBCF_zero {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (k : NZ3) (t : Icc (0 : ℝ) T) :
    ((0 : lp (ModeSpace ν T hν hT) 1) k).toBCF t = 0 := by
  rw [lp.coeFn_zero, Pi.zero_apply, ModeSpace.toBCF_zero]; rfl

/-- Key space-time AM–GM product bound per mode pair `(p, q) ∈ NZ3 × NZ3`:
`2 * ∫ s in 0..T, ‖u_p(s)‖ * ‖v_q(s)‖ ≤ ν⁻¹ * ‖u p‖ * ‖v q‖`. -/
lemma two_mul_int_norm_prod_le {ν T : ℝ} {hν : 0 < ν} {hT : 0 ≤ T}
    (u v : lp (ModeSpace ν T hν hT) 1) (p q : NZ3) :
    2 * (∫ s in (0 : ℝ)..T, ‖evalAt u s p‖ * ‖evalAt v s q‖) ≤ ν⁻¹ * ‖u p‖ * ‖v q‖ := by
  have hcont_p : Continuous (fun s => ‖evalAt u s p‖) := (u p).eval_continuous.norm
  have hcont_q : Continuous (fun s => ‖evalAt v s q‖) := (v q).eval_continuous.norm
  have hint_prod : IntervalIntegrable (fun s => ‖evalAt u s p‖ * ‖evalAt v s q‖) volume 0 T :=
    (hcont_p.mul hcont_q).intervalIntegrable 0 T
  have hp := kNorm_pos p
  have hq := kNorm_pos q
  have hamgm : (2 : ℝ) ≤ (kNorm p)⁻¹ * kNorm q + kNorm p * (kNorm q)⁻¹ := by
    have hsq : 0 ≤ (kNorm p - kNorm q) ^ 2 / (kNorm p * kNorm q) :=
      div_nonneg (sq_nonneg _) (mul_pos hp hq).le
    have halg : (kNorm p)⁻¹ * kNorm q + kNorm p * (kNorm q)⁻¹ - 2 =
        (kNorm p - kNorm q) ^ 2 / (kNorm p * kNorm q) := by
      field_simp [ne_of_gt hp, ne_of_gt hq]; ring
    linarith
  have hpt : ∀ s ∈ Icc (0 : ℝ) T,
      2 * (‖evalAt u s p‖ * ‖evalAt v s q‖) ≤
        ((kNorm p)⁻¹ * ‖(u p).toBCF‖) * (kNorm q * ‖evalAt v s q‖) +
        (kNorm p * ‖evalAt u s p‖) * ((kNorm q)⁻¹ * ‖(v q).toBCF‖) := by
    intro s _
    have h1 : ‖evalAt u s p‖ ≤ ‖(u p).toBCF‖ := (u p).toBCF.norm_coe_le_norm (clampIcc hT s)
    have h2 : ‖evalAt v s q‖ ≤ ‖(v q).toBCF‖ := (v q).toBCF.norm_coe_le_norm (clampIcc hT s)
    have hnn1 : 0 ≤ ‖evalAt u s p‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖evalAt v s q‖ := norm_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hamgm (mul_nonneg hnn1 hnn2)
    have hle1 : (kNorm p)⁻¹ * kNorm q * (‖evalAt u s p‖ * ‖evalAt v s q‖) ≤
        ((kNorm p)⁻¹ * ‖(u p).toBCF‖) * (kNorm q * ‖evalAt v s q‖) := by
      have hnon : 0 ≤ (kNorm p)⁻¹ * kNorm q * ‖evalAt v s q‖ := by positivity
      nlinarith
    have hle2 : kNorm p * (kNorm q)⁻¹ * (‖evalAt u s p‖ * ‖evalAt v s q‖) ≤
        (kNorm p * ‖evalAt u s p‖) * ((kNorm q)⁻¹ * ‖(v q).toBCF‖) := by
      have hnon : 0 ≤ kNorm p * (kNorm q)⁻¹ * ‖evalAt u s p‖ := by positivity
      nlinarith
    linarith
  have hi1 : IntervalIntegrable (fun s => ((kNorm p)⁻¹ * ‖(u p).toBCF‖) * (kNorm q * ‖evalAt v s q‖)) volume 0 T :=
    ((hcont_q.const_mul (kNorm q)).const_mul _).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun s => (kNorm p * ‖evalAt u s p‖) * ((kNorm q)⁻¹ * ‖(v q).toBCF‖)) volume 0 T :=
    ((hcont_p.const_mul (kNorm p)).mul_const _).intervalIntegrable 0 T
  have hint_le := intervalIntegral.integral_mono_on hT (hint_prod.const_mul 2) (hi1.add hi2) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul] at hint_le
  set Ap : ℝ := (kNorm p)⁻¹ * ‖(u p).toBCF‖
  set Bp : ℝ := ν * kNorm p * ∫ s in (0 : ℝ)..T, ‖evalAt u s p‖
  set Aq : ℝ := (kNorm q)⁻¹ * ‖(v q).toBCF‖
  set Bq : ℝ := ν * kNorm q * ∫ s in (0 : ℝ)..T, ‖evalAt v s q‖
  have hAp : 0 ≤ Ap := mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _)
  have hAq : 0 ≤ Aq := mul_nonneg (inv_nonneg.mpr hq.le) (norm_nonneg _)
  have hBp : 0 ≤ Bp := mul_nonneg (mul_nonneg hν.le hp.le)
    (intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _)
  have hBq : 0 ≤ Bq := mul_nonneg (mul_nonneg hν.le hq.le)
    (intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _)
  have hnorm_p : ‖u p‖ = Ap + Bp := rfl
  have hnorm_q : ‖v q‖ = Aq + Bq := rfl
  have hrew : Ap * (kNorm q * ∫ s in (0 : ℝ)..T, ‖evalAt v s q‖) +
      kNorm p * (∫ s in (0 : ℝ)..T, ‖evalAt u s p‖) * Aq = ν⁻¹ * (Ap * Bq + Bp * Aq) := by
    dsimp only [Bp, Bq]
    field_simp [ne_of_gt hν]
  rw [hnorm_p, hnorm_q]
  have hcross : Ap * Bq + Bp * Aq ≤ (Ap + Bp) * (Aq + Bq) := by nlinarith
  have hmul_ν : ν⁻¹ * (Ap * Bq + Bp * Aq) ≤ ν⁻¹ * ((Ap + Bp) * (Aq + Bq)) :=
    mul_le_mul_of_nonneg_left hcross (inv_nonneg.mpr hν.le)
  linarith [mul_assoc ν⁻¹ (Ap + Bp) (Aq + Bq)]

end MorpheusNS17
