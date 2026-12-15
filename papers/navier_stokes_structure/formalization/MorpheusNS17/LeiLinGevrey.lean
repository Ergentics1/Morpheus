-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusNS17.LeiLinPeriodic

/-!
# Morpheus Paper #17 — Periodic-Only Instantaneous Gevrey-1 Analytic Smoothing for 3D Navier–Stokes (`MorpheusNS17.LeiLinGevrey`)

Proves a strictly periodic-only (`𝕋³`) analyticity and exponential decay theorem for 3D
incompressible Navier–Stokes mild solutions in the critical Lei–Lin (2011) Fourier Wiener space
`𝒳⁻¹(𝕋³)`:

- Because every nonzero integer wavevector on `𝕋³` satisfies `‖k‖ ≥ 1` (`one_le_kNorm`),
  for every viscosity `ν > 0`, every analyticity rate `α ∈ [0, 1)` (`ν_eff := (1 - α) ν > 0`),
  and every `k ∈ ℤ³ \ {0}`:
  `ν ‖k‖² - α ν ‖k‖ ≥ (1 - α) ν ‖k‖² > 0`
  (impossible on `ℝ³` where low frequencies `|ξ| < α` have negative damping `ν|ξ|² - αν|ξ| < 0`).
- Combined with the Fourier triangle inequality `‖k‖ ≤ ‖p‖ + ‖k - p‖`, the Gevrey-1 weighted
  variable `v_k(t) = e^{α ν t ‖k‖} u_k(t)` satisfies a contracting Duhamel fixed-point problem in
  `lp (ModeSpace ν_eff T) 1` whenever `‖u₀‖_{𝒳⁻¹} < (1 - α) ν / 8`.
- Unweighting `u_k(t) = e^{-α ν t ‖k‖} v_k(t)` yields a genuine divergence-free mild solution in
  the full Chemin–Lerner space `E_T`, which by unconditional uniqueness
  (`lei_lin_3d_ns_unconditional_mild_uniqueness`) coincides with ANY mild solution in `E_T`
  sharing initial data `u₀`.
- Consequence (`lei_lin_3d_ns_periodic_gevrey_analytic_smoothing`): EVERY mild solution in `E_T`
  starting from `‖u₀‖_{𝒳⁻¹} < (1 - α) ν / 8` becomes instantaneously Gevrey-1 real-analytic with
  linear-in-time analyticity radius `r(t) = α ν t` and obeys uniform exponential decay
  `‖u(t)‖_{𝒳⁻¹} ≤ R_α e^{-α ν t}` for all `t ∈ [0, T]`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped Topology ENNReal

section GevreySmoothing

/-- Triangle inequality on nonzero integer wavevectors: `‖k‖ ≤ ‖p‖ + ‖k - p‖`. -/
private lemma kNorm_le_add_sub (k p : NZ3) (h : k.1 - p.1 ≠ 0) :
    kNorm k ≤ kNorm p + kNorm ⟨k.1 - p.1, h⟩ := by
  rw [← norm_kVecC k, ← norm_kVecC p, ← norm_kVecC ⟨k.1 - p.1, h⟩]
  have heq : kVecC k.1 = kVecC p.1 + kVecC (k.1 - p.1) := by
    ext i; simp [kVecC]
  rw [heq]
  exact norm_add_le _ _

/-- Periodic spectral gap damping rate `c_k = ν ‖k‖² - α ν ‖k‖ ≥ (1 - α) ν ‖k‖² > 0` on `𝕋³`. -/
private noncomputable def gevreyRate (ν α : ℝ) (k : NZ3) : ℝ :=
  ν * kSq k - α * ν * kNorm k

private lemma gevreyRate_ge {ν α : ℝ} (hν : 0 < ν) (hα0 : 0 ≤ α) (k : NZ3) :
    (1 - α) * ν * kSq k ≤ gevreyRate ν α k := by
  unfold gevreyRate
  have hk1 : (1 : ℝ) ≤ kNorm k := one_le_kNorm k
  have hk_le_sq : kNorm k ≤ kSq k := by
    rw [← kNorm_sq k]; nlinarith [kNorm_pos k]
  have hmul : α * ν * kNorm k ≤ α * ν * kSq k :=
    mul_le_mul_of_nonneg_left hk_le_sq (mul_nonneg hα0 hν.le)
  linarith

private lemma gevreyRate_pos {ν α : ℝ} (hν : 0 < ν) (hα0 : 0 ≤ α) (hα1 : α < 1) (k : NZ3) :
    0 < gevreyRate ν α k :=
  lt_of_lt_of_le (mul_pos (mul_pos (by linarith) hν) (kSq_pos k)) (gevreyRate_ge hν hα0 k)

/-- Unweighting map `v ↦ (p ↦ e^{-α ν s ‖p‖} v_p)`. -/
private noncomputable def gevreyUnweight (ν α s : ℝ) (v : NZ3 → Vec3C) (p : NZ3) : Vec3C :=
  (Real.exp (-(α * ν * s * kNorm p)) : ℝ) • v p

/-- Gevrey-weighted Navier–Stokes bilinear operator at time `s`:
`B_α(s; v, w)_k = e^{α ν s ‖k‖} B(e^{-α ν s |∇|} v, e^{-α ν s |∇|} w)_k`. -/
private noncomputable def gevreyBilin (ν α s : ℝ) (v w : NZ3 → Vec3C) (k : NZ3) : Vec3C :=
  (Real.exp (α * ν * s * kNorm k) : ℝ) •
    nsBilinear (gevreyUnweight ν α s v) (gevreyUnweight ν α s w) k

/-- Individual Gevrey-weighted convolution term, bounded pointwise in norm by `‖nsConvTerm v w k p‖`
for every `s ≥ 0` via the Fourier triangle inequality `‖k‖ ≤ ‖p‖ + ‖k - p‖`. -/
private noncomputable def gevreyConvTerm (ν α s : ℝ) (v w : NZ3 → Vec3C) (k p : NZ3) : Vec3C :=
  (Real.exp (α * ν * s * kNorm k) : ℝ) •
    nsConvTerm (gevreyUnweight ν α s v) (gevreyUnweight ν α s w) k p

private lemma norm_gevreyConvTerm_le {ν α s : ℝ} (hν : 0 < ν) (hα0 : 0 ≤ α) (hs : 0 ≤ s)
    (v w : NZ3 → Vec3C) (k p : NZ3) :
    ‖gevreyConvTerm ν α s v w k p‖ ≤ ‖nsConvTerm v w k p‖ := by
  unfold gevreyConvTerm nsConvTerm
  split_ifs with h
  · unfold gevreyUnweight
    rw [kDotC_rsmul, norm_smul, norm_smul]
    have htri := kNorm_le_add_sub k p h
    have hexp_le1 : Real.exp (α * ν * s * (kNorm k - kNorm p - kNorm ⟨k.1 - p.1, h⟩)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    have hrew : ‖(Real.exp (α * ν * s * kNorm k) : ℝ)‖ *
        (‖(Real.exp (-(α * ν * s * kNorm p)) : ℝ) * kDotC (k.1 - p.1) (v p)‖ *
          ‖(Real.exp (-(α * ν * s * kNorm ⟨k.1 - p.1, h⟩)) : ℝ) • w ⟨k.1 - p.1, h⟩‖) =
        Real.exp (α * ν * s * (kNorm k - kNorm p - kNorm ⟨k.1 - p.1, h⟩)) *
          (‖kDotC (k.1 - p.1) (v p)‖ * ‖w ⟨k.1 - p.1, h⟩‖) := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hprod : Real.exp (α * ν * s * kNorm k) *
          (Real.exp (-(α * ν * s * kNorm p)) * Real.exp (-(α * ν * s * kNorm ⟨k.1 - p.1, h⟩))) =
          Real.exp (α * ν * s * (kNorm k - kNorm p - kNorm ⟨k.1 - p.1, h⟩)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (α * ν * s * kNorm k) *
            (Real.exp (-(α * ν * s * kNorm p)) * ‖kDotC (k.1 - p.1) (v p)‖ *
              (Real.exp (-(α * ν * s * kNorm ⟨k.1 - p.1, h⟩)) * ‖w ⟨k.1 - p.1, h⟩‖))
          = (Real.exp (α * ν * s * kNorm k) *
              (Real.exp (-(α * ν * s * kNorm p)) * Real.exp (-(α * ν * s * kNorm ⟨k.1 - p.1, h⟩)))) *
              (‖kDotC (k.1 - p.1) (v p)‖ * ‖w ⟨k.1 - p.1, h⟩‖) := by ring
        _ = Real.exp (α * ν * s * (kNorm k - kNorm p - kNorm ⟨k.1 - p.1, h⟩)) *
              (‖kDotC (k.1 - p.1) (v p)‖ * ‖w ⟨k.1 - p.1, h⟩‖) := by rw [hprod]
    rw [hrew, norm_smul]
    nlinarith [mul_nonneg (norm_nonneg (kDotC (k.1 - p.1) (v p))) (norm_nonneg (w ⟨k.1 - p.1, h⟩))]
  · simp

/-- Gevrey-weighted bilinear integrability and critical `L¹` convolution bound in
`lp (ModeSpace ν_eff T) 1` (`ν_eff = (1 - α) ν`). -/
private lemma gevreyBilin_integrable_and_bound {ν T α : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (v w : lp (ModeSpace ((1 - α) * ν) T (mul_pos (by linarith) hν) hT) 1)
    (hdiv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0) (k : NZ3) :
    (∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      Summable (fun p : NZ3 => ‖gevreyConvTerm ν α s (evalAt v s) (evalAt w s) k p‖)) ∧
    IntegrableOn (fun s => gevreyBilin ν α s (evalAt v s) (evalAt w s) k) (Icc (0 : ℝ) T) volume ∧
    2 * ((kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖) ≤
      ((1 - α) * ν)⁻¹ * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
  let νeff : ℝ := (1 - α) * ν
  have hνeff : 0 < νeff := mul_pos (by linarith) hν
  let F : NZ3 → ℝ → Vec3C := fun p s => gevreyConvTerm ν α s (evalAt v s) (evalAt w s) k p
  have hF_cont : ∀ p : NZ3, Continuous (F p) := by
    intro p; dsimp only [F, gevreyConvTerm, nsConvTerm, gevreyUnweight]
    have hek : Continuous (fun s : ℝ => Real.exp (α * ν * s * kNorm k)) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul continuous_const)
    split_ifs with h
    · have hep : Continuous (fun s : ℝ => Real.exp (-(α * ν * s * kNorm p))) :=
        Real.continuous_exp.comp (continuous_neg.comp ((continuous_const.mul continuous_id).mul continuous_const))
      have heq : Continuous (fun s : ℝ => Real.exp (-(α * ν * s * kNorm ⟨k.1 - p.1, h⟩))) :=
        Real.continuous_exp.comp (continuous_neg.comp ((continuous_const.mul continuous_id).mul continuous_const))
      have hdot : Continuous (fun s => kDotC (k.1 - p.1) ((Real.exp (-(α * ν * s * kNorm p)) : ℝ) • evalAt v s p)) := by
        unfold kDotC
        exact continuous_finsetSum _ fun i _ =>
          continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i).comp
            (hep.smul (v p).eval_continuous))
      exact hek.smul (hdot.smul (heq.smul (w ⟨k.1 - p.1, h⟩).eval_continuous))
    · exact hek.smul continuous_const
  have hF_pt_le : ∀ p : NZ3, ∀ s ∈ Icc (0 : ℝ) T,
      ‖F p s‖ ≤ kNorm k * (if h : k.1 - p.1 ≠ 0 then ‖evalAt v s p‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ else 0) := by
    intro p s hs
    have h1 := norm_gevreyConvTerm_le hν hα0 hs.1 (evalAt v s) (evalAt w s) k p
    refine le_trans h1 ?_
    unfold nsConvTerm; split_ifs with h
    · have hd0 : kDotC p.1 (evalAt v s p) = 0 := hdiv p (clampIcc hT s)
      rw [norm_smul, kDotC_sub, hd0, sub_zero]
      have hcs := norm_kDotC_le k (evalAt v s p)
      have hmul := mul_le_mul_of_nonneg_right hcs (norm_nonneg (evalAt w s ⟨k.1 - p.1, h⟩))
      linarith [mul_assoc (kNorm k) ‖evalAt v s p‖ ‖evalAt w s ⟨k.1 - p.1, h⟩‖]
    · simp
  have hF_int_le : ∀ p : NZ3,
      ∫ s in (0 : ℝ)..T, ‖F p s‖ ≤
        (kNorm k / (2 * νeff)) * (if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0) := by
    intro p; split_ifs with h
    · have hmono := intervalIntegral.integral_mono_on hT
        ((hF_cont p).norm.intervalIntegrable (μ := volume) 0 T)
        ((((v p).eval_continuous.norm.mul (w ⟨k.1 - p.1, h⟩).eval_continuous.norm).const_mul (kNorm k)).intervalIntegrable (μ := volume) 0 T)
        (fun s hs => by simpa [evalAt, h] using hF_pt_le p s hs)
      rw [intervalIntegral.integral_const_mul] at hmono
      have h2 := two_mul_int_norm_prod_le v w p ⟨k.1 - p.1, h⟩
      have h1 : ∫ s in (0 : ℝ)..T, ‖evalAt v s p‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ ≤
          (2 * νeff)⁻¹ * (‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖) := by
        have hdiv : (2 * νeff)⁻¹ * (‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖) = (νeff⁻¹ * ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖) / 2 := by
          field_simp [ne_of_gt hνeff]
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (kNorm_pos k).le
      have halg : kNorm k * ((2 * νeff)⁻¹ * (‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖)) =
          (kNorm k / (2 * νeff)) * (‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖) := by ring
      have hmono' : ∫ s in (0 : ℝ)..T, ‖F p s‖ ≤
          kNorm k * ∫ s in (0 : ℝ)..T, ‖evalAt v s p‖ * ‖evalAt w s ⟨k.1 - p.1, h⟩‖ := by
        simpa [evalAt, Pi.mul_apply] using hmono
      linarith
    · have hzero : ∀ s, ‖F p s‖ = 0 := fun s => by simp [F, gevreyConvTerm, nsConvTerm, h]
      simp [hzero]
  have hconv_k := (tsum_conv_nonneg_le (fun p => norm_nonneg (v p)) (fun q => norm_nonneg (w q))
    (lp1_summable_norm v) (lp1_summable_norm w)).1 k
  have hsum_int : Summable (fun p : NZ3 => ∫ s in (0 : ℝ)..T, ‖F p s‖) :=
    Summable.of_nonneg_of_le
      (fun p => intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)
      hF_int_le (hconv_k.mul_left (kNorm k / (2 * νeff)))
  have hF_enorm_m : ∀ p : NZ3, Measurable (fun s : ℝ => ‖F p s‖ₑ) := fun p => by
    have heq : (fun s : ℝ => ‖F p s‖ₑ) = fun s => ENNReal.ofReal ‖F p s‖ :=
      funext fun s => (ofReal_norm (F p s)).symm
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
      (fun p => intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _) hsum_int]
    exact ENNReal.ofReal_ne_top
  have hlint_swap : ∫⁻ s in Icc (0 : ℝ) T, ∑' p : NZ3, ‖F p s‖ₑ ∂volume ≠ ∞ := by
    rw [lintegral_tsum fun p => (hF_enorm_m p).aemeasurable]; exact htsum_ne_top
  have hae_sum : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), Summable (fun p : NZ3 => ‖F p s‖) := by
    filter_upwards [ae_lt_top (Measurable.tsum hF_enorm_m) hlint_swap] with s hs
    exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hs.ne)
  have hsum_meas : AEStronglyMeasurable (fun s => ∑' p : NZ3, F p s) (volume.restrict (Icc (0 : ℝ) T)) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset NZ3))
      (f := fun S : Finset NZ3 => fun s => ∑ p ∈ S, F p s)
      (fun S => (continuous_finsetSum S fun p _ => hF_cont p).aestronglyMeasurable) ?_
    filter_upwards [hae_sum] with s hs; exact hs.of_norm.hasSum
  have hleray_cont : Continuous (fun w : Vec3C => (-Complex.I) • lerayProjC k w) := by
    have hdot_c : Continuous (fun w : Vec3C => kDotC k.1 w) := by
      unfold kDotC
      exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℂ) i)
    exact (continuous_id.sub ((hdot_c.div_const (kSq k : ℂ)).smul continuous_const)).const_smul (-Complex.I)
  -- Identify `gevreyBilin s` with `(-I) • lerayProjC k (∑' p, F p s)` a.e. via `tsum_const_smul`!
  have hB_ae_eq : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      gevreyBilin ν α s (evalAt v s) (evalAt w s) k = (-Complex.I) • lerayProjC k (∑' p : NZ3, F p s) := by
    filter_upwards [hae_sum] with s hs
    have hsum_raw : Summable (fun p : NZ3 => nsConvTerm (gevreyUnweight ν α s (evalAt v s))
        (gevreyUnweight ν α s (evalAt w s)) k p) := by
      have h1 := hs.of_norm.const_smul (Real.exp (-(α * ν * s * kNorm k)) : ℝ)
      refine h1.congr fun p => ?_
      dsimp only [F, gevreyConvTerm]
      rw [smul_smul, ← Real.exp_add]; simp
    unfold gevreyBilin nsBilinear
    have hsm : (Real.exp (α * ν * s * kNorm k) : ℝ) •
        ((-Complex.I) • lerayProjC k (∑' p, nsConvTerm (gevreyUnweight ν α s (evalAt v s))
          (gevreyUnweight ν α s (evalAt w s)) k p)) =
        (-Complex.I) • lerayProjC k ((Real.exp (α * ν * s * kNorm k) : ℝ) •
          ∑' p, nsConvTerm (gevreyUnweight ν α s (evalAt v s))
            (gevreyUnweight ν α s (evalAt w s)) k p) := by
      rw [smul_comm]
      congr 1
      unfold lerayProjC
      rw [smul_sub, kDotC_rsmul]
      congr 1
      rw [← smul_assoc]; congr 1
      rw [Complex.real_smul]; ring
    rw [hsm, ← hsum_raw.tsum_const_smul]
    rfl
  have hB_meas : AEStronglyMeasurable (fun s => gevreyBilin ν α s (evalAt v s) (evalAt w s) k)
      (volume.restrict (Icc (0 : ℝ) T)) :=
    (hleray_cont.comp_aestronglyMeasurable hsum_meas).congr (hB_ae_eq.mono fun _ h => h.symm)
  have hB_enorm_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ₑ ≤ ∑' p : NZ3, ‖F p s‖ₑ := by
    filter_upwards [hae_sum, hB_ae_eq] with s hs heq
    have h1 : ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ ≤ ∑' p : NZ3, ‖F p s‖ := by
      rw [heq, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact le_trans (norm_lerayProjC_le k _) (norm_tsum_le_tsum_norm hs)
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ofReal_norm, ENNReal.ofReal_tsum_of_nonneg (fun p => norm_nonneg _) hs] at h2
    simpa [ofReal_norm] using h2
  have hB_int : IntegrableOn (fun s => gevreyBilin ν α s (evalAt v s) (evalAt w s) k) (Icc (0 : ℝ) T) volume :=
    ⟨hB_meas, lt_of_le_of_lt (lintegral_mono_ae hB_enorm_ae) (lt_top_iff_ne_top.mpr hlint_swap)⟩
  have hB_int_bound : ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ ≤
      ∑' p : NZ3, ∫ s in (0 : ℝ)..T, ‖F p s‖ := by
    have hnn_rhs : 0 ≤ ∑' p : NZ3, ∫ s in (0 : ℝ)..T, ‖F p s‖ :=
      tsum_nonneg fun p => intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
    rw [← ENNReal.ofReal_le_ofReal_iff hnn_rhs,
      intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hB_int.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun p => intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _) hsum_int]
    have h1 : (∫⁻ s in Icc (0 : ℝ) T, ENNReal.ofReal ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ ∂volume) =
        ∫⁻ s in Icc (0 : ℝ) T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ₑ ∂volume :=
      lintegral_congr fun s => ofReal_norm _
    rw [h1]
    calc ∫⁻ s in Icc (0 : ℝ) T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ₑ ∂volume
        ≤ ∫⁻ s in Icc (0 : ℝ) T, ∑' p : NZ3, ‖F p s‖ₑ ∂volume := lintegral_mono_ae hB_enorm_ae
      _ = ∑' p : NZ3, ∫⁻ s in Icc (0 : ℝ) T, ‖F p s‖ₑ ∂volume := lintegral_tsum fun p => (hF_enorm_m p).aemeasurable
      _ = ∑' p : NZ3, ENNReal.ofReal (∫ s in (0 : ℝ)..T, ‖F p s‖) := by simp_rw [henorm_eq]
  have htsum_F_le : ∑' p : NZ3, (∫ s in (0 : ℝ)..T, ‖F p s‖) ≤
      (kNorm k / (2 * νeff)) * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
    rw [← tsum_mul_left]
    exact hsum_int.tsum_le_tsum hF_int_le (hconv_k.mul_left (kNorm k / (2 * νeff)))
  have hfinal : 2 * ((kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖) ≤
      νeff⁻¹ * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hB_int_bound htsum_F_le)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (inv_nonneg.mpr (kNorm_pos k).le))
    have hsimp : 2 * (kNorm k)⁻¹ * (kNorm k / (2 * νeff)) = νeff⁻¹ := by
      field_simp [ne_of_gt (kNorm_pos k), ne_of_gt hνeff]
    rw [← mul_assoc (2 * (kNorm k)⁻¹), hsimp, mul_assoc (2 : ℝ)] at hmul
    exact hmul
  exact ⟨hae_sum, hB_int, hfinal⟩

/-- **Periodic-Only Instantaneous Gevrey-1 Real-Analytic Smoothing & Uniform Exponential Decay:**
For EVERY `ν > 0`, EVERY horizon `T ≥ 0`, EVERY analyticity rate `α ∈ [0, 1)` (`ν_eff = (1 - α) ν`),
and EVERY divergence-free `u₀ ∈ 𝒳⁻¹(𝕋³)` satisfying `‖u₀‖_{𝒳⁻¹} < (1 - α) ν / 8`:
Let `R_α := (ν_eff / 2) * (1 - √(1 - 8 ‖u₀‖_{𝒳⁻¹} / ν_eff)) < ν_eff / 2`.
Then EVERY continuous divergence-free mild solution `u` of 3D incompressible Navier–Stokes in the
full Chemin–Lerner space `E_T` with initial data `u₀` (which exists and is unconditionally unique)
satisfies simultaneously:
1. **Linear-in-Time Gevrey-1 Analyticity Radius `r(t) = α ν t` in Chemin–Lerner Space:**
   `∑' k, (‖k‖⁻¹ sup_{t ∈ [0,T]} (e^{α ν t ‖k‖} ‖u_k(t)‖) + ν_eff ‖k‖ ∫₀ᵀ e^{α ν s ‖k‖} ‖u_k(s)‖ ds) ≤ R_α`,
2. **Pointwise Gevrey-1 Analytic Norm Bound:**
   `∀ t ∈ [0, T], ∑' k, ‖k‖⁻¹ (e^{α ν t ‖k‖} ‖u_k(t)‖) ≤ R_α`, and
3. **Uniform Exponential Decay in `𝒳⁻¹(𝕋³)` at Rate `e^{-α ν t}`:**
   `∀ t ∈ [0, T], ‖u(t)‖_{𝒳⁻¹} ≤ R_α * Real.exp (-(α * ν * t))`. -/
theorem lei_lin_3d_ns_periodic_gevrey_analytic_smoothing
    (ν T α : ℝ) (hν : 0 < ν) (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (u₀ : NZ3 → Vec3C)
    (hdiv₀ : ∀ k : NZ3, kDotC k.1 (u₀ k) = 0)
    (hu₀_sum : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u₀ k‖))
    (hsmall : chiNormM1 u₀ < (1 - α) * ν / 8)
    (u : NZ3 → ℝ → Vec3C)
    (hcu : ∀ k : NZ3, ContinuousOn (u k) (Icc (0 : ℝ) T))
    (hdu : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0)
    (hmild : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
      u k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
          nsBilinear (fun p => u p s) (fun p => u p s) k)
    (hsum_u : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖u k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖u k s‖)) :
    let νeff : ℝ := (1 - α) * ν
    let Rα : ℝ := (νeff / 2) * (1 - Real.sqrt (1 - 8 * chiNormM1 u₀ / νeff))
    Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, Real.exp (α * ν * t.1 * kNorm k) * ‖u k t.1‖) +
        νeff * kNorm k * ∫ s in (0 : ℝ)..T, Real.exp (α * ν * s * kNorm k) * ‖u k s‖) ∧
    (∑' k : NZ3,
      ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, Real.exp (α * ν * t.1 * kNorm k) * ‖u k t.1‖) +
        νeff * kNorm k * ∫ s in (0 : ℝ)..T, Real.exp (α * ν * s * kNorm k) * ‖u k s‖)) ≤ Rα ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      (∑' k : NZ3, (kNorm k)⁻¹ * (Real.exp (α * ν * t * kNorm k) * ‖u k t‖)) ≤ Rα) ∧
    (∀ t ∈ Icc (0 : ℝ) T, chiNormM1 (fun k => u k t) ≤ Rα * Real.exp (-(α * ν * t))) := by
  intro νeff Rα
  have hνeff : 0 < νeff := mul_pos (by linarith) hν
  let X := lp (ModeSpace νeff T hνeff hT) 1
  -- Build Gevrey linear heat flow in `X` with `‖gHeat‖ ≤ 2 ‖u₀‖_{𝒳⁻¹}`.
  let gHeatMode : (k : NZ3) → ModeSpace νeff T hνeff hT k := fun k =>
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) T => (Real.exp (-(gevreyRate ν α k * t.1)) : ℝ) • u₀ k,
       ((Real.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul continuous_subtype_val))).smul continuous_const)⟩⟩
  have hgHeatMode_le : ∀ k : NZ3, ‖gHeatMode k‖ ≤ 2 * ((kNorm k)⁻¹ * ‖u₀ k‖) := by
    intro k; rw [ModeSpace.norm_def]
    have hck_pos : 0 < gevreyRate ν α k := gevreyRate_pos hν hα0 hα1 k
    have hck_ge : νeff * kSq k ≤ gevreyRate ν α k := gevreyRate_ge hν hα0 k
    have hsup : ‖(gHeatMode k).toBCF‖ ≤ ‖u₀ k‖ := by
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
      simp only [gHeatMode, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-(gevreyRate ν α k * t.1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
      nlinarith [norm_nonneg (u₀ k)]
    have hint : ∫ s in (0 : ℝ)..T, ‖(gHeatMode k).toBCF (clampIcc hT s)‖ ≤
        (νeff * kSq k)⁻¹ * ‖u₀ k‖ := by
      have heq : ∫ s in (0 : ℝ)..T, ‖(gHeatMode k).toBCF (clampIcc hT s)‖ =
          (∫ s in (0 : ℝ)..T, Real.exp (-(gevreyRate ν α k * s))) * ‖u₀ k‖ := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [clampIcc_of_mem hT (uIcc_of_le hT ▸ hs)]
        simp [gHeatMode, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [heq]
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun r : ℝ => -(gevreyRate ν α k)⁻¹ * Real.exp (-(gevreyRate ν α k * r)))
            (Real.exp (-(gevreyRate ν α k * s))) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ => -(gevreyRate ν α k * r)) (-(gevreyRate ν α k)) s := by
          simpa using ((hasDerivAt_id s).const_mul (gevreyRate ν α k)).fun_neg
        convert (h1.exp).const_mul (-(gevreyRate ν α k)⁻¹) using 1
        field_simp [ne_of_gt hck_pos]
      have hce : Continuous (fun r : ℝ => Real.exp (-(gevreyRate ν α k * r))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hce.intervalIntegrable 0 T)]
      have h1 : -(gevreyRate ν α k)⁻¹ * Real.exp (-(gevreyRate ν α k * T)) -
          -(gevreyRate ν α k)⁻¹ * Real.exp (-(gevreyRate ν α k * 0)) ≤ (gevreyRate ν α k)⁻¹ := by
        simp only [mul_zero, neg_zero, Real.exp_zero]
        nlinarith [inv_pos.mpr hck_pos, Real.exp_pos (-(gevreyRate ν α k * T))]
      have hinv_le : (gevreyRate ν α k)⁻¹ ≤ (νeff * kSq k)⁻¹ :=
        inv_anti₀ (mul_pos hνeff (kSq_pos k)) hck_ge
      exact mul_le_mul_of_nonneg_right (le_trans h1 hinv_le) (norm_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr (kNorm_pos k).le)
    have h2 : νeff * kNorm k * ∫ s in (0 : ℝ)..T, ‖(gHeatMode k).toBCF (clampIcc hT s)‖ ≤
        (kNorm k)⁻¹ * ‖u₀ k‖ := by
      have hmul := mul_le_mul_of_nonneg_left hint (mul_nonneg hνeff.le (kNorm_pos k).le)
      have hsimp : νeff * kNorm k * ((νeff * kSq k)⁻¹ * ‖u₀ k‖) = (kNorm k)⁻¹ * ‖u₀ k‖ := by
        rw [← kNorm_sq k]; field_simp [ne_of_gt hνeff, ne_of_gt (kNorm_pos k)]
      linarith
    linarith
  let gHeat : X := ⟨gHeatMode, by
    change Memℓp gHeatMode 1
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _) hgHeatMode_le (hu₀_sum.mul_left 2)⟩
  have hgHeat_norm : ‖gHeat‖ ≤ 2 * chiNormM1 u₀ := by
    rw [lp1_norm_eq]
    calc ∑' k : NZ3, ‖gHeat k‖
        ≤ ∑' k : NZ3, 2 * ((kNorm k)⁻¹ * ‖u₀ k‖) :=
          (lp1_summable_norm gHeat).tsum_le_tsum hgHeatMode_le (hu₀_sum.mul_left 2)
      _ = 2 * chiNormM1 u₀ := tsum_mul_left
  -- Build Gevrey Duhamel operator on `X` with `‖gDuh v w‖ ≤ νeff⁻¹ ‖v‖ ‖w‖`.
  let gDuhFun : X → X → NZ3 → ℝ → Vec3C := fun v w k t =>
    ∫ s in (0 : ℝ)..t, (Real.exp (-(gevreyRate ν α k * (t - s))) : ℝ) •
      gevreyBilin ν α s (evalAt v s) (evalAt w s) k
  have hgDuh_cont : ∀ (v w : X)
      (_ : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0) (k : NZ3),
      ContinuousOn (gDuhFun v w k) (Icc (0 : ℝ) T) := by
    intro v w hdv k
    have hB_int := (gevreyBilin_integrable_and_bound hν hT hα0 hα1 v w hdv k).2.1
    have hck := gevreyRate_pos hν hα0 hα1 k
    have hrew : ∀ t ∈ Icc (0 : ℝ) T, gDuhFun v w k t =
        (Real.exp (-(gevreyRate ν α k * t)) : ℝ) •
          ∫ s in (0 : ℝ)..t, (Real.exp (gevreyRate ν α k * s) : ℝ) •
            gevreyBilin ν α s (evalAt v s) (evalAt w s) k := by
      intro t _; dsimp only [gDuhFun]; rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [smul_smul, ← Real.exp_add]; congr 2; ring
    refine ContinuousOn.congr ?_ hrew
    have hexp_c : ContinuousOn (fun t : ℝ => Real.exp (-(gevreyRate ν α k * t))) (Icc (0 : ℝ) T) :=
      (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))).continuousOn
    have hint_eB : IntegrableOn
        (fun s => (Real.exp (gevreyRate ν α k * s) : ℝ) • gevreyBilin ν α s (evalAt v s) (evalAt w s) k)
        (uIcc (0 : ℝ) T) volume := by
      rw [uIcc_of_le hT]
      have hce : Continuous (fun s : ℝ => Real.exp (gevreyRate ν α k * s)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      refine Integrable.mono' (hB_int.norm.const_mul (Real.exp (gevreyRate ν α k * T)))
        (hce.aestronglyMeasurable.smul hB_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hs.2])) (norm_nonneg _)
    exact hexp_c.smul (by simpa [uIcc_of_le hT] using intervalIntegral.continuousOn_primitive_interval hint_eB)
  have hgDuh_div : ∀ (v w : X)
      (_ : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0)
      (k : NZ3) {t : ℝ}, t ∈ Icc (0 : ℝ) T → kDotC k.1 (gDuhFun v w k t) = 0 := by
    intro v w hdv k t ht
    have hB_int := (gevreyBilin_integrable_and_bound hν hT hα0 hα1 v w hdv k).2.1
    have hck := gevreyRate_pos hν hα0 hα1 k
    have hint_eB : IntegrableOn
        (fun s => (Real.exp (-(gevreyRate ν α k * (t - s))) : ℝ) •
          gevreyBilin ν α s (evalAt v s) (evalAt w s) k) (Ioc (0 : ℝ) t) volume := by
      have hB_t := hB_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
      have hce : Continuous (fun s : ℝ => Real.exp (-(gevreyRate ν α k * (t - s)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine Integrable.mono' (hB_t.norm.const_mul 1) (hce.aestronglyMeasurable.smul hB_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (norm_nonneg _)
    dsimp only [gDuhFun]
    rw [← kDotCLM_apply, intervalIntegral.integral_of_le ht.1,
      ← (kDotCLM k.1).integral_comp_comm hint_eB]
    have hzero : ∀ s : ℝ, kDotCLM k.1 ((Real.exp (-(gevreyRate ν α k * (t - s))) : ℝ) •
        gevreyBilin ν α s (evalAt v s) (evalAt w s) k) = 0 := by
      intro s; rw [kDotCLM_apply, kDotC_rsmul]; unfold gevreyBilin nsBilinear
      rw [kDotC_rsmul, kDotC_smul, kDotC_lerayProjC]; simp
    simp [hzero]
  let gDuhMode : ∀ (v w : X) (_ : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0) (k : NZ3),
      ModeSpace νeff T hνeff hT k :=
    fun v w hdv k => ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t : Icc (0 : ℝ) T => gDuhFun v w k t.1,
       (hgDuh_cont v w hdv k).comp_continuous continuous_subtype_val fun t => t.2⟩⟩
  have hgDuhMode_le : ∀ (v w : X)
      (hdv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0) (k : NZ3),
      ‖gDuhMode v w hdv k‖ ≤
        νeff⁻¹ * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 := by
    intro v w hdv k
    have hB_all := gevreyBilin_integrable_and_bound hν hT hα0 hα1 v w hdv k
    have hB_int := hB_all.2.1
    have hck_pos := gevreyRate_pos hν hα0 hα1 k
    have hck_ge := gevreyRate_ge hν hα0 k
    rw [ModeSpace.norm_def]
    have hpt_norm : ∀ t ∈ Icc (0 : ℝ) T, ‖gDuhFun v w k t‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(gevreyRate ν α k * (t - s))) *
          ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ := by
      intro t ht; dsimp only [gDuhFun]
      calc ‖∫ s in (0 : ℝ)..t, (Real.exp (-(gevreyRate ν α k * (t - s))) : ℝ) •
              gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖
          ≤ ∫ s in (0 : ℝ)..t, ‖(Real.exp (-(gevreyRate ν α k * (t - s))) : ℝ) •
              gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht.1
        _ = ∫ s in (0 : ℝ)..t, Real.exp (-(gevreyRate ν α k * (t - s))) *
              ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ :=
            intervalIntegral.integral_congr fun s _ => by rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsup : ‖(gDuhMode v w hdv k).toBCF‖ ≤
        ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ := by
      refine (BoundedContinuousFunction.norm_le
        (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)).mpr fun t => ?_
      simp only [gDuhMode, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      have hBn_t := (hB_int.mono_set (Icc_subset_Icc_right t.2.2)).norm
      have hB_int_t := (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr hBn_t
      have hce_t : IntervalIntegrable (fun s => Real.exp (-(gevreyRate ν α k * (t.1 - s))) *
          ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖) volume 0 t.1 := by
        have hc : Continuous (fun s => Real.exp (-(gevreyRate ν α k * (t.1 - s)))) :=
          Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
        refine Integrable.mono' (hBn_t.norm.const_mul 1) (hc.aestronglyMeasurable.mul hBn_t.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (norm_nonneg _)
      have h2 := intervalIntegral.integral_mono_on t.2.1 hce_t hB_int_t fun s hs => by
        have hexp : Real.exp (-(gevreyRate ν α k * (t.1 - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.2])
        nlinarith [norm_nonneg (gevreyBilin ν α s (evalAt v s) (evalAt w s) k)]
      have h3 : ∫ s in (0 : ℝ)..t.1, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ ≤
          ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ := by
        rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le hT]
        exact setIntegral_mono_set (hB_int.mono_set Ioc_subset_Icc_self).norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 t.2.2⟩)
      exact le_trans (le_trans (hpt_norm t.1 t.2) h2) h3
    have hl1 : ∫ t in (0 : ℝ)..T, ‖(gDuhMode v w hdv k).toBCF (clampIcc hT t)‖ ≤
        (νeff * kSq k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ := by
      have hton := exp_conv_l1_le hck_pos hT (fun s _ => norm_nonneg _) hB_int.norm
      have hinv := mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hνeff (kSq_pos k)) hck_ge)
        (intervalIntegral.integral_nonneg (μ := volume) hT fun s _ => norm_nonneg (gevreyBilin ν α s (evalAt v s) (evalAt w s) k))
      have hle_int := intervalIntegral.integral_mono_on hT
        ((gDuhMode v w hdv k).norm_eval_intervalIntegrable 0 T)
        ((exp_conv_continuousOn hck_pos hT hB_int.norm).intervalIntegrable_of_Icc hT)
        fun t ht => by rw [clampIcc_of_mem hT ht]; exact hpt_norm t ht
      exact le_trans hle_int (le_trans hton hinv)
    have h1 := mul_le_mul_of_nonneg_left hsup (inv_nonneg.mpr (kNorm_pos k).le)
    have h2 : νeff * kNorm k * ∫ t in (0 : ℝ)..T, ‖(gDuhMode v w hdv k).toBCF (clampIcc hT t)‖ ≤
        (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ := by
      have hmul := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hνeff.le (kNorm_pos k).le)
      have hsimp : νeff * kNorm k * ((νeff * kSq k)⁻¹ *
            ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖) =
          (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..T, ‖gevreyBilin ν α s (evalAt v s) (evalAt w s) k‖ := by
        rw [← kNorm_sq k]; field_simp [ne_of_gt hνeff, ne_of_gt (kNorm_pos k)]
      linarith
    linarith [hB_all.2.2]
  let gDuhOp : ∀ (v w : X) (_ : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0), X :=
    fun v w hdv => ⟨gDuhMode v w hdv, by
      change Memℓp _ 1
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one]
      have hconv := tsum_conv_nonneg_le (fun p => norm_nonneg (v p)) (fun q => norm_nonneg (w q))
        (lp1_summable_norm v) (lp1_summable_norm w)
      exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (hgDuhMode_le v w hdv) (hconv.2.1.mul_left νeff⁻¹)⟩
  have hgDuhOp_norm : ∀ (v w : X)
      (hdv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0),
      ‖gDuhOp v w hdv‖ ≤ νeff⁻¹ * ‖v‖ * ‖w‖ := by
    intro v w hdv
    rw [lp1_norm_eq, lp1_norm_eq, lp1_norm_eq]
    have hconv := tsum_conv_nonneg_le (fun p => norm_nonneg (v p)) (fun q => norm_nonneg (w q))
      (lp1_summable_norm v) (lp1_summable_norm w)
    calc ∑' k : NZ3, ‖gDuhMode v w hdv k‖
        ≤ ∑' k : NZ3, νeff⁻¹ * (∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0) :=
          (lp1_summable_norm (gDuhOp v w hdv)).tsum_le_tsum (hgDuhMode_le v w hdv) (hconv.2.1.mul_left νeff⁻¹)
      _ = νeff⁻¹ * ∑' k : NZ3, ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖v p‖ * ‖w ⟨k.1 - p.1, h⟩‖ else 0 :=
          tsum_mul_left
      _ ≤ νeff⁻¹ * ((∑' p : NZ3, ‖v p‖) * (∑' q : NZ3, ‖w q‖)) :=
          mul_le_mul_of_nonneg_left hconv.2.2 (inv_nonneg.mpr hνeff.le)
      _ = νeff⁻¹ * (∑' p : NZ3, ‖v p‖) * (∑' q : NZ3, ‖w q‖) := (mul_assoc _ _ _).symm
  have hgDuhOp_sub : ∀ (v w : X)
      (hdv : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((v p).toBCF t) = 0)
      (hdw : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 ((w p).toBCF t) = 0)
      (hds : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 (((v - w) p).toBCF t) = 0),
      gDuhOp v v hdv - gDuhOp w w hdw = gDuhOp (v - w) v hds + gDuhOp w (v - w) hdw := by
    intro v w hdv hdw hds
    refine lp.ext (funext fun k => ModeSpace.ext (BoundedContinuousFunction.ext fun t => ?_))
    rw [lp_toBCF_sub, lp_toBCF_add]
    change gDuhFun v v k t.1 - gDuhFun w w k t.1 = gDuhFun (v - w) v k t.1 + gDuhFun w (v - w) k t.1
    dsimp only [gDuhFun]
    have hI_vv := gevreyBilin_integrable_and_bound hν hT hα0 hα1 v v hdv k
    have hI_ww := gevreyBilin_integrable_and_bound hν hT hα0 hα1 w w hdw k
    have hI_dv := gevreyBilin_integrable_and_bound hν hT hα0 hα1 (v - w) v hds k
    have hI_wd := gevreyBilin_integrable_and_bound hν hT hα0 hα1 w (v - w) hdw k
    have hck := gevreyRate_pos hν hα0 hα1 k
    have mk_ii : ∀ {a b : X},
        IntegrableOn (fun s => gevreyBilin ν α s (evalAt a s) (evalAt b s) k) (Icc (0 : ℝ) T) volume →
        IntervalIntegrable (fun s => (Real.exp (-(gevreyRate ν α k * (t.1 - s))) : ℝ) •
          gevreyBilin ν α s (evalAt a s) (evalAt b s) k) volume 0 t.1 := by
      intro a b hB
      have hB_t := hB.mono_set (Icc_subset_Icc_right t.2.2)
      have hce : Continuous (fun s => Real.exp (-(gevreyRate ν α k * (t.1 - s)))) :=
        Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
      refine Integrable.mono' (hB_t.norm.const_mul 1) (hce.aestronglyMeasurable.smul hB_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_smul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa using mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])) (norm_nonneg _)
    rw [← intervalIntegral.integral_sub (mk_ii hI_vv.2.1) (mk_ii hI_ww.2.1),
      ← intervalIntegral.integral_add (mk_ii hI_dv.2.1) (mk_ii hI_wd.2.1),
      intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    have hsub : Ioc (0 : ℝ) t.1 ⊆ Icc (0 : ℝ) T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right t.2.2)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hI_vv.1,
      ae_restrict_of_ae_restrict_of_subset hsub hI_ww.1,
      ae_restrict_of_ae_restrict_of_subset hsub hI_dv.1,
      ae_restrict_of_ae_restrict_of_subset hsub hI_wd.1] with s hsvv hsww hsdv hswd
    rw [← smul_sub, ← smul_add]; congr 1
    unfold gevreyBilin; rw [← smul_sub, ← smul_add]; congr 1
    have uns : ∀ {a b : X}, Summable (fun p : NZ3 => ‖gevreyConvTerm ν α s (evalAt a s) (evalAt b s) k p‖) →
        Summable (fun p : NZ3 => nsConvTerm (gevreyUnweight ν α s (evalAt a s))
          (gevreyUnweight ν α s (evalAt b s)) k p) := by
      intro a b hs
      exact (hs.of_norm.const_smul (Real.exp (-(α * ν * s * kNorm k)) : ℝ)).congr fun p => by
        unfold gevreyConvTerm; rw [smul_smul, ← Real.exp_add]; simp
    unfold nsBilinear
    rw [← smul_sub, ← smul_add, ← lerayProjC_sub, ← lerayProjC_add,
      ← (uns hsvv).tsum_sub (uns hsww), ← (uns hsdv).tsum_add (uns hswd)]
    congr 2; refine tsum_congr fun p => ?_
    unfold nsConvTerm gevreyUnweight; split_ifs with h
    · have hv_sub : evalAt (v - w) s p = evalAt v s p - evalAt w s p := lp_toBCF_sub v w p (clampIcc hT s)
      have hq_sub : evalAt (v - w) s ⟨k.1 - p.1, h⟩ = evalAt v s ⟨k.1 - p.1, h⟩ - evalAt w s ⟨k.1 - p.1, h⟩ :=
        lp_toBCF_sub v w ⟨k.1 - p.1, h⟩ (clampIcc hT s)
      rw [hv_sub, hq_sub, smul_sub, smul_sub]
      have hdot_sub : kDotC (k.1 - p.1)
          ((Real.exp (-(α * ν * s * kNorm p)) : ℝ) • evalAt v s p -
           (Real.exp (-(α * ν * s * kNorm p)) : ℝ) • evalAt w s p) =
          kDotC (k.1 - p.1) ((Real.exp (-(α * ν * s * kNorm p)) : ℝ) • evalAt v s p) -
          kDotC (k.1 - p.1) ((Real.exp (-(α * ν * s * kNorm p)) : ℝ) • evalAt w s p) := by
        simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hdot_sub, sub_smul, smul_sub]; abel
    · simp
  -- Banach Fixed-Point Theorem on closed divergence-free ball `B_{Rα} ⊆ X`.
  have hu₀_nn : 0 ≤ chiNormM1 u₀ :=
    tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
  have hdisc_pos : 0 < 1 - 8 * chiNormM1 u₀ / νeff := by
    have : 8 * chiNormM1 u₀ / νeff < 1 := (div_lt_one hνeff).mpr (by linarith)
    linarith
  have hsqrt_le1 : Real.sqrt (1 - 8 * chiNormM1 u₀ / νeff) ≤ 1 := by
    have hnn : 0 ≤ 8 * chiNormM1 u₀ / νeff := by positivity
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hR_nn : 0 ≤ Rα := mul_nonneg (by linarith) (by linarith)
  have hR_lt : Rα < νeff / 2 := by
    have hs := Real.sqrt_pos.mpr hdisc_pos
    dsimp only [Rα]; nlinarith
  have hR_quad : 2 * chiNormM1 u₀ + νeff⁻¹ * Rα * Rα = Rα := by
    let sq : ℝ := Real.sqrt (1 - 8 * chiNormM1 u₀ / νeff)
    have hsq' : νeff * sq ^ 2 = νeff - 8 * chiNormM1 u₀ := by
      have hsq : sq ^ 2 = 1 - 8 * chiNormM1 u₀ / νeff := Real.sq_sqrt hdisc_pos.le
      rw [hsq]; field_simp [ne_of_gt hνeff]
    change 2 * chiNormM1 u₀ + νeff⁻¹ * ((νeff / 2) * (1 - sq)) * ((νeff / 2) * (1 - sq)) =
      (νeff / 2) * (1 - sq)
    field_simp [ne_of_gt hνeff]; nlinarith
  let BR : Set X := { v : X | (∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((v k).toBCF t) = 0) ∧
    v ∈ Metric.closedBall (0 : X) Rα }
  have hBR_closed : IsClosed BR := by
    have hdiv_cl : IsClosed { v : X | ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((v k).toBCF t) = 0 } := by
      have heq : { v : X | ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((v k).toBCF t) = 0 } =
          ⋂ (k : NZ3) (t : Icc (0 : ℝ) T), { v : X | kDotC k.1 ((v k).toBCF t) = 0 } := by
        ext v; simp only [mem_ofPred_eq, mem_iInter]
      rw [heq]; refine isClosed_iInter fun k => isClosed_iInter fun t => ?_
      have hlip : LipschitzWith ⟨kNorm k ^ 2, sq_nonneg _⟩
          (fun v : X => kDotC k.1 ((v k).toBCF t)) := by
        refine LipschitzWith.of_dist_le_mul fun v w => ?_
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : kDotC k.1 ((v k).toBCF t) - kDotC k.1 ((w k).toBCF t) =
            kDotC k.1 (((v - w) k).toBCF t) := by
          rw [lp_toBCF_sub]
          simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hsub]
        change ‖kDotC k.1 (((v - w) k).toBCF t)‖ ≤ kNorm k ^ 2 * ‖v - w‖
        have h1 : ‖kDotC k.1 (((v - w) k).toBCF t)‖ ≤ kNorm k * ‖((v - w) k).toBCF t‖ :=
          norm_kDotC_le k _
        have h2 : ‖((v - w) k).toBCF t‖ ≤ ‖((v - w) k).toBCF‖ :=
          ((v - w) k).toBCF.norm_coe_le_norm t
        have h3 : ‖((v - w) k).toBCF‖ ≤ kNorm k * ‖(v - w) k‖ := ModeSpace.bcf_norm_le _
        have h4 : ‖(v - w) k‖ ≤ ‖v - w‖ := lp.norm_apply_le_norm (by norm_num) (v - w) k
        have hk := kNorm_pos k
        nlinarith [sq_nonneg (kNorm k)]
      exact isClosed_eq hlip.continuous continuous_const
    exact hdiv_cl.inter Metric.isClosed_closedBall
  have hBR_complete : IsComplete BR := hBR_closed.isComplete
  classical
  let Φ : X → X := fun v =>
    if h : ∀ k : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC k.1 ((v k).toBCF t) = 0 then
      gHeat + gDuhOp v v h
    else 0
  have hMapsTo : MapsTo Φ BR BR := by
    intro v hv
    have hΦv : Φ v = gHeat + gDuhOp v v hv.1 := dite_eq_left hv.1
    rw [hΦv]; refine ⟨fun k t => ?_, ?_⟩
    · rw [lp_toBCF_add, kDotC_add]
      have h1 : kDotC k.1 ((gHeat k).toBCF t) = 0 := by
        change kDotC k.1 ((Real.exp (-(gevreyRate ν α k * t.1)) : ℝ) • u₀ k) = 0
        rw [kDotC_rsmul, hdiv₀ k, mul_zero]
      have h2 : kDotC k.1 ((gDuhOp v v hv.1 k).toBCF t) = 0 := hgDuh_div v v hv.1 k t.2
      rw [h1, h2, add_zero]
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have hv_le : ‖v‖ ≤ Rα := by simpa [Metric.mem_closedBall, dist_zero_right] using hv.2
      have h1 := norm_add_le gHeat (gDuhOp v v hv.1)
      have h2 := hgDuhOp_norm v v hv.1
      have h3 : νeff⁻¹ * ‖v‖ * ‖v‖ ≤ νeff⁻¹ * Rα * Rα :=
        mul_le_mul (mul_le_mul_of_nonneg_left hv_le (inv_nonneg.mpr hνeff.le)) hv_le (norm_nonneg _) (by positivity)
      linarith [hgHeat_norm, hR_quad]
  let K : NNReal := ⟨2 * Rα / νeff, by positivity⟩
  have hK_lt1 : K < 1 := by
    show (2 * Rα / νeff : ℝ) < 1
    exact (div_lt_one hνeff).mpr (by linarith)
  have hContract : ContractingWith K (hMapsTo.restrict Φ BR BR) := by
    refine ⟨hK_lt1, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (Φ v.1) (Φ w.1) ≤ (2 * Rα / νeff) * dist v.1 w.1
    rw [dist_eq_norm, dist_eq_norm]
    have hdsub : ∀ p : NZ3, ∀ t : Icc (0 : ℝ) T, kDotC p.1 (((v.1 - w.1) p).toBCF t) = 0 := by
      intro p t; rw [lp_toBCF_sub]
      simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ x : Fin 3, (p.1 x : ℂ) * (v.1 p).toBCF t x = 0 := v.2.1 p t
      have h2 : ∑ x : Fin 3, (p.1 x : ℂ) * (w.1 p).toBCF t x = 0 := w.2.1 p t
      rw [h1, h2, sub_self]
    rw [show Φ v.1 = gHeat + gDuhOp v.1 v.1 v.2.1 from dite_eq_left v.2.1,
      show Φ w.1 = gHeat + gDuhOp w.1 w.1 w.2.1 from dite_eq_left w.2.1,
      add_sub_add_left_eq_sub, hgDuhOp_sub v.1 w.1 v.2.1 w.2.1 hdsub]
    have h1 := norm_add_le (gDuhOp (v.1 - w.1) v.1 hdsub) (gDuhOp w.1 (v.1 - w.1) w.2.1)
    have h2 := hgDuhOp_norm (v.1 - w.1) v.1 hdsub
    have h3 := hgDuhOp_norm w.1 (v.1 - w.1) w.2.1
    have hv_le : ‖v.1‖ ≤ Rα := by simpa [Metric.mem_closedBall, dist_zero_right] using v.2.2
    have hw_le : ‖w.1‖ ≤ Rα := by simpa [Metric.mem_closedBall, dist_zero_right] using w.2.2
    have ha := mul_le_mul_of_nonneg_left hv_le (mul_nonneg (inv_nonneg.mpr hνeff.le) (norm_nonneg (v.1 - w.1)))
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr hνeff.le)) (norm_nonneg (v.1 - w.1))
    have heq : (2 * Rα / νeff) * ‖v.1 - w.1‖ = νeff⁻¹ * ‖v.1 - w.1‖ * Rα + νeff⁻¹ * Rα * ‖v.1 - w.1‖ := by
      field_simp [ne_of_gt hνeff]; ring
    linarith
  have h0_mem : (0 : X) ∈ BR := ⟨fun k t => by rw [lp_toBCF_zero]; exact kDotC_zero k.1,
    by simpa [Metric.mem_closedBall] using hR_nn⟩
  obtain ⟨vStar, hvStar_mem, hvStar_fix, -, -⟩ :=
    hContract.exists_fixedPoint' hBR_complete hMapsTo h0_mem (edist_ne_top 0 (Φ 0))
  have hvStar_eq : vStar = gHeat + gDuhOp vStar vStar hvStar_mem.1 := by
    have hfix : Φ vStar = vStar := hvStar_fix
    dsimp only [Φ] at hfix; rw [dite_eq_left hvStar_mem.1] at hfix; exact hfix.symm
  have hvStar_norm : ‖vStar‖ ≤ Rα := by simpa [Metric.mem_closedBall, dist_zero_right] using hvStar_mem.2
  -- Unweight `ũ k t = e^{-α ν t ‖k‖} vStar_k(t)` and show `ũ` is a mild solution in `E_T`!
  let util : NZ3 → ℝ → Vec3C := fun k t => (Real.exp (-(α * ν * t * kNorm k)) : ℝ) • evalAt vStar t k
  have hutil_cont : ∀ k : NZ3, ContinuousOn (util k) (Icc (0 : ℝ) T) := fun k =>
    ((Real.continuous_exp.comp (continuous_neg.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).smul
      (vStar k).eval_continuous).continuousOn
  have hutil_div : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (util k t) = 0 := fun k t _ => by
    dsimp only [util, evalAt]; rw [kDotC_rsmul, hvStar_mem.1 k (clampIcc hT t), mul_zero]
  have hutil_mild : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
      util k t = (Real.exp (-(ν * kSq k * t)) : ℝ) • u₀ k +
        ∫ s in (0 : ℝ)..t, (Real.exp (-(ν * kSq k * (t - s))) : ℝ) •
          nsBilinear (fun p => util p s) (fun p => util p s) k := by
    intro k t ht
    have hmode := congrArg (fun x : X => (x k).toBCF ⟨t, ht⟩) hvStar_eq
    rw [lp_toBCF_add] at hmode
    have hev : evalAt vStar t k = (vStar k).toBCF ⟨t, ht⟩ := by
      unfold evalAt; rw [clampIcc_of_mem hT ht]
    dsimp only [util]
    rw [hev, hmode, smul_add]
    congr 1
    · change (Real.exp (-(α * ν * t * kNorm k)) : ℝ) •
          ((Real.exp (-(gevreyRate ν α k * t)) : ℝ) • u₀ k) = _
      rw [smul_smul, ← Real.exp_add]; congr 2; unfold gevreyRate; ring
    · change (Real.exp (-(α * ν * t * kNorm k)) : ℝ) •
          ∫ s in (0 : ℝ)..t, (Real.exp (-(gevreyRate ν α k * (t - s))) : ℝ) •
            gevreyBilin ν α s (evalAt vStar s) (evalAt vStar s) k = _
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      unfold gevreyBilin gevreyUnweight
      rw [smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
      congr 2; unfold gevreyRate; ring
  have hutil_sum : Summable (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖util k t.1‖) +
        ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖util k s‖) := by
    refine Summable.of_nonneg_of_le (fun k => by
      have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
      have h1 : 0 ≤ ⨆ t : Icc (0 : ℝ) T, ‖util k t.1‖ := Real.iSup_nonneg fun _ => norm_nonneg _
      have h2 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖util k s‖ := intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _
      have hk := kNorm_pos k; positivity)
      (fun k => ?_) ((lp1_summable_norm vStar).mul_left (1 - α)⁻¹)
    rw [ModeSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
    have hsup_le : (⨆ t : Icc (0 : ℝ) T, ‖util k t.1‖) ≤ ⨆ t : Icc (0 : ℝ) T, ‖(vStar k).toBCF t‖ := by
      have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
      have hbdd : BddAbove (range fun t : Icc (0 : ℝ) T => ‖(vStar k).toBCF t‖) := by
        simpa [Set.image_univ] using (isCompact_univ.image (vStar k).toBCF.continuous.norm).bddAbove
      refine ciSup_le fun t => le_trans ?_ (le_ciSup hbdd t)
      dsimp only [util]; unfold evalAt; rw [clampIcc_of_mem hT t.2, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnn : 0 ≤ α * ν * t.1 * kNorm k :=
        mul_nonneg (mul_nonneg (mul_nonneg hα0 hν.le) t.2.1) (kNorm_pos k).le
      have hexp : Real.exp (-(α * ν * t.1 * kNorm k)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [norm_nonneg ((vStar k).toBCF t)]
    have hint_le : ∫ s in (0 : ℝ)..T, ‖util k s‖ ≤ ∫ s in (0 : ℝ)..T, ‖(vStar k).toBCF (clampIcc hT s)‖ := by
      refine intervalIntegral.integral_mono_on hT
        ((hutil_cont k).norm.intervalIntegrable_of_Icc hT)
        ((vStar k).norm_eval_intervalIntegrable 0 T) fun s hs => ?_
      dsimp only [util]; unfold evalAt; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnn : 0 ≤ α * ν * s * kNorm k :=
        mul_nonneg (mul_nonneg (mul_nonneg hα0 hν.le) hs.1) (kNorm_pos k).le
      have hexp : Real.exp (-(α * ν * s * kNorm k)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [norm_nonneg ((vStar k).toBCF (clampIcc hT s))]
    have h1a : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
    have hinv_nn : 0 ≤ (kNorm k)⁻¹ := inv_nonneg.mpr (kNorm_pos k).le
    have hsup_nn : 0 ≤ ⨆ t : Icc (0 : ℝ) T, ‖(vStar k).toBCF t‖ := by
      have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
      exact Real.iSup_nonneg fun _ => norm_nonneg _
    have h1 : (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖util k t.1‖) ≤
        (1 - α)⁻¹ * ((kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, ‖(vStar k).toBCF t‖)) :=
      le_trans (mul_le_mul_of_nonneg_left hsup_le hinv_nn)
        (le_mul_of_one_le_left (mul_nonneg hinv_nn hsup_nn) h1a)
    have h2 : ν * kNorm k * ∫ s in (0 : ℝ)..T, ‖util k s‖ ≤
        (1 - α)⁻¹ * (νeff * kNorm k * ∫ s in (0 : ℝ)..T, ‖(vStar k).toBCF (clampIcc hT s)‖) := by
      have hrew : (1 - α)⁻¹ * (νeff * kNorm k) = ν * kNorm k := by
        dsimp only [νeff]; field_simp [ne_of_gt (by linarith : 0 < 1 - α)]
      rw [← mul_assoc, hrew]
      exact mul_le_mul_of_nonneg_left hint_le (mul_nonneg hν.le (kNorm_pos k).le)
    linarith
  -- By UNCONDITIONAL UNIQUENESS (`lei_lin_3d_ns_unconditional_mild_uniqueness`), `u = util` on `[0, T]`!
  have hu_eq : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, u k t = util k t :=
    lei_lin_3d_ns_unconditional_mild_uniqueness ν T hν hT u₀ u util
      hcu hutil_cont hdu hutil_div hmild hutil_mild hsum_u hutil_sum
  have hexp_norm_eq : ∀ (k : NZ3) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      Real.exp (α * ν * t * kNorm k) * ‖u k t‖ = ‖(vStar k).toBCF ⟨t, ht⟩‖ := by
    intro k t ht
    rw [hu_eq k t ht]
    dsimp only [util]; unfold evalAt
    rw [clampIcc_of_mem hT ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← mul_assoc, ← Real.exp_add]
    simp
  have hmode_eq : (fun k : NZ3 =>
      (kNorm k)⁻¹ * (⨆ t : Icc (0 : ℝ) T, Real.exp (α * ν * t.1 * kNorm k) * ‖u k t.1‖) +
        νeff * kNorm k * ∫ s in (0 : ℝ)..T, Real.exp (α * ν * s * kNorm k) * ‖u k s‖) =
      (fun k : NZ3 => ‖vStar k‖) := by
    funext k
    rw [ModeSpace.norm_def, BoundedContinuousFunction.norm_eq_iSup_norm]
    congr 1
    · congr 1; exact iSup_congr fun t => hexp_norm_eq k t.1 t.2
    · congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hsI : s ∈ Icc (0 : ℝ) T := uIcc_of_le hT ▸ hs
      rw [hexp_norm_eq k s hsI, clampIcc_of_mem hT hsI]
  refine ⟨hmode_eq ▸ lp1_summable_norm vStar, hmode_eq ▸ (lp1_norm_eq vStar ▸ hvStar_norm), ?_, ?_⟩
  · intro t ht
    have hpt : ∀ k : NZ3, (kNorm k)⁻¹ * (Real.exp (α * ν * t * kNorm k) * ‖u k t‖) ≤ ‖vStar k‖ := by
      intro k
      rw [hexp_norm_eq k t ht, ModeSpace.norm_def]
      have h1 := (vStar k).toBCF.norm_coe_le_norm ⟨t, ht⟩
      have h2 : 0 ≤ νeff * kNorm k * ∫ s in (0 : ℝ)..T, ‖(vStar k).toBCF (clampIcc hT s)‖ :=
        mul_nonneg (mul_nonneg hνeff.le (kNorm_pos k).le)
          (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)
      have hinv := inv_nonneg.mpr (kNorm_pos k).le
      nlinarith
    have hsum_t : Summable (fun k : NZ3 => (kNorm k)⁻¹ * (Real.exp (α * ν * t * kNorm k) * ‖u k t‖)) :=
      Summable.of_nonneg_of_le (fun k => by have := kNorm_pos k; positivity) hpt (lp1_summable_norm vStar)
    calc ∑' k : NZ3, (kNorm k)⁻¹ * (Real.exp (α * ν * t * kNorm k) * ‖u k t‖)
        ≤ ∑' k : NZ3, ‖vStar k‖ := hsum_t.tsum_le_tsum hpt (lp1_summable_norm vStar)
      _ = ‖vStar‖ := (lp1_norm_eq vStar).symm
      _ ≤ Rα := hvStar_norm
  · intro t ht
    have hpt : ∀ k : NZ3, (kNorm k)⁻¹ * ‖u k t‖ ≤ Real.exp (-(α * ν * t)) * ‖vStar k‖ := by
      intro k
      have h1 : (kNorm k)⁻¹ * (Real.exp (α * ν * t * kNorm k) * ‖u k t‖) ≤ ‖vStar k‖ := by
        rw [hexp_norm_eq k t ht, ModeSpace.norm_def]
        have h1' := (vStar k).toBCF.norm_coe_le_norm ⟨t, ht⟩
        have h2' : 0 ≤ νeff * kNorm k * ∫ s in (0 : ℝ)..T, ‖(vStar k).toBCF (clampIcc hT s)‖ :=
          mul_nonneg (mul_nonneg hνeff.le (kNorm_pos k).le)
            (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _)
        have hinv := inv_nonneg.mpr (kNorm_pos k).le
        nlinarith
      have hgap : Real.exp (α * ν * t) ≤ Real.exp (α * ν * t * kNorm k) :=
        Real.exp_le_exp.mpr (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hα0 hν.le) ht.1) (one_le_kNorm k))
      have h2 : Real.exp (α * ν * t) * ((kNorm k)⁻¹ * ‖u k t‖) ≤ ‖vStar k‖ := by
        have hmul := mul_le_mul_of_nonneg_right hgap (norm_nonneg (u k t))
        have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (kNorm_pos k).le)
        linarith
      have hmul3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(α * ν * t))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul3
      exact hmul3
    have hsum_t : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u k t‖) :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _))
        hpt ((lp1_summable_norm vStar).mul_left _)
    calc chiNormM1 (fun k => u k t)
        ≤ ∑' k : NZ3, Real.exp (-(α * ν * t)) * ‖vStar k‖ :=
          hsum_t.tsum_le_tsum hpt ((lp1_summable_norm vStar).mul_left _)
      _ = Real.exp (-(α * ν * t)) * ‖vStar‖ := by rw [tsum_mul_left, ← lp1_norm_eq]
      _ ≤ Real.exp (-(α * ν * t)) * Rα := mul_le_mul_of_nonneg_left hvStar_norm (Real.exp_pos _).le
      _ = Rα * Real.exp (-(α * ν * t)) := mul_comm _ _

end GevreySmoothing

end MorpheusNS17
