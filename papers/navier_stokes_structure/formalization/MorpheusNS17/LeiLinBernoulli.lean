-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusNS17.LeiLinSpace

/-!
# Morpheus Paper #17 — Periodic-Only Sharp Bernoulli Exponential Decay for 3D Navier–Stokes (`MorpheusNS17.LeiLinBernoulli`)

Proves the periodic-only (`𝕋³`) sharp nonlinear Bernoulli exponential decay law at the full
linear Stokes rate `e^{-ν t}` for every divergence-free `C¹` Fourier 3D incompressible
Navier–Stokes solution in `𝒳⁻¹(𝕋³)` satisfying the sharp Lei–Lin (2011) threshold
`‖u(0)‖_{𝒳⁻¹} < ν`:

- Because every nonzero integer wavevector on `𝕋³` satisfies `‖k‖ ≥ 1` (`one_le_kNorm`),
  `‖u(s)‖_{𝒳⁻¹} ≤ ‖u(s)‖_{𝒳¹}` (strictly impossible on `ℝ³` where the heat semigroup only
  decays polynomially).
- Shifting `lei_lin_3d_ns_pde_global_dissipation_trap` to arbitrary subintervals `[a, b] ⊆ [0, T]`
  and refining by uniform continuity yields the exact integral Bernoulli inequality
  `E(b) + ∫_a^b (ν - E(s)) E(s) ds ≤ E(a)`.
- Comparing against the exact Bernoulli ODE profile
  `B_c(t) = ν c e^{-ν t} / (ν - c (1 - e^{-ν t}))` for `c ∈ (E(0), ν)` and letting `c → E(0)⁺`
  proves for EVERY `t ∈ [0, T]`:
  `‖u(t)‖_{𝒳⁻¹} ≤ ν ‖u(0)‖_{𝒳⁻¹} e^{-ν t} / (ν - ‖u(0)‖_{𝒳⁻¹} (1 - e^{-ν t}))`
  and `‖u(t)‖_{𝒳⁻¹} ≤ (ν / (ν - ‖u(0)‖_{𝒳⁻¹})) ‖u(0)‖_{𝒳⁻¹} e^{-ν t}`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped Topology ENNReal

private lemma chiNormM1_le_chiNorm1 {u : NZ3 → Vec3C}
    (hsum1 : Summable (fun k : NZ3 => kNorm k * ‖u k‖)) :
    chiNormM1 u ≤ chiNorm1 u := by
  have hsumM1 : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u k‖) :=
    (chiNorm0_sq_le_chiNormM1_mul_chiNorm1 hsum1).1
  refine hsumM1.tsum_le_tsum (fun k => ?_) hsum1
  have hk1 : (1 : ℝ) ≤ kNorm k := one_le_kNorm k
  have hinv : (kNorm k)⁻¹ ≤ kNorm k := by
    have h1 : (kNorm k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith
  exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)

/-- Exact Bernoulli comparison profile `B_c(t) = ν c e^{-ν t} / (ν - c (1 - e^{-ν t}))`. -/
private noncomputable def bernoulliSol (ν c t : ℝ) : ℝ :=
  ν * c * Real.exp (-(ν * t)) / (ν - c * (1 - Real.exp (-(ν * t))))

private lemma bernoulliSol_den_pos {ν c t : ℝ} (hν : 0 < ν) (hc0 : 0 ≤ c) (hcν : c < ν) (ht : 0 ≤ t) :
    0 < ν - c * (1 - Real.exp (-(ν * t))) := by
  have hexp_pos : 0 < Real.exp (-(ν * t)) := Real.exp_pos _
  have hexp_le1 : Real.exp (-(ν * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith

private lemma bernoulliSol_hasDerivAt {ν c t : ℝ} (hν : 0 < ν) (hc0 : 0 ≤ c) (hcν : c < ν) (ht : 0 ≤ t) :
    HasDerivAt (bernoulliSol ν c)
      (-((ν - bernoulliSol ν c t) * bernoulliSol ν c t)) t := by
  have hden : 0 < ν - c * (1 - Real.exp (-(ν * t))) := bernoulliSol_den_pos hν hc0 hcν ht
  have hden_ne : ν - c * (1 - Real.exp (-(ν * t))) ≠ 0 := ne_of_gt hden
  have hexp_d : HasDerivAt (fun r : ℝ => Real.exp (-(ν * r))) (-ν * Real.exp (-(ν * t))) t := by
    have h1 : HasDerivAt (fun r : ℝ => -(ν * r)) (-ν) t := by
      simpa using ((hasDerivAt_id' t).const_mul ν).fun_neg
    simpa [mul_comm] using h1.exp
  have hnum_d : HasDerivAt (fun r : ℝ => ν * c * Real.exp (-(ν * r)))
      (ν * c * (-ν * Real.exp (-(ν * t)))) t := hexp_d.const_mul (ν * c)
  have hden_d : HasDerivAt (fun r : ℝ => ν - c * (1 - Real.exp (-(ν * r))))
      (c * (-ν * Real.exp (-(ν * t)))) t := by
    have h1 : HasDerivAt (fun r : ℝ => 1 - Real.exp (-(ν * r))) (ν * Real.exp (-(ν * t))) t := by
      have hsub := hexp_d.const_sub 1
      convert hsub using 1; ring
    have h2 : HasDerivAt (fun r : ℝ => c * (1 - Real.exp (-(ν * r))))
        (c * (ν * Real.exp (-(ν * t)))) t := h1.const_mul c
    have h3 := h2.const_sub ν
    convert h3 using 1; ring
  have hq := hnum_d.div hden_d hden_ne
  have hfun : bernoulliSol ν c =
      (fun r : ℝ => ν * c * Real.exp (-(ν * r)) / (ν - c * (1 - Real.exp (-(ν * r))))) := rfl
  rw [hfun]
  convert hq using 1
  dsimp only
  field_simp [hden_ne]
  ring

/-- **Periodic-Only Sharp Bernoulli Exponential Decay at Full Linear Stokes Rate `e^{-ν t}`:**
On `𝕋³`, every divergence-free `C¹` Fourier 3D Navier–Stokes solution with `‖u(0)‖_{𝒳⁻¹} < ν`
obeys the sharp nonlinear Bernoulli decay bound at the full linear Stokes rate `e^{-ν t}` for
EVERY `t ∈ [0, T]`, strictly impossible on `ℝ³` without the periodic spectral gap `‖k‖ ≥ 1`. -/
theorem lei_lin_3d_ns_periodic_bernoulli_exponential_decay
    (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T)
    (u : NZ3 → ℝ → Vec3C)
    (hdiv : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0)
    (hode : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (u k) ((-((ν * kSq k : ℝ) : ℂ)) • u k t +
        nsBilinear (fun p => u p t) (fun p => u p t) k) t)
    (hsum1 : ∀ t ∈ Icc (0 : ℝ) T, Summable (fun k : NZ3 => kNorm k * ‖u k t‖))
    (hcont_m1 : ContinuousOn (fun t => chiNormM1 (fun k => u k t)) (Icc (0 : ℝ) T))
    (hint_1 : IntegrableOn (fun t => chiNorm1 (fun k => u k t)) (Icc (0 : ℝ) T) volume)
    (hcont_B : ∀ k : NZ3, ContinuousOn (fun t => nsBilinear (fun p => u p t) (fun p => u p t) k) (Icc (0 : ℝ) T))
    (hsmall : chiNormM1 (fun k => u k 0) < ν) :
    (∀ t ∈ Icc (0 : ℝ) T,
      chiNormM1 (fun k => u k t) ≤
        ν * chiNormM1 (fun k => u k 0) * Real.exp (-(ν * t)) /
          (ν - chiNormM1 (fun k => u k 0) * (1 - Real.exp (-(ν * t))))) ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      chiNormM1 (fun k => u k t) ≤
        (ν / (ν - chiNormM1 (fun k => u k 0))) *
          chiNormM1 (fun k => u k 0) * Real.exp (-(ν * t))) := by
  let E : ℝ → ℝ := fun t => chiNormM1 (fun k => u k t)
  have hE_nn : ∀ t, 0 ≤ E t := fun t =>
    tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
  have htrap0 := lei_lin_3d_ns_pde_global_dissipation_trap ν T hν hT u hdiv hode hsum1
    hcont_m1 hint_1 hcont_B hsmall
  -- Step 1: Time-shifted dissipation inequality on every subinterval `[a, b] ⊆ [0, T]`.
  have hsub_step : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      E b + (ν - E a) * (∫ s in a..b, E s) ≤ E a := by
    intro a b ha hab hb
    let v : NZ3 → ℝ → Vec3C := fun k r => u k (a + r)
    have hmap : ∀ r ∈ Icc (0 : ℝ) (b - a), a + r ∈ Icc (0 : ℝ) T :=
      fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hEa_lt : E a < ν := lt_of_le_of_lt (htrap0.1 a ⟨ha, le_trans hab hb⟩) hsmall
    have hD_int : IntervalIntegrable (fun r => chiNorm1 (fun k => v k r)) volume 0 (b - a) := by
      have hi : IntervalIntegrable (fun s => chiNorm1 (fun k => u k s)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hint_1.mono_set (Icc_subset_Icc ha hb))
      have htr := hi.comp_add_right a
      have hrew : (fun r => chiNorm1 (fun k => v k r)) = (fun r => chiNorm1 (fun k => u k (r + a))) :=
        funext fun r => by simp only [v, add_comm a r]
      rw [hrew]; simpa [sub_add_cancel] using htr
    have hv_trap := lei_lin_3d_ns_pde_global_dissipation_trap ν (b - a) hν (by linarith) v
      (fun k r hr => hdiv k (a + r) (hmap r hr))
      (fun k r hr => by
        have hadd_d : HasDerivAt (fun s : ℝ => a + s) 1 r := (hasDerivAt_id' r).const_add a
        have h1 := HasDerivAt.scomp r (hode k (a + r) (hmap r hr)) hadd_d
        simpa [v, Function.comp_def] using h1)
      (fun r hr => hsum1 (a + r) (hmap r hr))
      (hcont_m1.comp (continuous_const.add continuous_id).continuousOn (fun r hr => hmap r hr))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hD_int)
      (fun k => (hcont_B k).comp (continuous_const.add continuous_id).continuousOn (fun r hr => hmap r hr))
      (by simpa [v, E] using hEa_lt)
    have hE_int : IntervalIntegrable (fun r => E (a + r)) volume 0 (b - a) :=
      (hcont_m1.comp (continuous_const.add continuous_id).continuousOn
        (fun r hr => hmap r hr)).intervalIntegrable_of_Icc (by linarith)
    have hE_le_D : ∫ r in (0 : ℝ)..(b - a), E (a + r) ≤
        ∫ r in (0 : ℝ)..(b - a), chiNorm1 (fun k => v k r) :=
      intervalIntegral.integral_mono_on (by linarith) hE_int hD_int fun r hr =>
        chiNormM1_le_chiNorm1 (hsum1 (a + r) (hmap r hr))
    have hshift_E : ∫ r in (0 : ℝ)..(b - a), E (a + r) = ∫ s in a..b, E s := by
      have hrew : (fun r => E (a + r)) = (fun r => E (r + a)) := funext fun r => by rw [add_comm]
      rw [hrew, intervalIntegral.integral_comp_add_right E a]; simp [sub_add_cancel]
    have htr2 := hv_trap.2
    simp only [v, add_zero, add_sub_cancel] at htr2
    have hmul := mul_le_mul_of_nonneg_left (hshift_E ▸ hE_le_D) (by linarith : 0 ≤ ν - E a)
    linarith
  -- Step 2: Uniform-continuity Riemann refinement: `E b + ∫_a^b (ν - E s) * E s ≤ E a`.
  have hbern_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
      E b + ∫ s in a..b, (ν - E s) * E s ≤ E a := by
    intro a b ha hab hb
    have hE_cont_ab : ContinuousOn E (Icc a b) := hcont_m1.mono (Icc_subset_Icc ha hb)
    have hintE_nn : 0 ≤ ∫ s in a..b, E s := intervalIntegral.integral_nonneg hab fun s _ => hE_nn s
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let η : ℝ := ε / ((∫ s in a..b, E s) + 1)
    have hη_pos : 0 < η := div_pos hε (by linarith)
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hE_cont_ab
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
    let n : ℕ := max 1 (⌈(b - a) / δ⌉₊ + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let h : ℝ := (b - a) / (n : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg (by linarith) hn_pos.le
    have hh_lt : h < δ := by
      have h1 : (b - a) / δ < (n : ℝ) := by
        have hc : (b - a) / δ ≤ (⌈(b - a) / δ⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈(b - a) / δ⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right 1 _
        linarith
      rw [div_lt_iff₀ hn_pos]
      have h2 := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    let pt : ℕ → ℝ := fun i => a + (i : ℝ) * h
    have hpt_le : ∀ i ≤ n, pt i ∈ Icc a b := by
      intro i hi
      have h1 : (i : ℝ) * h ≤ b - a :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh_nn)
          (le_of_eq (by dsimp only [h]; field_simp [ne_of_gt hn_pos]))
      exact ⟨by dsimp only [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) i], by dsimp only [pt]; linarith⟩
    have hstep_i : ∀ i < n,
        E (pt (i + 1)) + ∫ s in pt i..pt (i + 1), (ν - E s) * E s ≤
          E (pt i) + η * ∫ s in pt i..pt (i + 1), E s := by
      intro i hi
      have hpi := hpt_le i (by omega)
      have hpi1 := hpt_le (i + 1) (by omega)
      have hle_pt : pt i ≤ pt (i + 1) := by dsimp only [pt]; push_cast; linarith
      have hbase := hsub_step (pt i) (pt (i + 1)) (le_trans ha hpi.1) hle_pt (le_trans hpi1.2 hb)
      have hsub_i : Icc (pt i) (pt (i + 1)) ⊆ Icc a b := Icc_subset_Icc hpi.1 hpi1.2
      have hEi_int : IntervalIntegrable E volume (pt i) (pt (i + 1)) :=
        (hE_cont_ab.mono hsub_i).intervalIntegrable_of_Icc hle_pt
      have hBEi_int : IntervalIntegrable (fun s => (ν - E s) * E s) volume (pt i) (pt (i + 1)) :=
        ((continuousOn_const.sub (hE_cont_ab.mono hsub_i)).mul (hE_cont_ab.mono hsub_i)).intervalIntegrable_of_Icc hle_pt
      have hpt_bound : ∀ s ∈ Icc (pt i) (pt (i + 1)),
          (ν - E s) * E s ≤ (ν - E (pt i) + η) * E s := by
        intro s hs
        have hdist : dist s (pt i) < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have hgap : pt (i + 1) - pt i = h := by dsimp only [pt]; push_cast; ring
          linarith [hs.2]
        have hE_close := hδ s (hsub_i hs) (pt i) hpi hdist
        rw [Real.dist_eq] at hE_close
        exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp hE_close).1]) (hE_nn s)
      have hint_mono := intervalIntegral.integral_mono_on hle_pt hBEi_int
        (hEi_int.const_mul (ν - E (pt i) + η)) hpt_bound
      rw [intervalIntegral.integral_const_mul] at hint_mono
      linarith
    have htele : ∀ k ≤ n,
        E (pt k) + ∫ s in a..pt k, (ν - E s) * E s ≤ E a + η * ∫ s in a..pt k, E s := by
      intro k hk
      induction k with
      | zero => simp [pt]
      | succ k ih =>
        have hprev := ih (by omega)
        have hst := hstep_i k (by omega)
        have hpk := hpt_le k (by omega)
        have hpk1 := hpt_le (k + 1) hk
        have hle_k : pt k ≤ pt (k + 1) := by dsimp only [pt]; push_cast; linarith
        have hi1 : IntervalIntegrable (fun s => (ν - E s) * E s) volume a (pt k) :=
          ((continuousOn_const.sub (hE_cont_ab.mono (Icc_subset_Icc_right hpk.2))).mul
            (hE_cont_ab.mono (Icc_subset_Icc_right hpk.2))).intervalIntegrable_of_Icc hpk.1
        have hi2 : IntervalIntegrable (fun s => (ν - E s) * E s) volume (pt k) (pt (k + 1)) :=
          ((continuousOn_const.sub (hE_cont_ab.mono (Icc_subset_Icc hpk.1 hpk1.2))).mul
            (hE_cont_ab.mono (Icc_subset_Icc hpk.1 hpk1.2))).intervalIntegrable_of_Icc hle_k
        have he1 : IntervalIntegrable E volume a (pt k) :=
          (hE_cont_ab.mono (Icc_subset_Icc_right hpk.2)).intervalIntegrable_of_Icc hpk.1
        have he2 : IntervalIntegrable E volume (pt k) (pt (k + 1)) :=
          (hE_cont_ab.mono (Icc_subset_Icc hpk.1 hpk1.2)).intervalIntegrable_of_Icc hle_k
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          ← intervalIntegral.integral_add_adjacent_intervals he1 he2]
        linarith
    have hptn : pt n = b := by dsimp only [pt, h]; field_simp [ne_of_gt hn_pos]; ring
    have hfinal := htele n le_rfl
    rw [hptn] at hfinal
    have hη_mul : η * (∫ s in a..b, E s) ≤ ε := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < (∫ s in a..b, E s) + 1)]
      nlinarith
    linarith
  -- Step 3: Strict-initial comparison against exact Bernoulli ODE `B_c` for every `c ∈ (E 0, ν)`.
  have hcomp_c : ∀ c : ℝ, E 0 < c → c < ν → ∀ t ∈ Icc (0 : ℝ) T, E t ≤ bernoulliSol ν c t := by
    intro c hc_gt hc_lt t ht
    have hc0 : 0 ≤ c := le_trans (hE_nn 0) hc_gt.le
    by_contra hbad
    push Not at hbad
    have hB_cont : ContinuousOn (bernoulliSol ν c) (Icc (0 : ℝ) T) :=
      fun s hs => (bernoulliSol_hasDerivAt hν hc0 hc_lt hs.1).continuousAt.continuousWithinAt
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) T | bernoulliSol ν c s ≤ E s}
    have hS_ne : S.Nonempty := ⟨t, ht, hbad.le⟩
    have hS_closed : IsClosed S := by
      have heq : S = Icc (0 : ℝ) T ∩ (fun s => E s - bernoulliSol ν c s) ⁻¹' Ici 0 := by
        ext s; simp [S, sub_nonneg]
      rw [heq]; exact (hcont_m1.sub hB_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun s hs => hs.1
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_id.continuousOn
    have hB0 : bernoulliSol ν c 0 = c := by unfold bernoulliSol; simp [ne_of_gt hν]
    have htstar_pos : 0 < tstar := by
      by_contra hle0
      have ht0 : tstar = 0 := le_antisymm (not_lt.mp hle0) htstar_mem.1.1
      have hmem := htstar_mem.2; rw [ht0, hB0] at hmem; linarith
    have hlt_before : ∀ s ∈ Ico (0 : ℝ) tstar, E s < bernoulliSol ν c s := by
      intro s hs; by_contra hge; push Not at hge
      exact absurd (htstar_min ⟨⟨hs.1, le_trans hs.2.le htstar_mem.1.2⟩, hge⟩) (not_le.mpr hs.2)
    have hEq_star : E tstar = bernoulliSol ν c tstar := by
      refine le_antisymm ?_ htstar_mem.2
      have hle_filt : 𝓝[<] tstar ≤ 𝓝[Icc (0 : ℝ) T] tstar :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
          filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
          exact ⟨hs.1.le, le_trans hs.2.le htstar_mem.1.2⟩))
      have hlim : Tendsto (fun s => bernoulliSol ν c s - E s) (𝓝[<] tstar)
          (𝓝 (bernoulliSol ν c tstar - E tstar)) :=
        ((hB_cont.sub hcont_m1) tstar htstar_mem.1).tendsto.mono_left hle_filt
      have hge0 : ∀ᶠ s in 𝓝[<] tstar, 0 ≤ bernoulliSol ν c s - E s := by
        filter_upwards [Ioo_mem_nhdsLT htstar_pos] with s hs
        linarith [hlt_before s ⟨hs.1.le, hs.2⟩]
      have hnn := ge_of_tendsto hlim hge0
      linarith
    let η : ℝ := min tstar (1 / (2 * ν))
    have hη_pos : 0 < η := lt_min htstar_pos (by positivity)
    let a : ℝ := tstar - η
    have ha_nn : 0 ≤ a := by dsimp only [a, η]; linarith [min_le_left tstar (1 / (2 * ν))]
    have ha_lt : a < tstar := by dsimp only [a]; linarith
    have hab_sub : Icc a tstar ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha_nn htstar_mem.1.2
    let g : ℝ → ℝ := fun s => bernoulliSol ν c s - E s
    have hg_cont : ContinuousOn g (Icc a tstar) := (hB_cont.sub hcont_m1).mono hab_sub
    obtain ⟨τ, hτ_mem, hτ_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, ha_lt.le⟩ hg_cont
    have hM_pos : 0 < g τ :=
      lt_of_lt_of_le (by dsimp only [g]; linarith [hlt_before a ⟨ha_nn, ha_lt⟩]) (hτ_max ⟨le_rfl, ha_lt.le⟩)
    have hsub_τ : Icc τ tstar ⊆ Icc (0 : ℝ) T := Icc_subset_Icc (le_trans ha_nn hτ_mem.1) htstar_mem.1.2
    have hB_ftc : bernoulliSol ν c tstar - bernoulliSol ν c τ =
        ∫ s in τ..tstar, -((ν - bernoulliSol ν c s) * bernoulliSol ν c s) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => bernoulliSol_hasDerivAt hν hc0 hc_lt
          (le_trans (le_trans ha_nn hτ_mem.1) (uIcc_of_le hτ_mem.2 ▸ hs).1))
        ((((continuousOn_const.sub (hB_cont.mono hsub_τ)).mul
          (hB_cont.mono hsub_τ)).neg).intervalIntegrable_of_Icc hτ_mem.2)).symm
    have hE_ineq := hbern_int τ tstar (le_trans ha_nn hτ_mem.1) hτ_mem.2 htstar_mem.1.2
    have hiB : IntervalIntegrable (fun s => (ν - bernoulliSol ν c s) * bernoulliSol ν c s) volume τ tstar :=
      ((continuousOn_const.sub (hB_cont.mono hsub_τ)).mul (hB_cont.mono hsub_τ)).intervalIntegrable_of_Icc hτ_mem.2
    have hiE : IntervalIntegrable (fun s => (ν - E s) * E s) volume τ tstar :=
      ((continuousOn_const.sub (hcont_m1.mono hsub_τ)).mul (hcont_m1.mono hsub_τ)).intervalIntegrable_of_Icc hτ_mem.2
    have hdiff_int : g τ ≤ ∫ s in τ..tstar,
        ((ν - bernoulliSol ν c s) * bernoulliSol ν c s - (ν - E s) * E s) := by
      rw [intervalIntegral.integral_sub hiB hiE]
      rw [intervalIntegral.integral_neg] at hB_ftc
      dsimp only [g]; linarith [hEq_star, hB_ftc, hE_ineq]
    have hpt_lip : ∀ s ∈ Icc τ tstar,
        (ν - bernoulliSol ν c s) * bernoulliSol ν c s - (ν - E s) * E s ≤ ν * g τ := by
      intro s hs
      have hfact : (ν - bernoulliSol ν c s) * bernoulliSol ν c s - (ν - E s) * E s =
          g s * (ν - bernoulliSol ν c s - E s) := by dsimp only [g]; ring
      rw [hfact]
      have hg_nn : 0 ≤ g s := by
        by_cases hst : s = tstar
        · subst hst; dsimp only [g]; linarith [hEq_star]
        · dsimp only [g]
          linarith [hlt_before s ⟨le_trans (le_trans ha_nn hτ_mem.1) hs.1, lt_of_le_of_ne hs.2 hst⟩]
      have hB_nn : 0 ≤ bernoulliSol ν c s :=
        div_nonneg (mul_nonneg (mul_nonneg hν.le hc0) (Real.exp_pos _).le)
          (bernoulliSol_den_pos hν hc0 hc_lt (le_trans (le_trans ha_nn hτ_mem.1) hs.1)).le
      have hgs_le : g s ≤ g τ := hτ_max ⟨le_trans hτ_mem.1 hs.1, hs.2⟩
      calc g s * (ν - bernoulliSol ν c s - E s)
          ≤ g s * ν := mul_le_mul_of_nonneg_left (by linarith [hE_nn s]) hg_nn
        _ ≤ g τ * ν := mul_le_mul_of_nonneg_right hgs_le hν.le
        _ = ν * g τ := mul_comm _ _
    have hint_up := intervalIntegral.integral_mono_on hτ_mem.2 (hiB.sub hiE)
      intervalIntegrable_const hpt_lip
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_up
    have hlen : ν * (tstar - τ) ≤ 1 / 2 := by
      have h3 : tstar - τ ≤ 1 / (2 * ν) := le_trans (by dsimp only [a] at hτ_mem; linarith [hτ_mem.1]) (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left h3 hν.le
      have hsimp : ν * (1 / (2 * ν)) = 1 / 2 := by field_simp [ne_of_gt hν]
      linarith
    have h1 : (tstar - τ) * (ν * g τ) = (ν * (tstar - τ)) * g τ := by ring
    have h2 : (ν * (tstar - τ)) * g τ ≤ (1 / 2 : ℝ) * g τ := mul_le_mul_of_nonneg_right hlen hM_pos.le
    linarith [hdiff_int, hint_up]
  -- Step 4: Pass `c → E 0⁺` by continuity of `c ↦ bernoulliSol ν c t`.
  have hbern_sharp : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ bernoulliSol ν (E 0) t := by
    intro t ht
    have hcont_c : ContinuousAt (fun c => bernoulliSol ν c t) (E 0) := by
      unfold bernoulliSol
      have hden := ne_of_gt (bernoulliSol_den_pos hν (hE_nn 0) hsmall ht.1)
      exact ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden
    have hlim : Tendsto (fun c => bernoulliSol ν c t) (𝓝[>] E 0) (𝓝 (bernoulliSol ν (E 0) t)) :=
      hcont_c.tendsto.mono_left nhdsWithin_le_nhds
    have hge : ∀ᶠ c in 𝓝[>] E 0, E t ≤ bernoulliSol ν c t := by
      filter_upwards [Ioo_mem_nhdsGT hsmall] with c hc using hcomp_c c hc.1 hc.2 t ht
    exact ge_of_tendsto hlim hge
  refine ⟨hbern_sharp, fun t ht => ?_⟩
  have h1 := hbern_sharp t ht
  unfold bernoulliSol at h1
  have hden_lo : ν - E 0 ≤ ν - E 0 * (1 - Real.exp (-(ν * t))) := by
    have : 0 ≤ E 0 * Real.exp (-(ν * t)) := mul_nonneg (hE_nn 0) (Real.exp_pos _).le
    linarith
  have hnum_nn : 0 ≤ ν * E 0 * Real.exp (-(ν * t)) := by have := hE_nn 0; positivity
  have hdiv := div_le_div_of_nonneg_left hnum_nn (by linarith : 0 < ν - E 0) hden_lo
  have hrew : ν * E 0 * Real.exp (-(ν * t)) / (ν - E 0) =
      (ν / (ν - E 0)) * E 0 * Real.exp (-(ν * t)) := by ring
  linarith

end MorpheusNS17
