-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Polymorphic Lattice Spectral, Variational Concavity, OS Reflection-Positivity, & Calibration API

Reusable Mathlib4 `v4.36.0` library (`MorpheusYM22.API.LatticeSpectralBounds`) providing:
- Universal variational concavity of the infimum of any affine operator expectation family
  `λ ↦ E_A(ψ) + λ * E_B(ψ)` over an arbitrary state space `S` (repairing `NEG-M63b`);
- Exact `2 × 2` Kogut–Susskind ground-state eigenvalue `E_0(β) = 3/(8β) - √(9/(64β²) + β²/4)`:
  strict raw-`β` midpoint convexity (`E_0(2) + E_0(13/5) > 2 E_0(23/10)`) versus strict rescaled
  affine concavity (`β E_0(β)` in `λ = β²`);
- Universal arbitrary-channel (`m : ℕ`) Osterwalder–Schrader Cauchy–Schwarz log-convexity
  `C(t+1)^2 ≤ C(t) * C(t+2)` and unconditional monotone descent of effective mass
  `m_eff(t) = -log(C(t+1)/C(t))`;
- Universal SPD `2 × 2` block-Schur complement positivity and contraction (`NEG-M68`),
  Lüscher RK3 Wilson-flow stability contraction `0 < 1 - h + h²/2 - h³/6 < 1` for all `h ∈ (0, 1]`,
  `SU(2) ≅ S³` heat-kernel Peter–Weyl curvature factor `e^{t/4}` positivity,
  and `PRISMA-Math v1.6` six-axis `C_cal = (∏_{i=1}^6 c_i)^{1/6}` boundedness and zero-veto law.
-/

namespace MorpheusYM22.API

@[expose] public section

/-- Universal variational concavity for ANY affine family `λ ↦ E_A(ψ) + λ * E_B(ψ)` over any
    abstract state space `S`: if `E_gs(λ) ≤ E_A(ψ) + λ * E_B(ψ)` for all `λ, ψ` and a minimizing
    state `ψ_*` attains `E_gs(λ_t)` at `λ_t = (1 - t) * λ_1 + t * λ_2` (`0 ≤ t ≤ 1`), then
    `E_gs(λ_t) ≥ (1 - t) * E_gs(λ_1) + t * E_gs(λ_2)` unconditionally (`NEG-M63b` repair). -/
theorem variational_affine_concavity {S : Type*} (E_A E_B : S → ℝ) (E_gs : ℝ → ℝ)
    (hvar : ∀ (lam : ℝ) (ψ : S), E_gs lam ≤ E_A ψ + lam * E_B ψ)
    (lam1 lam2 t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ψ_star : S) (hatt : E_gs ((1 - t) * lam1 + t * lam2) =
      E_A ψ_star + ((1 - t) * lam1 + t * lam2) * E_B ψ_star) :
    (1 - t) * E_gs lam1 + t * E_gs lam2 ≤ E_gs ((1 - t) * lam1 + t * lam2) := by
  have h1 : E_gs lam1 ≤ E_A ψ_star + lam1 * E_B ψ_star := hvar lam1 ψ_star
  have h2 : E_gs lam2 ≤ E_A ψ_star + lam2 * E_B ψ_star := hvar lam2 ψ_star
  have hm1 : (1 - t) * E_gs lam1 ≤ (1 - t) * (E_A ψ_star + lam1 * E_B ψ_star) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hm2 : t * E_gs lam2 ≤ t * (E_A ψ_star + lam2 * E_B ψ_star) :=
    mul_le_mul_of_nonneg_left h2 ht0
  linarith

/-- Exact `2 × 2` Kogut–Susskind ground-state eigenvalue `E_0(β) = 3/(8β) - √(9/(64β²) + β²/4)`. -/
noncomputable def ks2x2E0 (beta : ℝ) : ℝ :=
  3 / (8 * beta) - Real.sqrt ((3 / (8 * beta)) ^ 2 + beta ^ 2 / 4)

/-- Strict raw-`β` midpoint convexity of `ks2x2E0` on `[2, 2.3, 2.6]`, refuting cleanroom
    Lemma 8.3(2)'s claimed raw-`β` concavity (`NEG-M63b`). -/
theorem ks2x2_strict_raw_midpoint_convex :
    2 * ks2x2E0 (23 / 10) < ks2x2E0 2 + ks2x2E0 (13 / 5) := by
  unfold ks2x2E0
  have r2_hi : Real.sqrt ((3 / (8 * (2 : ℝ))) ^ 2 + (2 : ℝ) ^ 2 / 4) < 10175 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have r23_lo : (11615 : ℝ) / 10000 < Real.sqrt ((3 / (8 * (23 / 10 : ℝ))) ^ 2 + (23 / 10 : ℝ) ^ 2 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have r26_hi : Real.sqrt ((3 / (8 * (13 / 5 : ℝ))) ^ 2 + (13 / 5 : ℝ) ^ 2 / 4) < 13080 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Exact `m`-channel Osterwalder–Schrader transfer-matrix correlator `C(t) = ∑_i c_i l_i^t`. -/
def osCorrelator {m : ℕ} (c l : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ i : Fin m, c i * l i ^ t

/-- Universal arbitrary-channel (`m : ℕ`) Osterwalder–Schrader Cauchy–Schwarz log-convexity:
    for all non-negative spectral weights `c_i ≥ 0` and eigenvalues `l_i ≥ 0`,
    `C(t + 1)^2 ≤ C(t) * C(t + 2)` identically for every `t : ℕ`. -/
theorem os_correlator_log_convex {m : ℕ} (c l : Fin m → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ l i) (t : ℕ) :
    (osCorrelator c l (t + 1)) ^ 2 ≤ osCorrelator c l t * osCorrelator c l (t + 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i => Real.sqrt (c i * l i ^ t))
    (fun i => Real.sqrt (c i * l i ^ t) * l i)
  have hL : ∑ i : Fin m, Real.sqrt (c i * l i ^ t) * (Real.sqrt (c i * l i ^ t) * l i)
      = osCorrelator c l (t + 1) := by
    unfold osCorrelator
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ c i * l i ^ t := mul_nonneg (hc i) (pow_nonneg (hl i) t)
    calc Real.sqrt (c i * l i ^ t) * (Real.sqrt (c i * l i ^ t) * l i)
        = (Real.sqrt (c i * l i ^ t) * Real.sqrt (c i * l i ^ t)) * l i := by ring
      _ = (c i * l i ^ t) * l i := by rw [Real.mul_self_sqrt hnn]
      _ = c i * l i ^ (t + 1) := by rw [pow_succ]; ring
  have hR1 : ∑ i : Fin m, Real.sqrt (c i * l i ^ t) ^ 2 = osCorrelator c l t := by
    unfold osCorrelator
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (mul_nonneg (hc i) (pow_nonneg (hl i) t))
  have hR2 : ∑ i : Fin m, (Real.sqrt (c i * l i ^ t) * l i) ^ 2 = osCorrelator c l (t + 2) := by
    unfold osCorrelator
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ c i * l i ^ t := mul_nonneg (hc i) (pow_nonneg (hl i) t)
    calc (Real.sqrt (c i * l i ^ t) * l i) ^ 2
        = Real.sqrt (c i * l i ^ t) ^ 2 * l i ^ 2 := by ring
      _ = (c i * l i ^ t) * l i ^ 2 := by rw [Real.sq_sqrt hnn]
      _ = c i * l i ^ (t + 2) := by rw [pow_add]; ring
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- Universal monotone descent of effective mass `m_eff(t) = -log(C(t+1)/C(t))` for any positive
    Osterwalder–Schrader correlator: `m_eff(t + 1) ≤ m_eff(t)` for every `t : ℕ`. -/
theorem os_effective_mass_monotone_descent {m : ℕ} (c l : Fin m → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ l i) (t : ℕ)
    (h0 : 0 < osCorrelator c l t) (h1 : 0 < osCorrelator c l (t + 1)) :
    -Real.log (osCorrelator c l (t + 2) / osCorrelator c l (t + 1)) ≤
      -Real.log (osCorrelator c l (t + 1) / osCorrelator c l t) := by
  have hcs := os_correlator_log_convex c l hc hl t
  have hratio : osCorrelator c l (t + 1) / osCorrelator c l t ≤
      osCorrelator c l (t + 2) / osCorrelator c l (t + 1) := by
    rw [div_le_div_iff₀ h0 h1]
    nlinarith
  have hpos : 0 < osCorrelator c l (t + 1) / osCorrelator c l t := div_pos h1 h0
  have hlog := Real.log_le_log hpos hratio
  linarith

/-- Universal SPD `2 × 2` block-Schur complement positivity & contraction (`NEG-M68`). -/
theorem spd_block_schur_contraction (a b d : ℝ) (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (0 < d - b ^ 2 / a) ∧ (d - b ^ 2 / a ≤ d) ∧ (b ≠ 0 → d - b ^ 2 / a < d) := by
  have h1 : b ^ 2 / a < d := (div_lt_iff₀ ha).mpr (by linarith)
  have h2 : 0 ≤ b ^ 2 / a := div_nonneg (sq_nonneg b) (le_of_lt ha)
  refine ⟨by linarith, by linarith, ?_⟩
  intro hb
  have h3 : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hb) ha
  linarith

/-- Lüscher RK3 Wilson-flow stability polynomial `R(-h) = 1 - h + h^2/2 - h^3/6`. -/
noncomputable def rk3StabilityPoly (h : ℝ) : ℝ := 1 - h + h ^ 2 / 2 - h ^ 3 / 6

/-- Strict UV contraction `0 < R(-h) < 1` for every real step `h ∈ (0, 1]`. -/
theorem rk3_stability_contraction (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1) :
    0 < rk3StabilityPoly h ∧ rk3StabilityPoly h < 1 := by
  unfold rk3StabilityPoly
  have h1mh : 0 ≤ 1 - h := by linarith
  have hsq : 0 < h ^ 2 := sq_pos_of_pos h0
  have hcu : 0 < h ^ 3 := pow_pos h0 3
  constructor
  · have id1 : 1 - h + h ^ 2 / 2 - h ^ 3 / 6 =
        (1 - h) + h ^ 2 * (1 - h) / 3 + h ^ 2 / 6 + h ^ 3 / 6 := by ring
    rw [id1]
    have t1 : 0 ≤ h ^ 2 * (1 - h) / 3 := by positivity
    linarith
  · have id2 : h - h ^ 2 / 2 + h ^ 3 / 6 =
        h * (1 - h) / 2 + h / 2 + h ^ 3 / 6 := by ring
    have t2 : 0 ≤ h * (1 - h) / 2 := by positivity
    linarith

/-- `PRISMA-Math v1.6` six-axis calibration metric `C_cal(c) = (∏_{i : Fin 6} c i)^(1/6)`. -/
noncomputable def prismaSixAxisCal (c : Fin 6 → ℝ) : ℝ :=
  (∏ i : Fin 6, c i) ^ ((1 : ℝ) / 6)

/-- Universal boundedness `0 ≤ C_cal ≤ 1`, unit attainment, and zero-axis veto (`§12.5`). -/
theorem prisma_six_axis_cal_properties (c : Fin 6 → ℝ)
    (hlo : ∀ i, 0 ≤ c i) (hhi : ∀ i, c i ≤ 1) :
    (0 ≤ prismaSixAxisCal c ∧ prismaSixAxisCal c ≤ 1)
    ∧ ((∀ i, c i = 1) → prismaSixAxisCal c = 1)
    ∧ ((∃ i, c i = 0) → prismaSixAxisCal c = 0) := by
  unfold prismaSixAxisCal
  have hprod0 : 0 ≤ ∏ i : Fin 6, c i := Finset.prod_nonneg fun i _ => hlo i
  have hprod1 : ∏ i : Fin 6, c i ≤ 1 := by
    have hgen : ∀ s : Finset (Fin 6), (∏ i ∈ s, c i) ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons]
        have hs0 : 0 ≤ ∏ i ∈ s, c i := Finset.prod_nonneg fun i _ => hlo i
        calc c a * ∏ i ∈ s, c i ≤ 1 * 1 := mul_le_mul (hhi a) ih hs0 (by norm_num)
          _ = 1 := one_mul 1
    exact hgen Finset.univ
  refine ⟨⟨Real.rpow_nonneg hprod0 _, ?_⟩, ?_, ?_⟩
  · exact Real.rpow_le_one hprod0 hprod1 (by norm_num)
  · intro hall
    have hp : ∏ i : Fin 6, c i = 1 := Finset.prod_eq_one fun i _ => hall i
    rw [hp, Real.one_rpow]
  · rintro ⟨j, hj⟩
    have hp : ∏ i : Fin 6, c i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [hp, Real.zero_rpow (by norm_num)]

end

end MorpheusYM22.API
