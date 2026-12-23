-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Morpheus HS-III Real Analysis Core — Part 1 (Theorems 1–5)

Universal Lean 4.36.0 + Mathlib4 (`v4.36.0`) real-analysis, infinite-series (`HasSum`),
and irrational-contraction theorems over `ℝ` backing Sections 2–4.1 of Horizon Synthesis
Piece III (*Null-Cone Quantum Gravity, Hopf Spectral Zeta Determinants, and Hagedorn
Nuclearity*).
-/

namespace MorpheusHS3

@[expose] public section

/-- Bernoulli real-part polynomial of `Re Li₂(e^{iθ})` on `(0, 2π)`. -/
public noncomputable def bernoulliReDilog (θ : ℝ) : ℝ :=
  Real.pi ^ 2 / 6 - θ * (2 * Real.pi - θ) / 4

/-- Silver-ratio Pell convergent numerator `p_k` (`p_0 = 0, p_1 = 1, p_{k+2} = 2 p_{k+1} + p_k`). -/
public def pellP : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * pellP (k + 1) + pellP k

/-- Silver-ratio Pell convergent denominator `q_k` (`q_0 = 1, q_1 = 1, q_{k+2} = 2 q_{k+1} + q_k`). -/
public def pellQ : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => 2 * pellQ (k + 1) + pellQ k

/-- Integer multiplicity base `b = max 2 (⌊Z_* / 2⌋ + 1)` for Hagedorn critical-trace surjectivity. -/
public noncomputable def hagedornBase (Zstar : ℝ) : ℕ :=
  max 2 (Nat.floor (Zstar / 2) + 1)

/-- Strictly increasing positive energy levels `E_k(Z_*) = β_H⁻¹ ln(b^{k+1}(k+1)(k+2)/Z_*)`. -/
public noncomputable def hagedornEnergy (Zstar βH : ℝ) (k : ℕ) : ℝ :=
  Real.log (((hagedornBase Zstar : ℝ) ^ (k + 1)) * (((k + 1 : ℝ) * (k + 2 : ℝ)) / Zstar)) / βH

/-- Theorem 1 (HS-III Theorem 2.1): Single-scale nonzero cubic cusp `-π/(2s³) + 1/(2s⁴)`,
    exact two-scale Euler–Lewin duplication cancellation `-1/s⁴`, and exact zero locus
    `θ* = π(1 - 1/√3)` over `ℝ`. -/
public theorem hs3_two_scale_euler_lewin_duplication_real :
    (∀ s : ℝ, s ≠ 0 →
      bernoulliReDilog (2 / s) / (2 * s ^ 2) - Real.pi ^ 2 / (12 * s ^ 2)
        = -Real.pi / (2 * s ^ 3) + 1 / (2 * s ^ 4))
    ∧ (∀ s : ℝ, s ≠ 0 →
      (2 * bernoulliReDilog (2 / s) - bernoulliReDilog (4 / s)) / (2 * s ^ 2)
        - Real.pi ^ 2 / (12 * s ^ 2) = -1 / s ^ 4)
    ∧ bernoulliReDilog (Real.pi * (1 - 1 / Real.sqrt 3)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    unfold bernoulliReDilog
    field_simp [hs]
    ring
  · intro s hs
    unfold bernoulliReDilog
    field_simp [hs]
    ring
  · unfold bernoulliReDilog
    have hsq3 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
    have hsqrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsqrt3_ne]
    nlinarith [hsq3]

/-- Theorem 2 (HS-III Proposition 2.2): Explicit worst-case overflow-safe forward-error factor
    `(2π + 1)/(π - 1)` on `s ≥ 1` and certified real bracket `(3.4008, 3.4009)`. -/
public theorem hs3_safe_forward_error_factor_bound_real :
    (∀ s : ℝ, 1 ≤ s →
      (-Real.pi / 2 + 1 / (2 * s) < 0)
      ∧ (Real.pi - 1) / 2 ≤ |-Real.pi / 2 + 1 / (2 * s)|
      ∧ (Real.pi / 2 + 1 / (2 * s) + 1 / (2 * s)) / |-Real.pi / 2 + 1 / (2 * s)| + 1
          ≤ (2 * Real.pi + 1) / (Real.pi - 1))
    ∧ ((34008 : ℝ) / 10000 < (2 * Real.pi + 1) / (Real.pi - 1)
      ∧ (2 * Real.pi + 1) / (Real.pi - 1) < (34009 : ℝ) / 10000) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_sub_pos : (0 : ℝ) < Real.pi - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have hs_pos : (0 : ℝ) < s := by linarith
    have hinv_le : 1 / (2 * s) ≤ (1 : ℝ) / 2 := by
      have : (2 : ℝ) ≤ 2 * s := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have hinv_pos : (0 : ℝ) < 1 / (2 * s) := by positivity
    have hdelta_neg : -Real.pi / 2 + 1 / (2 * s) < 0 := by linarith
    have habs : |-Real.pi / 2 + 1 / (2 * s)| = Real.pi / 2 - 1 / (2 * s) := by
      rw [abs_of_neg hdelta_neg]; ring
    have hlb : (Real.pi - 1) / 2 ≤ |-Real.pi / 2 + 1 / (2 * s)| := by
      rw [habs]; linarith
    have hnum_le : Real.pi / 2 + 1 / (2 * s) + 1 / (2 * s) ≤ (Real.pi + 2) / 2 := by linarith
    have hdiv_le :
        (Real.pi / 2 + 1 / (2 * s) + 1 / (2 * s)) / |-Real.pi / 2 + 1 / (2 * s)|
          ≤ ((Real.pi + 2) / 2) / ((Real.pi - 1) / 2) := by
      exact div_le_div₀ (by linarith) hnum_le (by linarith) hlb
    have hsimp : ((Real.pi + 2) / 2) / ((Real.pi - 1) / 2) + 1
        = (2 * Real.pi + 1) / (Real.pi - 1) := by
      field_simp [ne_of_gt hpi_sub_pos]
      ring
    refine ⟨hdelta_neg, hlb, by linarith⟩
  · rw [div_lt_div_iff₀ (by norm_num) hpi_sub_pos]
    linarith
  · rw [div_lt_div_iff₀ hpi_sub_pos (by norm_num)]
    linarith

/-- Theorem 3 (HS-III Theorem 3.1(2), OP1): Exact conformal `S²` modular collar
    Hilbert–Schmidt norm `∑_{ℓ=0}^∞ (2ℓ + 1) e^{-2η(ℓ + 1/2)} = cosh η / (2 sinh² η)`
    as a genuine `HasSum` over `ℝ` for every `η > 0`. -/
public theorem hs3_conformal_s2_collar_norm_hasSum_real (η : ℝ) (hη : 0 < η) :
    HasSum (fun ℓ : ℕ => ((2 * (ℓ : ℝ) + 1) * Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2))))
      (Real.cosh η / (2 * Real.sinh η ^ 2))
    ∧ 0 < Real.cosh η / (2 * Real.sinh η ^ 2) := by
  set r : ℝ := Real.exp (-2 * η) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm_lt1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (le_of_lt hr_pos)]
    exact hr_lt1
  have hgeom : HasSum (fun ℓ : ℕ => r ^ ℓ) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1
  have harith : HasSum (fun ℓ : ℕ => (ℓ : ℝ) * r ^ ℓ) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm_lt1
  have hcomb : HasSum (fun ℓ : ℕ => 2 * ((ℓ : ℝ) * r ^ ℓ) + r ^ ℓ)
      (2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹) :=
    (harith.mul_left 2).add hgeom
  have hscaled : HasSum (fun ℓ : ℕ => Real.exp (-η) * (2 * ((ℓ : ℝ) * r ^ ℓ) + r ^ ℓ))
      (Real.exp (-η) * (2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹)) :=
    hcomb.mul_left (Real.exp (-η))
  have hterm : (fun ℓ : ℕ => Real.exp (-η) * (2 * ((ℓ : ℝ) * r ^ ℓ) + r ^ ℓ))
      = (fun ℓ : ℕ => ((2 * (ℓ : ℝ) + 1) * Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2)))) := by
    funext ℓ
    have hexp : Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2)) = Real.exp (-η) * r ^ ℓ := by
      rw [hr_def, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have h1mr_ne : 1 - r ≠ 0 := ne_of_gt (by linarith)
  have hsinh_pos : 0 < Real.sinh η := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-η) < Real.exp η := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsinh_ne : Real.sinh η ≠ 0 := ne_of_gt hsinh_pos
  have hval : Real.exp (-η) * (2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹)
      = Real.cosh η / (2 * Real.sinh η ^ 2) := by
    rw [Real.cosh_eq, Real.sinh_eq, hr_def]
    have hexp_pos : Real.exp η ≠ 0 := ne_of_gt (Real.exp_pos η)
    have hinv_e : Real.exp (-η) = (Real.exp η)⁻¹ := Real.exp_neg η
    have hinv_2e : Real.exp (-2 * η) = ((Real.exp η) ^ 2)⁻¹ := by
      have : -2 * η = -(2 * η) := by ring
      rw [this, Real.exp_neg, show (2 : ℝ) * η = (2 : ℕ) * η by norm_num, Real.exp_nat_mul]
    rw [hinv_e, hinv_2e]
    have hsub_ne : (Real.exp η) ^ 2 - 1 ≠ 0 := by
      have hgt1 : 1 < Real.exp η := Real.one_lt_exp_iff.mpr hη
      nlinarith
    have hsub_ne2 : Real.exp η - (Real.exp η)⁻¹ ≠ 0 := by
      rw [← hinv_e]
      have : (Real.exp η - Real.exp (-η)) / 2 = Real.sinh η := (Real.sinh_eq η).symm
      intro h0
      rw [h0, zero_div] at this
      exact hsinh_ne this.symm
    field_simp [hexp_pos, hsub_ne, hsub_ne2]
    ring
  rw [hterm, hval] at hscaled
  exact ⟨hscaled, div_pos (Real.cosh_pos η) (by positivity)⟩

/-- Helper linear recurrence step for silver-ratio Pell Binet formula. -/
private lemma pell_binet_step (k : ℕ) :
    ((pellQ k : ℝ) - Real.sqrt 2 * (pellP k : ℝ) = (1 - Real.sqrt 2) ^ k)
    ∧ ((pellQ (k + 1) : ℝ) - Real.sqrt 2 * (pellP (k + 1) : ℝ) = (1 - Real.sqrt 2) ^ (k + 1)) := by
  induction k with
  | zero =>
      simp [pellP, pellQ]
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hp : (pellP (m + 2) : ℝ) = 2 * (pellP (m + 1) : ℝ) + (pellP m : ℝ) := by
        simp [pellP]
      have hq : (pellQ (m + 2) : ℝ) = 2 * (pellQ (m + 1) : ℝ) + (pellQ m : ℝ) := by
        simp [pellQ]
      have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hchar : (1 - Real.sqrt 2) ^ 2 = 2 * (1 - Real.sqrt 2) + 1 := by
        nlinarith [hsq2]
      calc
        (pellQ (m + 2) : ℝ) - Real.sqrt 2 * (pellP (m + 2) : ℝ)
            = 2 * ((pellQ (m + 1) : ℝ) - Real.sqrt 2 * (pellP (m + 1) : ℝ))
              + ((pellQ m : ℝ) - Real.sqrt 2 * (pellP m : ℝ)) := by
                rw [hp, hq]; ring
        _ = 2 * (1 - Real.sqrt 2) ^ (m + 1) + (1 - Real.sqrt 2) ^ m := by
              rw [ih.2, ih.1]
        _ = (1 - Real.sqrt 2) ^ m * (2 * (1 - Real.sqrt 2) + 1) := by ring
        _ = (1 - Real.sqrt 2) ^ m * (1 - Real.sqrt 2) ^ 2 := by rw [← hchar]
        _ = (1 - Real.sqrt 2) ^ (m + 2) := by ring

/-- Theorem 4 (HS-III Theorem 3.2(2)): Closed-form silver-ratio Pell Binet Diophantine
    residual `q_k/√2 - p_k = (-1)^k / (√2 (1 + √2)^k)` and exact magnitude over `ℝ`. -/
public theorem hs3_silver_ratio_pell_binet_contraction_real (k : ℕ) :
    ((pellQ k : ℝ) / Real.sqrt 2 - (pellP k : ℝ)
      = (-1 : ℝ) ^ k / (Real.sqrt 2 * (1 + Real.sqrt 2) ^ k))
    ∧ |(pellQ k : ℝ) / Real.sqrt 2 - (pellP k : ℝ)|
      = 1 / (Real.sqrt 2 * (1 + Real.sqrt 2) ^ k) := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt2_pos
  have h1p_pos : (0 : ℝ) < 1 + Real.sqrt 2 := by positivity
  have h1p_ne : 1 + Real.sqrt 2 ≠ 0 := ne_of_gt h1p_pos
  have hconj : (1 - Real.sqrt 2) * (1 + Real.sqrt 2) = -1 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [hsq2]
  have hpow : (1 - Real.sqrt 2) ^ k = (-1 : ℝ) ^ k / (1 + Real.sqrt 2) ^ k := by
    rw [eq_div_iff (pow_ne_zero k h1p_ne), ← mul_pow, hconj]
  have hbinet := (pell_binet_step k).1
  have hmain : (pellQ k : ℝ) / Real.sqrt 2 - (pellP k : ℝ)
      = (-1 : ℝ) ^ k / (Real.sqrt 2 * (1 + Real.sqrt 2) ^ k) := by
    have hdiv : ((pellQ k : ℝ) - Real.sqrt 2 * (pellP k : ℝ)) / Real.sqrt 2
        = (pellQ k : ℝ) / Real.sqrt 2 - (pellP k : ℝ) := by
      field_simp [hsqrt2_ne]
    rw [← hdiv, hbinet, hpow]
    field_simp [hsqrt2_ne, pow_ne_zero k h1p_ne]
  refine ⟨hmain, ?_⟩
  rw [hmain, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (mul_pos hsqrt2_pos (pow_pos h1p_pos k))]

/-- Theorem 5 (HS-III Theorem 4.1(3)): Integer-multiplicity Hagedorn critical-trace
    surjectivity onto `(0, ∞)` — strictly positive strictly increasing levels `E_k(Z_*)`
    and exact `HasSum` `∑_{k=0}^∞ b^{k+1} e^{-β_H E_k(Z_*)} = Z_*` over `ℝ`. -/
public theorem hs3_hagedorn_telescoping_surjectivity_hasSum_real
    (Zstar βH : ℝ) (hZ : 0 < Zstar) (hβ : 0 < βH) :
    (∀ k : ℕ, 0 < hagedornEnergy Zstar βH k)
    ∧ (∀ k : ℕ, hagedornEnergy Zstar βH k < hagedornEnergy Zstar βH (k + 1))
    ∧ HasSum (fun k : ℕ => ((hagedornBase Zstar : ℝ) ^ (k + 1))
        * Real.exp (-βH * hagedornEnergy Zstar βH k)) Zstar := by
  have hb_ge2 : (2 : ℝ) ≤ (hagedornBase Zstar : ℝ) := by
    exact_mod_cast le_max_left 2 (Nat.floor (Zstar / 2) + 1)
  have hb_gt_half : Zstar / 2 < (hagedornBase Zstar : ℝ) := by
    have hfl : Zstar / 2 < (Nat.floor (Zstar / 2) : ℝ) + 1 := Nat.lt_floor_add_one (Zstar / 2)
    have hle : (Nat.floor (Zstar / 2) + 1 : ℕ) ≤ hagedornBase Zstar :=
      le_max_right 2 (Nat.floor (Zstar / 2) + 1)
    have hleR : ((Nat.floor (Zstar / 2) : ℝ) + 1) ≤ (hagedornBase Zstar : ℝ) := by
      exact_mod_cast hle
    linarith
  have hb_pos : (0 : ℝ) < (hagedornBase Zstar : ℝ) := by linarith
  have harg_gt1 : ∀ k : ℕ,
      1 < ((hagedornBase Zstar : ℝ) ^ (k + 1)) * (((k + 1 : ℝ) * (k + 2 : ℝ)) / Zstar) := by
    intro k
    have hpow_ge : (hagedornBase Zstar : ℝ) ≤ (hagedornBase Zstar : ℝ) ^ (k + 1) := by
      have hge1 : (1 : ℝ) ≤ (hagedornBase Zstar : ℝ) := by linarith
      calc (hagedornBase Zstar : ℝ) = (hagedornBase Zstar : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (hagedornBase Zstar : ℝ) ^ (k + 1) := pow_le_pow_right₀ hge1 (Nat.succ_le_succ (Nat.zero_le k))
    have hkk_ge2 : (2 : ℝ) ≤ (k + 1 : ℝ) * (k + 2 : ℝ) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hprod : Zstar < ((hagedornBase Zstar : ℝ) ^ (k + 1)) * ((k + 1 : ℝ) * (k + 2 : ℝ)) := by
      have h1 : Zstar < (hagedornBase Zstar : ℝ) * 2 := by linarith
      have h2 : (hagedornBase Zstar : ℝ) * 2 ≤ ((hagedornBase Zstar : ℝ) ^ (k + 1)) * ((k + 1 : ℝ) * (k + 2 : ℝ)) :=
        mul_le_mul hpow_ge hkk_ge2 (by norm_num) (pow_nonneg (le_of_lt hb_pos) _)
      linarith
    rw [← mul_div_assoc, one_lt_div hZ]
    exact hprod
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold hagedornEnergy
    exact div_pos (Real.log_pos (harg_gt1 k)) hβ
  · intro k
    unfold hagedornEnergy
    apply div_lt_div_of_pos_right _ hβ
    apply Real.log_lt_log (by linarith [harg_gt1 k])
    have hpow_lt : (hagedornBase Zstar : ℝ) ^ (k + 1) < (hagedornBase Zstar : ℝ) ^ (k + 2) := by
      rw [pow_succ _ (k + 1)]
      have h1 : (0 : ℝ) < (hagedornBase Zstar : ℝ) ^ (k + 1) := pow_pos hb_pos _
      nlinarith
    have hkk_le : ((k + 1 : ℝ) * (k + 2 : ℝ)) / Zstar
        ≤ (((k + 1 : ℕ) + 1 : ℝ) * ((k + 1 : ℕ) + 2 : ℝ)) / Zstar := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hZ)
      push_cast
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hkk_pos : (0 : ℝ) < ((k + 1 : ℝ) * (k + 2 : ℝ)) / Zstar := by positivity
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hpow_lt hkk_pos)
      (mul_le_mul_of_nonneg_left hkk_le (pow_nonneg (le_of_lt hb_pos) _))
  · have hterm : (fun k : ℕ => ((hagedornBase Zstar : ℝ) ^ (k + 1))
        * Real.exp (-βH * hagedornEnergy Zstar βH k))
        = (fun k : ℕ => Zstar * (1 / ((k + 1 : ℝ) * (k + 2 : ℝ)))) := by
      funext k
      unfold hagedornEnergy
      have hcancel : -βH * (Real.log (((hagedornBase Zstar : ℝ) ^ (k + 1))
          * (((k + 1 : ℝ) * (k + 2 : ℝ)) / Zstar)) / βH)
          = -Real.log (((hagedornBase Zstar : ℝ) ^ (k + 1))
          * (((k + 1 : ℝ) * (k + 2 : ℝ)) / Zstar)) := by
        field_simp [ne_of_gt hβ]
      rw [hcancel, Real.exp_neg, Real.exp_log (by linarith [harg_gt1 k])]
      have hpow_ne : (hagedornBase Zstar : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hb_pos)
      have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2_ne : (k + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpow_ne, hk1_ne, hk2_ne, ne_of_gt hZ]
    rw [hterm]
    have htel : HasSum (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ))) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
      have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℝ) * (k + 2 : ℝ))
          = 1 - 1 / ((n : ℝ) + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
            have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
            field_simp [hm1, hm2]
            ring
      simp_rw [hpart]
      have hlim : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds.sub hlim)
    simpa using htel.mul_left Zstar

end

end MorpheusHS3
