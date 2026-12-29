-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.SubgraphSwitching
public import MorpheusSGI21.API.SwitchingIBP
public import MorpheusSGI21.API.HighMomentLoop
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Configuration-Model Bounds, Switching-Forest Power Counting, & `𝒢_{8,3}` Witnesses (`OF-1B` Part B)

First-principles Mathlib4 `v4.36.0` foundation (`MorpheusSGI21.API.SwitchingForest`) complementing
`MorpheusSGI21.API.SubgraphSwitching` for Paper `#21` Open Problem 3 (`OF-1B`):

1. **Configuration-Model Double-Factorial & Bollobás–McKay Cycle Bounds:**
   - Exact odd double-factorial pairing identity `(2 m - 1)!! · 2^m · m! = (2 m)!`.
   - Symbolic `n`-dependent `k`-edge matching factor bound and Bollobás–McKay `L`-cycle
     expectation envelope `(2 (d - 1))^L / (2 L)`, plus exact simple-graph conditioning transfer.
2. **Switching-Forest 8-Entry Born Power Counting & Discrete-Leibniz Sub-Gaussian Closure:**
   - Exact `ℓ¹` support bound `∑_{a,b} ‖(Δ_q)_{ab}‖ ≤ 8` and order-`m` Born entrywise bound
     `‖((R Δ_q^{(d)})^m R)_{ij}‖ ≤ (8 M_R / √(d - 1))^m M_R`.
   - Exact binomial discrete-Leibniz power identity for `switchDeriv q (F ^ k)` and direct
     bridge (`binomial_switching_forest_subgaussian_closure`) into
     `HighMomentLoop.subgaussian_recursive_moment_closure_regular_lintegral`.
3. **Non-Vacuous Concrete `𝒢_{8,3}` Ensemble Witnesses:**
   - Three pairwise non-isomorphic `3`-regular `8`-vertex graphs (`Q_3`, Möbius ladder `M_8`,
     `K_4 ⊔ K_4`) plus an explicit admissible McKay switch on `Q_3` creating triangles
     (`4 ≤ |𝒢_{8,3}|`).
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal BigOperators

section ConfigurationModelBounds

/-- Odd double factorial `oddDoubleFactorial m = (2 m - 1)!!` (number of perfect matchings of
    `2 m` half-edges in the Bollobás–McKay configuration model `CM_{n,d}`). -/
public def oddDoubleFactorial : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFactorial m

/-- **Exact Configuration-Model Pairing Identity:** `(2 m - 1)!! · 2^m · m! = (2 m)!`. -/
public theorem oddDoubleFactorial_mul_two_pow_mul_factorial (m : ℕ) :
    oddDoubleFactorial m * 2 ^ m * m.factorial = (2 * m).factorial := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [oddDoubleFactorial, h2, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    calc
      (2 * m + 1) * oddDoubleFactorial m * (2 ^ m * 2) * ((m + 1) * m.factorial)
          = (2 * m + 1 + 1) * ((2 * m + 1) * (oddDoubleFactorial m * 2 ^ m * m.factorial)) := by ring
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) := by rw [ih]

/-- **Symbolic `n`-Dependent Configuration-Model `k`-Edge Matching Probability Bound:**
    Whenever `4 k ≤ n d` (`n, d ≥ 1`),
    `∏_{j=0}^{k-1} (n d - 1 - 2 j)⁻¹ ≤ (2 / (n d))^k`. -/
public theorem config_model_k_edge_prob_bound {n d k : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hnd : 4 * k ≤ n * d) :
    (∏ j ∈ Finset.range k, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹) ≤
      (2 / ((n : ℝ) * (d : ℝ))) ^ k := by
  have hnd_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.range k,
      (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹ ≤ 2 / ((n : ℝ) * (d : ℝ)) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hge_nat : n * d ≤ 2 * (n * d - 1 - 2 * j) := by omega
    have hpos_nat : 0 < n * d - 1 - 2 * j := by omega
    have hge_r : (n : ℝ) * (d : ℝ) ≤ 2 * ((n * d - 1 - 2 * j : ℕ) : ℝ) := by exact_mod_cast hge_nat
    have hpos_r : (0 : ℝ) < ((n * d - 1 - 2 * j : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_nat
    rw [inv_eq_one_div, div_le_div_iff₀ hpos_r hnd_pos]
    linarith
  have hprod_le : ∀ m : ℕ, (∀ j ∈ Finset.range m, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹ ≤ 2 / ((n : ℝ) * (d : ℝ))) →
      (∏ j ∈ Finset.range m, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹) ≤ (2 / ((n : ℝ) * (d : ℝ))) ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, pow_succ]
      have h1 := ih (fun j hj => hm j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
      have h2 := hm m (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hnn1 : 0 ≤ ∏ j ∈ Finset.range m, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹ :=
        Finset.prod_nonneg fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _)
      exact mul_le_mul h1 h2 (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)
  exact hprod_le k hterm

/-- **Bollobás–McKay Configuration-Model `L`-Cycle Expectation Envelope:**
    For EVERY `n, d, L` (`n ≥ 1, d ≥ 2, L ≥ 3, 4 L ≤ n d`):
    `𝔼_{CM_{n,d}}[C_L] = (2 L)⁻¹ (n)_L (d (d - 1))^L ∏_{j<L} (n d - 1 - 2 j)⁻¹ ≤ (2 (d - 1))^L / (2 L)`. -/
public theorem bollobas_mckay_cycle_expect_bound {n d L : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hL : 3 ≤ L) (hnd : 4 * L ≤ n * d) :
    (2 * (L : ℝ))⁻¹ * (Nat.descFactorial n L : ℝ) * ((d * (d - 1) : ℕ) : ℝ) ^ L *
        (∏ j ∈ Finset.range L, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹) ≤
      (2 * ((d - 1 : ℕ) : ℝ)) ^ L / (2 * (L : ℝ)) := by
  have hd1 : 1 ≤ d := by omega
  have hcm := config_model_k_edge_prob_bound hn hd1 hnd
  have hdesc : (Nat.descFactorial n L : ℝ) ≤ (n : ℝ) ^ L := by
    exact_mod_cast Nat.descFactorial_le_pow n L
  have h2L_pos : (0 : ℝ) < 2 * (L : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd1).ne'
  have hprod_nn : 0 ≤ (2 * (L : ℝ))⁻¹ * (Nat.descFactorial n L : ℝ) * ((d * (d - 1) : ℕ) : ℝ) ^ L := by
    positivity
  have hstep2 :
      (2 * (L : ℝ))⁻¹ * (Nat.descFactorial n L : ℝ) * ((d * (d - 1) : ℕ) : ℝ) ^ L *
          (2 / ((n : ℝ) * (d : ℝ))) ^ L ≤
        (2 * (L : ℝ))⁻¹ * (n : ℝ) ^ L * ((d * (d - 1) : ℕ) : ℝ) ^ L *
          (2 / ((n : ℝ) * (d : ℝ))) ^ L := by
    have h1 : (2 * (L : ℝ))⁻¹ * (Nat.descFactorial n L : ℝ) ≤ (2 * (L : ℝ))⁻¹ * (n : ℝ) ^ L :=
      mul_le_mul_of_nonneg_left hdesc (inv_nonneg.mpr h2L_pos.le)
    have h2 : (2 * (L : ℝ))⁻¹ * (Nat.descFactorial n L : ℝ) * ((d * (d - 1) : ℕ) : ℝ) ^ L ≤
        (2 * (L : ℝ))⁻¹ * (n : ℝ) ^ L * ((d * (d - 1) : ℕ) : ℝ) ^ L :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg (d * (d - 1))) L)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hstep3 :
      (2 * (L : ℝ))⁻¹ * (n : ℝ) ^ L * ((d * (d - 1) : ℕ) : ℝ) ^ L *
          (2 / ((n : ℝ) * (d : ℝ))) ^ L =
        (2 * ((d - 1 : ℕ) : ℝ)) ^ L / (2 * (L : ℝ)) := by
    have hnp : (n : ℝ) ^ L ≠ 0 := pow_ne_zero L hn_ne
    have hdp : (d : ℝ) ^ L ≠ 0 := pow_ne_zero L hd_ne
    rw [Nat.cast_mul, mul_pow, div_pow, mul_pow, mul_pow]
    field_simp
  exact (mul_le_mul_of_nonneg_left hcm hprod_nn).trans (hstep2.trans (le_of_eq hstep3))

/-- **Configuration-Model-to-Simple-Graph Conditioning Transfer:**
    For ANY measure `μ` and events `A, S`, `μ (A ∩ S) / μ S ≤ μ A / μ S`. -/
public theorem cond_simple_prob_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A S : Set Ω) :
    μ (A ∩ S) / μ S ≤ μ A / μ S :=
  ENNReal.div_le_div_right (measure_mono Set.inter_subset_left) (μ S)

end ConfigurationModelBounds

section SwitchingForestCombinatorics

/-- Exact `ℓ¹` norm bound `∑_{a,b} ‖(switchPerturbation q)_{ab}‖ ≤ 8` for every quadruple `q`
    (reflecting the rank-`≤ 4`, 8-nonzero-entry structure of a McKay 2-edge switching). -/
public theorem switchPerturbation_l1_norm_le_eight {n : ℕ} (q : SwitchQuad n) :
    ∑ a : Fin n, ∑ b : Fin n, ‖switchPerturbation q a b‖ ≤ 8 := by
  classical
  set supp : Finset (Fin n × Fin n) :=
    {(q.u₁, q.u₂), (q.u₂, q.u₁), (q.v₁, q.v₂), (q.v₂, q.v₁),
     (q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)}
  have hzero : ∀ a b : Fin n, (a, b) ∉ supp → switchPerturbation q a b = 0 := by
    intro a b hnot
    simp only [switchPerturbation, Matrix.of_apply, isPair]
    have hno1 : ¬ (((a = q.u₁ ∧ b = q.u₂) ∨ (a = q.u₂ ∧ b = q.u₁)) ∨
        ((a = q.v₁ ∧ b = q.v₂) ∨ (a = q.v₂ ∧ b = q.v₁))) := by
      rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
        exact hnot (by simp [supp])
    have hno2 : ¬ (((a = q.u₁ ∧ b = q.v₁) ∨ (a = q.v₁ ∧ b = q.u₁)) ∨
        ((a = q.u₂ ∧ b = q.v₂) ∨ (a = q.v₂ ∧ b = q.u₂))) := by
      rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
        exact hnot (by simp [supp])
    simp [hno1, hno2]
  have hnorm_le_one : ∀ a b : Fin n, ‖switchPerturbation q a b‖ ≤ 1 := by
    intro a b
    simp only [switchPerturbation, Matrix.of_apply]
    split_ifs <;> simp
  have hsum_eq :
      ∑ a : Fin n, ∑ b : Fin n, ‖switchPerturbation q a b‖ =
        ∑ p ∈ supp, ‖switchPerturbation q p.1 p.2‖ := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_subset (Finset.subset_univ supp) fun p _ hp => ?_
    rw [hzero p.1 p.2 hp, norm_zero]
  rw [hsum_eq]
  have hsupp_card : supp.card ≤ 8 := by
    calc
      supp.card ≤ ({(q.u₂, q.u₁), (q.v₁, q.v₂), (q.v₂, q.v₁),
          (q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ ({(q.v₁, q.v₂), (q.v₂, q.v₁), (q.u₁, q.v₁), (q.v₁, q.u₁),
          (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _).card + 2 := by
        linarith [Finset.card_insert_le (q.u₂, q.u₁)
          ({(q.v₁, q.v₂), (q.v₂, q.v₁), (q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _)]
      _ ≤ ({(q.v₂, q.v₁), (q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _).card + 3 := by
        linarith [Finset.card_insert_le (q.v₁, q.v₂)
          ({(q.v₂, q.v₁), (q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _)]
      _ ≤ ({(q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _).card + 4 := by
        linarith [Finset.card_insert_le (q.v₂, q.v₁)
          ({(q.u₁, q.v₁), (q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _)]
      _ ≤ ({(q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _).card + 5 := by
        linarith [Finset.card_insert_le (q.u₁, q.v₁)
          ({(q.v₁, q.u₁), (q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _)]
      _ ≤ ({(q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _).card + 6 := by
        linarith [Finset.card_insert_le (q.v₁, q.u₁) ({(q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset _)]
      _ ≤ 8 := by
        have h2 : ({(q.u₂, q.v₂), (q.v₂, q.u₂)} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
        omega
  calc
    ∑ p ∈ supp, ‖switchPerturbation q p.1 p.2‖ ≤ ∑ _p ∈ supp, (1 : ℝ) :=
      Finset.sum_le_sum fun p _ => hnorm_le_one p.1 p.2
    _ = (supp.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 8 := by exact_mod_cast hsupp_card

/-- Scaled McKay switching perturbation `Δ_q^{(d)} = (√(d - 1))⁻¹ • Δ_q`. -/
public noncomputable def scaledSwitchPerturbation {n : ℕ} (d : ℕ) (q : SwitchQuad n) :
    Matrix (Fin n) (Fin n) ℂ :=
  (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) • switchPerturbation q

/-- **Switching-Forest Order-`m` Born Power-Counting Entrywise Bound:**
    For EVERY `d ≥ 2`, EVERY quadruple `q`, EVERY matrix `R` with entrywise bound `‖R a b‖ ≤ M_R`,
    and EVERY Born expansion order `m : ℕ`:
    `‖((R * Δ_q^{(d)})^m * R)_{ij}‖ ≤ (8 * M_R / √(d - 1))^m * M_R`. -/
public theorem born_switching_forest_entry_bound {n d : ℕ} (hd : 2 ≤ d) (q : SwitchQuad n)
    (R : Matrix (Fin n) (Fin n) ℂ) (M_R : ℝ) (hM : 0 ≤ M_R)
    (hR : ∀ a b : Fin n, ‖R a b‖ ≤ M_R) (m : ℕ) :
    ∀ i j : Fin n,
      ‖((R * scaledSwitchPerturbation d q) ^ m * R) i j‖ ≤
        (8 * M_R / Real.sqrt ((d : ℝ) - 1)) ^ m * M_R := by
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) - 1) := by
    apply Real.sqrt_pos.mpr
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hΔ_l1 : ∑ a : Fin n, ∑ b : Fin n, ‖scaledSwitchPerturbation d q a b‖ ≤
      8 / Real.sqrt ((d : ℝ) - 1) := by
    have hpt : ∀ a b : Fin n,
        ‖scaledSwitchPerturbation d q a b‖ =
          (Real.sqrt ((d : ℝ) - 1))⁻¹ * ‖switchPerturbation q a b‖ := by
      intro a b
      simp only [scaledSwitchPerturbation, Matrix.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    simp_rw [hpt, ← Finset.mul_sum]
    rw [div_eq_mul_inv, mul_comm 8]
    exact mul_le_mul_of_nonneg_left (switchPerturbation_l1_norm_le_eight q)
      (inv_nonneg.mpr hsqrt_pos.le)
  induction m with
  | zero =>
    intro i j
    simpa using hR i j
  | succ m ih =>
    intro i j
    set A : Matrix (Fin n) (Fin n) ℂ := (R * scaledSwitchPerturbation d q) ^ m * R
    have hmul :
        ((R * scaledSwitchPerturbation d q) ^ (m + 1) * R) i j =
          ∑ a : Fin n, ∑ b : Fin n, R i a * scaledSwitchPerturbation d q a b * A b j := by
      have hpow : (R * scaledSwitchPerturbation d q) ^ (m + 1) * R =
          R * (scaledSwitchPerturbation d q * A) := by
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_assoc]
      rw [hpow]
      simp only [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hmul]
    set B_m : ℝ := (8 * M_R / Real.sqrt ((d : ℝ) - 1)) ^ m * M_R
    have hBm_nn : 0 ≤ B_m := by positivity
    calc
      ‖∑ a : Fin n, ∑ b : Fin n, R i a * scaledSwitchPerturbation d q a b * A b j‖
          ≤ ∑ a : Fin n, ‖∑ b : Fin n, R i a * scaledSwitchPerturbation d q a b * A b j‖ :=
            norm_sum_le _ _
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖R i a * scaledSwitchPerturbation d q a b * A b j‖ :=
            Finset.sum_le_sum fun a _ => norm_sum_le _ _
      _ ≤ ∑ a : Fin n, ∑ b : Fin n, M_R * ‖scaledSwitchPerturbation d q a b‖ * B_m := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul, norm_mul]
            have h1 : ‖R i a‖ * ‖scaledSwitchPerturbation d q a b‖ ≤
                M_R * ‖scaledSwitchPerturbation d q a b‖ :=
              mul_le_mul_of_nonneg_right (hR i a) (norm_nonneg _)
            exact mul_le_mul h1 (ih b j) (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
      _ = M_R * B_m * (∑ a : Fin n, ∑ b : Fin n, ‖scaledSwitchPerturbation d q a b‖) := by
            have hfactor : ∀ a : Fin n,
                ∑ b : Fin n, M_R * ‖scaledSwitchPerturbation d q a b‖ * B_m =
                  M_R * B_m * ∑ b : Fin n, ‖scaledSwitchPerturbation d q a b‖ := by
              intro a
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
            simp_rw [hfactor, ← Finset.mul_sum]
      _ ≤ M_R * B_m * (8 / Real.sqrt ((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hΔ_l1 (mul_nonneg hM hBm_nn)
      _ = (8 * M_R / Real.sqrt ((d : ℝ) - 1)) ^ (m + 1) * M_R := by
            simp only [B_m, pow_succ]
            ring

/-- **Exact Binomial Discrete-Leibniz Power Expansion for `switchDeriv`:**
    `∂_q(F^k)(G) = ∑_{r=1}^k C(k, r) F(G)^{k-r} (∂_q F(G))^r`. -/
public theorem switchDeriv_pow_eq_binomial_sum {n d : ℕ} (q : SwitchQuad n)
    (F : RegularGraph n d → ℂ) (G : RegularGraph n d) (k : ℕ) :
    switchDeriv q (fun H => F H ^ k) G =
      ∑ r ∈ Finset.Icc 1 k, (Nat.choose k r : ℂ) * F G ^ (k - r) * switchDeriv q F G ^ r := by
  have hshift : F (mckaySwitch G q) = switchDeriv q F G + F G := by
    simp [switchDeriv]
  rw [switchDeriv, hshift, add_pow]
  cases k with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : switchDeriv q F G ^ 0 * F G ^ (m + 1 - 0) * (Nat.choose (m + 1) 0 : ℂ) = F G ^ (m + 1) := by
      simp
    rw [h0, add_sub_cancel_right]
    refine Finset.sum_nbij' (fun j => j + 1) (fun r => r - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r hr
      rw [Finset.mem_Icc] at hr
      exact Finset.mem_range.mpr (by omega)
    · intro j _; omega
    · intro r hr; rw [Finset.mem_Icc] at hr; omega
    · intro j _
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub]
      ring

private lemma choose_le_pow_nat (m r : ℕ) : Nat.choose m r ≤ m ^ r := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow m r)

/-- **Switching-Forest Binomial-to-Sub-Gaussian `L^{2p}` Closure Bridge (`OF-1B`):**
    Discharges `C_r ≤ (2 p C_sw)^r` from binomial switching-forest multiplicities
    `C_r ≤ C(2 p, r) C_sw^r` and connects directly into
    `HighMomentLoop.subgaussian_recursive_moment_closure_regular_lintegral`. -/
public theorem binomial_switching_forest_subgaussian_closure
    (n d p : ℕ) [Nonempty (RegularGraph n d)] (hp : 1 ≤ p)
    (E : RegularGraph n d → ℂ) (Ω_good : Set (RegularGraph n d))
    (C_sw Ψ : ℝ) (hCsw : 0 ≤ C_sw) (hΨ : 0 ≤ Ψ)
    (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hbin : ∀ r ∈ Finset.Icc 1 (2 * p), C r ≤ (Nat.choose (2 * p) r : ℝ) * C_sw ^ r)
    (hrec :
      open Classical in
      let X : RegularGraph n d → ℝ := fun G => if G ∈ Ω_good then ‖E G‖ else 0
      uniformRegularExpectReal (fun G => X G ^ (2 * p)) ≤
        ∑ r ∈ Finset.Icc 1 (2 * p),
          C r * Ψ ^ r * uniformRegularExpectReal (fun G => X G ^ (2 * p - r))) :
    open Classical in
    ∫⁻ G, ENNReal.ofReal ((if G ∈ Ω_good then ‖E G‖ else 0) ^ (2 * p))
        ∂(uniformRegularMeasure n d) ≤
      ENNReal.ofReal ((6 * (p : ℝ) * C_sw * Ψ) ^ (2 * p)) := by
  have hB : 0 ≤ 2 * (p : ℝ) * C_sw := by positivity
  have hCB : ∀ r ∈ Finset.Icc 1 (2 * p), C r ≤ (2 * (p : ℝ) * C_sw) ^ r := by
    intro r hr
    have hch : (Nat.choose (2 * p) r : ℝ) ≤ (2 * (p : ℝ)) ^ r := by
      have hnat : Nat.choose (2 * p) r ≤ (2 * p) ^ r := choose_le_pow_nat (2 * p) r
      exact_mod_cast hnat
    calc
      C r ≤ (Nat.choose (2 * p) r : ℝ) * C_sw ^ r := hbin r hr
      _ ≤ (2 * (p : ℝ)) ^ r * C_sw ^ r := mul_le_mul_of_nonneg_right hch (pow_nonneg hCsw r)
      _ = (2 * (p : ℝ) * C_sw) ^ r := (mul_pow _ _ _).symm
  have hmain := subgaussian_recursive_moment_closure_regular_lintegral n d p hp E Ω_good
    (2 * (p : ℝ) * C_sw) Ψ hB hΨ C hC hCB hrec
  have h6 : 3 * (2 * (p : ℝ) * C_sw) * Ψ = 6 * (p : ℝ) * C_sw * Ψ := by ring
  rwa [h6] at hmain

end SwitchingForestCombinatorics

section G83ConcreteWitnesses

/-- 3-Cube `Q_3 ∈ 𝒢_{8,3}` (bipartite, triangle-free, `6` four-cycles, `|Aut| = 48`). -/
public def q3Graph : SimpleGraph (Fin 8) where
  Adj i j := (i.1 ^^^ j.1 = 1) ∨ (i.1 ^^^ j.1 = 2) ∨ (i.1 ^^^ j.1 = 4)
  symm := ⟨by intro i j h; rwa [Nat.xor_comm]⟩
  loopless := ⟨by intro i h; simp [Nat.xor_self] at h⟩

public lemma q3Graph_adj (i j : Fin 8) :
    q3Graph.Adj i j ↔ (i.1 ^^^ j.1 = 1) ∨ (i.1 ^^^ j.1 = 2) ∨ (i.1 ^^^ j.1 = 4) := Iff.rfl

public noncomputable def q3Regular : RegularGraph 8 3 :=
  ⟨q3Graph, by
    classical
    intro v
    have hset : (q3Graph.neighborSet v).toFinset =
        Finset.univ.filter fun w : Fin 8 =>
          (v.1 ^^^ w.1 = 1) ∨ (v.1 ^^^ w.1 = 2) ∨ (v.1 ^^^ w.1 = 4) := by
      ext w; simp [q3Graph_adj]
    rw [Set.ncard_eq_toFinset_card', hset]
    fin_cases v <;> decide⟩

/-- Möbius ladder `M_8 ∈ 𝒢_{8,3}` (non-bipartite, triangle-free, `4` four-cycles, `8` five-cycles). -/
public def m8Graph : SimpleGraph (Fin 8) where
  Adj i j :=
    ((i.1 + 1) % 8 = j.1) ∨ ((j.1 + 1) % 8 = i.1) ∨ ((i.1 + 4) % 8 = j.1)
  symm := ⟨by
    intro i j h
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · right; right; omega⟩
  loopless := ⟨by intro i h; rcases h with h | h | h <;> omega⟩

public lemma m8Graph_adj (i j : Fin 8) :
    m8Graph.Adj i j ↔
      ((i.1 + 1) % 8 = j.1) ∨ ((j.1 + 1) % 8 = i.1) ∨ ((i.1 + 4) % 8 = j.1) := Iff.rfl

public noncomputable def m8Regular : RegularGraph 8 3 :=
  ⟨m8Graph, by
    classical
    intro v
    have hset : (m8Graph.neighborSet v).toFinset =
        Finset.univ.filter fun w : Fin 8 =>
          ((v.1 + 1) % 8 = w.1) ∨ ((w.1 + 1) % 8 = v.1) ∨ ((v.1 + 4) % 8 = w.1) := by
      ext w; simp [m8Graph_adj]
    rw [Set.ncard_eq_toFinset_card', hset]
    fin_cases v <;> decide⟩

/-- Disconnected `K_4 ⊔ K_4 ∈ 𝒢_{8,3}` (`8` triangles, `|Aut| = 1152`). -/
public def k4DisjointGraph : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ i.1 / 4 = j.1 / 4
  symm := ⟨fun _ _ ⟨hne, hdiv⟩ => ⟨hne.symm, hdiv.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

public lemma k4DisjointGraph_adj (i j : Fin 8) :
    k4DisjointGraph.Adj i j ↔ i ≠ j ∧ i.1 / 4 = j.1 / 4 := Iff.rfl

public noncomputable def k4DisjointRegular : RegularGraph 8 3 :=
  ⟨k4DisjointGraph, by
    classical
    intro v
    have hset : (k4DisjointGraph.neighborSet v).toFinset =
        Finset.univ.filter fun w : Fin 8 => v ≠ w ∧ v.1 / 4 = w.1 / 4 := by
      ext w; simp [k4DisjointGraph_adj]
    rw [Set.ncard_eq_toFinset_card', hset]
    fin_cases v <;> decide⟩

/-- Explicit McKay 2-edge switching `(0, 1, 6, 2)` on `Q_3` creating triangles `{1,2,3}` and `{0,4,6}`. -/
public def q3SwitchQuad : SwitchQuad 8 := ⟨0, 1, 6, 2⟩

/-- **Non-Vacuous Concrete `𝒢_{8,3}` Witnesses & Triangle-Creating McKay Switch:**
    (1) `Q_3` and `M_8` are triangle-free while `K_4 ⊔ K_4` contains triangle `{0, 1, 2}`;
    (2) `q = (0, 1, 6, 2)` is switch-admissible in `Q_3` and creates triangle `{1, 2, 3}`
        while switching back restores `Q_3`;
    (3) `4 ≤ |𝒢_{8,3}|` (exact census in Rust/C++20: `|𝒢_{8,3}| = 19,355` across `6` classes). -/
public theorem g83_concrete_witnesses :
    (∀ a b c : Fin 8, ¬ (q3Graph.Adj a b ∧ q3Graph.Adj b c ∧ q3Graph.Adj c a))
      ∧ (∀ a b c : Fin 8, ¬ (m8Graph.Adj a b ∧ m8Graph.Adj b c ∧ m8Graph.Adj c a))
      ∧ (k4DisjointGraph.Adj 0 1 ∧ k4DisjointGraph.Adj 1 2 ∧ k4DisjointGraph.Adj 2 0)
      ∧ SwitchAdmissible q3Regular.1 q3SwitchQuad
      ∧ ((mckaySwitch q3Regular q3SwitchQuad).1.Adj 1 2
          ∧ (mckaySwitch q3Regular q3SwitchQuad).1.Adj 2 3
          ∧ (mckaySwitch q3Regular q3SwitchQuad).1.Adj 3 1)
      ∧ mckaySwitch (mckaySwitch q3Regular q3SwitchQuad) q3SwitchQuad.partner = q3Regular
      ∧ 4 ≤ Fintype.card (RegularGraph 8 3) := by
  have hq3_tf : ∀ a b c : Fin 8, ¬ (q3Graph.Adj a b ∧ q3Graph.Adj b c ∧ q3Graph.Adj c a) := by
    intro a b c; simp only [q3Graph_adj]; revert a b c; decide
  have hm8_tf : ∀ a b c : Fin 8, ¬ (m8Graph.Adj a b ∧ m8Graph.Adj b c ∧ m8Graph.Adj c a) := by
    intro a b c; simp only [m8Graph_adj]; revert a b c; decide
  have hk4_tri : k4DisjointGraph.Adj 0 1 ∧ k4DisjointGraph.Adj 1 2 ∧ k4DisjointGraph.Adj 2 0 := by
    simp only [k4DisjointGraph_adj]; decide
  have hadm : SwitchAdmissible q3Regular.1 q3SwitchQuad := by
    change (0 : Fin 8) ≠ 1 ∧ (0 : Fin 8) ≠ 6 ∧ (0 : Fin 8) ≠ 2 ∧ (1 : Fin 8) ≠ 6
      ∧ (1 : Fin 8) ≠ 2 ∧ (6 : Fin 8) ≠ 2
      ∧ q3Graph.Adj 0 1 ∧ q3Graph.Adj 6 2 ∧ ¬ q3Graph.Adj 0 6 ∧ ¬ q3Graph.Adj 1 2
    simp only [q3Graph_adj]; decide
  set sw := mckaySwitch q3Regular q3SwitchQuad
  have hsw_val : sw.1 = mckaySwitchGraph q3Regular.1 q3SwitchQuad :=
    mckaySwitch_val_of_admissible hadm
  have hsw_tri : sw.1.Adj 1 2 ∧ sw.1.Adj 2 3 ∧ sw.1.Adj 3 1 := by
    rw [hsw_val]
    refine ⟨?_, ?_, ?_⟩
    · rw [mckaySwitchGraph_adj]; exact Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), by decide⟩
    · rw [mckaySwitchGraph_adj]
      refine Or.inl ⟨by change q3Graph.Adj 2 3; simp only [q3Graph_adj]; decide, ?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
      · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact absurd h (by decide)
    · rw [mckaySwitchGraph_adj]
      refine Or.inl ⟨by change q3Graph.Adj 3 1; simp only [q3Graph_adj]; decide, ?_, ?_⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd h (by decide)
  have hne_qm : q3Regular ≠ m8Regular := by
    intro h
    have h02 : q3Graph.Adj 0 2 := by simp only [q3Graph_adj]; decide
    have h02' : m8Graph.Adj 0 2 := by
      have := congrArg (fun G : RegularGraph 8 3 => G.1.Adj 0 2) h; exact this.mp h02
    exact absurd h02' (by simp only [m8Graph_adj]; decide)
  have hne_qk : q3Regular ≠ k4DisjointRegular := by
    intro h
    have hval : q3Graph = k4DisjointGraph := congrArg Subtype.val h
    exact hq3_tf 0 1 2 (hval.symm ▸ hk4_tri)
  have hne_mk : m8Regular ≠ k4DisjointRegular := by
    intro h
    have hval : m8Graph = k4DisjointGraph := congrArg Subtype.val h
    exact hm8_tf 0 1 2 (hval.symm ▸ hk4_tri)
  have hne_qs : q3Regular ≠ sw := by
    intro h
    have hval : q3Graph = sw.1 := congrArg Subtype.val h
    exact hq3_tf 1 2 3 (hval.symm ▸ hsw_tri)
  have hne_ms : m8Regular ≠ sw := by
    intro h
    have hval : m8Graph = sw.1 := congrArg Subtype.val h
    exact hm8_tf 1 2 3 (hval.symm ▸ hsw_tri)
  have hne_ks : k4DisjointRegular ≠ sw := by
    intro h
    have hk01 : k4DisjointGraph.Adj 0 1 := hk4_tri.1
    have hsw01 : sw.1.Adj 0 1 := by
      have := congrArg (fun G : RegularGraph 8 3 => G.1.Adj 0 1) h; exact this.mp hk01
    have hpart := mckaySwitch_admissible hadm
    exact hpart.2.2.2.2.2.2.2.2.1 hsw01
  have hcard : 4 ≤ Fintype.card (RegularGraph 8 3) := by
    classical
    set S : Finset (RegularGraph 8 3) := {q3Regular, m8Regular, k4DisjointRegular, sw}
    have hScard : S.card = 4 := by
      simp [S, hne_qm, hne_qk, hne_qs, hne_mk, hne_ms, hne_ks]
    rw [← hScard]
    exact Finset.card_le_univ S
  exact ⟨hq3_tf, hm8_tf, hk4_tri, hadm, hsw_tri, mckaySwitch_involutive hadm, hcard⟩

end G83ConcreteWitnesses

end

end MorpheusSGI21.API
