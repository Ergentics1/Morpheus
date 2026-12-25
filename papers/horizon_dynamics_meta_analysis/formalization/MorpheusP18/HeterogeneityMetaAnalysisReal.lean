-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Morpheus Paper #18 Meta-Analysis & Heterogeneity Core — Part 2 (Theorems 6–10)

Universal Lean `4.36.0` + Mathlib4 (`v4.36.0`) `Finset` Gauss–Markov optimality,
cancellation-free Lagrange–Cochran pairwise heterogeneity, shift invariance and exact
two-regime quantization perturbation, Cauchy–Lagrange `Finset.erase` off-diagonal
scaling positivity `C > 0`, DerSimonian–Laird / Higgins–Thompson `I²` bijection and
random-effects weight shrinkage, and two-level stratified ANOVA decomposition
`Q_total = Q_within + Q_between` over `ℝ` backing Section 5 of Paper #18
(`hexagon:2612.04851`).
-/

namespace MorpheusP18

@[expose] public section

/-- Fixed-effect inverse-variance weighted mean `μ̂ = (∑_{i ∈ s} w_i y_i) / (∑_{i ∈ s} w_i)`. -/
public noncomputable def weightedMean {ι : Type} (s : Finset ι) (w y : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * y i) / (∑ i ∈ s, w i)

/-- Cochran heterogeneity statistic `Q = ∑_{i ∈ s} w_i (y_i - μ̂)²`. -/
public noncomputable def cochranQ {ι : Type} (s : Finset ι) (w y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (y i - weightedMean s w y) ^ 2

/-- DerSimonian–Laird positive scaling factor `C = W - (∑_{i ∈ s} w_i²) / W`. -/
public noncomputable def dlScalingC {ι : Type} (s : Finset ι) (w : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i) - (∑ i ∈ s, (w i) ^ 2) / (∑ i ∈ s, w i)

private lemma sum_weighted_sq_expand {ι : Type} (s : Finset ι) (w y : ι → ℝ) (c : ℝ) :
    ∑ i ∈ s, w i * (y i - c) ^ 2
      = (∑ i ∈ s, w i * (y i) ^ 2) - 2 * c * (∑ i ∈ s, w i * y i)
        + c ^ 2 * (∑ i ∈ s, w i) := by
  have hterm : ∀ i ∈ s,
      w i * (y i - c) ^ 2
      = (w i * (y i) ^ 2 - (2 * c) * (w i * y i)) + c ^ 2 * w i := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]

private lemma double_sum_pairwise_expand {ι : Type} (s : Finset ι) (w y : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * w j * (y i - y j) ^ 2
      = 2 * ((∑ i ∈ s, w i) * (∑ i ∈ s, w i * (y i) ^ 2)
        - (∑ i ∈ s, w i * y i) ^ 2) := by
  have hrow : ∀ i ∈ s,
      ∑ j ∈ s, w i * w j * (y i - y j) ^ 2
      = ((w i * (y i) ^ 2) * (∑ j ∈ s, w j)
          - 2 * (w i * y i) * (∑ j ∈ s, w j * y j))
        + w i * (∑ j ∈ s, w j * (y j) ^ 2) := by
    intro i _
    have hinner : ∀ j ∈ s,
        w i * w j * (y i - y j) ^ 2
        = ((w i * (y i) ^ 2) * w j - (2 * (w i * y i)) * (w j * y j))
          + w i * (w j * (y j) ^ 2) := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- Theorem 6 (Paper #18 §5.1, Thm 5.1(1)–(2)): Universal `Finset` Gauss–Markov quadratic
    loss decomposition, cancellation-free Lagrange–Cochran pairwise identity
    `Q = (1 / (2W)) ∑_i ∑_j w_i w_j (y_i - y_j)²`, and non-negativity over `ℝ`. -/
public theorem p18_cochran_gauss_markov_and_lagrange_pairwise_real
    (ι : Type) (s : Finset ι) (w y : ι → ℝ) (m : ℝ)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * (y i - m) ^ 2
      = cochranQ s w y + (∑ i ∈ s, w i) * (m - weightedMean s w y) ^ 2)
    ∧ (cochranQ s w y
      = (1 / (2 * ∑ i ∈ s, w i))
        * ∑ i ∈ s, ∑ j ∈ s, w i * w j * (y i - y j) ^ 2)
    ∧ ((∀ i ∈ s, 0 ≤ w i) → 0 ≤ cochranQ s w y) := by
  have hW_ne : (∑ i ∈ s, w i) ≠ 0 := ne_of_gt hW
  have hQ_exp :
      cochranQ s w y
      = (∑ i ∈ s, w i * (y i) ^ 2) - (∑ i ∈ s, w i * y i) ^ 2 / (∑ i ∈ s, w i) := by
    unfold cochranQ weightedMean
    rw [sum_weighted_sq_expand]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_weighted_sq_expand, hQ_exp]
    unfold weightedMean
    field_simp
    ring
  · rw [hQ_exp, double_sum_pairwise_expand]
    field_simp
  · intro hpos
    unfold cochranQ
    exact Finset.sum_nonneg fun i hi => mul_nonneg (hpos i hi) (sq_nonneg _)

/-- Theorem 7 (Paper #18 §5.1, Thm 5.1(3)–(4)): Exact translation invariance
    `Q(y + c) = Q(y)` for all `c : ℝ` and exact pairwise input-quantization perturbation
    law for `y_i' = y_i + c + η_i` (`c` cancels identically inside pairwise differences). -/
public theorem p18_cochran_shift_invariance_and_quantization_law_real
    (ι : Type) (s : Finset ι) (w y eta : ι → ℝ) (c : ℝ)
    (hW : 0 < ∑ i ∈ s, w i) :
    (cochranQ s w (fun i => y i + c) = cochranQ s w y)
    ∧ (cochranQ s w (fun i => y i + c + eta i) - cochranQ s w y
        = (1 / (2 * ∑ i ∈ s, w i))
          * ∑ i ∈ s, ∑ j ∈ s,
              w i * w j * (2 * (y i - y j) * (eta i - eta j) + (eta i - eta j) ^ 2)) := by
  have hpair_y := (p18_cochran_gauss_markov_and_lagrange_pairwise_real ι s w y 0 hW).2.1
  have hpair_shift :=
      (p18_cochran_gauss_markov_and_lagrange_pairwise_real ι s w (fun i => y i + c) 0 hW).2.1
  have hpair_quant :=
      (p18_cochran_gauss_markov_and_lagrange_pairwise_real
        ι s w (fun i => y i + c + eta i) 0 hW).2.1
  refine ⟨?_, ?_⟩
  · rw [hpair_shift, hpair_y]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by ring
  · rw [hpair_quant, hpair_y, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Theorem 8 (Paper #18 §5.1, Thm 5.1(5)): Universal `Finset.erase` Cauchy–Lagrange
    off-diagonal weight identity `(∑ w_i)² - ∑ w_i² = ∑_i ∑_{j ≠ i} w_i w_j` and strict
    positivity `C = W - (∑ w_i²)/W ≥ 2 w_a w_b / W > 0` for any two positive weights. -/
public theorem p18_cauchy_lagrange_scaling_factor_positivity_real
    (ι : Type) [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) (a b : ι)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hpos : ∀ i ∈ s, 0 ≤ w i) (hwa : 0 < w a) (hwb : 0 < w b) :
    ((∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, (w i) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j)
    ∧ (2 * w a * w b / (∑ i ∈ s, w i) ≤ dlScalingC s w
      ∧ 0 < dlScalingC s w) := by
  have hoff :
      (∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, (w i) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j := by
    have hsq : (∑ i ∈ s, w i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, w i * w j := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    have hsplit :
        ∑ i ∈ s, ∑ j ∈ s, w i * w j
        = (∑ i ∈ s, (w i) ^ 2) + ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← Finset.add_sum_erase s (fun j => w i * w j) hi]
      ring
    linarith
  have hb_er_a : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have ha_er_b : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
  have hW_pos : 0 < ∑ i ∈ s, w i := by
    rw [← Finset.add_sum_erase s w ha]
    have hrest : 0 ≤ ∑ i ∈ s.erase a, w i :=
      Finset.sum_nonneg fun i hi => hpos i (Finset.mem_of_mem_erase hi)
    linarith
  have hrow_nn : ∀ i ∈ s, 0 ≤ ∑ j ∈ s.erase i, w i * w j := by
    intro i hi
    exact Finset.sum_nonneg fun j hj =>
      mul_nonneg (hpos i hi) (hpos j (Finset.mem_of_mem_erase hj))
  have hrow_a : w a * w b ≤ ∑ j ∈ s.erase a, w a * w j := by
    rw [← Finset.add_sum_erase (s.erase a) (fun j => w a * w j) hb_er_a]
    have hrest : 0 ≤ ∑ j ∈ (s.erase a).erase b, w a * w j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (le_of_lt hwa)
          (hpos j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
    linarith
  have hrow_b : w a * w b ≤ ∑ j ∈ s.erase b, w b * w j := by
    rw [← Finset.add_sum_erase (s.erase b) (fun j => w b * w j) ha_er_b]
    have hrest : 0 ≤ ∑ j ∈ (s.erase b).erase a, w b * w j :=
      Finset.sum_nonneg fun j hj =>
        mul_nonneg (le_of_lt hwb)
          (hpos j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
    linarith
  have h2ab : 2 * w a * w b ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j := by
    rw [← Finset.add_sum_erase s (fun i => ∑ j ∈ s.erase i, w i * w j) ha,
        ← Finset.add_sum_erase (s.erase a) (fun i => ∑ j ∈ s.erase i, w i * w j) hb_er_a]
    have hrest : 0 ≤ ∑ i ∈ (s.erase a).erase b, ∑ j ∈ s.erase i, w i * w j :=
      Finset.sum_nonneg fun i hi =>
        hrow_nn i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
    linarith
  have hC_eq :
      dlScalingC s w
      = (∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j) / (∑ i ∈ s, w i) := by
    unfold dlScalingC
    rw [← hoff]
    have hW_ne : (∑ i ∈ s, w i) ≠ 0 := ne_of_gt hW_pos
    field_simp
  have hC_lb : 2 * w a * w b / (∑ i ∈ s, w i) ≤ dlScalingC s w := by
    rw [hC_eq]
    exact div_le_div_of_nonneg_right h2ab (le_of_lt hW_pos)
  have hlb_pos : 0 < 2 * w a * w b / (∑ i ∈ s, w i) := by positivity
  exact ⟨hoff, hC_lb, lt_of_lt_of_le hlb_pos hC_lb⟩

/-- Theorem 9 (Paper #18 §5.2, Thm 5.2): DerSimonian–Laird `τ̂_DL²` and Higgins–Thompson
    `I² ∈ (0, 1)` odds-ratio bijection (`0 < df < Q`, `0 < C`) and random-effects weight
    ratio compression `1 < w_b*(τ²) / w_a*(τ²) < w_b / w_a` (`0 < w_a < w_b`, `0 < τ²`). -/
public theorem p18_dersimonian_laird_higgins_bijection_and_shrinkage_real
    (qStat df cScale wa wb tauSq : ℝ)
    (hdf : 0 < df) (hgt : df < qStat) (hc : 0 < cScale)
    (hwa : 0 < wa) (hwab : wa < wb) (htau : 0 < tauSq) :
    let iSq := (qStat - df) / qStat
    let tauDL := (qStat - df) / cScale
    (0 < iSq ∧ iSq < 1)
    ∧ (tauDL = (df / cScale) * (iSq / (1 - iSq)))
    ∧ (1 < ((wb⁻¹ + tauSq)⁻¹) / ((wa⁻¹ + tauSq)⁻¹)
      ∧ ((wb⁻¹ + tauSq)⁻¹) / ((wa⁻¹ + tauSq)⁻¹) < wb / wa) := by
  dsimp only
  have hq : 0 < qStat := lt_trans hdf hgt
  have hwb : 0 < wb := lt_trans hwa hwab
  have hdiff : 0 < qStat - df := sub_pos.mpr hgt
  have hi_pos : 0 < (qStat - df) / qStat := div_pos hdiff hq
  have hi_lt1 : (qStat - df) / qStat < 1 := (div_lt_one hq).mpr (by linarith)
  have hbij :
      (qStat - df) / cScale
      = (df / cScale) * (((qStat - df) / qStat) / (1 - (qStat - df) / qStat)) := by
    have h1mi : 1 - (qStat - df) / qStat = df / qStat := by
      have hq_ne : qStat ≠ 0 := ne_of_gt hq
      field_simp
      ring
    rw [h1mi]
    have hq_ne : qStat ≠ 0 := ne_of_gt hq
    have hdf_ne : df ≠ 0 := ne_of_gt hdf
    have hc_ne : cScale ≠ 0 := ne_of_gt hc
    field_simp
  have hwa_inv_pos : 0 < wa⁻¹ + tauSq := by positivity
  have hwb_inv_pos : 0 < wb⁻¹ + tauSq := by positivity
  have hwa_star_pos : 0 < (wa⁻¹ + tauSq)⁻¹ := inv_pos.mpr hwa_inv_pos
  have hratio_eq :
      ((wb⁻¹ + tauSq)⁻¹) / ((wa⁻¹ + tauSq)⁻¹)
      = (wb * (1 + tauSq * wa)) / (wa * (1 + tauSq * wb)) := by
    have hwa_ne : wa ≠ 0 := ne_of_gt hwa
    have hwb_ne : wb ≠ 0 := ne_of_gt hwb
    have h1a_ne : 1 + tauSq * wa ≠ 0 := ne_of_gt (by positivity)
    have h1b_ne : 1 + tauSq * wb ≠ 0 := ne_of_gt (by positivity)
    have ha_eq : (wa⁻¹ + tauSq)⁻¹ = wa / (1 + tauSq * wa) := by
      field_simp
    have hb_eq : (wb⁻¹ + tauSq)⁻¹ = wb / (1 + tauSq * wb) := by
      field_simp
    rw [ha_eq, hb_eq]
    field_simp
  have hden_pos : 0 < wa * (1 + tauSq * wb) := by positivity
  refine ⟨⟨hi_pos, hi_lt1⟩, hbij, ?_, ?_⟩
  · rw [hratio_eq, one_lt_div hden_pos]
    nlinarith
  · rw [hratio_eq, div_lt_div_iff₀ hden_pos hwa]
    have hdiff_eq :
        wb * (wa * (1 + tauSq * wb)) - wb * (1 + tauSq * wa) * wa
        = (tauSq * wa * wb) * (wb - wa) := by ring
    have hdiff_pos : 0 < (tauSq * wa * wb) * (wb - wa) := by
      have hsub : 0 < wb - wa := sub_pos.mpr hwab
      positivity
    linarith

/-- Theorem 10 (Paper #18 §5.3, Thm 5.3): Two-level stratified `Finset` ANOVA
    heterogeneity decomposition `Q_total = Q_within + Q_between`, non-negativity and
    `Q_between ≤ Q_total` bounds, and exact `Q_within = 0` collapse on homogeneous strata. -/
public theorem p18_stratified_anova_heterogeneity_decomposition_real
    (κ ι : Type) (groups : Finset κ) (members : κ → Finset ι)
    (w y : κ → ι → ℝ)
    (hWg : ∀ g ∈ groups, 0 < ∑ i ∈ members g, w g i)
    (hWtot : 0 < ∑ g ∈ groups, ∑ i ∈ members g, w g i) :
    let Wg := fun g => ∑ i ∈ members g, w g i
    let mug := fun g => weightedMean (members g) (w g) (y g)
    let muGrand :=
      (∑ g ∈ groups, ∑ i ∈ members g, w g i * y g i) / (∑ g ∈ groups, Wg g)
    let qTotal := ∑ g ∈ groups, ∑ i ∈ members g, w g i * (y g i - muGrand) ^ 2
    let qWithin := ∑ g ∈ groups, cochranQ (members g) (w g) (y g)
    let qBetween := cochranQ groups Wg mug
    (qTotal = qWithin + qBetween)
    ∧ ((∀ g ∈ groups, ∀ i ∈ members g, 0 ≤ w g i) →
        0 ≤ qWithin ∧ 0 ≤ qBetween ∧ qBetween ≤ qTotal)
    ∧ ((∀ g ∈ groups, ∀ i ∈ members g, y g i = mug g) → qWithin = 0) := by
  dsimp only
  let Wg := fun g => ∑ i ∈ members g, w g i
  let mug := fun g => weightedMean (members g) (w g) (y g)
  let muGrand :=
    (∑ g ∈ groups, ∑ i ∈ members g, w g i * y g i) / (∑ g ∈ groups, Wg g)
  have hmean_eq : weightedMean groups Wg mug = muGrand := by
    unfold weightedMean
    dsimp [muGrand]
    congr 1
    refine Finset.sum_congr rfl fun g hg => ?_
    dsimp [Wg, mug, weightedMean]
    have hne : (∑ i ∈ members g, w g i) ≠ 0 := ne_of_gt (hWg g hg)
    field_simp
  have hdecomp :
      (∑ g ∈ groups, ∑ i ∈ members g, w g i * (y g i - muGrand) ^ 2)
      = (∑ g ∈ groups, cochranQ (members g) (w g) (y g)) + cochranQ groups Wg mug := by
    have hper_g : ∀ g ∈ groups,
        ∑ i ∈ members g, w g i * (y g i - muGrand) ^ 2
        = cochranQ (members g) (w g) (y g) + Wg g * (mug g - weightedMean groups Wg mug) ^ 2 := by
      intro g hg
      have hgm :=
        (p18_cochran_gauss_markov_and_lagrange_pairwise_real
          ι (members g) (w g) (y g) muGrand (hWg g hg)).1
      rw [hgm, hmean_eq]
      dsimp [Wg, mug]
      ring
    rw [Finset.sum_congr rfl hper_g, Finset.sum_add_distrib]
    rfl
  refine ⟨hdecomp, ?_, ?_⟩
  · intro hnn
    have hwithin_nn : 0 ≤ ∑ g ∈ groups, cochranQ (members g) (w g) (y g) :=
      Finset.sum_nonneg fun g hg =>
        (p18_cochran_gauss_markov_and_lagrange_pairwise_real
          ι (members g) (w g) (y g) 0 (hWg g hg)).2.2 (hnn g hg)
    have hWg_nn : ∀ g ∈ groups, 0 ≤ Wg g :=
      fun g hg => le_of_lt (hWg g hg)
    have hbetween_nn : 0 ≤ cochranQ groups Wg mug :=
      (p18_cochran_gauss_markov_and_lagrange_pairwise_real
        κ groups Wg mug 0 hWtot).2.2 hWg_nn
    exact ⟨hwithin_nn, hbetween_nn, by linarith [hdecomp]⟩
  · intro hhom
    refine Finset.sum_eq_zero fun g hg => ?_
    unfold cochranQ
    refine Finset.sum_eq_zero fun i hi => ?_
    have hyi : y g i = weightedMean (members g) (w g) (y g) := hhom g hg i hi
    rw [hyi]
    ring

/-- Theorem 11 (Paper #18 §5.3, Closed-Form Discharge of Subtraction-Free Pairwise REML & Paule–Mandel Scoring):
    (1) Universal `Finset` pairwise REML quadratic score identity
        `W² ∑_i u_i² (y_i - μ̂)² = ∑_i u_i² (∑_j u_j (y_i - y_j))²` and exact shift invariance;
    (2) Universal `Finset.erase` Frobenius sum-of-squares decomposition and strict positivity
        `≥ 2 u_a² u_b² > 0` of the REML Fisher-information trace `W² S₂ - 2 W S₃ + S₂²`; and
    (3) Exact `HasDerivAt` strict descent `-u_0(τ²)² < 0` of each parameterized Paule–Mandel /
        REML study weight `τ² ↦ w₀ / (1 + w₀ τ²)` over `ℝ`. -/
public theorem p18_pairwise_reml_score_frobenius_fisher_and_pm_deriv_real
    (ι : Type) [DecidableEq ι] (s : Finset ι) (u y : ι → ℝ) (a b : ι) (c w0 tauSq : ℝ)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hu_nn : ∀ i ∈ s, 0 ≤ u i) (hua : 0 < u a) (hub : 0 < u b)
    (hw0 : 0 < w0) (htau : 0 ≤ tauSq) :
    let W := ∑ i ∈ s, u i
    (W ^ 2 * (∑ i ∈ s, (u i) ^ 2 * (y i - weightedMean s u y) ^ 2)
      = ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * (y i - y j)) ^ 2)
    ∧ (∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * ((y i + c) - (y j + c))) ^ 2
        = ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * (y i - y j)) ^ 2)
    ∧ (W ^ 2 * (∑ i ∈ s, (u i) ^ 2) - 2 * W * (∑ i ∈ s, (u i) ^ 3) + (∑ i ∈ s, (u i) ^ 2) ^ 2
        = (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
          + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2))
    ∧ (2 * (u a) ^ 2 * (u b) ^ 2
        ≤ (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
          + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2)
      ∧ 0 < (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
          + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2))
    ∧ HasDerivAt (fun t : ℝ => w0 / (1 + w0 * t)) (-(w0 / (1 + w0 * tauSq)) ^ 2) tauSq
    ∧ (-(w0 / (1 + w0 * tauSq)) ^ 2 < 0) := by
  dsimp only
  let W := ∑ i ∈ s, u i
  have hW_pos : 0 < W := by
    dsimp [W]
    rw [← Finset.add_sum_erase s u ha]
    have hrest : 0 ≤ ∑ i ∈ s.erase a, u i :=
      Finset.sum_nonneg fun i hi => hu_nn i (Finset.mem_of_mem_erase hi)
    linarith
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  have hscore :
      W ^ 2 * (∑ i ∈ s, (u i) ^ 2 * (y i - weightedMean s u y) ^ 2)
      = ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * (y i - y j)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : ∑ j ∈ s, u j * (y i - y j) = W * (y i - weightedMean s u y) := by
      have hsplit :
          ∑ j ∈ s, u j * (y i - y j)
          = (∑ j ∈ s, u j) * y i - ∑ j ∈ s, u j * y j := by
        have h1 : ∀ j ∈ s, u j * (y i - y j) = u j * y i - u j * y j := fun _ _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hsplit]
      unfold weightedMean
      dsimp [W] at hW_ne ⊢
      field_simp
    rw [hinner]
    ring
  have hshift :
      ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * ((y i + c) - (y j + c))) ^ 2
      = ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * (y i - y j)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : ∀ j ∈ s, u j * ((y i + c) - (y j + c)) = u j * (y i - y j) := fun _ _ => by ring
    rw [Finset.sum_congr rfl hsub]
  have hu2_nn : ∀ i ∈ s, 0 ≤ (u i) ^ 2 := fun i _ => sq_nonneg (u i)
  have hua2 : 0 < (u a) ^ 2 := sq_pos_of_pos hua
  have hub2 : 0 < (u b) ^ 2 := sq_pos_of_pos hub
  have hcl :=
    p18_cauchy_lagrange_scaling_factor_positivity_real
      ι s (fun i => (u i) ^ 2) a b ha hb hab hu2_nn hua2 hub2
  have hoff2 :
      (∑ i ∈ s, (u i) ^ 2) ^ 2 - ∑ i ∈ s, ((u i) ^ 2) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2 := hcl.1
  have hdiag :
      ∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2
      = W ^ 2 * (∑ i ∈ s, (u i) ^ 2) - 2 * W * (∑ i ∈ s, (u i) ^ 3) + ∑ i ∈ s, ((u i) ^ 2) ^ 2 := by
    have hexp : ∀ i ∈ s,
        (u i) ^ 2 * (W - u i) ^ 2
        = (W ^ 2 * (u i) ^ 2 - 2 * W * (u i) ^ 3) + ((u i) ^ 2) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
  have hfisher :
      W ^ 2 * (∑ i ∈ s, (u i) ^ 2) - 2 * W * (∑ i ∈ s, (u i) ^ 3) + (∑ i ∈ s, (u i) ^ 2) ^ 2
      = (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
        + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2) := by
    linarith [hdiag, hoff2]
  have hdiag_nn : 0 ≤ ∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (u i)) (sq_nonneg (W - u i))
  have hsum2_pos : 0 < ∑ i ∈ s, (u i) ^ 2 := by
    rw [← Finset.add_sum_erase s (fun i => (u i) ^ 2) ha]
    have hrest : 0 ≤ ∑ i ∈ s.erase a, (u i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (u i)
    linarith
  have hoff_lb : 2 * (u a) ^ 2 * (u b) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2 := by
    have hdl := hcl.2.1
    unfold dlScalingC at hdl
    have hdl_eq :
        (∑ i ∈ s, (u i) ^ 2) - (∑ i ∈ s, ((u i) ^ 2) ^ 2) / (∑ i ∈ s, (u i) ^ 2)
        = (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2) / (∑ i ∈ s, (u i) ^ 2) := by
      rw [← hoff2]
      have hs2_ne : (∑ i ∈ s, (u i) ^ 2) ≠ 0 := ne_of_gt hsum2_pos
      field_simp
    rw [hdl_eq, div_le_div_iff_of_pos_right hsum2_pos] at hdl
    exact hdl
  have htot_lb :
      2 * (u a) ^ 2 * (u b) ^ 2
      ≤ (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
        + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2) := by
    linarith
  have h2ab_pos : 0 < 2 * (u a) ^ 2 * (u b) ^ 2 := by positivity
  have hden_pos : 0 < 1 + w0 * tauSq := by nlinarith
  have hden_ne : 1 + w0 * tauSq ≠ 0 := ne_of_gt hden_pos
  have hnum_d : HasDerivAt (fun _ : ℝ => w0) 0 tauSq := hasDerivAt_const tauSq w0
  have hden_d : HasDerivAt (fun t : ℝ => 1 + w0 * t) w0 tauSq := by
    have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 tauSq := hasDerivAt_const tauSq 1
    have h2 : HasDerivAt (fun t : ℝ => w0 * t) (w0 * 1) tauSq := (hasDerivAt_id tauSq).const_mul w0
    have h12 : HasDerivAt (fun t : ℝ => 1 + w0 * t) (0 + w0 * 1) tauSq := h1.add h2
    simpa using h12
  have hquot_d := hnum_d.div hden_d hden_ne
  have hderiv_eq : (0 * (1 + w0 * tauSq) - w0 * w0) / (1 + w0 * tauSq) ^ 2
      = -(w0 / (1 + w0 * tauSq)) ^ 2 := by
    field_simp
    ring
  rw [hderiv_eq] at hquot_d
  have hneg_deriv : -(w0 / (1 + w0 * tauSq)) ^ 2 < 0 := by
    have hu0_pos : 0 < w0 / (1 + w0 * tauSq) := div_pos hw0 hden_pos
    have hsq_pos : 0 < (w0 / (1 + w0 * tauSq)) ^ 2 := sq_pos_of_pos hu0_pos
    linarith
  exact ⟨hscore, hshift, hfisher, ⟨htot_lb, lt_of_lt_of_le h2ab_pos htot_lb⟩, hquot_d, hneg_deriv⟩

end

end MorpheusP18
