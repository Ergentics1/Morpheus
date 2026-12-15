-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusNS17.MarcinkiewiczSharp

/-!
# Morpheus Paper #17 — Constructive Linear Calderón Operator Lower Bound (`MorpheusNS17.CalderonLowerBound`)

Exhibits an explicit family of LINEAR matrix operators `calderonOp C₁ C₂ N` on the finite
counting measure space `(Fin N, Measure.count)` (which is `[SFinite]`) certifying a quantitative
universal lower bound on the `L^{3/2}` Marcinkiewicz interpolation constant between weak types
`(1, 1)` (`C₁ > 0`) and `(2, 2)` (`C₂ > 0`):

- Kernel `K_a(i, j) = min(1 / (i + 1), a / (j + 1))` with `a = C₂² / (2 C₁²)`.
- Exact weak-`(1, 1)` bound `C₁` (`calderonOp_weak11`) and exact weak-`(2, 2)` bound `C₂`
  (`calderonOp_weak22`), proved via an exact quadratic telescoping inequality with zero integrals.
- Tested on `f_N(j) = (j + 1)^(-2/3)`, for every `ε > 0` there exists `N ≥ 1` attaining
  `eLpNorm (calderonOp C₁ C₂ N f_N) (3/2) count > ((729/16)^(1/3) - ε) * C₁^(1/3) * C₂^(2/3) * eLpNorm f_N (3/2) count`.
Combined with `marcinkiewicz_l32_soft_truncation_six`, this establishes the two-sided universal
bracket `(729/16)^(1/3) ≤ K_opt ≤ 6 < 243^(1/3)`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Symmetric discrete Calderón kernel `K_a(i, j) = min(1 / (i + 1), a / (j + 1))`. -/
noncomputable def calderonKernel (a : ℝ) (i j : ℕ) : ℝ :=
  min (1 / (i + 1 : ℝ)) (a / (j + 1 : ℝ))

/-- Explicit linear discrete Calderón operator on `(Fin N, Measure.count)`. -/
noncomputable def calderonOp (C₁ C₂ : ℝ) (N : ℕ) (f : Fin N → ℝ) (i : Fin N) : ℝ :=
  C₁ * ∑ j : Fin N, calderonKernel (C₂ ^ 2 / (2 * C₁ ^ 2)) i.1 j.1 * f j

lemma calderonOp_add (C₁ C₂ : ℝ) (N : ℕ) (g h : Fin N → ℝ) (i : Fin N) :
    calderonOp C₁ C₂ N (g + h) i = calderonOp C₁ C₂ N g i + calderonOp C₁ C₂ N h i := by
  unfold calderonOp
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.add_apply, mul_add]

lemma calderonOp_smul (C₁ C₂ c : ℝ) (N : ℕ) (g : Fin N → ℝ) (i : Fin N) :
    calderonOp C₁ C₂ N (c • g) i = c * calderonOp C₁ C₂ N g i := by
  unfold calderonOp
  rw [← mul_assoc, mul_comm c C₁, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]; ring

private lemma count_lt_index_bound {N : ℕ} {B : ℝ} (hB : 0 ≤ B) {s : Set (Fin N)}
    (hs : ∀ i ∈ s, (i.1 + 1 : ℝ) < B) :
    Measure.count s ≤ ENNReal.ofReal B := by
  classical
  let S : Finset (Fin N) := Finset.univ.filter (fun i => i ∈ s)
  have hs_eq : s = (S : Set (Fin N)) := by ext i; simp [S]
  rw [hs_eq, Measure.count_apply_finset]
  have hinj : ∀ i ∈ S, i.1 ∈ Finset.range ⌊B⌋₊ := by
    intro i hi
    have his : i ∈ s := (Finset.mem_filter.mp hi).2
    have hlt : ((i.1 + 1 : ℕ) : ℝ) < B := by simpa using hs i his
    have hle : i.1 + 1 ≤ ⌊B⌋₊ := Nat.le_floor hlt.le
    exact Finset.mem_range.mpr (by omega)
  have hcard : S.card ≤ ⌊B⌋₊ := by
    calc S.card
        = (S.image Fin.val).card := (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range ⌊B⌋₊).card := Finset.card_le_card (Finset.image_subset_iff.mpr hinj)
      _ = ⌊B⌋₊ := Finset.card_range _
  have hreal : (S.card : ℝ) ≤ B := le_trans (Nat.cast_le.mpr hcard) (Nat.floor_le hB)
  calc (S.card : ℝ≥0∞)
      = ENNReal.ofReal (S.card : ℝ) := (ENNReal.ofReal_natCast S.card).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hreal

/-- Pure algebraic telescoping bound on the discrete Calderón row `ℓ²` norm:
for every `N : ℕ`, `k ≥ 1`, and `a > 0`, `∑_{j=0}^{N-1} min(1/k, a/(j+1))² ≤ 2 a / k`. -/
private lemma calderon_row_sq_sum_le {N : ℕ} {a k : ℝ} (ha : 0 < a) (hk : 1 ≤ k) :
    ∑ j : Fin N, (min (1 / k) (a / (j.1 + 1 : ℝ))) ^ 2 ≤ 2 * a / k := by
  have hk0 : 0 < k := by linarith
  let m : ℕ := ⌊a * k⌋₊
  have hm_le : (m : ℝ) ≤ a * k := Nat.floor_le (by positivity)
  have hm_lt : a * k < (m : ℝ) + 1 := Nat.lt_floor_add_one (a * k)
  let M : ℕ := max N (m + 1)
  have hle_range : ∑ j : Fin N, (min (1 / k) (a / (j.1 + 1 : ℝ))) ^ 2 ≤
      ∑ j ∈ Finset.range M, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (min (1 / k) (a / ((j : ℝ) + 1))) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      fun _ _ _ => sq_nonneg _
  have hsplit : ∑ j ∈ Finset.range M, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 =
      (∑ j ∈ Finset.range m, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2) +
      (min (1 / k) (a / (m + 1 : ℝ))) ^ 2 +
      (∑ j ∈ Finset.Ico (m + 1) M, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2) := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_right N (m + 1)), Finset.sum_range_succ]
  have hp1 : ∑ j ∈ Finset.range m, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 ≤ (m : ℝ) / k ^ 2 := by
    have hterm : ∀ j ∈ Finset.range m, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 ≤ (1 / k) ^ 2 := by
      intro j _
      have hnn : 0 ≤ min (1 / k) (a / (j + 1 : ℝ)) := le_min (by positivity) (by positivity)
      exact pow_le_pow_left₀ hnn (min_le_left _ _) 2
    calc ∑ j ∈ Finset.range m, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2
        ≤ ∑ _j ∈ Finset.range m, (1 / k) ^ 2 := Finset.sum_le_sum hterm
      _ = (m : ℝ) / k ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hp2 : (min (1 / k) (a / (m + 1 : ℝ))) ^ 2 ≤ a ^ 2 / ((m : ℝ) + 1) ^ 2 := by
    have hnn : 0 ≤ min (1 / k) (a / (m + 1 : ℝ)) := le_min (by positivity) (by positivity)
    calc (min (1 / k) (a / (m + 1 : ℝ))) ^ 2
        ≤ (a / (m + 1 : ℝ)) ^ 2 := pow_le_pow_left₀ hnn (min_le_right _ _) 2
      _ = a ^ 2 / ((m : ℝ) + 1) ^ 2 := div_pow a _ 2
  have hp3 : ∑ j ∈ Finset.Ico (m + 1) M, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 ≤
      a ^ 2 / ((m : ℝ) + 1) := by
    have hterm : ∀ j ∈ Finset.Ico (m + 1) M,
        (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 ≤ a ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
      intro j hj
      have hj1 : 1 ≤ j := le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Finset.mem_Ico.mp hj).1
      have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnn : 0 ≤ min (1 / k) (a / (j + 1 : ℝ)) := le_min (by positivity) (by positivity)
      have h1 : (min (1 / k) (a / (j + 1 : ℝ))) ^ 2 ≤ a ^ 2 / ((j : ℝ) + 1) ^ 2 :=
        le_trans (pow_le_pow_left₀ hnn (min_le_right _ _) 2) (le_of_eq (div_pow a _ 2))
      have h2 : a ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ a ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) := by gcongr; linarith
      have h3 : a ^ 2 / ((j : ℝ) * ((j : ℝ) + 1)) =
          a ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by
        field_simp [ne_of_gt hj0, ne_of_gt (by linarith : (0 : ℝ) < (j : ℝ) + 1)]; ring
      linarith
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.Ico (m + 1) (m + 1 + n),
        (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) =
        1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + (n : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show m + 1 + (n + 1) = (m + 1 + n) + 1 by omega,
          Finset.sum_Ico_succ_top (Nat.le_add_right _ _), ih]
        push_cast; ring
    have hm1 : m + 1 ≤ M := le_max_right _ _
    have hM : M = m + 1 + (M - (m + 1)) := by omega
    calc ∑ j ∈ Finset.Ico (m + 1) M, (min (1 / k) (a / (j + 1 : ℝ))) ^ 2
        ≤ ∑ j ∈ Finset.Ico (m + 1) M, a ^ 2 * (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) :=
          Finset.sum_le_sum hterm
      _ = a ^ 2 * ∑ j ∈ Finset.Ico (m + 1) (m + 1 + (M - (m + 1))),
            (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) := by rw [← Finset.mul_sum, ← hM]
      _ = a ^ 2 * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + ((M - (m + 1) : ℕ) : ℝ))) := by
          rw [htele]
      _ ≤ a ^ 2 * (1 / ((m : ℝ) + 1)) := by
          have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1 + ((M - (m + 1) : ℕ) : ℝ)) := by positivity
          nlinarith [sq_nonneg a]
      _ = a ^ 2 / ((m : ℝ) + 1) := by ring
  have hcomb : (m : ℝ) / k ^ 2 + a ^ 2 / ((m : ℝ) + 1) ^ 2 + a ^ 2 / ((m : ℝ) + 1) ≤ 2 * a / k := by
    let x : ℝ := a * k
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfactor : 2 * x - (m : ℝ) - x ^ 2 * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2 =
        (((m : ℝ) + 1 - x) * (((m : ℝ) + 2) * (x - (m : ℝ)) + (m : ℝ))) / ((m : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hm1_pos]; ring
    have hnn_num : 0 ≤ (((m : ℝ) + 1 - x) * (((m : ℝ) + 2) * (x - (m : ℝ)) + (m : ℝ))) :=
      mul_nonneg (by dsimp only [x]; linarith)
        (by have hx : 0 ≤ x - (m : ℝ) := by dsimp only [x]; linarith
            positivity)
    have hquad : (m : ℝ) + x ^ 2 * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2 ≤ 2 * x := by
      have hdiv_nn := div_nonneg hnn_num (sq_nonneg ((m : ℝ) + 1))
      linarith [hfactor]
    have hdiv_k := div_le_div_of_nonneg_right hquad (sq_nonneg k)
    have hlhs : ((m : ℝ) + x ^ 2 * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2) / k ^ 2 =
        (m : ℝ) / k ^ 2 + a ^ 2 / ((m : ℝ) + 1) ^ 2 + a ^ 2 / ((m : ℝ) + 1) := by
      dsimp only [x]; field_simp [ne_of_gt hk0, ne_of_gt hm1_pos]; ring
    have hrhs : (2 * x) / k ^ 2 = 2 * a / k := by
      dsimp only [x]; field_simp [ne_of_gt hk0]
    linarith [hdiv_k, hlhs, hrhs]
  linarith [hle_range, hsplit, hp1, hp2, hp3, hcomb]

lemma calderonOp_weak11 {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (N : ℕ) (f : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    Measure.count {i : Fin N | t < |calderonOp C₁ C₂ N f i|} ≤
      ENNReal.ofReal (C₁ / t) * ∫⁻ j : Fin N, ENNReal.ofReal |f j| ∂Measure.count := by
  have hlin : ∫⁻ j : Fin N, ENNReal.ofReal |f j| ∂Measure.count =
      ENNReal.ofReal (∑ j : Fin N, |f j|) := by
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg (f j)]
  rw [hlin, ← ENNReal.ofReal_mul (by positivity)]
  refine count_lt_index_bound (by positivity) fun i hi => ?_
  have hbound : |calderonOp C₁ C₂ N f i| ≤ (C₁ / (i.1 + 1 : ℝ)) * ∑ j : Fin N, |f j| := by
    unfold calderonOp
    rw [abs_mul, abs_of_pos hC₁]
    have hsum : |∑ j : Fin N, calderonKernel (C₂ ^ 2 / (2 * C₁ ^ 2)) i.1 j.1 * f j| ≤
        ∑ j : Fin N, (1 / (i.1 + 1 : ℝ)) * |f j| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    rw [← Finset.mul_sum] at hsum
    calc C₁ * |∑ j : Fin N, calderonKernel (C₂ ^ 2 / (2 * C₁ ^ 2)) i.1 j.1 * f j|
        ≤ C₁ * ((1 / (i.1 + 1 : ℝ)) * ∑ j : Fin N, |f j|) :=
          mul_le_mul_of_nonneg_left hsum hC₁.le
      _ = C₁ / (i.1 + 1 : ℝ) * ∑ j : Fin N, |f j| := by ring
  have hlt : t < (C₁ / (i.1 + 1 : ℝ)) * ∑ j : Fin N, |f j| := lt_of_lt_of_le hi hbound
  have hi_pos : (0 : ℝ) < (i.1 + 1 : ℝ) := by positivity
  have hmul := mul_lt_mul_of_pos_right hlt hi_pos
  have hsimp : C₁ / (i.1 + 1 : ℝ) * (∑ j : Fin N, |f j|) * (i.1 + 1 : ℝ) =
      C₁ * ∑ j : Fin N, |f j| := by field_simp [ne_of_gt hi_pos]
  have h2 := (lt_div_iff₀ ht).mpr (by linarith : (i.1 + 1 : ℝ) * t < C₁ * ∑ j : Fin N, |f j|)
  have hdiv : C₁ * (∑ j : Fin N, |f j|) / t = C₁ / t * ∑ j : Fin N, |f j| := by ring
  linarith

lemma calderonOp_weak22 {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (N : ℕ)
    (f : Fin N → ℝ) (t : ℝ) (ht : 0 < t) :
    Measure.count {i : Fin N | t < |calderonOp C₁ C₂ N f i|} ≤
      ENNReal.ofReal ((C₂ / t) ^ 2) * ∫⁻ j : Fin N, ENNReal.ofReal ((f j) ^ 2) ∂Measure.count := by
  have hlin : ∫⁻ j : Fin N, ENNReal.ofReal ((f j) ^ 2) ∂Measure.count =
      ENNReal.ofReal (∑ j : Fin N, (f j) ^ 2) := by
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg (f j)]
  rw [hlin, ← ENNReal.ofReal_mul (by positivity)]
  refine count_lt_index_bound (by positivity) fun i hi => ?_
  let a : ℝ := C₂ ^ 2 / (2 * C₁ ^ 2)
  have ha : 0 < a := by positivity
  have hi1 : (1 : ℝ) ≤ (i.1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i.1]
  have hi_pos : (0 : ℝ) < (i.1 : ℝ) + 1 := by linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin N => calderonKernel a i.1 j.1) f
  have hrow : ∑ j : Fin N, (calderonKernel a i.1 j.1) ^ 2 ≤ 2 * a / ((i.1 : ℝ) + 1) :=
    calderon_row_sq_sum_le ha hi1
  have hsq : (calderonOp C₁ C₂ N f i) ^ 2 ≤
      (C₂ ^ 2 / ((i.1 : ℝ) + 1)) * ∑ j : Fin N, (f j) ^ 2 := by
    unfold calderonOp; rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left
      (le_trans hcs (mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun j _ => sq_nonneg _)))
      (sq_nonneg C₁)
    have h2 : C₁ ^ 2 * (2 * a / ((i.1 : ℝ) + 1)) = C₂ ^ 2 / ((i.1 : ℝ) + 1) := by
      dsimp only [a]; field_simp [ne_of_gt hC₁, ne_of_gt hi_pos]
    calc C₁ ^ 2 * (∑ j : Fin N, calderonKernel a i.1 j.1 * f j) ^ 2
        ≤ C₁ ^ 2 * ((2 * a / ((i.1 : ℝ) + 1)) * ∑ j : Fin N, (f j) ^ 2) := h1
      _ = (C₁ ^ 2 * (2 * a / ((i.1 : ℝ) + 1))) * ∑ j : Fin N, (f j) ^ 2 := by ring
      _ = C₂ ^ 2 / ((i.1 : ℝ) + 1) * ∑ j : Fin N, (f j) ^ 2 := by rw [h2]
  have htsq : t ^ 2 < (calderonOp C₁ C₂ N f i) ^ 2 := by
    rw [← sq_abs (calderonOp C₁ C₂ N f i)]; exact pow_lt_pow_left₀ hi ht.le (by norm_num : 2 ≠ 0)
  have hlt := lt_of_lt_of_le htsq hsq
  have hmul := mul_lt_mul_of_pos_right hlt hi_pos
  have hsimp : C₂ ^ 2 / ((i.1 : ℝ) + 1) * (∑ j : Fin N, (f j) ^ 2) * ((i.1 : ℝ) + 1) =
      C₂ ^ 2 * ∑ j : Fin N, (f j) ^ 2 := by field_simp [ne_of_gt hi_pos]
  have h2 := (lt_div_iff₀ (sq_pos_of_pos ht)).mpr
    (by linarith : ((i.1 : ℝ) + 1) * t ^ 2 < C₂ ^ 2 * ∑ j : Fin N, (f j) ^ 2)
  have hdiv : C₂ ^ 2 * (∑ j : Fin N, (f j) ^ 2) / t ^ 2 = (C₂ / t) ^ 2 * ∑ j : Fin N, (f j) ^ 2 := by
    ring
  linarith

private lemma rpow_neg_two_thirds_ge_diff {u : ℝ} (hu : 0 < u) :
    3 * (u + 1) ^ (1 / 3 : ℝ) - 3 * u ^ (1 / 3 : ℝ) ≤ u ^ (-(2 / 3 : ℝ)) := by
  let x : ℝ := u ^ (1 / 3 : ℝ)
  let y : ℝ := (u + 1) ^ (1 / 3 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hu _
  have hy : 0 < y := Real.rpow_pos_of_pos (by linarith) _
  have hx3 : x ^ 3 = u := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hy3 : y ^ 3 = u + 1 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ u + 1)]; norm_num
  have hxy : x < y := Real.rpow_lt_rpow hu.le (by linarith) (by norm_num)
  have hdiff : (y - x) * (y ^ 2 + y * x + x ^ 2) = 1 := by
    linarith [hx3, hy3, show (y - x) * (y ^ 2 + y * x + x ^ 2) = y ^ 3 - x ^ 3 by ring]
  have hden : 3 * x ^ 2 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hden (by linarith : 0 ≤ y - x)
  have hx2_eq : u ^ (-(2 / 3 : ℝ)) = 1 / x ^ 2 := by
    dsimp only [x]
    rw [← Real.rpow_natCast (u ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le]
    norm_num
  rw [hx2_eq]
  exact (le_div_iff₀ (sq_pos_of_pos hx)).mpr (by linarith)

private lemma rpow_neg_five_thirds_ge_diff {u : ℝ} (hu : 0 < u) :
    (3 / 2 : ℝ) * (u ^ (-(2 / 3 : ℝ)) - (u + 1) ^ (-(2 / 3 : ℝ))) ≤ u ^ (-(5 / 3 : ℝ)) := by
  let x : ℝ := u ^ (1 / 3 : ℝ)
  let y : ℝ := (u + 1) ^ (1 / 3 : ℝ)
  have hx : 0 < x := Real.rpow_pos_of_pos hu _
  have hy : 0 < y := Real.rpow_pos_of_pos (by linarith) _
  have hx3 : x ^ 3 = u := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
  have hy3 : y ^ 3 = u + 1 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ u + 1)]; norm_num
  have hxy : x < y := Real.rpow_lt_rpow hu.le (by linarith) (by norm_num)
  have hdiff : (y - x) * (y ^ 2 + y * x + x ^ 2) = 1 := by
    linarith [hx3, hy3, show (y - x) * (y ^ 2 + y * x + x ^ 2) = y ^ 3 - x ^ 3 by ring]
  have hx2 : u ^ (-(2 / 3 : ℝ)) = 1 / x ^ 2 := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le]; norm_num
  have hy2 : (u + 1) ^ (-(2 / 3 : ℝ)) = 1 / y ^ 2 := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div, ← Real.rpow_neg (by linarith)]; norm_num
  have hx5 : u ^ (-(5 / 3 : ℝ)) = 1 / x ^ 5 := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le]; norm_num
  rw [hx2, hy2, hx5]
  have h1 : x ^ 3 * y ≤ x ^ 2 * y ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hxy.le (by positivity : (0 : ℝ) ≤ x ^ 2 * y)
    linarith
  have h2 : x ^ 4 ≤ x ^ 2 * y ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy.le 2) (sq_nonneg x)
    linarith
  have h3 : 3 * x ^ 2 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
  have h4 : 6 * x ^ 2 * y ^ 2 ≤ 2 * y ^ 2 * (y ^ 2 + y * x + x ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * y ^ 2)
    linarith
  have hpoly : 3 * x ^ 3 * (y + x) ≤ 2 * y ^ 2 * (y ^ 2 + y * x + x ^ 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpoly (by linarith : 0 ≤ y - x)
  have hrhs : (y - x) * (2 * y ^ 2 * (y ^ 2 + y * x + x ^ 2)) = 2 * y ^ 2 := by
    calc (y - x) * (2 * y ^ 2 * (y ^ 2 + y * x + x ^ 2))
        = 2 * y ^ 2 * ((y - x) * (y ^ 2 + y * x + x ^ 2)) := by ring
      _ = 2 * y ^ 2 := by rw [hdiff, mul_one]
  have hlhs : (y - x) * (3 * x ^ 3 * (y + x)) = 3 * (y ^ 2 - x ^ 2) * x ^ 3 := by ring
  have hmain : (3 / 2 : ℝ) * (y ^ 2 - x ^ 2) * x ^ 3 ≤ y ^ 2 := by linarith
  have hden_pos : 0 < x ^ 5 * y ^ 2 := by positivity
  rw [show (3 / 2 : ℝ) * (1 / x ^ 2 - 1 / y ^ 2) =
      ((3 / 2 : ℝ) * (y ^ 2 - x ^ 2) * x ^ 3) / (x ^ 5 * y ^ 2) by
        field_simp [ne_of_gt hx, ne_of_gt hy]]
  rw [show (1 : ℝ) / x ^ 5 = y ^ 2 / (x ^ 5 * y ^ 2) by field_simp [ne_of_gt hx, ne_of_gt hy]]
  exact div_le_div_of_nonneg_right hmain hden_pos.le

private lemma harmonic_sum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hprev := ih (by omega)
      rw [Finset.sum_range_succ]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hlog : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hn1_pos)] at h1
        have h2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by
          field_simp [ne_of_gt hn1_pos]; ring
        linarith
      push_cast; linarith

private lemma harmonic_Ico_ge_log_sub {K₀ K₁ : ℕ} (hK₀ : 1 ≤ K₀) (hK : K₀ ≤ K₁) :
    Real.log ((K₁ : ℝ) + 1) - Real.log (K₀ : ℝ) ≤
      ∑ k ∈ Finset.Ico K₀ (K₁ + 1), (1 : ℝ) / (k : ℝ) := by
  have hstep : ∀ n : ℕ, Real.log ((K₀ : ℝ) + (n : ℝ)) - Real.log (K₀ : ℝ) ≤
      ∑ k ∈ Finset.Ico K₀ (K₀ + n), (1 : ℝ) / (k : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show K₀ + (n + 1) = (K₀ + n) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right _ _)]
      have hkn_pos : (0 : ℝ) < (K₀ : ℝ) + (n : ℝ) := by
        have : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog : Real.log (((K₀ : ℝ) + (n : ℝ)) + 1) - Real.log ((K₀ : ℝ) + (n : ℝ)) ≤
          1 / ((K₀ : ℝ) + (n : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos
          (div_pos (by linarith : (0 : ℝ) < (K₀ : ℝ) + (n : ℝ) + 1) hkn_pos)
        rw [Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hkn_pos)] at h1
        have h2 : ((K₀ : ℝ) + (n : ℝ) + 1) / ((K₀ : ℝ) + (n : ℝ)) - 1 =
            1 / ((K₀ : ℝ) + (n : ℝ)) := by field_simp [ne_of_gt hkn_pos]; ring
        linarith
      push_cast
      rw [← add_assoc]
      linarith
  have h := hstep (K₁ + 1 - K₀)
  have heq : K₀ + (K₁ + 1 - K₀) = K₁ + 1 := by omega
  have heqR : (K₀ : ℝ) + ((K₁ + 1 - K₀ : ℕ) : ℝ) = (K₁ : ℝ) + 1 := by exact_mod_cast heq
  rw [heq, heqR] at h
  exact h

private lemma calderonOp_power_pointwise_lower {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    {N : ℕ} {i : Fin N}
    (_hlow : 1 ≤ (C₂ ^ 2 / (2 * C₁ ^ 2)) * ((i.1 : ℝ) + 1))
    (hhigh : (C₂ ^ 2 / (2 * C₁ ^ 2)) * ((i.1 : ℝ) + 1) ≤ (N : ℝ)) :
    let a : ℝ := C₂ ^ 2 / (2 * C₁ ^ 2)
    let k : ℝ := (i.1 : ℝ) + 1
    let f : Fin N → ℝ := fun j => ((j.1 : ℝ) + 1) ^ (-(2 / 3 : ℝ))
    C₁ * ((3 * (a * k) ^ (1 / 3 : ℝ) - 3) / k +
      (3 / 2 : ℝ) * a * ((a * k + 1) ^ (-(2 / 3 : ℝ)) - ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ)))) ≤
      calderonOp C₁ C₂ N f i := by
  intro a k f
  have ha : 0 < a := by positivity
  have hk : 0 < k := by positivity
  let J : ℕ := ⌊a * k⌋₊
  have hJ_le : (J : ℝ) ≤ a * k := Nat.floor_le (by positivity)
  have hJ_lt : a * k < (J : ℝ) + 1 := Nat.lt_floor_add_one (a * k)
  have hJ_leN : J ≤ N := Nat.floor_le_of_le hhigh
  have hsum_split : ∑ j : Fin N, calderonKernel a i.1 j.1 * f j =
      (∑ j ∈ Finset.range J, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ))) +
      (∑ j ∈ Finset.Ico J N, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ))) := by
    dsimp only [f]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ))),
      Finset.sum_range_add_sum_Ico _ hJ_leN]
  have hp1 : (3 * (a * k) ^ (1 / 3 : ℝ) - 3) / k ≤
      ∑ j ∈ Finset.range J, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
    have hterm : ∀ j ∈ Finset.range J,
        (3 * ((j : ℝ) + 2) ^ (1 / 3 : ℝ) - 3 * ((j : ℝ) + 1) ^ (1 / 3 : ℝ)) / k ≤
          calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      intro j hj
      have hjJ : (j : ℝ) + 1 ≤ a * k :=
        le_trans (by exact_mod_cast (Finset.mem_range.mp hj : j + 1 ≤ J)) hJ_le
      have hK : calderonKernel a i.1 j = 1 / k := by
        unfold calderonKernel
        refine min_eq_left ?_
        rw [div_le_div_iff₀ hk (by positivity : (0 : ℝ) < (j : ℝ) + 1)]; linarith
      rw [hK, show (1 : ℝ) / k = k⁻¹ from one_div k, div_eq_mul_inv, mul_comm k⁻¹]
      have hdiff := rpow_neg_two_thirds_ge_diff (by positivity : (0 : ℝ) < (j : ℝ) + 1)
      rw [show ((j : ℝ) + 1) + 1 = (j : ℝ) + 2 by ring] at hdiff
      exact mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr hk.le)
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.range n,
        (3 * ((j : ℝ) + 2) ^ (1 / 3 : ℝ) - 3 * ((j : ℝ) + 1) ^ (1 / 3 : ℝ)) =
        3 * ((n : ℝ) + 1) ^ (1 / 3 : ℝ) - 3 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]; ring
    have hsum_ge : (3 * ((J : ℝ) + 1) ^ (1 / 3 : ℝ) - 3) / k ≤
        ∑ j ∈ Finset.range J, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      calc (3 * ((J : ℝ) + 1) ^ (1 / 3 : ℝ) - 3) / k
          = (∑ j ∈ Finset.range J,
              (3 * ((j : ℝ) + 2) ^ (1 / 3 : ℝ) - 3 * ((j : ℝ) + 1) ^ (1 / 3 : ℝ))) / k := by
            rw [htele]
        _ = ∑ j ∈ Finset.range J,
              (3 * ((j : ℝ) + 2) ^ (1 / 3 : ℝ) - 3 * ((j : ℝ) + 1) ^ (1 / 3 : ℝ)) / k :=
            Finset.sum_div _ _ _
        _ ≤ ∑ j ∈ Finset.range J, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) :=
            Finset.sum_le_sum hterm
    have hmono := Real.rpow_le_rpow (by positivity) hJ_lt.le (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hdiv_le := div_le_div_of_nonneg_right (by linarith : 3 * (a * k) ^ (1 / 3 : ℝ) - 3 ≤
      3 * ((J : ℝ) + 1) ^ (1 / 3 : ℝ) - 3) hk.le
    linarith
  have hp2 : (3 / 2 : ℝ) * a * ((a * k + 1) ^ (-(2 / 3 : ℝ)) - ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ))) ≤
      ∑ j ∈ Finset.Ico J N, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
    have hterm : ∀ j ∈ Finset.Ico J N,
        (3 / 2 : ℝ) * a * (((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((j : ℝ) + 2) ^ (-(2 / 3 : ℝ))) ≤
          calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      intro j hj
      have hjJ : a * k < (j : ℝ) + 1 := by
        have h1 : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        linarith
      have hK : calderonKernel a i.1 j = a / ((j : ℝ) + 1) := by
        unfold calderonKernel
        refine min_eq_right ?_
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1) hk]; linarith
      have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hpow : (a / ((j : ℝ) + 1)) * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) =
          a * ((j : ℝ) + 1) ^ (-(5 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one ((j : ℝ) + 1), ← Real.rpow_add hj_pos]
        norm_num
      rw [hK, hpow]
      have hdiff := rpow_neg_five_thirds_ge_diff hj_pos
      rw [show ((j : ℝ) + 1) + 1 = (j : ℝ) + 2 by ring] at hdiff
      have hmul := mul_le_mul_of_nonneg_left hdiff ha.le
      linarith
    have htele : ∀ n : ℕ, ∑ j ∈ Finset.Ico J (J + n),
        (((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((j : ℝ) + 2) ^ (-(2 / 3 : ℝ))) =
        ((J : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((J : ℝ) + (n : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show J + (n + 1) = (J + n) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right _ _), ih]
        push_cast
        rw [show (J : ℝ) + ((n : ℝ) + 1) + 1 = (J : ℝ) + (n : ℝ) + 2 by ring]; ring
    have hN : N = J + (N - J) := by omega
    have hNR : (J : ℝ) + ((N - J : ℕ) : ℝ) + 1 = (N : ℝ) + 1 := by
      have : (J : ℝ) + ((N - J : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hN.symm
      linarith
    have hsum_ge : (3 / 2 : ℝ) * a * (((J : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ))) ≤
        ∑ j ∈ Finset.Ico J N, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      calc (3 / 2 : ℝ) * a * (((J : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ)))
          = (3 / 2 : ℝ) * a * ∑ j ∈ Finset.Ico J (J + (N - J)),
              (((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((j : ℝ) + 2) ^ (-(2 / 3 : ℝ))) := by
            rw [htele, hNR]
        _ = ∑ j ∈ Finset.Ico J N,
              (3 / 2 : ℝ) * a * (((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((j : ℝ) + 2) ^ (-(2 / 3 : ℝ))) := by
            rw [← hN, Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.Ico J N, calderonKernel a i.1 j * ((j : ℝ) + 1) ^ (-(2 / 3 : ℝ)) :=
            Finset.sum_le_sum hterm
    have hanti : (a * k + 1) ^ (-(2 / 3 : ℝ)) ≤ ((J : ℝ) + 1) ^ (-(2 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (a * k + 1) ^ (-(2 / 3 : ℝ)) - ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ)) ≤
        ((J : ℝ) + 1) ^ (-(2 / 3 : ℝ)) - ((N : ℝ) + 1) ^ (-(2 / 3 : ℝ))) (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * a)
    linarith
  unfold calderonOp
  rw [hsum_split]
  exact mul_le_mul_of_nonneg_left (by linarith) hC₁.le

/-- Clean isolated band estimate avoiding large-context simplex overhead:
if `a > 0, k > 0, δ ∈ (0, 1/4], m ≥ 2, 1/m ≤ δ/2, M = m³, M ≤ a k, M³ (a k) ≤ N + 1`, then
`(1 - δ) * (9/2) * a^(1/3) * k^(-2/3) ≤ (3(ak)^(1/3) - 3)/k + (3/2)a((ak+1)^(-2/3) - (N+1)^(-2/3))`. -/
private lemma calderon_band_scalar_est {a k δ m M N : ℝ}
    (ha : 0 < a) (hk : 0 < k) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hm2 : 2 ≤ m) (hminv : 1 / m ≤ δ / 2) (hMdef : M = m ^ 3)
    (hak_geM : M ≤ a * k) (hN1 : M ^ 3 * (a * k) ≤ N + 1) :
    (1 - δ) * ((9 / 2 : ℝ) * a ^ (1 / 3 : ℝ)) * k ^ (-(2 / 3 : ℝ)) ≤
      (3 * (a * k) ^ (1 / 3 : ℝ) - 3) / k +
      (3 / 2 : ℝ) * a * ((a * k + 1) ^ (-(2 / 3 : ℝ)) - (N + 1) ^ (-(2 / 3 : ℝ))) := by
  have hm_pos : 0 < m := by linarith
  have hM_ge8 : 8 ≤ M := by
    have : (2 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm2 3
    linarith
  have hM_pos : 0 < M := by linarith
  have hak_pos : 0 < a * k := by linarith
  -- `(a * k)^(-1/3) ≤ 1 / m ≤ δ / 2`.
  have hM13 : (a * k) ^ (-(1 / 3 : ℝ)) ≤ 1 / m := by
    have h1 := Real.rpow_le_rpow_of_nonpos hM_pos hak_geM (by norm_num : -(1 / 3 : ℝ) ≤ 0)
    have h2 : M ^ (-(1 / 3 : ℝ)) = 1 / m := by
      rw [hMdef, ← Real.rpow_natCast m 3, ← Real.rpow_mul hm_pos.le]
      norm_num; rw [Real.rpow_neg_one]
    linarith
  -- Term A: `(3(ak)^(1/3) - 3) / k ≥ 3(1 - δ/2) a^(1/3) k^(-2/3)`.
  have hA : 3 * (1 - δ / 2) * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) ≤
      (3 * (a * k) ^ (1 / 3 : ℝ) - 3) / k := by
    have h1 : (a * k) ^ (1 / 3 : ℝ) / k = a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) := by
      rw [Real.mul_rpow ha.le hk.le, mul_div_assoc]
      congr 1
      rw [div_eq_mul_inv, ← Real.rpow_neg_one k, ← Real.rpow_add hk]; norm_num
    have h2 : (a * k) ^ (-(1 / 3 : ℝ)) * (a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ))) = 1 / k := by
      rw [Real.mul_rpow ha.le hk.le]
      calc (a ^ (-(1 / 3 : ℝ)) * k ^ (-(1 / 3 : ℝ))) * (a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)))
          = (a ^ (-(1 / 3 : ℝ)) * a ^ (1 / 3 : ℝ)) * (k ^ (-(1 / 3 : ℝ)) * k ^ (-(2 / 3 : ℝ))) := by ring
        _ = a ^ (-(1 / 3 : ℝ) + 1 / 3) * k ^ (-(1 / 3 : ℝ) + -(2 / 3 : ℝ)) := by
            rw [← Real.rpow_add ha, ← Real.rpow_add hk]
        _ = 1 / k := by norm_num; rw [Real.rpow_neg_one]
    have hfact : (3 * (a * k) ^ (1 / 3 : ℝ) - 3) / k =
        3 * (1 - (a * k) ^ (-(1 / 3 : ℝ))) * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) := by
      have hdiv : (3 * (a * k) ^ (1 / 3 : ℝ) - 3) / k =
          3 * ((a * k) ^ (1 / 3 : ℝ) / k) - 3 * (1 / k) := by ring
      rw [hdiv, h1, ← h2]; ring
    rw [hfact]
    have hcoef : 1 - δ / 2 ≤ 1 - (a * k) ^ (-(1 / 3 : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ 3 * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)))
    linarith
  -- Term B: `(a k + 1)^(-2/3) ≥ (1 - δ/2) (a k)^(-2/3)`.
  have hB_est : (1 - δ / 2) * (a * k) ^ (-(2 / 3 : ℝ)) ≤ (a * k + 1) ^ (-(2 / 3 : ℝ)) := by
    have hstep1 : a * k + 1 ≤ (1 + 1 / M) * (a * k) := by
      have h1 : 1 ≤ (1 / M) * (a * k) := by
        rw [one_div, inv_mul_eq_div, one_le_div hM_pos]; exact hak_geM
      linarith
    have h1M : 1 - δ / 2 ≤ (1 + 1 / M) ^ (-(2 / 3 : ℝ)) := by
      have hδ2 : 0 < 1 - δ / 2 := by linarith
      have h1M_pos : 0 < 1 + 1 / M := by positivity
      have hinvM : 1 / M ≤ δ / 8 := by
        have h1 : 1 / M = (1 / m) ^ 3 := by rw [hMdef]; ring
        have h2 : (1 / m) ^ 3 ≤ (δ / 2) ^ 3 := pow_le_pow_left₀ (by positivity) hminv 3
        have h3 : (δ / 2) ^ 3 ≤ δ / 8 := by
          have : δ ^ 2 ≤ 1 := by nlinarith
          nlinarith
        linarith
      have hsq : (1 + 1 / M) ^ 2 ≤ 1 + 3 * δ / 8 := by
        have h1 : (1 / M) ^ 2 ≤ (δ / 8) ^ 2 := pow_le_pow_left₀ (by positivity) hinvM 2
        nlinarith [sq_nonneg δ]
      have hcub : (1 - δ / 2) ^ 3 ≤ 1 - δ := by nlinarith [sq_nonneg δ]
      have hpow3 : (1 - δ / 2) ^ 3 * (1 + 1 / M) ^ 2 ≤ 1 := by
        have hmul := mul_le_mul hcub hsq (by positivity) (by linarith)
        nlinarith [sq_nonneg δ]
      have hstep := Real.rpow_le_rpow (by positivity) hpow3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (1 - δ / 2) 3, ← Real.rpow_mul hδ2.le,
        ← Real.rpow_natCast (1 + 1 / M) 2, ← Real.rpow_mul h1M_pos.le] at hstep
      norm_num at hstep
      have h1M_pos' : 0 < 1 + M⁻¹ := by rwa [one_div] at h1M_pos
      have hdiv := (le_div_iff₀ (Real.rpow_pos_of_pos h1M_pos' (2 / 3 : ℝ))).mpr hstep
      rw [one_div, ← Real.rpow_neg h1M_pos'.le] at hdiv
      simpa [one_div] using hdiv
    have hanti := Real.rpow_le_rpow_of_nonpos (by positivity) hstep1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) hak_pos.le] at hanti
    exact le_trans (mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg hak_pos.le _)) hanti
  -- Term C: `(N + 1)^(-2/3) ≤ (δ/2) (a k)^(-2/3)`.
  have hC_est : (N + 1) ^ (-(2 / 3 : ℝ)) ≤ (δ / 2) * (a * k) ^ (-(2 / 3 : ℝ)) := by
    have hanti := Real.rpow_le_rpow_of_nonpos (by positivity) hN1 (by norm_num : -(2 / 3 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by positivity) hak_pos.le] at hanti
    have hM2 : (M ^ 3) ^ (-(2 / 3 : ℝ)) ≤ δ / 2 := by
      have h1 : (M ^ 3) ^ (-(2 / 3 : ℝ)) = 1 / M ^ 2 := by
        rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le]
        norm_num
      have h2 : 1 / M ^ 2 ≤ 1 / m := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hM_pos) hm_pos]
        have hle : m ≤ M := by
          have : m * 1 ≤ m * m ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hm_pos.le
          linarith [show m * m ^ 2 = m ^ 3 by ring]
        have : M ≤ M ^ 2 := by nlinarith
        linarith
      linarith
    exact le_trans hanti (mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hak_pos.le _))
  -- Combine A, B, C.
  have ha_pow : a * (a * k) ^ (-(2 / 3 : ℝ)) = a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) := by
    rw [Real.mul_rpow ha.le hk.le, ← mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]; norm_num
  have hBC : (3 / 2 : ℝ) * (1 - δ) * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) ≤
      (3 / 2 : ℝ) * a * ((a * k + 1) ^ (-(2 / 3 : ℝ)) - (N + 1) ^ (-(2 / 3 : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (1 - δ) * (a * k) ^ (-(2 / 3 : ℝ)) ≤
        (a * k + 1) ^ (-(2 / 3 : ℝ)) - (N + 1) ^ (-(2 / 3 : ℝ)))
      (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * a)
    calc (3 / 2 : ℝ) * (1 - δ) * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ))
        = (3 / 2 : ℝ) * (1 - δ) * (a * (a * k) ^ (-(2 / 3 : ℝ))) := by rw [ha_pow]; ring
      _ = (3 / 2 : ℝ) * a * ((1 - δ) * (a * k) ^ (-(2 / 3 : ℝ))) := by ring
      _ ≤ (3 / 2 : ℝ) * a * ((a * k + 1) ^ (-(2 / 3 : ℝ)) - (N + 1) ^ (-(2 / 3 : ℝ))) := hmul
  have hA' : 3 * (1 - δ) * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) ≤
      3 * (1 - δ / 2) * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1 - δ / 2)
      (by positivity : 0 ≤ 3 * a ^ (1 / 3 : ℝ) * k ^ (-(2 / 3 : ℝ)))
    linarith
  linarith

/-- Constructive linear Calderón operator lower bound on `(Fin N, Measure.count)`:
for every `C₁ > 0`, `C₂ > 0`, and `ε > 0`, there exist `N ≥ 1` and an explicit nonzero
finite-norm input `f : Fin N → ℝ` such that `calderonOp C₁ C₂ N` is linear, satisfies exact
weak-`(1, 1)` bound `C₁` and exact weak-`(2, 2)` bound `C₂`, and attains `L^{3/2}` ratio strictly
above `((729 / 16)^(1/3) - ε) * C₁^(1/3) * C₂^(2/3)`. -/
theorem marcinkiewicz_calderon_linear_lower_bound
    {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) :
    ∃ (N : ℕ) (f : Fin N → ℝ),
      0 < N ∧
      (∀ g h i, calderonOp C₁ C₂ N (g + h) i = calderonOp C₁ C₂ N g i + calderonOp C₁ C₂ N h i) ∧
      (∀ c g i, calderonOp C₁ C₂ N (c • g) i = c * calderonOp C₁ C₂ N g i) ∧
      (∀ g : Fin N → ℝ, ∀ t : ℝ, 0 < t →
        Measure.count {i : Fin N | t < |calderonOp C₁ C₂ N g i|} ≤
          ENNReal.ofReal (C₁ / t) * ∫⁻ j : Fin N, ENNReal.ofReal |g j| ∂Measure.count) ∧
      (∀ g : Fin N → ℝ, ∀ t : ℝ, 0 < t →
        Measure.count {i : Fin N | t < |calderonOp C₁ C₂ N g i|} ≤
          ENNReal.ofReal ((C₂ / t) ^ 2) * ∫⁻ j : Fin N, ENNReal.ofReal ((g j) ^ 2) ∂Measure.count) ∧
      0 < eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count ∧
      eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count ≠ ∞ ∧
      ENNReal.ofReal ((((729 / 16 : ℝ) ^ (1 / 3 : ℝ)) - ε) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count <
      eLpNorm (calderonOp C₁ C₂ N f) (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count := by
  let a : ℝ := C₂ ^ 2 / (2 * C₁ ^ 2)
  have ha : 0 < a := by positivity
  let K : ℝ := (729 / 16 : ℝ) ^ (1 / 3 : ℝ)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  have hK_eq : C₁ * ((9 / 2 : ℝ) * a ^ (1 / 3 : ℝ)) = K * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by
    have hcube : (C₁ * ((9 / 2 : ℝ) * a ^ (1 / 3 : ℝ))) ^ 3 =
        (K * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3 := by
      have ha3 : (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
      have hK3 : K ^ 3 = 729 / 16 := by
        dsimp only [K]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 729 / 16)]; norm_num
      have hC13 : (C₁ ^ (1 / 3 : ℝ)) ^ 3 = C₁ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₁.le]; norm_num
      have hC23 : (C₂ ^ (2 / 3 : ℝ)) ^ 3 = C₂ ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₂.le]; norm_num
      rw [mul_pow, mul_pow, mul_pow, mul_pow, ha3, hK3, hC13, hC23]
      dsimp only [a]; field_simp [ne_of_gt hC₁]; norm_num
    have h13 := congrArg (fun x : ℝ => x ^ (1 / 3 : ℝ)) hcube
    have hl : ((C₁ * ((9 / 2 : ℝ) * a ^ (1 / 3 : ℝ))) ^ 3) ^ (1 / 3 : ℝ) =
        C₁ * ((9 / 2 : ℝ) * a ^ (1 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hr : ((K * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) ^ 3) ^ (1 / 3 : ℝ) =
        K * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hl, hr] at h13
    exact h13
  let δ : ℝ := min (1 / 4 : ℝ) (ε / (4 * K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_eps : 4 * δ * K ≤ ε := by
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K)).mp (min_le_right (1 / 4 : ℝ) (ε / (4 * K)))
    linarith
  let m : ℕ := max 2 (⌈2 / δ⌉₊ + 1)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left 2 _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_inv : 1 / (m : ℝ) ≤ δ / 2 := by
    have h1 : 2 / δ < (m : ℝ) := by
      have hceil : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hleR : (⌈2 / δ⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (le_max_right 2 _)
      linarith
    have h2 : 2 < δ * (m : ℝ) := by rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let M : ℝ := (m : ℝ) ^ 3
  have hM_ge8 : 8 ≤ M := by
    have h : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm_ge2 3
    dsimp only [M]; linarith
  let K₀ : ℕ := max 1 (⌈M / a⌉₊)
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have haK₀ : M ≤ a * (K₀ : ℝ) := by
    have h1 : M / a ≤ (K₀ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rwa [div_le_iff₀ ha, mul_comm] at h1
  let cscale : ℝ := max 1 (M ^ 3 * a)
  have hcscale_ge1 : 1 ≤ cscale := le_max_left _ _
  let B : ℝ := (1 + Real.log (cscale + 1) + Real.log (K₀ : ℝ)) / δ + 1
  let K₁ : ℕ := max K₀ (⌈Real.exp B⌉₊ + 1)
  have hK₀_le_K₁ : K₀ ≤ K₁ := le_max_left _ _
  let N : ℕ := max K₁ (⌈cscale * (K₁ : ℝ)⌉₊)
  have hK₁_le_N : K₁ ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by omega
  have hN_ge : M ^ 3 * a * (K₁ : ℝ) ≤ (N : ℝ) := by
    have h1 : M ^ 3 * a * (K₁ : ℝ) ≤ cscale * (K₁ : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
    have h2 : cscale * (K₁ : ℝ) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right K₁ _)
    linarith
  have hN_le : (N : ℝ) ≤ (cscale + 1) * (K₁ : ℝ) := by
    have hK1_ge1 : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast (le_trans hK₀_ge1 hK₀_le_K₁)
    have h1 : (K₁ : ℝ) ≤ (cscale + 1) * (K₁ : ℝ) := by nlinarith
    have h2 : (⌈cscale * (K₁ : ℝ)⌉₊ : ℝ) ≤ (cscale + 1) * (K₁ : ℝ) := by
      have hceil : (⌈cscale * (K₁ : ℝ)⌉₊ : ℝ) < cscale * (K₁ : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      nlinarith
    have hmax : (N : ℝ) = max (K₁ : ℝ) (⌈cscale * (K₁ : ℝ)⌉₊ : ℝ) := by
      dsimp only [N]; push_cast; rfl
    rw [hmax]; exact max_le h1 h2
  let f : Fin N → ℝ := fun j => ((j.1 : ℝ) + 1) ^ (-(2 / 3 : ℝ))
  have hp_ne0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := by simp [ENNReal.ofReal_eq_zero]
  have hp_netop : ENNReal.ofReal (3 / 2 : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (3 / 2 : ℝ)).toReal = 3 / 2 :=
    ENNReal.toReal_ofReal (by norm_num)
  have heLp_fin : ∀ g : Fin N → ℝ,
      eLpNorm g (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count =
        ENNReal.ofReal ((∑ j : Fin N, |g j| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)) := by
    intro g
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop
      (Measurable.of_discrete).aestronglyMeasurable, hp_toReal]
    have h23 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
    rw [h23, lintegral_count, tsum_fintype]
    have hrew : ∑ j : Fin N, ‖g j‖ₑ ^ (3 / 2 : ℝ) =
        ENNReal.ofReal (∑ j : Fin N, |g j| ^ (3 / 2 : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    rw [hrew, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)]
  have hf_sum_eq : ∑ j : Fin N, |f j| ^ (3 / 2 : ℝ) =
      ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
    dsimp only [f]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => |((j : ℝ) + 1) ^ (-(2 / 3 : ℝ))| ^ (3 / 2 : ℝ))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [abs_of_pos (Real.rpow_pos_of_pos hj _), ← Real.rpow_mul hj.le,
      show -(2 / 3 : ℝ) * (3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hf_sum_pos : 0 < ∑ j : Fin N, |f j| ^ (3 / 2 : ℝ) := by
    rw [hf_sum_eq]
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr hN_pos
    have h1 : (0 : ℝ) < (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) := by norm_num
    exact lt_of_lt_of_le h1 (Finset.single_le_sum
      (f := fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) (fun j _ => by positivity) h0)
  have hf_eLp_pos : 0 < eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count := by
    rw [heLp_fin]; exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hf_sum_pos _)
  have hf_eLp_ne_top : eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count ≠ ∞ := by
    rw [heLp_fin]; exact ENNReal.ofReal_ne_top
  let R : ℝ := K * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)
  have hR_pos : 0 < R := by positivity
  have hpt_band : ∀ i : Fin N, K₀ ≤ i.1 + 1 → i.1 + 1 ≤ K₁ →
      (1 - δ) * R * ((i.1 : ℝ) + 1) ^ (-(2 / 3 : ℝ)) ≤ calderonOp C₁ C₂ N f i := by
    intro i hi_lo hi_hi
    let k : ℝ := (i.1 : ℝ) + 1
    have hk_ge_K₀ : (K₀ : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hi_lo
    have hk_le_K₁ : k ≤ (K₁ : ℝ) := by dsimp only [k]; exact_mod_cast hi_hi
    have hk_pos : 0 < k := lt_of_lt_of_le hK₀_pos hk_ge_K₀
    have hak_geM : M ≤ a * k := le_trans haK₀ (mul_le_mul_of_nonneg_left hk_ge_K₀ ha.le)
    have hM3_ge1 : (1 : ℝ) ≤ M ^ 3 := by
      have : (1 : ℝ) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      linarith
    have hak_leN : a * k ≤ (N : ℝ) := by
      have h1 : a * k ≤ a * (K₁ : ℝ) := mul_le_mul_of_nonneg_left hk_le_K₁ ha.le
      have h2 : a * (K₁ : ℝ) ≤ M ^ 3 * (a * (K₁ : ℝ)) :=
        le_mul_of_one_le_left (mul_nonneg ha.le (Nat.cast_nonneg _)) hM3_ge1
      linarith
    have hN1 : M ^ 3 * (a * k) ≤ (N : ℝ) + 1 := by
      have h1 : M ^ 3 * (a * k) ≤ M ^ 3 * a * (K₁ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk_le_K₁ (by positivity : 0 ≤ M ^ 3 * a)
        linarith
      linarith
    have hraw := calderonOp_power_pointwise_lower hC₁ hC₂ (by linarith : 1 ≤ a * k) hak_leN
    have hsc := calderon_band_scalar_est ha hk_pos hδ_pos hδ_le4 hm_ge2 hm_inv rfl hak_geM hN1
    have hmul := mul_le_mul_of_nonneg_left hsc hC₁.le
    have hlhs : (1 - δ) * R * k ^ (-(2 / 3 : ℝ)) =
        C₁ * ((1 - δ) * ((9 / 2 : ℝ) * a ^ (1 / 3 : ℝ)) * k ^ (-(2 / 3 : ℝ))) := by
      dsimp only [R]; rw [← hK_eq]; ring
    linarith
  have hband_sum :
      ((1 - δ) * R) ^ (3 / 2 : ℝ) * (Real.log ((K₁ : ℝ) + 1) - Real.log (K₀ : ℝ)) ≤
        ∑ i : Fin N, |calderonOp C₁ C₂ N f i| ^ (3 / 2 : ℝ) := by
    let S : Finset (Fin N) := Finset.univ.filter (fun i => K₀ ≤ i.1 + 1 ∧ i.1 + 1 ≤ K₁)
    have hle1 : ∑ i ∈ S, |calderonOp C₁ C₂ N f i| ^ (3 / 2 : ℝ) ≤
        ∑ i : Fin N, |calderonOp C₁ C₂ N f i| ^ (3 / 2 : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _
    have hle2 : ∑ i ∈ S, ((1 - δ) * R) ^ (3 / 2 : ℝ) * (1 / ((i.1 : ℝ) + 1)) ≤
        ∑ i ∈ S, |calderonOp C₁ C₂ N f i| ^ (3 / 2 : ℝ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hmem := (Finset.mem_filter.mp hi).2
      have hnn : 0 ≤ (1 - δ) * R * ((i.1 : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
        have : 0 ≤ 1 - δ := by linarith
        positivity
      have habs := le_trans (hpt_band i hmem.1 hmem.2) (le_abs_self _)
      have hpow := Real.rpow_le_rpow hnn habs (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow (mul_nonneg (by linarith) hR_pos.le)
        (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (i.1 : ℝ) + 1)] at hpow
      norm_num at hpow
      rw [Real.rpow_neg_one] at hpow
      rwa [one_div]
    have hS_harm : ∑ i ∈ S, (1 : ℝ) / ((i.1 : ℝ) + 1) =
        ∑ k ∈ Finset.Ico K₀ (K₁ + 1), (1 : ℝ) / (k : ℝ) := by
      refine Finset.sum_bij (fun (i : Fin N) _ => i.1 + 1) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2.1, by have := (Finset.mem_filter.mp hi).2.2; omega⟩
      · intro i₁ _ i₂ _ heq; ext; omega
      · intro k hk
        have hmk := Finset.mem_Ico.mp hk
        refine ⟨⟨k - 1, by have := hK₁_le_N; omega⟩, ?_, by dsimp only; omega⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, by omega⟩
      · intro i _; push_cast; rfl
    rw [← Finset.mul_sum, hS_harm] at hle2
    have h1d_nn : 0 ≤ 1 - δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left (harmonic_Ico_ge_log_sub hK₀_ge1 hK₀_le_K₁)
      (Real.rpow_nonneg (mul_nonneg h1d_nn hR_pos.le) (3 / 2 : ℝ))
    exact le_trans hmul (le_trans hle2 hle1)
  have hlog_ratio : (1 - δ) * (1 + Real.log (N : ℝ)) ≤
      Real.log ((K₁ : ℝ) + 1) - Real.log (K₀ : ℝ) := by
    have hK1_pos : (0 : ℝ) < (K₁ : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < K₀) hK₀_le_K₁)
    have hK1_gt : Real.exp B < (K₁ : ℝ) := by
      have h1 : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.exp B⌉₊ : ℝ) + 1 ≤ (K₁ : ℝ) := by exact_mod_cast le_max_right K₀ _
      linarith
    have hlogK1 : B < Real.log (K₁ : ℝ) := by
      rw [← Real.log_exp B]; exact Real.log_lt_log (Real.exp_pos B) hK1_gt
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (cscale + 1) + Real.log (K₁ : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hN_pos) hN_le
      rwa [Real.log_mul (by linarith) (ne_of_gt hK1_pos)] at h1
    have hlogK1_le := Real.log_le_log hK1_pos (by linarith : (K₁ : ℝ) ≤ (K₁ : ℝ) + 1)
    have hB_mul : 1 + Real.log (cscale + 1) + Real.log (K₀ : ℝ) < δ * Real.log (K₁ : ℝ) := by
      have h1 : (1 + Real.log (cscale + 1) + Real.log (K₀ : ℝ)) / δ < Real.log (K₁ : ℝ) := by
        dsimp only [B] at hlogK1; linarith
      rwa [div_lt_iff₀ hδ_pos, mul_comm] at h1
    have h1_nonneg : 0 ≤ 1 + Real.log (cscale + 1) := by
      have : 0 ≤ Real.log (cscale + 1) := Real.log_nonneg (by linarith)
      linarith
    have hmul_d : 0 ≤ δ * (1 + Real.log (cscale + 1)) := mul_nonneg hδ_pos.le h1_nonneg
    have hstep1 : (1 - δ) * (1 + Real.log (N : ℝ)) ≤
        (1 - δ) * (1 + Real.log (cscale + 1) + Real.log (K₁ : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hfinal_sum : ((1 - δ) ^ 2 * R) ^ (3 / 2 : ℝ) * (∑ j : Fin N, |f j| ^ (3 / 2 : ℝ)) <
      ∑ i : Fin N, |calderonOp C₁ C₂ N f i| ^ (3 / 2 : ℝ) := by
    have h1 : ∑ j : Fin N, |f j| ^ (3 / 2 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      rw [hf_sum_eq]; exact harmonic_sum_le_one_add_log hN_pos
    have h1d : 0 < 1 - δ := by linarith
    have hpow_lt : ((1 - δ) ^ 2 * R) ^ (3 / 2 : ℝ) < ((1 - δ) * R) ^ (3 / 2 : ℝ) * (1 - δ) := by
      have h1d_lt1 : (1 - δ) ^ (1 / 2 : ℝ) < 1 := by
        conv_rhs => rw [← Real.one_rpow (1 / 2 : ℝ)]
        exact Real.rpow_lt_rpow h1d.le (by linarith : 1 - δ < 1) (by norm_num : (0 : ℝ) < 1 / 2)
      have hlhs : ((1 - δ) ^ 2 * R) ^ (3 / 2 : ℝ) =
          ((1 - δ) * R) ^ (3 / 2 : ℝ) * (1 - δ) * (1 - δ) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (sq_nonneg _) hR_pos.le, Real.mul_rpow h1d.le hR_pos.le,
          ← Real.rpow_natCast (1 - δ) 2, ← Real.rpow_mul h1d.le]
        have heq : (1 - δ) ^ ((2 : ℝ) * (3 / 2 : ℝ)) =
            (1 - δ) ^ (3 / 2 : ℝ) * (1 - δ) * (1 - δ) ^ (1 / 2 : ℝ) := by
          conv_rhs => lhs; rhs; rw [← Real.rpow_one (1 - δ)]
          rw [← Real.rpow_add h1d, ← Real.rpow_add h1d]; norm_num
        norm_cast at *; rw [heq]; ring
      rw [hlhs]
      have hpos : 0 < ((1 - δ) * R) ^ (3 / 2 : ℝ) * (1 - δ) := by positivity
      have := mul_lt_mul_of_pos_left h1d_lt1 hpos
      linarith
    have hmul_strict := mul_lt_mul_of_pos_right hpow_lt hf_sum_pos
    have hle_N := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ ((1 - δ) * R) ^ (3 / 2 : ℝ) * (1 - δ))
    have hle_log := mul_le_mul_of_nonneg_left hlog_ratio
      (by positivity : 0 ≤ ((1 - δ) * R) ^ (3 / 2 : ℝ))
    linarith
  have hcoef_le : (K - ε) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) ≤ (1 - δ) ^ 2 * R := by
    have h1 : K - ε ≤ (1 - δ) ^ 2 * K := by
      have : (1 - δ) ^ 2 * K = K - 2 * δ * K + δ ^ 2 * K := by ring
      have hnn : 0 ≤ δ ^ 2 * K := by positivity
      linarith
    dsimp only [R]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ))
    linarith
  have hstrict_eLp :
      ENNReal.ofReal ((K - ε) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ)) *
        eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count <
      eLpNorm (calderonOp C₁ C₂ N f) (ENNReal.ofReal (3 / 2 : ℝ)) Measure.count := by
    rw [heLp_fin f, heLp_fin (calderonOp C₁ C₂ N f)]
    have h1d : 0 < 1 - δ := by linarith
    have hpow23 := Real.rpow_lt_rpow (by positivity) hfinal_sum (by norm_num : (0 : ℝ) < 2 / 3)
    rw [Real.mul_rpow (by positivity) hf_sum_pos.le,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (1 - δ) ^ 2 * R)] at hpow23
    norm_num at hpow23
    have hle_real : (K - ε) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) *
          (∑ j : Fin N, |f j| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) <
        (∑ i : Fin N, |calderonOp C₁ C₂ N f i| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hf_sum_pos.le (2 / 3 : ℝ))
      linarith
    by_cases hneg : (K - ε) * C₁ ^ (1 / 3 : ℝ) * C₂ ^ (2 / 3 : ℝ) ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hneg, zero_mul]
      exact ENNReal.ofReal_pos.mpr (lt_of_le_of_lt (by positivity) hpow23)
    · push Not at hneg
      rw [← ENNReal.ofReal_mul hneg.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hpow23)).mpr hle_real
  exact ⟨N, f, hN_pos, calderonOp_add C₁ C₂ N, fun c g i => calderonOp_smul C₁ C₂ c N g i,
    calderonOp_weak11 hC₁ N, calderonOp_weak22 hC₁ hC₂ N,
    hf_eLp_pos, hf_eLp_ne_top, hstrict_eLp⟩

end MorpheusNS17
