-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

namespace MorpheusSGI21

@[expose] public section

/-- Deleted row-sum radius `r_i(A) = ∑_{k ≠ i} ‖A i k‖` for any square complex matrix `A`. -/
public noncomputable def deletedRowSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖A i k‖

/-- Geršgorin disk union containment predicate `z ∈ G(A)`. -/
public def memGersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i : n, ‖z - A i i‖ ≤ deletedRowSum A i

/-- Brauer oval-of-Cassini union containment predicate `z ∈ K(A)`. -/
public def memBrauer {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i j : n, i ≠ j ∧ ‖z - A i i‖ * ‖z - A j j‖ ≤ deletedRowSum A i * deletedRowSum A j

/-- Concrete 3×3 tridiagonal matrix witnessing strict Brauer sharpening `K(M) ⊊ G(M)` at `z = 5`. -/
public def brauerWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 4, 1; 0, 1, 0]

/-- Concrete 3×3 directed 3-cycle matrix witnessing strict Brualdi sharpening `B(A) ⊊ K(A)` at `z = 1`. -/
public def brualdiCycleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 4]

/-- Concrete 3×3 reducible block-diagonal matrix witnessing Axis 1 sharpness of weak irreducibility. -/
public def reducibleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![5, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Helper: if `a * b ≤ c * d` with nonnegative reals `a, b, c, d ≥ 0`, then `a ≤ c ∨ b ≤ d`. -/
public theorem real_mul_le_implies_or_le {a b c d : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a * b ≤ c * d) :
    a ≤ c ∨ b ≤ d := by
  by_contra hnot
  push Not at hnot
  have hlt : c * d < a * b := by
    nlinarith
  linarith

/-- Helper: strict inequality of finite products on a nonempty Finset when `0 ≤ f i < g i` for all `i`. -/
public theorem finset_prod_lt_prod_nonneg {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a < g a := hfg a (Finset.mem_insert_self a t)
    have hga : 0 < g a := lt_of_le_of_lt hfa hfga
    by_cases ht : t.Nonempty
    · have hih := ih ht
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hpt : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hgt : 0 < ∏ i ∈ t, g i := lt_of_le_of_lt hpt hih
      calc
        f a * ∏ i ∈ t, f i ≤ g a * ∏ i ∈ t, f i := mul_le_mul_of_nonneg_right (le_of_lt hfga) hpt
        _ < g a * ∏ i ∈ t, g i := mul_lt_mul_of_pos_left hih hga
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, Finset.prod_empty,
          mul_one, mul_one]
      exact hfga

/-- Theorem 1 (Universal Brauer ⊆ Geršgorin Containment & Strict `K(M) ⊊ G(M)` Witness):
    For every finite index type `n`, matrix `A : Matrix n n ℂ`, and `z : ℂ`,
    containment in Brauer's ovals `K(A)` implies containment in Geršgorin's disks `G(A)`;
    moreover `z = 5` lies in `G(brauerWitnessMat)` yet strictly outside `K(brauerWitnessMat)`. -/
public theorem brauer_oval_subset_gersgorin_and_strict_sharpening :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ),
      memBrauer A z → memGersgorin A z)
    ∧ (memGersgorin brauerWitnessMat (5 : ℂ) ∧ ¬ memBrauer brauerWitnessMat (5 : ℂ)) := by
  constructor
  · intro n _ _ A z ⟨i, j, _, hij⟩
    have hdi : 0 ≤ ‖z - A i i‖ := norm_nonneg _
    have hdj : 0 ≤ ‖z - A j j‖ := norm_nonneg _
    have hri : 0 ≤ deletedRowSum A i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hrj : 0 ≤ deletedRowSum A j := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    rcases real_mul_le_implies_or_le hdi hdj hri hrj hij with hi | hj
    · exact ⟨i, hi⟩
    · exact ⟨j, hj⟩
  · have hr0 : deletedRowSum brauerWitnessMat 0 = 1 := by
      simp [deletedRowSum, brauerWitnessMat, Fin.sum_univ_three]
    have hr1 : deletedRowSum brauerWitnessMat 1 = 2 := by
      simp [deletedRowSum, brauerWitnessMat, Fin.sum_univ_three]
      norm_num
    have hr2 : deletedRowSum brauerWitnessMat 2 = 1 := by
      simp [deletedRowSum, brauerWitnessMat, Fin.sum_univ_three]
    have hd0 : ‖(5 : ℂ) - brauerWitnessMat 0 0‖ = 5 := by
      simp [brauerWitnessMat]
    have hd1 : ‖(5 : ℂ) - brauerWitnessMat 1 1‖ = 1 := by
      simp [brauerWitnessMat]
      norm_num
    have hd2 : ‖(5 : ℂ) - brauerWitnessMat 2 2‖ = 5 := by
      simp [brauerWitnessMat]
    constructor
    · refine ⟨1, ?_⟩
      rw [hd1, hr1]
      norm_num
    · rintro ⟨i, j, hij, hle⟩
      have hnorm : ∀ k : Fin 3,
          (k = 0 ∧ ‖(5 : ℂ) - brauerWitnessMat k k‖ = 5 ∧ deletedRowSum brauerWitnessMat k = 1)
          ∨ (k = 1 ∧ ‖(5 : ℂ) - brauerWitnessMat k k‖ = 1 ∧ deletedRowSum brauerWitnessMat k = 2)
          ∨ (k = 2 ∧ ‖(5 : ℂ) - brauerWitnessMat k k‖ = 5 ∧ deletedRowSum brauerWitnessMat k = 1) := by
        intro k
        fin_cases k
        · left; exact ⟨rfl, hd0, hr0⟩
        · right; left; exact ⟨rfl, hd1, hr1⟩
        · right; right; exact ⟨rfl, hd2, hr2⟩
      rcases hnorm i with ⟨rfl, hdi, hri⟩ | ⟨rfl, hdi, hri⟩ | ⟨rfl, hdi, hri⟩ <;>
        rcases hnorm j with ⟨rfl, hdj, hrj⟩ | ⟨rfl, hdj, hrj⟩ | ⟨rfl, hdj, hrj⟩
      · exact hij rfl
      · rw [hdi, hdj, hri, hrj] at hle; norm_num at hle
      · rw [hdi, hdj, hri, hrj] at hle; norm_num at hle
      · rw [hdi, hdj, hri, hrj] at hle; norm_num at hle
      · exact hij rfl
      · rw [hdi, hdj, hri, hrj] at hle; norm_num at hle
      · rw [hdi, hdj, hri, hrj] at hle; norm_num at hle
      · rw [hdi, hdj, hri, hrj] at hle; norm_num at hle
      · exact hij rfl

/-- Cyclic successor permutation on `Fin k` for `k ≥ 2`. -/
public def cyclicSucc {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)⟩

/-- Theorem 2 (Universal Brualdi Cycle ⊆ Brauer Ovals & Strict `B(A) ⊊ K(A)` Witness):
    For every cycle length `k ≥ 2` and nonnegative real distances `d` and radii `r`,
    the Brualdi circuit inequality `∏ i, d i ≤ ∏ i, r i` forces some distinct pair `i ≠ j`
    to satisfy the Brauer oval inequality `d i * d j ≤ r i * r j`;
    moreover `z = 1` lies in `K(brualdiCycleWitnessMat)` yet strictly outside its 3-cycle lemniscate. -/
public theorem brualdi_cycle_subset_brauer_and_strict_sharpening :
    (∀ (k : ℕ) (_hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ r i) →
      (∏ i : Fin k, d i ≤ ∏ i : Fin k, r i) →
      ∃ i j : Fin k, i ≠ j ∧ d i * d j ≤ r i * r j)
    ∧ (memBrauer brualdiCycleWitnessMat (1 : ℂ)
      ∧ (∏ i : Fin 3, deletedRowSum brualdiCycleWitnessMat i)
        < (∏ i : Fin 3, ‖(1 : ℂ) - brualdiCycleWitnessMat i i‖)) := by
  constructor
  · intro k hk d r hd hr hprod
    have hsucc_ne : ∀ i : Fin k, i ≠ cyclicSucc hk i := by
      intro i heq
      have hv : i.1 = (i.1 + 1) % k := congrArg Fin.val heq
      by_cases hlt : i.1 + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · have hi : i.1 + 1 = k := by omega
        rw [hi, Nat.mod_self] at hv
        omega
    have hsucc_bij : Function.Bijective (cyclicSucc hk) := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro a b hab
      have hv : (a.1 + 1) % k = (b.1 + 1) % k := congrArg Fin.val hab
      ext
      by_cases ha : a.1 + 1 < k <;> by_cases hb : b.1 + 1 < k
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · have hbk : b.1 + 1 = k := by omega
        rw [Nat.mod_eq_of_lt ha, hbk, Nat.mod_self] at hv; omega
      · have hak : a.1 + 1 = k := by omega
        rw [hak, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
      · omega
    have hpd : (∏ i : Fin k, d (cyclicSucc hk i)) = ∏ i : Fin k, d i :=
      Fintype.prod_bijective (cyclicSucc hk) hsucc_bij _ _ (fun _ => rfl)
    have hpr : (∏ i : Fin k, r (cyclicSucc hk i)) = ∏ i : Fin k, r i :=
      Fintype.prod_bijective (cyclicSucc hk) hsucc_bij _ _ (fun _ => rfl)
    have hsq : (∏ i : Fin k, (d i * d (cyclicSucc hk i)))
        ≤ (∏ i : Fin k, (r i * r (cyclicSucc hk i))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hpd, hpr]
      have hdn : 0 ≤ ∏ i : Fin k, d i := Finset.prod_nonneg (fun i _ => hd i)
      exact mul_le_mul hprod hprod hdn (le_trans hdn hprod)
    by_contra hnot
    push Not at hnot
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hk⟩, Finset.mem_univ _⟩
    have hstrict : (∏ i : Fin k, (r i * r (cyclicSucc hk i)))
        < (∏ i : Fin k, (d i * d (cyclicSucc hk i))) :=
      finset_prod_lt_prod_nonneg Finset.univ hne
        (fun i => r i * r (cyclicSucc hk i))
        (fun i => d i * d (cyclicSucc hk i))
        (fun i _ => mul_nonneg (hr i) (hr (cyclicSucc hk i)))
        (fun i _ => hnot i (cyclicSucc hk i) (hsucc_ne i))
    linarith
  · have hr0 : deletedRowSum brualdiCycleWitnessMat 0 = 1 := by
      simp [deletedRowSum, brualdiCycleWitnessMat, Fin.sum_univ_three]
    have hr1 : deletedRowSum brualdiCycleWitnessMat 1 = 1 := by
      simp [deletedRowSum, brualdiCycleWitnessMat, Fin.sum_univ_three]
    have hr2 : deletedRowSum brualdiCycleWitnessMat 2 = 1 := by
      simp [deletedRowSum, brualdiCycleWitnessMat, Fin.sum_univ_three]
    have hd0 : ‖(1 : ℂ) - brualdiCycleWitnessMat 0 0‖ = 1 := by
      simp [brualdiCycleWitnessMat]
    have hd1 : ‖(1 : ℂ) - brualdiCycleWitnessMat 1 1‖ = 1 := by
      simp [brualdiCycleWitnessMat]
    have hd2 : ‖(1 : ℂ) - brualdiCycleWitnessMat 2 2‖ = 3 := by
      have hsub : (1 : ℂ) - brualdiCycleWitnessMat 2 2 = (-3 : ℂ) := by
        simp [brualdiCycleWitnessMat]; norm_num
      rw [hsub]
      simp
    constructor
    · refine ⟨0, 1, by decide, ?_⟩
      rw [hd0, hd1, hr0, hr1]
    · rw [Fin.prod_univ_three, Fin.prod_univ_three, hr0, hr1, hr2, hd0, hd1, hd2]
      norm_num

/-- Theorem 3 (Constructive Varga–Brualdi Diagonal Scaling Outside a Directed Cycle & Axis 1 Reducible Obstruction):
    (1) Whenever `∏_{i : Fin k} r i < ∏_{i : Fin k} d i` (`k ≥ 2`, `0 < r i`, `0 < d i`),
        there exists a strictly positive diagonal scaling vector `x : Fin k → ℝ` (`∀ i, 0 < x i`)
        such that `r i * x (cyclicSucc hk i) < d i * x i` for EVERY `i : Fin k`
        (certifying `z ∉ G(X^{-1} A X)`, hence `z ∉ G^ℝ(A)`).
    (2) On reducible `reducibleWitnessMat = diag(5, σ_x)`, `5` is an exact eigenvalue
        (`reducibleWitnessMat.mulVec ![1,0,0] = 5 • ![1,0,0]`), yet strictly outside the
        unique length-`≥ 2` cycle lemniscate (`|5 - 0| * |5 - 0| = 25 > 1`). -/
public theorem varga_scaling_outside_brualdi_and_reducible_obstruction :
    (∀ (k : ℕ) (hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 < d i) → (∀ i, 0 < r i) →
      (∏ i : Fin k, r i < ∏ i : Fin k, d i) →
      ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ ∀ i, r i * x (cyclicSucc hk i) < d i * x i)
    ∧ (reducibleWitnessMat.mulVec ![1, 0, 0] = (5 : ℂ) • ![1, 0, 0]
      ∧ deletedRowSum reducibleWitnessMat 1 * deletedRowSum reducibleWitnessMat 2
        < ‖(5 : ℂ) - reducibleWitnessMat 1 1‖ * ‖(5 : ℂ) - reducibleWitnessMat 2 2‖) := by
  constructor
  · intro k hk d r hd hr hlt
    have hpr_pos : 0 < ∏ i : Fin k, r i := Finset.prod_pos (fun i _ => hr i)
    have hpd_pos : 0 < ∏ i : Fin k, d i := Finset.prod_pos (fun i _ => hd i)
    let R : ℝ := (∏ i : Fin k, d i) / (∏ i : Fin k, r i)
    have hR1 : 1 < R := (one_lt_div hpr_pos).mpr hlt
    have hRpos : 0 < R := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    let t : ℝ := R ^ (1 / (k : ℝ))
    have ht1 : 1 < t := Real.one_lt_rpow hR1 (by positivity)
    have ht_pos : 0 < t := by linarith
    have htk : t ^ k = R := by
      have h1 : t ^ k = t ^ ((k : ℝ)) := (Real.rpow_natCast t k).symm
      rw [h1]
      dsimp only [t]
      rw [← Real.rpow_mul (le_of_lt hRpos)]
      have hmul : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hk_pos)
      rw [hmul, Real.rpow_one]
    -- Define x(i) = ∏_{j < i} (d j / (t * r j))
    let step : Fin k → ℝ := fun j => d j / (t * r j)
    have hstep_pos : ∀ j : Fin k, 0 < step j := fun j =>
      div_pos (hd j) (mul_pos ht_pos (hr j))
    let x : Fin k → ℝ := fun i => ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < i.1), step j
    refine ⟨x, ?_, ?_⟩
    · intro i
      exact Finset.prod_pos (fun j _ => hstep_pos j)
    · intro i
      have htotal : (∏ j : Fin k, step j) = 1 := by
        have h1 : (∏ j : Fin k, step j) = (∏ j : Fin k, d j) / (∏ j : Fin k, (t * r j)) :=
          Finset.prod_div_distrib (s := Finset.univ) (f := d) (g := fun j => t * r j)
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, htk]
        have hRmul : R * (∏ j : Fin k, r j) = ∏ j : Fin k, d j := div_mul_cancel₀ _ (ne_of_gt hpr_pos)
        rw [hRmul, div_self (ne_of_gt hpd_pos)]
      have hrel : x (cyclicSucc hk i) = step i * x i := by
        by_cases hlast : i.1 + 1 < k
        · have hs_val : (cyclicSucc hk i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlast
          have hset : Finset.univ.filter (fun j : Fin k => j.1 < (cyclicSucc hk i).1)
              = insert i (Finset.univ.filter (fun j : Fin k => j.1 < i.1)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hs_val]
            constructor
            · intro hj
              by_cases hji : j.1 = i.1
              · left; exact Fin.ext hji
              · right; omega
            · rintro (rfl | hj) <;> omega
          have hni : i ∉ Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by simp
          dsimp only [x]
          rw [hset, Finset.prod_insert hni]
        · have hi_last : i.1 + 1 = k := by omega
          have hs_val : (cyclicSucc hk i).1 = 0 := by
            dsimp only [cyclicSucc]; rw [hi_last, Nat.mod_self]
          have hzero : x (cyclicSucc hk i) = 1 := by
            dsimp only [x]
            have hempty : Finset.univ.filter (fun j : Fin k => j.1 < (cyclicSucc hk i).1) = ∅ := by
              ext j; simp [hs_val]
            rw [hempty, Finset.prod_empty]
          have hfull : insert i (Finset.univ.filter (fun j : Fin k => j.1 < i.1)) = Finset.univ := by
            ext j
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases hji : j.1 = i.1
            · left; exact Fin.ext hji
            · right; have := j.2; omega
          have hni : i ∉ Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by simp
          have hprod_all : step i * x i = ∏ j : Fin k, step j := by
            dsimp only [x]
            rw [← Finset.prod_insert hni, hfull]
          rw [hzero, hprod_all, htotal]
      have hxi_pos : 0 < x i := Finset.prod_pos (fun j _ => hstep_pos j)
      rw [hrel]
      have hsimp : r i * (step i * x i) = (d i * x i) / t := by
        dsimp only [step]
        have hr_ne : r i ≠ 0 := ne_of_gt (hr i)
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        field_simp
      rw [hsimp]
      exact (div_lt_iff₀ ht_pos).mpr (by nlinarith [mul_pos (hd i) hxi_pos])
  · constructor
    · ext i
      fin_cases i <;> simp [reducibleWitnessMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have hr1 : deletedRowSum reducibleWitnessMat 1 = 1 := by
        simp [deletedRowSum, reducibleWitnessMat, Fin.sum_univ_three]
      have hr2 : deletedRowSum reducibleWitnessMat 2 = 1 := by
        simp [deletedRowSum, reducibleWitnessMat, Fin.sum_univ_three]
      have hd1 : ‖(5 : ℂ) - reducibleWitnessMat 1 1‖ = 5 := by
        simp [reducibleWitnessMat]
      have hd2 : ‖(5 : ℂ) - reducibleWitnessMat 2 2‖ = 5 := by
        simp [reducibleWitnessMat]
      rw [hr1, hr2, hd1, hd2]
      norm_num

end

end MorpheusSGI21
