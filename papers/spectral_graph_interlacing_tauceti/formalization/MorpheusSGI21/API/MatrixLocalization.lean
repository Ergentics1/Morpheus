-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Reusable Complex Matrix Eigenvalue Localization API (`MorpheusSGI21.API.MatrixLocalization`)

Polymorphic Mathlib4 library for the four-link spectral localization hierarchy
`σ(A) ⊆ G^ℝ(A) ⊆ B(A) ⊆ K(A) ⊆ G(A)` over arbitrary finite complex matrices `A : Matrix n n ℂ`:

1. `brauer_subset_gersgorin` & `brauer_strict_witness_m1` (Theorem 1).
2. `brualdi_cycle_subset_brauer` & `brualdi_strict_witness_m2` (Theorem 2).
3. `varga_cycle_scaling_outside`, universal DAG theorem `acyclic_strict_upper_no_directed_cycle`,
   and exact `.tex` upper-triangular witness `reducible_acyclic_mred_obstruction` (Theorem 3).
4. `global_neumann_scaling_contraction` and complete four-link separation on `M_*` including the
   exact rational Neumann vector `x_Neu = (1159, 1315, 351) / 107` and sextic boundary separation
   (Theorem 4).
5. `equimodular_phase_alignment_of_perron`, unconditional `M_b` / `B` boundary witness
   `mb_equimodular_boundary_unconditional`, and complete `A_{2SCC}(α)` adaptive scaling law
   `two_scc_adaptive_scaling_complete` (Theorem 5).
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix

/-- Deleted row-sum radius `r_i(A) = ∑_{k ≠ i} ‖A i k‖` for any square complex matrix `A`. -/
public noncomputable def deletedRowSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖A i k‖

/-- Geršgorin disk union containment `z ∈ G(A)`. -/
public def memGersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i : n, ‖z - A i i‖ ≤ deletedRowSum A i

/-- Brauer oval-of-Cassini union containment `z ∈ K(A)`. -/
public def memBrauer {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i j : n, i ≠ j ∧ ‖z - A i i‖ * ‖z - A j j‖ ≤ deletedRowSum A i * deletedRowSum A j

/-- Varga minimal Geršgorin set containment `z ∈ G^ℝ(A)`:
    no positive diagonal scaling `x > 0` strictly contracts all rows simultaneously. -/
public def memMinimalGersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∀ x : n → ℝ, (∀ i, 0 < x i) →
    ∃ i : n, ‖z - A i i‖ * x i ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j

/-- Cyclic successor on `Fin k` (`k ≥ 2`). -/
public def cyclicSucc {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)⟩

/-- Existence of a directed cycle of length `k ≥ 2` in the off-diagonal directed graph `Γ(A)`. -/
public def HasDirectedCycle {n : Type*} (A : Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (γ : Fin k → n),
    ∀ i : Fin k, γ i ≠ γ (cyclicSucc hk i) ∧ A (γ i) (γ (cyclicSucc hk i)) ≠ 0

/-- Concrete 3×3 tridiagonal matrix `M_1` witnessing strict `K(M_1) ⊊ G(M_1)` at `z = 5`. -/
public def brauerWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 4, 1; 0, 1, 0]

/-- Concrete 3×3 directed 3-cycle matrix `M_2` witnessing strict `B(M_2) ⊊ K(M_2)` at `z = 1`. -/
public def brualdiCycleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 4]

/-- Concrete 3×3 reducible acyclic upper-triangular matrix `M_red` from Theorem 3:
    `Γ(M_red)` is the acyclic path `1 → 2 → 3`, so `C(M_red) = ∅` and `B(M_red) = ∅`
    while `σ(M_red) = {0, 4}`. -/
public def reducibleAcyclicMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 4]

/-- Weakly irreducible 3×3 matrix `M_*` simultaneously separating all four localization links. -/
public def mStarMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1; 1, 0, 6]

/-- Strongly connected 3×3 integer witness `M_b` for equimodular boundary realization at `z = 2`. -/
public def mbBoundaryMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 2, 0; 1, 0, 1; 0, 2, 4]

/-- Equimodular sign-flip matrix `B ∈ Ω(M_b)` realizing `z = 2` on eigenvector `(1, 1, 1)`. -/
public def mbEquimodularMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 2, 0; 1, 0, 1; 0, -2, 4]

/-- Reducible 4×4 two-SCC block-upper-triangular matrix `A_{2SCC}(α)` from Theorem 5(ii). -/
public def twoSccMat (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, (α : ℂ), 0;
     1, 0, 0, 0;
     0, 0, 6, 2;
     0, 0, 2, 6]

/-- Elementary product implication on nonnegative reals: `a * b ≤ c * d → a ≤ c ∨ b ≤ d`. -/
public theorem real_mul_le_implies_or_le {a b c d : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a * b ≤ c * d) :
    a ≤ c ∨ b ≤ d := by
  by_contra hnot
  push Not at hnot
  have hlt : c * d < a * b := by nlinarith
  linarith

/-- Strict inequality of finite products on a nonempty `Finset` when `0 ≤ f i < g i`. -/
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
        f a * ∏ i ∈ t, f i ≤ g a * ∏ i ∈ t, f i := mul_le_mul_of_nonneg_right hfga.le hpt
        _ < g a * ∏ i ∈ t, g i := mul_lt_mul_of_pos_left hih hga
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, Finset.prod_empty,
          mul_one, mul_one]
      exact hfga

/-- **Universal Brauer-in-Geršgorin Inclusion:** `K(A) ⊆ G(A)` for every finite `Matrix n n ℂ`. -/
public theorem brauer_subset_gersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) (hz : memBrauer A z) : memGersgorin A z := by
  rcases hz with ⟨i, j, _, hij⟩
  have hdi : 0 ≤ ‖z - A i i‖ := norm_nonneg _
  have hdj : 0 ≤ ‖z - A j j‖ := norm_nonneg _
  have hri : 0 ≤ deletedRowSum A i := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hrj : 0 ≤ deletedRowSum A j := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  rcases real_mul_le_implies_or_le hdi hdj hri hrj hij with hi | hj
  · exact ⟨i, hi⟩
  · exact ⟨j, hj⟩

/-- Strict Brauer witness on `M_1`: `5 ∈ G(M_1) \ K(M_1)`. -/
public theorem brauer_strict_witness_m1 :
    memGersgorin brauerWitnessMat (5 : ℂ) ∧ ¬ memBrauer brauerWitnessMat (5 : ℂ) := by
  have hr0 : deletedRowSum brauerWitnessMat 0 = 1 := by
    simp [deletedRowSum, brauerWitnessMat, Fin.sum_univ_three]
  have hr1 : deletedRowSum brauerWitnessMat 1 = 2 := by
    simp [deletedRowSum, brauerWitnessMat, Fin.sum_univ_three]; norm_num
  have hr2 : deletedRowSum brauerWitnessMat 2 = 1 := by
    simp [deletedRowSum, brauerWitnessMat, Fin.sum_univ_three]
  have hd0 : ‖(5 : ℂ) - brauerWitnessMat 0 0‖ = 5 := by simp [brauerWitnessMat]
  have hd1 : ‖(5 : ℂ) - brauerWitnessMat 1 1‖ = 1 := by simp [brauerWitnessMat]; norm_num
  have hd2 : ‖(5 : ℂ) - brauerWitnessMat 2 2‖ = 5 := by simp [brauerWitnessMat]
  refine ⟨⟨1, by rw [hd1, hr1]; norm_num⟩, ?_⟩
  rintro ⟨i, j, hij, hle⟩
  fin_cases i <;> fin_cases j <;>
    simp [hr0, hr1, hr2, hd0, hd1, hd2] at hij hle <;> linarith

/-- **Universal Division-Free Brualdi-in-Brauer Product Lemma:**
    If `∏ d_i ≤ ∏ r_i` (`k ≥ 2`, `d_i, r_i ≥ 0`), then `∃ i ≠ j, d_i d_j ≤ r_i r_j`. -/
public theorem brualdi_cycle_subset_brauer (k : ℕ) (hk : 2 ≤ k) (d r : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hr : ∀ i, 0 ≤ r i) (hprod : ∏ i : Fin k, d i ≤ ∏ i : Fin k, r i) :
    ∃ i j : Fin k, i ≠ j ∧ d i * d j ≤ r i * r j := by
  let e : Fin k ≃ Fin k :=
    { toFun := cyclicSucc hk
      invFun := fun i => ⟨(i.1 + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; simp only [cyclicSucc]
        have hi : i.1 < k := i.2
        have h1 : ((i.1 + 1) % k + (k - 1)) % k = (i.1 + k) % k := by
          rw [Nat.mod_add_mod]
          have : i.1 + 1 + (k - 1) = i.1 + k := by omega
          rw [this]
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext; simp only [cyclicSucc]
        have hi : i.1 < k := i.2
        have h1 : ((i.1 + (k - 1)) % k + 1) % k = (i.1 + k) % k := by
          rw [Nat.mod_add_mod]
          have : i.1 + (k - 1) + 1 = i.1 + k := by omega
          rw [this]
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  have hne : ∀ i : Fin k, i ≠ cyclicSucc hk i := by
    intro i heq
    have hv := congrArg Fin.val heq
    simp only [cyclicSucc] at hv
    have hi : i.1 < k := i.2
    by_cases hlast : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.1 + 1 = k := by omega
      rw [this, Nat.mod_self] at hv; omega
  by_contra hall
  push Not at hall
  have hlt_each : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      r i * r (cyclicSucc hk i) < d i * d (cyclicSucc hk i) :=
    fun i _ => hall i (cyclicSucc hk i) (hne i)
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hprod_lt :
      ∏ i : Fin k, (r i * r (cyclicSucc hk i)) < ∏ i : Fin k, (d i * d (cyclicSucc hk i)) :=
    finset_prod_lt_prod_nonneg Finset.univ hnonempty _ _
      (fun i _ => mul_nonneg (hr i) (hr _)) hlt_each
  have hshift_r : ∏ i : Fin k, r (cyclicSucc hk i) = ∏ i : Fin k, r i :=
    Fintype.prod_equiv e (fun i => r (e i)) r (fun _ => rfl)
  have hshift_d : ∏ i : Fin k, d (cyclicSucc hk i) = ∏ i : Fin k, d i :=
    Fintype.prod_equiv e (fun i => d (e i)) d (fun _ => rfl)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hshift_r, hshift_d] at hprod_lt
  have hpr : 0 ≤ ∏ i : Fin k, r i := Finset.prod_nonneg (fun i _ => hr i)
  have hpd : 0 ≤ ∏ i : Fin k, d i := Finset.prod_nonneg (fun i _ => hd i)
  have hsq : (∏ i : Fin k, d i) * (∏ i : Fin k, d i) ≤ (∏ i : Fin k, r i) * (∏ i : Fin k, r i) :=
    mul_le_mul hprod hprod hpd hpr
  linarith

/-- Strict Brualdi witness on `M_2`: `1 ∈ K(M_2) \ B(M_2)`. -/
public theorem brualdi_strict_witness_m2 :
    memBrauer brualdiCycleWitnessMat (1 : ℂ)
    ∧ (∏ i : Fin 3, deletedRowSum brualdiCycleWitnessMat i)
      < (∏ i : Fin 3, ‖(1 : ℂ) - brualdiCycleWitnessMat i i‖) := by
  have hr0 : deletedRowSum brualdiCycleWitnessMat 0 = 1 := by
    simp [deletedRowSum, brualdiCycleWitnessMat, Fin.sum_univ_three]
  have hr1 : deletedRowSum brualdiCycleWitnessMat 1 = 1 := by
    simp [deletedRowSum, brualdiCycleWitnessMat, Fin.sum_univ_three]
  have hr2 : deletedRowSum brualdiCycleWitnessMat 2 = 1 := by
    simp [deletedRowSum, brualdiCycleWitnessMat, Fin.sum_univ_three]
  have hd0 : ‖(1 : ℂ) - brualdiCycleWitnessMat 0 0‖ = 1 := by simp [brualdiCycleWitnessMat]
  have hd1 : ‖(1 : ℂ) - brualdiCycleWitnessMat 1 1‖ = 1 := by simp [brualdiCycleWitnessMat]
  have hd2 : ‖(1 : ℂ) - brualdiCycleWitnessMat 2 2‖ = 3 := by
    have : (1 : ℂ) - brualdiCycleWitnessMat 2 2 = ((-3 : ℝ) : ℂ) := by
      simp [brualdiCycleWitnessMat]; norm_num
    rw [this, Complex.norm_real]; norm_num
  constructor
  · exact ⟨0, 1, by decide, by rw [hd0, hd1, hr0, hr1]⟩
  · simp only [Fin.prod_univ_three, hr0, hr1, hr2, hd0, hd1, hd2]; norm_num

/-- **Universal Constructive Varga–Brualdi Positive Diagonal Scaling:**
    Whenever `∏ r_i < ∏ d_i` (`k ≥ 2`, `d_i, r_i > 0`), the explicit scaling
    `x_m = ∏_{j < m} d_j / (t * r_j)` with `t = (∏ d_i / ∏ r_i)^(1/k) > 1`
    satisfies `r_i * x_{i+1} < d_i * x_i` at every vertex of the directed `k`-cycle. -/
public theorem varga_cycle_scaling_outside (k : ℕ) (hk : 2 ≤ k) (d r : Fin k → ℝ)
    (hd : ∀ i, 0 < d i) (hr : ∀ i, 0 < r i) (hgt : ∏ i : Fin k, r i < ∏ i : Fin k, d i) :
    ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ ∀ i, r i * x (cyclicSucc hk i) < d i * x i := by
  set P : ℝ := ∏ i : Fin k, d i
  set Q : ℝ := ∏ i : Fin k, r i
  have hQ_pos : 0 < Q := Finset.prod_pos (fun i _ => hr i)
  have hP_pos : 0 < P := lt_trans hQ_pos hgt
  have hratio_gt1 : 1 < P / Q := (one_lt_div hQ_pos).mpr hgt
  have hratio_pos : 0 < P / Q := lt_trans zero_lt_one hratio_gt1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set t : ℝ := (P / Q) ^ ((k : ℝ)⁻¹)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hratio_pos _
  have ht_gt1 : 1 < t := Real.one_lt_rpow hratio_gt1 (inv_pos.mpr hk_pos)
  have ht_pow : t ^ k = P / Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
        inv_mul_cancel₀ (ne_of_gt hk_pos), Real.rpow_one]
  let f : Fin k → ℝ := fun j => d j / (t * r j)
  have hf_pos : ∀ j, 0 < f j := fun j => div_pos (hd j) (mul_pos ht_pos (hr j))
  let x : Fin k → ℝ := fun i => ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < i.1), f j
  refine ⟨x, fun i => Finset.prod_pos (fun j _ => hf_pos j), ?_⟩
  intro i
  have hx_pos : 0 < x i := Finset.prod_pos (fun j _ => hf_pos j)
  have hratio_x : r i * x (cyclicSucc hk i) = (d i / t) * x i := by
    by_cases hlast : i.1 + 1 < k
    · have hsucc_val : (cyclicSucc hk i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlast
      have hset : Finset.univ.filter (fun j : Fin k => j.1 < (cyclicSucc hk i).1)
          = insert i (Finset.univ.filter (fun j : Fin k => j.1 < i.1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hsucc_val]
        constructor
        · intro hlt
          by_cases heq : j.1 = i.1
          · left; exact Fin.ext heq
          · right; omega
        · rintro (rfl | hlt) <;> omega
      have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by simp
      have hx_step : x (cyclicSucc hk i) = f i * x i := by
        show (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < (cyclicSucc hk i).1), f j) = _
        rw [hset, Finset.prod_insert hnotmem]
      rw [hx_step]; dsimp only [f]
      field_simp [ne_of_gt ht_pos, ne_of_gt (hr i)]
    · have hi_eq : i.1 + 1 = k := by have := i.2; omega
      have hsucc_val : (cyclicSucc hk i).1 = 0 := by simp only [cyclicSucc, hi_eq, Nat.mod_self]
      have hx_succ : x (cyclicSucc hk i) = 1 := by
        show (∏ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < (cyclicSucc hk i).1), f j) = 1
        have hempty : Finset.univ.filter (fun j : Fin k => j.1 < (cyclicSucc hk i).1) = ∅ := by
          ext j; simp [hsucc_val]
        rw [hempty, Finset.prod_empty]
      have hfull : insert i (Finset.univ.filter (fun j : Fin k => j.1 < i.1)) = Finset.univ := by
        ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases heq : j.1 = i.1
        · left; exact Fin.ext heq
        · right; have := j.2; omega
      have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k => j.1 < i.1) := by simp
      have hprod_all : f i * x i = ∏ j : Fin k, f j := by
        rw [← Finset.prod_insert hnotmem, hfull]
      have hprod_f : ∏ j : Fin k, f j = 1 := by
        dsimp only [f]
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        change P / (t ^ k * Q) = 1
        rw [ht_pow]
        field_simp [ne_of_gt hQ_pos, ne_of_gt hP_pos]
      have hfx : f i * x i = 1 := hprod_all.trans hprod_f
      rw [hx_succ, mul_one]
      have hfx' : (d i / (t * r i)) * x i = 1 := hfx
      have hri_ne : r i ≠ 0 := ne_of_gt (hr i)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hmul : r i * ((d i / (t * r i)) * x i) = r i * 1 := congrArg (r i * ·) hfx'
      have hsimp : r i * ((d i / (t * r i)) * x i) = (d i / t) * x i := by
        field_simp [hri_ne, ht_ne]
      linarith
  rw [hratio_x]
  have hdt : d i / t < d i := (div_lt_iff₀ ht_pos).mpr (by nlinarith [hd i])
  exact mul_lt_mul_of_pos_right hdt hx_pos

/-- **Universal Acyclic Strict-Upper-Triangular Theorem (API):**
    For ANY finite matrix `A : Matrix (Fin m) (Fin m) ℂ` whose nonzero off-diagonal arcs strictly
    increase index (`i ≠ j → A i j ≠ 0 → i.1 < j.1`), `Γ(A)` has NO directed cycle of length `≥ 2`. -/
public theorem acyclic_strict_upper_no_directed_cycle {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (hupper : ∀ i j : Fin m, i ≠ j → A i j ≠ 0 → i.1 < j.1) :
    ¬ HasDirectedCycle A := by
  rintro ⟨k, hk, γ, hγ⟩
  have hstep : ∀ (t : ℕ) (ht : t < k), (γ ⟨0, by omega⟩).1 ≤ (γ ⟨t, ht⟩).1 := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih =>
      intro ht
      have ht' : t < k := Nat.lt_of_succ_lt ht
      have hprev := ih ht'
      have harc := hγ ⟨t, ht'⟩
      have hsucc : cyclicSucc hk ⟨t, ht'⟩ = ⟨t + 1, ht⟩ := by
        ext; exact Nat.mod_eq_of_lt ht
      rw [hsucc] at harc
      have hlt := hupper _ _ harc.1 harc.2
      omega
  have hlast_le := hstep (k - 1) (by omega)
  have hclose := hγ ⟨k - 1, by omega⟩
  have hwrap : cyclicSucc hk ⟨k - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext
    simp only [cyclicSucc]
    have : k - 1 + 1 = k := by omega
    rw [this, Nat.mod_self]
  rw [hwrap] at hclose
  have hlt_close := hupper _ _ hclose.1 hclose.2
  omega

/-- **Exact Theorem 3 Reducible Acyclic Witness `M_red = !![0,1,0; 0,0,1; 0,0,4]`:**
    Matches the manuscript verbatim: `Γ(M_red)` has NO directed cycles (`¬ HasDirectedCycle`),
    its characteristic determinant is `z^2 * (z - 4)`, and both `0` and `4` are explicit eigenvalues
    via `![1, 0, 0]` and `![1, 4, 16]`. -/
public theorem reducible_acyclic_mred_obstruction :
    (¬ HasDirectedCycle reducibleAcyclicMat)
    ∧ (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - reducibleAcyclicMat).det = z ^ 2 * (z - 4))
    ∧ (reducibleAcyclicMat *ᵥ ![1, 0, 0] = (0 : ℂ) • ![1, 0, 0])
    ∧ (reducibleAcyclicMat *ᵥ ![1, 4, 16] = (4 : ℂ) • ![1, 4, 16]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply acyclic_strict_upper_no_directed_cycle
    intro i j hij hnz
    fin_cases i <;> fin_cases j <;> simp [reducibleAcyclicMat] at hij hnz ⊢
  · intro z
    rw [Matrix.det_fin_three]
    simp [reducibleAcyclicMat, sq]
  · ext i; fin_cases i <;> simp [reducibleAcyclicMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;>
      simp [reducibleAcyclicMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num

/-- **Universal Multi-Cycle Neumann Scaling Contraction Residual Identity:**
    Any positive solution `x > 0` to `(D_z - |A^off|) x = D_z 1` strictly contracts every row
    by exact factor `1 - x_i⁻¹ < 1`. -/
public theorem global_neumann_scaling_contraction {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) (x : n → ℝ)
    (hx : ∀ i, 0 < x i) (hd : ∀ i, 0 < ‖z - A i i‖)
    (heq : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j = ‖z - A i i‖ * (x i - 1)) (i : n) :
    (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i = ‖z - A i i‖ * (1 - (x i)⁻¹)
    ∧ (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i < ‖z - A i i‖ := by
  have hxi : x i ≠ 0 := ne_of_gt (hx i)
  have hEq : (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i = ‖z - A i i‖ * (1 - (x i)⁻¹) := by
    rw [heq i]; field_simp [hxi]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hinv : 0 < (x i)⁻¹ := inv_pos.mpr (hx i)
  nlinarith [hd i]

private lemma deletedRowSum_mStar_0 : deletedRowSum mStarMat 0 = 1 := by
  simp [deletedRowSum, mStarMat, Fin.sum_univ_three]

private lemma deletedRowSum_mStar_1 : deletedRowSum mStarMat 1 = 2 := by
  simp [deletedRowSum, mStarMat, Fin.sum_univ_three]; norm_num

private lemma deletedRowSum_mStar_2 : deletedRowSum mStarMat 2 = 1 := by
  simp [deletedRowSum, mStarMat, Fin.sum_univ_three]

private lemma norm_sub_mStar (z : ℝ) :
    ‖(z : ℂ) - mStarMat 0 0‖ = |z|
    ∧ ‖(z : ℂ) - mStarMat 1 1‖ = |z|
    ∧ ‖(z : ℂ) - mStarMat 2 2‖ = |z - 6| := by
  refine ⟨by simp [mStarMat], by simp [mStarMat], ?_⟩
  have h : ((z : ℂ) - mStarMat 2 2) = ((z - 6 : ℝ) : ℂ) := by simp [mStarMat]
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- **Complete Theorem 4 Four-Link Separation on `M_*`:**
    Certifies `z_1 = 2 ∈ G \ K`, `z_2 = 23/4 ∈ K \ B`, `z_3 = 5/4 ∈ B \ G^ℝ` (both integer scaling
    `x = (9, 11, 2)` and exact rational Neumann solution `x_Neu = (1159, 1315, 351)/107`),
    `z_4 = 1 ∈ G^ℝ \ σ(M_*)`, and exact sextic boundary curve separation at `z_4 = 1` vs `z_3 = 5/4`. -/
public theorem mstar_four_link_complete :
    (memGersgorin mStarMat (2 : ℂ) ∧ ¬ memBrauer mStarMat (2 : ℂ))
    ∧ (memBrauer mStarMat ((23 / 4 : ℝ) : ℂ)
        ∧ deletedRowSum mStarMat 0 * deletedRowSum mStarMat 1
            < ‖((23 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ * ‖((23 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
        ∧ (∏ i : Fin 3, deletedRowSum mStarMat i)
            < ∏ i : Fin 3, ‖((23 / 4 : ℝ) : ℂ) - mStarMat i i‖)
    ∧ (‖((5 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ * ‖((5 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
          ≤ deletedRowSum mStarMat 0 * deletedRowSum mStarMat 1
        ∧ (∀ i : Fin 3,
            (∑ j ∈ Finset.univ.erase i, ‖mStarMat i j‖ * (![9, 11, 2] : Fin 3 → ℝ) j)
              / (![9, 11, 2] : Fin 3 → ℝ) i < ‖((5 / 4 : ℝ) : ℂ) - mStarMat i i‖)
        ∧ (∀ i : Fin 3,
            ∑ j ∈ Finset.univ.erase i,
                ‖mStarMat i j‖ * (![1159 / 107, 1315 / 107, 351 / 107] : Fin 3 → ℝ) j
              = ‖((5 / 4 : ℝ) : ℂ) - mStarMat i i‖
                  * ((![1159 / 107, 1315 / 107, 351 / 107] : Fin 3 → ℝ) i - 1)))
    ∧ (memMinimalGersgorin mStarMat (1 : ℂ)
        ∧ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - mStarMat).det = (-1 : ℂ)
        ∧ (((1 : ℝ) ^ 2 - 1) ^ 2 * ((1 : ℝ) - 6) ^ 2 < 1
            ∧ (1 : ℝ) < (((5 / 4 : ℝ) ^ 2 - 1) ^ 2 * ((5 / 4 : ℝ) - 6) ^ 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hn := norm_sub_mStar 2
    have h20 : ‖(2 : ℂ) - mStarMat 0 0‖ = 2 := by simpa using hn.1
    have h21 : ‖(2 : ℂ) - mStarMat 1 1‖ = 2 := by simpa using hn.2.1
    have h22 : ‖(2 : ℂ) - mStarMat 2 2‖ = 4 := by
      simpa [show |(2 : ℝ) - 6| = 4 by norm_num] using hn.2.2
    refine ⟨⟨1, by rw [h21, deletedRowSum_mStar_1]⟩, ?_⟩
    rintro ⟨i, j, hij, hle⟩
    fin_cases i <;> fin_cases j <;>
      simp [deletedRowSum_mStar_0, deletedRowSum_mStar_1, deletedRowSum_mStar_2,
        h20, h21, h22] at hij hle <;> linarith
  · have hn := norm_sub_mStar (23 / 4)
    have h0 : ‖((23 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ = 23 / 4 := by
      simpa [show |(23 / 4 : ℝ)| = 23 / 4 by norm_num] using hn.1
    have h1 : ‖((23 / 4 : ℝ) : ℂ) - mStarMat 1 1‖ = 23 / 4 := by
      simpa [show |(23 / 4 : ℝ)| = 23 / 4 by norm_num] using hn.2.1
    have h2 : ‖((23 / 4 : ℝ) : ℂ) - mStarMat 2 2‖ = 1 / 4 := by
      simpa [show |(23 / 4 : ℝ) - 6| = 1 / 4 by norm_num] using hn.2.2
    refine ⟨⟨1, 2, by decide, by rw [h1, h2, deletedRowSum_mStar_1, deletedRowSum_mStar_2]; norm_num⟩,
      by rw [h0, h1, deletedRowSum_mStar_0, deletedRowSum_mStar_1]; norm_num, ?_⟩
    simp only [Fin.prod_univ_three, deletedRowSum_mStar_0, deletedRowSum_mStar_1,
      deletedRowSum_mStar_2, h0, h1, h2]; norm_num
  · have hn := norm_sub_mStar (5 / 4)
    have h0 : ‖((5 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ = 5 / 4 := by
      simpa [show |(5 / 4 : ℝ)| = 5 / 4 by norm_num] using hn.1
    have h1 : ‖((5 / 4 : ℝ) : ℂ) - mStarMat 1 1‖ = 5 / 4 := by
      simpa [show |(5 / 4 : ℝ)| = 5 / 4 by norm_num] using hn.2.1
    have h2 : ‖((5 / 4 : ℝ) : ℂ) - mStarMat 2 2‖ = 19 / 4 := by
      simpa [show |(5 / 4 : ℝ) - 6| = 19 / 4 by norm_num] using hn.2.2
    refine ⟨by rw [h0, h1, deletedRowSum_mStar_0, deletedRowSum_mStar_1]; norm_num, ?_, ?_⟩
    · intro i
      match i with
      | 0 => rw [h0]; simp [mStarMat, Fin.sum_univ_three]; norm_num
      | 1 => rw [h1]; simp [mStarMat, Fin.sum_univ_three]; norm_num
      | 2 => rw [h2]; simp [mStarMat, Fin.sum_univ_three]; norm_num
    · intro i
      match i with
      | 0 => rw [h0]; simp [mStarMat, Fin.sum_univ_three]; norm_num
      | 1 => rw [h1]; simp [mStarMat, Fin.sum_univ_three]; norm_num
      | 2 => rw [h2]; simp [mStarMat, Fin.sum_univ_three]; norm_num
  · refine ⟨?_, ?_, by norm_num⟩
    · intro x hx
      by_contra hnot
      push Not at hnot
      have h0 := hnot 0
      have h1 := hnot 1
      have hn := norm_sub_mStar 1
      have n0 : ‖(1 : ℂ) - mStarMat 0 0‖ = 1 := by simpa using hn.1
      have n1 : ‖(1 : ℂ) - mStarMat 1 1‖ = 1 := by simpa using hn.2.1
      rw [n0] at h0; rw [n1] at h1
      simp [mStarMat, Fin.sum_univ_three] at h0 h1
      have hx2 := hx 2
      linarith
    · rw [Matrix.det_fin_three]; simp [mStarMat]

/-- **Universal Equimodular Phase-Alignment Construction (Theorem 5(i) Core):**
    Given ANY finite complex matrix `A`, point `z ≠ A i i`, and positive Perron vector `u > 0`
    satisfying `∑_{j ≠ i} ‖A i j‖ u_j = ‖z - A i i‖ u_i`, constructs an explicit equimodular
    matrix `B ∈ Ω(A)` realizing `z` as an exact eigenvalue on `u`. -/
public theorem equimodular_phase_alignment_of_perron
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) (u : n → ℝ)
    (hu : ∀ i, 0 < u i) (hz : ∀ i, z ≠ A i i)
    (hperron : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * u j = ‖z - A i i‖ * u i) :
    ∃ B : Matrix n n ℂ,
      (∀ i, B i i = A i i)
      ∧ (∀ i j, ‖B i j‖ = ‖A i j‖)
      ∧ (∀ i, (u i : ℂ) ≠ 0)
      ∧ B.mulVec (fun j => (u j : ℂ)) = z • (fun j => (u j : ℂ)) := by
  let phase : n → ℂ := fun i => (z - A i i) / ((‖z - A i i‖ : ℝ) : ℂ)
  have hphase_norm : ∀ i, ‖phase i‖ = 1 := by
    intro i
    have hne : z - A i i ≠ 0 := sub_ne_zero.mpr (hz i)
    have hpos : 0 < ‖z - A i i‖ := norm_pos_iff.mpr hne
    simp [phase, Complex.norm_real, div_self (ne_of_gt hpos)]
  have hphase_mul : ∀ i, phase i * ((‖z - A i i‖ : ℝ) : ℂ) = z - A i i := by
    intro i
    have hne : ((‖z - A i i‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i)))
    simp [phase, div_mul_cancel₀ _ hne]
  let B : Matrix n n ℂ := Matrix.of fun i j =>
    if i = j then A i i else phase i * ((‖A i j‖ : ℝ) : ℂ)
  refine ⟨B, fun i => by simp [B], ?_, fun i => Complex.ofReal_ne_zero.mpr (ne_of_gt (hu i)), ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij; simp [B]
    · simp [B, hij, hphase_norm i, Complex.norm_real]
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : B i i * (u i : ℂ) = A i i * (u i : ℂ) := by simp [B]
    have hoff : ∑ j ∈ Finset.univ.erase i, B i j * (u j : ℂ)
        = phase i * (((∑ j ∈ Finset.univ.erase i, ‖A i j‖ * u j : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [B, hne, mul_assoc]
    rw [hdiag, hoff, hperron i, Complex.ofReal_mul, ← mul_assoc, hphase_mul i]
    ring

/-- **Unconditional Concrete `M_b` / `B` Equimodular Witness (Theorem 5(i), ZERO Perron Assumption):**
    Directly certifies `2 ∈ G^ℝ(M_b)` (no positive scaling contracts all rows), `det(2I - M_b) = -8 ≠ 0`,
    `B ∈ Ω(M_b)`, and `B *ᵥ (1,1,1) = 2 • (1,1,1)`. -/
public theorem mb_equimodular_boundary_unconditional :
    memMinimalGersgorin mbBoundaryMat (2 : ℂ)
    ∧ ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - mbBoundaryMat).det = (-8 : ℂ)
    ∧ (∀ i, mbEquimodularMat i i = mbBoundaryMat i i)
    ∧ (∀ i j, ‖mbEquimodularMat i j‖ = ‖mbBoundaryMat i j‖)
    ∧ mbEquimodularMat *ᵥ ![1, 1, 1] = (2 : ℂ) • ![1, 1, 1] := by
  have hd0 : ‖(2 : ℂ) - mbBoundaryMat 0 0‖ = 2 := by simp [mbBoundaryMat]
  have hd1 : ‖(2 : ℂ) - mbBoundaryMat 1 1‖ = 2 := by simp [mbBoundaryMat]
  have hd2 : ‖(2 : ℂ) - mbBoundaryMat 2 2‖ = 2 := by
    have : (2 : ℂ) - mbBoundaryMat 2 2 = ((-2 : ℝ) : ℂ) := by simp [mbBoundaryMat]; norm_num
    rw [this, Complex.norm_real]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra hnot
    push Not at hnot
    have h0 := hnot 0
    have h1 := hnot 1
    have h2 := hnot 2
    rw [hd0] at h0; rw [hd1] at h1; rw [hd2] at h2
    simp [mbBoundaryMat, Fin.sum_univ_three] at h0 h1 h2
    have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
    linarith
  · rw [Matrix.det_fin_three]; simp [mbBoundaryMat]; norm_num
  · intro i; fin_cases i <;> simp [mbEquimodularMat, mbBoundaryMat]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [mbEquimodularMat, mbBoundaryMat]
  · ext i
    fin_cases i <;>
      simp [mbEquimodularMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- **Complete Theorem 5(ii) Reducible Two-SCC Adaptive Scaling Law (`A_{2SCC}(α)`):**
    (1) `det(x I - A_{2SCC}(α)) = (x - 1)(x + 1)(x - 4)(x - 8)` independent of `α`;
    (2) At `α = 5`, `3 ∈ G(A_{2SCC}(5))`, yet `x = (20, 20, 1, 1)` strictly contracts every row;
    (3) For every `α > 0` and `ε > 0` under `x = (1, 1, ε, ε)`, strict row contraction at `z = 3`
        holds if and only if `ε < 2 / α`. -/
public theorem two_scc_adaptive_scaling_complete :
    (∀ (α : ℝ) (x : ℂ),
      (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - twoSccMat α).det =
        (x - 1) * (x + 1) * (x - 4) * (x - 8))
    ∧ (memGersgorin (twoSccMat 5) (3 : ℂ)
        ∧ ∀ i : Fin 4,
            (∑ j ∈ Finset.univ.erase i, ‖twoSccMat 5 i j‖ * (![20, 20, 1, 1] : Fin 4 → ℝ) j)
              / (![20, 20, 1, 1] : Fin 4 → ℝ) i < ‖(3 : ℂ) - twoSccMat 5 i i‖)
    ∧ (∀ (α ε : ℝ), 0 < α → 0 < ε →
        ((∀ i : Fin 4,
            (∑ j ∈ Finset.univ.erase i, ‖twoSccMat α i j‖ * (![1, 1, ε, ε] : Fin 4 → ℝ) j)
              / (![1, 1, ε, ε] : Fin 4 → ℝ) i < ‖(3 : ℂ) - twoSccMat α i i‖)
          ↔ ε < 2 / α)) := by
  have hdiag : ∀ (α : ℝ) (i : Fin 4), ‖(3 : ℂ) - twoSccMat α i i‖ = 3 := by
    intro α i
    match i with
    | 0 => simp [twoSccMat]
    | 1 => simp [twoSccMat]
    | 2 =>
      have : (3 : ℂ) - twoSccMat α 2 2 = ((-3 : ℝ) : ℂ) := by simp [twoSccMat]; norm_num
      rw [this, Complex.norm_real]; norm_num
    | 3 =>
      have : (3 : ℂ) - twoSccMat α 3 3 = ((-3 : ℝ) : ℂ) := by simp [twoSccMat]; norm_num
      rw [this, Complex.norm_real]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro α x
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.succAbove, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, twoSccMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    norm_num
    ring
  · refine ⟨⟨0, ?_⟩, ?_⟩
    · rw [hdiag 5 0]
      have : deletedRowSum (twoSccMat 5) 0 = 6 := by
        simp [deletedRowSum, twoSccMat, Fin.sum_univ_four]; norm_num
      rw [this]; norm_num
    · intro i
      rw [hdiag 5 i]
      fin_cases i <;> simp [twoSccMat, Fin.sum_univ_four] <;> norm_num
  · intro α ε hα hε
    have hrow0 :
        (∑ j ∈ Finset.univ.erase (0 : Fin 4), ‖twoSccMat α 0 j‖ * (![1, 1, ε, ε] : Fin 4 → ℝ) j)
          / (![1, 1, ε, ε] : Fin 4 → ℝ) 0 = 1 + α * ε := by
      simp [twoSccMat, Fin.sum_univ_four, Complex.norm_real, abs_of_pos hα]
    have hrow1 :
        (∑ j ∈ Finset.univ.erase (1 : Fin 4), ‖twoSccMat α 1 j‖ * (![1, 1, ε, ε] : Fin 4 → ℝ) j)
          / (![1, 1, ε, ε] : Fin 4 → ℝ) 1 = 1 := by
      simp [twoSccMat, Fin.sum_univ_four]
    have hrow2 :
        (∑ j ∈ Finset.univ.erase (2 : Fin 4), ‖twoSccMat α 2 j‖ * (![1, 1, ε, ε] : Fin 4 → ℝ) j)
          / (![1, 1, ε, ε] : Fin 4 → ℝ) 2 = 2 := by
      simp [twoSccMat, Fin.sum_univ_four]
      field_simp [ne_of_gt hε]
    have hrow3 :
        (∑ j ∈ Finset.univ.erase (3 : Fin 4), ‖twoSccMat α 3 j‖ * (![1, 1, ε, ε] : Fin 4 → ℝ) j)
          / (![1, 1, ε, ε] : Fin 4 → ℝ) 3 = 2 := by
      simp [twoSccMat, Fin.sum_univ_four]
      field_simp [ne_of_gt hε]
    constructor
    · intro hall
      have h0 := hall 0
      rw [hdiag α 0, hrow0] at h0
      rw [lt_div_iff₀ hα]
      linarith
    · intro hlt i
      rw [hdiag α i]
      match i with
      | 0 =>
        rw [hrow0]
        have hmul : α * ε < 2 := by rwa [lt_div_iff₀ hα, mul_comm] at hlt
        linarith
      | 1 => rw [hrow1]; norm_num
      | 2 => rw [hrow2]; norm_num
      | 3 => rw [hrow3]; norm_num

end

end MorpheusSGI21.API
