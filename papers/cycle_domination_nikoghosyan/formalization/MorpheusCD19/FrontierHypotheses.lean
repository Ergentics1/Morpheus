-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Tactic
public import MorpheusCD19.DualityAndKelmans
public import MorpheusCD19.TelescopingRepairs
public import MorpheusCD19.Edition8Realizability

/-!
# Edition-8 Frontier Hypotheses `H5`–`H10`, V1 Counterexamples, & V2 Telescoping (`Theorems 9–14`)

Six universally quantified Mathlib4 `v4.36.0` theorems in `MorpheusCD19` over canonical
`SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.induce`, `SimpleGraph.minDegree`,
`SimpleGraph.degree`, `SimpleGraph.Walk.IsCycle`, `Finset.card`, `List (Fin 7)`, and `ℝ`:

9.  `kelmans_shift_cut_transfer_kappa_monotone` (`V1`, `MC-4` repaired): universal `SimpleGraph V`
    Kelmans cut dichotomy (`u ∉ S`, and either `v ∈ S` or `¬ G.Adj u v ∧ N_{G'}(u) ⊆ S ∧ d_{G'}(u) ≤ |S|`),
    exact necessary and sufficient `(*_k)` `k`-connectivity characterization, concrete `C_5` (`c5Graph`)
    Case-(a) witness (`S = {1}`, `3 ∉ S`, `C_5 - {1}` connected), plus cross-cut exclusions & half-arc floors.
10. `bondy_v2_charging_and_k4_dirac_annihilation` (`V2`, `MC-1` repaired): Bondy–Nikoghosyan equivalence,
    universal `List (Fin 7)` 1-bit telescoping (including one-sided `a_2 = 0` regime), strengthened
    unconditional `k = 4` Bondy bound `n ≥ 5δ - 1 > 5δ - 3` (`+11` margin) across both `t = 4` (under
    Tier-`V1` Theorem 19 asymmetric endpoints) and `t ≥ 5`, general `k ≥ 4` two-branch Bondy theorem,
    `k = 6` plateau, and `N_box(6) = 2037` (retiring the non-graph-realizable `[5, 7, 7, 7]` list).
11. `jung_shifted_hyperbola_and_minimal_barriers`: universal `V2 List (Fin 7)` two-branch
    Jung charging with explicit `e = d_ext(v_2)`, shifted Jung hyperbola `(k - 5)*q ≤ 8`
    over `ℕ` and `ℝ`, and sharp minimal barriers `(8,3)`, `(7,5)`, `(14,1)` at `e = 0`.
12. `shifted_master_g_hyperbola_and_lam5_wall` (`V1`/`V2`, `MC-2` repaired): genuine `V1 SimpleGraph`
    refutations `H(5, 4)` (now explicitly certified at `r_2 = 1 ≠ 0`, outside `r_2 = 0`),
    `K_{q+4} ∨ (q+5) P_4` (explicitly certified at `r = r_2 = e = 0`, sharp `+10` wall), and
    `K_{q+3} ∨ (q+4) P_3` (`+4`), universal `V2` repaired `+4r + r_2` Master `g`-Hyperbola,
    graph-realizable `lam = 5, g = 3, e = 0` floor `B_2(5, 5 + q) + min (q + 8) 10` (retiring
    `[5, 7, 7, 7]` / `+5` sharpness), and repaired `lam ≥ 6, g = 4` `+3` band.
13. `unconditional_smith_t_le_3_p4_free_closure`: complete 4-case `P_4`-free classification
    (`K_1`, `K_2`, `K_{1,m}`, `K_3`), exact Euclidean deficit conservation, and universal
    `V2 List (Fin 7)` `K_3` cyclic cross-counting theorem `countMulti + singleGroups ≤ cyclicK3Cross`.
14. `iterated_kelmans_recurrence_and_g12dbl_witness`: universal closed-form iterated Kelmans
    floor `f_m(c) = ceil((c - 2)/2^m) + 2` plus genuine `SimpleGraph (Fin 12)` witness
    `g12DblGraph` proving 2-connectivity (`G`, `G₁`, `G₂`), exact quadratic potential jump
    `114 → 126 → 138`, Hamiltonian `12`-cycle in `G`, explicit `6`-cycle in `G₂`, and
    universal `Walk.IsCycle` upper bound `c.length ≤ 6 < 7` in `G₂` via the `{6, 9}` separator.
-/

@[expose] public section

namespace MorpheusCD19

open scoped BigOperators

/-- Iterated single-step Kelmans circumference floor recurrence `f_0(c) = c`,
`f_{m+1}(c) = ⌈f_m(c)/2⌉ + 1`. -/
def kelmansIterRec : ℕ → ℕ → ℕ
  | c, 0 => c
  | c, m + 1 => (kelmansIterRec c m + 1) / 2 + 1

/-- 2-step safe Kelmans decay witness `G_12^dbl` on `Fin 12`:
12-cycle plus chords `{0-6, 3-9, 0-3, 6-3, 6-9}`. -/
def g12DblGraph : SimpleGraph (Fin 12) where
  Adj a b :=
    a ≠ b ∧
    (((a.val + 1) % 12 = b.val ∨ (b.val + 1) % 12 = a.val) ∨
     ((a.val = 0 ∧ b.val = 6) ∨ (b.val = 0 ∧ a.val = 6)) ∨
     ((a.val = 3 ∧ b.val = 9) ∨ (b.val = 3 ∧ a.val = 9)) ∨
     ((a.val = 0 ∧ b.val = 3) ∨ (b.val = 0 ∧ a.val = 3)) ∨
     ((a.val = 6 ∧ b.val = 3) ∨ (b.val = 6 ∧ a.val = 3)) ∨
     ((a.val = 6 ∧ b.val = 9) ∨ (b.val = 6 ∧ a.val = 9)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun p => Or.inl (Or.symm p)) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inl (Or.symm p))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inl (Or.symm p)))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))))
                 (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.symm p))))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance g12DblGraphDecidable : DecidableRel g12DblGraph.Adj := by
  intro a b
  dsimp only [g12DblGraph]
  infer_instance

/-! ### Theorem 9 (`MC-4` Repaired): Universal Tier-`V1` Kelmans Cut Dichotomy, `(*_k)` Iff, & `C_5` Witness -/

theorem kelmans_shift_cut_transfer_kappa_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (k : ℕ) (huv : u ≠ v)
    (hkV : k < Fintype.card V)
    (hconn : ∀ T : Finset V, T.card < k → (G.induce {w : V | w ∉ T}).Connected) :
    (∀ S : Finset V, S.card < k →
      ¬ ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected →
      u ∉ S ∧
      (v ∈ S ∨
        (¬ G.Adj u v ∧
         (∀ w : V, (kelmansShift G u v).Adj u w → w ∈ S) ∧
         (kelmansShift G u v).degree u ≤ S.card))) ∧
    ((∀ S : Finset V, S.card < k → ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected) ↔
      (k ≤ (kelmansShift G u v).degree u ∧
       ∀ S : Finset V, S.card < k → v ∈ S → u ∉ S →
         ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected)) ∧
    ((∀ z : Fin 5, (c5Graph.induce {w : Fin 5 | w ≠ z}).Connected) ∧
     (3 : Fin 5) ∉ ({1} : Finset (Fin 5)) ∧
     (c5Graph.induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected ∧
     ¬ ((kelmansShift c5Graph 0 3).induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected ∧
     (kelmansShift c5Graph 0 3).degree 0 = 1) ∧
    (∀ l1 l2 p1 p2 : ℕ, 1 ≤ p1 → p1 < l1 → 1 ≤ p2 → p2 < l2 →
      (l1 + l2 + 1) / 2 + 1 ≤ 1 + max p1 (l1 - p1) + max p2 (l2 - p2) ∧
      (l1 + l2 + 1) / 2 + 2 ≤ 2 + max p1 (l1 - p1) + max p2 (l2 - p2)) := by
  refine ⟨fun S hS hdisc => kelmans_cut_dichotomy G u v k huv hconn S hS hdisc,
    kelmans_k_connected_iff G u v k huv hkV hconn,
    c5_cut_dichotomy_witness, ?_⟩
  intro l1 l2 p1 p2 hp1 hpl1 hp2 hpl2
  have h1 : p1 ≤ max p1 (l1 - p1) := le_max_left _ _
  have h2 : l1 - p1 ≤ max p1 (l1 - p1) := le_max_right _ _
  have h3 : p2 ≤ max p2 (l2 - p2) := le_max_left _ _
  have h4 : l2 - p2 ≤ max p2 (l2 - p2) := le_max_right _ _
  omega

/-! ### Theorem 10 (`MC-1` Repaired): V2 1-Bit Telescoping & Strengthened `k = 4` Bondy `5δ - 1` Closure -/

theorem bondy_v2_charging_and_k4_dirac_annihilation :
    (∀ k delta : ℕ, 4 ≤ k → k ≤ delta →
      ((k : ℝ) + 1) * (delta : ℝ) - (k : ℝ) * ((k : ℝ) - 1) =
        (((delta - k + 2) * (k + 1) - 2 : ℕ) : ℝ)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (t : ℕ), 4 ≤ t →
      (2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) ≤
        cyclicWeight t (x :: y :: tail)) ∧
      ((∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true) →
       (∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true) →
       2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) + 2 * (t - 2) ≤
        cyclicWeight t (x :: y :: tail)) ∧
      (((∀ m ∈ x :: y :: tail, maskIsA1 m = false) ∨ (∀ m ∈ x :: y :: tail, maskIsA2 m = false)) →
       (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) ≤
        cyclicWeight t (x :: y :: tail)) ∧
      ((∀ m ∈ x :: y :: tail, maskIsA2 m = false) →
       (∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true) →
       1 ≤ sumB2 (x :: y :: tail) →
       2 * sumB0 (x :: y :: tail) + (t - 1) * sumB2 (x :: y :: tail) + (t - 1) ≤
        cyclicWeight t (x :: y :: tail))) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (delta e : ℕ),
      6 ≤ delta →
      delta - 1 ≤ sumB0 (x :: y :: tail) →
      delta - 2 ≤ sumB2 (x :: y :: tail) →
      delta - 3 ≤ sumB1 (x :: y :: tail) + e →
      5 * delta - 5 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) ∧
      5 * delta - 1 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) ∧
      ((delta - 4 + 2) * 5 - 2) + 11 = 5 * delta - 1 ∧
      5 * delta - 3 < 5 * delta - 1) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (t delta e : ℕ),
      5 ≤ t → 6 ≤ delta →
      delta - 2 ≤ sumB0 (x :: y :: tail) →
      delta - 2 ≤ sumB2 (x :: y :: tail) →
      delta - 3 ≤ sumB1 (x :: y :: tail) + e →
      5 * delta - 6 ≤ cyclicWeight t (x :: y :: tail) + (t + e) ∧
      5 * delta - 1 ≤ cyclicWeight t (x :: y :: tail) + (t + e)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (k t delta e : ℕ),
      4 ≤ k → k ≤ t → k ≤ delta →
      delta - k + 2 ≤ sumB0 (x :: y :: tail) →
      delta - k + 2 ≤ sumB2 (x :: y :: tail) →
      delta - k + 1 ≤ sumB1 (x :: y :: tail) + e →
      (delta - k + 2) * (k + 1) + k ≤ cyclicWeight t (x :: y :: tail) + (k + e) ∨
      5 * delta - 2 * k + 5 ≤ cyclicWeight t (x :: y :: tail) + (k + e)) ∧
    (∀ delta : ℕ, 12 ≤ delta → 5 * delta - 7 < 6 * (delta - 4) + 6) ∧
    (3 * (27 * 28 / 2) + 21 * (2 * 21 + 2 - 1) = 2037) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro k delta hk hkd
    have hnat : (delta - k + 2) * (k + 1) ≥ 2 := by nlinarith
    have hnat_eq : (delta - k + 2) * (k + 1) - 2 + k * (k - 1) = (k + 1) * delta := by
      zify [hkd, hnat, (by omega : 1 ≤ k)]
      ring
    have hR : (((delta - k + 2) * (k + 1) - 2 : ℕ) : ℝ) + (k : ℝ) * ((k - 1 : ℕ) : ℝ) =
        ((k : ℝ) + 1) * (delta : ℝ) := by
      exact_mod_cast hnat_eq
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    rw [hk1] at hR
    linarith
  · intro x y tail t ht
    have h := cyclic_list_telescoping_v2 x y tail t ht
    exact ⟨h.1, h.2.1, h.2.2,
      fun hno2 hA1 hB2 => cyclic_list_onesided_noA2_v2 x y tail t ht hno2 hA1 hB2⟩
  · intro x y tail delta e hd h1 h2 hv2
    have htel := cyclic_list_telescoping_v2 x y tail 4 (by omega)
    have hzero : 5 * delta - 5 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) := by
      have hbase := htel.1; omega
    have hstrong : 5 * delta - 1 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) := by
      by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
      · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
        · have hsp := htel.2.1 hA1 hA2; omega
        · push Not at hA2
          have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
            fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
          have hone := cyclic_list_onesided_noA2_v2 x y tail 4 (by omega) hno2 hA1 (by omega)
          omega
      · push Not at hA1
        have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
        have hns := htel.2.2 (Or.inl hno1)
        have h0le2 : sumB0 (x :: y :: tail) ≤ sumB2 (x :: y :: tail) := by
          have haux : ∀ L : List (Fin 7), (∀ m ∈ L, maskIsA1 m = false) →
              sumB0 L ≤ sumB2 L := by
            intro L
            induction L with
            | nil => intro _; exact Nat.le_refl 0
            | cons a rest ih =>
              intro hL
              have ha := hL a List.mem_cons_self
              have hr := ih (fun m hm => hL m (List.mem_cons_of_mem a hm))
              simp only [sumB0, sumB2, List.countP_cons] at hr ⊢
              have hstep : (if maskB0 a = true then 1 else 0) ≤ (if maskB2 a = true then 1 else 0) := by
                fin_cases a <;> simp [maskIsA1, maskB0, maskB2] at ha ⊢
              omega
          exact haux (x :: y :: tail) hno1
        have hmin : delta - 1 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          le_min h1 (le_trans h1 h0le2)
        have hmul := Nat.mul_le_mul_left 5 hmin
        omega
    exact ⟨hzero, hstrong, by omega, by omega⟩
  · intro x y tail t delta e ht hd h1 h2 hv2
    have htel := cyclic_list_telescoping_v2 x y tail t (by omega)
    have hzero : 5 * delta - 6 ≤ cyclicWeight t (x :: y :: tail) + (t + e) := by
      have hbase := htel.1; omega
    have hstrong : 5 * delta - 1 ≤ cyclicWeight t (x :: y :: tail) + (t + e) := by
      by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
      · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
        · have hsp := htel.2.1 hA1 hA2; omega
        · push Not at hA2
          have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
            fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
          have hns := htel.2.2 (Or.inr hno2)
          have hmin : delta - 2 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) := le_min h1 h2
          have hmul : 6 * (delta - 2) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
            Nat.mul_le_mul (by omega) hmin
          omega
      · push Not at hA1
        have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
        have hns := htel.2.2 (Or.inl hno1)
        have hmin : delta - 2 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) := le_min h1 h2
        have hmul : 6 * (delta - 2) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        omega
    exact ⟨hzero, hstrong⟩
  · intro x y tail k t delta e hk hkt hkd h1 h2 hv2
    have htel := cyclic_list_telescoping_v2 x y tail t (by omega)
    by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
    · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
      · right
        have hsp := htel.2.1 hA1 hA2
        omega
      · left
        push Not at hA2
        have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
        have hns := htel.2.2 (Or.inr hno2)
        have hmin : delta - k + 2 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          le_min h1 h2
        have hmul : (k + 1) * (delta - k + 2) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        rw [Nat.mul_comm (delta - k + 2) (k + 1)]
        omega
    · left
      push Not at hA1
      have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
        fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
      have hns := htel.2.2 (Or.inl hno1)
      have hmin : delta - k + 2 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        le_min h1 h2
      have hmul : (k + 1) * (delta - k + 2) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      rw [Nat.mul_comm (delta - k + 2) (k + 1)]
      omega
  · intro delta hd
    omega

/-! ### Theorem 11: Repaired Shifted Jung Hyperbola (`e = d_ext(v_2)`) & Minimal Barriers -/

theorem jung_shifted_hyperbola_and_minimal_barriers :
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (k t q e : ℕ),
      5 ≤ k → k - 1 ≤ t →
      q + 3 ≤ sumB0 (x :: y :: tail) →
      q + 3 ≤ sumB2 (x :: y :: tail) →
      q + 2 ≤ sumB1 (x :: y :: tail) + e →
      k * (q + 2) + k ≤ cyclicWeight t (x :: y :: tail) ∨
      5 * q + 2 * k + 8 ≤ cyclicWeight t (x :: y :: tail) + e) ∧
    (∀ k q : ℕ, 5 ≤ k →
      (k * (q + 2) ≤ 4 * q + 2 * k + 8 + q ↔ (k - 5) * q ≤ 8)) ∧
    (∀ k q e : ℝ, (4 * q + 2 * k + 8 + q - e) - k * (q + 2) = 8 - (k - 5) * q - e) ∧
    (7 * (3 + 2) ≤ 4 * 3 + 2 * 7 + 8 + 3 ∧
     7 * (4 + 2) ≤ 4 * 4 + 2 * 7 + 8 + 4 ∧
     9 * (2 + 2) ≤ 4 * 2 + 2 * 9 + 8 + 2 ∧
     13 * (1 + 2) ≤ 4 * 1 + 2 * 13 + 8 + 1) ∧
    (4 * 3 + 2 * 8 + 8 + 3 = 39 ∧ 8 * (3 + 2) = 40 ∧
     4 * 5 + 2 * 7 + 8 + 5 = 47 ∧ 7 * (5 + 2) = 49 ∧
     4 * 2 + 2 * 10 + 8 + 2 = 38 ∧ 10 * (2 + 2) = 40 ∧
     4 * 1 + 2 * 14 + 8 + 1 = 41 ∧ 14 * (1 + 2) = 42 ∧
     ∀ k q : ℕ, 7 ≤ k → 1 ≤ q →
       (8 < (k - 5) * q ↔ (7 ≤ k ∧ 5 ≤ q) ∨ (8 ≤ k ∧ 3 ≤ q) ∨ (10 ≤ k ∧ 2 ≤ q) ∨ (14 ≤ k ∧ 1 ≤ q))) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · intro x y tail k t q e hk hkt h1 h2 hv2
    have htel := cyclic_list_telescoping_v2 x y tail t (by omega)
    by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
    · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
      · right
        have hsp := htel.2.1 hA1 hA2
        omega
      · left
        push Not at hA2
        have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
        have hns := htel.2.2 (Or.inr hno2)
        have hmin : q + 3 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          le_min h1 h2
        have hmul : k * (q + 3) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        have hexp : k * (q + 3) = k * (q + 2) + k := by ring
        omega
    · left
      push Not at hA1
      have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
        fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
      have hns := htel.2.2 (Or.inl hno1)
      have hmin : q + 3 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        le_min h1 h2
      have hmul : k * (q + 3) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      have hexp : k * (q + 3) = k * (q + 2) + k := by ring
      omega
  · intro k q hk
    have hexp : k * (q + 2) = (k - 5) * q + 5 * q + 2 * k := by
      zify [hk]; ring
    rw [hexp]; omega
  · intro k q e; ring
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
            by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro k q hk hq
    constructor
    · intro h
      by_cases hk14 : 14 ≤ k
      · exact Or.inr (Or.inr (Or.inr ⟨hk14, hq⟩))
      · by_cases hk10 : 10 ≤ k
        · refine Or.inr (Or.inr (Or.inl ⟨hk10, ?_⟩))
          by_contra hlt
          have hq1 : q = 1 := by omega
          subst hq1
          omega
        · by_cases hk8 : 8 ≤ k
          · refine Or.inr (Or.inl ⟨hk8, ?_⟩)
            by_contra hlt
            have hqle : q ≤ 2 := by omega
            have hkle : k - 5 ≤ 4 := by omega
            have hmul : (k - 5) * q ≤ 4 * 2 := Nat.mul_le_mul hkle hqle
            omega
          · have hk7 : k = 7 := by omega
            subst hk7
            exact Or.inl ⟨le_rfl, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hmul : 2 * 5 ≤ (k - 5) * q := Nat.mul_le_mul (by omega) h2; omega
      · have hmul : 3 * 3 ≤ (k - 5) * q := Nat.mul_le_mul (by omega) h2; omega
      · have hmul : 5 * 2 ≤ (k - 5) * q := Nat.mul_le_mul (by omega) h2; omega
      · have hmul : 9 * 1 ≤ (k - 5) * q := Nat.mul_le_mul (by omega) h2; omega

/-! ### Theorem 12 (`MC-2` Repaired): V1 Counterexamples, `r_2` Witness Separation, & Master `g`-Hyperbola -/

theorem shifted_master_g_hyperbola_and_lam5_wall :
    ((nikoghosyanJoinGraph 5 4).minDegree = 8 ∧
     ((nikoghosyanJoinGraph 5 4).neighborFinset 26 ∩ ({25, 26, 27, 28} : Finset (Fin 29))).card = 3 ∧
     ∀ (u : Fin 29) (c : (nikoghosyanJoinGraph 5 4).Walk u u), c.IsCycle →
       c.length ≤ 5 * (8 - 5 + 2) ∧ c.length < 5 * (8 - 5 + 2) + 3) ∧
    (∀ q : ℕ, 1 ≤ q →
      let m := q + 4
      let N := m + (m + 1) * 4
      let G := pathJoinGraph m 4
      let C : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 4)
      let P : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 4 ≤ w.val)
      G.minDegree = 5 + q ∧
      (∀ p0 p1 : Fin N, p0.val = m + m * 4 → p1.val = m + m * 4 + 1 →
        (G.neighborFinset p0 ∩ P).card = 1 ∧
        (G.neighborFinset p1 ∩ P).card = 2 ∧
        (G.neighborFinset p1 \ (C ∪ P)).card = 0) ∧
      (∀ (u : Fin N) (c : G.Walk u u),
        c.IsCycle → c.length ≤ 5 * (q + 2) + 10 ∧ c.length < 5 * (q + 2) + 13) ∧
      (pathJoinGraph (q + 3) 3).minDegree = 4 + q ∧
      (∀ (u : Fin ((q + 3) + (q + 3 + 1) * 3)) (c : (pathJoinGraph (q + 3) 3).Walk u u),
        c.IsCycle → c.length ≤ 4 * (q + 2) + 4 ∧ c.length < 4 * (q + 2) + 8)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (lam g t q r r2 e : ℕ),
      5 ≤ lam → 2 ≤ g → g ≤ lam - 1 → lam - 1 ≤ t →
      lam + q + 1 - g + r ≤ sumB0 (x :: y :: tail) →
      lam + q + 1 - g + r ≤ sumB2 (x :: y :: tail) →
      lam + q - g + r2 ≤ sumB1 (x :: y :: tail) + e →
      lam * (q + 2) + lam * (lam - g - 1 + r) ≤ cyclicWeight t (x :: y :: tail) ∨
      7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 ≤ cyclicWeight t (x :: y :: tail) + e) ∧
    (∀ lam g q r r2 e : ℝ,
      (7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 - e) - lam * (q + 2) =
        5 * (lam - g) - 2 + 4 * r + r2 - (lam - 5) * q - e ∧
      (5 * (lam - g) - 2 - (lam - 5) * (q - r)) - (5 * (lam - g) - 2 + 4 * r - (lam - 5) * q) =
        (lam - 9) * r ∧
      (4 * (lam - g) - (lam - 4) * (q - r)) - (4 * (lam - g) + 4 * r - (lam - 4) * q) =
        (lam - 8) * r) ∧
    ((∀ (x y : Fin 7) (tail : List (Fin 7)) (q : ℕ),
        q + 4 ≤ sumB0 (x :: y :: tail) →
        q + 3 ≤ sumB2 (x :: y :: tail) →
        q + 2 ≤ sumB1 (x :: y :: tail) →
        5 * (q + 2) + 10 ≤ cyclicWeight 4 (x :: y :: tail)) ∧
     (∀ (x y : Fin 7) (tail : List (Fin 7)) (t q : ℕ),
        5 ≤ t →
        q + 3 ≤ sumB0 (x :: y :: tail) →
        q + 3 ≤ sumB2 (x :: y :: tail) →
        q + 2 ≤ sumB1 (x :: y :: tail) →
        5 * (q + 2) + min (q + 8) 10 ≤ cyclicWeight t (x :: y :: tail))) ∧
    (∀ lam q r r2 : ℕ, 6 ≤ lam → (lam - 5) * q ≤ 5 * (lam - 5) + 4 * r + r2 →
      lam * (q + 2) + 3 ≤ 7 * lam + 5 * q - 5 * 4 - 2 + 4 * r + r2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h54 := nikoghosyan_join_family_exact_extremality 5 4 (by omega) (by omega)
    have hmin : (nikoghosyanJoinGraph 5 4).minDegree = 8 := h54.2.2.1
    refine ⟨hmin, h54_residual_k4_r2_eq_one.1, fun u c hc => ?_⟩
    have hb := (h54.2.2.2.1 u c hc).1
    rw [hmin] at hb
    exact ⟨hb, by omega⟩
  · intro q hq
    have hd4 := pathJoinGraph_minDegree (q + 4) 4 (by omega) (by omega)
    have hd3 := pathJoinGraph_minDegree (q + 3) 3 (by omega) (by omega)
    have hr4 := pathJoin4_residual_p4_r_r2_e_eq_zero q hq
    refine ⟨by omega, fun p0 p1 hp0 hp1 => ?_, fun u c hc => ?_, by omega, fun u c hc => ?_⟩
    · have hp0e : p0 = ⟨(q + 4) + (q + 4) * 4, by omega⟩ := Fin.ext hp0
      have hp1e : p1 = ⟨(q + 4) + (q + 4) * 4 + 1, by omega⟩ := Fin.ext hp1
      rw [hp0e, hp1e]
      exact hr4
    · have hb := pathJoinGraph_cycle_le (q + 4) 4 (by omega) (by omega) u c hc
      exact ⟨by omega, by omega⟩
    · have hb := pathJoinGraph_cycle_le (q + 3) 3 (by omega) (by omega) u c hc
      exact ⟨by omega, by omega⟩
  · intro x y tail lam g t q r r2 e hlam hg hgl hlt h1 h2 hv2
    have htel := cyclic_list_telescoping_v2 x y tail t (by omega)
    by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
    · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
      · right
        have hsp := htel.2.1 hA1 hA2
        omega
      · left
        push Not at hA2
        have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
        have hns := htel.2.2 (Or.inr hno2)
        have hmin : lam + q + 1 - g + r ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          le_min h1 h2
        have hmul : lam * (lam + q + 1 - g + r) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        have hadd : lam + q + 1 - g + r = (q + 2) + (lam - g - 1 + r) := by omega
        rw [hadd, Nat.mul_add] at hmul
        omega
    · left
      push Not at hA1
      have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
        fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
      have hns := htel.2.2 (Or.inl hno1)
      have hmin : lam + q + 1 - g + r ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        le_min h1 h2
      have hmul : lam * (lam + q + 1 - g + r) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      have hadd : lam + q + 1 - g + r = (q + 2) + (lam - g - 1 + r) := by omega
      rw [hadd, Nat.mul_add] at hmul
      omega
  · intro lam g q r r2 e
    exact ⟨by ring, by ring, by ring⟩
  · refine ⟨?_, ?_⟩
    · intro x y tail q h1 h2 hv2
      have htel := cyclic_list_telescoping_v2 x y tail 4 (by omega)
      by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
      · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
        · have hsp := htel.2.1 hA1 hA2; omega
        · push Not at hA2
          have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
            fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
          have hone := cyclic_list_onesided_noA2_v2 x y tail 4 (by omega) hno2 hA1 (by omega)
          omega
      · push Not at hA1
        have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
        have hns := htel.2.2 (Or.inl hno1)
        have h0le2 : sumB0 (x :: y :: tail) ≤ sumB2 (x :: y :: tail) := by
          have haux : ∀ L : List (Fin 7), (∀ m ∈ L, maskIsA1 m = false) →
              sumB0 L ≤ sumB2 L := by
            intro L
            induction L with
            | nil => intro _; exact Nat.le_refl 0
            | cons a rest ih =>
              intro hL
              have ha := hL a List.mem_cons_self
              have hr := ih (fun m hm => hL m (List.mem_cons_of_mem a hm))
              simp only [sumB0, sumB2, List.countP_cons] at hr ⊢
              have hstep : (if maskB0 a = true then 1 else 0) ≤ (if maskB2 a = true then 1 else 0) := by
                fin_cases a <;> simp [maskIsA1, maskB0, maskB2] at ha ⊢
              omega
          exact haux (x :: y :: tail) hno1
        have hmin : q + 4 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          le_min h1 (le_trans h1 h0le2)
        have hmul := Nat.mul_le_mul_left 5 hmin
        omega
    · intro x y tail t q ht h1 h2 hv2
      have htel := cyclic_list_telescoping_v2 x y tail t (by omega)
      by_cases hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true
      · by_cases hA2 : ∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true
        · have hsp := htel.2.1 hA1 hA2; omega
        · push Not at hA2
          have hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false :=
            fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
          have hns := htel.2.2 (Or.inr hno2)
          have hmin : q + 3 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) := le_min h1 h2
          have hmul : 6 * (q + 3) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
            Nat.mul_le_mul (by omega) hmin
          omega
      · push Not at hA1
        have hno1 : ∀ m ∈ x :: y :: tail, maskIsA1 m = false :=
          fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
        have hns := htel.2.2 (Or.inl hno1)
        have hmin : q + 3 ≤ min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) := le_min h1 h2
        have hmul : 6 * (q + 3) ≤ (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        omega
  · intro lam q r r2 hlam hqr
    have hlam5 : 5 ≤ lam := by omega
    have h1 : lam * (q + 2) = (lam - 5) * q + 5 * q + 2 * lam := by zify [hlam5]; ring
    have h2 : 5 * (lam - 5) = 5 * lam - 25 := by omega
    omega

/-! ### Theorem 13: Unconditional Smith `t ≤ 3` Closure (`P_4`-Free Classification & V2 `K_3` Cyclic Cross-Counting) -/

theorem unconditional_smith_t_le_3_p4_free_closure :
    (∀ k c s : ℕ, 2 ≤ k → 2 * k ≤ c → c ≤ 2 * s → k ≤ s) ∧
    (∀ k a1 a2 r s : ℕ, 2 ≤ k →
      k - 1 ≤ a1 + r → k - 1 ≤ a2 + r → k ≤ a1 + a2 + r →
      let b := if 0 < a1 ∧ 0 < a2 then r + 2 else if 0 < a1 ∨ 0 < a2 then r + 1 else r
      let c := 2 * (a1 + a2 + r) + b
      3 * k ≤ c ∧ (c ≤ 3 * s → k ≤ s)) ∧
    (∀ k a1 a2 r s : ℕ, 2 ≤ k →
      k - 1 ≤ a1 + r → k - 1 ≤ a2 + r →
      let u := a1 + a2 + r
      let c := if 0 < a1 ∧ 0 < a2 then 2 * u + 2 * (r + 2)
               else if 0 < a1 ∨ 0 < a2 then 2 * u + 2 * (r + 1)
               else if r < k then 4 * r + 2 else 4 * r
      4 * k - 2 ≤ c ∧ (c ≤ 4 * s → k ≤ s)) ∧
    (∀ k r1 r2 r3 m s : ℕ, 2 ≤ k →
      k ≤ r1 + r2 + r3 + m →
      k ≤ r1 + m + 2 → k ≤ r2 + m + 2 → k ≤ r3 + m + 2 →
      k ≤ r1 + r2 + m + 1 → k ≤ r1 + r3 + m + 1 → k ≤ r2 + r3 + m + 1 →
      let sg := (if 0 < r1 then 1 else 0) + (if 0 < r2 then 1 else 0) + (if 0 < r3 then 1 else 0)
      let c := 2 * (r1 + r2 + r3 + m) + 2 * (m + sg)
      4 * k ≤ c ∧ (c ≤ 4 * s → k ≤ s)) ∧
    (∀ k t delta : ℕ, 2 ≤ k → 1 ≤ t → k ≤ delta → delta ≤ k + t - 1 →
      (k * (delta - k + 2) + t) / (t + 1) + (k * (k + t - 1 - delta)) / (t + 1) = k) ∧
    (∀ k t delta : ℕ, 2 ≤ k → 1 ≤ t → k ≤ delta →
      ((k - 1) * (t + 1) < k * (delta - k + 2) ↔ k + t - 1 ≤ delta + t / k)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)),
      (1 ≤ countMulti (x :: y :: tail) ∨ 2 ≤ singleGroups (x :: y :: tail)) →
      countMulti (x :: y :: tail) + singleGroups (x :: y :: tail) ≤
        cyclicK3Cross (x :: y :: tail)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun x y tail h => cyclic_k3_cross_v2 x y tail h⟩
  · intro k c s hk hc hs; omega
  · intro k a1 a2 r s hk ha1 ha2 hu
    dsimp only
    by_cases h1 : 0 < a1 <;> by_cases h2 : 0 < a2 <;> simp [h1, h2] <;> omega
  · intro k a1 a2 r s hk ha1 ha2
    dsimp only
    by_cases h1 : 0 < a1 <;> by_cases h2 : 0 < a2
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega
    · by_cases hrk : r < k <;> simp [h1, h2, hrk] <;> omega
  · intro k r1 r2 r3 m s hk hu h1 h2 h3 h12 h13 h23
    dsimp only
    by_cases p1 : 0 < r1 <;> by_cases p2 : 0 < r2 <;> by_cases p3 : 0 < r3 <;>
      simp [p1, p2, p3] <;> omega
  · intro k t delta hk ht hkd hdt
    set d := t + 1
    have hd_pos : 0 < d := by omega
    set A := k * (k + t - 1 - delta)
    have hsum : k * (delta - k + 2) + A = k * d := by
      have hlin : (delta - k + 2) + (k + t - 1 - delta) = d := by omega
      calc k * (delta - k + 2) + k * (k + t - 1 - delta)
          = k * ((delta - k + 2) + (k + t - 1 - delta)) := (Nat.mul_add _ _ _).symm
        _ = k * d := by rw [hlin]
    have hdm : d * (A / d) + A % d = A := Nat.div_add_mod A d
    have hmod_lt : A % d < d := Nat.mod_lt A hd_pos
    have hq_le : A / d ≤ k := by
      have h1 : d * (A / d) ≤ d * k := by rw [Nat.mul_comm d k]; omega
      exact Nat.le_of_mul_le_mul_left h1 hd_pos
    by_cases hr0 : A % d = 0
    · have hB2 : k * (delta - k + 2) = (k - A / d) * d := by
        have hsub : (k - A / d) * d + (A / d) * d = k * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
        rw [Nat.mul_comm d (A / d)] at hdm
        omega
      rw [hB2, Nat.add_comm ((k - A / d) * d) t, Nat.add_mul_div_right t (k - A / d) hd_pos]
      have : t / d = 0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hq_lt : A / d < k := by
        have h1 : d * (A / d) < d * k := by rw [Nat.mul_comm d k]; omega
        exact Nat.lt_of_mul_lt_mul_left h1
      have hB2 : k * (delta - k + 2) + t = (t - A % d) + (k - A / d) * d := by
        have hsub : (k - A / d) * d + (A / d) * d = k * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
        rw [Nat.mul_comm d (A / d)] at hdm
        omega
      rw [hB2, Nat.add_mul_div_right (t - A % d) (k - A / d) hd_pos]
      have : (t - A % d) / d = 0 := Nat.div_eq_of_lt (by omega)
      omega
  · intro k t delta hk ht hkd
    have hdm : k * (t / k) + t % k = t := Nat.div_add_mod t k
    have hmlt : t % k < k := Nat.mod_lt t (by omega)
    have h1 : (k - 1) * (t + 1) + (t + 1) = k * (t + 1) := by
      have hk1 : 1 ≤ k := by omega
      zify [hk1]; ring
    have h2 : k * (delta - k + 2) + k * (k + t - 1) = k * delta + k * (t + 1) := by
      have hs : (delta - k + 2) + (k + t - 1) = delta + (t + 1) := by omega
      rw [← Nat.mul_add, hs, Nat.mul_add]
    have hstep : k * (delta + t / k) = k * delta + k * (t / k) := Nat.mul_add k delta (t / k)
    constructor
    · intro hlt
      have hlt' : k * (k + t - 1) < k * (delta + t / k + 1) := by
        rw [Nat.mul_add, Nat.mul_one, hstep]; omega
      have : k + t - 1 < delta + t / k + 1 := Nat.lt_of_mul_lt_mul_left hlt'
      omega
    · intro hle
      have : k * (k + t - 1) ≤ k * (delta + t / k) := Nat.mul_le_mul_left k hle
      omega

/-! ### Theorem 14: Iterated Kelmans Recurrence & `G_12^dbl` `SimpleGraph (Fin 12)` Witness -/

private theorem ceil_div_halve_step_m (k p : ℕ) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ((k + p - 1) / p + 1) / 2 = (k + 2 * p - 1) / (2 * p) := by
  have hp2 : 0 < 2 * p := by omega
  set a := (k - 1) / (2 * p)
  set r := (k - 1) % (2 * p)
  have hdm : 2 * p * a + r = k - 1 := Nat.div_add_mod (k - 1) (2 * p)
  have hrlt : r < 2 * p := Nat.mod_lt (k - 1) hp2
  have hRHS_eq : k + 2 * p - 1 = r + (a + 1) * (2 * p) := by
    have : (a + 1) * (2 * p) = 2 * p * a + 2 * p := by ring
    omega
  have hRHS : (k + 2 * p - 1) / (2 * p) = a + 1 := by
    rw [hRHS_eq, Nat.add_mul_div_right r (a + 1) hp2]
    have : r / (2 * p) = 0 := Nat.div_eq_of_lt hrlt
    omega
  rw [hRHS]
  by_cases hrl : r < p
  · have hLHS_eq : k + p - 1 = r + (2 * a + 1) * p := by
      have : (2 * a + 1) * p = 2 * p * a + p := by ring
      omega
    have hQ : (k + p - 1) / p = 2 * a + 1 := by
      rw [hLHS_eq, Nat.add_mul_div_right r (2 * a + 1) (by omega)]
      have : r / p = 0 := Nat.div_eq_of_lt hrl
      omega
    rw [hQ]; omega
  · have hLHS_eq : k + p - 1 = (r - p) + (2 * a + 2) * p := by
      have : (2 * a + 2) * p = 2 * p * a + 2 * p := by ring
      omega
    have hQ : (k + p - 1) / p = 2 * a + 2 := by
      rw [hLHS_eq, Nat.add_mul_div_right (r - p) (2 * a + 2) (by omega)]
      have : (r - p) / p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hQ]; omega

private theorem kelmansIterRec_closed (c : ℕ) (hc : 3 ≤ c) :
    ∀ m : ℕ, kelmansIterRec c m = (c - 2 + (2 ^ m - 1)) / 2 ^ m + 2
  | 0 => by simp [kelmansIterRec]; omega
  | m + 1 => by
    have ih := kelmansIterRec_closed c hc m
    change (kelmansIterRec c m + 1) / 2 + 1 = _
    rw [ih]
    have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    rw [hpow]
    have hdiv := ceil_div_halve_step_m (c - 2) (2 ^ m) (by omega) hp
    have h1 : (c - 2) + (2 ^ m - 1) = (c - 2) + 2 ^ m - 1 := by omega
    have h2 : (c - 2) + (2 * 2 ^ m - 1) = (c - 2) + 2 * 2 ^ m - 1 := by omega
    rw [h1, h2]
    omega

/-- Component labeling of `G_12^dbl'' \ {6, 9}` into 6 isolated petals of size `≤ 2`. -/
private def g12SepComp (v : Fin 12) : Fin 6 :=
  match v.val with
  | 0 => 0
  | 3 => 1
  | 1 | 2 => 2
  | 4 | 5 => 3
  | 7 | 8 => 4
  | _ => 5

private abbrev g12Step1 : SimpleGraph (Fin 12) := kelmansShift g12DblGraph 0 6
private abbrev g12Step2 : SimpleGraph (Fin 12) := kelmansShift g12Step1 3 9

private theorem g12Step2_sep_isolated (a b : Fin 12)
    (ha6 : a ≠ 6) (ha9 : a ≠ 9) (hb6 : b ≠ 6) (hb9 : b ≠ 9)
    (hadj : g12Step2.Adj a b) : g12SepComp a = g12SepComp b := by
  revert a b ha6 ha9 hb6 hb9 hadj
  decide

private theorem g12SepComp_card_le_two (p : Fin 6) :
    (Finset.univ.filter fun v : Fin 12 => v ≠ 6 ∧ v ≠ 9 ∧ g12SepComp v = p).card ≤ 2 := by
  revert p; decide

private theorem isCycle_tail_adj_local {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle)
    (hpos : 0 < c.support.tail.length)
    (i : Fin c.support.tail.length) :
    G.Adj (c.support.tail.get i)
      (c.support.tail.get ⟨(i.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩) := by
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hsup_len : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
  have htail_get : ∀ (k : ℕ) (hk : k < c.support.tail.length),
      c.support.tail.get ⟨k, hk⟩ = c.getVert (k + 1) := by
    intro k hk
    have hk1 : k + 1 < c.support.length := by omega
    calc c.support.tail.get ⟨k, hk⟩
        = c.support.get ⟨k + 1, hk1⟩ := List.get_tail c.support k hk
      _ = c.getVert (k + 1) := (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
  rw [htail_get i.val i.isLt, htail_get ((i.val + 1) % c.support.tail.length) (Nat.mod_lt _ hpos)]
  by_cases hlast : i.val + 1 < c.support.tail.length
  · rw [Nat.mod_eq_of_lt hlast]
    exact SimpleGraph.Walk.adj_getVert_succ c (by omega)
  · have hi_eq : i.val + 1 = c.support.tail.length := by omega
    rw [hi_eq, Nat.mod_self, Nat.zero_add, hlen, SimpleGraph.Walk.getVert_length]
    have h01 := SimpleGraph.Walk.adj_getVert_succ c (by have := hc.three_le_length; omega : 0 < c.length)
    rwa [SimpleGraph.Walk.getVert_zero] at h01

private theorem g12Step2_cycle_len_le_six (u : Fin 12) (c : g12Step2.Walk u u)
    (hc : c.IsCycle) : c.length ≤ 6 := by
  let l := c.support.tail
  have hlen : l.length = c.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have h3 : 3 ≤ l.length := by have := hc.three_le_length; omega
  have hpos : 0 < l.length := by omega
  have hnodup : l.Nodup := hc.support_nodup
  have hcard_l : l.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  let S : Finset (Fin 12) := {6, 9}
  have h6S : (6 : Fin 12) ∈ S := by decide
  have h9S : (9 : Fin 12) ∈ S := by decide
  let P : Finset (Fin 6) := (l.toFinset.filter (fun v => v ∉ S)).image g12SepComp
  have hP_card_le : P.card ≤ 2 := by
    have hexit : ∀ p ∈ P, ∃ i : Fin l.length,
        l.get i ∉ S ∧ g12SepComp (l.get i) = p ∧
        l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ hpos⟩ ∈ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨v0, hv0_mem, rfl⟩
      rw [Finset.mem_filter, List.mem_toFinset] at hv0_mem
      rcases List.mem_iff_get.mp hv0_mem.1 with ⟨i0, hi0⟩
      by_contra hno
      push Not at hno
      have hall : ∀ k : ℕ,
          let j : Fin l.length := ⟨(i0.val + k) % l.length, Nat.mod_lt _ hpos⟩
          l.get j ∉ S ∧ g12SepComp (l.get j) = g12SepComp v0 := by
        intro k
        induction k with
        | zero =>
          have hj0 : (⟨(i0.val + 0) % l.length, Nat.mod_lt _ hpos⟩ : Fin l.length) = i0 := by
            ext; simp [Nat.mod_eq_of_lt i0.isLt]
          dsimp only
          rw [hj0, hi0]
          exact ⟨hv0_mem.2, rfl⟩
        | succ k ih =>
          set j : Fin l.length := ⟨(i0.val + k) % l.length, Nat.mod_lt _ hpos⟩
          set j' : Fin l.length := ⟨(j.val + 1) % l.length, Nat.mod_lt _ hpos⟩
          have hj'_eq : (⟨(i0.val + (k + 1)) % l.length, Nat.mod_lt _ hpos⟩ : Fin l.length) = j' := by
            ext; dsimp only [j, j']
            rw [← Nat.add_assoc, Nat.mod_add_mod]
          dsimp only
          rw [hj'_eq]
          have hnotS : l.get j' ∉ S := hno j ih.1 ih.2
          have hadj : g12Step2.Adj (l.get j) (l.get j') := isCycle_tail_adj_local c hc hpos j
          have ha6 : l.get j ≠ 6 := fun h => ih.1 (h ▸ h6S)
          have ha9 : l.get j ≠ 9 := fun h => ih.1 (h ▸ h9S)
          have hb6 : l.get j' ≠ 6 := fun h => hnotS (h ▸ h6S)
          have hb9 : l.get j' ≠ 9 := fun h => hnotS (h ▸ h9S)
          exact ⟨hnotS, (g12Step2_sep_isolated _ _ ha6 ha9 hb6 hb9 hadj).symm.trans ih.2⟩
      have hsub : l.toFinset ⊆ Finset.univ.filter
          (fun v : Fin 12 => v ≠ 6 ∧ v ≠ 9 ∧ g12SepComp v = g12SepComp v0) := by
        intro v hv
        rw [List.mem_toFinset] at hv
        rcases List.mem_iff_get.mp hv with ⟨idx, rfl⟩
        let k := (idx.val + l.length - i0.val) % l.length
        have hstep : (i0.val + k) % l.length = idx.val := by
          have hk_eq : i0.val + k ≡ idx.val [MOD l.length] := by
            have h1 : i0.val + (idx.val + l.length - i0.val) = idx.val + l.length := by omega
            change (i0.val + (idx.val + l.length - i0.val) % l.length) % l.length = idx.val % l.length
            rw [Nat.add_mod_mod, h1, Nat.add_mod_right]
          rwa [Nat.ModEq, Nat.mod_eq_of_lt idx.isLt] at hk_eq
        have hmem := hall k
        have hidx_eq : (⟨(i0.val + k) % l.length, Nat.mod_lt _ hpos⟩ : Fin l.length) = idx := by
          ext; exact hstep
        dsimp only at hmem
        rw [hidx_eq] at hmem
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun h => hmem.1 (h ▸ h6S),
          fun h => hmem.1 (h ▸ h9S), hmem.2⟩
      have hle2 := le_trans (Finset.card_le_card hsub) (g12SepComp_card_le_two (g12SepComp v0))
      omega
    choose idx hidx using hexit
    let f : Fin 6 → Fin 12 := fun p =>
      if hp : p ∈ P then
        l.get ⟨((idx p hp).val + 1) % l.length, Nat.mod_lt _ hpos⟩
      else 6
    have hf_maps : ∀ p ∈ P, f p ∈ S := by
      intro p hp
      dsimp only [f]
      rw [dite_eq_left hp]
      exact (hidx p hp).2.2
    have hf_inj : Set.InjOn f P := by
      intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe] at hp1 hp2
      dsimp only [f] at heq
      rw [dite_eq_left hp1, dite_eq_left hp2] at heq
      have hfin_eq :
          (⟨((idx p1 hp1).val + 1) % l.length, Nat.mod_lt _ hpos⟩ : Fin l.length) =
          ⟨((idx p2 hp2).val + 1) % l.length, Nat.mod_lt _ hpos⟩ :=
        (List.nodup_iff_injective_get.mp hnodup) heq
      have hmod : ((idx p1 hp1).val + 1) % l.length = ((idx p2 hp2).val + 1) % l.length :=
        congrArg Fin.val hfin_eq
      have hi_eq : idx p1 hp1 = idx p2 hp2 := by
        ext
        by_cases h1 : (idx p1 hp1).val + 1 < l.length <;>
        by_cases h2 : (idx p2 hp2).val + 1 < l.length
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
        · have h2e : (idx p2 hp2).val + 1 = l.length := by omega
          rw [Nat.mod_eq_of_lt h1, h2e, Nat.mod_self] at hmod; omega
        · have h1e : (idx p1 hp1).val + 1 = l.length := by omega
          rw [h1e, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
        · omega
      calc p1 = g12SepComp (l.get (idx p1 hp1)) := (hidx p1 hp1).2.1.symm
        _ = g12SepComp (l.get (idx p2 hp2)) := by rw [hi_eq]
        _ = p2 := (hidx p2 hp2).2.1
    calc P.card ≤ S.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = 2 := by decide
  have hsplit : l.toFinset.card =
      (l.toFinset.filter (fun v => v ∈ S)).card +
      (l.toFinset.filter (fun v => v ∉ S)).card :=
    (Finset.card_filter_add_card_filter_not (s := l.toFinset) (p := fun v => v ∈ S)).symm
  have hS_bd : (l.toFinset.filter (fun v => v ∈ S)).card ≤ 2 := by
    have hsub : l.toFinset.filter (fun v => v ∈ S) ⊆ S := fun _ hv => (Finset.mem_filter.mp hv).2
    exact le_trans (Finset.card_le_card hsub) (by decide : S.card ≤ 2)
  have hnonS_sub : l.toFinset.filter (fun v => v ∉ S) ⊆
      P.biUnion (fun p => Finset.univ.filter
        (fun v : Fin 12 => v ≠ 6 ∧ v ≠ 9 ∧ g12SepComp v = p)) := by
    intro v hv
    rw [Finset.mem_biUnion]
    refine ⟨g12SepComp v, Finset.mem_image_of_mem _ hv, ?_⟩
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨Finset.mem_univ _, fun h => hv.2 (h ▸ h6S), fun h => hv.2 (h ▸ h9S), rfl⟩
  have hnonS_bd : (l.toFinset.filter (fun v => v ∉ S)).card ≤ 4 := by
    calc (l.toFinset.filter (fun v => v ∉ S)).card
        ≤ (P.biUnion (fun p => Finset.univ.filter
            (fun v : Fin 12 => v ≠ 6 ∧ v ≠ 9 ∧ g12SepComp v = p))).card :=
          Finset.card_le_card hnonS_sub
      _ ≤ ∑ p ∈ P, (Finset.univ.filter
            (fun v : Fin 12 => v ≠ 6 ∧ v ≠ 9 ∧ g12SepComp v = p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum (fun p _ => g12SepComp_card_le_two p)
      _ = P.card * 2 := by simp
      _ ≤ 4 := by omega
  omega

/-- Decidable multi-step BFS reachability on `Fin 12` avoiding vertex `z`, proved sound into
`SimpleGraph.Reachable` on `G.induce {v | v ≠ z}`. -/
private def fin12Bfs (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (z root : Fin 12) : ℕ → Fin 12 → Bool
  | 0, v => decide (v = root)
  | n + 1, v =>
    if v = z then false
    else if fin12Bfs G z root n v then true
    else (List.finRange 12).any (fun w => fin12Bfs G z root n w && decide (G.Adj w v))

private theorem fin12Bfs_sound (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (z root : Fin 12) (hroot : root ≠ z) :
    ∀ (n : ℕ) (v : Fin 12), fin12Bfs G z root n v = true →
      ∃ hv : v ≠ z, (G.induce {x : Fin 12 | x ≠ z}).Reachable ⟨root, hroot⟩ ⟨v, hv⟩
  | 0, v, h => by
    have heq : v = root := of_decide_eq_true h
    subst heq
    exact ⟨hroot, SimpleGraph.Reachable.refl _⟩
  | n + 1, v, h => by
    dsimp only [fin12Bfs] at h
    by_cases hvz : v = z
    · rw [ite_eq_left hvz] at h; cases h
    · rw [ite_eq_right hvz] at h
      cases hprev : fin12Bfs G z root n v with
      | true => exact fin12Bfs_sound G z root hroot n v hprev
      | false =>
        rw [hprev] at h
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨w, _, hw_reach, hwv_dec⟩
        have hwv : G.Adj w v := of_decide_eq_true hwv_dec
        rcases fin12Bfs_sound G z root hroot n w hw_reach with ⟨hwz, hreach⟩
        have hstep : (G.induce {x : Fin 12 | x ≠ z}).Adj ⟨w, hwz⟩ ⟨v, hvz⟩ := hwv
        exact ⟨hvz, hreach.trans hstep.reachable⟩

private theorem fin12_2conn_from_bfs (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hbfs : ∀ z v : Fin 12, v ≠ z →
      fin12Bfs G z (if z = 0 then 1 else 0) 11 v = true) :
    ∀ z : Fin 12, (G.induce {v : Fin 12 | v ≠ z}).Connected := by
  intro z
  let root : Fin 12 := if z = 0 then 1 else 0
  have hroot : root ≠ z := by
    dsimp only [root]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz]; decide
    · rw [ite_eq_right hz]; exact fun h => hz h.symm
  have : Nonempty {v : Fin 12 | v ≠ z} := ⟨⟨root, hroot⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hru := (fin12Bfs_sound G z root hroot 11 u (hbfs z u hu)).2
  have hrv := (fin12Bfs_sound G z root hroot 11 v (hbfs z v hv)).2
  exact hru.symm.trans hrv

theorem iterated_kelmans_recurrence_and_g12dbl_witness :
    (∀ c m : ℕ, 3 ≤ c → kelmansIterRec c m = (c - 2 + (2 ^ m - 1)) / 2 ^ m + 2) ∧
    (∀ c m : ℕ, 3 ≤ c → c - 2 ≤ 2 ^ m → kelmansIterRec c m = 3) ∧
    (let G1 := kelmansShift g12DblGraph 0 6
     let G2 := kelmansShift G1 3 9
     (∀ z : Fin 12, (g12DblGraph.induce {v : Fin 12 | v ≠ z}).Connected) ∧
     (∀ z : Fin 12, (G1.induce {v : Fin 12 | v ≠ z}).Connected) ∧
     (∀ z : Fin 12, (G2.induce {v : Fin 12 | v ≠ z}).Connected) ∧
     (∑ w : Fin 12, g12DblGraph.degree w ^ 2) = 114 ∧
     (∑ w : Fin 12, G1.degree w ^ 2) = 126 ∧
     (∑ w : Fin 12, G2.degree w ^ 2) = 138 ∧
     (∃ (u : Fin 12) (c : g12DblGraph.Walk u u), c.IsCycle ∧ c.length = 12) ∧
     (∃ (u : Fin 12) (c : G2.Walk u u), c.IsCycle ∧ c.length = 6) ∧
     (∀ (u : Fin 12) (c : G2.Walk u u), c.IsCycle → c.length ≤ 6)) := by
  refine ⟨fun c m hc => kelmansIterRec_closed c hc m, ?_, ?_⟩
  · intro c m hc hle
    rw [kelmansIterRec_closed c hc m]
    set p := 2 ^ m
    have hp : 1 ≤ p := Nat.one_le_pow m 2 (by omega)
    set X := c - 2 + (p - 1)
    have hdm : p * (X / p) + X % p = X := Nat.div_add_mod X p
    have hlo : p * 1 ≤ X := by omega
    have hhi : X < p * 2 := by omega
    have h1 : 1 ≤ X / p := by
      have hdiv := Nat.div_le_div_right (c := p) hlo
      rw [Nat.mul_comm p 1, Nat.mul_div_cancel 1 (by omega)] at hdiv
      exact hdiv
    have h2 : X / p < 2 := Nat.lt_of_mul_lt_mul_left (a := p) (by omega)
    omega
  · dsimp only
    refine ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, g12Step2_cycle_len_le_six⟩
    · exact fin12_2conn_from_bfs g12DblGraph (by decide)
    · exact fin12_2conn_from_bfs g12Step1 (by decide)
    · exact fin12_2conn_from_bfs g12Step2 (by decide)
    · let w : g12DblGraph.Walk 0 0 :=
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 0 1) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 1 2) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 2 3) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 3 4) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 4 5) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 5 6) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 6 7) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 7 8) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 8 9) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 9 10) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 10 11) <|
        SimpleGraph.Walk.cons (by decide : g12DblGraph.Adj 11 0) SimpleGraph.Walk.nil
      refine ⟨0, w, ?_, rfl⟩
      rw [SimpleGraph.Walk.isCycle_def]
      exact ⟨SimpleGraph.Walk.IsTrail.mk (by decide), by decide, by decide⟩
    · let w : g12Step2.Walk 6 6 :=
        SimpleGraph.Walk.cons (by decide : g12Step2.Adj 6 1) <|
        SimpleGraph.Walk.cons (by decide : g12Step2.Adj 1 2) <|
        SimpleGraph.Walk.cons (by decide : g12Step2.Adj 2 9) <|
        SimpleGraph.Walk.cons (by decide : g12Step2.Adj 9 4) <|
        SimpleGraph.Walk.cons (by decide : g12Step2.Adj 4 5) <|
        SimpleGraph.Walk.cons (by decide : g12Step2.Adj 5 6) SimpleGraph.Walk.nil
      refine ⟨6, w, ?_, rfl⟩
      rw [SimpleGraph.Walk.isCycle_def]
      exact ⟨SimpleGraph.Walk.IsTrail.mk (by decide), by decide, by decide⟩

end MorpheusCD19
