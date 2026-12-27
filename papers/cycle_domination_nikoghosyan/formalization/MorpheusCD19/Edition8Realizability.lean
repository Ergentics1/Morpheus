-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Tactic
public import MorpheusCD19.DualityAndKelmans
public import MorpheusCD19.ExtremalFamilies
public import MorpheusCD19.TelescopingRepairs

/-!
# Edition-8 Tier-`V1` Realizability & Cut Dichotomy (`MorpheusCD19.Edition8Realizability`)

Closes December 27, 2026 moderation points `MC-1`, `MC-2`, and `MC-4` directly at Tier `V1` over
Mathlib4 `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.induce`, and `SimpleGraph.Walk.IsCycle`:

1. **Universal Kelmans Cut Dichotomy & Exact `(*_k)` Iff (`MC-4`, Theorem 9):**
   For any finite `k`-connected `SimpleGraph V`, distinct `u, v : V`, and `G' = kelmansShift G u v`:
   every disconnecting `S : Finset V` with `S.card < k` satisfies `u ∉ S` AND either `v ∈ S`
   or (`¬ G.Adj u v ∧ (∀ w, G'.Adj u w → w ∈ S) ∧ G'.degree u ≤ S.card`); yields the exact iff
   characterization of `k`-connectivity of `G'` plus the `Fin 5` `G_5^cut = C_5` (`c5Graph`,
   edges `{01, 02, 13, 24, 34}` matching Theorem 18) witness where `S = {1}` disconnects `G[0 → 3]`
   while `3 ∉ S` and `C_5 - {1}` remains connected.
2. **Residual `r_2` Witness Separation (`MC-2`, Theorem 12):**
   Proves `H(5, 4)` (`nikoghosyanJoinGraph 5 4`) has `|N_P(26)| = 3` (`r_2 = 4 - 3 = 1 ≠ 0`,
   outside `r_2 = 0`), while `pathJoinGraph (q + 4) 4` (`K_{q+4} ∨ (q+5) P_4`) genuinely satisfies
   `r = 0, r_2 = 0, e = 0` on its uncovered `P_4` petal for every `q ≥ 1`.
3. **Theorem 19 (`four_vertex_longest_path_no_c4_endpoint_deg`, `MC-1`/`MC-2`):**
   Universal Tier-`V1` `SimpleGraph V` 4-vertex longest residual path no-`C_4` endpoint lemma.
-/

@[expose] public section

namespace MorpheusCD19

open scoped BigOperators

/-! ### Standalone Canonical Graph Definition (Byte-Identical with `Challenge.lean`) -/

/-- `5`-cycle `G_5^cut = C_5 = (0, 1, 3, 4, 2, 0)` on `Fin 5` (edges `{01, 02, 13, 24, 34}`
matching Theorem 18), witnessing Case (a) of repaired Theorem 23(1) under shift `0 → 3` with
`1`-separator `S = {1}` (`3 ∉ S`). -/
def c5Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    a ≠ b ∧
    (((a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1)) ∨
     ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)) ∨
     ((a.val = 1 ∧ b.val = 3) ∨ (b.val = 1 ∧ a.val = 3)) ∨
     ((a.val = 2 ∧ b.val = 4) ∨ (b.val = 2 ∧ a.val = 4)) ∨
     ((a.val = 3 ∧ b.val = 4) ∨ (b.val = 3 ∧ a.val = 4)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun p => Or.inl (Or.symm p)) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inl (Or.symm p))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inl (Or.symm p)))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p)))))
                 (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.symm p))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance c5GraphDecidable : DecidableRel c5Graph.Adj :=
  fun _ _ => instDecidableAnd

/-! ### Finite `Fin 5` Vertex-Deletion BFS 2-Connectivity Helper -/

/-- Bounded BFS reachability inside `G - {z}` on `Fin 5`. -/
def fin5Bfs (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (z root : Fin 5) : ℕ → Fin 5 → Bool
  | 0, v => decide (v = root)
  | n + 1, v =>
    if v = z then false
    else if fin5Bfs G z root n v then true
    else (List.finRange 5).any (fun w => fin5Bfs G z root n w && decide (G.Adj w v))

private theorem fin5Bfs_sound (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (z root : Fin 5) (hroot : root ≠ z) :
    ∀ (n : ℕ) (v : Fin 5), fin5Bfs G z root n v = true →
      ∃ hv : v ≠ z, (G.induce {x : Fin 5 | x ≠ z}).Reachable ⟨root, hroot⟩ ⟨v, hv⟩
  | 0, v, h => by
    have heq : v = root := of_decide_eq_true h
    subst heq
    exact ⟨hroot, SimpleGraph.Reachable.refl _⟩
  | n + 1, v, h => by
    dsimp only [fin5Bfs] at h
    by_cases hvz : v = z
    · rw [ite_eq_left hvz] at h; cases h
    · rw [ite_eq_right hvz] at h
      cases hprev : fin5Bfs G z root n v with
      | true => exact fin5Bfs_sound G z root hroot n v hprev
      | false =>
        rw [hprev] at h
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨w, _, hw_reach, hwv_dec⟩
        have hwv : G.Adj w v := of_decide_eq_true hwv_dec
        rcases fin5Bfs_sound G z root hroot n w hw_reach with ⟨hwz, hreach⟩
        have hstep : (G.induce {x : Fin 5 | x ≠ z}).Adj ⟨w, hwz⟩ ⟨v, hvz⟩ := hwv
        exact ⟨hvz, hreach.trans hstep.reachable⟩

/-- Decidable 2-connectivity certification for any `SimpleGraph (Fin 5)` via 4-step BFS. -/
theorem fin5_2conn_from_bfs (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (hbfs : ∀ z v : Fin 5, v ≠ z →
      fin5Bfs G z (if z = 0 then 1 else 0) 4 v = true) :
    ∀ z : Fin 5, (G.induce {v : Fin 5 | v ≠ z}).Connected := by
  intro z
  let root : Fin 5 := if z = 0 then 1 else 0
  have hroot : root ≠ z := by
    dsimp only [root]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz]; decide
    · rw [ite_eq_right hz]; exact fun h => hz h.symm
  have : Nonempty {v : Fin 5 | v ≠ z} := ⟨⟨root, hroot⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hru := (fin5Bfs_sound G z root hroot 4 u (hbfs z u hu)).2
  have hrv := (fin5Bfs_sound G z root hroot 4 v (hbfs z v hv)).2
  exact hru.symm.trans hrv

/-! ### Part 1 (`MC-4`): Universal Tier-`V1` Kelmans Cut Dichotomy, Exact `(*_k)` Iff, & `C_5` Witness -/

private lemma kelmansShift_adj_of_ne_u {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v a b : V) (ha : a ≠ u) (hb : b ≠ u) (hadj : G.Adj a b) :
    (kelmansShift G u v).Adj a b := by
  dsimp only [kelmansShift]
  refine ⟨hadj.ne, ?_⟩
  rw [ite_eq_right ha, ite_eq_right hb]
  by_cases hav : a = v
  · rw [ite_eq_left hav]; exact Or.inl (hav ▸ hadj)
  · rw [ite_eq_right hav]
    by_cases hbv : b = v
    · rw [ite_eq_left hbv]; exact Or.inl (hbv ▸ hadj.symm)
    · rw [ite_eq_right hbv]; exact hadj

private lemma kelmansShift_adj_v_of_u {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v b : V) (huv : u ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (hadj : G.Adj u b) :
    (kelmansShift G u v).Adj v b := by
  dsimp only [kelmansShift]
  refine ⟨hbv.symm, ?_⟩
  rw [ite_eq_right huv.symm, ite_eq_right hbu, ite_eq_left rfl]
  exact Or.inr hadj

/-- Universal Tier-`V1` Kelmans cut dichotomy (`MC-4`, repaired Theorem 23(1)): for ANY finite
`k`-connected `SimpleGraph V`, distinct `u, v : V`, and `G' = kelmansShift G u v`, every
disconnecting `S : Finset V` with `S.card < k` satisfies `u ∉ S`, AND either `v ∈ S` or
(`¬ G.Adj u v ∧ (∀ w, G'.Adj u w → w ∈ S) ∧ G'.degree u ≤ S.card`). -/
theorem kelmans_cut_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (k : ℕ) (huv : u ≠ v)
    (hconn : ∀ T : Finset V, T.card < k → (G.induce {w : V | w ∉ T}).Connected)
    (S : Finset V) (hS : S.card < k)
    (hdisc : ¬ ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected) :
    u ∉ S ∧
    (v ∈ S ∨
      (¬ G.Adj u v ∧
       (∀ w : V, (kelmansShift G u v).Adj u w → w ∈ S) ∧
       (kelmansShift G u v).degree u ≤ S.card)) := by
  set G' := kelmansShift G u v
  have hGS : (G.induce {w : V | w ∉ S}).Connected := hconn S hS
  have hu_not : u ∉ S := by
    intro huS
    apply hdisc
    have : Nonempty {w : V | w ∉ S} := hGS.nonempty
    refine ⟨fun x y => ?_⟩
    obtain ⟨p⟩ := hGS x y
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have ha : a.1 ≠ u := fun h => a.2 (h ▸ huS)
      have hb : b.1 ≠ u := fun h => b.2 (h ▸ huS)
      have hstep : (G'.induce {w : V | w ∉ S}).Adj a b :=
        kelmansShift_adj_of_ne_u G u v a.1 b.1 ha hb hab
      exact hstep.reachable.trans ih
  refine ⟨hu_not, ?_⟩
  by_cases hvS : v ∈ S
  · exact Or.inl hvS
  · right
    have hproj : ∀ x : {w : V | w ∉ S}, x.1 ≠ u →
        (G'.induce {w : V | w ∉ S}).Reachable x ⟨v, hvS⟩ := by
      intro x hx
      let φ : {w : V | w ∉ S} → {w : V | w ∉ S} := fun a =>
        if a.1 = u then ⟨v, hvS⟩ else a
      have hφ_walk : ∀ {a b : {w : V | w ∉ S}}, (G.induce {w : V | w ∉ S}).Walk a b →
          (G'.induce {w : V | w ∉ S}).Reachable (φ a) (φ b) := by
        intro a b p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : (G'.induce {w : V | w ∉ S}).Reachable (φ a) (φ b) := by
            dsimp only [φ]
            have hab' : G.Adj a.1 b.1 := hab
            by_cases hau : a.1 = u
            · rw [ite_eq_left hau]
              have hbu : b.1 ≠ u := fun h => hab'.ne (hau.trans h.symm)
              rw [ite_eq_right hbu]
              by_cases hbv : b.1 = v
              · have : (⟨v, hvS⟩ : {w : V | w ∉ S}) = b := Subtype.ext hbv.symm
                rw [this]
              · have hadj : (G'.induce {w : V | w ∉ S}).Adj ⟨v, hvS⟩ b :=
                  kelmansShift_adj_v_of_u G u v b.1 huv hbu hbv (hau ▸ hab')
                exact hadj.reachable
            · rw [ite_eq_right hau]
              by_cases hbu : b.1 = u
              · rw [ite_eq_left hbu]
                by_cases hav : a.1 = v
                · have : a = ⟨v, hvS⟩ := Subtype.ext hav
                  rw [this]
                · have hadj : (G'.induce {w : V | w ∉ S}).Adj ⟨v, hvS⟩ a :=
                    kelmansShift_adj_v_of_u G u v a.1 huv hau hav (hbu ▸ hab'.symm)
                  exact hadj.reachable.symm
              · rw [ite_eq_right hbu]
                have hadj : (G'.induce {w : V | w ∉ S}).Adj a b :=
                  kelmansShift_adj_of_ne_u G u v a.1 b.1 hau hbu hab'
                exact hadj.reachable
          exact hstep.trans ih
      obtain ⟨p⟩ := hGS x ⟨v, hvS⟩
      have hr := hφ_walk p
      dsimp only [φ] at hr
      rw [ite_eq_right hx, ite_eq_right huv.symm] at hr
      exact hr
    have hall_u : ∀ w : V, G'.Adj u w → w ∈ S := by
      intro w huw
      by_contra hwS
      have hwu : w ≠ u := huw.ne.symm
      have hwv : (G'.induce {z : V | z ∉ S}).Reachable ⟨w, hwS⟩ ⟨v, hvS⟩ := hproj ⟨w, hwS⟩ hwu
      have hstep_uw : (G'.induce {z : V | z ∉ S}).Adj ⟨u, hu_not⟩ ⟨w, hwS⟩ := huw
      have huv_reach : (G'.induce {z : V | z ∉ S}).Reachable ⟨u, hu_not⟩ ⟨v, hvS⟩ :=
        hstep_uw.reachable.trans hwv
      apply hdisc
      have : Nonempty {z : V | z ∉ S} := ⟨⟨v, hvS⟩⟩
      refine ⟨fun a b => ?_⟩
      have ha : (G'.induce {z : V | z ∉ S}).Reachable a ⟨v, hvS⟩ := by
        by_cases hau : a.1 = u
        · have : a = ⟨u, hu_not⟩ := Subtype.ext hau
          rw [this]; exact huv_reach
        · exact hproj a hau
      have hb : (G'.induce {z : V | z ∉ S}).Reachable b ⟨v, hvS⟩ := by
        by_cases hbu : b.1 = u
        · have : b = ⟨u, hu_not⟩ := Subtype.ext hbu
          rw [this]; exact huv_reach
        · exact hproj b hbu
      exact ha.trans hb.symm
    have hnot_adj : ¬ G.Adj u v := by
      intro hadj
      have h' : G'.Adj u v := by
        dsimp only [G', kelmansShift]
        refine ⟨huv, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨hadj, Or.inl rfl⟩
      exact hvS (hall_u v h')
    have hdeg_le : G'.degree u ≤ S.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card (fun w hw => hall_u w ((SimpleGraph.mem_neighborFinset G' u w).mp hw))
    exact ⟨hnot_adj, hall_u, hdeg_le⟩

/-- Exact necessary and sufficient `(*_k)` characterization of `k`-connectivity preservation
under `kelmansShift G u v` for any `k`-connected `G` with `k < Fintype.card V`. -/
theorem kelmans_k_connected_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (k : ℕ) (huv : u ≠ v)
    (hkV : k < Fintype.card V)
    (hconn : ∀ T : Finset V, T.card < k → (G.induce {w : V | w ∉ T}).Connected) :
    (∀ S : Finset V, S.card < k → ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected) ↔
    (k ≤ (kelmansShift G u v).degree u ∧
     ∀ S : Finset V, S.card < k → v ∈ S → u ∉ S →
       ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected) := by
  set G' := kelmansShift G u v
  constructor
  · intro hG'
    refine ⟨?_, fun S hS _ _ => hG' S hS⟩
    by_contra hlt
    push Not at hlt
    set N := G'.neighborFinset u
    have hN_card : N.card < k := by
      rwa [SimpleGraph.card_neighborFinset_eq_degree]
    have hNu : u ∉ N := by
      rw [SimpleGraph.mem_neighborFinset]; exact G'.loopless.irrefl u
    have hcard_ins : (insert u N).card ≤ k := by
      rw [Finset.card_insert_of_notMem hNu]; omega
    have hex_y : ∃ y : V, y ∉ insert u N := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ insert u N := fun x _ => hall x
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    rcases hex_y with ⟨y, hy⟩
    rw [Finset.mem_insert, not_or] at hy
    have hconnN := hG' N hN_card
    obtain ⟨p⟩ := hconnN ⟨u, hNu⟩ ⟨y, hy.2⟩
    cases p with
    | nil => exact hy.1 rfl
    | @cons _ b _ hub _ =>
      have hub' : G'.Adj u b.1 := hub
      exact b.2 ((SimpleGraph.mem_neighborFinset G' u b.1).mpr hub')
  · rintro ⟨hdeg, hcuts⟩ S hS
    by_contra hdisc
    have hd := kelmans_cut_dichotomy G u v k huv hconn S hS hdisc
    rcases hd.2 with hvS | ⟨_, _, hle⟩
    · exact hdisc (hcuts S hS hvS hd.1)
    · omega

/-- Concrete `G_5^cut = C_5` witness demonstrating Case (a) of Theorem 23(1): `C_5` is
`2`-connected, shifting `0 → 3` produces `1`-separator `S = {1}` with `3 ∉ S`, `C_5 - {1}`
remains connected, and vertex `0` is isolated in `G' - {1}` with `deg_{G'}(0) = 1 < 2`. -/
theorem c5_cut_dichotomy_witness :
    (∀ z : Fin 5, (c5Graph.induce {v : Fin 5 | v ≠ z}).Connected) ∧
    (3 : Fin 5) ∉ ({1} : Finset (Fin 5)) ∧
    (c5Graph.induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected ∧
    ¬ ((kelmansShift c5Graph 0 3).induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected ∧
    (kelmansShift c5Graph 0 3).degree 0 = 1 := by
  have h2conn : ∀ z : Fin 5, (c5Graph.induce {v : Fin 5 | v ≠ z}).Connected :=
    fin5_2conn_from_bfs c5Graph (by decide)
  have hS1_conn : (c5Graph.induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected := by
    have h := h2conn 1
    have hset : ({w : Fin 5 | w ∉ ({1} : Finset (Fin 5))} : Set (Fin 5)) = {v : Fin 5 | v ≠ 1} := by
      ext w; simp
    rw [hset]; exact h
  have hnb0 : ∀ w : Fin 5, (kelmansShift c5Graph 0 3).Adj 0 w → w = 1 := by decide
  have hS1_disc : ¬ ((kelmansShift c5Graph 0 3).induce
      {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected := by
    intro hc
    obtain ⟨p⟩ := hc ⟨0, by decide⟩ ⟨3, by decide⟩
    cases p with
    | @cons _ b _ h0b _ =>
      have hb1 : b.1 = 1 := hnb0 b.1 h0b
      exact b.2 (by rw [hb1]; exact Finset.mem_singleton_self 1)
  exact ⟨h2conn, by decide, hS1_conn, hS1_disc, by decide⟩

/-! ### Part 2 (`MC-2`): Tier-`V1` `r_2` Witness Separation on `H(5, 4)` vs. `K_{q+4} ∨ (q+5) P_4` -/

/-- `H(5, 4)` (`nikoghosyanJoinGraph 5 4`) has residual clique `P = {25, 26, 27, 28} ≅ K_4`,
on which `v_2 = 26` has `|N_P(26)| = 3`, so `r_2 = g - |N_P(v_2)| = 4 - 3 = 1 ≠ 0` (outside `r_2 = 0`). -/
theorem h54_residual_k4_r2_eq_one :
    let P : Finset (Fin 29) := {25, 26, 27, 28}
    ((nikoghosyanJoinGraph 5 4).neighborFinset 26 ∩ P).card = 3 ∧ 4 - 3 = 1 := by
  decide

/-- On the uncovered `P_4` petal `P` of `pathJoinGraph (q + 4) 4` (`K_{q+4} ∨ (q+5) P_4`),
the endpoint `p_0` has `|N_P(p_0)| = 1` (`r = 0`), the interior vertex `p_1` has `|N_P(p_1)| = 2`
(`r_2 = 0`), and `p_1` has `0` external neighbors outside `hubs ∪ P` (`e = 0`). -/
theorem pathJoin4_residual_p4_r_r2_e_eq_zero (q : ℕ) (hq : 1 ≤ q) :
    let m := q + 4
    let N := m + (m + 1) * 4
    let G := pathJoinGraph m 4
    let C : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 4)
    let P : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 4 ≤ w.val)
    let p0 : Fin N := ⟨m + m * 4, by omega⟩
    let p1 : Fin N := ⟨m + m * 4 + 1, by omega⟩
    (G.neighborFinset p0 ∩ P).card = 1 ∧
    (G.neighborFinset p1 ∩ P).card = 2 ∧
    (G.neighborFinset p1 \ (C ∪ P)).card = 0 := by
  intro m N G C P p0 p1
  have he0 : (G.neighborFinset p1 \ (C ∪ P)).card = 0 := by
    refine Finset.card_eq_zero.mpr ?_
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union, C, P, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false, not_and, not_not]
    intro _; omega
  have hp0_eq : G.neighborFinset p0 ∩ P = {p1} := by
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, P, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    dsimp only [G, pathJoinGraph, p0, p1]
    constructor
    · rintro ⟨⟨hne, h⟩, hwP⟩
      have h0d : (m + m * 4 - m) / 4 = m := by
        have hs : m + m * 4 - m = 0 + m * 4 := by omega
        rw [hs, Nat.add_mul_div_right _ _ (by omega)]; omega
      have h0r : (m + m * 4 - m) % 4 = 0 := by
        have hs : m + m * 4 - m = 0 + m * 4 := by omega
        rw [hs, Nat.add_mul_mod_self_right]
      rcases h with h1 | h2 | ⟨hdiv, hmod⟩
      · omega
      · omega
      · rw [h0d] at hdiv; rw [h0r] at hmod
        have hrem : (w.val - m) % 4 = 1 := by omega
        have hdm := Nat.div_add_mod (w.val - m) 4
        rw [← hdiv, hrem] at hdm
        exact Fin.ext (by dsimp only; omega)
    · rintro rfl
      refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Or.inr (Or.inr ?_)⟩,
        by dsimp only; omega⟩
      have h0s : m + m * 4 - m = 0 + m * 4 := by omega
      have h1s : m + m * 4 + 1 - m = 1 + m * 4 := by omega
      rw [h0s, h1s, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
        Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
      exact ⟨by omega, Or.inl (by omega)⟩
  let p2 : Fin N := ⟨m + m * 4 + 2, by omega⟩
  have hp1_eq : G.neighborFinset p1 ∩ P = {p0, p2} := by
    ext w
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, P, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    dsimp only [G, pathJoinGraph, p0, p1, p2]
    constructor
    · rintro ⟨⟨hne, h⟩, hwP⟩
      have h1d : (m + m * 4 + 1 - m) / 4 = m := by
        have hs : m + m * 4 + 1 - m = 1 + m * 4 := by omega
        rw [hs, Nat.add_mul_div_right _ _ (by omega)]; omega
      have h1r : (m + m * 4 + 1 - m) % 4 = 1 := by
        have hs : m + m * 4 + 1 - m = 1 + m * 4 := by omega
        rw [hs, Nat.add_mul_mod_self_right]
      rcases h with h1 | h2 | ⟨hdiv, hmod⟩
      · omega
      · omega
      · rw [h1d] at hdiv; rw [h1r] at hmod
        have hdm := Nat.div_add_mod (w.val - m) 4
        rw [← hdiv] at hdm
        rcases hmod with hr2 | hr0
        · right; exact Fin.ext (by dsimp only; omega)
        · left; exact Fin.ext (by dsimp only; omega)
    · rintro (rfl | rfl)
      · refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Or.inr (Or.inr ?_)⟩,
          by dsimp only; omega⟩
        have h0s : m + m * 4 - m = 0 + m * 4 := by omega
        have h1s : m + m * 4 + 1 - m = 1 + m * 4 := by omega
        rw [h0s, h1s, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
          Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
        exact ⟨by omega, Or.inr (by omega)⟩
      · refine ⟨⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, Or.inr (Or.inr ?_)⟩,
          by dsimp only; omega⟩
        have h1s : m + m * 4 + 1 - m = 1 + m * 4 := by omega
        have h2s : m + m * 4 + 2 - m = 2 + m * 4 := by omega
        rw [h1s, h2s, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_div_right _ _ (by omega),
          Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
        exact ⟨by omega, Or.inl (by omega)⟩
  have hp02_ne : p0 ≠ p2 := fun h => by
    have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
  rw [hp0_eq, Finset.card_singleton, hp1_eq, Finset.card_pair hp02_ne]
  exact ⟨rfl, rfl, he0⟩

/-! ### Part 3 (`MC-1` / `MC-2`, Theorem 19): Universal Tier-`V1` 4-Vertex No-`C_4` Endpoint Lemma -/

private theorem mk_induce_4cycle {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {a b c d : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d a) :
    ∃ cyc : (G.induce {w : V | w ∈ R}).Walk ⟨a, ha⟩ ⟨a, ha⟩, cyc.IsCycle ∧ cyc.length = 4 := by
  let a' : {w : V | w ∈ R} := ⟨a, ha⟩
  let b' : {w : V | w ∈ R} := ⟨b, hb⟩
  let c' : {w : V | w ∈ R} := ⟨c, hc⟩
  let d' : {w : V | w ∈ R} := ⟨d, hd⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg Subtype.val h)
  have hac' : a' ≠ c' := fun h => hac (congrArg Subtype.val h)
  have had' : a' ≠ d' := fun h => had (congrArg Subtype.val h)
  have hbc' : b' ≠ c' := fun h => hbc (congrArg Subtype.val h)
  have hbd' : b' ≠ d' := fun h => hbd (congrArg Subtype.val h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg Subtype.val h)
  have e1' : (G.induce {w : V | w ∈ R}).Adj a' b' := e1
  have e2' : (G.induce {w : V | w ∈ R}).Adj b' c' := e2
  have e3' : (G.induce {w : V | w ∈ R}).Adj c' d' := e3
  have e4' : (G.induce {w : V | w ∈ R}).Adj d' a' := e4
  let cyc : (G.induce {w : V | w ∈ R}).Walk a' a' :=
    SimpleGraph.Walk.cons e1' (SimpleGraph.Walk.cons e2' (SimpleGraph.Walk.cons e3'
      (SimpleGraph.Walk.cons e4' SimpleGraph.Walk.nil)))
  refine ⟨cyc, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [cyc], ?_⟩
  · simp [cyc, hbc', hbd', hcd', hab'.symm, hac'.symm, had'.symm]
    exact hac'
  · simp [cyc, hbc', hbd', hcd', hab'.symm, hac'.symm, had'.symm]

/-- Theorem 19 (`MC-1`/`MC-2`): Universal Tier-`V1` `SimpleGraph V` 4-vertex longest residual path
no-`C_4` endpoint-asymmetry lemma. Whenever `P = (v1, v2, v3, v4)` lies in `R` (`Disjoint C R`),
every cycle in `G.induce {w | w ∈ R}` has length `≤ 3`, and `v1, v4` have no residual neighbors
outside `{v1, v2, v3, v4}` (longest-path maximality):
1. `¬ G.Adj v1 v4` and `¬ (G.Adj v1 v3 ∧ G.Adj v2 v4)`;
2. At least one endpoint has `|N_R(v_i)| ≤ 1`, and both have `|N_R(v_i)| ≤ 2`;
3. When every neighbor of `v1` and `v4` lies in `C ∪ R`, at least one endpoint has `≥ δ(G) - 1`
   cycle neighbors while the other has `≥ δ(G) - 2` cycle neighbors. -/
theorem four_vertex_longest_path_no_c4_endpoint_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C R : Finset V)
    (v1 v2 v3 v4 : V)
    (hdisj : Disjoint C R)
    (hv1R : v1 ∈ R) (hv2R : v2 ∈ R) (hv3R : v3 ∈ R) (hv4R : v4 ∈ R)
    (h12_ne : v1 ≠ v2) (h13_ne : v1 ≠ v3) (h14_ne : v1 ≠ v4)
    (h23_ne : v2 ≠ v3) (h24_ne : v2 ≠ v4) (h34_ne : v3 ≠ v4)
    (he12 : G.Adj v1 v2) (he23 : G.Adj v2 v3) (he34 : G.Adj v3 v4)
    (hno_c4 : ∀ (u : {w : V | w ∈ R}) (c : (G.induce {w : V | w ∈ R}).Walk u u),
      c.IsCycle → c.length ≤ 3)
    (hmax1 : G.neighborFinset v1 ∩ R ⊆ {v2, v3, v4})
    (hmax4 : G.neighborFinset v4 ∩ R ⊆ {v1, v2, v3})
    (hcov1 : ∀ w ∈ G.neighborFinset v1, w ∈ C ∨ w ∈ R)
    (hcov4 : ∀ w ∈ G.neighborFinset v4, w ∈ C ∨ w ∈ R) :
    ¬ G.Adj v1 v4 ∧
    ¬ (G.Adj v1 v3 ∧ G.Adj v2 v4) ∧
    ((G.neighborFinset v1 ∩ R).card ≤ 1 ∨ (G.neighborFinset v4 ∩ R).card ≤ 1) ∧
    ((G.neighborFinset v1 ∩ R).card ≤ 2 ∧ (G.neighborFinset v4 ∩ R).card ≤ 2) ∧
    ((G.minDegree - 1 ≤ (G.neighborFinset v1 ∩ C).card ∧
      G.minDegree - 2 ≤ (G.neighborFinset v4 ∩ C).card) ∨
     (G.minDegree - 1 ≤ (G.neighborFinset v4 ∩ C).card ∧
      G.minDegree - 2 ≤ (G.neighborFinset v1 ∩ C).card)) := by
  have hnot14 : ¬ G.Adj v1 v4 := by
    intro h14
    obtain ⟨cyc, hcyc, hlen⟩ := mk_induce_4cycle hv1R hv2R hv3R hv4R
      h12_ne h13_ne h14_ne h23_ne h24_ne h34_ne he12 he23 he34 h14.symm
    have hle := hno_c4 ⟨v1, hv1R⟩ cyc hcyc
    omega
  have hnot_cross : ¬ (G.Adj v1 v3 ∧ G.Adj v2 v4) := by
    rintro ⟨h13, h24⟩
    obtain ⟨cyc, hcyc, hlen⟩ := mk_induce_4cycle hv1R hv2R hv4R hv3R
      h12_ne h14_ne h13_ne h24_ne h23_ne h34_ne.symm he12 h24 he34.symm h13.symm
    have hle := hno_c4 ⟨v1, hv1R⟩ cyc hcyc
    omega
  have hsub1 : G.neighborFinset v1 ∩ R ⊆ {v2, v3} := by
    intro w hw
    have hm := hmax1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with hw2 | hw3 | hw4
    · exact Or.inl hw2
    · exact Or.inr hw3
    · rw [hw4] at hw
      exact absurd ((SimpleGraph.mem_neighborFinset G v1 v4).mp (Finset.mem_inter.mp hw).1) hnot14
  have hsub4 : G.neighborFinset v4 ∩ R ⊆ {v2, v3} := by
    intro w hw
    have hm := hmax4 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with hw1 | hw2 | hw3
    · rw [hw1] at hw
      exact absurd ((SimpleGraph.mem_neighborFinset G v4 v1).mp (Finset.mem_inter.mp hw).1).symm hnot14
    · exact Or.inl hw2
    · exact Or.inr hw3
  have hc1_le2 : (G.neighborFinset v1 ∩ R).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub1) (Finset.card_le_two)
  have hc4_le2 : (G.neighborFinset v4 ∩ R).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub4) (Finset.card_le_two)
  have hone : (G.neighborFinset v1 ∩ R).card ≤ 1 ∨ (G.neighborFinset v4 ∩ R).card ≤ 1 := by
    by_cases h13 : G.Adj v1 v3
    · right
      have h24 : ¬ G.Adj v2 v4 := fun h => hnot_cross ⟨h13, h⟩
      have hsub4' : G.neighborFinset v4 ∩ R ⊆ {v3} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub4 hw) with hw2 | hw3
        · rw [hw2] at hw
          exact absurd ((SimpleGraph.mem_neighborFinset G v4 v2).mp (Finset.mem_inter.mp hw).1).symm h24
        · exact hw3
      exact le_trans (Finset.card_le_card hsub4') (by simp)
    · left
      have hsub1' : G.neighborFinset v1 ∩ R ⊆ {v2} := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub1 hw) with hw2 | hw3
        · rw [hw2]; exact Finset.mem_singleton_self v2
        · rw [Finset.mem_singleton] at hw3; rw [hw3] at hw
          exact absurd ((SimpleGraph.mem_neighborFinset G v1 v3).mp (Finset.mem_inter.mp hw).1) h13
      exact le_trans (Finset.card_le_card hsub1') (by simp)
  have hpart : ∀ v : V, (∀ w ∈ G.neighborFinset v, w ∈ C ∨ w ∈ R) →
      G.minDegree ≤ (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ R).card := by
    intro v hcov
    have hmin : G.minDegree ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v
    have hun : G.neighborFinset v = (G.neighborFinset v ∩ C) ∪ (G.neighborFinset v ∩ R) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hw; rcases hcov w hw with hC | hR
        · exact Or.inl ⟨hw, hC⟩
        · exact Or.inr ⟨hw, hR⟩
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    have hd : Disjoint (G.neighborFinset v ∩ C) (G.neighborFinset v ∩ R) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
    rw [hun, Finset.card_union_of_disjoint hd] at hmin
    exact hmin
  have hp1 := hpart v1 hcov1
  have hp4 := hpart v4 hcov4
  refine ⟨hnot14, hnot_cross, hone, ⟨hc1_le2, hc4_le2⟩, ?_⟩
  rcases hone with h1 | h4
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

end MorpheusCD19
