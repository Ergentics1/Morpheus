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

/-!
# Edition-6 Genuine `V1 SimpleGraph` Bridges & Refutations (`MorpheusCD19.GraphBridges`)

Strengthens Paper #19's Mathlib4 `v4.36.0` Palomar companion from `14/14` to `17/17`
universally quantified theorems by adding three genuine `V1 SimpleGraph` theorems:

15. `c6_kelmans_non_adj_path_lift_refutation`:
    Repairs `UD1` (`ERR-CD-20`) at Tier `V1` over `SimpleGraph (Fin 6)`:
    `c6Graph` (`C_6 = 0-1-2-3-4-5-0`) has non-adjacent shift pair `(2, 5)`, is
    `2`-connected, shifts quadratic potential `24 → 32`, has a length-`3` `(0, 3)`-path,
    caps EVERY simple `(0, 3)`-path (`Walk.IsPath`) universally at `p.length ≤ 3`, lifts
    to an explicit length-`4` simple `(0, 3)`-path (`0-1-5-4-3`) in `kelmansShift c6Graph 2 5`,
    AND formally certifies the negative control `ed5OldG6` (Edition 5's misprinted `8`-edge
    graph) already possessing a pre-shift length-`4` simple `(0, 3)`-path (`0-5-1-4-3`).

16. `graph_v2_external_degree_and_order_bridge`:
    Universally over any finite `SimpleGraph V`, disjoint `C P : Finset V`, vertex `v2`,
    and `k ≥ 1` with `k ≤ P.card` and `(G.neighborFinset v2 ∩ P).card ≤ k - 1`, proves the
    exact graph-level degree partition `G.minDegree + 1 ≤ (G.neighborFinset v2 ∩ C).card + e + k`,
    the exact order lower bound `C.card + k + e ≤ Fintype.card V`, and exact `-e / +e`
    cancellation `∀ B, B ≤ C.card + e → B + k ≤ Fintype.card V` where
    `e := (G.neighborFinset v2 \ (C ∪ P)).card`.

17. `k3_two_vertex_cut_connectivity_lemma`:
    Universally over any finite `k`-connected `SimpleGraph V` containing an isolated
    `K_3` component `{x, y, z}` outside a nonempty cycle vertex set `C` with
    `2 * |N_C(K_3)| ≤ |C|`, proves directly from `k`-connectivity (`G.induce {w | w ∉ S}`):
    (a) exact pigeonhole `|N_C({y, z})| = r2 + r3 + m`;
    (b) all seven connectivity cuts (`k ≤ r1 + r2 + r3 + m`, all three 1-vertex cuts
        `k ≤ r_i + m + 2`, and all three 2-vertex cuts `k ≤ r_i + r_j + m + 1` via
        `S = insert x N_yz`); and
    (c) the unconditional `K_3` circumference floor `4 * k ≤ 2 * (r1 + r2 + r3 + m) + 2 * (m + sg)`,
        formally refuting non-`k`-connected `4k - 2` counterexample claims (`UD3`).
-/

@[expose] public section

namespace MorpheusCD19

open scoped BigOperators

/-! ### Standalone Canonical Graph Definitions (Byte-Identical with `Challenge.lean`) -/

/-- Minimal `2`-connected `6`-cycle `C_6 = (0, 1, 2, 3, 4, 5, 0)` on `Fin 6`
(`x = 0, a = 1, u = 2, y = 3, b = 4, v = 5`, non-adjacent pair `(2, 5)`). -/
def c6Graph : SimpleGraph (Fin 6) where
  Adj a b :=
    a ≠ b ∧ ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val)
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.symm h.2))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance c6GraphDecidable : DecidableRel c6Graph.Adj :=
  fun _ _ => instDecidableAnd

/-- Negative-control graph reproducing Edition 5's misprinted `8`-edge graph on `Fin 6`
(`x = 0, b = 1, u = 2, y = 3, a = 4, v = 5`, edges `{04, 02, 05, 34, 31, 24, 51, 41}`). -/
def ed5OldG6 : SimpleGraph (Fin 6) where
  Adj a b :=
    a ≠ b ∧
    (((a.val = 0 ∧ b.val = 4) ∨ (b.val = 0 ∧ a.val = 4)) ∨
     ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)) ∨
     ((a.val = 0 ∧ b.val = 5) ∨ (b.val = 0 ∧ a.val = 5)) ∨
     ((a.val = 3 ∧ b.val = 4) ∨ (b.val = 3 ∧ a.val = 4)) ∨
     ((a.val = 3 ∧ b.val = 1) ∨ (b.val = 3 ∧ a.val = 1)) ∨
     ((a.val = 2 ∧ b.val = 4) ∨ (b.val = 2 ∧ a.val = 4)) ∨
     ((a.val = 5 ∧ b.val = 1) ∨ (b.val = 5 ∧ a.val = 1)) ∨
     ((a.val = 4 ∧ b.val = 1) ∨ (b.val = 4 ∧ a.val = 1)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun p => Or.inl (Or.symm p)) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inl (Or.symm p))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inl (Or.symm p)))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p)))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))))))
                 (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.symm p))))))))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance ed5OldG6Decidable : DecidableRel ed5OldG6.Adj :=
  fun _ _ => instDecidableAnd

/-! ### Part 1 (Theorem 15): Minimal `C_6` Non-Adjacent Kelmans Refutation & Negative Control -/

private def fin6Bfs (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (z root : Fin 6) : ℕ → Fin 6 → Bool
  | 0, v => decide (v = root)
  | n + 1, v =>
    if v = z then false
    else if fin6Bfs G z root n v then true
    else (List.finRange 6).any (fun w => fin6Bfs G z root n w && decide (G.Adj w v))

private theorem fin6Bfs_sound (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (z root : Fin 6) (hroot : root ≠ z) :
    ∀ (n : ℕ) (v : Fin 6), fin6Bfs G z root n v = true →
      ∃ hv : v ≠ z, (G.induce {x : Fin 6 | x ≠ z}).Reachable ⟨root, hroot⟩ ⟨v, hv⟩
  | 0, v, h => by
    have heq : v = root := of_decide_eq_true h
    subst heq
    exact ⟨hroot, SimpleGraph.Reachable.refl _⟩
  | n + 1, v, h => by
    dsimp only [fin6Bfs] at h
    by_cases hvz : v = z
    · rw [ite_eq_left hvz] at h; cases h
    · rw [ite_eq_right hvz] at h
      cases hprev : fin6Bfs G z root n v with
      | true => exact fin6Bfs_sound G z root hroot n v hprev
      | false =>
        rw [hprev] at h
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨w, _, hw_reach, hwv_dec⟩
        have hwv : G.Adj w v := of_decide_eq_true hwv_dec
        rcases fin6Bfs_sound G z root hroot n w hw_reach with ⟨hwz, hreach⟩
        have hstep : (G.induce {x : Fin 6 | x ≠ z}).Adj ⟨w, hwz⟩ ⟨v, hvz⟩ := hwv
        exact ⟨hvz, hreach.trans hstep.reachable⟩

private theorem c6_2connected :
    ∀ z : Fin 6, (c6Graph.induce {v : Fin 6 | v ≠ z}).Connected := by
  have hbfs : ∀ z v : Fin 6, v ≠ z →
      fin6Bfs c6Graph z (if z = 0 then 1 else 0) 5 v = true := by decide
  intro z
  let root : Fin 6 := if z = 0 then 1 else 0
  have hroot : root ≠ z := by
    dsimp only [root]
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz]; decide
    · rw [ite_eq_right hz]; exact fun h => hz h.symm
  have : Nonempty {v : Fin 6 | v ≠ z} := ⟨⟨root, hroot⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hru := (fin6Bfs_sound c6Graph z root hroot 5 u (hbfs z u hu)).2
  have hrv := (fin6Bfs_sound c6Graph z root hroot 5 v (hbfs z v hv)).2
  exact hru.symm.trans hrv

private theorem c6_path_side_stay {u t : Fin 6} (q : c6Graph.Walk u t)
    (ht : t = 3) (hq : q.IsPath) (h0 : (0 : Fin 6) ∉ q.support) :
    (u = 1 ∨ u = 2 → ∀ w ∈ q.support, w = 1 ∨ w = 2 ∨ w = 3) ∧
    (u = 4 ∨ u = 5 → ∀ w ∈ q.support, w = 4 ∨ w = 5 ∨ w = 3) := by
  induction q with
  | nil =>
    subst ht
    constructor <;> (intro hu; rcases hu with h | h <;> cases h)
  | @cons a b c hab rest ih =>
    have hnodup : (a :: rest.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hq.support_nodup
    have hrest_path : rest.IsPath := hq.of_cons
    have h0_rest : (0 : Fin 6) ∉ rest.support := by
      intro hm; exact h0 (by simp [SimpleGraph.Walk.support_cons, hm])
    have hb_ne0 : b ≠ 0 := fun hb0 => h0_rest (hb0 ▸ SimpleGraph.Walk.start_mem_support rest)
    have hih := ih ht hrest_path h0_rest
    constructor
    · intro ha w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw_rest
      · rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · by_cases hb3 : b = 3
        · subst hb3; subst ht
          have hrest_nil : rest = SimpleGraph.Walk.nil := by
            cases rest with
            | nil => rfl
            | cons hbc' rest' =>
              have h3_in : (3 : Fin 6) ∈ rest'.support := SimpleGraph.Walk.end_mem_support rest'
              have hnd : ((3 : Fin 6) :: rest'.support).Nodup := by
                simpa [SimpleGraph.Walk.support_cons] using hrest_path.support_nodup
              exact absurd h3_in (List.nodup_cons.mp hnd).1
          subst hrest_nil
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_rest
          exact Or.inr (Or.inr hw_rest)
        · have hb_side : b = 1 ∨ b = 2 := by
            rcases ha with rfl | rfl <;> (
              fin_cases b <;>
                first
                | exact Or.inl rfl
                | exact Or.inr rfl
                | exact absurd rfl hb_ne0
                | exact absurd rfl hb3
                | exact absurd hab (by decide))
          exact hih.1 hb_side w hw_rest
    · intro ha w hw
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw_rest
      · rcases ha with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · by_cases hb3 : b = 3
        · subst hb3; subst ht
          have hrest_nil : rest = SimpleGraph.Walk.nil := by
            cases rest with
            | nil => rfl
            | cons hbc' rest' =>
              have h3_in : (3 : Fin 6) ∈ rest'.support := SimpleGraph.Walk.end_mem_support rest'
              have hnd : ((3 : Fin 6) :: rest'.support).Nodup := by
                simpa [SimpleGraph.Walk.support_cons] using hrest_path.support_nodup
              exact absurd h3_in (List.nodup_cons.mp hnd).1
          subst hrest_nil
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_rest
          exact Or.inr (Or.inr hw_rest)
        · have hb_side : b = 4 ∨ b = 5 := by
            rcases ha with rfl | rfl <;> (
              fin_cases b <;>
                first
                | exact Or.inl rfl
                | exact Or.inr rfl
                | exact absurd rfl hb_ne0
                | exact absurd rfl hb3
                | exact absurd hab (by decide))
          exact hih.2 hb_side w hw_rest

private theorem c6_all_03_paths_le_three (p : c6Graph.Walk 0 3) (hp : p.IsPath) :
    p.length ≤ 3 := by
  cases p with
  | @cons _ b _ h0b rest =>
    have hnodup : ((0 : Fin 6) :: rest.support).Nodup := by
      simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
    have h0_not : (0 : Fin 6) ∉ rest.support := (List.nodup_cons.mp hnodup).1
    have hrest_path : rest.IsPath := hp.of_cons
    have hlen : rest.support.toFinset.card = rest.length + 1 := by
      rw [List.toFinset_card_of_nodup hrest_path.support_nodup, SimpleGraph.Walk.length_support]
    have hb15 : b = 1 ∨ b = 5 := by
      fin_cases b
      · exact absurd h0b (by decide)
      · exact Or.inl rfl
      · exact absurd h0b (by decide)
      · exact absurd h0b (by decide)
      · exact absurd h0b (by decide)
      · exact Or.inr rfl
    have hstay := c6_path_side_stay rest rfl hrest_path h0_not
    have hcard_le : rest.support.toFinset.card ≤ 3 := by
      rcases hb15 with rfl | rfl
      · have hsub : rest.support.toFinset ⊆ ({1, 2, 3} : Finset (Fin 6)) := by
          intro w hw
          have hmem := hstay.1 (Or.inl rfl) w (List.mem_toFinset.mp hw)
          rcases hmem with rfl | rfl | rfl <;> decide
        exact le_trans (Finset.card_le_card hsub) (by decide)
      · have hsub : rest.support.toFinset ⊆ ({4, 5, 3} : Finset (Fin 6)) := by
          intro w hw
          have hmem := hstay.2 (Or.inr rfl) w (List.mem_toFinset.mp hw)
          rcases hmem with rfl | rfl | rfl <;> decide
        exact le_trans (Finset.card_le_card hsub) (by decide)
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Theorem 15: Minimal `2`-connected `C_6` non-adjacent Kelmans shift refutation (`UD1` / `ERR-CD-20`)
together with machine-checked negative control on Edition 5's misprinted `8`-edge graph `ed5OldG6`. -/
theorem c6_kelmans_non_adj_path_lift_refutation :
    ¬ c6Graph.Adj 2 5 ∧
    (∀ z : Fin 6, (c6Graph.induce {v : Fin 6 | v ≠ z}).Connected) ∧
    (∑ w : Fin 6, c6Graph.degree w ^ 2) = 24 ∧
    (∑ w : Fin 6, (kelmansShift c6Graph 2 5).degree w ^ 2) = 32 ∧
    (∃ p : c6Graph.Walk 0 3, p.IsPath ∧ p.length = 3) ∧
    (∀ p : c6Graph.Walk 0 3, p.IsPath → p.length ≤ 3) ∧
    (∃ p : (kelmansShift c6Graph 2 5).Walk 0 3, p.IsPath ∧ p.length = 4) ∧
    (∃ p : ed5OldG6.Walk 0 3, p.IsPath ∧ p.length = 4) := by
  refine ⟨by decide, c6_2connected, by decide, by decide, ?_, c6_all_03_paths_le_three, ?_, ?_⟩
  · let p3 : c6Graph.Walk 0 3 :=
      SimpleGraph.Walk.cons (by decide : c6Graph.Adj 0 1) <|
      SimpleGraph.Walk.cons (by decide : c6Graph.Adj 1 2) <|
      SimpleGraph.Walk.cons (by decide : c6Graph.Adj 2 3) SimpleGraph.Walk.nil
    exact ⟨p3, SimpleGraph.Walk.IsPath.mk' (by decide), rfl⟩
  · let p4 : (kelmansShift c6Graph 2 5).Walk 0 3 :=
      SimpleGraph.Walk.cons (by decide : (kelmansShift c6Graph 2 5).Adj 0 1) <|
      SimpleGraph.Walk.cons (by decide : (kelmansShift c6Graph 2 5).Adj 1 5) <|
      SimpleGraph.Walk.cons (by decide : (kelmansShift c6Graph 2 5).Adj 5 4) <|
      SimpleGraph.Walk.cons (by decide : (kelmansShift c6Graph 2 5).Adj 4 3) SimpleGraph.Walk.nil
    exact ⟨p4, SimpleGraph.Walk.IsPath.mk' (by decide), rfl⟩
  · let pold : ed5OldG6.Walk 0 3 :=
      SimpleGraph.Walk.cons (by decide : ed5OldG6.Adj 0 5) <|
      SimpleGraph.Walk.cons (by decide : ed5OldG6.Adj 5 1) <|
      SimpleGraph.Walk.cons (by decide : ed5OldG6.Adj 1 4) <|
      SimpleGraph.Walk.cons (by decide : ed5OldG6.Adj 4 3) SimpleGraph.Walk.nil
    exact ⟨pold, SimpleGraph.Walk.IsPath.mk' (by decide), rfl⟩

/-! ### Part 2 (Theorem 16): Universal `V1 SimpleGraph` `v_2` External-Degree & `-e / +e` Order Bridge -/

/-- Theorem 16: Universal `SimpleGraph V` degree partition and exact `-e / +e` Bondy order cancellation
for any disjoint cycle set `C`, residual path set `P`, vertex `v2`, and connectivity parameter `k ≥ 1`. -/
theorem graph_v2_external_degree_and_order_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C P : Finset V) (v2 : V) (k : ℕ)
    (hdisj : Disjoint C P) (hk1 : 1 ≤ k) (hkP : k ≤ P.card)
    (hNP : (G.neighborFinset v2 ∩ P).card ≤ k - 1) :
    let e := (G.neighborFinset v2 \ (C ∪ P)).card
    G.minDegree + 1 ≤ (G.neighborFinset v2 ∩ C).card + e + k ∧
    C.card + k + e ≤ Fintype.card V ∧
    (∀ B : ℕ, B ≤ C.card + e → B + k ≤ Fintype.card V) := by
  intro e
  set N := G.neighborFinset v2
  set E_ext := N \ (C ∪ P)
  have he_eq : E_ext.card = e := rfl
  have hmin : G.minDegree ≤ N.card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact G.minDegree_le_degree v2
  have hpart_eq : N = (N ∩ C) ∪ (N ∩ P) ∪ E_ext := by
    ext w
    simp only [E_ext, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hwC : w ∈ C <;> by_cases hwP : w ∈ P <;> tauto
  have hd_CP : Disjoint (N ∩ C) (N ∩ P) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj
  have hd_ext : Disjoint ((N ∩ C) ∪ (N ∩ P)) E_ext := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hnot : w ∉ C ∪ P := (Finset.mem_sdiff.mp hw2).2
    rcases Finset.mem_union.mp hw1 with hC | hP
    · exact hnot (Finset.mem_union_left P (Finset.mem_inter.mp hC).2)
    · exact hnot (Finset.mem_union_right C (Finset.mem_inter.mp hP).2)
  have hN_card : N.card = (N ∩ C).card + (N ∩ P).card + e := by
    calc N.card = (((N ∩ C) ∪ (N ∩ P)) ∪ E_ext).card := congrArg Finset.card hpart_eq
      _ = ((N ∩ C) ∪ (N ∩ P)).card + E_ext.card := Finset.card_union_of_disjoint hd_ext
      _ = (N ∩ C).card + (N ∩ P).card + e := by rw [Finset.card_union_of_disjoint hd_CP, he_eq]
  have hd_order : Disjoint (C ∪ P) E_ext := Finset.disjoint_sdiff
  have huniv : C.card + P.card + e ≤ Fintype.card V := by
    have h1 : ((C ∪ P) ∪ E_ext).card ≤ Fintype.card V := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hd_order, Finset.card_union_of_disjoint hdisj, he_eq] at h1
    exact h1
  have hdeg_bd : G.minDegree + 1 ≤ (N ∩ C).card + e + k := by omega
  have hord_bd : C.card + k + e ≤ Fintype.card V := by omega
  refine ⟨hdeg_bd, hord_bd, ?_⟩
  intro B hB
  omega

/-! ### Part 3 (Theorem 17): Universal `V1 SimpleGraph` `K_3` 2-Vertex Cut Connectivity Lemma (`UD3` Refutation) -/

private theorem walk_stays_in_invariant {V : Type*} {G : SimpleGraph V}
    (Q : V → Prop) (hstep : ∀ a b : V, Q a → G.Adj a b → Q b)
    {u v : V} (p : G.Walk u v) (hu : Q u) : Q v := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hstep _ _ hu hadj)

private theorem cut_card_ge_k_of_isolated_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C A S : Finset V) (u0 w0 : V) (k : ℕ)
    (hu0_A : u0 ∈ A) (hu0_S : u0 ∉ S)
    (hw0_C : w0 ∈ C) (hw0_S : w0 ∉ S)
    (hdisj_AC : Disjoint A C)
    (hclosed : ∀ a ∈ A, ∀ b : V, G.Adj a b → b ∈ A ∨ b ∈ S)
    (hconn : ∀ T : Finset V, T.card < k → (G.induce {w : V | w ∉ T}).Connected) :
    k ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have hc := hconn S hlt
  obtain ⟨p⟩ := hc ⟨u0, hu0_S⟩ ⟨w0, hw0_S⟩
  have hw0_A : w0 ∈ A :=
    walk_stays_in_invariant
      (G := G.induce {w : V | w ∉ S})
      (Q := fun x => x.1 ∈ A)
      (fun a b ha hadj => by
        rcases hclosed a.1 ha b.1 hadj with hbA | hbS
        · exact hbA
        · exact absurd hbS b.2)
      p hu0_A
  exact Finset.disjoint_left.mp hdisj_AC hw0_A hw0_C

private theorem finset_card_union3 {α : Type*} [DecidableEq α] (A B C : Finset α)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac, hbc⟩),
    Finset.card_union_of_disjoint hab]

private theorem finset_card_union4 {α : Type*} [DecidableEq α] (A B C D : Finset α)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (had : Disjoint A D) (hbd : Disjoint B D) (hcd : Disjoint C D) :
    (A ∪ B ∪ C ∪ D).card = A.card + B.card + C.card + D.card := by
  have hd3 : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨had, hbd⟩, hcd⟩
  rw [Finset.card_union_of_disjoint hd3, finset_card_union3 A B C hab hac hbc]

private theorem k3_cuts_imply_4k_floor (k r1 r2 r3 m : ℕ)
    (hall : k ≤ r1 + r2 + r3 + m) (h3 : k ≤ r3 + m + 2)
    (h12 : k ≤ r1 + r2 + m + 1) (h13 : k ≤ r1 + r3 + m + 1) (h23 : k ≤ r2 + r3 + m + 1) :
    4 * k ≤ 2 * (r1 + r2 + r3 + m) +
      2 * (m + ((if 0 < r1 then 1 else 0) + (if 0 < r2 then 1 else 0) + (if 0 < r3 then 1 else 0))) := by
  split_ifs <;> omega

private lemma prop_disj_r1_m {a b c : Prop} (h1 : a ∧ ¬ b ∧ ¬ c)
    (h2 : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) : False := by
  rcases h2 with ⟨_, hb⟩ | ⟨_, hc⟩ | ⟨hb, _⟩
  · exact h1.2.1 hb
  · exact h1.2.2 hc
  · exact h1.2.1 hb

private lemma prop_disj_r2_m {a b c : Prop} (h1 : ¬ a ∧ b ∧ ¬ c)
    (h2 : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) : False := by
  rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hc⟩
  · exact h1.1 ha
  · exact h1.1 ha
  · exact h1.2.2 hc

private lemma prop_disj_r3_m {a b c : Prop} (h1 : ¬ a ∧ ¬ b ∧ c)
    (h2 : (a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) : False := by
  rcases h2 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨hb, _⟩
  · exact h1.1 ha
  · exact h1.1 ha
  · exact h1.2.1 hb

private lemma prop_union_23 {a b c : Prop} :
    (b ∨ c) ↔ ((¬ a ∧ b ∧ ¬ c) ∨ (¬ a ∧ ¬ b ∧ c)) ∨ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private lemma prop_union_13 {a b c : Prop} :
    (a ∨ c) ↔ ((a ∧ ¬ b ∧ ¬ c) ∨ (¬ a ∧ ¬ b ∧ c)) ∨ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private lemma prop_union_12 {a b c : Prop} :
    (a ∨ b) ↔ ((a ∧ ¬ b ∧ ¬ c) ∨ (¬ a ∧ b ∧ ¬ c)) ∨ ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private lemma prop_union_123 {a b c : Prop} :
    (a ∨ b ∨ c) ↔ (((a ∧ ¬ b ∧ ¬ c) ∨ (¬ a ∧ b ∧ ¬ c)) ∨ (¬ a ∧ ¬ b ∧ c)) ∨
      ((a ∧ b) ∨ (a ∧ c) ∨ (b ∧ c)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

private theorem k3_two_vertex_cut_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (x y z : V) (k : ℕ)
    (R1 R2 R3 M Nall Nyz Nxz Nxy Nx Ny Nz : Finset V)
    (hC_ne : C.Nonempty)
    (hxC : x ∉ C) (hyC : y ∉ C) (hzC : z ∉ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hiso : ∀ u : V, (u = x ∨ u = y ∨ u = z) → ∀ v : V, G.Adj u v →
      v = x ∨ v = y ∨ v = z ∨ v ∈ C)
    (hsep : 2 * Nall.card ≤ C.card)
    (hconn : ∀ S : Finset V, S.card < k → (G.induce {w : V | w ∉ S}).Connected)
    (mR1 : ∀ w, w ∈ R1 ↔ w ∈ C ∧ G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)
    (mR2 : ∀ w, w ∈ R2 ↔ w ∈ C ∧ ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)
    (mR3 : ∀ w, w ∈ R3 ↔ w ∈ C ∧ ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)
    (mM : ∀ w, w ∈ M ↔ w ∈ C ∧
      ((G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w)))
    (mNall : ∀ w, w ∈ Nall ↔ w ∈ C ∧ (G.Adj x w ∨ G.Adj y w ∨ G.Adj z w))
    (mNyz : ∀ w, w ∈ Nyz ↔ w ∈ C ∧ (G.Adj y w ∨ G.Adj z w))
    (mNxz : ∀ w, w ∈ Nxz ↔ w ∈ C ∧ (G.Adj x w ∨ G.Adj z w))
    (mNxy : ∀ w, w ∈ Nxy ↔ w ∈ C ∧ (G.Adj x w ∨ G.Adj y w))
    (mNx : ∀ w, w ∈ Nx ↔ w ∈ C ∧ G.Adj x w)
    (mNy : ∀ w, w ∈ Ny ↔ w ∈ C ∧ G.Adj y w)
    (mNz : ∀ w, w ∈ Nz ↔ w ∈ C ∧ G.Adj z w) :
    let sg := (if 0 < R1.card then 1 else 0) + (if 0 < R2.card then 1 else 0) +
      (if 0 < R3.card then 1 else 0)
    Nyz.card = R2.card + R3.card + M.card ∧
    k ≤ R1.card + R2.card + R3.card + M.card ∧
    (k ≤ R1.card + M.card + 2 ∧ k ≤ R2.card + M.card + 2 ∧ k ≤ R3.card + M.card + 2) ∧
    (k ≤ R1.card + R2.card + M.card + 1 ∧ k ≤ R1.card + R3.card + M.card + 1 ∧
      k ≤ R2.card + R3.card + M.card + 1) ∧
    4 * k ≤ 2 * (R1.card + R2.card + R3.card + M.card) + 2 * (M.card + sg) := by
  have hNall_lt : Nall.card < C.card := by
    have hpos : 0 < C.card := Finset.card_pos.mpr hC_ne
    omega
  have hw0_ex : ∃ w0 ∈ C, w0 ∉ Nall := by
    by_contra hall
    push Not at hall
    have hsub : C ⊆ Nall := fun w hw => hall w hw
    have hle := Finset.card_le_card hsub
    omega
  rcases hw0_ex with ⟨w0, hw0C, hw0_not_Nall⟩
  have hw0_nadj : ¬ G.Adj x w0 ∧ ¬ G.Adj y w0 ∧ ¬ G.Adj z w0 :=
    ⟨fun h => hw0_not_Nall ((mNall w0).mpr ⟨hw0C, Or.inl h⟩),
     fun h => hw0_not_Nall ((mNall w0).mpr ⟨hw0C, Or.inr (Or.inl h)⟩),
     fun h => hw0_not_Nall ((mNall w0).mpr ⟨hw0C, Or.inr (Or.inr h)⟩)⟩
  have hd12 : Disjoint R1 R2 := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact ((mR2 w).mp h2).2.1 ((mR1 w).mp h1).2.1
  have hd13 : Disjoint R1 R3 := by
    rw [Finset.disjoint_left]; intro w h1 h3
    exact ((mR3 w).mp h3).2.1 ((mR1 w).mp h1).2.1
  have hd23 : Disjoint R2 R3 := by
    rw [Finset.disjoint_left]; intro w h2 h3
    exact ((mR3 w).mp h3).2.2.1 ((mR2 w).mp h2).2.2.1
  have hd1M : Disjoint R1 M := by
    rw [Finset.disjoint_left]; intro w h1 hMw
    exact prop_disj_r1_m ((mR1 w).mp h1).2 ((mM w).mp hMw).2
  have hd2M : Disjoint R2 M := by
    rw [Finset.disjoint_left]; intro w h2 hMw
    exact prop_disj_r2_m ((mR2 w).mp h2).2 ((mM w).mp hMw).2
  have hd3M : Disjoint R3 M := by
    rw [Finset.disjoint_left]; intro w h3 hMw
    exact prop_disj_r3_m ((mR3 w).mp h3).2 ((mM w).mp hMw).2
  have hNyz_eq : Nyz = R2 ∪ R3 ∪ M := by
    ext w
    simp only [Finset.mem_union, mNyz, mR2, mR3, mM]
    constructor
    · rintro ⟨hwC, hbc⟩
      rcases prop_union_23.mp hbc with (h2 | h3) | hm
      · exact Or.inl (Or.inl ⟨hwC, h2⟩)
      · exact Or.inl (Or.inr ⟨hwC, h3⟩)
      · exact Or.inr ⟨hwC, hm⟩
    · rintro ((⟨hwC, h2⟩ | ⟨hwC, h3⟩) | ⟨hwC, hm⟩)
      · exact ⟨hwC, prop_union_23.mpr (Or.inl (Or.inl h2))⟩
      · exact ⟨hwC, prop_union_23.mpr (Or.inl (Or.inr h3))⟩
      · exact ⟨hwC, prop_union_23.mpr (Or.inr hm)⟩
  have hNxz_eq : Nxz = R1 ∪ R3 ∪ M := by
    ext w
    simp only [Finset.mem_union, mNxz, mR1, mR3, mM]
    constructor
    · rintro ⟨hwC, hac⟩
      rcases prop_union_13.mp hac with (h1 | h3) | hm
      · exact Or.inl (Or.inl ⟨hwC, h1⟩)
      · exact Or.inl (Or.inr ⟨hwC, h3⟩)
      · exact Or.inr ⟨hwC, hm⟩
    · rintro ((⟨hwC, h1⟩ | ⟨hwC, h3⟩) | ⟨hwC, hm⟩)
      · exact ⟨hwC, prop_union_13.mpr (Or.inl (Or.inl h1))⟩
      · exact ⟨hwC, prop_union_13.mpr (Or.inl (Or.inr h3))⟩
      · exact ⟨hwC, prop_union_13.mpr (Or.inr hm)⟩
  have hNxy_eq : Nxy = R1 ∪ R2 ∪ M := by
    ext w
    simp only [Finset.mem_union, mNxy, mR1, mR2, mM]
    constructor
    · rintro ⟨hwC, hab⟩
      rcases prop_union_12.mp hab with (h1 | h2) | hm
      · exact Or.inl (Or.inl ⟨hwC, h1⟩)
      · exact Or.inl (Or.inr ⟨hwC, h2⟩)
      · exact Or.inr ⟨hwC, hm⟩
    · rintro ((⟨hwC, h1⟩ | ⟨hwC, h2⟩) | ⟨hwC, hm⟩)
      · exact ⟨hwC, prop_union_12.mpr (Or.inl (Or.inl h1))⟩
      · exact ⟨hwC, prop_union_12.mpr (Or.inl (Or.inr h2))⟩
      · exact ⟨hwC, prop_union_12.mpr (Or.inr hm)⟩
  have hNall_eq : Nall = R1 ∪ R2 ∪ R3 ∪ M := by
    ext w
    simp only [Finset.mem_union, mNall, mR1, mR2, mR3, mM]
    constructor
    · rintro ⟨hwC, habc⟩
      rcases prop_union_123.mp habc with ((h1 | h2) | h3) | hm
      · exact Or.inl (Or.inl (Or.inl ⟨hwC, h1⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hwC, h2⟩))
      · exact Or.inl (Or.inr ⟨hwC, h3⟩)
      · exact Or.inr ⟨hwC, hm⟩
    · rintro (((⟨hwC, h1⟩ | ⟨hwC, h2⟩) | ⟨hwC, h3⟩) | ⟨hwC, hm⟩)
      · exact ⟨hwC, prop_union_123.mpr (Or.inl (Or.inl (Or.inl h1)))⟩
      · exact ⟨hwC, prop_union_123.mpr (Or.inl (Or.inl (Or.inr h2)))⟩
      · exact ⟨hwC, prop_union_123.mpr (Or.inl (Or.inr h3))⟩
      · exact ⟨hwC, prop_union_123.mpr (Or.inr hm)⟩
  have hNyz_card : Nyz.card = R2.card + R3.card + M.card :=
    (congrArg Finset.card hNyz_eq).trans (finset_card_union3 R2 R3 M hd23 hd2M hd3M)
  have hNxz_card : Nxz.card = R1.card + R3.card + M.card :=
    (congrArg Finset.card hNxz_eq).trans (finset_card_union3 R1 R3 M hd13 hd1M hd3M)
  have hNxy_card : Nxy.card = R1.card + R2.card + M.card :=
    (congrArg Finset.card hNxy_eq).trans (finset_card_union3 R1 R2 M hd12 hd1M hd2M)
  have hNall_card : Nall.card = R1.card + R2.card + R3.card + M.card :=
    (congrArg Finset.card hNall_eq).trans (finset_card_union4 R1 R2 R3 M hd12 hd13 hd23 hd1M hd2M hd3M)
  have hNx_le : Nx.card ≤ R1.card + M.card := by
    have hsub : Nx ⊆ R1 ∪ M := by
      intro w hw
      rcases (mNx w).mp hw with ⟨hwC, hxw⟩
      rw [Finset.mem_union, mR1, mM]
      by_cases hyw : G.Adj y w
      · exact Or.inr ⟨hwC, Or.inl ⟨hxw, hyw⟩⟩
      · by_cases hzw : G.Adj z w
        · exact Or.inr ⟨hwC, Or.inr (Or.inl ⟨hxw, hzw⟩)⟩
        · exact Or.inl ⟨hwC, hxw, hyw, hzw⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_union_of_disjoint hd1M])
  have hNy_le : Ny.card ≤ R2.card + M.card := by
    have hsub : Ny ⊆ R2 ∪ M := by
      intro w hw
      rcases (mNy w).mp hw with ⟨hwC, hyw⟩
      rw [Finset.mem_union, mR2, mM]
      by_cases hxw : G.Adj x w
      · exact Or.inr ⟨hwC, Or.inl ⟨hxw, hyw⟩⟩
      · by_cases hzw : G.Adj z w
        · exact Or.inr ⟨hwC, Or.inr (Or.inr ⟨hyw, hzw⟩)⟩
        · exact Or.inl ⟨hwC, hxw, hyw, hzw⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_union_of_disjoint hd2M])
  have hNz_le : Nz.card ≤ R3.card + M.card := by
    have hsub : Nz ⊆ R3 ∪ M := by
      intro w hw
      rcases (mNz w).mp hw with ⟨hwC, hzw⟩
      rw [Finset.mem_union, mR3, mM]
      by_cases hxw : G.Adj x w
      · exact Or.inr ⟨hwC, Or.inr (Or.inl ⟨hxw, hzw⟩)⟩
      · by_cases hyw : G.Adj y w
        · exact Or.inr ⟨hwC, Or.inr (Or.inr ⟨hyw, hzw⟩)⟩
        · exact Or.inl ⟨hwC, hxw, hyw, hzw⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_union_of_disjoint hd3M])
  have hk_all : k ≤ R1.card + R2.card + R3.card + M.card := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({x, y, z} : Finset V) Nall x w0 k
      (by simp) (fun hx => hxC ((mNall x).mp hx).1) hw0C hw0_not_Nall
      (by
        rw [Finset.disjoint_left]; intro w hwA hwC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
        rcases hwA with rfl | rfl | rfl
        · exact hxC hwC
        · exact hyC hwC
        · exact hzC hwC)
      (fun a ha b hab => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases hiso a ha b hab with rfl | rfl | rfl | hbC
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · refine Or.inr ((mNall b).mpr ⟨hbC, ?_⟩)
          rcases ha with rfl | rfl | rfl
          · exact Or.inl hab
          · exact Or.inr (Or.inl hab)
          · exact Or.inr (Or.inr hab))
      hconn
    exact hNall_card ▸ hcut
  have hk_x : k ≤ R1.card + M.card + 2 := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({x} : Finset V) (insert y (insert z Nx)) x w0 k
      (by simp)
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, hxz, fun hx => hxC ((mNx x).mp hx).1⟩)
      hw0C
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hyC (h ▸ hw0C), fun h => hzC (h ▸ hw0C), fun hm => hw0_nadj.1 ((mNx w0).mp hm).2⟩)
      (by rw [Finset.disjoint_singleton_left]; exact hxC)
      (fun a ha b hab => by
        rw [Finset.mem_singleton.mp ha] at hab
        rcases hiso x (Or.inl rfl) b hab with rfl | rfl | rfl | hbC
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mNx b).mpr ⟨hbC, hab⟩))))
      hconn
    have hcard : (insert y (insert z Nx)).card ≤ Nx.card + 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    exact le_trans hcut (le_trans hcard (Nat.add_le_add_right hNx_le 2))
  have hk_y : k ≤ R2.card + M.card + 2 := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({y} : Finset V) (insert x (insert z Ny)) y w0 k
      (by simp)
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy.symm, hyz, fun hy => hyC ((mNy y).mp hy).1⟩)
      hw0C
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hxC (h ▸ hw0C), fun h => hzC (h ▸ hw0C), fun hm => hw0_nadj.2.1 ((mNy w0).mp hm).2⟩)
      (by rw [Finset.disjoint_singleton_left]; exact hyC)
      (fun a ha b hab => by
        rw [Finset.mem_singleton.mp ha] at hab
        rcases hiso y (Or.inr (Or.inl rfl)) b hab with rfl | rfl | rfl | hbC
        · exact Or.inr (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mNy b).mpr ⟨hbC, hab⟩))))
      hconn
    have hcard : (insert x (insert z Ny)).card ≤ Ny.card + 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    exact le_trans hcut (le_trans hcard (Nat.add_le_add_right hNy_le 2))
  have hk_z : k ≤ R3.card + M.card + 2 := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({z} : Finset V) (insert x (insert y Nz)) z w0 k
      (by simp)
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxz.symm, hyz.symm, fun hz => hzC ((mNz z).mp hz).1⟩)
      hw0C
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hxC (h ▸ hw0C), fun h => hyC (h ▸ hw0C), fun hm => hw0_nadj.2.2 ((mNz w0).mp hm).2⟩)
      (by rw [Finset.disjoint_singleton_left]; exact hzC)
      (fun a ha b hab => by
        rw [Finset.mem_singleton.mp ha] at hab
        rcases hiso z (Or.inr (Or.inr rfl)) b hab with rfl | rfl | rfl | hbC
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((mNz b).mpr ⟨hbC, hab⟩))))
      hconn
    have hcard : (insert x (insert y Nz)).card ≤ Nz.card + 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
    exact le_trans hcut (le_trans hcard (Nat.add_le_add_right hNz_le 2))
  have hk_xy : k ≤ R1.card + R2.card + M.card + 1 := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({x, y} : Finset V) (insert z Nxy) x w0 k
      (by simp)
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxz, fun hx => hxC ((mNxy x).mp hx).1⟩)
      hw0C
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hzC (h ▸ hw0C), fun hm => ((mNxy w0).mp hm).2.elim hw0_nadj.1 hw0_nadj.2.1⟩)
      (by
        rw [Finset.disjoint_left]; intro w hwA hwC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
        exact hwA.elim (fun h => hxC (h ▸ hwC)) (fun h => hyC (h ▸ hwC)))
      (fun a ha b hab => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases hiso a (ha.elim Or.inl (fun h => Or.inr (Or.inl h))) b hab with rfl | rfl | rfl | hbC
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (Finset.mem_insert_of_mem ((mNxy b).mpr
            ⟨hbC, ha.elim (fun h => Or.inl (h ▸ hab)) (fun h => Or.inr (h ▸ hab))⟩)))
      hconn
    exact le_trans hcut (hNxy_card ▸ Finset.card_insert_le z Nxy)
  have hk_xz : k ≤ R1.card + R3.card + M.card + 1 := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({x, z} : Finset V) (insert y Nxz) x w0 k
      (by simp)
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy, fun hx => hxC ((mNxz x).mp hx).1⟩)
      hw0C
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hyC (h ▸ hw0C), fun hm => ((mNxz w0).mp hm).2.elim hw0_nadj.1 hw0_nadj.2.2⟩)
      (by
        rw [Finset.disjoint_left]; intro w hwA hwC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
        exact hwA.elim (fun h => hxC (h ▸ hwC)) (fun h => hzC (h ▸ hwC)))
      (fun a ha b hab => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases hiso a (ha.elim Or.inl (fun h => Or.inr (Or.inr h))) b hab with rfl | rfl | rfl | hbC
        · exact Or.inl (by simp)
        · exact Or.inr (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (Finset.mem_insert_of_mem ((mNxz b).mpr
            ⟨hbC, ha.elim (fun h => Or.inl (h ▸ hab)) (fun h => Or.inr (h ▸ hab))⟩)))
      hconn
    exact le_trans hcut (hNxz_card ▸ Finset.card_insert_le y Nxz)
  have hk_yz : k ≤ R2.card + R3.card + M.card + 1 := by
    have hcut := cut_card_ge_k_of_isolated_subset G C ({y, z} : Finset V) (insert x Nyz) y w0 k
      (by simp)
      (by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hxy.symm, fun hy => hyC ((mNyz y).mp hy).1⟩)
      hw0C
      (by
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun h => hxC (h ▸ hw0C), ?_⟩
        intro hmem; exact ((mNyz w0).mp hmem).2.elim hw0_nadj.2.1 hw0_nadj.2.2)
      (by
        rw [Finset.disjoint_left]; intro w hwA hwC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwA
        exact hwA.elim (fun h => hyC (h ▸ hwC)) (fun h => hzC (h ▸ hwC)))
      (fun a ha b hab => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases hiso a (ha.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))) b hab
          with rfl | rfl | rfl | hbC
        · exact Or.inr (by simp)
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr (Finset.mem_insert_of_mem ((mNyz b).mpr
            ⟨hbC, ha.elim (fun h => Or.inl (h ▸ hab)) (fun h => Or.inr (h ▸ hab))⟩)))
      hconn
    exact le_trans hcut (hNyz_card ▸ Finset.card_insert_le x Nyz)
  exact ⟨hNyz_card, hk_all, ⟨hk_x, hk_y, hk_z⟩, ⟨hk_xy, hk_xz, hk_yz⟩,
    k3_cuts_imply_4k_floor k R1.card R2.card R3.card M.card hk_all hk_z hk_xy hk_xz hk_yz⟩

/-- Theorem 17: Universal `V1 SimpleGraph V` `K_3` 2-vertex cut connectivity lemma and unconditional
`4 * k` floor directly from `k`-connectivity, formally refuting non-`k`-connected `4k - 2` claims (`UD3`). -/
theorem k3_two_vertex_cut_connectivity_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (x y z : V) (k : ℕ)
    (hC_ne : C.Nonempty)
    (hxC : x ∉ C) (hyC : y ∉ C) (hzC : z ∉ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hiso : ∀ u : V, (u = x ∨ u = y ∨ u = z) → ∀ v : V, G.Adj u v →
      v = x ∨ v = y ∨ v = z ∨ v ∈ C)
    (hsep : 2 * (C.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card ≤ C.card)
    (hconn : ∀ S : Finset V, S.card < k → (G.induce {w : V | w ∉ S}).Connected) :
    let r1 := (C.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card
    let r2 := (C.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)).card
    let r3 := (C.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)).card
    let m := (C.filter (fun w =>
      (G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w))).card
    let sg := (if 0 < r1 then 1 else 0) + (if 0 < r2 then 1 else 0) + (if 0 < r3 then 1 else 0)
    (C.filter (fun w => G.Adj y w ∨ G.Adj z w)).card = r2 + r3 + m ∧
    k ≤ r1 + r2 + r3 + m ∧
    (k ≤ r1 + m + 2 ∧ k ≤ r2 + m + 2 ∧ k ≤ r3 + m + 2) ∧
    (k ≤ r1 + r2 + m + 1 ∧ k ≤ r1 + r3 + m + 1 ∧ k ≤ r2 + r3 + m + 1) ∧
    4 * k ≤ 2 * (r1 + r2 + r3 + m) + 2 * (m + sg) :=
  k3_two_vertex_cut_core G C x y z k
    (C.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w))
    (C.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w))
    (C.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w))
    (C.filter (fun w =>
      (G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w)))
    (C.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w))
    (C.filter (fun w => G.Adj y w ∨ G.Adj z w))
    (C.filter (fun w => G.Adj x w ∨ G.Adj z w))
    (C.filter (fun w => G.Adj x w ∨ G.Adj y w))
    (C.filter (fun w => G.Adj x w))
    (C.filter (fun w => G.Adj y w))
    (C.filter (fun w => G.Adj z w))
    hC_ne hxC hyC hzC hxy hxz hyz hiso hsep hconn
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    (fun _ => Finset.mem_filter) (fun _ => Finset.mem_filter)
    (fun _ => Finset.mem_filter)

end MorpheusCD19
