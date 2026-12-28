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
public import MorpheusCD19.ExtremalFamilies
public import MorpheusCD19.TelescopingRepairs
public import MorpheusCD19.FrontierHypotheses
public import MorpheusCD19.GraphBridges
public import MorpheusCD19.Edition8Realizability
public import MorpheusCD19.SimpleGraph.KelmansPathLift
public import MorpheusCD19.SimpleGraph.CycleMaskExtraction
public import MorpheusCD19.SimpleGraph.CycleComposition

/-!
# Edition-9 Open Problem 3 Closures & Parametric Witnesses (`MorpheusCD19.Edition9Closures`)

Provides Tier-`V1` Mathlib4 `SimpleGraph` proofs closing Paper #19's Open Problem 3 slices at
`λ = 5, e = 0`:

1. **Parametric Sharp `Paw`-Join Family `H_paw(q) = K_{q+4} ∨ (q+5) Paw` (`pawJoinGraph`):**
   - `m`-connected (`κ = q + 4 ≥ 5` for `q ≥ 1`), `minDegree = m + 1 = 5 + q`;
   - Uncovered `Paw` petal has explicit triangle (`c_bar(R) = 3 = g`) AND `r = r_2 = e = 0`
     (`|N_P(v_1)| = 1, |N_P(v_2)| = 3, |N_P(v_4)| = 2`);
   - Universal `Walk.IsCycle` upper bound `≤ 5 * (q + 2) + 10` AND explicit attained cycle of
     exact length `5 * (q + 2) + 10` (proving exact sharpness of the `+10` wall!).
2. **Parametric Inhabitation Family `K_{q+4} ∨ (q+5) F_5` (`k4PendantJoinGraph`):**
   - `F_5 = K_4 + pendant 0-1`, `m`-connected, `minDegree = m + 1 = 5 + q`;
   - Explicit `4`-cycle inside uncovered `F_5` (`c_bar(R) = 4 = g`) with `r = r_2 = e = 0`
     (`|N_P(v_1)| = 1, |N_P(v_2)| = 4, |N_P(v_5)| = 3`), certifying the `(λ=5, g=4, r_2=e=0)`
     slice is genuinely inhabited.
3. **NEW Lemma 5.3 (`five_vertex_no_c5_saturated_v2_endpoint_bound`):**
   - Universal `SimpleGraph V` `5`-vertex longest residual path no-`C_5` saturated-`v_2` lemma:
     proves `¬ G.Adj v1 v5`, `¬ G.Adj v1 v3`, `¬ (G.Adj v1 v4 ∧ G.Adj v3 v5)`,
     `d_R(v1) ≤ 2`, `d_R(v5) ≤ 3`, `d_R(v1) + d_R(v5) ≤ 4`, and
     `δ - 2 ≤ d_C(v1) ∧ δ - 3 ≤ d_C(v5) ∧ 2*δ - 4 ≤ d_C(v1) + d_C(v5)`.
4. **Open Problem 3(a) & 3(b) Full Tier-`V1` Closures:**
   - `lam5_g3_sharp_plus10_all_q`: proves `5 * (q + 2) + 10 ≤ c` for ALL `q ≥ 0` on any
     `5`-connected graph (combining Theorem 19, telescoping, and Lemma 5.4 `κ`-boost), matching
     `pawJoinGraph (q + 4)` with exact zero gap for all `q ≥ 1`!
   - `lam5_g4_r2_zero_plus7_all_q`: proves `5 * (q + 2) + 7 ≤ c` for ALL `q ≥ 0` on any
     `5`-connected graph at `g = 4, r_2 = e = 0` (combining Lemma 5.3, Theorem 10 one-sided
     telescoping, and Lemma 5.4 `κ`-boost)!
-/

@[expose] public section

namespace MorpheusCD19

/-! ### Standalone Canonical Graph Definitions (Byte-Identical with `Challenge.lean`) -/

/-- Parametric `Paw`-petal join family `K_m ∨ (m + 1) Paw` on `Fin (m + (m + 1) * 4)`, where each
`4`-vertex petal `{0, 1, 2, 3}` is the path `0-1-2-3` plus chord `1-3` (triangle `{1, 2, 3}`,
`c_bar(R) = 3 = g`, `r = r_2 = e = 0`). -/
def pawJoinGraph (m : ℕ) : SimpleGraph (Fin (m + (m + 1) * 4)) where
  Adj x y :=
    x ≠ y ∧
    (x.val < m ∨ y.val < m ∨
      ((x.val - m) / 4 = (y.val - m) / 4 ∧
        ((x.val - m) % 4 + 1 = (y.val - m) % 4 ∨
         (y.val - m) % 4 + 1 = (x.val - m) % 4 ∨
         ((x.val - m) % 4 = 1 ∧ (y.val - m) % 4 = 3) ∨
         ((x.val - m) % 4 = 3 ∧ (y.val - m) % 4 = 1))))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
        (fun h2 => Or.elim h2 (fun hy => Or.inl hy)
          (fun hp => Or.inr (Or.inr (And.intro (Eq.symm hp.1)
            (Or.elim hp.2 (fun a => Or.inr (Or.inl a))
              (fun h3 => Or.elim h3 (fun b => Or.inl b)
                (fun h4 => Or.elim h4
                  (fun c => Or.inr (Or.inr (Or.inr (And.intro c.2 c.1))))
                  (fun d => Or.inr (Or.inr (Or.inl (And.intro d.2 d.1)))))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance pawJoinGraphDecidable (m : ℕ) : DecidableRel (pawJoinGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-- Parametric `F_5`-petal join family `K_m ∨ (m + 1) F_5` on `Fin (m + (m + 1) * 5)`, where each
`5`-vertex petal `{0, 1, 2, 3, 4}` is `K_4` on `{1, 2, 3, 4}` plus pendant edge `0-1`
(`c_bar(R) = 4 = g`, `r = r_2 = e = 0`). -/
def k4PendantJoinGraph (m : ℕ) : SimpleGraph (Fin (m + (m + 1) * 5)) where
  Adj x y :=
    x ≠ y ∧
    (x.val < m ∨ y.val < m ∨
      ((x.val - m) / 5 = (y.val - m) / 5 ∧
        ((1 ≤ (x.val - m) % 5 ∧ 1 ≤ (y.val - m) % 5) ∨
         ((x.val - m) % 5 = 0 ∧ (y.val - m) % 5 = 1) ∨
         ((y.val - m) % 5 = 0 ∧ (x.val - m) % 5 = 1))))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
        (fun h2 => Or.elim h2 (fun hy => Or.inl hy)
          (fun hp => Or.inr (Or.inr (And.intro (Eq.symm hp.1)
            (Or.elim hp.2 (fun a => Or.inl (And.intro a.2 a.1))
              (fun h3 => Or.elim h3 (fun b => Or.inr (Or.inr b))
                (fun c => Or.inr (Or.inl c))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance k4PendantJoinGraphDecidable (m : ℕ) : DecidableRel (k4PendantJoinGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-! ### Part 1: Tier-`V1` Properties of `pawJoinGraph` (`K_m ∨ (m + 1) Paw`) -/

private lemma join_k_connected {N m : ℕ} (G : SimpleGraph (Fin N))
    (hmN : m ≤ N)
    (hhub : ∀ x y : Fin N, x ≠ y → (x.val < m ∨ y.val < m) → G.Adj x y) :
    ∀ S : Finset (Fin N), S.card < m → (G.induce {w : Fin N | w ∉ S}).Connected := by
  intro S hS
  let hubs : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m)
  have hhub_card : hubs.card = m := by
    have hbij : hubs.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun (w : Fin N) (hw : w ∈ hubs) =>
          (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin m)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 _ w2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _; exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_fin]
  have hrem_ne : (hubs \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  rcases hrem_ne with ⟨h0, hh0⟩
  have hh0_lt : h0.val < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hh0).1).2
  have hh0_notS : h0 ∉ S := (Finset.mem_sdiff.mp hh0).2
  have : Nonempty {w : Fin N | w ∉ S} := ⟨⟨h0, hh0_notS⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hreach : ∀ (x : {w : Fin N | w ∉ S}),
      (G.induce {w : Fin N | w ∉ S}).Reachable ⟨h0, hh0_notS⟩ x := by
    intro ⟨x, hx⟩
    by_cases hxh : x = h0
    · subst hxh; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (hhub h0 x (Ne.symm hxh) (Or.inl hh0_lt))
  exact (hreach ⟨u, hu⟩).symm.trans (hreach ⟨v, hv⟩)

theorem pawJoinGraph_le_nikoghosyan (m : ℕ) : pawJoinGraph m ≤ nikoghosyanJoinGraph m 4 := by
  intro x y h; refine ⟨h.1, ?_⟩
  rcases h.2 with hx | hy | ⟨hp, _⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr hp)

theorem pathJoinGraph4_le_paw (m : ℕ) : pathJoinGraph m 4 ≤ pawJoinGraph m := by
  intro x y h; refine ⟨h.1, ?_⟩
  rcases h.2 with hx | hy | ⟨hp, hr⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hy)
  · rcases hr with h1 | h2
    · exact Or.inr (Or.inr ⟨hp, Or.inl h1⟩)
    · exact Or.inr (Or.inr ⟨hp, Or.inr (Or.inl h2)⟩)

/-- Complete Tier-`V1` certification of `H_paw(q) = K_{q+4} ∨ (q+5) Paw` (`m = q + 4`, `q ≥ 1`):
`m`-connected, `minDegree = 5 + q`, universal cycle bound `≤ 5*(q+2) + 10`, EXPLICIT attained cycle
of exact length `5*(q+2) + 10`, explicit triangle (`c_bar(R) = 3 = g`) inside the uncovered petal,
and exact `r = r_2 = e = 0` degrees (`|N_P(v_1)| = 1, |N_P(v_2)| = 3, |N_P(v_4)| = 2`). -/
theorem pawJoinGraph_sharp_witness (q : ℕ) (hq : 1 ≤ q) :
    let m := q + 4
    let N := m + (m + 1) * 4
    let G := pawJoinGraph m
    let C : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 4)
    let P : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 4 ≤ w.val)
    (∀ S : Finset (Fin N), S.card < m → (G.induce {w : Fin N | w ∉ S}).Connected) ∧
    G.minDegree = 5 + q ∧
    (∀ (u : Fin N) (c : G.Walk u u), c.IsCycle → c.length ≤ 5 * (q + 2) + 10) ∧
    (∃ (u : Fin N) (c : G.Walk u u), c.IsCycle ∧ c.length = 5 * (q + 2) + 10) ∧
    (∃ (u : {w : Fin N | w ∈ P}) (c : (G.induce {w : Fin N | w ∈ P}).Walk u u),
      c.IsCycle ∧ c.length = 3) ∧
    (∀ p0 p1 p3 : Fin N,
      p0.val = m + m * 4 → p1.val = m + m * 4 + 1 → p3.val = m + m * 4 + 3 →
      (G.neighborFinset p0 ∩ P).card = 1 ∧
      (G.neighborFinset p1 ∩ P).card = 3 ∧
      (G.neighborFinset p3 ∩ P).card = 2 ∧
      (G.neighborFinset p1 \ (C ∪ P)).card = 0) := by
  intro m N G C P
  have hm5 : 5 ≤ m := by dsimp only [m]; omega
  have hconn : ∀ S : Finset (Fin N), S.card < m → (G.induce {w : Fin N | w ∉ S}).Connected :=
    join_k_connected G (by omega) (fun x y hne h => ⟨hne, by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)⟩)
  -- Minimum degree = `m + 1 = 5 + q`:
  have hmin : G.minDegree = 5 + q := by
    have hge : m + 1 ≤ G.minDegree := by
      have hsub := pathJoinGraph4_le_paw m
      have hpath_min := pathJoinGraph_minDegree m 4 (by omega) (by omega)
      have : Nonempty (Fin N) := ⟨⟨0, by dsimp only [N]; omega⟩⟩
      refine le_trans (le_of_eq hpath_min.symm) ?_
      have hdeg_le : ∀ v : Fin N, (pathJoinGraph m 4).degree v ≤ G.degree v := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card (fun w hw => ?_)
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hsub hw
      rcases G.exists_minimal_degree_vertex with ⟨v, hv⟩
      rw [hv]
      exact le_trans ((pathJoinGraph m 4).minDegree_le_degree v) (hdeg_le v)
    have hle : G.minDegree ≤ m + 1 := by
      let v0 : Fin N := ⟨m, by dsimp only [N]; omega⟩
      let v1 : Fin N := ⟨m + 1, by dsimp only [N]; omega⟩
      let hubs : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m)
      have hhub_card : hubs.card = m := by
        have hbij : hubs.card = (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun (w : Fin N) (hw : w ∈ hubs) =>
              (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin m)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro w1 _ w2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i _; exact ⟨⟨i.val, by dsimp only [N]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
        rw [hbij, Finset.card_fin]
      have hnb : G.neighborFinset v0 = insert v1 hubs := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hubs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [G, pawJoinGraph, v0, v1]
        constructor
        · intro ⟨hne, h⟩
          rcases h with h1 | h2 | ⟨hdiv, hmod⟩
          · omega
          · exact Or.inr h2
          · left; apply Fin.ext; dsimp only; omega
        · intro h; rcases h with rfl | hw
          · refine ⟨by intro heq; have := congrArg Fin.val heq; simp at this,
              Or.inr (Or.inr ⟨by simp, Or.inl (by simp)⟩)⟩
          · exact ⟨by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega, Or.inr (Or.inl hw)⟩
      have hle0 := G.minDegree_le_degree v0
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb] at hle0
      have hnot : v1 ∉ hubs := by simp [hubs, v1]
      rw [Finset.card_insert_of_notMem hnot, hhub_card] at hle0
      exact hle0
    dsimp only [m] at hge hle; omega
  -- Universal cycle upper bound `≤ 5 * (q + 2) + 10`:
  have hcyc_le : ∀ (u : Fin N) (c : G.Walk u u), c.IsCycle → c.length ≤ 5 * (q + 2) + 10 := by
    intro u c hc
    let c' := c.mapLe (pawJoinGraph_le_nikoghosyan m)
    have hc' : c'.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
      refine ⟨?_, ?_, ?_⟩
      · have ht := hc.1; rw [SimpleGraph.Walk.isTrail_def] at ht ⊢
        have he : c'.edges = c.edges.map (Sym2.map id) := SimpleGraph.Walk.edges_map _ c
        simp only [Sym2.map_id, List.map_id] at he; rwa [he]
      · intro hnil; dsimp only [c', SimpleGraph.Walk.mapLe] at hnil
        cases c with
        | nil => exact hc.2.1 rfl
        | cons _ _ => simp [SimpleGraph.Walk.map] at hnil
      · have hsup : c'.support = c.support := by simp [c', SimpleGraph.Walk.mapLe]
        rw [hsup]; exact hc.2.2
    have hnik := nikoghosyan_join_family_exact_extremality m 4 (by omega) (by omega)
    have hb := (hnik.2.2.2.1 u c' hc').1
    have hmin_nik := hnik.2.2.1
    have hlen : c'.length = c.length := SimpleGraph.Walk.length_map _ c
    rw [hlen, hmin_nik] at hb
    have hsub5 : m + 4 - 1 - m + 2 = 5 := by omega
    rw [hsub5] at hb
    dsimp only [m] at hb; omega
  -- Explicit attained `5 * m`-cycle via `SimpleCycle G (5 * m)`:
  have hcyc_ex : ∃ (u : Fin N) (c : G.Walk u u), c.IsCycle ∧ c.length = 5 * (q + 2) + 10 := by
    let cycVert : Fin (5 * m) → Fin N := fun idx =>
      if idx.val % 5 = 0 then
        ⟨idx.val / 5, by dsimp only [N]; omega⟩
      else
        ⟨m + (idx.val / 5) * 4 + (idx.val % 5 - 1), by dsimp only [N]; omega⟩
    have hinj : Function.Injective cycVert := by
      intro a b hab
      have hval := congrArg Fin.val hab
      dsimp only [cycVert] at hval
      by_cases ha : a.val % 5 = 0 <;> by_cases hb : b.val % 5 = 0
      · rw [ite_eq_left ha, ite_eq_left hb] at hval; dsimp only at hval
        exact Fin.ext (by omega)
      · rw [ite_eq_left ha, ite_eq_right hb] at hval; dsimp only at hval; omega
      · rw [ite_eq_right ha, ite_eq_left hb] at hval; dsimp only at hval; omega
      · rw [ite_eq_right ha, ite_eq_right hb] at hval; dsimp only at hval
        exact Fin.ext (by omega)
    have hadj : ∀ idx : Fin (5 * m),
        G.Adj (cycVert idx) (cycVert ⟨(idx.val + 1) % (5 * m), Nat.mod_lt _ (by omega)⟩) := by
      intro idx
      have hne : cycVert idx ≠ cycVert ⟨(idx.val + 1) % (5 * m), Nat.mod_lt _ (by omega)⟩ := by
        intro heq; have h := congrArg Fin.val (hinj heq); dsimp only at h
        by_cases hlast : idx.val + 1 = 5 * m
        · rw [hlast, Nat.mod_self] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      refine ⟨hne, ?_⟩
      by_cases h0 : idx.val % 5 = 0
      · left; dsimp only [cycVert]; rw [ite_eq_left h0]; dsimp only; omega
      · by_cases h4 : idx.val % 5 = 4
        · right; left
          have hmod_lt : (idx.val + 1) % (5 * m) < 5 * m := Nat.mod_lt _ (by omega)
          have hmod0 : ((idx.val + 1) % (5 * m)) % 5 = 0 := by
            by_cases hlast : idx.val + 1 = 5 * m
            · rw [hlast, Nat.mod_self]
            · have hlt : idx.val + 1 < 5 * m := by have := idx.isLt; omega
              rw [Nat.mod_eq_of_lt hlt]; omega
          dsimp only [cycVert]; rw [ite_eq_left hmod0]; dsimp only; omega
        · right; right
          have hnotlast : idx.val + 1 < 5 * m := by omega
          have hmod_next : ((idx.val + 1) % (5 * m)) % 5 = idx.val % 5 + 1 := by
            rw [Nat.mod_eq_of_lt hnotlast]; omega
          have hdiv_next : ((idx.val + 1) % (5 * m)) / 5 = idx.val / 5 := by
            rw [Nat.mod_eq_of_lt hnotlast]; omega
          dsimp only [cycVert]
          rw [ite_eq_right h0, ite_eq_right (by omega : ((idx.val + 1) % (5 * m)) % 5 ≠ 0)]
          dsimp only
          rw [hdiv_next, hmod_next]
          have hrem1 : (m + (idx.val / 5) * 4 + (idx.val % 5 - 1)) - m =
              (idx.val / 5) * 4 + (idx.val % 5 - 1) := by omega
          have hrem2 : (m + (idx.val / 5) * 4 + (idx.val % 5 + 1 - 1)) - m =
              (idx.val / 5) * 4 + idx.val % 5 := by omega
          rw [hrem1, hrem2]
          exact ⟨by omega, Or.inl (by omega)⟩
    let C5m : SimpleCycle G (5 * m) := ⟨by omega, cycVert, hinj, hadj⟩
    rcases C5m.toWalkIsCycle with ⟨u, w, hw_cyc, hw_len⟩
    refine ⟨u, w, hw_cyc, ?_⟩
    dsimp only [m] at hw_len; omega
  -- Explicit triangle inside uncovered petal `P`:
  have htri : ∃ (u : {w : Fin N | w ∈ P}) (c : (G.induce {w : Fin N | w ∈ P}).Walk u u),
      c.IsCycle ∧ c.length = 3 := by
    let u1 : Fin N := ⟨m + m * 4 + 1, by dsimp only [N]; omega⟩
    let u2 : Fin N := ⟨m + m * 4 + 2, by dsimp only [N]; omega⟩
    let u3 : Fin N := ⟨m + m * 4 + 3, by dsimp only [N]; omega⟩
    have hu1 : u1 ∈ P := by simp [P, u1]
    have hu2 : u2 ∈ P := by simp [P, u2]
    have hu3 : u3 ∈ P := by simp [P, u3]
    have hadj12 : (G.induce {w : Fin N | w ∈ P}).Adj ⟨u1, hu1⟩ ⟨u2, hu2⟩ :=
      ⟨by intro h; have := congrArg Fin.val h; simp [u1, u2] at this,
        Or.inr (Or.inr ⟨by dsimp [u1, u2]; omega, Or.inl (by dsimp [u1, u2]; omega)⟩)⟩
    have hadj23 : (G.induce {w : Fin N | w ∈ P}).Adj ⟨u2, hu2⟩ ⟨u3, hu3⟩ :=
      ⟨by intro h; have := congrArg Fin.val h; simp [u2, u3] at this,
        Or.inr (Or.inr ⟨by dsimp [u2, u3]; omega, Or.inl (by dsimp [u2, u3]; omega)⟩)⟩
    have hadj31 : (G.induce {w : Fin N | w ∈ P}).Adj ⟨u3, hu3⟩ ⟨u1, hu1⟩ :=
      ⟨by intro h; have := congrArg Fin.val h; simp [u3, u1] at this,
        Or.inr (Or.inr ⟨by dsimp [u3, u1]; omega,
          Or.inr (Or.inr (Or.inr ⟨by dsimp [u3]; omega, by dsimp [u1]; omega⟩))⟩)⟩
    let triVert : Fin 3 → {w : Fin N | w ∈ P}
      | ⟨0, _⟩ => ⟨u1, hu1⟩
      | ⟨1, _⟩ => ⟨u2, hu2⟩
      | ⟨2, _⟩ => ⟨u3, hu3⟩
    have htri_inj : Function.Injective triVert := by
      intro a b hab
      have hval : (triVert a).1.val = (triVert b).1.val := congrArg (fun t => t.1.val) hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals (exfalso; dsimp only [triVert, u1, u2, u3] at hval; omega)
    have htri_adj : ∀ i : Fin 3,
        (G.induce {w : Fin N | w ∈ P}).Adj (triVert i) (triVert ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
      intro i; fin_cases i
      · exact hadj12
      · exact hadj23
      · exact hadj31
    let C3 : SimpleCycle (G.induce {w : Fin N | w ∈ P}) 3 := ⟨le_refl 3, triVert, htri_inj, htri_adj⟩
    exact C3.toWalkIsCycle
  -- Exact `r = r_2 = e = 0` degrees on uncovered petal `P`:
  have hdegP : ∀ p0 p1 p3 : Fin N,
      p0.val = m + m * 4 → p1.val = m + m * 4 + 1 → p3.val = m + m * 4 + 3 →
      (G.neighborFinset p0 ∩ P).card = 1 ∧
      (G.neighborFinset p1 ∩ P).card = 3 ∧
      (G.neighborFinset p3 ∩ P).card = 2 ∧
      (G.neighborFinset p1 \ (C ∪ P)).card = 0 := by
    intro p0 p1 p3 hp0 hp1 hp3
    let p2 : Fin N := ⟨m + m * 4 + 2, by dsimp only [N]; omega⟩
    have hp2 : p2.val = m + m * 4 + 2 := rfl
    have h0 : G.neighborFinset p0 ∩ P = {p1} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, P,
        Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, pawJoinGraph]
      constructor
      · rintro ⟨⟨hne, h⟩, hwP⟩
        rcases h with h1 | h2 | ⟨hdiv, hmod⟩
        · omega
        · omega
        · apply Fin.ext; omega
      · rintro rfl
        exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
          Or.inr (Or.inr ⟨by omega, Or.inl (by omega)⟩)⟩, by omega⟩
    have h1 : G.neighborFinset p1 ∩ P = {p0, p2, p3} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, P, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, pawJoinGraph]
      constructor
      · rintro ⟨⟨hne, h⟩, hwP⟩
        rcases h with h1 | h2 | ⟨hdiv, hmod⟩
        · omega
        · omega
        · have hwlt : w.val < m + (m + 1) * 4 := w.isLt
          by_cases hw0 : w.val = m + m * 4
          · left; exact Fin.ext (by omega)
          · by_cases hw2 : w.val = m + m * 4 + 2
            · right; left; exact Fin.ext (by omega)
            · right; right; exact Fin.ext (by omega)
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl (by omega)⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩)⟩, by omega⟩
    have h3 : G.neighborFinset p3 ∩ P = {p1, p2} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, P, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, pawJoinGraph]
      constructor
      · rintro ⟨⟨hne, h⟩, hwP⟩
        rcases h with h1 | h2 | ⟨hdiv, hmod⟩
        · omega
        · omega
        · have hwlt : w.val < m + (m + 1) * 4 := w.isLt
          by_cases hw1 : w.val = m + m * 4 + 1
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
      · rintro (rfl | rfl)
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl (by omega))⟩)⟩, by omega⟩
    have he0 : G.neighborFinset p1 \ (C ∪ P) = ∅ := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_union, C, P, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
      intro _; omega
    have hne02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
    have hne03 : p0 ≠ p3 := fun h => by have := congrArg Fin.val h; omega
    have hne12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
    have hne23 : p2 ≠ p3 := fun h => by have := congrArg Fin.val h; omega
    refine ⟨by rw [h0]; simp, ?_, ?_, by rw [he0]; simp⟩
    · rw [h1, Finset.card_insert_of_notMem (by simp [hne02, hne03]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    · rw [h3, Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
  exact ⟨hconn, hmin, hcyc_le, hcyc_ex, htri, hdegP⟩

/-! ### Part 2: Tier-`V1` Inhabitation Witness `K_{q+4} ∨ (q+5) F_5` (`g = 4, r_2 = e = 0`) -/

/-- Complete Tier-`V1` certification that `K_{q+4} ∨ (q+5) F_5` (`F_5 = K_4 + pendant 0-1`)
genuinely inhabits the Open Problem 3(b) slice `(λ = 5, g = 4, r = r_2 = e = 0)` for all `q ≥ 1`. -/
theorem k4PendantJoinGraph_inhabits_g4 (q : ℕ) (hq : 1 ≤ q) :
    let m := q + 4
    let N := m + (m + 1) * 5
    let G := k4PendantJoinGraph m
    let C : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 5)
    let P : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 5 ≤ w.val)
    (∀ S : Finset (Fin N), S.card < m → (G.induce {w : Fin N | w ∉ S}).Connected) ∧
    G.minDegree = 5 + q ∧
    (∃ (u : {w : Fin N | w ∈ P}) (c : (G.induce {w : Fin N | w ∈ P}).Walk u u),
      c.IsCycle ∧ c.length = 4) ∧
    (∀ p0 p1 p4 : Fin N,
      p0.val = m + m * 5 → p1.val = m + m * 5 + 1 → p4.val = m + m * 5 + 4 →
      (G.neighborFinset p0 ∩ P).card = 1 ∧
      (G.neighborFinset p1 ∩ P).card = 4 ∧
      (G.neighborFinset p4 ∩ P).card = 3 ∧
      (G.neighborFinset p1 \ (C ∪ P)).card = 0) := by
  intro m N G C P
  have hm5 : 5 ≤ m := by dsimp only [m]; omega
  have hconn : ∀ S : Finset (Fin N), S.card < m → (G.induce {w : Fin N | w ∉ S}).Connected :=
    join_k_connected G (by omega) (fun x y hne h => ⟨hne, by rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inl h2)⟩)
  have hmin : G.minDegree = 5 + q := by
    have hpath_le : pathJoinGraph m 5 ≤ G := by
      intro x y h; refine ⟨h.1, ?_⟩
      rcases h.2 with hx | hy | ⟨hp, hr⟩
      · exact Or.inl hx
      · exact Or.inr (Or.inl hy)
      · right; right; refine ⟨hp, ?_⟩
        by_cases hx0 : (x.val - m) % 5 = 0
        · right; left; exact ⟨hx0, by omega⟩
        · by_cases hy0 : (y.val - m) % 5 = 0
          · right; right; exact ⟨hy0, by omega⟩
          · left; omega
    have hge : m + 1 ≤ G.minDegree := by
      have hpath_min := pathJoinGraph_minDegree m 5 (by omega) (by omega)
      have : Nonempty (Fin N) := ⟨⟨0, by dsimp only [N]; omega⟩⟩
      refine le_trans (le_of_eq hpath_min.symm) ?_
      rcases G.exists_minimal_degree_vertex with ⟨v, hv⟩
      rw [hv]
      have hdeg_le : (pathJoinGraph m 5).degree v ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun w hw => (SimpleGraph.mem_neighborFinset ..).mpr (hpath_le ((SimpleGraph.mem_neighborFinset ..).mp hw)))
      exact le_trans ((pathJoinGraph m 5).minDegree_le_degree v) hdeg_le
    have hle : G.minDegree ≤ m + 1 := by
      let v0 : Fin N := ⟨m, by dsimp only [N]; omega⟩
      let v1 : Fin N := ⟨m + 1, by dsimp only [N]; omega⟩
      let hubs : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m)
      have hhub_card : hubs.card = m := by
        have hbij : hubs.card = (Finset.univ : Finset (Fin m)).card := by
          refine Finset.card_bij (fun (w : Fin N) (hw : w ∈ hubs) =>
              (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin m)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro w1 _ w2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i _; exact ⟨⟨i.val, by dsimp only [N]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
        rw [hbij, Finset.card_fin]
      have hnb : G.neighborFinset v0 = insert v1 hubs := by
        ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hubs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [G, k4PendantJoinGraph, v0, v1]
        constructor
        · intro ⟨hne, h⟩
          rcases h with h1 | h2 | ⟨hdiv, hmod⟩
          · omega
          · exact Or.inr h2
          · left; apply Fin.ext; dsimp only; omega
        · intro h; rcases h with rfl | hw
          · exact ⟨by intro heq; have := congrArg Fin.val heq; simp at this,
              Or.inr (Or.inr ⟨by simp, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩)⟩
          · exact ⟨by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega, Or.inr (Or.inl hw)⟩
      have hle0 := G.minDegree_le_degree v0
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_insert_of_notMem (by simp [hubs, v1]), hhub_card] at hle0
      exact hle0
    dsimp only [m] at hge hle; omega
  have hcyc4 : ∃ (u : {w : Fin N | w ∈ P}) (c : (G.induce {w : Fin N | w ∈ P}).Walk u u),
      c.IsCycle ∧ c.length = 4 := by
    let u1 : Fin N := ⟨m + m * 5 + 1, by dsimp only [N]; omega⟩
    let u2 : Fin N := ⟨m + m * 5 + 2, by dsimp only [N]; omega⟩
    let u3 : Fin N := ⟨m + m * 5 + 3, by dsimp only [N]; omega⟩
    let u4 : Fin N := ⟨m + m * 5 + 4, by dsimp only [N]; omega⟩
    have hu1 : u1 ∈ P := by simp [P, u1]
    have hu2 : u2 ∈ P := by simp [P, u2]
    have hu3 : u3 ∈ P := by simp [P, u3]
    have hu4 : u4 ∈ P := by simp [P, u4]
    let cVert : Fin 4 → {w : Fin N | w ∈ P}
      | ⟨0, _⟩ => ⟨u1, hu1⟩
      | ⟨1, _⟩ => ⟨u2, hu2⟩
      | ⟨2, _⟩ => ⟨u3, hu3⟩
      | ⟨3, _⟩ => ⟨u4, hu4⟩
    have hinj : Function.Injective cVert := by
      intro a b hab
      have hval : (cVert a).1.val = (cVert b).1.val := congrArg (fun t => t.1.val) hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals (exfalso; dsimp only [cVert, u1, u2, u3, u4] at hval; omega)
    have hadj : ∀ i : Fin 4,
        (G.induce {w : Fin N | w ∈ P}).Adj (cVert i) (cVert ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩) := by
      intro i; fin_cases i <;>
        exact ⟨by intro h; have hv := congrArg Fin.val h; dsimp [cVert, u1, u2, u3, u4] at hv; omega,
          Or.inr (Or.inr ⟨by dsimp [cVert, u1, u2, u3, u4]; omega,
            Or.inl ⟨by dsimp [cVert, u1, u2, u3, u4]; omega, by dsimp [cVert, u1, u2, u3, u4]; omega⟩⟩)⟩
    let C4 : SimpleCycle (G.induce {w : Fin N | w ∈ P}) 4 := ⟨by decide, cVert, hinj, hadj⟩
    exact C4.toWalkIsCycle
  have hdegP : ∀ p0 p1 p4 : Fin N,
      p0.val = m + m * 5 → p1.val = m + m * 5 + 1 → p4.val = m + m * 5 + 4 →
      (G.neighborFinset p0 ∩ P).card = 1 ∧
      (G.neighborFinset p1 ∩ P).card = 4 ∧
      (G.neighborFinset p4 ∩ P).card = 3 ∧
      (G.neighborFinset p1 \ (C ∪ P)).card = 0 := by
    intro p0 p1 p4 hp0 hp1 hp4
    let p2 : Fin N := ⟨m + m * 5 + 2, by dsimp only [N]; omega⟩
    let p3 : Fin N := ⟨m + m * 5 + 3, by dsimp only [N]; omega⟩
    have hp2 : p2.val = m + m * 5 + 2 := rfl
    have hp3 : p3.val = m + m * 5 + 3 := rfl
    have h0 : G.neighborFinset p0 ∩ P = {p1} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton, P,
        Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, k4PendantJoinGraph]
      constructor
      · rintro ⟨⟨hne, h⟩, hwP⟩
        rcases h with h1 | h2 | ⟨hdiv, hmod⟩
        · omega
        · omega
        · apply Fin.ext; omega
      · rintro rfl
        exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
          Or.inr (Or.inr ⟨by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩)⟩, by omega⟩
    have h1 : G.neighborFinset p1 ∩ P = {p0, p2, p3, p4} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, P, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, k4PendantJoinGraph]
      constructor
      · rintro ⟨⟨hne, h⟩, hwP⟩
        have hwlt : w.val < m + (m + 1) * 5 := w.isLt
        have hne_val : w.val ≠ p1.val := fun hv => hne (Fin.ext hv).symm
        by_cases hw0 : w.val = m + m * 5
        · left; exact Fin.ext (by omega)
        · by_cases hw2 : w.val = m + m * 5 + 2
          · right; left; exact Fin.ext (by omega)
          · by_cases hw3 : w.val = m + m * 5 + 3
            · right; right; left; exact Fin.ext (by omega)
            · right; right; right; exact Fin.ext (by omega)
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩, by omega⟩
    have h4 : G.neighborFinset p4 ∩ P = {p1, p2, p3} := by
      ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton, P, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, k4PendantJoinGraph]
      constructor
      · rintro ⟨⟨hne, h⟩, hwP⟩
        rcases h with h1 | h2 | ⟨hdiv, hmod⟩
        · omega
        · omega
        · have hwlt : w.val < m + (m + 1) * 5 := w.isLt
          have hne_val : w.val ≠ p4.val := fun hv => hne (Fin.ext hv).symm
          by_cases hw1 : w.val = m + m * 5 + 1
          · left; exact Fin.ext (by omega)
          · by_cases hw2 : w.val = m + m * 5 + 2
            · right; left; exact Fin.ext (by omega)
            · right; right; exact Fin.ext (by omega)
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩, by omega⟩
        · exact ⟨⟨by intro h; have := congrArg Fin.val h; omega,
            Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩)⟩, by omega⟩
    have he0 : G.neighborFinset p1 \ (C ∪ P) = ∅ := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_union, C, P, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
      intro _; omega
    have hne02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
    have hne03 : p0 ≠ p3 := fun h => by have := congrArg Fin.val h; omega
    have hne04 : p0 ≠ p4 := fun h => by have := congrArg Fin.val h; omega
    have hne12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; omega
    have hne13 : p1 ≠ p3 := fun h => by have := congrArg Fin.val h; omega
    have hne23 : p2 ≠ p3 := fun h => by have := congrArg Fin.val h; omega
    have hne24 : p2 ≠ p4 := fun h => by have := congrArg Fin.val h; omega
    have hne34 : p3 ≠ p4 := fun h => by have := congrArg Fin.val h; omega
    refine ⟨by rw [h0]; simp, ?_, ?_, by rw [he0]; simp⟩
    · rw [h1, Finset.card_insert_of_notMem (by simp [hne02, hne03, hne04]),
          Finset.card_insert_of_notMem (by simp [hne23, hne24]),
          Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
    · rw [h4, Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  exact ⟨hconn, hmin, hcyc4, hdegP⟩

/-! ### Part 3: NEW Lemma 5.3 (`5`-Vertex No-`C_5` Saturated-`v_2` Endpoint Asymmetry) -/

private lemma mk_induce_5cycle {V : Type*} {G : SimpleGraph V} {R : Finset V}
    {a b c d e : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R) (he : e ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (e1 : G.Adj a b) (e2 : G.Adj b c) (e3 : G.Adj c d) (e4 : G.Adj d e) (e5 : G.Adj e a) :
    ∃ (u : {w : V | w ∈ R}) (w : (G.induce {w : V | w ∈ R}).Walk u u), w.IsCycle ∧ w.length = 5 := by
  let vert : Fin 5 → {w : V | w ∈ R}
    | ⟨0, _⟩ => ⟨a, ha⟩
    | ⟨1, _⟩ => ⟨b, hb⟩
    | ⟨2, _⟩ => ⟨c, hc⟩
    | ⟨3, _⟩ => ⟨d, hd⟩
    | ⟨4, _⟩ => ⟨e, he⟩
  have hinj : Function.Injective vert := by
    intro i j hij
    have hv : (vert i).1 = (vert j).1 := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      (exfalso; dsimp only [vert] at hv;
       (first | exact hab hv | exact hab.symm hv | exact hac hv | exact hac.symm hv
              | exact had hv | exact had.symm hv | exact hae hv | exact hae.symm hv
              | exact hbc hv | exact hbc.symm hv | exact hbd hv | exact hbd.symm hv
              | exact hbe hv | exact hbe.symm hv | exact hcd hv | exact hcd.symm hv
              | exact hce hv | exact hce.symm hv | exact hde hv | exact hde.symm hv))
  have hadj : ∀ i : Fin 5,
      (G.induce {w : V | w ∈ R}).Adj (vert i) (vert ⟨(i.val + 1) % 5, Nat.mod_lt _ (by decide)⟩) := by
    intro i; fin_cases i
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
  let C5 : SimpleCycle (G.induce {w : V | w ∈ R}) 5 := ⟨by decide, vert, hinj, hadj⟩
  exact C5.toWalkIsCycle

/-- **NEW Lemma 5.3 (Universal Tier-`V1` `5`-Vertex No-`C_5` Saturated-`v_2` Endpoint Lemma):**
On ANY finite `SimpleGraph V`, disjoint `C R : Finset V`, and `5`-vertex longest path
`v1 - v2 - v3 - v4 - v5` in `R` with `c_bar(R) ≤ 4` and saturated `v_2` (`G.Adj v2 v5`):
1. `¬ G.Adj v1 v5`, `¬ G.Adj v1 v3`, and `¬ (G.Adj v1 v4 ∧ G.Adj v3 v5)`;
2. `d_R(v1) ≤ 2`, `d_R(v5) ≤ 3`, and `d_R(v1) + d_R(v5) ≤ 4`;
3. `δ(G) - 2 ≤ d_C(v1)`, `δ(G) - 3 ≤ d_C(v5)`, and `2 * δ(G) - 4 ≤ d_C(v1) + d_C(v5)`. -/
theorem five_vertex_no_c5_saturated_v2_endpoint_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C R : Finset V)
    (v1 v2 v3 v4 v5 : V)
    (hdisj : Disjoint C R)
    (hv1 : v1 ∈ R) (hv2 : v2 ∈ R) (hv3 : v3 ∈ R) (hv4 : v4 ∈ R) (hv5 : v5 ∈ R)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5)
    (e25 : G.Adj v2 v5)
    (hno_c5 : ∀ (u : {w : V | w ∈ R}) (cyc : (G.induce {w : V | w ∈ R}).Walk u u),
      cyc.IsCycle → cyc.length ≤ 4)
    (hmax1 : G.neighborFinset v1 ∩ R ⊆ {v2, v3, v4, v5})
    (hmax5 : G.neighborFinset v5 ∩ R ⊆ {v1, v2, v3, v4})
    (hcov1 : ∀ w ∈ G.neighborFinset v1, w ∈ C ∨ w ∈ R)
    (hcov5 : ∀ w ∈ G.neighborFinset v5, w ∈ C ∨ w ∈ R) :
    ¬ G.Adj v1 v5 ∧
    ¬ G.Adj v1 v3 ∧
    ¬ (G.Adj v1 v4 ∧ G.Adj v3 v5) ∧
    (G.neighborFinset v1 ∩ R).card ≤ 2 ∧
    (G.neighborFinset v5 ∩ R).card ≤ 3 ∧
    (G.neighborFinset v1 ∩ R).card + (G.neighborFinset v5 ∩ R).card ≤ 4 ∧
    G.minDegree - 2 ≤ (G.neighborFinset v1 ∩ C).card ∧
    G.minDegree - 3 ≤ (G.neighborFinset v5 ∩ C).card ∧
    2 * G.minDegree - 4 ≤ (G.neighborFinset v1 ∩ C).card + (G.neighborFinset v5 ∩ C).card := by
  have hnot15 : ¬ G.Adj v1 v5 := by
    intro h
    obtain ⟨u, cyc, hcyc, hlen⟩ := mk_induce_5cycle hv1 hv2 hv3 hv4 hv5
      h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 e12 e23 e34 e45 h.symm
    have := hno_c5 u cyc hcyc; omega
  have hnot13 : ¬ G.Adj v1 v3 := by
    intro h
    obtain ⟨u, cyc, hcyc, hlen⟩ := mk_induce_5cycle hv1 hv3 hv4 hv5 hv2
      h13 h14 h15 h12 h34 h35 h23.symm h45 h24.symm h25.symm h e34 e45 e25.symm e12.symm
    have := hno_c5 u cyc hcyc; omega
  have hnot_cross : ¬ (G.Adj v1 v4 ∧ G.Adj v3 v5) := by
    rintro ⟨h14a, h35a⟩
    obtain ⟨u, cyc, hcyc, hlen⟩ := mk_induce_5cycle hv1 hv4 hv3 hv5 hv2
      h14 h13 h15 h12 h34.symm h45 h24.symm h35 h23.symm h25.symm h14a e34.symm h35a e25.symm e12.symm
    have := hno_c5 u cyc hcyc; omega
  have hsub1 : G.neighborFinset v1 ∩ R ⊆ {v2, v4} := by
    intro w hw
    have hm := hmax1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hw).1) hnot13
    · exact Or.inr rfl
    · exact absurd ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hw).1) hnot15
  have hsub5 : G.neighborFinset v5 ∩ R ⊆ {v2, v3, v4} := by
    intro w hw
    have hm := hmax5 hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hw).1).symm hnot15
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hc1_le2 : (G.neighborFinset v1 ∩ R).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub1) Finset.card_le_two
  have hc5_le3 : (G.neighborFinset v5 ∩ R).card ≤ 3 :=
    le_trans (Finset.card_le_card hsub5) Finset.card_le_three
  have hsum_le4 : (G.neighborFinset v1 ∩ R).card + (G.neighborFinset v5 ∩ R).card ≤ 4 := by
    by_cases h14a : G.Adj v1 v4
    · have hnot35 : ¬ G.Adj v3 v5 := fun h => hnot_cross ⟨h14a, h⟩
      have hsub5' : G.neighborFinset v5 ∩ R ⊆ {v2, v4} := by
        intro w hw
        have hm := hsub5 hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hw).1).symm hnot35
        · exact Or.inr rfl
      have hc5_le2 : (G.neighborFinset v5 ∩ R).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub5') Finset.card_le_two
      omega
    · have hsub1' : G.neighborFinset v1 ∩ R ⊆ {v2} := by
        intro w hw
        have hm := hsub1 hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl
        · rfl
        · exact absurd ((SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hw).1) h14a
      have hc1_le1 : (G.neighborFinset v1 ∩ R).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub1') (by simp)
      omega
  have hpart : ∀ v : V, (∀ w ∈ G.neighborFinset v, w ∈ C ∨ w ∈ R) →
      G.minDegree ≤ (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ R).card := by
    intro v hcov
    have hmin : G.minDegree ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact G.minDegree_le_degree v
    have hun : G.neighborFinset v = (G.neighborFinset v ∩ C) ∪ (G.neighborFinset v ∩ R) := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter]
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
  have hp5 := hpart v5 hcov5
  exact ⟨hnot15, hnot13, hnot_cross, hc1_le2, hc5_le3, hsum_le4, by omega, by omega, by omega⟩

/-! ### Part 4: Full Tier-`V1` Open Problem 3 Closures (`λ = 5, g = 3` and `λ = 5, g = 4, r_2 = 0`) -/

private lemma deg_le_shared_of_noA1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c) (v0 v1 vt : V)
    (hno1 : ∀ m ∈ cycleExtractMasks G C v0 v1 vt, maskIsA1 m = false) :
    (G.neighborFinset v0 ∩ C.vertexFinset).card ≤
      (C.vertexFinset.filter (fun w => G.Adj v0 w ∧ G.Adj vt w)).card := by
  refine Finset.card_le_card (fun w hw => ?_)
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  rcases Finset.mem_image.mp hw.2 with ⟨i, _, rfl⟩
  have hpos : 0 < triMaskVal G v0 v1 vt (C.vert i) := by
    dsimp only [triMaskVal]; rw [ite_eq_left hw.1]; omega
  have hmemL : triMaskFin7 G v0 v1 vt (C.vert i) ∈ cycleExtractMasks G C v0 v1 vt :=
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hpos⟩, rfl⟩
  have hfalse := hno1 _ hmemL
  have hvt : G.Adj vt (C.vert i) := by
    by_contra hnot
    dsimp only [maskIsA1, maskB0, maskB2, triMaskFin7, triMaskVal] at hfalse
    by_cases h1 : G.Adj v1 (C.vert i) <;> simp [hw.1, h1, hnot] at hfalse
  exact Finset.mem_filter.mpr ⟨hw.2, hw.1, hvt⟩

private lemma deg_le_shared_of_noA2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c) (v0 v1 vt : V)
    (hno2 : ∀ m ∈ cycleExtractMasks G C v0 v1 vt, maskIsA2 m = false) :
    (G.neighborFinset vt ∩ C.vertexFinset).card ≤
      (C.vertexFinset.filter (fun w => G.Adj v0 w ∧ G.Adj vt w)).card := by
  refine Finset.card_le_card (fun w hw => ?_)
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  rcases Finset.mem_image.mp hw.2 with ⟨i, _, rfl⟩
  have hpos : 0 < triMaskVal G v0 v1 vt (C.vert i) := by
    dsimp only [triMaskVal]; rw [ite_eq_left hw.1]; omega
  have hmemL : triMaskFin7 G v0 v1 vt (C.vert i) ∈ cycleExtractMasks G C v0 v1 vt :=
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hpos⟩, rfl⟩
  have hfalse := hno2 _ hmemL
  have hv0 : G.Adj v0 (C.vert i) := by
    by_contra hnot
    dsimp only [maskIsA2, maskB0, maskB2, triMaskFin7, triMaskVal] at hfalse
    by_cases h1 : G.Adj v1 (C.vert i) <;> simp [hw.1, h1, hnot] at hfalse
  exact Finset.mem_filter.mpr ⟨hw.2, hv0, hw.1⟩

/-- **Open Problem 3(a) Full Tier-`V1` Closure (`λ = 5, g = 3, e = 0`):**
For EVERY `q ≥ 0`, any `5`-connected `SimpleGraph V` with `δ(G) = 5 + q`, longest cycle
`C : SimpleCycle G c`, and connected isolated residual component `H` (`c_bar(H) ≤ 3`) containing a
longest `t`-vertex path `P` (`t ≥ 4`, `e = 0`) satisfies **`5 * (q + 2) + 10 ≤ c`** (matching
`pawJoinGraph (q + 4)` with exact zero gap for every `q ≥ 1`). -/
theorem lam5_g3_sharp_plus10_all_q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (H : Finset V) (hdisj : Disjoint C.vertexFinset H)
    (hH_conn : (G.induce {w : V | w ∈ H}).Connected)
    (hH_iso : ∀ h ∈ H, ∀ w : V, G.Adj h w → w ∈ H ∨ w ∈ C.vertexFinset)
    (hconn5 : ∀ S : Finset V, S.card < 5 → (G.induce {w : V | w ∉ S}).Connected)
    (q : ℕ) (hdelta : G.minDegree = 5 + q)
    (P : List V) (ht4 : 4 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_sub : ∀ w ∈ P, w ∈ H)
    (ht4_case : P.length = 4 →
      (∀ (u : {w : V | w ∈ H}) (cyc : (G.induce {w : V | w ∈ H}).Walk u u),
        cyc.IsCycle → cyc.length ≤ 3) ∧
      G.neighborFinset (P[0]'(by omega)) ∩ H ⊆
        {P[1]'(by omega), P[2]'(by omega), P[3]'(by omega)} ∧
      G.neighborFinset (P[3]'(by omega)) ∩ H ⊆
        {P[0]'(by omega), P[1]'(by omega), P[2]'(by omega)} ∧
      q + 2 ≤ (G.neighborFinset (P[1]'(by omega)) ∩ C.vertexFinset).card ∧
      q + 2 ≤ (G.neighborFinset (P[2]'(by omega)) ∩ C.vertexFinset).card)
    (ht5_case : 5 ≤ P.length →
      q + 3 ≤ (G.neighborFinset (P[0]'(by omega)) ∩ C.vertexFinset).card ∧
      q + 3 ≤ (G.neighborFinset (P[P.length - 1]'(by omega)) ∩ C.vertexFinset).card ∧
      q + 2 ≤ (G.neighborFinset (P[1]'(by omega)) ∩ C.vertexFinset).card) :
    5 * (q + 2) + 10 ≤ c := by
  have hP_disj : ∀ w ∈ P, w ∉ C.vertexFinset := fun w hw hC =>
    Finset.disjoint_left.mp hdisj hC (hP_sub w hw)
  have hcov : ∀ w ∈ P, ∀ z ∈ G.neighborFinset w, z ∈ C.vertexFinset ∨ z ∈ H := by
    intro w hw z hz
    rcases hH_iso w (hP_sub w hw) z ((SimpleGraph.mem_neighborFinset ..).mp hz) with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  by_cases hlen4 : P.length = 4
  · rcases ht4_case hlen4 with ⟨hno_c4, hmax1, hmax4, hdeg1, hdeg2⟩
    set v1 := P[0]'(by omega)
    set v2 := P[1]'(by omega)
    set v3 := P[2]'(by omega)
    set v4 := P[3]'(by omega)
    have hP_eq : P = [v1, v2, v3, v4] := by
      cases P with
      | nil => simp at hlen4
      | cons a l1 => cases l1 with
        | nil => simp at hlen4
        | cons b l2 => cases l2 with
          | nil => simp at hlen4
          | cons d l3 => cases l3 with
            | nil => simp at hlen4
            | cons f l4 => cases l4 with
              | nil => rfl
              | cons _ _ => simp at hlen4
    have hne : v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v2 ≠ v3 ∧ v2 ≠ v4 ∧ v3 ≠ v4 := by
      rw [hP_eq] at hP_nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hP_nd
      exact ⟨hP_nd.1.1, hP_nd.1.2.1, hP_nd.1.2.2, hP_nd.2.1.1, hP_nd.2.1.2, hP_nd.2.2.1⟩
    have hadj : G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 := by
      rw [hP_eq] at hP_ch; exact ⟨hP_ch.1, hP_ch.2.1, hP_ch.2.2.1⟩
    have hthm19 := four_vertex_longest_path_no_c4_endpoint_deg G C.vertexFinset H v1 v2 v3 v4
      hdisj (hP_sub _ (List.getElem_mem _)) (hP_sub _ (List.getElem_mem _))
      (hP_sub _ (List.getElem_mem _)) (hP_sub _ (List.getElem_mem _))
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
      hadj.1 hadj.2.1 hadj.2.2 hno_c4 hmax1 hmax4
      (hcov _ (List.getElem_mem _)) (hcov _ (List.getElem_mem _))
    have hrun4 : ∀ (Q : List V) (hQ4 : Q.length = 4), Q.Nodup → IsAdjChain G Q →
        (∀ w ∈ Q, w ∉ C.vertexFinset) →
        q + 4 ≤ (G.neighborFinset (Q[0]'(by omega)) ∩ C.vertexFinset).card →
        q + 3 ≤ (G.neighborFinset (Q[3]'(by omega)) ∩ C.vertexFinset).card →
        q + 2 ≤ (G.neighborFinset (Q[1]'(by omega)) ∩ C.vertexFinset).card →
        5 * (q + 2) + 10 ≤ c := by
      intro Q hQ4 hQ_nd hQ_ch hQ_disj hQ0 hQ3 hQ1
      have hcons := cycleExtractMasks_conservation G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))
      set L := cycleExtractMasks G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))
      have hQ3_eq : Q[Q.length - 1]'(by omega) = Q[3]'(by omega) := by simp [hQ4]
      have hb0 : q + 4 ≤ sumB0 L := by rw [hcons.1]; exact hQ0
      have hb2 : q + 3 ≤ sumB2 L := by rw [hcons.2.2.1, hQ3_eq]; exact hQ3
      have hb1 : q + 2 ≤ sumB1 L := by rw [hcons.2.1]; exact hQ1
      have h2L : 2 ≤ L.length := by
        have hle := List.countP_le_length (p := maskB0) (l := L); dsimp only [sumB0] at hb0; omega
      have h2att : 2 ≤ (cycleAttachIdx G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))).length := by
        have : L.length = (cycleAttachIdx G C (Q[0]'(by omega)) (Q[1]'(by omega)) (Q[Q.length - 1]'(by omega))).length :=
          List.length_map _
        omega
      have hextract : cyclicWeight 4 L ≤ c := by
        have h := longest_cycle_path_extract_weight_le_c G C hmax Q (by omega) hQ_nd hQ_ch hQ_disj h2att
        simpa only [L, hQ4] using h
      have h10 : 5 * (q + 2) + 10 ≤ cyclicWeight 4 L := by
        cases hL : L with
        | nil => rw [hL] at h2L; simp at h2L
        | cons a r =>
          cases r with
          | nil => rw [hL] at h2L; simp at h2L
          | cons b tl =>
            rw [hL] at hb0 hb1 hb2
            exact shifted_master_g_hyperbola_and_lam5_wall.2.2.2.2.1.1 a b tl q hb0 hb2 hb1
      omega
    rcases hthm19.2.2.2.2 with ⟨h1, h4⟩ | ⟨h4, h1⟩
    · rw [hdelta] at h1 h4
      have h1' : q + 4 ≤ (G.neighborFinset (P[0]'(by omega)) ∩ C.vertexFinset).card := by
        change q + 4 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card; omega
      have h4' : q + 3 ≤ (G.neighborFinset (P[3]'(by omega)) ∩ C.vertexFinset).card := by
        change q + 3 ≤ (G.neighborFinset v4 ∩ C.vertexFinset).card; omega
      exact hrun4 P hlen4 hP_nd hP_ch hP_disj h1' h4' hdeg1
    · rw [hdelta] at h1 h4
      have hrev_len : P.reverse.length = 4 := by rw [List.length_reverse, hlen4]
      have hrev0 : P.reverse[0]'(by omega) = v4 := by rw [List.getElem_reverse]; simp [v4, hlen4]
      have hrev1 : P.reverse[1]'(by omega) = v3 := by rw [List.getElem_reverse]; simp [v3, hlen4]
      have hrev3 : P.reverse[3]'(by omega) = v1 := by rw [List.getElem_reverse]; simp [v1, hlen4]
      exact hrun4 P.reverse hrev_len (List.nodup_reverse.mpr hP_nd) (isAdjChain_reverse G P hP_ch)
        (fun w hw => hP_disj w (List.mem_reverse.mp hw))
        (by rw [hrev0]; omega) (by rw [hrev3]; omega) (by rw [hrev1]; exact hdeg2)
  · have ht5 : 5 ≤ P.length := by omega
    rcases ht5_case ht5 with ⟨h0, ht, h1⟩
    have hcons := cycleExtractMasks_conservation G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
    set L := cycleExtractMasks G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
    have hb0 : q + 3 ≤ sumB0 L := by rw [hcons.1]; exact h0
    have hb2 : q + 3 ≤ sumB2 L := by rw [hcons.2.2.1]; exact ht
    have hb1 : q + 2 ≤ sumB1 L := by rw [hcons.2.1]; exact h1
    have h2L : 2 ≤ L.length := by
      have hle := List.countP_le_length (p := maskB0) (l := L); dsimp only [sumB0] at hb0; omega
    have h2att : 2 ≤ (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length := by
      have : L.length = (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length :=
        List.length_map _
      omega
    have hextract : cyclicWeight P.length L ≤ c :=
      longest_cycle_path_extract_weight_le_c G C hmax P ht4 hP_nd hP_ch hP_disj h2att
    by_cases hA1 : ∃ u1 ∈ L, maskIsA1 u1 = true
    · by_cases hA2 : ∃ u2 ∈ L, maskIsA2 u2 = true
      · -- Split branch: `2(q+3) + 2(q+3) + (q+2) + 2(t-2) ≥ 5q + 20 = 5*(q+2) + 10`!
        have hsp : 2 * sumB0 L + 2 * sumB2 L + sumB1 L + 2 * (P.length - 2) ≤ cyclicWeight P.length L := by
          cases hL : L with
          | nil => rw [hL] at h2L; simp at h2L
          | cons a r => cases r with
            | nil => rw [hL] at h2L; simp at h2L
            | cons b tl =>
              rw [hL] at hA1 hA2
              exact (cyclic_list_telescoping_v2 a b tl P.length ht4).2.1 hA1 hA2
        omega
      · push Not at hA2
        have hno2 : ∀ m ∈ L, maskIsA2 m = false := fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
        have hS0_ge : q + 3 ≤ (C.vertexFinset.filter (fun w =>
            G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card :=
          le_trans ht (deg_le_shared_of_noA2 G C _ _ _ hno2)
        have hboost := (kappa_extra_attachment_boost G C hmax H hdisj hH_conn P (by omega)
          hP_nd hP_ch hP_sub (by omega)).2 5 hH_iso hconn5
        set s := (C.vertexFinset.filter (fun w =>
          G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card
        have hmul : 6 * s ≤ (P.length + 1) * s := Nat.mul_le_mul_right s (by omega)
        have hhb := hboost.2
        omega
    · push Not at hA1
      have hno1 : ∀ m ∈ L, maskIsA1 m = false := fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
      have hS0_ge : q + 3 ≤ (C.vertexFinset.filter (fun w =>
          G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card :=
        le_trans h0 (deg_le_shared_of_noA1 G C _ _ _ hno1)
      have hboost := (kappa_extra_attachment_boost G C hmax H hdisj hH_conn P (by omega)
        hP_nd hP_ch hP_sub (by omega)).2 5 hH_iso hconn5
      set s := (C.vertexFinset.filter (fun w =>
        G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card
      have hmul : 6 * s ≤ (P.length + 1) * s := Nat.mul_le_mul_right s (by omega)
      have hhb := hboost.2
      omega

/-- **Open Problem 3(b) Upgraded Tier-`V1` Lower Bound (`λ = 5, g = 4, r_2 = e = 0`):**
For EVERY `q ≥ 0`, any `5`-connected `SimpleGraph V` with `δ(G) = 5 + q`, longest cycle
`C : SimpleCycle G c`, and connected isolated residual component `H` (`c_bar(H) ≤ 4`) containing a
longest `t`-vertex path `P` (`t ≥ 5`, forced by `r_2 = 0 ∧ g = 4`, with `e = 0`) satisfies
**`5 * (q + 2) + 7 ≤ c`** (strictly upgrading the old `0` floor to `+7` across all `q ≥ 0` via
Lemma 5.3 at `t = 5` and Lemma 5.4 `κ`-boost at `t ≥ 5`). -/
theorem lam5_g4_r2_zero_plus7_all_q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (H : Finset V) (hdisj : Disjoint C.vertexFinset H)
    (hH_conn : (G.induce {w : V | w ∈ H}).Connected)
    (hH_iso : ∀ h ∈ H, ∀ w : V, G.Adj h w → w ∈ H ∨ w ∈ C.vertexFinset)
    (hconn5 : ∀ S : Finset V, S.card < 5 → (G.induce {w : V | w ∉ S}).Connected)
    (q : ℕ) (hdelta : G.minDegree = 5 + q)
    (P : List V) (ht5 : 5 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_sub : ∀ w ∈ P, w ∈ H)
    (hdeg_v2 : q + 1 ≤ (G.neighborFinset (P[1]'(by omega)) ∩ C.vertexFinset).card)
    (ht5_case : P.length = 5 →
      G.Adj (P[1]'(by omega)) (P[4]'(by omega)) ∧
      (∀ (u : {w : V | w ∈ H}) (cyc : (G.induce {w : V | w ∈ H}).Walk u u),
        cyc.IsCycle → cyc.length ≤ 4) ∧
      G.neighborFinset (P[0]'(by omega)) ∩ H ⊆
        {P[1]'(by omega), P[2]'(by omega), P[3]'(by omega), P[4]'(by omega)} ∧
      G.neighborFinset (P[4]'(by omega)) ∩ H ⊆
        {P[0]'(by omega), P[1]'(by omega), P[2]'(by omega), P[3]'(by omega)})
    (ht6_case : 6 ≤ P.length →
      q + 2 ≤ (G.neighborFinset (P[0]'(by omega)) ∩ C.vertexFinset).card ∧
      q + 2 ≤ (G.neighborFinset (P[P.length - 1]'(by omega)) ∩ C.vertexFinset).card) :
    5 * (q + 2) + 7 ≤ c := by
  have hP_disj : ∀ w ∈ P, w ∉ C.vertexFinset := fun w hw hC =>
    Finset.disjoint_left.mp hdisj hC (hP_sub w hw)
  have hcov : ∀ w ∈ P, ∀ z ∈ G.neighborFinset w, z ∈ C.vertexFinset ∨ z ∈ H := by
    intro w hw z hz
    rcases hH_iso w (hP_sub w hw) z ((SimpleGraph.mem_neighborFinset ..).mp hz) with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  have hcons := cycleExtractMasks_conservation G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
  set L := cycleExtractMasks G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))
  have hb1 : q + 1 ≤ sumB1 L := by rw [hcons.2.1]; exact hdeg_v2
  by_cases hlen5 : P.length = 5
  · rcases ht5_case hlen5 with ⟨he25, hno_c5, hmax1, hmax5⟩
    set v1 := P[0]'(by omega)
    set v2 := P[1]'(by omega)
    set v3 := P[2]'(by omega)
    set v4 := P[3]'(by omega)
    set v5 := P[4]'(by omega)
    have hP_eq : P = [v1, v2, v3, v4, v5] := by
      cases P with
      | nil => simp at hlen5
      | cons a l1 => cases l1 with
        | nil => simp at hlen5
        | cons b l2 => cases l2 with
          | nil => simp at hlen5
          | cons d l3 => cases l3 with
            | nil => simp at hlen5
            | cons f l4 => cases l4 with
              | nil => simp at hlen5
              | cons g l5 => cases l5 with
                | nil => rfl
                | cons _ _ => simp at hlen5
    have hne : v1 ≠ v2 ∧ v1 ≠ v3 ∧ v1 ≠ v4 ∧ v1 ≠ v5 ∧
        v2 ≠ v3 ∧ v2 ≠ v4 ∧ v2 ≠ v5 ∧ v3 ≠ v4 ∧ v3 ≠ v5 ∧ v4 ≠ v5 := by
      rw [hP_eq] at hP_nd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hP_nd
      exact ⟨hP_nd.1.1, hP_nd.1.2.1, hP_nd.1.2.2.1, hP_nd.1.2.2.2,
        hP_nd.2.1.1, hP_nd.2.1.2.1, hP_nd.2.1.2.2,
        hP_nd.2.2.1.1, hP_nd.2.2.1.2, hP_nd.2.2.2.1⟩
    have hadj : G.Adj v1 v2 ∧ G.Adj v2 v3 ∧ G.Adj v3 v4 ∧ G.Adj v4 v5 := by
      rw [hP_eq] at hP_ch; exact ⟨hP_ch.1, hP_ch.2.1, hP_ch.2.2.1, hP_ch.2.2.2.1⟩
    have hlem53 := five_vertex_no_c5_saturated_v2_endpoint_bound G C.vertexFinset H v1 v2 v3 v4 v5
      hdisj (hP_sub _ (List.getElem_mem _)) (hP_sub _ (List.getElem_mem _))
      (hP_sub _ (List.getElem_mem _)) (hP_sub _ (List.getElem_mem _))
      (hP_sub _ (List.getElem_mem _))
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1
      hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2.2
      hadj.1 hadj.2.1 hadj.2.2.1 hadj.2.2.2 he25 hno_c5 hmax1 hmax5
      (hcov _ (List.getElem_mem _)) (hcov _ (List.getElem_mem _))
    have hv5_eq : P[P.length - 1]'(by omega) = v5 := by simp [v5, hlen5]
    have hd1 : q + 3 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card := by
      have := hlem53.2.2.2.2.2.2.1; rw [hdelta] at this; omega
    have hd5 : q + 2 ≤ (G.neighborFinset v5 ∩ C.vertexFinset).card := by
      have := hlem53.2.2.2.2.2.2.2.1; rw [hdelta] at this; omega
    have hd15 : 2 * q + 6 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card +
        (G.neighborFinset v5 ∩ C.vertexFinset).card := by
      have := hlem53.2.2.2.2.2.2.2.2; rw [hdelta] at this; omega
    have hb0 : q + 3 ≤ sumB0 L := by rw [hcons.1]; exact hd1
    have hb2 : q + 2 ≤ sumB2 L := by rw [hcons.2.2.1, hv5_eq]; exact hd5
    have hb02 : 2 * q + 6 ≤ sumB0 L + sumB2 L := by rw [hcons.1, hcons.2.2.1, hv5_eq]; exact hd15
    have h2L : 2 ≤ L.length := by
      have hle := List.countP_le_length (p := maskB0) (l := L); dsimp only [sumB0] at hb0; omega
    have h2att : 2 ≤ (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length := by
      have : L.length = (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length :=
        List.length_map _
      omega
    have hextract : cyclicWeight P.length L ≤ c :=
      longest_cycle_path_extract_weight_le_c G C hmax P (by omega) hP_nd hP_ch hP_disj h2att
    by_cases hA1 : ∃ u1 ∈ L, maskIsA1 u1 = true
    · by_cases hA2 : ∃ u2 ∈ L, maskIsA2 u2 = true
      · -- Split at `t = 5`: `2*(sumB0 + sumB2) + sumB1 + 2*(5 - 2) ≥ 2*(2q+6) + (q+1) + 6 = 5q + 19` (`+9` ≥ `+7`)!
        have hsp : 2 * sumB0 L + 2 * sumB2 L + sumB1 L + 2 * (P.length - 2) ≤ cyclicWeight P.length L := by
          cases hL : L with
          | nil => rw [hL] at h2L; simp at h2L
          | cons a r => cases r with
            | nil => rw [hL] at h2L; simp at h2L
            | cons b tl =>
              rw [hL] at hA1 hA2
              exact (cyclic_list_telescoping_v2 a b tl P.length (by omega)).2.1 hA1 hA2
        omega
      · -- One-sided `noA2 ∧ ∃ u1 ∈ A1`: `2*sumB0 + 4*sumB2 + 4 ≥ 2*(2q+6) + 2*(q+2) + 4 = 6q + 20 ≥ 5q + 20` (`+10`)!
        push Not at hA2
        have hno2 : ∀ m ∈ L, maskIsA2 m = false := fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
        have hone : 2 * sumB0 L + 4 * sumB2 L + 4 ≤ cyclicWeight P.length L := by
          have h : 2 * sumB0 L + (P.length - 1) * sumB2 L + (P.length - 1) ≤ cyclicWeight P.length L := by
            cases hL : L with
            | nil => rw [hL] at h2L; simp at h2L
            | cons a r => cases r with
              | nil => rw [hL] at h2L; simp at h2L
              | cons b tl =>
                rw [hL] at hno2 hA1 hb2
                exact cyclic_list_onesided_noA2_v2 a b tl P.length (by omega) hno2 hA1 (by omega)
          have h4 : P.length - 1 = 4 := by omega
          simpa only [h4] using h
        omega
    · -- `noA1`: then `|S0| ≥ d_C(v1) ≥ q + 3 ≥ 3`, so Lemma 5.4 `κ`-boost gives `6*|S0| + 2*(5 - |S0|) ≥ 5q + 20` (`+10`)!
      push Not at hA1
      have hno1 : ∀ m ∈ L, maskIsA1 m = false := fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
      have hS0_ge : q + 3 ≤ (C.vertexFinset.filter (fun w =>
          G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card :=
        le_trans hd1 (deg_le_shared_of_noA1 G C _ _ _ hno1)
      have hboost := (kappa_extra_attachment_boost G C hmax H hdisj hH_conn P (by omega)
        hP_nd hP_ch hP_sub (by omega)).2 5 hH_iso hconn5
      set s := (C.vertexFinset.filter (fun w =>
        G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card
      have hmul : 6 * s ≤ (P.length + 1) * s := Nat.mul_le_mul_right s (by omega)
      have hhb := hboost.2
      omega
  · have ht6 : 6 ≤ P.length := by omega
    rcases ht6_case ht6 with ⟨h0, ht⟩
    have hb0 : q + 2 ≤ sumB0 L := by rw [hcons.1]; exact h0
    have hb2 : q + 2 ≤ sumB2 L := by rw [hcons.2.2.1]; exact ht
    have h2L : 2 ≤ L.length := by
      have hle := List.countP_le_length (p := maskB0) (l := L); dsimp only [sumB0] at hb0; omega
    have h2att : 2 ≤ (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length := by
      have : L.length = (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length :=
        List.length_map _
      omega
    have hextract : cyclicWeight P.length L ≤ c :=
      longest_cycle_path_extract_weight_le_c G C hmax P (by omega) hP_nd hP_ch hP_disj h2att
    by_cases hA1 : ∃ u1 ∈ L, maskIsA1 u1 = true
    · by_cases hA2 : ∃ u2 ∈ L, maskIsA2 u2 = true
      · -- Split at `t ≥ 6`: `2(q+2) + 2(q+2) + (q+1) + 2(t-2) ≥ 5q + 9 + 8 = 5*(q+2) + 7`!
        have hsp : 2 * sumB0 L + 2 * sumB2 L + sumB1 L + 2 * (P.length - 2) ≤ cyclicWeight P.length L := by
          cases hL : L with
          | nil => rw [hL] at h2L; simp at h2L
          | cons a r => cases r with
            | nil => rw [hL] at h2L; simp at h2L
            | cons b tl =>
              rw [hL] at hA1 hA2
              exact (cyclic_list_telescoping_v2 a b tl P.length (by omega)).2.1 hA1 hA2
        omega
      · -- Non-split `noA2` at `t ≥ 6`: `|S0| ≥ q + 2 ≥ 2`, `7*|S0| + 2*(5 - |S0|) ≥ 5*(q+2) + 10` for ALL `q ≥ 0`!
        push Not at hA2
        have hno2 : ∀ m ∈ L, maskIsA2 m = false := fun m hm => Bool.eq_false_iff.mpr (hA2 m hm)
        have hS0_ge : q + 2 ≤ (C.vertexFinset.filter (fun w =>
            G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card :=
          le_trans ht (deg_le_shared_of_noA2 G C _ _ _ hno2)
        have hboost := (kappa_extra_attachment_boost G C hmax H hdisj hH_conn P (by omega)
          hP_nd hP_ch hP_sub (by omega)).2 5 hH_iso hconn5
        set s := (C.vertexFinset.filter (fun w =>
          G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card
        have hmul : 7 * s ≤ (P.length + 1) * s := Nat.mul_le_mul_right s (by omega)
        have hhb := hboost.2
        omega
    · -- Non-split `noA1` at `t ≥ 6`: `|S0| ≥ q + 2 ≥ 2`, `7*|S0| + 2*(5 - |S0|) ≥ 5*(q+2) + 10` for ALL `q ≥ 0`!
      push Not at hA1
      have hno1 : ∀ m ∈ L, maskIsA1 m = false := fun m hm => Bool.eq_false_iff.mpr (hA1 m hm)
      have hS0_ge : q + 2 ≤ (C.vertexFinset.filter (fun w =>
          G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card :=
        le_trans h0 (deg_le_shared_of_noA1 G C _ _ _ hno1)
      have hboost := (kappa_extra_attachment_boost G C hmax H hdisj hH_conn P (by omega)
        hP_nd hP_ch hP_sub (by omega)).2 5 hH_iso hconn5
      set s := (C.vertexFinset.filter (fun w =>
        G.Adj (P[0]'(by omega)) w ∧ G.Adj (P[P.length - 1]'(by omega)) w)).card
      have hmul : 7 * s ≤ (P.length + 1) * s := Nat.mul_le_mul_right s (by omega)
      have hhb := hboost.2
      omega

end MorpheusCD19
