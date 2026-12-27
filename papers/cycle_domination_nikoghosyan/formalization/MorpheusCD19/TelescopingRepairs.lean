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
public import MorpheusCD19.ExtremalFamilies

/-!
# Edition-5 V1 Path-Join Counterexamples & V2 Cyclic Telescoping Library (`MorpheusCD19.TelescopingRepairs`)

Provides the genuine `V1 SimpleGraph` and `V2 List (Fin 7)` machinery backing the Edition-5
upgrades of Theorems 10–13 in `MorpheusCD19.FrontierHypotheses`:

1. `pathJoinGraph m a` (`K_m ∨ (m + 1) P_a` on `Fin (m + (m + 1) * a)`):
   - Subgraph embedding `pathJoinGraph m a ≤ nikoghosyanJoinGraph m a`;
   - Exact minimum degree `(pathJoinGraph m a).minDegree = m + 1` for all `m ≥ 2, a ≥ 2`;
   - Universal `Walk.IsCycle` upper bound `c.length ≤ m * (a + 1)` lifted via `Walk.mapLe` from
     `nikoghosyan_join_family_exact_extremality`, proving parametric `V1` refutations of Edition 4's
     unconditional `+13` (`m = q + 4, a = 4`) and `+8` (`m = q + 3, a = 3`) claims for all `q ≥ 1`.
2. Non-recursive cyclic `List (Fin 7)` 1-bit telescoping (`phi(m) = 1_{m = 2}`):
   - Universal unconditional bound `2*sumB0 + 2*sumB2 + sumB1 ≤ cyclicWeight t L` (`t ≥ 4`);
   - Exact `+2*(t - 2)` split excess when both private classes `A1 = {1, 3}` and `A2 = {4, 6}` occur;
   - Non-split shared bound `(t + 1) * min (sumB0 L) (sumB2 L) ≤ cyclicWeight t L`.
3. Universal `V2 List (Fin 7)` `K_3` cyclic cross-counting theorem:
   - `countMulti L + singleGroups L ≤ cyclicK3Cross L` whenever `countMulti L ≥ 1 ∨ singleGroups L ≥ 2`.
-/

@[expose] public section

namespace MorpheusCD19

/-! ### Standalone Canonical Definitions (Byte-Identical with `Challenge.lean`) -/

/-- Non-recursive cyclic adjacent-pair decomposition of a list of length `≥ 2`. -/
def cyclicPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x :: y :: rest).zip (y :: rest ++ [x])

/-- Bit `0` (`v_1`), bit `1` (`v_2`), and bit `2` (`v_t`) of a 3-bit mask `m : Fin 7` (`m.val + 1 ∈ {1..7}`). -/
def maskB0 (m : Fin 7) : Bool := (m.val + 1) % 2 == 1
def maskB1 (m : Fin 7) : Bool := ((m.val + 1) / 2) % 2 == 1
def maskB2 (m : Fin 7) : Bool := ((m.val + 1) / 4) % 2 == 1
def maskIsA1 (m : Fin 7) : Bool := maskB0 m && !maskB2 m
def maskIsA2 (m : Fin 7) : Bool := maskB2 m && !maskB0 m
def maskIsMulti (m : Fin 7) : Bool :=
  (maskB0 m && maskB1 m) || (maskB0 m && maskB2 m) || (maskB1 m && maskB2 m)

/-- Exact longest-path arc weight on `P = v_1 v_2 ... v_t` (`t ≥ 4`) for 3-bit masks. -/
def maskArcW (t : ℕ) (u v : Fin 7) : ℕ :=
  if (maskB0 u && maskB2 v) || (maskB2 u && maskB0 v) then t + 1
  else if (maskB1 u && maskB2 v) || (maskB2 u && maskB1 v) then t
  else if (maskB0 u && maskB1 v) || (maskB1 u && maskB0 v) then 3
  else 2

/-- `K_3` crossing-arc predicate: every adjacent pair except identical singletons `{1, 2, 4}`. -/
def maskIsK3Cross (u v : Fin 7) : Bool :=
  !(u == v && (u.val == 0 || u.val == 1 || u.val == 3))

def sumB0 (L : List (Fin 7)) : ℕ := L.countP maskB0
def sumB1 (L : List (Fin 7)) : ℕ := L.countP maskB1
def sumB2 (L : List (Fin 7)) : ℕ := L.countP maskB2
def countMulti (L : List (Fin 7)) : ℕ := L.countP maskIsMulti
def singleGroups (L : List (Fin 7)) : ℕ :=
  (if L.any (· == (0 : Fin 7)) then 1 else 0) +
  (if L.any (· == (1 : Fin 7)) then 1 else 0) +
  (if L.any (· == (3 : Fin 7)) then 1 else 0)
def cyclicWeight (t : ℕ) (L : List (Fin 7)) : ℕ :=
  ((cyclicPairs L).map (fun p => maskArcW t p.1 p.2)).sum
def cyclicK3Cross (L : List (Fin 7)) : ℕ :=
  (cyclicPairs L).countP (fun p => maskIsK3Cross p.1 p.2)

/-- Parametric path-petal extremal join family `K_m ∨ (m + 1) P_a` on `Fin (m + (m + 1) * a)`. -/
def pathJoinGraph (m a : ℕ) : SimpleGraph (Fin (m + (m + 1) * a)) where
  Adj x y :=
    x ≠ y ∧
    (x.val < m ∨ y.val < m ∨
      ((x.val - m) / a = (y.val - m) / a ∧
       ((x.val - m) % a + 1 = (y.val - m) % a ∨ (y.val - m) % a + 1 = (x.val - m) % a)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
        (fun h2 => Or.elim h2 (fun hy => Or.inl hy)
          (fun hp => Or.inr (Or.inr (And.intro (Eq.symm hp.1) (Or.symm hp.2)))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance pathJoinGraphDecidable (m a : ℕ) :
    DecidableRel (pathJoinGraph m a).Adj :=
  fun _ _ => instDecidableAnd

/-! ### Part 1: Genuine `V1 SimpleGraph` Proofs for `pathJoinGraph m a` (`K_m ∨ (m + 1) P_a`) -/

theorem pathJoinGraph_le_nikoghosyan (m a : ℕ) :
    pathJoinGraph m a ≤ nikoghosyanJoinGraph m a := by
  intro x y h
  refine ⟨h.1, ?_⟩
  rcases h.2 with hx | hy | ⟨hp, _⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr hp)

theorem pathJoinGraph_cycle_le (m a : ℕ) (hm : 2 ≤ m) (ha : 1 ≤ a)
    (u : Fin (m + (m + 1) * a)) (c : (pathJoinGraph m a).Walk u u) (hc : c.IsCycle) :
    c.length ≤ m * (a + 1) := by
  have hle := pathJoinGraph_le_nikoghosyan m a
  let c' : (nikoghosyanJoinGraph m a).Walk u u := c.mapLe hle
  have hc' : c'.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def] at hc ⊢
    refine ⟨?_, ?_, ?_⟩
    · have ht := hc.1
      rw [SimpleGraph.Walk.isTrail_def] at ht ⊢
      have he : c'.edges = c.edges.map (Sym2.map id) := SimpleGraph.Walk.edges_map _ c
      simp only [Sym2.map_id, List.map_id] at he
      rwa [he]
    · intro hnil
      dsimp only [c', SimpleGraph.Walk.mapLe] at hnil
      cases c with
      | nil => exact hc.2.1 rfl
      | cons _ _ => simp [SimpleGraph.Walk.map] at hnil
    · have hsup : c'.support = c.support := by
        simp [c', SimpleGraph.Walk.mapLe]
      rw [hsup]
      exact hc.2.2
  have hnik := nikoghosyan_join_family_exact_extremality m a hm ha
  have hbound := (hnik.2.2.2.1 u c' hc').1
  have hmin := hnik.2.2.1
  have hlen : c'.length = c.length := SimpleGraph.Walk.length_map _ c
  rw [hlen, hmin] at hbound
  have hsub : m + a - 1 - m + 2 = a + 1 := by omega
  rwa [hsub] at hbound

theorem pathJoinGraph_minDegree (m a : ℕ) (hm : 2 ≤ m) (ha : 2 ≤ a) :
    (pathJoinGraph m a).minDegree = m + 1 := by
  set N := m + (m + 1) * a
  set G := pathJoinGraph m a
  have hm_lt_N : m < N := by
    have : 2 ≤ (m + 1) * a := by nlinarith
    omega
  have hm1_lt_N : m + 1 < N := by
    have : 2 ≤ (m + 1) * a := by nlinarith
    omega
  have : Nonempty (Fin N) := ⟨⟨m, hm_lt_N⟩⟩
  let S_hub : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m)
  have hhub_card : S_hub.card = m := by
    have hbij : S_hub.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun (w : Fin N) (hw : w ∈ S_hub) =>
          (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin m)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro w1 _ w2 _ h
        exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩
    rw [hbij, Finset.card_fin]
  have hle : G.minDegree ≤ m + 1 := by
    let v0 : Fin N := ⟨m, hm_lt_N⟩
    let v1 : Fin N := ⟨m + 1, hm1_lt_N⟩
    have hle0 : G.minDegree ≤ G.degree v0 := G.minDegree_le_degree v0
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hle0
    have hnb : G.neighborFinset v0 = insert v1 S_hub := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, S_hub,
        Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [G, pathJoinGraph, v0, v1]
      have h0d : (m - m) / a = 0 := by simp
      have h0r : (m - m) % a = 0 := by simp
      constructor
      · intro ⟨hne, h⟩
        rcases h with hlt | hlt | ⟨hdiv, hmod⟩
        · omega
        · exact Or.inr hlt
        · rw [h0d] at hdiv
          rw [h0r] at hmod
          by_cases hw : w.val < m
          · exact Or.inr hw
          · left
            have hrem : (w.val - m) % a = 1 := by omega
            have hdm := Nat.div_add_mod (w.val - m) a
            rw [← hdiv, hrem] at hdm
            exact Fin.ext (by change w.val = m + 1; omega)
      · intro h
        rcases h with rfl | hw
        · refine ⟨fun heq => by have := congrArg Fin.val heq; simp only at this; omega, Or.inr (Or.inr ?_)⟩
          have h1s : m + 1 - m = 1 := by omega
          rw [h0d, h0r, h1s, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha]
          exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨fun heq => by have := congrArg Fin.val heq; simp only at this; omega, Or.inr (Or.inl hw)⟩
    have hv1_not : v1 ∉ S_hub := by
      simp only [S_hub, Finset.mem_filter, Finset.mem_univ, true_and, v1]
      omega
    rw [hnb, Finset.card_insert_of_notMem hv1_not, hhub_card] at hle0
    exact hle0
  have hge : m + 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hlt : v.val < m
    · have hne : G.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        dsimp only [G, pathJoinGraph]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hlt⟩⟩
      rw [hne, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      have : 2 ≤ (m + 1) * a := by nlinarith
      omega
    · have hvm : m ≤ v.val := by omega
      have hhub_sub : S_hub ⊆ G.neighborFinset v := by
        intro w hw
        have hwm : w.val < m := (Finset.mem_filter.mp hw).2
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr (Or.inl hwm)⟩
      by_cases hmod0 : (v.val - m) % a = 0
      · have hq_lt : (v.val - m) / a < m + 1 := by
          have hlt1 : v.val - m < (m + 1) * a := by omega
          have hlt2 : v.val - m < a * (m + 1) := by linarith
          exact Nat.div_lt_of_lt_mul hlt2
        have hv1_lt : v.val + 1 < N := by
          have hdm := Nat.div_add_mod (v.val - m) a
          have hmul : a * ((v.val - m) / a) + a ≤ (m + 1) * a := by
            have h1 : (v.val - m) / a + 1 ≤ m + 1 := by omega
            have h2 := Nat.mul_le_mul_right a h1
            linarith
          omega
        let w1 : Fin N := ⟨v.val + 1, hv1_lt⟩
        have hw1_not : w1 ∉ S_hub := by
          simp only [S_hub, Finset.mem_filter, Finset.mem_univ, true_and, w1]
          omega
        have hw1_adj : w1 ∈ G.neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => by have := congrArg Fin.val heq; dsimp [w1] at this; omega, Or.inr (Or.inr ?_)⟩
          have hdm := Nat.div_add_mod (v.val - m) a
          have hcomm : ((v.val - m) / a) * a = a * ((v.val - m) / a) := Nat.mul_comm _ _
          have heq : w1.val - m = 1 + ((v.val - m) / a) * a := by
            dsimp [w1]; omega
          have hdiv : (w1.val - m) / a = (v.val - m) / a := by
            rw [heq, Nat.add_mul_div_right 1 _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
          have hrem : (w1.val - m) % a = 1 := by
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
          exact ⟨hdiv.symm, Or.inl (by omega)⟩
        have hsub : insert w1 S_hub ⊆ G.neighborFinset v :=
          Finset.insert_subset_iff.mpr ⟨hw1_adj, hhub_sub⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hw1_not, hhub_card] at hcard
        exact hcard
      · have hv0_lt : v.val - 1 < N := by omega
        let w0 : Fin N := ⟨v.val - 1, hv0_lt⟩
        have hw0_m : m ≤ w0.val := by
          have hpos : 0 < v.val - m := by
            by_contra h
            have hz : v.val - m = 0 := by omega
            exact hmod0 (by simp [hz])
          dsimp [w0]; omega
        have hw0_not : w0 ∉ S_hub := by
          simp only [S_hub, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hw0_adj : w0 ∈ G.neighborFinset v := by
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨fun heq => by have := congrArg Fin.val heq; dsimp [w0] at this; omega, Or.inr (Or.inr ?_)⟩
          have hdm := Nat.div_add_mod (v.val - m) a
          have hmod_lt : (v.val - m) % a < a := Nat.mod_lt _ (by omega)
          have hcomm : ((v.val - m) / a) * a = a * ((v.val - m) / a) := Nat.mul_comm _ _
          have heq : w0.val - m = ((v.val - m) % a - 1) + ((v.val - m) / a) * a := by
            dsimp [w0]; omega
          have hdiv : (w0.val - m) / a = (v.val - m) / a := by
            rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hrem : (w0.val - m) % a = (v.val - m) % a - 1 := by
            rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          exact ⟨hdiv.symm, Or.inr (by omega)⟩
        have hsub : insert w0 S_hub ⊆ G.neighborFinset v :=
          Finset.insert_subset_iff.mpr ⟨hw0_adj, hhub_sub⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hw0_not, hhub_card] at hcard
        exact hcard
  exact le_antisymm hle hge

/-! ### Part 2: Universal `V2 List (Fin 7)` 1-Bit Telescoping & `K_3` Cross-Counting -/

private def b2n (b : Bool) : ℕ := if b then 1 else 0
private def maskInLeft (m : Fin 7) : Bool := m.val == 0 || m.val == 1 || m.val == 2
private def maskPhi (m : Fin 7) : ℕ := if m.val == 1 then 1 else 0
private def maskWNode (m : Fin 7) : ℕ := 2 * b2n (maskB0 m) + 2 * b2n (maskB2 m) + b2n (maskB1 m)
private def maskShared (m : Fin 7) : Bool := maskB0 m && maskB2 m
private def stepBonus (u v : Fin 7) : ℕ :=
  b2n (maskIsA2 u && !maskIsA2 v) + b2n (maskInLeft u && !maskInLeft v)

private def pathPairs {α : Type*} : List α → List (α × α)
  | x :: y :: rest => (x, y) :: pathPairs (y :: rest)
  | _ => []

private lemma zip_append_eq {α : Type*} (z : α) :
    ∀ (x : α) (rest : List α),
      (x :: rest).zip (rest ++ [z]) = pathPairs (x :: rest) ++ [(rest.getLastD x, z)]
  | x, [] => rfl
  | x, y :: tail => by
    simp only [List.cons_append, List.zip_cons_cons, pathPairs, List.getLastD_cons]
    rw [zip_append_eq z y tail]

private lemma cyclicPairs_eq_pathPairs {α : Type*} (x y : α) (tail : List α) :
    cyclicPairs (x :: y :: tail) =
      pathPairs (x :: y :: tail) ++ [((y :: tail).getLastD x, x)] :=
  zip_append_eq x x (y :: tail)

private lemma pointwise_telescoping (u v : Fin 7) (t : ℕ) (ht : 4 ≤ t) :
    maskWNode u + maskPhi u + stepBonus u v * (t - 2) ≤ maskArcW t u v + maskPhi v := by
  fin_cases u <;> fin_cases v <;>
    simp [maskWNode, maskPhi, stepBonus, maskArcW, maskB0, maskB1, maskB2,
      maskIsA2, maskInLeft, b2n] <;> omega

private lemma pointwise_shared (u v : Fin 7) (t : ℕ) (ht : 4 ≤ t) :
    b2n (maskShared u) * (t + 1) + maskPhi u ≤ maskArcW t u v + maskPhi v := by
  fin_cases u <;> fin_cases v <;>
    simp [maskShared, maskPhi, maskArcW, maskB0, maskB1, maskB2, b2n] <;> omega

private lemma path_telescoping (t : ℕ) (ht : 4 ≤ t) :
    ∀ (x : Fin 7) (rest : List (Fin 7)),
      2 * sumB0 (x :: rest) + 2 * sumB2 (x :: rest) + sumB1 (x :: rest) +
        maskPhi x +
        ((pathPairs (x :: rest)).map (fun p => stepBonus p.1 p.2)).sum * (t - 2)
      ≤ ((pathPairs (x :: rest)).map (fun p => maskArcW t p.1 p.2)).sum +
        maskPhi (rest.getLastD x) + maskWNode (rest.getLastD x)
  | x, [] => by
    fin_cases x <;> simp [sumB0, sumB1, sumB2, pathPairs, maskWNode, maskPhi,
      maskB0, maskB1, maskB2, b2n]
  | x, y :: tail => by
    have ih := path_telescoping t ht y tail
    have hpt := pointwise_telescoping x y t ht
    simp only [pathPairs, List.map_cons, List.sum_cons, List.getLastD_cons,
      sumB0, sumB1, sumB2, List.countP_cons] at ih ⊢
    have hmul : (stepBonus x y + ((pathPairs (y :: tail)).map (fun p => stepBonus p.1 p.2)).sum) * (t - 2) =
        stepBonus x y * (t - 2) + ((pathPairs (y :: tail)).map (fun p => stepBonus p.1 p.2)).sum * (t - 2) :=
      Nat.add_mul _ _ _
    rw [hmul]
    have hx : maskWNode x =
        2 * (if maskB0 x = true then 1 else 0) +
        2 * (if maskB2 x = true then 1 else 0) +
        (if maskB1 x = true then 1 else 0) := rfl
    omega

private lemma cyclic_telescoping_dual (x y : Fin 7) (tail : List (Fin 7)) (t : ℕ) (ht : 4 ≤ t) :
    2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) +
      ((cyclicPairs (x :: y :: tail)).map (fun p => stepBonus p.1 p.2)).sum * (t - 2)
    ≤ cyclicWeight t (x :: y :: tail) := by
  have hp := path_telescoping t ht x (y :: tail)
  have hcl := pointwise_telescoping ((y :: tail).getLastD x) x t ht
  rw [cyclicWeight, cyclicPairs_eq_pathPairs]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have hmul : (((pathPairs (x :: y :: tail)).map (fun p => stepBonus p.1 p.2)).sum +
      (stepBonus ((y :: tail).getLastD x) x + 0)) * (t - 2) =
      ((pathPairs (x :: y :: tail)).map (fun p => stepBonus p.1 p.2)).sum * (t - 2) +
      stepBonus ((y :: tail).getLastD x) x * (t - 2) := by
    rw [Nat.add_zero, Nat.add_mul]
  rw [hmul]
  omega

private lemma path_trans_exists (p : Fin 7 → Bool) :
    ∀ (x : Fin 7) (rest : List (Fin 7)),
      p x = true → p (rest.getLastD x) = false →
      1 ≤ (pathPairs (x :: rest)).countP (fun q => p q.1 && !p q.2)
  | x, [], h1, h2 => by simp at h2; exact absurd (h1.symm.trans h2) (by decide)
  | x, y :: tail, h1, h2 => by
    simp only [pathPairs, List.countP_cons, List.getLastD_cons] at h2 ⊢
    cases hy : p y with
    | false =>
      rw [h1]; simp
    | true =>
      have ih := path_trans_exists p y tail hy h2
      omega

private lemma path_trans_mem (p : Fin 7 → Bool) :
    ∀ (x : Fin 7) (rest : List (Fin 7)),
      (∃ u ∈ x :: rest, p u = true) →
      (∃ v ∈ x :: rest, p v = false) →
      1 ≤ (pathPairs (x :: rest)).countP (fun q => p q.1 && !p q.2) +
          b2n (p (rest.getLastD x) && !p x)
  | x, [], ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩ => by
    simp only [List.mem_singleton] at hu hv
    subst hu; subst hv
    exact absurd (hpu.symm.trans hpv) (by decide)
  | x, y :: tail, ⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩ => by
    cases hx : p x with
    | true =>
      cases hlast : p ((y :: tail).getLastD x) with
      | false =>
        have h1 := path_trans_exists p x (y :: tail) hx hlast
        omega
      | true =>
        cases hv with
        | head => exact absurd (hx.symm.trans hpv) (by decide)
        | tail _ hv' =>
          suffices hs : ∀ (a : Fin 7) (rs : List (Fin 7)), p a = true →
              (∃ z ∈ a :: rs, p z = false) →
              1 ≤ (pathPairs (a :: rs)).countP (fun q => p q.1 && !p q.2) by
            have := hs x (y :: tail) hx ⟨v, List.mem_cons_of_mem x hv', hpv⟩
            omega
          intro a rs
          induction rs generalizing a with
          | nil =>
            intro ha ⟨z, hz, hzp⟩
            simp only [List.mem_singleton] at hz; subst hz
            exact absurd (ha.symm.trans hzp) (by decide)
          | cons b tl ih =>
            intro ha ⟨z, hz, hzp⟩
            simp only [pathPairs, List.countP_cons]
            cases hb : p b with
            | false => rw [ha]; simp
            | true =>
              cases hz with
              | head => exact absurd (ha.symm.trans hzp) (by decide)
              | tail _ hz' =>
                have := ih b hb ⟨z, hz', hzp⟩
                omega
    | false =>
      cases hlast : p ((y :: tail).getLastD x) with
      | true =>
        simp [b2n]
      | false =>
        cases hu with
        | head => exact absurd (hx.symm.trans hpu) (by decide)
        | tail _ hu' =>
          suffices hs : ∀ (a : Fin 7) (rs : List (Fin 7)), p (rs.getLastD a) = false →
              (∃ z ∈ a :: rs, p z = true) →
              1 ≤ (pathPairs (a :: rs)).countP (fun q => p q.1 && !p q.2) by
            have := hs x (y :: tail) hlast ⟨u, List.mem_cons_of_mem x hu', hpu⟩
            omega
          intro a rs
          induction rs generalizing a with
          | nil =>
            intro hlast' ⟨z, hz, hzp⟩
            simp only [List.mem_singleton] at hz; subst hz
            simp only [List.getLastD_nil] at hlast'
            exact absurd (hzp.symm.trans hlast') (by decide)
          | cons b tl ih =>
            intro hlast' ⟨z, hz, hzp⟩
            simp only [List.getLastD_cons] at hlast'
            simp only [pathPairs, List.countP_cons]
            cases hz with
            | head =>
              cases hb : p b with
              | false => rw [hzp]; simp
              | true =>
                have := ih b hlast' ⟨b, List.mem_cons_self, hb⟩
                omega
            | tail _ hz' =>
              have := ih b hlast' ⟨z, hz', hzp⟩
              omega

private lemma cyclic_trans_ge_one (p : Fin 7 → Bool) (x y : Fin 7) (tail : List (Fin 7))
    (ht : ∃ u ∈ x :: y :: tail, p u = true)
    (hf : ∃ v ∈ x :: y :: tail, p v = false) :
    1 ≤ (cyclicPairs (x :: y :: tail)).countP (fun q => p q.1 && !p q.2) := by
  rw [cyclicPairs_eq_pathPairs, List.countP_append]
  have h1 := path_trans_mem p x (y :: tail) ht hf
  simp only [List.countP_cons, List.countP_nil, b2n] at h1 ⊢
  omega

private lemma sum_stepBonus_ge_counts (ps : List (Fin 7 × Fin 7)) :
    ps.countP (fun q => maskIsA2 q.1 && !maskIsA2 q.2) +
    ps.countP (fun q => maskInLeft q.1 && !maskInLeft q.2) ≤
      (ps.map (fun q => stepBonus q.1 q.2)).sum := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    have hp : stepBonus p.1 p.2 =
        (if (maskIsA2 p.1 && !maskIsA2 p.2) = true then 1 else 0) +
        (if (maskInLeft p.1 && !maskInLeft p.2) = true then 1 else 0) := rfl
    omega

private lemma path_shared_bound (t : ℕ) (ht : 4 ≤ t) :
    ∀ (x : Fin 7) (rest : List (Fin 7)),
      (x :: rest).countP maskShared * (t + 1) + maskPhi x
      ≤ ((pathPairs (x :: rest)).map (fun p => maskArcW t p.1 p.2)).sum +
        b2n (maskShared (rest.getLastD x)) * (t + 1) + maskPhi (rest.getLastD x)
  | x, [] => by
    fin_cases x <;> simp [pathPairs, maskShared, maskPhi, maskB0, maskB2, b2n]
  | x, y :: tail => by
    have ih := path_shared_bound t ht y tail
    have hpt := pointwise_shared x y t ht
    rw [List.countP_cons]
    simp only [pathPairs, List.map_cons, List.sum_cons, List.getLastD_cons]
    have hmul : ((y :: tail).countP maskShared + if maskShared x = true then 1 else 0) * (t + 1) =
        (y :: tail).countP maskShared * (t + 1) + b2n (maskShared x) * (t + 1) := by
      rw [Nat.add_mul]; rfl
    rw [hmul]
    omega

private lemma cyclic_shared_bound (x y : Fin 7) (tail : List (Fin 7)) (t : ℕ) (ht : 4 ≤ t) :
    (t + 1) * (x :: y :: tail).countP maskShared ≤ cyclicWeight t (x :: y :: tail) := by
  have hp := path_shared_bound t ht x (y :: tail)
  have hcl := pointwise_shared ((y :: tail).getLastD x) x t ht
  rw [cyclicWeight, cyclicPairs_eq_pathPairs]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [Nat.mul_comm (t + 1)]
  omega

private lemma sumB0_eq_shared_of_noA1 :
    ∀ (L : List (Fin 7)), (∀ m ∈ L, maskIsA1 m = false) → sumB0 L = L.countP maskShared
  | [], _ => rfl
  | x :: rest, h => by
    have hx := h x List.mem_cons_self
    have ih := sumB0_eq_shared_of_noA1 rest (fun m hm => h m (List.mem_cons_of_mem x hm))
    simp only [sumB0, List.countP_cons] at ih ⊢
    have hxeq : maskB0 x = maskShared x := by
      fin_cases x <;> simp [maskIsA1, maskB0, maskB2, maskShared] at hx ⊢
    rw [hxeq, ih]

private lemma sumB2_eq_shared_of_noA2 :
    ∀ (L : List (Fin 7)), (∀ m ∈ L, maskIsA2 m = false) → sumB2 L = L.countP maskShared
  | [], _ => rfl
  | x :: rest, h => by
    have hx := h x List.mem_cons_self
    have ih := sumB2_eq_shared_of_noA2 rest (fun m hm => h m (List.mem_cons_of_mem x hm))
    simp only [sumB2, List.countP_cons] at ih ⊢
    have hxeq : maskB2 x = maskShared x := by
      fin_cases x <;> simp [maskIsA2, maskB0, maskB2, maskShared] at hx ⊢
    rw [hxeq, ih]

theorem cyclic_list_telescoping_v2 (x y : Fin 7) (tail : List (Fin 7)) (t : ℕ) (ht : 4 ≤ t) :
    (2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) ≤
      cyclicWeight t (x :: y :: tail)) ∧
    ((∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true) →
     (∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true) →
     2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) + 2 * (t - 2) ≤
      cyclicWeight t (x :: y :: tail)) ∧
    (((∀ m ∈ x :: y :: tail, maskIsA1 m = false) ∨ (∀ m ∈ x :: y :: tail, maskIsA2 m = false)) →
     (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) ≤
      cyclicWeight t (x :: y :: tail)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := cyclic_telescoping_dual x y tail t ht
    omega
  · intro ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩
    have hdual := cyclic_telescoping_dual x y tail t ht
    have hu1_nA2 : maskIsA2 u1 = false := by
      fin_cases u1 <;> simp [maskIsA1, maskIsA2, maskB0, maskB2] at h1 ⊢
    have hu1_L : maskInLeft u1 = true := by
      fin_cases u1 <;> simp [maskIsA1, maskInLeft, maskB0, maskB2] at h1 ⊢
    have hu2_nL : maskInLeft u2 = false := by
      fin_cases u2 <;> simp [maskIsA2, maskInLeft, maskB0, maskB2] at h2 ⊢
    have ht1 := cyclic_trans_ge_one maskIsA2 x y tail ⟨u2, hu2, h2⟩ ⟨u1, hu1, hu1_nA2⟩
    have ht2 := cyclic_trans_ge_one maskInLeft x y tail ⟨u1, hu1, hu1_L⟩ ⟨u2, hu2, hu2_nL⟩
    have hsb := sum_stepBonus_ge_counts (cyclicPairs (x :: y :: tail))
    have hmul : 2 * (t - 2) ≤ ((cyclicPairs (x :: y :: tail)).map (fun p => stepBonus p.1 p.2)).sum * (t - 2) :=
      Nat.mul_le_mul_right (t - 2) (by omega)
    omega
  · intro hns
    have hsh := cyclic_shared_bound x y tail t ht
    rcases hns with hno1 | hno2
    · have heq := sumB0_eq_shared_of_noA1 (x :: y :: tail) hno1
      have hmin : min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) ≤ (x :: y :: tail).countP maskShared := by
        rw [← heq]; exact Nat.min_le_left _ _
      exact le_trans (Nat.mul_le_mul_left (t + 1) hmin) hsh
    · have heq := sumB2_eq_shared_of_noA2 (x :: y :: tail) hno2
      have hmin : min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) ≤ (x :: y :: tail).countP maskShared := by
        rw [← heq]; exact Nat.min_le_right _ _
      exact le_trans (Nat.mul_le_mul_left (t + 1) hmin) hsh

/-! ### Part 2b (Edition 8): Universal One-Sided `a_2 = 0` Telescoping Bound -/

private def maskWOne (t : ℕ) (m : Fin 7) : ℕ :=
  2 * b2n (maskB0 m) + (t - 1) * b2n (maskB2 m)

private lemma pointwise_onesided_noA2 (u v : Fin 7) (t : ℕ) (ht : 4 ≤ t)
    (hu : maskIsA2 u = false) (hv : maskIsA2 v = false) :
    maskWOne t u + maskPhi u + b2n (!maskB2 u && maskB2 v) * (t - 1) ≤
      maskArcW t u v + maskPhi v := by
  fin_cases u <;> fin_cases v <;>
    simp [maskIsA2, maskWOne, maskPhi, maskArcW, maskB0, maskB1, maskB2, b2n] at hu hv ⊢ <;>
    omega

private lemma path_onesided_noA2 (t : ℕ) (ht : 4 ≤ t) :
    ∀ (x : Fin 7) (rest : List (Fin 7)),
      (∀ m ∈ x :: rest, maskIsA2 m = false) →
      2 * sumB0 (x :: rest) + (t - 1) * sumB2 (x :: rest) + maskPhi x +
        ((pathPairs (x :: rest)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) * (t - 1)
      ≤ ((pathPairs (x :: rest)).map (fun p => maskArcW t p.1 p.2)).sum +
        maskPhi (rest.getLastD x) + maskWOne t (rest.getLastD x)
  | x, [], _ => by
    fin_cases x <;>
      simp [sumB0, sumB2, pathPairs, maskWOne, maskPhi, maskB0, maskB2, b2n]
  | x, y :: tail, hall => by
    have hx : maskIsA2 x = false := hall x List.mem_cons_self
    have hy : maskIsA2 y = false := hall y (List.mem_cons_of_mem x List.mem_cons_self)
    have hrest : ∀ m ∈ y :: tail, maskIsA2 m = false :=
      fun m hm => hall m (List.mem_cons_of_mem x hm)
    have ih := path_onesided_noA2 t ht y tail hrest
    have hpt := pointwise_onesided_noA2 x y t ht hx hy
    simp only [pathPairs, List.map_cons, List.sum_cons, List.countP_cons, List.getLastD_cons,
      sumB0, sumB2] at ih ⊢
    have hmul : (((pathPairs (y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) +
        if (!maskB2 x && maskB2 y) = true then 1 else 0) * (t - 1) =
        ((pathPairs (y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) * (t - 1) +
        b2n (!maskB2 x && maskB2 y) * (t - 1) := by
      rw [Nat.add_mul]; rfl
    have hmul0 : (t - 1) * ((tail.countP maskB2 + if maskB2 y = true then 1 else 0) +
        if maskB2 x = true then 1 else 0) =
        (t - 1) * (tail.countP maskB2 + if maskB2 y = true then 1 else 0) +
        (t - 1) * b2n (maskB2 x) := by
      rw [Nat.mul_add]; rfl
    rw [hmul, hmul0]
    have hwx : maskWOne t x = 2 * b2n (maskB0 x) + (t - 1) * b2n (maskB2 x) := rfl
    have hb0 : b2n (maskB0 x) = if maskB0 x = true then 1 else 0 := rfl
    omega

private lemma mem_getLastD : ∀ (x : Fin 7) (rest : List (Fin 7)), rest.getLastD x ∈ x :: rest
  | _, [] => List.mem_cons_self
  | x, y :: tail => by
    simp only [List.getLastD_cons]
    exact List.mem_cons_of_mem x (mem_getLastD y tail)

/-- Universal one-sided `a_2 = 0` cyclic telescoping bound: when no mask lies in `A_2 = {4, 6}`,
at least one mask lies in `A_1 = {1, 3}`, and `sumB2 L ≥ 1`, every cyclic sequence satisfies
`2 * sumB0 L + (t - 1) * sumB2 L + (t - 1) ≤ cyclicWeight t L` (`t ≥ 4`). -/
theorem cyclic_list_onesided_noA2_v2 (x y : Fin 7) (tail : List (Fin 7)) (t : ℕ) (ht : 4 ≤ t)
    (hno2 : ∀ m ∈ x :: y :: tail, maskIsA2 m = false)
    (hA1 : ∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true)
    (hB2 : 1 ≤ sumB2 (x :: y :: tail)) :
    2 * sumB0 (x :: y :: tail) + (t - 1) * sumB2 (x :: y :: tail) + (t - 1) ≤
      cyclicWeight t (x :: y :: tail) := by
  have hp := path_onesided_noA2 t ht x (y :: tail) hno2
  have hlast_mem : (y :: tail).getLastD x ∈ x :: y :: tail := mem_getLastD x (y :: tail)
  have hcl := pointwise_onesided_noA2 ((y :: tail).getLastD x) x t ht
    (hno2 _ hlast_mem) (hno2 x List.mem_cons_self)
  have hcyc : 2 * sumB0 (x :: y :: tail) + (t - 1) * sumB2 (x :: y :: tail) +
      ((cyclicPairs (x :: y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) * (t - 1)
      ≤ cyclicWeight t (x :: y :: tail) := by
    rw [cyclicWeight, cyclicPairs_eq_pathPairs]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.countP_append, List.countP_cons, List.countP_nil]
    have hmul : (((pathPairs (x :: y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) +
        (0 + if (!maskB2 ((y :: tail).getLastD x) && maskB2 x) = true then 1 else 0)) * (t - 1) =
        ((pathPairs (x :: y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) * (t - 1) +
        b2n (!maskB2 ((y :: tail).getLastD x) && maskB2 x) * (t - 1) := by
      rw [Nat.zero_add, Nat.add_mul]; rfl
    rw [hmul]
    omega
  rcases hA1 with ⟨u1, hu1, h1⟩
  have hu1_nb2 : (!maskB2 u1) = true := by
    fin_cases u1 <;> simp [maskIsA1, maskB0, maskB2] at h1 ⊢
  have hex_b2 : ∃ u2 ∈ x :: y :: tail, (!maskB2 u2) = false := by
    by_contra hno
    push Not at hno
    have hz : sumB2 (x :: y :: tail) = 0 := by
      rw [sumB2, List.countP_eq_zero]
      intro m hm
      have hfm : (!maskB2 m) = true := Bool.eq_true_of_not_eq_false (hno m hm)
      cases hb : maskB2 m <;> simp [hb] at hfm ⊢
    omega
  have htr := cyclic_trans_ge_one (fun m => !maskB2 m) x y tail ⟨u1, hu1, hu1_nb2⟩ hex_b2
  have htr' : 1 ≤ (cyclicPairs (x :: y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2) := by
    simpa [Bool.not_not] using htr
  have hmul : 1 * (t - 1) ≤
      ((cyclicPairs (x :: y :: tail)).countP (fun p => !maskB2 p.1 && maskB2 p.2)) * (t - 1) :=
    Nat.mul_le_mul_right (t - 1) htr'
  omega

/-! ### Part 3: Universal `V2 List (Fin 7)` `K_3` Cyclic Cross-Counting -/

private lemma pointwise_k3_cross (u v : Fin 7) :
    b2n (maskIsMulti u) +
    b2n ((u == 0) && !(v == 0)) +
    b2n ((u == 1) && !(v == 1)) +
    b2n ((u == 3) && !(v == 3)) ≤ b2n (maskIsK3Cross u v) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma path_k3_cross :
    ∀ (x : Fin 7) (rest : List (Fin 7)),
      countMulti (x :: rest) +
        (pathPairs (x :: rest)).countP (fun q => (q.1 == 0) && !(q.2 == 0)) +
        (pathPairs (x :: rest)).countP (fun q => (q.1 == 1) && !(q.2 == 1)) +
        (pathPairs (x :: rest)).countP (fun q => (q.1 == 3) && !(q.2 == 3))
      ≤ (pathPairs (x :: rest)).countP (fun q => maskIsK3Cross q.1 q.2) +
        b2n (maskIsMulti (rest.getLastD x))
  | x, [] => by
    fin_cases x <;> simp [countMulti, pathPairs, maskIsMulti, maskB0, maskB1, maskB2, b2n]
  | x, y :: tail => by
    have ih := path_k3_cross y tail
    have hpt := pointwise_k3_cross x y
    simp only [countMulti, pathPairs, List.countP_cons, List.getLastD_cons, b2n] at ih hpt ⊢
    omega

theorem cyclic_k3_cross_v2 (x y : Fin 7) (tail : List (Fin 7))
    (hcond : 1 ≤ countMulti (x :: y :: tail) ∨ 2 ≤ singleGroups (x :: y :: tail)) :
    countMulti (x :: y :: tail) + singleGroups (x :: y :: tail) ≤
      cyclicK3Cross (x :: y :: tail) := by
  have hp := path_k3_cross x (y :: tail)
  have hcl := pointwise_k3_cross ((y :: tail).getLastD x) x
  have hcyc : countMulti (x :: y :: tail) +
      (cyclicPairs (x :: y :: tail)).countP (fun q => (q.1 == 0) && !(q.2 == 0)) +
      (cyclicPairs (x :: y :: tail)).countP (fun q => (q.1 == 1) && !(q.2 == 1)) +
      (cyclicPairs (x :: y :: tail)).countP (fun q => (q.1 == 3) && !(q.2 == 3))
      ≤ cyclicK3Cross (x :: y :: tail) := by
    rw [cyclicK3Cross, cyclicPairs_eq_pathPairs]
    simp only [List.countP_append, List.countP_cons, List.countP_nil, b2n] at hp hcl ⊢
    omega
  have hother : ∀ c : Fin 7, (c = 0 ∨ c = 1 ∨ c = 3) →
      ∃ m ∈ x :: y :: tail, (m == c) = false := by
    intro c hc
    rcases hcond with hmul | hsg
    · have hex : ∃ m ∈ x :: y :: tail, maskIsMulti m = true := by
        by_contra hno
        push Not at hno
        have hz : countMulti (x :: y :: tail) = 0 := by
          rw [countMulti, List.countP_eq_zero]
          intro m hm; exact hno m hm
        omega
      rcases hex with ⟨m, hm, hmi⟩
      refine ⟨m, hm, ?_⟩
      rcases hc with rfl | rfl | rfl <;> fin_cases m <;>
        simp [maskIsMulti, maskB0, maskB1, maskB2] at hmi ⊢
    · unfold singleGroups at hsg
      rcases hc with rfl | rfl | rfl
      · by_cases h1 : (x :: y :: tail).any (· == (1 : Fin 7)) = true
        · rcases List.any_eq_true.mp h1 with ⟨m, hm, hm1⟩
          exact ⟨m, hm, by have : m = 1 := eq_of_beq hm1; subst this; rfl⟩
        · by_cases h3 : (x :: y :: tail).any (· == (3 : Fin 7)) = true
          · rcases List.any_eq_true.mp h3 with ⟨m, hm, hm3⟩
            exact ⟨m, hm, by have : m = 3 := eq_of_beq hm3; subst this; rfl⟩
          · simp [h1, h3] at hsg
            split at hsg <;> omega
      · by_cases h0 : (x :: y :: tail).any (· == (0 : Fin 7)) = true
        · rcases List.any_eq_true.mp h0 with ⟨m, hm, hm0⟩
          exact ⟨m, hm, by have : m = 0 := eq_of_beq hm0; subst this; rfl⟩
        · by_cases h3 : (x :: y :: tail).any (· == (3 : Fin 7)) = true
          · rcases List.any_eq_true.mp h3 with ⟨m, hm, hm3⟩
            exact ⟨m, hm, by have : m = 3 := eq_of_beq hm3; subst this; rfl⟩
          · simp [h0, h3] at hsg
            split at hsg <;> omega
      · by_cases h0 : (x :: y :: tail).any (· == (0 : Fin 7)) = true
        · rcases List.any_eq_true.mp h0 with ⟨m, hm, hm0⟩
          exact ⟨m, hm, by have : m = 0 := eq_of_beq hm0; subst this; rfl⟩
        · by_cases h1 : (x :: y :: tail).any (· == (1 : Fin 7)) = true
          · rcases List.any_eq_true.mp h1 with ⟨m, hm, hm1⟩
            exact ⟨m, hm, by have : m = 1 := eq_of_beq hm1; subst this; rfl⟩
          · simp [h0, h1] at hsg
            split at hsg <;> omega
  have hsingle : ∀ c : Fin 7, (c = 0 ∨ c = 1 ∨ c = 3) →
      (if (x :: y :: tail).any (· == c) then 1 else 0) ≤
        (cyclicPairs (x :: y :: tail)).countP (fun q => (q.1 == c) && !(q.2 == c)) := by
    intro c hc
    by_cases hany : (x :: y :: tail).any (· == c) = true
    · simp only [hany, ↓reduceIte]
      rcases List.any_eq_true.mp hany with ⟨u, hu, huc⟩
      exact cyclic_trans_ge_one (fun m => m == c) x y tail ⟨u, hu, huc⟩ (hother c hc)
    · simp [hany]
  have hs0 := hsingle 0 (Or.inl rfl)
  have hs1 := hsingle 1 (Or.inr (Or.inl rfl))
  have hs3 := hsingle 3 (Or.inr (Or.inr rfl))
  unfold singleGroups
  omega

end MorpheusCD19
