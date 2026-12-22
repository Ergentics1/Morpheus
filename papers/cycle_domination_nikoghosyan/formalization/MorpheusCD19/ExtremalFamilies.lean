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

/-!
# Extremal Join Families, Cycle/Path Upper Bounds, and Exact Sharpness Witnesses

Mathlib4 `v4.36.0` proofs of Theorems 5–8 of the Paper #19 Palomar companion:
5. `nikoghosyan_join_family_exact_extremality`: genuine `SimpleGraph (Fin (lam + (lam + 1) * a))`
   join family `H(lam, a) = K_lam ∨ (lam + 1) K_a` for all `lam ≥ 2, a ≥ 1`: proves connectivity,
   exact hub/petal degrees, exact `minDegree = lam + a - 1`, universal `Walk.IsCycle` upper bound
   `c.length ≤ lam * (G.minDegree - lam + 2)` with an untouched `K_a` petal, and exact Theorem 1
   degree deficit `1` at `a = lam`.
6. `twoK4_connectivity_sharpness_witness`: `twoK4Graph` (`Fin 7`) is connected with
   `minDegree = 3` satisfying Nikoghosyan's degree bound, has cut-vertex `0` disconnecting
   `twoK4Graph.induce {v | v ≠ 0}`, contains a `4`-cycle, and EVERY cycle satisfies `c.length ≤ 4 < 6`.
7. `pairThreeEdges_degree_sharpness_witness`: `pairThreeEdgesGraph` (`Fin 8`, `K_2 ∨ 3 K_2`) is
   `2`-vertex-connected (`∀ x, (G.induce {v | v ≠ x}).Connected`), has `minDegree = 3` missing
   `10/3` by `1/3`, contains a `6`-cycle, and EVERY cycle satisfies `c.length ≤ 6`.
8. `li_ning_woodall_bipartite_sharpness_family`: `liNingJoinGraph m` (`K_m ∨ (m + 2) K_1` on
   `Fin (2 * m + 2)`) for all `m ≥ 2` is `2`-vertex-connected, has exact high-degree count `m`
   missing Li & Ning (2021) Theorem 1.1 (`n - 1 ≤ 2 |S|`) by exact integer `1`, and EVERY
   simple `(x, y)`-path (`Walk.IsPath`) between independent-set terminals satisfies
   `p.length ≤ 2 * m < 2 * m + 1`.
-/

@[expose] public section

namespace MorpheusCD19

open scoped BigOperators

/-- Parametric Nikoghosyan extremal join graph `H(lam, a) = K_lam ∨ (lam + 1) K_a` on
`Fin (lam + (lam + 1) * a)`. -/
def nikoghosyanJoinGraph (lam a : ℕ) : SimpleGraph (Fin (lam + (lam + 1) * a)) where
  Adj x y := x ≠ y ∧ (x.val < lam ∨ y.val < lam ∨ (x.val - lam) / a = (y.val - lam) / a)
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with hx | hy | hp
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hy
    · exact Or.inr (Or.inr hp.symm)⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance nikoghosyanJoinGraphDecidable (lam a : ℕ) :
    DecidableRel (nikoghosyanJoinGraph lam a).Adj := by
  intro x y
  dsimp only [nikoghosyanJoinGraph]
  infer_instance

/-- Two `K_4` cliques sharing cut-vertex `0` on `Fin 7`. -/
def twoK4Graph : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ ((x.val ≤ 3 ∧ y.val ≤ 3) ∨
    ((x.val = 0 ∨ 4 ≤ x.val) ∧ (y.val = 0 ∨ 4 ≤ y.val)))
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance twoK4GraphDecidable : DecidableRel twoK4Graph.Adj := by
  intro x y
  dsimp only [twoK4Graph]
  infer_instance

/-- `K_2 ∨ 3 K_2` on `Fin 8` (identical to `nikoghosyanJoinGraph 2 2`). -/
def pairThreeEdgesGraph : SimpleGraph (Fin 8) :=
  nikoghosyanJoinGraph 2 2

instance pairThreeEdgesGraphDecidable : DecidableRel pairThreeEdgesGraph.Adj := by
  dsimp only [pairThreeEdgesGraph]
  infer_instance

/-- Li & Ning (2021) Theorem 1.1 sharpness family `K_m ∨ (m + 2) K_1` on `Fin (2 * m + 2)`. -/
def liNingJoinGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 2)) where
  Adj x y := x ≠ y ∧ (x.val < m ∨ y.val < m)
  symm := ⟨by
    intro x y ⟨hne, h⟩
    exact ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance liNingJoinGraphDecidable (m : ℕ) : DecidableRel (liNingJoinGraph m).Adj := by
  intro x y
  dsimp only [liNingJoinGraph]
  infer_instance

/-! ### List Combinatorics Lemmas for Cycle and Path Pigeonhole Bounds -/

private theorem list_nodup_count_transitions_le {α : Type*} [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (hpos : 0 < l.length)
    (Q : α → Prop) [DecidablePred Q]
    (T : Finset (Fin l.length))
    (hT : ∀ i ∈ T, Q (l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ hpos⟩)) :
    T.card ≤ (l.toFinset.filter Q).card := by
  let f : Fin l.length → α := fun i => l.get ⟨(i.val + 1) % l.length, Nat.mod_lt _ hpos⟩
  have hf_maps : ∀ i ∈ T, f i ∈ l.toFinset.filter Q := by
    intro i hi
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨List.get_mem l _, hT i hi⟩
  have hf_inj : Set.InjOn f T := by
    intro i _ j _ hij
    have hidx : (⟨(i.val + 1) % l.length, Nat.mod_lt _ hpos⟩ : Fin l.length) =
        ⟨(j.val + 1) % l.length, Nat.mod_lt _ hpos⟩ := (List.nodup_iff_injective_get.mp hnodup) hij
    have hmod : (i.val + 1) % l.length = (j.val + 1) % l.length := congrArg Fin.val hidx
    ext
    by_cases hi1 : i.val + 1 < l.length <;> by_cases hj1 : j.val + 1 < l.length
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hmod; omega
    · have hj_eq : j.val + 1 = l.length := by omega
      rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hmod; omega
    · have hi_eq : i.val + 1 = l.length := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hmod; omega
    · omega
  exact Finset.card_le_card_of_injOn f hf_maps hf_inj

private theorem isCycle_tail_adj {V : Type*} {G : SimpleGraph V} {u : V}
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

private theorem isCycle_mem_support_iff_tail {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) (v : V) :
    v ∈ c.support ↔ v ∈ c.support.tail := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons hadj p =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons]
    constructor
    · rintro (rfl | hp)
      · exact SimpleGraph.Walk.end_mem_support p
      · exact hp
    · intro hp
      exact Or.inr hp

private theorem isPath_indep_count_le_hub_add_one {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (I : V → Prop) [DecidablePred I]
    (hindep : ∀ a b : V, G.Adj a b → I a → ¬ I b) :
    (p.support.toFinset.filter I).card ≤ (p.support.toFinset.filter (fun v => ¬ I v)).card + 1 := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  let T : Finset (Fin p.support.length) :=
    Finset.univ.filter (fun i : Fin p.support.length => i.val < p.length ∧ I (p.support.get i))
  have hcard_I : (p.support.toFinset.filter I).card ≤ T.card + 1 := by
    let allI : Finset (Fin p.support.length) :=
      Finset.univ.filter (fun i : Fin p.support.length => I (p.support.get i))
    have hallI_eq : allI.card = (p.support.toFinset.filter I).card := by
      refine Finset.card_bij (fun i _ => p.support.get i) ?_ ?_ ?_
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem p.support i), hi'⟩
      · intro i _ j _ hij
        exact (List.nodup_iff_injective_get.mp hnodup) hij
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv'.1)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv'.2⟩, rfl⟩
    rw [← hallI_eq]
    have hsub : allI ⊆ insert ⟨p.length, by omega⟩ T := by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_insert]
      by_cases hlt : i.val < p.length
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, hi'⟩)
      · left
        have hi_lt : i.val < p.support.length := i.isLt
        exact Fin.ext (by dsimp only; omega)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hT_le : T.card ≤ (p.support.toFinset.filter (fun v => ¬ I v)).card := by
    let g : Fin p.support.length → V := fun i =>
      if h : i.val + 1 < p.support.length then p.support.get ⟨i.val + 1, h⟩ else y
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro i hi
      have hi' : i.val < p.length ∧ I (p.support.get i) := (Finset.mem_filter.mp hi).2
      have h1 : i.val + 1 < p.support.length := by omega
      have hgi_eq : g i = p.support.get ⟨i.val + 1, h1⟩ := dite_eq_left h1
      rw [hgi_eq]
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem p.support ⟨i.val + 1, h1⟩), ?_⟩
      have hadj : G.Adj (p.support.get i) (p.support.get ⟨i.val + 1, h1⟩) := by
        have h0 : p.support.get i = p.getVert i.val :=
          (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
        have h2 : p.support.get ⟨i.val + 1, h1⟩ = p.getVert (i.val + 1) :=
          (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
        rw [h0, h2]
        exact SimpleGraph.Walk.adj_getVert_succ p hi'.1
      exact hindep _ _ hadj hi'.2
    · intro i hi j hj hij
      have hi' : i.val < p.length ∧ I (p.support.get i) := (Finset.mem_filter.mp hi).2
      have hj' : j.val < p.length ∧ I (p.support.get j) := (Finset.mem_filter.mp hj).2
      have hi1 : i.val + 1 < p.support.length := by omega
      have hj1 : j.val + 1 < p.support.length := by omega
      have hgi : g i = p.support.get ⟨i.val + 1, hi1⟩ := dite_eq_left hi1
      have hgj : g j = p.support.get ⟨j.val + 1, hj1⟩ := dite_eq_left hj1
      rw [hgi, hgj] at hij
      have hidx : (⟨i.val + 1, hi1⟩ : Fin p.support.length) = ⟨j.val + 1, hj1⟩ :=
        (List.nodup_iff_injective_get.mp hnodup) hij
      have hval : i.val + 1 = j.val + 1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
  omega

/-- Helper: in any nonempty cyclic list `l` with `l[i0]` satisfying `P` and `l[i1]` not
satisfying `P`, there exists an index `idx` where `P (l[idx])` and `¬ P (l[(idx + 1) % len])`. -/
private theorem cyclic_list_exists_exit {α : Type*} (l : List α) (hpos : 0 < l.length)
    (P : α → Prop) [DecidablePred P]
    (i0 i1 : Fin l.length) (hi0 : P (l.get i0)) (hi1 : ¬ P (l.get i1)) :
    ∃ idx : Fin l.length,
      P (l.get idx) ∧ ¬ P (l.get ⟨(idx.val + 1) % l.length, Nat.mod_lt _ hpos⟩) := by
  let D := (i1.val + l.length - i0.val) % l.length
  have hD_mod : (i0.val + D) % l.length = i1.val := by
    have h1 : (i0.val + (i1.val + l.length - i0.val) % l.length) % l.length =
        (i0.val + (i1.val + l.length - i0.val)) % l.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i0.val + (i1.val + l.length - i0.val) = i1.val + l.length := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i1.isLt]
  have hD_not : ¬ P (l.get ⟨(i0.val + D) % l.length, Nat.mod_lt _ hpos⟩) := by
    have hget : l.get ⟨(i0.val + D) % l.length, Nat.mod_lt _ hpos⟩ = l.get i1 := by
      congr 1; exact Fin.ext hD_mod
    rw [hget]; exact hi1
  have hwalk : ∀ d : ℕ,
      ¬ P (l.get ⟨(i0.val + d) % l.length, Nat.mod_lt _ hpos⟩) →
      ∃ k < d,
        P (l.get ⟨(i0.val + k) % l.length, Nat.mod_lt _ hpos⟩) ∧
        ¬ P (l.get ⟨(i0.val + k + 1) % l.length, Nat.mod_lt _ hpos⟩) := by
    intro d
    induction d with
    | zero =>
      intro h0
      exfalso
      apply h0
      have hget : l.get ⟨(i0.val + 0) % l.length, Nat.mod_lt _ hpos⟩ = l.get i0 := by
        congr 1; exact Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt])
      rw [hget]; exact hi0
    | succ d ih =>
      intro hd1
      by_cases hd : P (l.get ⟨(i0.val + d) % l.length, Nat.mod_lt _ hpos⟩)
      · exact ⟨d, Nat.lt_succ_self d, hd, hd1⟩
      · obtain ⟨k, hk, h1, h2⟩ := ih hd
        exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
  obtain ⟨k, _, hk_in, hk_out⟩ := hwalk D hD_not
  let idx : Fin l.length := ⟨(i0.val + k) % l.length, Nat.mod_lt _ hpos⟩
  have hnxt_eq : (idx.val + 1) % l.length = (i0.val + k + 1) % l.length := by
    dsimp only [idx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  refine ⟨idx, hk_in, ?_⟩
  have hget : l.get ⟨(idx.val + 1) % l.length, Nat.mod_lt _ hpos⟩ =
      l.get ⟨(i0.val + k + 1) % l.length, Nat.mod_lt _ hpos⟩ := by
    congr 1; exact Fin.ext hnxt_eq
  rw [hget]; exact hk_out

/-- Theorem 5: Parametric Nikoghosyan extremal join family `H(lam, a) = K_lam ∨ (lam + 1) K_a`
for all `lam ≥ 2` and `a ≥ 1`. -/
theorem nikoghosyan_join_family_exact_extremality (lam a : ℕ)
    (hlam2 : 2 ≤ lam) (ha1 : 1 ≤ a) :
    let G := nikoghosyanJoinGraph lam a
    G.Connected ∧
    (∀ v : Fin (lam + (lam + 1) * a),
      (v.val < lam → G.degree v = lam + (lam + 1) * a - 1) ∧
      (lam ≤ v.val → G.degree v = lam + a - 1)) ∧
    G.minDegree = lam + a - 1 ∧
    (∀ (u : Fin (lam + (lam + 1) * a)) (c : G.Walk u u), c.IsCycle →
      c.length ≤ lam * (G.minDegree - lam + 2) ∧
      ∃ p : Fin (lam + 1), ∀ v ∈ c.support, ¬(lam ≤ v.val ∧ (v.val - lam) / a = p.val)) ∧
    (a = lam → Fintype.card (Fin (lam + (lam + 1) * a)) + 2 =
      (G.minDegree - lam + 2) * (lam + 1) + 1) := by
  intro G
  let N := lam + (lam + 1) * a
  have hN_pos : 0 < N := by dsimp only [N]; nlinarith
  have hlam_lt_N : lam < N := by dsimp only [N]; nlinarith
  have hnonempty : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    let h0 : Fin N := ⟨0, hN_pos⟩
    have hx0 : G.Reachable x h0 := by
      by_cases hx : x = h0
      · subst hx; exact SimpleGraph.Reachable.refl h0
      · exact SimpleGraph.Adj.reachable ⟨hx, Or.inr (Or.inl (by dsimp only [h0]; omega))⟩
    have h0y : G.Reachable h0 y := by
      by_cases hy : h0 = y
      · subst hy; exact SimpleGraph.Reachable.refl h0
      · exact SimpleGraph.Adj.reachable ⟨hy, Or.inl (by dsimp only [h0]; omega)⟩
    exact hx0.trans h0y
  have hhub_card_all : (Finset.univ.filter (fun w : Fin N => w.val < lam)).card = lam := by
    refine (Finset.card_bij (fun (w : Fin N) (hw : w ∈ Finset.univ.filter (fun w : Fin N => w.val < lam)) =>
        (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin lam)) ?_ ?_ ?_).trans (Finset.card_fin lam)
    · intro _ _; exact Finset.mem_univ _
    · intro x _ y _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
  have hpet_card_fn : ∀ p : Fin (lam + 1),
      (Finset.univ.filter (fun w : Fin N => lam ≤ w.val ∧ (w.val - lam) / a = p.val)).card = a := by
    intro p
    refine (Finset.card_bij (fun (w : Fin N) _ => (⟨(w.val - lam) % a, Nat.mod_lt _ (by omega)⟩ : Fin a))
        ?_ ?_ ?_).trans (Finset.card_fin a)
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hmod : (x.val - lam) % a = (y.val - lam) % a := Fin.mk.inj h
      have hq : (x.val - lam) / a = (y.val - lam) / a := hx'.2.trans hy'.2.symm
      have hx_eq : x.val - lam = a * ((x.val - lam) / a) + (x.val - lam) % a :=
        (Nat.div_add_mod (x.val - lam) a).symm
      have hy_eq : y.val - lam = a * ((y.val - lam) / a) + (y.val - lam) % a :=
        (Nat.div_add_mod (y.val - lam) a).symm
      rw [hq, hmod] at hx_eq
      exact Fin.ext (by omega)
    · intro r _
      have hidx : lam + p.val * a + r.val < N := by
        have h1 : (p.val + 1) * a ≤ (lam + 1) * a := Nat.mul_le_mul_right a (by omega)
        have h2 : p.val * a + a = (p.val + 1) * a := by ring
        dsimp only [N]; omega
      refine ⟨⟨lam + p.val * a + r.val, hidx⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        dsimp only
        have hsub : lam + p.val * a + r.val - lam = r.val + p.val * a := by omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt r.isLt, Nat.zero_add]
      · refine Fin.ext ?_
        dsimp only
        have hsub : lam + p.val * a + r.val - lam = r.val + p.val * a := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hdeg : ∀ v : Fin N,
      (v.val < lam → G.degree v = N - 1) ∧ (lam ≤ v.val → G.degree v = lam + a - 1) := by
    intro v
    constructor
    · intro hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne_eq : G.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        dsimp only [G, nikoghosyanJoinGraph]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hv⟩⟩
      rw [hne_eq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    · intro hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hp_lt : (v.val - lam) / a < lam + 1 := by
        have hlt : v.val - lam < (lam + 1) * a := by dsimp only [N] at *; omega
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      let p : Fin (lam + 1) := ⟨(v.val - lam) / a, hp_lt⟩
      let S_hub : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < lam)
      let S_pet : Finset (Fin N) :=
        Finset.univ.filter (fun w : Fin N => lam ≤ w.val ∧ (w.val - lam) / a = p.val)
      have hnb : G.neighborFinset v = S_hub ∪ (S_pet.erase v) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
          S_hub, S_pet, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [G, nikoghosyanJoinGraph, p]
        constructor
        · intro ⟨hne, h⟩
          rcases h with hv' | hw | hp'
          · omega
          · exact Or.inl hw
          · by_cases hw' : w.val < lam
            · exact Or.inl hw'
            · exact Or.inr ⟨hne.symm, by omega, hp'.symm⟩
        · intro h
          rcases h with hw | ⟨hne, _, hp'⟩
          · exact ⟨by intro heq; subst heq; omega, Or.inr (Or.inl hw)⟩
          · exact ⟨hne.symm, Or.inr (Or.inr hp'.symm)⟩
      have hdisj : Disjoint S_hub (S_pet.erase v) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2
        omega
      have hv_mem : v ∈ S_pet := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, rfl⟩
      rw [hnb, Finset.card_union_of_disjoint hdisj, hhub_card_all,
        Finset.card_erase_of_mem hv_mem, hpet_card_fn p]
      omega
  have hmin : G.minDegree = lam + a - 1 := by
    have hle : G.minDegree ≤ lam + a - 1 := by
      have h1 := G.minDegree_le_degree ⟨lam, hlam_lt_N⟩
      rw [(hdeg ⟨lam, hlam_lt_N⟩).2 (le_refl lam)] at h1
      exact h1
    have hge : lam + a - 1 ≤ G.minDegree := by
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv]
      by_cases hlt : v.val < lam
      · rw [(hdeg v).1 hlt]
        have : a ≤ (lam + 1) * a := Nat.le_mul_of_pos_left a (by omega)
        dsimp only [N]; omega
      · rw [(hdeg v).2 (by omega)]
    omega
  have hcyc : ∀ (u : Fin N) (c : G.Walk u u), c.IsCycle →
      c.length ≤ lam * (G.minDegree - lam + 2) ∧
      ∃ p : Fin (lam + 1), ∀ v ∈ c.support, ¬(lam ≤ v.val ∧ (v.val - lam) / a = p.val) := by
    intro u c hc
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hpos : 0 < c.support.tail.length := by have := hc.three_le_length; omega
    let visitedPetals : Finset (Fin (lam + 1)) :=
      Finset.univ.filter (fun p : Fin (lam + 1) =>
        ∃ v ∈ c.support.tail, lam ≤ v.val ∧ (v.val - lam) / a = p.val)
    have hpet_le_lam : visitedPetals.card ≤ lam := by
      by_cases hcard1 : visitedPetals.card ≤ 1
      · omega
      · have hexit : ∀ p ∈ visitedPetals, ∃ i : Fin c.support.tail.length,
            (lam ≤ (c.support.tail.get i).val ∧ ((c.support.tail.get i).val - lam) / a = p.val) ∧
            (c.support.tail.get ⟨(i.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩).val < lam := by
          intro p hp
          obtain ⟨vp, hvp_mem, hvp_ge, hvp_p⟩ := (Finset.mem_filter.mp hp).2
          obtain ⟨q, hq_mem, hqp⟩ : ∃ q ∈ visitedPetals, q ≠ p := by
            obtain ⟨a1, ha1, a2, ha2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < visitedPetals.card)
            by_cases h1 : a1 = p
            · exact ⟨a2, ha2, by rw [← h1]; exact hne.symm⟩
            · exact ⟨a1, ha1, h1⟩
          obtain ⟨vq, hvq_mem, _, hvq_q⟩ := (Finset.mem_filter.mp hq_mem).2
          obtain ⟨ip, hip⟩ := List.mem_iff_get.mp hvp_mem
          obtain ⟨iq, hiq⟩ := List.mem_iff_get.mp hvq_mem
          obtain ⟨idx, hidx_in, hidx_out⟩ := cyclic_list_exists_exit c.support.tail hpos
            (fun v : Fin N => lam ≤ v.val ∧ (v.val - lam) / a = p.val)
            ip iq (by rw [hip]; exact ⟨hvp_ge, hvp_p⟩)
            (by rw [hiq]; intro h; exact hqp (Fin.ext (hvq_q.symm.trans h.2)))
          set x := c.support.tail.get idx
          set y := c.support.tail.get ⟨(idx.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩
          have hadj : x ≠ y ∧ (x.val < lam ∨ y.val < lam ∨ (x.val - lam) / a = (y.val - lam) / a) :=
            isCycle_tail_adj c hc hpos idx
          have hnxt_hub : y.val < lam := by
            rcases hadj.2 with h1 | h2 | h3
            · omega
            · exact h2
            · by_contra hge
              exact hidx_out ⟨by omega, h3.symm.trans hidx_in.2⟩
          exact ⟨idx, hidx_in, hnxt_hub⟩
        classical
        let exitIdx : Fin (lam + 1) → Fin c.support.tail.length := fun p =>
          if hp : p ∈ visitedPetals then Classical.choose (hexit p hp) else ⟨0, hpos⟩
        let T : Finset (Fin c.support.tail.length) := visitedPetals.image exitIdx
        have hinj_exit : Set.InjOn exitIdx visitedPetals := by
          intro p1 hp1 p2 hp2 heq
          have h1 := Classical.choose_spec (hexit p1 hp1)
          have h2 := Classical.choose_spec (hexit p2 hp2)
          have he1 : exitIdx p1 = Classical.choose (hexit p1 hp1) := dite_eq_left hp1
          have he2 : exitIdx p2 = Classical.choose (hexit p2 hp2) := dite_eq_left hp2
          have hchoose : Classical.choose (hexit p1 hp1) = Classical.choose (hexit p2 hp2) :=
            he1.symm.trans (heq.trans he2)
          rw [hchoose] at h1
          exact Fin.ext (h1.1.2.symm.trans h2.1.2)
        have hT_card : T.card = visitedPetals.card := Finset.card_image_of_injOn hinj_exit
        have hT_hub : ∀ i ∈ T,
            (c.support.tail.get ⟨(i.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩).val < lam := by
          intro i hi
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
          have heq : exitIdx p = Classical.choose (hexit p hp) := dite_eq_left hp
          have hget_eq : c.support.tail.get ⟨((exitIdx p).val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩ =
              c.support.tail.get ⟨((Classical.choose (hexit p hp)).val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩ := by
            congr 1; exact Fin.ext (by rw [heq])
          rw [hget_eq]
          exact (Classical.choose_spec (hexit p hp)).2
        have hT_le := list_nodup_count_transitions_le c.support.tail hnodup hpos
          (fun v : Fin N => v.val < lam) T hT_hub
        have hhub_le : (c.support.tail.toFinset.filter (fun v : Fin N => v.val < lam)).card ≤ lam := by
          have hsub : c.support.tail.toFinset.filter (fun v : Fin N => v.val < lam) ⊆
              Finset.univ.filter (fun v : Fin N => v.val < lam) := by
            intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
          exact le_trans (Finset.card_le_card hsub) (le_of_eq hhub_card_all)
        omega
    have hmiss : ∃ p : Fin (lam + 1), p ∉ visitedPetals := by
      by_contra hall
      push Not at hall
      have heq : visitedPetals = Finset.univ := by ext p; simp [hall p]
      rw [heq, Finset.card_fin] at hpet_le_lam
      omega
    obtain ⟨p_miss, hp_miss⟩ := hmiss
    have hp_disj : ∀ v ∈ c.support, ¬(lam ≤ v.val ∧ (v.val - lam) / a = p_miss.val) := by
      intro v hv hpet
      apply hp_miss
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, (isCycle_mem_support_iff_tail c hc v).mp hv, hpet⟩
    let P_miss : Finset (Fin N) :=
      Finset.univ.filter (fun w : Fin N => lam ≤ w.val ∧ (w.val - lam) / a = p_miss.val)
    have hdisj_l_P : Disjoint c.support.tail.toFinset P_miss := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hp_disj v ((isCycle_mem_support_iff_tail c hc v).mpr (List.mem_toFinset.mp hv1))
        (Finset.mem_filter.mp hv2).2
    have hcard_union : (c.support.tail.toFinset ∪ P_miss).card ≤ N := by
      simpa using Finset.card_le_univ (c.support.tail.toFinset ∪ P_miss)
    rw [Finset.card_union_of_disjoint hdisj_l_P, List.toFinset_card_of_nodup hnodup,
      hlen, hpet_card_fn p_miss] at hcard_union
    have hbound : c.length ≤ lam * (G.minDegree - lam + 2) := by
      rw [hmin]
      have hsub : lam + a - 1 - lam + 2 = a + 1 := by omega
      rw [hsub]
      have hN_eq : lam + (lam + 1) * a = lam * (a + 1) + a := by ring
      dsimp only [N] at hcard_union
      omega
    exact ⟨hbound, p_miss, hp_disj⟩
  have hdef : a = lam → Fintype.card (Fin N) + 2 = (G.minDegree - lam + 2) * (lam + 1) + 1 := by
    intro heq
    rw [Fintype.card_fin, hmin]
    have hsub : lam + a - 1 - lam + 2 = lam + 1 := by omega
    rw [hsub]
    dsimp only [N]
    rw [heq]
    ring
  exact ⟨hconn, hdeg, hmin, hcyc, hdef⟩

/-- Theorem 6: `twoK4Graph` (`Fin 7`, two `K_4` sharing cut-vertex `0`) sharpness witness
for `2`-connectivity in Nikoghosyan Theorems 1 and 2. -/
theorem twoK4_connectivity_sharpness_witness :
    twoK4Graph.Connected ∧
    twoK4Graph.minDegree = 3 ∧
    ((Fintype.card (Fin 7) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ≤ (twoK4Graph.minDegree : ℝ) ∧
    ¬ (twoK4Graph.induce {v : Fin 7 | v ≠ 0}).Connected ∧
    (∃ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle ∧ c.length = 4) ∧
    (∀ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle → c.length ≤ 4) := by
  have hconn : twoK4Graph.Connected := by
    refine ⟨fun x y => ?_⟩
    have hx0 : twoK4Graph.Reachable x 0 := by
      by_cases hx : x = 0
      · subst hx; exact SimpleGraph.Reachable.refl 0
      · refine SimpleGraph.Adj.reachable ⟨hx, ?_⟩
        fin_cases x <;> decide
    have h0y : twoK4Graph.Reachable 0 y := by
      by_cases hy : 0 = y
      · subst hy; exact SimpleGraph.Reachable.refl 0
      · refine SimpleGraph.Adj.reachable ⟨hy, ?_⟩
        fin_cases y <;> decide
    exact hx0.trans h0y
  have hdeg_ge : ∀ v : Fin 7, 3 ≤ twoK4Graph.degree v := by
    intro v; fin_cases v <;> decide
  have hdeg1 : twoK4Graph.degree 1 = 3 := by decide
  have hmin : twoK4Graph.minDegree = 3 := by
    have hle : twoK4Graph.minDegree ≤ 3 := hdeg1 ▸ twoK4Graph.minDegree_le_degree 1
    obtain ⟨v, hv⟩ := twoK4Graph.exists_minimal_degree_vertex
    have hge : 3 ≤ twoK4Graph.minDegree := hv ▸ hdeg_ge v
    omega
  have hreal : ((Fintype.card (Fin 7) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ≤
      (twoK4Graph.minDegree : ℝ) := by
    rw [Fintype.card_fin, hmin]; norm_num
  have hcut : ¬ (twoK4Graph.induce {v : Fin 7 | v ≠ 0}).Connected := by
    intro hC
    obtain ⟨w⟩ := hC.preconnected ⟨1, by decide⟩ ⟨4, by decide⟩
    have hstay : ∀ {a b : {v : Fin 7 | v ≠ 0}},
        (twoK4Graph.induce {v : Fin 7 | v ≠ 0}).Walk a b → a.val.val ≤ 3 → b.val.val ≤ 3 := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        intro hx
        apply ih
        have hx0 : x.val ≠ 0 := x.property
        have hxy : twoK4Graph.Adj x.val y.val := hadj
        dsimp only [twoK4Graph] at hxy
        rcases hxy.2 with ⟨_, hyv⟩ | ⟨hx4, _⟩
        · exact hyv
        · rcases hx4 with h0 | h4
          · exact absurd (Fin.ext h0) hx0
          · omega
    have h4le3 : (4 : ℕ) ≤ 3 := hstay w (by decide)
    omega
  have hex4 : ∃ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle ∧ c.length = 4 := by
    let c : twoK4Graph.Walk (0 : Fin 7) 0 :=
      SimpleGraph.Walk.cons (by decide : twoK4Graph.Adj 0 1)
        (SimpleGraph.Walk.cons (by decide : twoK4Graph.Adj 1 2)
          (SimpleGraph.Walk.cons (by decide : twoK4Graph.Adj 2 3)
            (SimpleGraph.Walk.cons (by decide : twoK4Graph.Adj 3 0) SimpleGraph.Walk.nil)))
    refine ⟨0, c, ?_, rfl⟩
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by decide⟩, by decide, by decide⟩
  have hcyc : ∀ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle → c.length ≤ 4 := by
    intro u c hc
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    have hpos : 0 < c.support.tail.length := by have := hc.three_le_length; omega
    by_cases hA : ∃ v ∈ c.support.tail, 1 ≤ v.val ∧ v.val ≤ 3
    · by_cases hB : ∃ v ∈ c.support.tail, 4 ≤ v.val
      · obtain ⟨vA, hvA_mem, hvA1, hvA3⟩ := hA
        obtain ⟨vB, hvB_mem, hvB4⟩ := hB
        obtain ⟨iA, hiA⟩ := List.mem_iff_get.mp hvA_mem
        obtain ⟨iB, hiB⟩ := List.mem_iff_get.mp hvB_mem
        obtain ⟨idxA, hidxA_in, hidxA_out⟩ := cyclic_list_exists_exit c.support.tail hpos
          (fun v : Fin 7 => 1 ≤ v.val ∧ v.val ≤ 3) iA iB
          (by rw [hiA]; exact ⟨hvA1, hvA3⟩) (by rw [hiB]; omega)
        obtain ⟨idxB, hidxB_in, hidxB_out⟩ := cyclic_list_exists_exit c.support.tail hpos
          (fun v : Fin 7 => 4 ≤ v.val) iB iA
          (by rw [hiB]; exact hvB4) (by rw [hiA]; omega)
        have hidxA_z : c.support.tail.get ⟨(idxA.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩ = 0 := by
          set xA := c.support.tail.get idxA
          set yA := c.support.tail.get ⟨(idxA.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩
          have hadj : xA ≠ yA ∧ ((xA.val ≤ 3 ∧ yA.val ≤ 3) ∨
              ((xA.val = 0 ∨ 4 ≤ xA.val) ∧ (yA.val = 0 ∨ 4 ≤ yA.val))) :=
            isCycle_tail_adj c hc hpos idxA
          apply Fin.ext
          change yA.val = 0
          rcases hadj.2 with ⟨_, hy3⟩ | ⟨hx4, _⟩
          · omega
          · rcases hx4 with h0 | h4 <;> omega
        have hidxB_z : c.support.tail.get ⟨(idxB.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩ = 0 := by
          set xB := c.support.tail.get idxB
          set yB := c.support.tail.get ⟨(idxB.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩
          have hadj : xB ≠ yB ∧ ((xB.val ≤ 3 ∧ yB.val ≤ 3) ∨
              ((xB.val = 0 ∨ 4 ≤ xB.val) ∧ (yB.val = 0 ∨ 4 ≤ yB.val))) :=
            isCycle_tail_adj c hc hpos idxB
          apply Fin.ext
          change yB.val = 0
          rcases hadj.2 with ⟨hx3, _⟩ | ⟨_, hy4⟩
          · omega
          · rcases hy4 with h0 | h4 <;> omega
        have heq_nxt : (⟨(idxA.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩ : Fin c.support.tail.length) =
            ⟨(idxB.val + 1) % c.support.tail.length, Nat.mod_lt _ hpos⟩ :=
          (List.nodup_iff_injective_get.mp hnodup) (hidxA_z.trans hidxB_z.symm)
        have hmod : (idxA.val + 1) % c.support.tail.length = (idxB.val + 1) % c.support.tail.length :=
          congrArg Fin.val heq_nxt
        have hidx_eq : idxA = idxB := by
          ext
          by_cases h1 : idxA.val + 1 < c.support.tail.length <;>
            by_cases h2 : idxB.val + 1 < c.support.tail.length
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
          · have : idxB.val + 1 = c.support.tail.length := by omega
            rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at hmod; omega
          · have : idxA.val + 1 = c.support.tail.length := by omega
            rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
          · omega
        rw [hidx_eq] at hidxA_in
        omega
      · have hsub : c.support.tail.toFinset ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := by
          intro v hv
          have hmem := List.mem_toFinset.mp hv
          have hlt4 : v.val < 4 := by by_contra hge; exact hB ⟨v, hmem, by omega⟩
          fin_cases v <;> simp_all
        have hcard := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hnodup, hlen] at hcard
        exact le_trans hcard (by decide)
    · have hsub : c.support.tail.toFinset ⊆ ({0, 4, 5, 6} : Finset (Fin 7)) := by
        intro v hv
        have hmem := List.mem_toFinset.mp hv
        have hnotA : ¬ (1 ≤ v.val ∧ v.val ≤ 3) := fun h => hA ⟨v, hmem, h⟩
        fin_cases v <;> simp_all
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnodup, hlen] at hcard
      exact le_trans hcard (by decide)
  exact ⟨hconn, hmin, hreal, hcut, hex4, hcyc⟩

/-- Theorem 7: `pairThreeEdgesGraph` (`Fin 8`, `K_2 ∨ 3 K_2`) sharpness witness for the
degree bound of Nikoghosyan Theorem 1 (`λ = 2`, `δ = 3 < 10/3`). -/
theorem pairThreeEdges_degree_sharpness_witness :
    pairThreeEdgesGraph.Connected ∧
    (∀ x : Fin 8, (pairThreeEdgesGraph.induce {v : Fin 8 | v ≠ x}).Connected) ∧
    pairThreeEdgesGraph.minDegree = 3 ∧
    (pairThreeEdgesGraph.minDegree : ℝ) <
      ((Fintype.card (Fin 8) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ∧
    (∃ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle ∧ c.length = 6) ∧
    (∀ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle → c.length ≤ 6) := by
  have hbase := nikoghosyan_join_family_exact_extremality 2 2 (by decide) (by decide)
  obtain ⟨hconn, _, hmin, hcyc_all, _⟩ := hbase
  have h2conn : ∀ x : Fin 8, (pairThreeEdgesGraph.induce {v : Fin 8 | v ≠ x}).Connected := by
    intro x
    let hub : Fin 8 := if x = 0 then 1 else 0
    have hhub_ne : hub ≠ x := by
      simp only [hub]
      split_ifs with h
      · rw [h]; decide
      · exact Ne.symm h
    have hhub_lt2 : hub.val < 2 := by
      simp only [hub]; split_ifs <;> decide
    have : Nonempty {v : Fin 8 | v ≠ x} := ⟨⟨hub, hhub_ne⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (pairThreeEdgesGraph.induce {v : Fin 8 | v ≠ x}).Reachable a ⟨hub, hhub_ne⟩ := by
      by_cases h : a = ⟨hub, hhub_ne⟩
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨fun heq => h (Subtype.ext heq), Or.inr (Or.inl hhub_lt2)⟩
    have hb : (pairThreeEdgesGraph.induce {v : Fin 8 | v ≠ x}).Reachable ⟨hub, hhub_ne⟩ b := by
      by_cases h : ⟨hub, hhub_ne⟩ = b
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨fun heq => h (Subtype.ext heq), Or.inl hhub_lt2⟩
    exact ha.trans hb
  have hreal : (pairThreeEdgesGraph.minDegree : ℝ) <
      ((Fintype.card (Fin 8) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 := by
    rw [Fintype.card_fin]; change (3 : ℝ) < _; norm_num
  have hex6 : ∃ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle ∧ c.length = 6 := by
    let c : pairThreeEdgesGraph.Walk (0 : Fin 8) 0 :=
      SimpleGraph.Walk.cons (by decide : pairThreeEdgesGraph.Adj 0 2)
        (SimpleGraph.Walk.cons (by decide : pairThreeEdgesGraph.Adj 2 3)
          (SimpleGraph.Walk.cons (by decide : pairThreeEdgesGraph.Adj 3 1)
            (SimpleGraph.Walk.cons (by decide : pairThreeEdgesGraph.Adj 1 4)
              (SimpleGraph.Walk.cons (by decide : pairThreeEdgesGraph.Adj 4 5)
                (SimpleGraph.Walk.cons (by decide : pairThreeEdgesGraph.Adj 5 0) SimpleGraph.Walk.nil)))))
    refine ⟨0, c, ?_, rfl⟩
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by decide⟩, by decide, by decide⟩
  have hcyc : ∀ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle → c.length ≤ 6 := by
    intro u c hc
    have h1 := (hcyc_all u c hc).1
    rw [hmin] at h1
    exact h1
  exact ⟨hconn, h2conn, hmin, hreal, hex6, hcyc⟩

/-- Theorem 8: Parametric Li & Ning (2021) Theorem 1.1 sharpness family
`liNingJoinGraph m = K_m ∨ (m + 2) K_1` on `Fin (2 * m + 2)` for every `m ≥ 2`. -/
theorem li_ning_woodall_bipartite_sharpness_family (m : ℕ) (hm2 : 2 ≤ m) :
    let G := liNingJoinGraph m
    G.Connected ∧
    (∀ z : Fin (2 * m + 2), (G.induce {v : Fin (2 * m + 2) | v ≠ z}).Connected) ∧
    (∀ v : Fin (2 * m + 2),
      (v.val < m → G.degree v = 2 * m + 1) ∧
      (m ≤ v.val → G.degree v = m)) ∧
    (∀ x y : Fin (2 * m + 2), x ≠ y → m ≤ x.val → m ≤ y.val →
      (Finset.univ.filter fun z : Fin (2 * m + 2) =>
        z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z).card = m ∧
      2 * m + 2 = Fintype.card (Fin (2 * m + 2)) ∧
      ∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m) := by
  intro G
  have h2conn : ∀ z : Fin (2 * m + 2), (G.induce {v : Fin (2 * m + 2) | v ≠ z}).Connected := by
    intro z
    let hub : Fin (2 * m + 2) := if z.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hhub_ne : hub ≠ z := by
      simp only [hub]
      split_ifs with hz0
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hhub_lt : hub.val < m := by
      simp only [hub]; split_ifs <;> dsimp only <;> omega
    have : Nonempty {v : Fin (2 * m + 2) | v ≠ z} := ⟨⟨hub, hhub_ne⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (G.induce {v : Fin (2 * m + 2) | v ≠ z}).Reachable a ⟨hub, hhub_ne⟩ := by
      by_cases h : a = ⟨hub, hhub_ne⟩
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨fun heq => h (Subtype.ext heq), Or.inr hhub_lt⟩
    have hb : (G.induce {v : Fin (2 * m + 2) | v ≠ z}).Reachable ⟨hub, hhub_ne⟩ b := by
      by_cases h : ⟨hub, hhub_ne⟩ = b
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨fun heq => h (Subtype.ext heq), Or.inl hhub_lt⟩
    exact ha.trans hb
  have hnonempty : Nonempty (Fin (2 * m + 2)) := ⟨⟨0, by omega⟩⟩
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    let h0 : Fin (2 * m + 2) := ⟨0, by omega⟩
    have hx : G.Reachable x h0 := by
      by_cases h : x = h0
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨h, Or.inr (by dsimp only [h0]; omega)⟩
    have hy : G.Reachable h0 y := by
      by_cases h : h0 = y
      · subst h; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨h, Or.inl (by dsimp only [h0]; omega)⟩
    exact hx.trans hy
  have hcard_m : (Finset.univ.filter (fun z : Fin (2 * m + 2) => z.val < m)).card = m := by
    refine (Finset.card_bij (fun (w : Fin (2 * m + 2))
        (hw : w ∈ Finset.univ.filter (fun z : Fin (2 * m + 2) => z.val < m)) =>
        (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin m)) ?_ ?_ ?_).trans (Finset.card_fin m)
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro j _
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
  have hdeg : ∀ v : Fin (2 * m + 2),
      (v.val < m → G.degree v = 2 * m + 1) ∧ (m ≤ v.val → G.degree v = m) := by
    intro v
    constructor
    · intro hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : G.neighborFinset v = Finset.univ.erase v := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        dsimp only [G, liNingJoinGraph]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hv⟩⟩
      rw [hne, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      omega
    · intro hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hne : G.neighborFinset v = Finset.univ.filter (fun w : Fin (2 * m + 2) => w.val < m) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [G, liNingJoinGraph]
        constructor
        · intro ⟨_, h⟩
          rcases h with h1 | h2
          · omega
          · exact h2
        · intro hw
          exact ⟨by intro heq; subst heq; omega, Or.inr hw⟩
      rw [hne, hcard_m]
  have hsharp : ∀ x y : Fin (2 * m + 2), x ≠ y → m ≤ x.val → m ≤ y.val →
      (Finset.univ.filter fun z : Fin (2 * m + 2) =>
        z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z).card = m ∧
      2 * m + 2 = Fintype.card (Fin (2 * m + 2)) ∧
      ∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m := by
    intro x y _ hx hy
    have hfilter_eq : (Finset.univ.filter fun z : Fin (2 * m + 2) =>
        z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z) =
        Finset.univ.filter (fun z : Fin (2 * m + 2) => z.val < m) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨_, _, hdz⟩
        by_contra hge
        have hd := (hdeg z).2 (by omega)
        omega
      · intro hz
        refine ⟨by intro h; subst h; omega, by intro h; subst h; omega, ?_⟩
        rw [(hdeg z).1 hz]
    refine ⟨by rw [hfilter_eq, hcard_m], by rw [Fintype.card_fin], ?_⟩
    intro p hp
    have hindep : ∀ a b : Fin (2 * m + 2), G.Adj a b → m ≤ a.val → ¬ (m ≤ b.val) := by
      intro a b hab ha hb
      dsimp only [G, liNingJoinGraph] at hab
      rcases hab.2 with h1 | h2 <;> omega
    have hle := isPath_indep_count_le_hub_add_one p hp (fun v : Fin (2 * m + 2) => m ≤ v.val) hindep
    have hhub_le : (p.support.toFinset.filter (fun v : Fin (2 * m + 2) => ¬ m ≤ v.val)).card ≤ m := by
      have hsub : p.support.toFinset.filter (fun v : Fin (2 * m + 2) => ¬ m ≤ v.val) ⊆
          Finset.univ.filter (fun z : Fin (2 * m + 2) => z.val < m) := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_m)
    have hsplit : (p.support.toFinset.filter (fun v : Fin (2 * m + 2) => m ≤ v.val)).card +
        (p.support.toFinset.filter (fun v : Fin (2 * m + 2) => ¬ m ≤ v.val)).card =
        p.support.toFinset.card := Finset.card_filter_add_card_filter_not _
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at hsplit
    omega
  exact ⟨hconn, h2conn, hdeg, hsharp⟩

end MorpheusCD19
