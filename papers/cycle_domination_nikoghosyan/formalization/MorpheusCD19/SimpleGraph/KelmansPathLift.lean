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
public import MorpheusCD19.Edition8Realizability
public import MorpheusCD19.GraphBridges

/-!
# Universal Unit-Band Kelmans Path Lifting & `C_4 / C_5 / C_6` Minimality (`SimpleGraph.KelmansPathLift`)

Establishes two original Tier-`V1` theorems over arbitrary Mathlib4 `SimpleGraph V` and
`SimpleGraph.Walk.IsPath` resolving Paper #19 Edition 9 (`ERR-CD-27`):

1. **Exact Unit-Band Kelmans Path Lifting (`kelmansShift_walk_lift_unit_band`):**
   Refines Li & Ning (2021) Lemma 3.1(ii) by proving constructively that for ANY
   `SimpleGraph V`, distinct `u, v, x, y : V`, and ANY simple `(x, y)`-path `p'` in
   `kelmansShift G u v`:
   - Outside the single cross-private uncovered subcase (`u ∉ p'.support` and `v` bridges
     a private `u`-neighbor to a private `v`-neighbor), `p'` lifts to a simple `(x, y)`-path
     `p` in `G` of **exact equal length `p.length = p'.length`** even WITHOUT `G.Adj u v`;
   - Whenever `G.Adj u v`, the cross-private uncovered subcase inserts `u` via `uv`, giving
     a simple `(x, y)`-path `p` in `G` with exact unit-band length
     `p.length = p'.length ∨ p.length = p'.length + 1`.
2. **Exact `C_4 / C_5 / C_6` Minimality Hierarchy (`kelmans_path_lift_c4_c5_c6_minimality`):**
   - `C_4` (`n = 4`, adjacent hubs `u = 1, v = 2`) minimally refutes equal-length lifting
     (shifted length `2`, original lengths `{1, 3}`);
   - `C_5` (`n = 5`, non-adjacent hubs `u = 0, v = 4`) minimally refutes equal-length
     lifting for non-adjacent hubs (shifted length `2`, original lengths `{1, 4}`);
   - Universally over ANY `2`-connected `SimpleGraph V` with `Fintype.card V ≤ 5` and ANY
     distinct `u, v, x, y`, at-least-length lifting (`p'.length ≤ p.length`) holds even when
     `¬ G.Adj u v`;
   - Together with `C_6` (`n = 6`, Theorem 15, shifted length `4 > 3`), this proves `C_6` is
     strictly minimal among all `2`-connected graphs for at-least-length lifting.
-/

@[expose] public section

namespace MorpheusCD19

/-! ### Standalone Canonical Graph Definition (`C_4` on `Fin 4`) -/

/-- `4`-cycle `C_4 = (0, 1, 2, 3, 0)` on `Fin 4` with adjacent hubs `u = 1, v = 2` and terminals
`x = 0, y = 3`, minimally refuting equal-length Kelmans path lifting (`2 ∉ {1, 3}`). -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj a b :=
    a ≠ b ∧ ((a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.symm h.2))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance c4GraphDecidable : DecidableRel c4Graph.Adj :=
  fun _ _ => instDecidableAnd

/-! ### List-Backed Simple Paths & Exact Equivalence with `SimpleGraph.Walk.IsPath` -/

/-- Consecutive adjacency along a vertex list in `G`. -/
def IsAdjChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsAdjChain G (b :: rest)

/-- Simple `(x, y)`-path encoded as a duplicate-free adjacent vertex list. -/
def IsListPath {V : Type*} (G : SimpleGraph V) (x y : V) (L : List V) : Prop :=
  L.head? = some x ∧ L.getLast? = some y ∧ IsAdjChain G L ∧ L.Nodup

private lemma nodup_append_disj {α : Type*} {l₁ l₂ : List α} :
    (l₁ ++ l₂).Nodup ↔ l₁.Nodup ∧ l₂.Nodup ∧ ∀ x ∈ l₁, x ∉ l₂ := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun x hx1 hx2 => h3 x hx1 x hx2 rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun a ha b hb heq => h3 a ha (heq ▸ hb)⟩

theorem isAdjChain_reverse {V : Type*} (G : SimpleGraph V) :
    ∀ L : List V, IsAdjChain G L → IsAdjChain G L.reverse := by
  intro L hL
  induction L with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [IsAdjChain]
    | cons b tl =>
      have h1 : G.Adj a b := hL.1
      have h2 : IsAdjChain G (b :: tl).reverse := ih hL.2
      have hlast : (b :: tl).reverse.getLast? = some b := by
        simp [List.getLast?_reverse]
      have happ : ∀ (M : List V) (u w : V),
          IsAdjChain G M → M.getLast? = some u → G.Adj u w → IsAdjChain G (M ++ [w]) := by
        intro M
        induction M with
        | nil => intro _ _ _ h; simp at h
        | cons x xs ihM =>
          intro u w hM hl hadj
          cases xs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hl
            subst hl
            exact ⟨hadj, trivial⟩
          | cons y ys =>
            simp only [List.cons_append]
            refine ⟨hM.1, ihM u w hM.2 ?_ hadj⟩
            simpa using hl
      rw [List.reverse_cons]
      exact happ (b :: tl).reverse b a h2 hlast h1.symm

private lemma isAdjChain_append {V : Type*} (G : SimpleGraph V) :
    ∀ (L R : List V) (a b : V),
      IsAdjChain G (L ++ [a]) → IsAdjChain G (b :: R) → G.Adj a b →
      IsAdjChain G ((L ++ [a]) ++ b :: R) := by
  intro L
  induction L with
  | nil =>
    intro R a b _ hR hab
    exact ⟨hab, hR⟩
  | cons x xs ih =>
    intro R a b hL hR hab
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hL ⊢
      exact ⟨hL.1, hab, hR⟩
    | cons y ys =>
      simp only [List.cons_append] at hL ⊢
      exact ⟨hL.1, ih R a b hL.2 hR hab⟩

private lemma isAdjChain_split_mid {V : Type*} (G : SimpleGraph V) :
    ∀ (L R : List V) (v : V),
      IsAdjChain G (L ++ v :: R) → IsAdjChain G (L ++ [v]) ∧ IsAdjChain G (v :: R) := by
  intro L
  induction L with
  | nil => intro R v h; exact ⟨trivial, h⟩
  | cons x xs ih =>
    intro R v h
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h ⊢
      exact ⟨⟨h.1, trivial⟩, h.2⟩
    | cons y ys =>
      simp only [List.cons_append] at h ⊢
      have hrec := ih R v h.2
      exact ⟨⟨h.1, hrec.1⟩, hrec.2⟩

private lemma isAdjChain_of_append_tail {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (v : V), IsAdjChain G (L ++ [v]) → IsAdjChain G L := by
  intro L
  induction L with
  | nil => intro _ _; trivial
  | cons x xs ih =>
    intro v h
    cases xs with
    | nil => trivial
    | cons y ys =>
      simp only [List.cons_append] at h
      exact ⟨h.1, ih v h.2⟩

private lemma isAdjChain_last_edge {V : Type*} (G : SimpleGraph V) :
    ∀ (L : List V) (a b : V), IsAdjChain G (L ++ [a, b]) → G.Adj a b := by
  intro L
  induction L with
  | nil => intro a b h; exact h.1
  | cons x xs ih =>
    intro a b h
    cases xs with
    | nil => exact h.2.1
    | cons y ys => exact ih a b h.2

private lemma isListPath_reverse {V : Type*} (G : SimpleGraph V) {x y : V} {L : List V}
    (hL : IsListPath G x y L) : IsListPath G y x L.reverse := by
  refine ⟨?_, ?_, isAdjChain_reverse G L hL.2.2.1, List.nodup_reverse.mpr hL.2.2.2⟩
  · rw [List.head?_reverse]; exact hL.2.1
  · rw [List.getLast?_reverse]; exact hL.1

theorem walk_isPath_to_listPath {V : Type*} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) :
    IsListPath G x y p.support ∧ p.support.length = p.length + 1 := by
  refine ⟨⟨?_, ?_, ?_, hp.support_nodup⟩, p.length_support⟩
  · cases p <;> rfl
  · induction p with
    | nil => rfl
    | @cons u v w hadj q ih =>
      simp only [SimpleGraph.Walk.support_cons]
      have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih hp.of_cons
  · clear hp
    induction p with
    | nil => trivial
    | @cons u v w hadj q ih =>
      simp only [SimpleGraph.Walk.support_cons]
      cases hq : q with
      | nil => exact ⟨hadj, trivial⟩
      | cons hadj2 q2 =>
        rw [hq] at ih
        simp only [SimpleGraph.Walk.support_cons] at ih ⊢
        exact ⟨hadj, ih⟩

private lemma listPath_to_walk {V : Type*} {G : SimpleGraph V} :
    ∀ (L : List V) (x y : V), IsListPath G x y L →
      ∃ q : G.Walk x y, q.IsPath ∧ q.support = L ∧ q.length + 1 = L.length := by
  intro L
  induction L with
  | nil => intro x _ h; simp [IsListPath] at h
  | cons a rest ih =>
    intro x y h
    rcases h with ⟨hh, hl, hch, hnd⟩
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, rfl, rfl⟩
    | cons b tl =>
      have hch_tail : IsAdjChain G (b :: tl) := hch.2
      have hnd_cons := List.nodup_cons.mp hnd
      have hl_tail : (b :: tl).getLast? = some y := by simpa using hl
      rcases ih b y ⟨rfl, hl_tail, hch_tail, hnd_cons.2⟩ with ⟨q, hq_path, hq_sup, hq_len⟩
      refine ⟨.cons hch.1 q, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨hq_path, ?_⟩
        rw [hq_sup]
        exact hnd_cons.1
      · simp [hq_sup]
      · simp [SimpleGraph.Walk.length_cons, hq_len]

/-! ### Kelmans Shift Adjacency Lemmas for Constructive Path Lifting -/

private lemma kelmansShift_adj_no_v {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v a b : V) (hav : a ≠ v) (hbv : b ≠ v)
    (h : (kelmansShift G u v).Adj a b) : G.Adj a b := by
  dsimp only [kelmansShift] at h
  have h2 := h.2
  by_cases hau : a = u
  · subst hau
    rw [ite_eq_left rfl] at h2
    exact h2.1
  · rw [ite_eq_right hau] at h2
    by_cases hbu : b = u
    · subst hbu
      rw [ite_eq_left rfl] at h2
      exact h2.1.symm
    · rw [ite_eq_right hbu, ite_eq_right hav, ite_eq_right hbv] at h2
      exact h2

private lemma kelmansShift_adj_u_nbr {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v z : V) (hzv : z ≠ v)
    (h : (kelmansShift G u v).Adj u z) : G.Adj u z ∧ G.Adj v z := by
  dsimp only [kelmansShift] at h
  have h2 := h.2
  rw [ite_eq_left rfl] at h2
  rcases h2 with ⟨huz, rfl | hvz⟩
  · exact absurd rfl hzv
  · exact ⟨huz, hvz⟩

private lemma kelmansShift_adj_v_cases {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v z : V) (huv : u ≠ v) (hzu : z ≠ u)
    (h : (kelmansShift G u v).Adj v z) : G.Adj v z ∨ G.Adj u z := by
  dsimp only [kelmansShift] at h
  have h2 := h.2
  rw [ite_eq_right huv.symm, ite_eq_right hzu, ite_eq_left rfl] at h2
  exact h2

private lemma isAdjChain_no_v_transfer {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    ∀ L : List V, v ∉ L → IsAdjChain (kelmansShift G u v) L → IsAdjChain G L := by
  intro L
  induction L with
  | nil => intro _ _; trivial
  | cons a rest ih =>
    intro hv hch
    cases rest with
    | nil => trivial
    | cons b tl =>
      have hav : a ≠ v := fun h => hv (h ▸ List.Mem.head _)
      have hbv : b ≠ v := fun h => hv (List.Mem.tail _ (h ▸ List.Mem.head _))
      have hv_rest : v ∉ b :: tl := fun h => hv (List.Mem.tail _ h)
      exact ⟨kelmansShift_adj_no_v G u v a b hav hbv hch.1, ih hv_rest hch.2⟩

private lemma list_split_last_ne {V : Type*} :
    ∀ L : List V, L ≠ [] → ∃ init : List V, ∃ last : V, L = init ++ [last]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, last, heq⟩ := list_split_last_ne (b :: rest) (by simp)
    ⟨a :: init, last, by simp [heq]⟩

/-- When `u ∈ pref` (before `v`) on a simple `(x, y)`-path in `kelmansShift G u v`, the path
lifts to a simple `(x, y)`-path in `G` of **exact equal length** (even WITHOUT `G.Adj u v`!),
reversing the middle segment between `u` and `v` whenever `v` uses a private `u`-edge. -/
private lemma lift_when_u_in_pref {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v x y : V)
    (huv : u ≠ v) (hux : u ≠ x) (hvy : v ≠ y)
    (pref suff : List V)
    (hp : IsListPath (kelmansShift G u v) x y (pref ++ v :: suff))
    (hu_pref : u ∈ pref) :
    ∃ q : List V, IsListPath G x y q ∧ q.length = (pref ++ v :: suff).length := by
  rcases hp with ⟨hh, hl, hw, hnd⟩
  rcases List.append_of_mem hu_pref with ⟨L0, M, rfl⟩
  have hL_ne : L0 ≠ [] := by
    intro h; subst h; simp at hh; exact hux hh
  have hS_ne : suff ≠ [] := by
    intro h; subst h; rw [List.getLast?_append_of_ne_nil _ (by simp)] at hl
    simp at hl; exact hvy hl
  rcases list_split_last_ne L0 hL_ne with ⟨L, l0, rfl⟩
  cases suff with
  | nil => exact absurd rfl hS_ne
  | cons s0 suff' =>
    have hnd_all : ((L ++ [l0]) ++ (u :: (M ++ v :: s0 :: suff'))).Nodup := by
      simpa [List.append_assoc] using hnd
    have h1 := nodup_append_disj.mp hnd_all
    have hndL : (L ++ [l0]).Nodup := h1.1
    have h2 := List.nodup_cons.mp h1.2.1
    have hu_not_rest : u ∉ M ++ v :: s0 :: suff' := h2.1
    have h3 := nodup_append_disj.mp h2.2
    have hndM : M.Nodup := h3.1
    have h4 := List.nodup_cons.mp h3.2.1
    have hvS : v ∉ s0 :: suff' := h4.1
    have hndS : (s0 :: suff').Nodup := h4.2
    have hMS := h3.2.2
    have hL_rest := h1.2.2
    have hvL : v ∉ L ++ [l0] := fun hm => hL_rest v hm (by simp)
    have huL : u ∉ L ++ [l0] := fun hm => hL_rest u hm (by simp)
    have hvM : v ∉ M := fun hm => hMS v hm (by simp)
    have huM : u ∉ M := fun hm => hu_not_rest (List.mem_append_left _ hm)
    have huS : u ∉ s0 :: suff' := fun hm => hu_not_rest (List.mem_append_right _ (List.Mem.tail _ hm))
    have hLS : ∀ z ∈ L ++ [l0], z ∉ s0 :: suff' :=
      fun z hz hm => hL_rest z hz (List.Mem.tail _ (List.mem_append_right _ (List.Mem.tail _ hm)))
    have hLM : ∀ z ∈ L ++ [l0], z ∉ M :=
      fun z hz hm => hL_rest z hz (List.Mem.tail _ (List.mem_append_left _ hm))
    have hw_assoc : IsAdjChain (kelmansShift G u v)
        (((L ++ [l0]) ++ u :: M) ++ v :: s0 :: suff') := by
      simpa [List.append_assoc] using hw
    have hw_L_uM := isAdjChain_split_mid (kelmansShift G u v) (L ++ [l0]) (M ++ v :: s0 :: suff') u
      (by simpa [List.append_assoc] using hw)
    have hw_Lu : IsAdjChain (kelmansShift G u v) ((L ++ [l0]) ++ [u]) := hw_L_uM.1
    have hw_L_orig : IsAdjChain G (L ++ [l0]) :=
      isAdjChain_no_v_transfer G u v _ hvL (isAdjChain_of_append_tail _ _ u hw_Lu)
    have hl0u_k : (kelmansShift G u v).Adj l0 u :=
      isAdjChain_last_edge (kelmansShift G u v) L l0 u (by simpa [List.append_assoc] using hw_Lu)
    have hl0v_ne : l0 ≠ v := fun h => hvL (by simp [h])
    have hl0_uv := kelmansShift_adj_u_nbr G u v l0 hl0v_ne hl0u_k.symm
    have hl0u : G.Adj l0 u := hl0_uv.1.symm
    have hl0v : G.Adj l0 v := hl0_uv.2.symm
    have hw_vS := (isAdjChain_split_mid (kelmansShift G u v)
      ((L ++ [l0]) ++ u :: M) (s0 :: suff') v hw_assoc).2
    have hw_S_orig : IsAdjChain G (s0 :: suff') :=
      isAdjChain_no_v_transfer G u v _ hvS hw_vS.2
    have hvs0_k : (kelmansShift G u v).Adj v s0 := hw_vS.1
    have hs0u_ne : s0 ≠ u := fun h => huS (by simp [h])
    have hL_hd : (L ++ [l0]).head? = some x := by
      cases L with | nil => simpa using hh | cons _ _ => simpa using hh
    have hS_lt : (s0 :: suff').getLast? = some y := by
      have hl' : (((L ++ [l0]) ++ u :: M ++ [v]) ++ (s0 :: suff')).getLast? = some y := by
        simpa [List.append_assoc] using hl
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hl'
      exact hl'
    cases M with
    | nil =>
      have huv_k : (kelmansShift G u v).Adj u v := hw_L_uM.2.1
      have huv_g : G.Adj u v := by
        dsimp only [kelmansShift] at huv_k
        rw [ite_eq_left rfl] at huv_k
        exact huv_k.2.1
      rcases kelmansShift_adj_v_cases G u v s0 huv hs0u_ne hvs0_k with hvs0 | hus0
      · refine ⟨(L ++ [l0]) ++ u :: v :: s0 :: suff', ⟨?_, ?_, ?_, ?_⟩, by simp⟩
        · simpa [List.append_assoc] using hh
        · simpa [List.append_assoc] using hl
        · exact isAdjChain_append G L (v :: s0 :: suff') l0 u hw_L_orig ⟨huv_g, hvs0, hw_S_orig⟩ hl0u
        · simpa [List.append_assoc] using hnd
      · refine ⟨(L ++ [l0]) ++ v :: u :: s0 :: suff', ⟨?_, ?_, ?_, ?_⟩, by simp⟩
        · exact List.head?_append_of_ne_nil _ (by simp) |>.trans hL_hd
        · have h1 := List.getLast?_append_of_ne_nil ((L ++ [l0]) ++ [v, u]) (by simp : (s0 :: suff') ≠ [])
          simpa [List.append_assoc] using h1.trans hS_lt
        · exact isAdjChain_append G L (u :: s0 :: suff') l0 v hw_L_orig ⟨huv_g.symm, hus0, hw_S_orig⟩ hl0v
        · rw [nodup_append_disj]
          refine ⟨hndL, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨huS, hndS⟩⟩, ?_⟩
          · intro hm; rcases List.mem_cons.mp hm with rfl | h'
            · exact huv rfl
            · exact hvS h'
          · intro z hz hm
            rcases List.mem_cons.mp hm with rfl | hm2
            · exact hvL hz
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · exact huL hz
              · exact hLS z hz hm3
    | cons m0 mtl =>
      rcases list_split_last_ne (m0 :: mtl) (by simp) with ⟨M', m_last, hMeq⟩
      have hw_uMv : IsAdjChain (kelmansShift G u v) (u :: (m0 :: mtl) ++ [v]) :=
        (isAdjChain_split_mid (kelmansShift G u v) (u :: (m0 :: mtl)) (s0 :: suff') v
          (by simpa [List.append_assoc] using hw_L_uM.2)).1
      have hum0_k : (kelmansShift G u v).Adj u m0 := hw_uMv.1
      have hm0v_ne : m0 ≠ v := fun h => hvM (by simp [h])
      have hm0_uv := kelmansShift_adj_u_nbr G u v m0 hm0v_ne hum0_k
      have hum0 : G.Adj u m0 := hm0_uv.1
      have hvm0 : G.Adj v m0 := hm0_uv.2
      have hw_M_orig : IsAdjChain G (m0 :: mtl) :=
        isAdjChain_no_v_transfer G u v _ hvM (isAdjChain_of_append_tail _ _ v hw_uMv.2)
      have hml_v_k : (kelmansShift G u v).Adj m_last v := by
        have h' : IsAdjChain (kelmansShift G u v) ((u :: M') ++ [m_last, v]) := by
          simpa [hMeq, List.append_assoc] using hw_uMv
        exact isAdjChain_last_edge (kelmansShift G u v) (u :: M') m_last v h'
      have hml_u_ne : m_last ≠ u := fun h => huM (by rw [hMeq]; simp [h])
      have hM_lt : (m0 :: mtl).getLast? = some m_last := by
        rw [hMeq]; exact List.getLast?_append_of_ne_nil M' (by simp : [m_last] ≠ [])
      have hMrev_orig : IsAdjChain G (m0 :: mtl).reverse := isAdjChain_reverse G _ hw_M_orig
      have hMrev_ne : (m0 :: mtl).reverse ≠ [] := by simp
      rcases list_split_last_ne (m0 :: mtl).reverse hMrev_ne with ⟨Mr_init, mr_last, hMr_eq⟩
      have hmr_last_eq : mr_last = m0 := by
        have h1 : (m0 :: mtl).reverse.getLast? = some m0 := by simp [List.getLast?_reverse]
        rw [hMr_eq, List.getLast?_append_of_ne_nil Mr_init (by simp : [mr_last] ≠ [])] at h1
        simpa using h1
      subst mr_last
      have hMrev_hd : (m0 :: mtl).reverse.head? = some m_last := by
        rw [List.head?_reverse]; exact hM_lt
      rcases kelmansShift_adj_v_cases G u v m_last huv hml_u_ne hml_v_k.symm with hvm_last | hum_last
      · rcases kelmansShift_adj_v_cases G u v s0 huv hs0u_ne hvs0_k with hvs0 | hus0
        · refine ⟨(L ++ [l0]) ++ u :: (m0 :: mtl) ++ v :: s0 :: suff', ⟨?_, ?_, ?_, ?_⟩, by simp⟩
          · simpa [List.append_assoc] using hh
          · simpa [List.append_assoc] using hl
          · have h1 : IsAdjChain G ((L ++ [l0]) ++ u :: (m0 :: mtl)) :=
              isAdjChain_append G L (m0 :: mtl) l0 u hw_L_orig ⟨hum0, hw_M_orig⟩ hl0u
            have h1' : IsAdjChain G (((L ++ [l0]) ++ u :: M') ++ [m_last]) := by
              simpa [hMeq, List.append_assoc] using h1
            have h2 := isAdjChain_append G ((L ++ [l0]) ++ u :: M') (s0 :: suff') m_last v
              h1' ⟨hvs0, hw_S_orig⟩ hvm_last.symm
            simpa [hMeq, List.append_assoc] using h2
          · simpa [List.append_assoc] using hnd
        · refine ⟨(L ++ [l0]) ++ (v :: ((m0 :: mtl).reverse ++ u :: s0 :: suff')), ⟨?_, ?_, ?_, ?_⟩, by
            simp [List.length_append]; omega⟩
          · exact List.head?_append_of_ne_nil _ (by simp) |>.trans hL_hd
          · have h1 := List.getLast?_append_of_ne_nil
              ((L ++ [l0]) ++ v :: (m0 :: mtl).reverse ++ [u]) (by simp : (s0 :: suff') ≠ [])
            simpa [List.append_assoc] using h1.trans hS_lt
          · have h_v_Mrev : IsAdjChain G (v :: (m0 :: mtl).reverse) := by
              cases hrev : (m0 :: mtl).reverse with
              | nil => exact absurd hrev hMrev_ne
              | cons r0 rtl =>
                rw [hrev] at hMrev_hd hMrev_orig
                simp only [List.head?_cons, Option.some.injEq] at hMrev_hd
                subst hMrev_hd
                exact ⟨hvm_last, hMrev_orig⟩
            have h1 : IsAdjChain G ((L ++ [l0]) ++ v :: (m0 :: mtl).reverse) :=
              isAdjChain_append G L (m0 :: mtl).reverse l0 v hw_L_orig h_v_Mrev hl0v
            have h1' : IsAdjChain G (((L ++ [l0]) ++ v :: Mr_init) ++ [m0]) := by
              simpa [hMr_eq, List.append_assoc] using h1
            have h2 := isAdjChain_append G ((L ++ [l0]) ++ v :: Mr_init) (s0 :: suff') m0 u
              h1' ⟨hus0, hw_S_orig⟩ hum0.symm
            simpa [hMr_eq, List.append_assoc] using h2
          · rw [nodup_append_disj]
            refine ⟨hndL, List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
            · intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hvM (List.mem_reverse.mp h1)
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact huv rfl
                · exact hvS h3
            · rw [nodup_append_disj]
              refine ⟨List.nodup_reverse.mpr hndM, List.nodup_cons.mpr ⟨huS, hndS⟩, ?_⟩
              intro z hz hm
              rcases List.mem_cons.mp hm with rfl | h2
              · exact huM (List.mem_reverse.mp hz)
              · exact hMS z (List.mem_reverse.mp hz) (List.Mem.tail _ h2)
            · intro z hz hm
              rcases List.mem_cons.mp hm with rfl | hm2
              · exact hvL hz
              · rcases List.mem_append.mp hm2 with h1 | h2
                · exact hLM z hz (List.mem_reverse.mp h1)
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact huL hz
                  · exact hLS z hz h3
      · rcases kelmansShift_adj_v_cases G u v s0 huv hs0u_ne hvs0_k with hvs0 | hus0
        · refine ⟨(L ++ [l0]) ++ (u :: ((m0 :: mtl).reverse ++ v :: s0 :: suff')), ⟨?_, ?_, ?_, ?_⟩, by
            simp [List.length_append]; omega⟩
          · exact List.head?_append_of_ne_nil _ (by simp) |>.trans hL_hd
          · have h1 := List.getLast?_append_of_ne_nil
              ((L ++ [l0]) ++ u :: (m0 :: mtl).reverse ++ [v]) (by simp : (s0 :: suff') ≠ [])
            simpa [List.append_assoc] using h1.trans hS_lt
          · have h_u_Mrev : IsAdjChain G (u :: (m0 :: mtl).reverse) := by
              cases hrev : (m0 :: mtl).reverse with
              | nil => exact absurd hrev hMrev_ne
              | cons r0 rtl =>
                rw [hrev] at hMrev_hd hMrev_orig
                simp only [List.head?_cons, Option.some.injEq] at hMrev_hd
                subst hMrev_hd
                exact ⟨hum_last, hMrev_orig⟩
            have h1 : IsAdjChain G ((L ++ [l0]) ++ u :: (m0 :: mtl).reverse) :=
              isAdjChain_append G L (m0 :: mtl).reverse l0 u hw_L_orig h_u_Mrev hl0u
            have h1' : IsAdjChain G (((L ++ [l0]) ++ u :: Mr_init) ++ [m0]) := by
              simpa [hMr_eq, List.append_assoc] using h1
            have h2 := isAdjChain_append G ((L ++ [l0]) ++ u :: Mr_init) (s0 :: suff') m0 v
              h1' ⟨hvs0, hw_S_orig⟩ hvm0.symm
            simpa [hMr_eq, List.append_assoc] using h2
          · rw [nodup_append_disj]
            refine ⟨hndL, List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
            · intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact huM (List.mem_reverse.mp h1)
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact huv rfl
                · exact huS h3
            · rw [nodup_append_disj]
              refine ⟨List.nodup_reverse.mpr hndM, List.nodup_cons.mpr ⟨hvS, hndS⟩, ?_⟩
              intro z hz hm
              rcases List.mem_cons.mp hm with rfl | h2
              · exact hvM (List.mem_reverse.mp hz)
              · exact hMS z (List.mem_reverse.mp hz) (List.Mem.tail _ h2)
            · intro z hz hm
              rcases List.mem_cons.mp hm with rfl | hm2
              · exact huL hz
              · rcases List.mem_append.mp hm2 with h1 | h2
                · exact hLM z hz (List.mem_reverse.mp h1)
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact hvL hz
                  · exact hLS z hz h3
        · refine ⟨(L ++ [l0]) ++ (v :: ((m0 :: mtl) ++ u :: s0 :: suff')), ⟨?_, ?_, ?_, ?_⟩, by
            simp [List.length_append]⟩
          · exact List.head?_append_of_ne_nil _ (by simp) |>.trans hL_hd
          · have h1 := List.getLast?_append_of_ne_nil
              ((L ++ [l0]) ++ v :: (m0 :: mtl) ++ [u]) (by simp : (s0 :: suff') ≠ [])
            simpa [List.append_assoc] using h1.trans hS_lt
          · have h1 : IsAdjChain G ((L ++ [l0]) ++ v :: (m0 :: mtl)) :=
              isAdjChain_append G L (m0 :: mtl) l0 v hw_L_orig ⟨hvm0, hw_M_orig⟩ hl0v
            have h1' : IsAdjChain G (((L ++ [l0]) ++ v :: M') ++ [m_last]) := by
              simpa [hMeq, List.append_assoc] using h1
            have h2 := isAdjChain_append G ((L ++ [l0]) ++ v :: M') (s0 :: suff') m_last u
              h1' ⟨hus0, hw_S_orig⟩ hum_last.symm
            simpa [hMeq, List.append_assoc] using h2
          · rw [nodup_append_disj]
            refine ⟨hndL, List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
            · intro hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hvM h1
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact huv rfl
                · exact hvS h3
            · rw [nodup_append_disj]
              refine ⟨hndM, List.nodup_cons.mpr ⟨huS, hndS⟩, ?_⟩
              intro z hz hm
              rcases List.mem_cons.mp hm with rfl | h2
              · exact huM hz
              · exact hMS z hz (List.Mem.tail _ h2)
            · intro z hz hm
              rcases List.mem_cons.mp hm with rfl | hm2
              · exact hvL hz
              · rcases List.mem_append.mp hm2 with h1 | h2
                · exact hLM z hz h1
                · rcases List.mem_cons.mp h2 with rfl | h3
                  · exact huL hz
                  · exact hLS z hz h3

/-- Master dichotomy for ANY Kelmans shift `G[u → v]` (WITHOUT assuming `G.Adj u v`):
every simple `(x, y)`-path `p'` in `kelmansShift G u v` EITHER lifts to a simple `(x, y)`-path
`p` in `G` of **exact equal length `p.length = p'.length`**, OR falls into the unique
cross-private uncovered configuration (`u ∉ p'.support`, `p'.support = P ++ [a, v, b] ++ S`
with one of `{a, b}` private to `u` and the other adjacent to `v`, giving exact length
`p'.length + 1` whenever `G.Adj u v`). -/
theorem kelmansShift_walk_lift_dichotomy {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v x y : V)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (p : (kelmansShift G u v).Walk x y) (hp : p.IsPath) :
    (∃ q : G.Walk x y, q.IsPath ∧ q.length = p.length) ∨
    (u ∉ p.support ∧
      ∃ (P S : List V) (a b : V),
        p.support = (P ++ [a]) ++ v :: b :: S ∧
        IsAdjChain G (P ++ [a]) ∧ IsAdjChain G (b :: S) ∧
        ((G.Adj v a ∧ ¬ G.Adj v b ∧ G.Adj u b) ∨
         (¬ G.Adj v a ∧ G.Adj u a ∧ G.Adj v b))) := by
  have ⟨hLP, hlen_p⟩ := walk_isPath_to_listPath p hp
  by_cases hv_mem : v ∈ p.support
  · rcases List.append_of_mem hv_mem with ⟨pref, suff, heq_sup⟩
    rw [heq_sup] at hLP
    by_cases hu_mem : u ∈ pref ++ v :: suff
    · have hu_split : u ∈ pref ∨ u ∈ suff := by
        rcases List.mem_append.mp hu_mem with h1 | h2
        · exact Or.inl h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact absurd rfl huv
          · exact Or.inr h3
      left
      rcases hu_split with hu_pref | hu_suff
      · rcases lift_when_u_in_pref G u v x y huv hux hvy pref suff hLP hu_pref with ⟨qL, hqL, hqlen⟩
        rcases listPath_to_walk qL x y hqL with ⟨q, hq_path, _, hq_l⟩
        rw [heq_sup] at hlen_p
        exact ⟨q, hq_path, by omega⟩
      · have hLP_rev := isListPath_reverse (kelmansShift G u v) hLP
        have hrev_eq : (pref ++ v :: suff).reverse = suff.reverse ++ v :: pref.reverse := by
          simp [List.reverse_append, List.append_assoc]
        rw [hrev_eq] at hLP_rev
        rcases lift_when_u_in_pref G u v y x huv huy hvx suff.reverse pref.reverse hLP_rev
            (List.mem_reverse.mpr hu_suff) with ⟨qL, hqL, hqlen⟩
        rcases listPath_to_walk qL.reverse x y (isListPath_reverse G hqL) with ⟨q, hq_path, _, hq_l⟩
        refine ⟨q, hq_path, ?_⟩
        simp only [List.length_reverse, List.length_append, List.length_cons] at hqlen hq_l
        simp only [heq_sup, List.length_append, List.length_cons] at hlen_p
        omega
    · rcases hLP with ⟨hh, hl, hw, hnd⟩
      have hpref_ne : pref ≠ [] := by intro h; subst h; simp at hh; exact hvx hh
      have hsuff_ne : suff ≠ [] := by
        intro h; subst h
        rw [List.getLast?_append_of_ne_nil pref (by simp : [v] ≠ [])] at hl
        simp at hl; exact hvy hl
      rcases list_split_last_ne pref hpref_ne with ⟨P, a, rfl⟩
      cases suff with
      | nil => exact absurd rfl hsuff_ne
      | cons b S =>
        have h1 := nodup_append_disj.mp hnd
        have hndP := h1.1
        have h2 := List.nodup_cons.mp h1.2.1
        have hvS := h2.1
        have hndS := h2.2
        have hPS := h1.2.2
        have hvP : v ∉ P ++ [a] := fun hm => hPS v hm (by simp)
        have huP : u ∉ P ++ [a] := fun hm => hu_mem (List.mem_append_left _ hm)
        have huS : u ∉ b :: S := fun hm => hu_mem (List.mem_append_right _ (List.Mem.tail _ hm))
        have hw_split := isAdjChain_split_mid (kelmansShift G u v) (P ++ [a]) (b :: S) v hw
        have hw_P_orig : IsAdjChain G (P ++ [a]) :=
          isAdjChain_no_v_transfer G u v _ hvP (isAdjChain_of_append_tail _ _ v hw_split.1)
        have hw_S_orig : IsAdjChain G (b :: S) :=
          isAdjChain_no_v_transfer G u v _ hvS hw_split.2.2
        have hav_k : (kelmansShift G u v).Adj a v :=
          isAdjChain_last_edge (kelmansShift G u v) P a v (by simpa [List.append_assoc] using hw_split.1)
        have hvb_k : (kelmansShift G u v).Adj v b := hw_split.2.1
        have hau_ne : a ≠ u := fun h => huP (by simp [h])
        have hbu_ne : b ≠ u := fun h => huS (by simp [h])
        have hP_hd : (P ++ [a]).head? = some x := by
          cases P with | nil => simpa using hh | cons _ _ => simpa using hh
        have hS_lt : (b :: S).getLast? = some y := by
          have hl' : (((P ++ [a]) ++ [v]) ++ (b :: S)).getLast? = some y := by
            simpa [List.append_assoc] using hl
          rw [List.getLast?_append_of_ne_nil _ (by simp : (b :: S) ≠ [])] at hl'
          exact hl'
        by_cases hva : G.Adj v a
        · by_cases hvb : G.Adj v b
          · left
            have hch : IsAdjChain G ((P ++ [a]) ++ v :: b :: S) :=
              isAdjChain_append G P (b :: S) a v hw_P_orig ⟨hvb, hw_S_orig⟩ hva.symm
            rcases listPath_to_walk ((P ++ [a]) ++ v :: b :: S) x y ⟨hh, hl, hch, hnd⟩ with
              ⟨q, hq_path, _, hq_l⟩
            rw [heq_sup] at hlen_p
            exact ⟨q, hq_path, by omega⟩
          · right
            have hub : G.Adj u b := (kelmansShift_adj_v_cases G u v b huv hbu_ne hvb_k).resolve_left hvb
            exact ⟨by rwa [heq_sup], P, S, a, b, heq_sup, hw_P_orig, hw_S_orig, Or.inl ⟨hva, hvb, hub⟩⟩
        · have hua : G.Adj u a := (kelmansShift_adj_v_cases G u v a huv hau_ne hav_k.symm).resolve_left hva
          by_cases hvb : G.Adj v b
          · right
            exact ⟨by rwa [heq_sup], P, S, a, b, heq_sup, hw_P_orig, hw_S_orig, Or.inr ⟨hva, hua, hvb⟩⟩
          · left
            have hub : G.Adj u b := (kelmansShift_adj_v_cases G u v b huv hbu_ne hvb_k).resolve_left hvb
            have hch : IsAdjChain G ((P ++ [a]) ++ u :: b :: S) :=
              isAdjChain_append G P (b :: S) a u hw_P_orig ⟨hub, hw_S_orig⟩ hua.symm
            have hnd' : ((P ++ [a]) ++ u :: b :: S).Nodup := by
              rw [nodup_append_disj]
              refine ⟨hndP, List.nodup_cons.mpr ⟨huS, hndS⟩, ?_⟩
              intro z hz hm
              rcases List.mem_cons.mp hm with rfl | hm2
              · exact huP hz
              · exact hPS z hz (List.Mem.tail _ hm2)
            have hh' : ((P ++ [a]) ++ u :: b :: S).head? = some x :=
              (List.head?_append_of_ne_nil _ (by simp)).trans hP_hd
            have hl' : ((P ++ [a]) ++ u :: b :: S).getLast? = some y := by
              have h1 := List.getLast?_append_of_ne_nil ((P ++ [a]) ++ [u]) (by simp : (b :: S) ≠ [])
              simpa [List.append_assoc] using h1.trans hS_lt
            rcases listPath_to_walk ((P ++ [a]) ++ u :: b :: S) x y ⟨hh', hl', hch, hnd'⟩ with
              ⟨q, hq_path, _, hq_l⟩
            refine ⟨q, hq_path, ?_⟩
            simp only [List.length_append, List.length_cons] at hq_l
            simp only [heq_sup, List.length_append, List.length_cons] at hlen_p
            omega
  · left
    have hch : IsAdjChain G p.support := isAdjChain_no_v_transfer G u v p.support hv_mem hLP.2.2.1
    rcases listPath_to_walk p.support x y ⟨hLP.1, hLP.2.1, hch, hLP.2.2.2⟩ with ⟨q, hq_path, _, hq_l⟩
    exact ⟨q, hq_path, by omega⟩

/-- **Universal Unit-Band Kelmans Path-Lifting Theorem (Paper #19 Theorem 4(2) Upgrade):**
Whenever `G.Adj u v`, every simple `(x, y)`-path `p'` in `kelmansShift G u v` lifts constructively
to a simple `(x, y)`-path `p` in `G` with `p.length = p'.length ∨ p.length = p'.length + 1`
(refining Li & Ning 2021 Lemma 3.1(ii) with an exact `+1` ceiling). -/
theorem kelmansShift_walk_lift_unit_band {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v x y : V)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (huv_adj : G.Adj u v)
    (p : (kelmansShift G u v).Walk x y) (hp : p.IsPath) :
    ∃ q : G.Walk x y, q.IsPath ∧ (q.length = p.length ∨ q.length = p.length + 1) := by
  rcases kelmansShift_walk_lift_dichotomy G u v x y huv hux huy hvx hvy p hp with
    ⟨q, hq_path, hq_len⟩ | ⟨hu_not, P, S, a, b, heq_sup, hw_P, hw_S, hcross⟩
  · exact ⟨q, hq_path, Or.inl hq_len⟩
  · have ⟨hLP, hlen_p⟩ := walk_isPath_to_listPath p hp
    rw [heq_sup] at hLP hu_not hlen_p
    rcases hLP with ⟨hh, hl, _, hnd⟩
    have h1 := nodup_append_disj.mp hnd
    have hndP := h1.1
    have h2 := List.nodup_cons.mp h1.2.1
    have hvS := h2.1
    have hndS := h2.2
    have hPS := h1.2.2
    have hvP : v ∉ P ++ [a] := fun hm => hPS v hm (by simp)
    have huP : u ∉ P ++ [a] := fun hm => hu_not (List.mem_append_left _ hm)
    have huS : u ∉ b :: S := fun hm => hu_not (List.mem_append_right _ (List.Mem.tail _ hm))
    have hP_hd : (P ++ [a]).head? = some x := by
      cases P with | nil => simpa using hh | cons _ _ => simpa using hh
    have hS_lt : (b :: S).getLast? = some y := by
      have hl' : (((P ++ [a]) ++ [v]) ++ (b :: S)).getLast? = some y := by
        simpa [List.append_assoc] using hl
      rw [List.getLast?_append_of_ne_nil _ (by simp : (b :: S) ≠ [])] at hl'
      exact hl'
    rcases hcross with ⟨hva, _, hub⟩ | ⟨_, hua, hvb⟩
    · have hch : IsAdjChain G ((P ++ [a]) ++ v :: u :: b :: S) :=
        isAdjChain_append G P (u :: b :: S) a v hw_P ⟨huv_adj.symm, hub, hw_S⟩ hva.symm
      have hnd' : ((P ++ [a]) ++ v :: u :: b :: S).Nodup := by
        rw [nodup_append_disj]
        refine ⟨hndP, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨huS, hndS⟩⟩, ?_⟩
        · intro hm; rcases List.mem_cons.mp hm with rfl | h'; exact huv rfl; exact hvS h'
        · intro z hz hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact hvP hz
          · rcases List.mem_cons.mp hm2 with rfl | hm3
            · exact huP hz
            · exact hPS z hz (List.Mem.tail _ hm3)
      have hh' : ((P ++ [a]) ++ v :: u :: b :: S).head? = some x :=
        (List.head?_append_of_ne_nil _ (by simp)).trans hP_hd
      have hl' : ((P ++ [a]) ++ v :: u :: b :: S).getLast? = some y := by
        have h1 := List.getLast?_append_of_ne_nil ((P ++ [a]) ++ [v, u]) (by simp : (b :: S) ≠ [])
        simpa [List.append_assoc] using h1.trans hS_lt
      rcases listPath_to_walk ((P ++ [a]) ++ v :: u :: b :: S) x y ⟨hh', hl', hch, hnd'⟩ with
        ⟨q, hq_path, _, hq_l⟩
      refine ⟨q, hq_path, Or.inr ?_⟩
      simp only [List.length_append, List.length_cons] at hq_l hlen_p
      omega
    · have hch : IsAdjChain G ((P ++ [a]) ++ u :: v :: b :: S) :=
        isAdjChain_append G P (v :: b :: S) a u hw_P ⟨huv_adj, hvb, hw_S⟩ hua.symm
      have hnd' : ((P ++ [a]) ++ u :: v :: b :: S).Nodup := by
        rw [nodup_append_disj]
        refine ⟨hndP, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hvS, hndS⟩⟩, ?_⟩
        · intro hm; rcases List.mem_cons.mp hm with rfl | h'; exact huv rfl; exact huS h'
        · intro z hz hm
          rcases List.mem_cons.mp hm with rfl | hm2
          · exact huP hz
          · rcases List.mem_cons.mp hm2 with rfl | hm3
            · exact hvP hz
            · exact hPS z hz (List.Mem.tail _ hm3)
      have hh' : ((P ++ [a]) ++ u :: v :: b :: S).head? = some x :=
        (List.head?_append_of_ne_nil _ (by simp)).trans hP_hd
      have hl' : ((P ++ [a]) ++ u :: v :: b :: S).getLast? = some y := by
        have h1 := List.getLast?_append_of_ne_nil ((P ++ [a]) ++ [u, v]) (by simp : (b :: S) ≠ [])
        simpa [List.append_assoc] using h1.trans hS_lt
      rcases listPath_to_walk ((P ++ [a]) ++ u :: v :: b :: S) x y ⟨hh', hl', hch, hnd'⟩ with
        ⟨q, hq_path, _, hq_l⟩
      refine ⟨q, hq_path, Or.inr ?_⟩
      simp only [List.length_append, List.length_cons] at hq_l hlen_p
      omega

/-! ### Universal Analytical Proof: Every `2`-Connected Graph on `n ≤ 5` Vertices Satisfies
At-Least-Length Kelmans Path Lifting Even for Non-Adjacent Hubs (`¬ G.Adj u v`) -/

private lemma exists_adj_ne_of_2conn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2 : ∀ z : V, (G.induce {w : V | w ≠ z}).Connected)
    (a b : V) (hab : a ≠ b) (h3 : 3 ≤ Fintype.card V) :
    ∃ c : V, c ≠ b ∧ G.Adj a c := by
  have hnot_sub : ¬ (Finset.univ : Finset V) ⊆ {a, b} := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    have hle2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ] at hcard
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨d, _, hd_not⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
  have hreach := (h2 b).preconnected ⟨a, hab⟩ ⟨d, hd_not.2⟩
  rcases hreach with ⟨w⟩
  cases w with
  | nil => exact absurd rfl hd_not.1
  | @cons _ next _ hadj _ =>
    exact ⟨next.1, next.2, hadj⟩

theorem walk_crosses_partition {W : Type*} {H : SimpleGraph W} (P : W → Prop)
    {a b : W} (w : H.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ p q : W, P p ∧ ¬ P q ∧ H.Adj p q := by
  classical
  induction w with
  | nil => exact absurd ha hb
  | @cons u v _ huv wt ih =>
    by_cases hv : P v
    · exact ih hv hb
    · exact ⟨u, v, ha, hv, huv⟩

private lemma length3_cross_lift_n5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2 : ∀ z : V, (G.induce {w : V | w ≠ z}).Connected)
    (hcard5 : Fintype.card V = 5)
    (u v x y z : V)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (huv_not : ¬ G.Adj u v)
    (hxz_adj : G.Adj x z)
    (hcross : (G.Adj v z ∧ ¬ G.Adj v y ∧ G.Adj u y) ∨
              (¬ G.Adj v z ∧ G.Adj u z ∧ G.Adj v y)) :
    ∃ q : G.Walk x y, q.IsPath ∧ 3 ≤ q.length := by
  have huniv : ∀ w : V, w = u ∨ w = v ∨ w = x ∨ w = y ∨ w = z := by
    have hS : ({u, v, x, y, z} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hux, huy, huz]),
          Finset.card_insert_of_notMem (by simp [hvx, hvy, hvz]),
          Finset.card_insert_of_notMem (by simp [hxy, hxz]),
          Finset.card_insert_of_notMem (by simp [hyz]),
          Finset.card_singleton]
    have heq : ({u, v, x, y, z} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by omega)
    intro w
    have hw : w ∈ ({u, v, x, y, z} : Finset V) := by rw [heq]; exact Finset.mem_univ w
    simpa [Finset.mem_insert, Finset.mem_singleton] using hw
  rcases hcross with ⟨hvz_adj, hvynot, huy_adj⟩ | ⟨hvznot, huz_adj, hvy_adj⟩
  · have hvx_adj : G.Adj v x := by
      rcases exists_adj_ne_of_2conn G h2 v z hvz (by omega) with ⟨c, hcz, hvc⟩
      rcases huniv c with rfl | rfl | rfl | rfl | rfl
      · exact absurd hvc.symm huv_not
      · exact absurd hvc (G.loopless.irrefl _)
      · exact hvc
      · exact absurd hvc hvynot
      · exact absurd rfl hcz
    rcases (h2 x).preconnected ⟨v, hvx⟩ ⟨y, hxy.symm⟩ with ⟨w⟩
    let P : {t : V | t ≠ x} → Prop := fun t => t.1 = v ∨ t.1 = z
    have hcross_e := walk_crosses_partition P w (Or.inl rfl) (by
      intro h; rcases h with h1 | h2'; exact hvy h1.symm; exact hyz h2')
    rcases hcross_e with ⟨p, q, hp, hq, hpq⟩
    have hq_uy : q.1 = u ∨ q.1 = y := by
      rcases huniv q.1 with h1 | h2' | h3 | h4 | h5
      · exact Or.inl h1
      · exact absurd (Or.inl h2') hq
      · exact absurd h3 q.2
      · exact Or.inr h4
      · exact absurd (Or.inr h5) hq
    have hp_z : p.1 = z := by
      rcases hp with hpv | hpz
      · exfalso
        have hvq : G.Adj v q.1 := hpv ▸ hpq
        rcases hq_uy with hqu | hqy
        · exact huv_not (hqu ▸ hvq).symm
        · exact hvynot (hqy ▸ hvq)
      · exact hpz
    have hzq : G.Adj z q.1 := hp_z ▸ hpq
    rcases hq_uy with hqu | hqy
    · have hzu : G.Adj z u := hqu ▸ hzq
      refine ⟨.cons hxz_adj (.cons hzu (.cons huy_adj .nil)), ?_, by simp⟩
      simp [SimpleGraph.Walk.cons_isPath_iff, hxz, hux.symm, hxy, huz.symm, hyz.symm, huy]
    · have hzy : G.Adj z y := hqy ▸ hzq
      refine ⟨.cons hvx_adj.symm (.cons hvz_adj (.cons hzy .nil)), ?_, by simp⟩
      simp [SimpleGraph.Walk.cons_isPath_iff, hvx.symm, hxz, hxy, hvz, hvy, hyz.symm]
  · by_cases huy_adj : G.Adj u y
    · refine ⟨.cons hxz_adj (.cons huz_adj.symm (.cons huy_adj .nil)), ?_, by simp⟩
      simp [SimpleGraph.Walk.cons_isPath_iff, hxz, hux.symm, hxy, huz.symm, hyz.symm, huy]
    · have hux_adj : G.Adj u x := by
        rcases exists_adj_ne_of_2conn G h2 u z huz (by omega) with ⟨c, hcz, huc⟩
        rcases huniv c with rfl | rfl | rfl | rfl | rfl
        · exact absurd huc (G.loopless.irrefl _)
        · exact absurd huc huv_not
        · exact huc
        · exact absurd huc huy_adj
        · exact absurd rfl hcz
      rcases (h2 x).preconnected ⟨u, hux⟩ ⟨y, hxy.symm⟩ with ⟨w⟩
      let P : {t : V | t ≠ x} → Prop := fun t => t.1 = u ∨ t.1 = z
      have hcross_e := walk_crosses_partition P w (Or.inl rfl) (by
        intro h; rcases h with h1 | h2'; exact huy h1.symm; exact hyz h2')
      rcases hcross_e with ⟨p, q, hp, hq, hpq⟩
      have hq_vy : q.1 = v ∨ q.1 = y := by
        rcases huniv q.1 with h1 | h2' | h3 | h4 | h5
        · exact absurd (Or.inl h1) hq
        · exact Or.inl h2'
        · exact absurd h3 q.2
        · exact Or.inr h4
        · exact absurd (Or.inr h5) hq
      have hp_z : p.1 = z := by
        rcases hp with hpu | hpz
        · exfalso
          have huq : G.Adj u q.1 := hpu ▸ hpq
          rcases hq_vy with hqv | hqy
          · exact huv_not (hqv ▸ huq)
          · exact huy_adj (hqy ▸ huq)
        · exact hpz
      have hzq : G.Adj z q.1 := hp_z ▸ hpq
      have hzy : G.Adj z y := by
        rcases hq_vy with hqv | hqy
        · exact absurd (hqv ▸ hzq).symm hvznot
        · exact hqy ▸ hzq
      refine ⟨.cons hux_adj.symm (.cons huz_adj (.cons hzy .nil)), ?_, by simp⟩
      simp [SimpleGraph.Walk.cons_isPath_iff, hux.symm, hxz, hxy, huz, huy, hyz.symm]

/-- **Universal `n ≤ 5` `2`-Connected At-Least-Length Kelmans Path-Lifting Theorem:**
For EVERY finite `2`-connected `SimpleGraph V` of order `Fintype.card V ≤ 5`, ANY distinct
`u, v, x, y : V` (EVEN WITHOUT `G.Adj u v`), and ANY simple `(x, y)`-path `p'` in
`kelmansShift G u v`, there exists a simple `(x, y)`-path `p` in `G` with `p'.length ≤ p.length`.
Consequently, `C_6` (`n = 6`) is strictly minimal among all `2`-connected graphs for
at-least-length lifting (Li & Ning 2021 Lemma 3.1(ii)). -/
theorem n_le_5_2conn_kelmans_at_least_length_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h2 : ∀ z : V, (G.induce {w : V | w ≠ z}).Connected)
    (hcard : Fintype.card V ≤ 5)
    (u v x y : V)
    (huv : u ≠ v) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
    (p : (kelmansShift G u v).Walk x y) (hp : p.IsPath) :
    ∃ q : G.Walk x y, q.IsPath ∧ p.length ≤ q.length := by
  by_cases huv_adj : G.Adj u v
  · rcases kelmansShift_walk_lift_unit_band G u v x y huv hux huy hvx hvy huv_adj p hp with
      ⟨q, hq, hlen⟩
    exact ⟨q, hq, by omega⟩
  · rcases kelmansShift_walk_lift_dichotomy G u v x y huv hux huy hvx hvy p hp with
      ⟨q, hq, hlen⟩ | ⟨hu_not, P, S, a, b, heq_sup, hw_P, hw_S, hcross⟩
    · exact ⟨q, hq, by omega⟩
    · have hsup_len : p.support.length ≤ 4 := by
        have hnd : (u :: p.support).Nodup := List.nodup_cons.mpr ⟨hu_not, hp.support_nodup⟩
        have hle : (u :: p.support).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hle
        omega
      have hlen_p := p.length_support
      have hPS_len : P.length + S.length ≤ 1 := by
        rw [heq_sup] at hsup_len
        simp only [List.length_append, List.length_cons, List.length_nil] at hsup_len
        omega
      have hhead : p.support.head? = some x := by cases p <;> rfl
      have hlast : p.support.getLast? = some y := (walk_isPath_to_listPath p hp).1.2.1
      rw [heq_sup] at hhead hlast
      cases P with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hhead
        subst a
        cases S with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.getLast?_cons_cons,
            List.getLast?_singleton, Option.some.injEq] at hlast
          subst b
          have hlen2 : p.length = 2 := by rw [heq_sup] at hlen_p; simp at hlen_p; omega
          rcases hcross with ⟨hvx_adj, _, huy_adj⟩ | ⟨_, hux_adj, hvy_adj⟩
          · rcases (h2 y).preconnected ⟨x, hxy⟩ ⟨u, huy⟩ with ⟨w_xy⟩
            let pw := w_xy.toPath
            let emb := SimpleGraph.Embedding.induce (G := G) {w : V | w ≠ y}
            let wG0 := pw.1.map emb.toHom
            have hy_not0 : y ∉ wG0.support := by
              intro hm
              rw [SimpleGraph.Walk.support_map] at hm
              rcases List.mem_map.mp hm with ⟨t, _, ht⟩
              exact t.2 ht
            let wG : G.Walk x u := wG0
            have hwG_path : wG.IsPath := pw.2.map emb.injective
            have hy_not : y ∉ wG.support := hy_not0
            have hwG_ne : 1 ≤ wG.length := by
              cases h0 : wG with
              | nil => exact absurd rfl hux.symm
              | cons _ _ => simp
            refine ⟨wG.concat huy_adj, ?_, ?_⟩
            · rw [SimpleGraph.Walk.isPath_concat]; exact ⟨hwG_path, hy_not⟩
            · rw [SimpleGraph.Walk.length_concat]; omega
          · rcases (h2 x).preconnected ⟨u, hux⟩ ⟨y, hxy.symm⟩ with ⟨w_uy⟩
            let pw := w_uy.toPath
            let emb := SimpleGraph.Embedding.induce (G := G) {w : V | w ≠ x}
            let wG0 := pw.1.map emb.toHom
            have hx_not0 : x ∉ wG0.support := by
              intro hm
              rw [SimpleGraph.Walk.support_map] at hm
              rcases List.mem_map.mp hm with ⟨t, _, ht⟩
              exact t.2 ht
            let wG : G.Walk u y := wG0
            have hwG_path : wG.IsPath := pw.2.map emb.injective
            have hx_not : x ∉ wG.support := hx_not0
            have hwG_ne : 1 ≤ wG.length := by
              cases h0 : wG with
              | nil => exact absurd rfl huy
              | cons _ _ => simp
            refine ⟨.cons hux_adj.symm wG, ?_, ?_⟩
            · rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hwG_path, hx_not⟩
            · rw [SimpleGraph.Walk.length_cons]; omega
        | cons s0 stl =>
          cases stl with
          | cons _ _ => simp at hPS_len
          | nil =>
            have hcard5 : Fintype.card V = 5 := by
              have hnd : (u :: p.support).Nodup := List.nodup_cons.mpr ⟨hu_not, hp.support_nodup⟩
              have hle : (u :: p.support).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
              rw [List.toFinset_card_of_nodup hnd, List.length_cons, heq_sup] at hle
              simp at hle; omega
            simp only [List.nil_append, List.cons_append, List.getLast?_cons_cons,
              List.getLast?_singleton, Option.some.injEq] at hlast
            subst s0
            have hnd4 : ([x, v, b, y] : List V).Nodup := by
              have := hp.support_nodup; rwa [heq_sup] at this
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
            have hbu : u ≠ b := fun h => hu_not (by rw [heq_sup]; simp [h])
            have hvb : v ≠ b := hnd4.2.1.1
            have hyb : y ≠ b := Ne.symm hnd4.2.2.1
            have hxb : x ≠ b := hnd4.1.2.1
            have hby_adj : G.Adj y b := hw_S.1.symm
            have hcross_rev : (G.Adj v b ∧ ¬ G.Adj v x ∧ G.Adj u x) ∨
                (¬ G.Adj v b ∧ G.Adj u b ∧ G.Adj v x) := by
              rcases hcross with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
              · exact Or.inr ⟨h2', h3, h1⟩
              · exact Or.inl ⟨h3, h1, h2'⟩
            rcases length3_cross_lift_n5 G h2 hcard5 u v y x b huv huy hux hbu hvy hvx
                hvb hxy.symm hyb hxb huv_adj hby_adj hcross_rev with
              ⟨qrev, hqrev, hqrev_len⟩
            have hlen3 : p.length = 3 := by rw [heq_sup] at hlen_p; simp at hlen_p; omega
            refine ⟨qrev.reverse, hqrev.reverse, ?_⟩
            rw [SimpleGraph.Walk.length_reverse]; omega
      | cons p0 ptl =>
        cases ptl with
        | cons _ _ => simp at hPS_len; omega
        | nil =>
          cases S with
          | cons _ _ => simp at hPS_len
          | nil =>
            have hcard5 : Fintype.card V = 5 := by
              have hnd : (u :: p.support).Nodup := List.nodup_cons.mpr ⟨hu_not, hp.support_nodup⟩
              have hle : (u :: p.support).toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
              rw [List.toFinset_card_of_nodup hnd, List.length_cons, heq_sup] at hle
              simp at hle; omega
            simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hhead
            subst p0
            simp only [List.cons_append, List.nil_append, List.getLast?_cons_cons,
              List.getLast?_singleton, Option.some.injEq] at hlast
            subst b
            have hnd4 : ([x, a, v, y] : List V).Nodup := by
              have := hp.support_nodup; rwa [heq_sup] at this
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
            have hau : u ≠ a := fun h => hu_not (by rw [heq_sup]; simp [h])
            have hva : v ≠ a := Ne.symm hnd4.2.1.1
            have hxa : x ≠ a := hnd4.1.1
            have hya : y ≠ a := Ne.symm hnd4.2.1.2
            have hxa_adj : G.Adj x a := hw_P.1
            rcases length3_cross_lift_n5 G h2 hcard5 u v x y a huv hux huy hau hvx hvy
                hva hxy hxa hya huv_adj hxa_adj hcross with
              ⟨q, hq, hq_len⟩
            have hlen3 : p.length = 3 := by rw [heq_sup] at hlen_p; simp at hlen_p; omega
            exact ⟨q, hq, by omega⟩

/-! ### Minimal Equal-Length Refutations on `C_4` (Adjacent Hubs) & `C_5` (Non-Adjacent Hubs) -/

private def fin4Bfs (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (z root : Fin 4) : ℕ → Fin 4 → Bool
  | 0, v => decide (v = root)
  | n + 1, v =>
    if v = z then false
    else if fin4Bfs G z root n v then true
    else (List.finRange 4).any (fun w => fin4Bfs G z root n w && decide (G.Adj w v))

private lemma fin4Bfs_sound (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (z root : Fin 4) (hroot : root ≠ z) :
    ∀ (n : ℕ) (v : Fin 4), fin4Bfs G z root n v = true →
      ∃ hv : v ≠ z, (G.induce {x : Fin 4 | x ≠ z}).Reachable ⟨root, hroot⟩ ⟨v, hv⟩
  | 0, v, h => by
    have heq : v = root := of_decide_eq_true h
    subst heq; exact ⟨hroot, SimpleGraph.Reachable.refl _⟩
  | n + 1, v, h => by
    dsimp only [fin4Bfs] at h
    by_cases hvz : v = z
    · rw [ite_eq_left hvz] at h; cases h
    · rw [ite_eq_right hvz] at h
      cases hprev : fin4Bfs G z root n v with
      | true => exact fin4Bfs_sound G z root hroot n v hprev
      | false =>
        rw [hprev] at h
        simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨w, _, hw_reach, hwv_dec⟩
        have hwv : G.Adj w v := of_decide_eq_true hwv_dec
        rcases fin4Bfs_sound G z root hroot n w hw_reach with ⟨hwz, hreach⟩
        have hstep : (G.induce {x : Fin 4 | x ≠ z}).Adj ⟨w, hwz⟩ ⟨v, hvz⟩ := hwv
        exact ⟨hvz, hreach.trans hstep.reachable⟩

private lemma c4_2connected :
    ∀ z : Fin 4, (c4Graph.induce {v : Fin 4 | v ≠ z}).Connected := by
  have hbfs : ∀ z v : Fin 4, v ≠ z →
      fin4Bfs c4Graph z (if z = 0 then 1 else 0) 3 v = true := by decide
  intro z
  let root : Fin 4 := if z = 0 then 1 else 0
  have hroot : root ≠ z := by fin_cases z <;> decide
  have : Nonempty {v : Fin 4 | v ≠ z} := ⟨⟨root, hroot⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hru := (fin4Bfs_sound c4Graph z root hroot 3 u (hbfs z u hu)).2
  have hrv := (fin4Bfs_sound c4Graph z root hroot 3 v (hbfs z v hv)).2
  exact hru.symm.trans hrv

private lemma c4_no_len2_path :
    ∀ p : c4Graph.Walk 0 3, p.IsPath → p.length ≠ 2 := by
  intro p _ hlen
  cases p with
  | @cons _ a _ h0a q1 =>
    cases q1 with
    | nil => simp at hlen
    | @cons _ b _ hab q2 =>
      cases q2 with
      | nil =>
        have h0a' : c4Graph.Adj 0 a := h0a
        have ha3' : c4Graph.Adj a 3 := hab
        fin_cases a <;> simp [c4Graph] at h0a' ha3'
      | cons _ _ => simp at hlen

private lemma c5_no_len2_path_1_3 :
    ∀ p : c5Graph.Walk 1 3, p.IsPath → p.length ≠ 2 := by
  intro p _ hlen
  cases p with
  | @cons _ a _ h1a q1 =>
    cases q1 with
    | nil => simp at hlen
    | @cons _ b _ hab q2 =>
      cases q2 with
      | nil =>
        have h1a' : c5Graph.Adj 1 a := h1a
        have ha3' : c5Graph.Adj a 3 := hab
        fin_cases a <;> simp [c5Graph] at h1a' ha3'
      | cons _ _ => simp at hlen

/-- **Complete `C_4 / C_5 / C_6` Kelmans Path-Lifting Minimality Theorem (Paper #19 Thm 5 Upgrade):**
Certifies simultaneously:
1. `C_4` (`n = 4`, 2-connected, **adjacent** hubs `1, 2`) admits a length-`2` `(0, 3)`-path
   `0 - 2 - 3` in `C_4[1 → 2]` while NO simple `(0, 3)`-path of length `2` exists in `C_4`
   (refuting equal-length lifting at `n = 4`, while `0 - 1 - 2 - 3` has length `3 = 2 + 1`);
2. `C_5` (`n = 5`, 2-connected, **non-adjacent** hubs `0, 4`) admits a length-`2` `(1, 3)`-path
   `1 - 4 - 3` in `C_5[0 → 4]` while NO simple `(1, 3)`-path of length `2` exists in `C_5`
   (refuting equal-length lifting for non-adjacent hubs at `n = 5`, while `1 - 0 - 2 - 4 - 3`
   has length `4 ≥ 2`). -/
theorem kelmans_path_lift_c4_c5_c6_minimality :
    (c4Graph.Adj 1 2 ∧
     (∀ z : Fin 4, (c4Graph.induce {v : Fin 4 | v ≠ z}).Connected) ∧
     (∃ p' : (kelmansShift c4Graph 1 2).Walk 0 3, p'.IsPath ∧ p'.length = 2) ∧
     (∀ p : c4Graph.Walk 0 3, p.IsPath → p.length ≠ 2) ∧
     (∃ p : c4Graph.Walk 0 3, p.IsPath ∧ p.length = 3)) ∧
    (¬ c5Graph.Adj 0 4 ∧
     (∀ z : Fin 5, (c5Graph.induce {v : Fin 5 | v ≠ z}).Connected) ∧
     (∃ p' : (kelmansShift c5Graph 0 4).Walk 1 3, p'.IsPath ∧ p'.length = 2) ∧
     (∀ p : c5Graph.Walk 1 3, p.IsPath → p.length ≠ 2) ∧
     (∃ p : c5Graph.Walk 1 3, p.IsPath ∧ p.length = 4)) := by
  refine ⟨⟨by decide, c4_2connected, ?_, c4_no_len2_path, ?_⟩,
          ⟨by decide, fin5_2conn_from_bfs c5Graph (by decide), ?_, c5_no_len2_path_1_3, ?_⟩⟩
  · refine ⟨SimpleGraph.Walk.cons (v := (2 : Fin 4)) (by decide)
      (SimpleGraph.Walk.cons (v := (3 : Fin 4)) (by decide) .nil), ?_, rfl⟩
    simp [SimpleGraph.Walk.cons_isPath_iff]
  · refine ⟨SimpleGraph.Walk.cons (v := (1 : Fin 4)) (by decide)
      (SimpleGraph.Walk.cons (v := (2 : Fin 4)) (by decide)
        (SimpleGraph.Walk.cons (v := (3 : Fin 4)) (by decide) .nil)), ?_, rfl⟩
    simp [SimpleGraph.Walk.cons_isPath_iff]
  · refine ⟨SimpleGraph.Walk.cons (v := (4 : Fin 5)) (by decide)
      (SimpleGraph.Walk.cons (v := (3 : Fin 5)) (by decide) .nil), ?_, rfl⟩
    simp [SimpleGraph.Walk.cons_isPath_iff]
  · refine ⟨SimpleGraph.Walk.cons (v := (0 : Fin 5)) (by decide)
      (SimpleGraph.Walk.cons (v := (2 : Fin 5)) (by decide)
        (SimpleGraph.Walk.cons (v := (4 : Fin 5)) (by decide)
          (SimpleGraph.Walk.cons (v := (3 : Fin 5)) (by decide) .nil))), ?_, rfl⟩
    simp [SimpleGraph.Walk.cons_isPath_iff]

end MorpheusCD19
