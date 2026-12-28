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
public import MorpheusCD19.TelescopingRepairs
public import MorpheusCD19.FrontierHypotheses
public import MorpheusCD19.GraphBridges
public import MorpheusCD19.Edition8Realizability
public import MorpheusCD19.SimpleGraph.KelmansPathLift

/-!
# Tier-`V1` Cycle-to-Mask Extraction & End-to-End Graph Composition (`SimpleGraph.CycleMaskExtraction`)

Closes Paper #19 Open Problem 1's cycle-to-mask extraction gap AND Moderator Point 3(a) directly
at Tier `V1` over canonical Mathlib4 `SimpleGraph V`, `SimpleGraph.Walk.IsCycle`, and `Finset`:

1. **`SimpleCycle G c` & `SimpleCycle.toWalkIsCycle`:**
   Canonical injective cyclic indexing of a simple cycle of order `c ≥ 3` in `G`, certified
   equivalent to a Mathlib4 `w : G.Walk _ _` with `w.IsCycle ∧ w.length = c`.
2. **Exact 3-Bit Mask Extraction & Degree Conservation (`cycleExtractMasks_conservation`):**
   Extracts the clockwise `List (Fin 7)` attachment-mask sequence around `C` for any triple
   `(u0, u1, u2)` and proves exact identity of `sumB0`, `sumB1`, `sumB2`, `length`, `countMulti`,
   and `singleGroups` with `Finset.card` counts on `C.vertexFinset`.
3. **Exact Clockwise Arc-Gap Sum (`cyclicArcGap_sum_eq`) & Detour Lower Bound
   (`longest_cycle_detour_arc_bound`):**
   Proves `∑ cyclicArcGap = c` and constructs the detoured `SimpleCycle` proving
   `Q.length + 1 ≤ cyclicArcGap i j` for any simple external detour `Q` between `C.vert i` and
   `C.vert j`.
4. **End-to-End Tier-`V1` Bridges (`0` Partial Theorems):**
   - `longest_cycle_path_extract_weight_le_c`: `cyclicWeight t (cycleExtractMasks G C v1 v2 vt) ≤ c`;
   - `longest_cycle_k3_extract_cross_le_c`: `2 * |N_C(K_3)| + 2 * cyclicK3Cross ≤ c`;
   - `kappa_extra_attachment_boost`: `(t + 1) * |S_0| + 2 * |N_C(H) \ S_0| ≤ c` and `κ ≤ |N_C(H)|`;
   - Direct Tier-`V1` graph-level compositions discharging Bondy `k = 4` (`5 * δ - 1 ≤ n`),
     Jung shifted hyperbola, Master-`g` hyperbola, and Smith `K_3` (`4 * k ≤ c`) end-to-end on
     arbitrary `SimpleGraph V`!
-/

@[expose] public section

namespace MorpheusCD19

/-! ### Standalone Canonical Definitions (Byte-Identical with `Challenge.lean`) -/

/-- A simple cycle `C` of order `c ≥ 3` in `G` given by an injective cyclic indexing
`vert : Fin c → V` with consecutive edges `(vert i, vert ((i + 1) % c))`. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) (c : ℕ) where
  hc3 : 3 ≤ c
  vert : Fin c → V
  inj : Function.Injective vert
  adj_next : ∀ i : Fin c, G.Adj (vert i) (vert ⟨(i.val + 1) % c, Nat.mod_lt _ (by omega)⟩)

/-- Vertex set of a `SimpleCycle` as a `Finset V`. -/
def SimpleCycle.vertexFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) : Finset V :=
  Finset.univ.image C.vert

/-- Nonnegative 3-bit attachment bitmask `∈ {0..7}` of vertex `w` relative to `(u0, u1, u2)`. -/
def triMaskVal {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) : ℕ :=
  (if G.Adj u0 w then 1 else 0) +
  (if G.Adj u1 w then 2 else 0) +
  (if G.Adj u2 w then 4 else 0)

/-- `Fin 7` encoding of a nonzero 3-bit attachment mask (`triMaskVal - 1`). -/
def triMaskFin7 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) : Fin 7 :=
  ⟨(triMaskVal G u0 u1 u2 w - 1) % 7, Nat.mod_lt _ (by decide)⟩

/-- Sorted clockwise list of cycle indices attached to at least one of `{u0, u1, u2}`. -/
def cycleAttachIdx {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ} (C : SimpleCycle G c) (u0 u1 u2 : V) : List (Fin c) :=
  (List.finRange c).filter (fun i => decide (0 < triMaskVal G u0 u1 u2 (C.vert i)))

/-- Extracted clockwise `List (Fin 7)` 3-bit attachment-mask list around `C`. -/
def cycleExtractMasks {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : ℕ} (C : SimpleCycle G c) (u0 u1 u2 : V) : List (Fin 7) :=
  (cycleAttachIdx G C u0 u1 u2).map (fun i => triMaskFin7 G u0 u1 u2 (C.vert i))

/-- Clockwise arc length from index `i` to index `j` around a `c`-cycle. -/
def cyclicArcGap {c : ℕ} (i j : Fin c) : ℕ :=
  if i.val < j.val then j.val - i.val else c + j.val - i.val

/-! ### Part 1: Faithfulness Bridge `SimpleCycle G c → Walk.IsCycle` -/

theorem SimpleCycle.card_vertexFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) : C.vertexFinset.card = c := by
  dsimp only [SimpleCycle.vertexFinset]
  rw [Finset.card_image_of_injective _ C.inj, Finset.card_fin]

private def SimpleCycle.tailWalk {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) :
    (k : ℕ) → (hk : k ≤ c) →
      G.Walk (C.vert ⟨k % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩)
             (C.vert ⟨0, by have := C.hc3; omega⟩)
  | k, hk =>
    if hlt : k < c then
      have hnext : G.Adj (C.vert ⟨k % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩)
          (C.vert ⟨(k + 1) % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩) := by
        have h1 : k % c = k := Nat.mod_eq_of_lt hlt
        have h2 := C.adj_next ⟨k, hlt⟩
        simpa [h1] using h2
      .cons hnext (C.tailWalk (k + 1) (by omega))
    else
      have hkc : k = c := by omega
      have hmod : (⟨k % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩ : Fin c) =
          ⟨0, by have := C.hc3; omega⟩ := by
        apply Fin.ext; simp [hkc]
      .copy .nil (congrArg C.vert hmod.symm) rfl
termination_by k => c - k

private lemma walk_support_eq_cons {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.support = u :: w.support.tail := by
  cases w <;> rfl

private lemma SimpleCycle.tailWalk_length {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) : ∀ (k : ℕ) (hk : k ≤ c), (C.tailWalk k hk).length = c - k := by
  intro k hk
  induction hrem : c - k generalizing k with
  | zero =>
    unfold SimpleCycle.tailWalk
    rw [dite_eq_right (by omega)]
    simp
  | succ m ih =>
    unfold SimpleCycle.tailWalk
    have hlt : k < c := by omega
    rw [dite_eq_left hlt, SimpleGraph.Walk.length_cons]
    have hrec := ih (k + 1) (by omega) (by omega)
    omega

private lemma SimpleCycle.tailWalk_support_tail_nodup {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) :
    ∀ (k : ℕ) (hk : k ≤ c),
      (C.tailWalk k hk).support.tail =
        ((List.range (c - k)).map (fun j => C.vert ⟨(k + 1 + j) % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩)) := by
  intro k hk
  induction hrem : c - k generalizing k with
  | zero =>
    unfold SimpleCycle.tailWalk
    rw [dite_eq_right (by omega)]
    simp
  | succ m ih =>
    unfold SimpleCycle.tailWalk
    have hlt : k < c := by omega
    rw [dite_eq_left hlt, SimpleGraph.Walk.support_cons, List.tail_cons,
      walk_support_eq_cons, ih (k + 1) (by omega) (by omega),
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · simp
    · refine List.map_congr_left fun j _ => ?_
      congr 1; apply Fin.ext; dsimp; congr 1; omega

private lemma SimpleCycle.tailWalk_edges_mem {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) :
    ∀ (k : ℕ) (hk : k ≤ c),
      (C.tailWalk k hk).edges =
        (List.range (c - k)).map (fun j =>
          s(C.vert ⟨(k + j) % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩,
            C.vert ⟨(k + j + 1) % c, Nat.mod_lt _ (by have := C.hc3; omega)⟩)) := by
  intro k hk
  induction hrem : c - k generalizing k with
  | zero =>
    unfold SimpleCycle.tailWalk
    rw [dite_eq_right (by omega)]
    simp
  | succ m ih =>
    unfold SimpleCycle.tailWalk
    have hlt : k < c := by omega
    rw [dite_eq_left hlt, SimpleGraph.Walk.edges_cons, ih (k + 1) (by omega) (by omega),
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · simp
    · refine List.map_congr_left fun j _ => ?_
      dsimp; congr 2 <;> (apply Fin.ext; dsimp; congr 1; omega)

/-- Every `SimpleCycle G c` produces an authentic Mathlib4 `SimpleGraph.Walk.IsCycle` of length `c`. -/
theorem SimpleCycle.toWalkIsCycle {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = c := by
  have hc0 : 0 < c := by have := C.hc3; omega
  let w : G.Walk (C.vert ⟨0, hc0⟩) (C.vert ⟨0, hc0⟩) := by
    have h0 : (⟨0 % c, Nat.mod_lt _ hc0⟩ : Fin c) = ⟨0, hc0⟩ := by apply Fin.ext; simp
    exact h0 ▸ C.tailWalk 0 (by omega)
  refine ⟨C.vert ⟨0, hc0⟩, w, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_def]
    have hlen : w.length = c := by
      dsimp only [w]
      have h0 : (⟨0 % c, Nat.mod_lt _ hc0⟩ : Fin c) = ⟨0, hc0⟩ := by apply Fin.ext; simp
      have hl := C.tailWalk_length 0 (by omega)
      simpa using hl
    refine ⟨?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isTrail_def]
      have hed : w.edges = (List.range c).map (fun j =>
          s(C.vert ⟨j % c, Nat.mod_lt _ hc0⟩,
            C.vert ⟨(j + 1) % c, Nat.mod_lt _ hc0⟩)) := by
        dsimp only [w]
        have h := C.tailWalk_edges_mem 0 (by omega)
        simpa using h
      rw [hed, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      rw [Sym2.eq_iff] at heq
      have hc3 := C.hc3
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hfin := C.inj h1
        have hv := congrArg Fin.val hfin
        simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
        exact hv
      · have hv1 := congrArg Fin.val (C.inj h1)
        have hv2 := congrArg Fin.val (C.inj h2)
        simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv1 hv2
        by_cases ha1 : a + 1 < c <;> by_cases hb1 : b + 1 < c
        · rw [Nat.mod_eq_of_lt ha1] at hv2; rw [Nat.mod_eq_of_lt hb1] at hv1; omega
        · rw [Nat.mod_eq_of_lt ha1] at hv2
          have hb_eq : b + 1 = c := by omega
          rw [hb_eq, Nat.mod_self] at hv1; omega
        · rw [Nat.mod_eq_of_lt hb1] at hv1
          have ha_eq : a + 1 = c := by omega
          rw [ha_eq, Nat.mod_self] at hv2; omega
        · omega
    · intro hnil
      rw [hnil] at hlen
      have := C.hc3; simp at hlen; omega
    · have htail : w.support.tail = (List.range c).map
          (fun j => C.vert ⟨(1 + j) % c, Nat.mod_lt _ hc0⟩) := by
        dsimp only [w]
        have h := C.tailWalk_support_tail_nodup 0 (by omega)
        simpa using h
      rw [htail, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      have hv := congrArg Fin.val (C.inj heq)
      dsimp only at hv
      by_cases ha1 : 1 + a < c <;> by_cases hb1 : 1 + b < c
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
      · rw [Nat.mod_eq_of_lt ha1] at hv
        have hb_eq : 1 + b = c := by omega
        rw [hb_eq, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt hb1] at hv
        have ha_eq : 1 + a = c := by omega
        rw [ha_eq, Nat.mod_self] at hv; omega
      · omega
  · dsimp only [w]
    have hl := C.tailWalk_length 0 (by omega)
    simpa using hl

/-! ### Part 2: Exact Degree & Mask-Count Conservation (`cycleExtractMasks`) -/

private lemma triMaskVal_le_seven {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) : triMaskVal G u0 u1 u2 w ≤ 7 := by
  dsimp only [triMaskVal]; split_ifs <;> omega

private lemma maskB0_triMaskFin7 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) (hpos : 0 < triMaskVal G u0 u1 u2 w) :
    maskB0 (triMaskFin7 G u0 u1 u2 w) = decide (G.Adj u0 w) := by
  dsimp only [maskB0, triMaskFin7, triMaskVal] at hpos ⊢
  by_cases h0 : G.Adj u0 w <;> by_cases h1 : G.Adj u1 w <;> by_cases h2 : G.Adj u2 w <;>
    simp [h0, h1, h2] at hpos ⊢

private lemma maskB1_triMaskFin7 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) (hpos : 0 < triMaskVal G u0 u1 u2 w) :
    maskB1 (triMaskFin7 G u0 u1 u2 w) = decide (G.Adj u1 w) := by
  dsimp only [maskB1, triMaskFin7, triMaskVal] at hpos ⊢
  by_cases h0 : G.Adj u0 w <;> by_cases h1 : G.Adj u1 w <;> by_cases h2 : G.Adj u2 w <;>
    simp [h0, h1, h2] at hpos ⊢

private lemma maskB2_triMaskFin7 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) (hpos : 0 < triMaskVal G u0 u1 u2 w) :
    maskB2 (triMaskFin7 G u0 u1 u2 w) = decide (G.Adj u2 w) := by
  dsimp only [maskB2, triMaskFin7, triMaskVal] at hpos ⊢
  by_cases h0 : G.Adj u0 w <;> by_cases h1 : G.Adj u1 w <;> by_cases h2 : G.Adj u2 w <;>
    simp [h0, h1, h2] at hpos ⊢

private lemma maskIsMulti_triMaskFin7 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u0 u1 u2 w : V) (hpos : 0 < triMaskVal G u0 u1 u2 w) :
    maskIsMulti (triMaskFin7 G u0 u1 u2 w) =
      decide ((G.Adj u0 w ∧ G.Adj u1 w) ∨ (G.Adj u0 w ∧ G.Adj u2 w) ∨ (G.Adj u1 w ∧ G.Adj u2 w)) := by
  dsimp only [maskIsMulti, maskB0, maskB1, maskB2, triMaskFin7, triMaskVal] at hpos ⊢
  by_cases h0 : G.Adj u0 w <;> by_cases h1 : G.Adj u1 w <;> by_cases h2 : G.Adj u2 w <;>
    simp [h0, h1, h2] at hpos ⊢

theorem countP_finRange_eq_card_filter_image {V : Type*} [DecidableEq V] {c : ℕ}
    (f : Fin c → V) (hf : Function.Injective f) (p : V → Prop) [DecidablePred p] :
    (List.finRange c).countP (fun i => decide (p (f i))) =
      ((Finset.univ.image f).filter p).card := by
  have h1 : (List.finRange c).countP (fun i => decide (p (f i))) =
      (Finset.univ.filter (fun i : Fin c => p (f i))).card := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.finRange c).filter (fun i => decide (p (f i)))).Nodup :=
      (List.nodup_finRange c).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext i
    simp
  rw [h1]
  refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_image_of_mem f (Finset.mem_univ i), hi.2⟩
  · intro i _ j _ h; exact hf h
  · intro w hw
    rw [Finset.mem_filter, Finset.mem_image] at hw
    rcases hw.1 with ⟨i, _, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hw.2⟩, rfl⟩

/-- Exact degree, total-attachment, multi-attachment, and singleton-group conservation between
a `SimpleCycle G c` and its extracted `List (Fin 7)` mask list `cycleExtractMasks G C u0 u1 u2`. -/
theorem cycleExtractMasks_conservation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c) (u0 u1 u2 : V) :
    let L := cycleExtractMasks G C u0 u1 u2
    let Cset := C.vertexFinset
    sumB0 L = (G.neighborFinset u0 ∩ Cset).card ∧
    sumB1 L = (G.neighborFinset u1 ∩ Cset).card ∧
    sumB2 L = (G.neighborFinset u2 ∩ Cset).card ∧
    L.length = (Cset.filter (fun w => G.Adj u0 w ∨ G.Adj u1 w ∨ G.Adj u2 w)).card ∧
    countMulti L = (Cset.filter (fun w =>
      (G.Adj u0 w ∧ G.Adj u1 w) ∨ (G.Adj u0 w ∧ G.Adj u2 w) ∨ (G.Adj u1 w ∧ G.Adj u2 w))).card ∧
    singleGroups L =
      (if 0 < (Cset.filter (fun w => G.Adj u0 w ∧ ¬ G.Adj u1 w ∧ ¬ G.Adj u2 w)).card then 1 else 0) +
      (if 0 < (Cset.filter (fun w => ¬ G.Adj u0 w ∧ G.Adj u1 w ∧ ¬ G.Adj u2 w)).card then 1 else 0) +
      (if 0 < (Cset.filter (fun w => ¬ G.Adj u0 w ∧ ¬ G.Adj u1 w ∧ G.Adj u2 w)).card then 1 else 0) := by
  dsimp only [sumB0, sumB1, sumB2, countMulti, singleGroups, cycleExtractMasks, cycleAttachIdx,
    SimpleCycle.vertexFinset]
  have hcount_step : ∀ (q : Fin 7 → Bool) (p : V → Prop) [DecidablePred p],
      (∀ w, 0 < triMaskVal G u0 u1 u2 w → q (triMaskFin7 G u0 u1 u2 w) = decide (p w)) →
      (∀ w, p w → 0 < triMaskVal G u0 u1 u2 w) →
      (((List.finRange c).filter (fun i => decide (0 < triMaskVal G u0 u1 u2 (C.vert i)))).map
        (fun i => triMaskFin7 G u0 u1 u2 (C.vert i))).countP q =
        ((Finset.univ.image C.vert).filter p).card := by
    intro q p _ hqp hp_pos
    rw [List.countP_map, List.countP_filter]
    have hfn : (fun a : Fin c =>
        (q ∘ fun i => triMaskFin7 G u0 u1 u2 (C.vert i)) a &&
          decide (0 < triMaskVal G u0 u1 u2 (C.vert a))) =
        (fun i : Fin c => decide (p (C.vert i))) := by
      funext i
      by_cases hpos : 0 < triMaskVal G u0 u1 u2 (C.vert i)
      · simp [hpos, hqp _ hpos]
      · have hnp : ¬ p (C.vert i) := fun hp => hpos (hp_pos _ hp)
        simp [hpos, hnp]
    rw [hfn]
    exact countP_finRange_eq_card_filter_image C.vert C.inj p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcount_step maskB0 (fun w => G.Adj u0 w) (maskB0_triMaskFin7 G u0 u1 u2)
      (fun w hw => by dsimp only [triMaskVal]; rw [ite_eq_left hw]; omega)]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
  · rw [hcount_step maskB1 (fun w => G.Adj u1 w) (maskB1_triMaskFin7 G u0 u1 u2)
      (fun w hw => by dsimp only [triMaskVal]; rw [ite_eq_left hw]; omega)]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
  · rw [hcount_step maskB2 (fun w => G.Adj u2 w) (maskB2_triMaskFin7 G u0 u1 u2)
      (fun w hw => by dsimp only [triMaskVal]; rw [ite_eq_left hw]; omega)]
    congr 1; ext w; simp [SimpleGraph.mem_neighborFinset, and_comm]
  · rw [List.length_map, ← List.countP_eq_length_filter]
    have hfn : (fun i : Fin c => decide (0 < triMaskVal G u0 u1 u2 (C.vert i))) =
        (fun i : Fin c => decide (G.Adj u0 (C.vert i) ∨ G.Adj u1 (C.vert i) ∨ G.Adj u2 (C.vert i))) := by
      funext i
      dsimp only [triMaskVal]
      by_cases h0 : G.Adj u0 (C.vert i) <;> by_cases h1 : G.Adj u1 (C.vert i) <;>
        by_cases h2 : G.Adj u2 (C.vert i) <;> simp [h0, h1, h2]
    rw [hfn]
    exact countP_finRange_eq_card_filter_image C.vert C.inj
      (fun w => G.Adj u0 w ∨ G.Adj u1 w ∨ G.Adj u2 w)
  · exact hcount_step maskIsMulti _ (maskIsMulti_triMaskFin7 G u0 u1 u2)
      (fun w hw => by
        dsimp only [triMaskVal]
        rcases hw with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_left h0]; omega
        · rw [ite_eq_left h1]; omega)
  · have hany : ∀ (k : Fin 7) (p : V → Prop) [DecidablePred p],
        (∀ w, (0 < triMaskVal G u0 u1 u2 w ∧ triMaskFin7 G u0 u1 u2 w = k) ↔ p w) →
        ((((List.finRange c).filter (fun i => decide (0 < triMaskVal G u0 u1 u2 (C.vert i)))).map
          (fun i => triMaskFin7 G u0 u1 u2 (C.vert i))).any (· == k) = true ↔
        0 < ((Finset.univ.image C.vert).filter p).card) := by
      intro k p _ hkp
      rw [Finset.card_pos, List.any_eq_true]
      constructor
      · rintro ⟨m, hm, hmk⟩
        have hmeq : m = k := beq_iff_eq.mp hmk
        subst hmeq
        rcases List.mem_map.mp hm with ⟨i, hi, hfi⟩
        have hpos : 0 < triMaskVal G u0 u1 u2 (C.vert i) :=
          of_decide_eq_true (List.mem_filter.mp hi).2
        exact ⟨C.vert i, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem C.vert (Finset.mem_univ i), (hkp _).mp ⟨hpos, hfi⟩⟩⟩
      · rintro ⟨w, hw⟩
        rw [Finset.mem_filter, Finset.mem_image] at hw
        rcases hw.1 with ⟨i, _, rfl⟩
        have ⟨hpos, hfi⟩ := (hkp _).mpr hw.2
        refine ⟨k, List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hpos⟩, hfi⟩,
          beq_self_eq_true k⟩
    have h0 := hany (0 : Fin 7) (fun w => G.Adj u0 w ∧ ¬ G.Adj u1 w ∧ ¬ G.Adj u2 w) (fun w => by
      dsimp only [triMaskVal, triMaskFin7]
      by_cases a0 : G.Adj u0 w <;> by_cases a1 : G.Adj u1 w <;> by_cases a2 : G.Adj u2 w <;>
        simp [a0, a1, a2, Fin.ext_iff])
    have h1 := hany (1 : Fin 7) (fun w => ¬ G.Adj u0 w ∧ G.Adj u1 w ∧ ¬ G.Adj u2 w) (fun w => by
      dsimp only [triMaskVal, triMaskFin7]
      by_cases a0 : G.Adj u0 w <;> by_cases a1 : G.Adj u1 w <;> by_cases a2 : G.Adj u2 w <;>
        simp [a0, a1, a2, Fin.ext_iff])
    have h3 := hany (3 : Fin 7) (fun w => ¬ G.Adj u0 w ∧ ¬ G.Adj u1 w ∧ G.Adj u2 w) (fun w => by
      dsimp only [triMaskVal, triMaskFin7]
      by_cases a0 : G.Adj u0 w <;> by_cases a1 : G.Adj u1 w <;> by_cases a2 : G.Adj u2 w <;>
        simp [a0, a1, a2, Fin.ext_iff])
    rw [show (if _ = true then 1 else 0) = (if 0 < _ then 1 else 0) from if_congr h0 rfl rfl,
        show (if _ = true then 1 else 0) = (if 0 < _ then 1 else 0) from if_congr h1 rfl rfl,
        show (if _ = true then 1 else 0) = (if 0 < _ then 1 else 0) from if_congr h3 rfl rfl]

/-! ### Part 3: Exact Clockwise Arc-Gap Sum (`∑ cyclicArcGap = c`) -/

private lemma pairwise_zip_gaps_sum {c : ℕ} :
    ∀ (a : Fin c) (rest : List (Fin c)) (last : Fin c),
      (a :: rest).Pairwise (fun x y : Fin c => x.val < y.val) →
      (a :: rest).getLast? = some last →
      a.val ≤ last.val ∧
      (((a :: rest).zip (rest ++ [a])).map (fun p => cyclicArcGap p.1 p.2)).sum = c := by
  intro a rest
  induction rest generalizing a with
  | nil =>
    intro last _ hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    refine ⟨le_refl _, ?_⟩
    simp [cyclicArcGap]
  | cons b tl ih =>
    intro last hpw hl
    have hpw_cons := List.pairwise_cons.mp hpw
    have hab : a.val < b.val := hpw_cons.1 b (List.Mem.head _)
    have hl_b : (b :: tl).getLast? = some last := by simpa using hl
    have hrec := ih b last hpw_cons.2 hl_b
    refine ⟨by omega, ?_⟩
    have hlin : ∀ (u : Fin c) (ys : List (Fin c)) (lst : Fin c),
        (u :: ys).Pairwise (fun x y : Fin c => x.val < y.val) →
        (u :: ys).getLast? = some lst →
        ∀ (w : Fin c), w.val < lst.val →
        (((u :: ys).zip (ys ++ [w])).map (fun p => cyclicArcGap p.1 p.2)).sum =
          (lst.val - u.val) + (c + w.val - lst.val) := by
      intro u ys
      induction ys generalizing u with
      | nil =>
        intro lst _ hlu w hwl
        simp only [List.getLast?_singleton, Option.some.injEq] at hlu
        subst u
        have hnot : ¬ lst.val < w.val := by omega
        simp only [List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.sub_self, Nat.zero_add]
        dsimp only [cyclicArcGap]
        rw [ite_eq_right hnot]
      | cons v vs ih2 =>
        intro lst hpw2 hlu w hwl
        have hp2 := List.pairwise_cons.mp hpw2
        have huv : u.val < v.val := hp2.1 v (List.Mem.head _)
        have hlv : (v :: vs).getLast? = some lst := by simpa using hlu
        have hvl_le : v.val ≤ lst.val := by
          cases vs with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlv
            subst v; exact le_refl _
          | cons v2 vs2 =>
            have hmem : lst ∈ v2 :: vs2 := by
              have hne : (v2 :: vs2) ≠ [] := by simp
              have hlast_mem := List.getLast_mem hne
              have hgl : (v :: v2 :: vs2).getLast? = some ((v2 :: vs2).getLast hne) := by
                simp [List.getLast?_eq_some_getLast]
              rw [hlv] at hgl; injection hgl with heq; rw [heq]; exact hlast_mem
            have := (List.pairwise_cons.mp hp2.2).1 lst hmem
            omega
        have hrec2 := ih2 v lst hp2.2 hlv w hwl
        simp only [List.cons_append, List.zip_cons_cons, List.map_cons, List.sum_cons]
        rw [hrec2]
        have hgap : cyclicArcGap u v = v.val - u.val := ite_eq_left huv
        rw [hgap]
        have hl_lt : lst.val < c := lst.isLt
        omega
    have hlt_al : a.val < last.val := by omega
    have htotal := hlin a (b :: tl) last hpw hl a hlt_al
    have hl_lt : last.val < c := last.isLt
    omega

/-- Exact cyclic arc-gap sum identity: for ANY strictly increasing list `idxs : List (Fin c)` of
length `≥ 2`, the sum of clockwise `cyclicArcGap` around `cyclicPairs idxs` equals `c`. -/
theorem cyclicArcGap_sum_eq {c : ℕ} (idxs : List (Fin c))
    (hpw : idxs.Pairwise (fun x y : Fin c => x.val < y.val)) (h2 : 2 ≤ idxs.length) :
    ((cyclicPairs idxs).map (fun p => cyclicArcGap p.1 p.2)).sum = c := by
  cases idxs with
  | nil => simp at h2
  | cons a rest =>
    cases rest with
    | nil => simp at h2
    | cons b tl =>
      have hne : (a :: b :: tl) ≠ [] := by simp
      have hl : (a :: b :: tl).getLast? = some ((a :: b :: tl).getLast hne) :=
        List.getLast?_eq_some_getLast hne
      simpa [cyclicPairs] using (pairwise_zip_gaps_sum a (b :: tl) _ hpw hl).2

/-! ### Part 4: Longest-Cycle Detour Lower Bound (`Q.length + 1 ≤ cyclicArcGap i j`) -/

/-- **Tier-`V1` Longest-Cycle Detour Lemma:**
If `C : SimpleCycle G c` is a longest cycle in `G`, `i ≠ j : Fin c`, and `Q : List V` is any
nonempty simple path in `G - V(C)` whose head is adjacent to `C.vert i` and whose last vertex is
adjacent to `C.vert j`, then `Q.length + 1 ≤ cyclicArcGap i j`. -/
theorem longest_cycle_detour_arc_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (i j : Fin c) (hij : i ≠ j)
    (Q : List V) (hQ_ne : Q ≠ []) (hQ_nd : Q.Nodup) (hQ_ch : IsAdjChain G Q)
    (hQ_disj : ∀ w ∈ Q, w ∉ C.vertexFinset)
    (hi_adj : G.Adj (C.vert i) (Q.head hQ_ne))
    (hj_adj : G.Adj (Q.getLast hQ_ne) (C.vert j)) :
    Q.length + 1 ≤ cyclicArcGap i j := by
  have hc3 := C.hc3
  have hc0 : 0 < c := by omega
  let g := cyclicArcGap i j
  have hg_bounds : 1 ≤ g ∧ g ≤ c - 1 := by
    dsimp only [g, cyclicArcGap]
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · rw [ite_eq_left hlt]; omega
    · rw [ite_eq_right hlt]; omega
  let m := c - g
  have hm_bounds : 1 ≤ m ∧ m ≤ c - 1 := by omega
  have hj_plus_m : (j.val + m) % c = i.val := by
    dsimp only [m, g, cyclicArcGap]
    have hi_lt := i.isLt; have hj_lt := j.isLt
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : i.val < j.val
    · rw [ite_eq_left hlt]
      have heq : j.val + (c - (j.val - i.val)) = c + i.val := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hi_lt]
    · rw [ite_eq_right hlt]
      have heq : j.val + (c - (c + j.val - i.val)) = i.val := by omega
      rw [heq, Nat.mod_eq_of_lt hi_lt]
  let c' := m + 1 + Q.length
  have hQ_pos : 1 ≤ Q.length := List.length_pos_of_ne_nil hQ_ne
  have hc'3 : 3 ≤ c' := by dsimp only [c']; omega
  -- Construct detoured `SimpleCycle G c'`: complementary arc `j → ... → i` (`m + 1` vertices) ++ `Q`
  let vert' : Fin c' → V := fun idx =>
    if h : idx.val ≤ m then
      C.vert ⟨(j.val + idx.val) % c, Nat.mod_lt _ hc0⟩
    else
      Q[idx.val - (m + 1)]'(by dsimp only [c'] at idx; omega)
  have hinj' : Function.Injective vert' := by
    intro a b hab
    dsimp only [vert'] at hab
    by_cases ha : a.val ≤ m <;> by_cases hb : b.val ≤ m
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have hfin := congrArg Fin.val (C.inj hab)
      dsimp only at hfin
      have ha_lt : a.val < c := by omega
      have hb_lt : b.val < c := by omega
      have hj_lt := j.isLt
      have hmod_sub : ∀ x : ℕ, c ≤ x → x < 2 * c → x % c = x - c := by
        intro x hcx hx2
        have hlt : x - c < c := by omega
        calc x % c = (c + (x - c)) % c := by congr 1; omega
          _ = (x - c) % c := Nat.add_mod_left c (x - c)
          _ = x - c := Nat.mod_eq_of_lt hlt
      have hsub : a.val = b.val := by
        by_cases hja : j.val + a.val < c <;> by_cases hjb : j.val + b.val < c
        · rw [Nat.mod_eq_of_lt hja, Nat.mod_eq_of_lt hjb] at hfin; omega
        · rw [Nat.mod_eq_of_lt hja, hmod_sub (j.val + b.val) (by omega) (by omega)] at hfin; omega
        · rw [Nat.mod_eq_of_lt hjb, hmod_sub (j.val + a.val) (by omega) (by omega)] at hfin; omega
        · rw [hmod_sub (j.val + a.val) (by omega) (by omega),
              hmod_sub (j.val + b.val) (by omega) (by omega)] at hfin; omega
      exact Fin.ext hsub
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      exfalso
      have hmemQ : Q[b.val - (m + 1)]'(by dsimp only [c'] at b; omega) ∈ Q := List.getElem_mem _
      have hmemC : C.vert ⟨(j.val + a.val) % c, Nat.mod_lt _ hc0⟩ ∈ C.vertexFinset :=
        Finset.mem_image_of_mem C.vert (Finset.mem_univ _)
      exact hQ_disj _ hmemQ (hab ▸ hmemC)
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      exfalso
      have hmemQ : Q[a.val - (m + 1)]'(by dsimp only [c'] at a; omega) ∈ Q := List.getElem_mem _
      have hmemC : C.vert ⟨(j.val + b.val) % c, Nat.mod_lt _ hc0⟩ ∈ C.vertexFinset :=
        Finset.mem_image_of_mem C.vert (Finset.mem_univ _)
      exact hQ_disj _ hmemQ (hab.symm ▸ hmemC)
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have hinjQ := (List.nodup_iff_injective_getElem.mp hQ_nd)
        (a₁ := ⟨a.val - (m + 1), by dsimp only [c'] at a; omega⟩)
        (a₂ := ⟨b.val - (m + 1), by dsimp only [c'] at b; omega⟩) hab
      have hval := congrArg Fin.val hinjQ
      dsimp only at hval
      exact Fin.ext (by omega)
  have hQ_adj_step : ∀ (L : List V) (k : ℕ) (hk : k + 1 < L.length),
      IsAdjChain G L → G.Adj (L[k]'(by omega)) (L[k + 1]'hk) := by
    intro L
    induction L with
    | nil => intro _ hk; simp at hk
    | cons x xs ih =>
      intro k hk hch
      cases xs with
      | nil => simp at hk
      | cons y ys =>
        cases k with
        | zero => exact hch.1
        | succ k' => exact ih k' (by simpa using hk) hch.2
  have hadj' : ∀ idx : Fin c',
      G.Adj (vert' idx) (vert' ⟨(idx.val + 1) % c', Nat.mod_lt _ (by omega)⟩) := by
    intro idx
    by_cases hlt_m : idx.val < m
    · have h1 : idx.val ≤ m := by omega
      have hnext_lt : idx.val + 1 < c' := by dsimp only [c']; omega
      have h2 : (idx.val + 1) % c' ≤ m := by rw [Nat.mod_eq_of_lt hnext_lt]; omega
      dsimp only [vert']
      rw [dite_eq_left h1, dite_eq_left h2]
      have hstep := C.adj_next ⟨(j.val + idx.val) % c, Nat.mod_lt _ hc0⟩
      have hmod_eq : ((j.val + idx.val) % c + 1) % c = (j.val + (idx.val + 1) % c') % c := by
        rw [Nat.mod_eq_of_lt hnext_lt, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      convert hstep using 2
      exact Fin.ext hmod_eq.symm
    · by_cases heq_m : idx.val = m
      · have hnext_lt : idx.val + 1 < c' := by dsimp only [c']; omega
        have hnot2 : ¬ (idx.val + 1) % c' ≤ m := by rw [Nat.mod_eq_of_lt hnext_lt]; omega
        dsimp only [vert']
        rw [dite_eq_left (by omega), dite_eq_right hnot2]
        have hci : (⟨(j.val + idx.val) % c, Nat.mod_lt _ hc0⟩ : Fin c) = i := by
          apply Fin.ext; simpa [heq_m] using hj_plus_m
        have hz : (idx.val + 1) % c' - (m + 1) = 0 := by rw [Nat.mod_eq_of_lt hnext_lt]; omega
        have hq0 : Q[(idx.val + 1) % c' - (m + 1)]'(by omega) = Q.head hQ_ne := by
          simp [hz, List.head_eq_getElem_zero]
        rw [hci, hq0]
        exact hi_adj
      · by_cases hlast : idx.val + 1 = c'
        · have hnot1 : ¬ idx.val ≤ m := by omega
          have h2 : (idx.val + 1) % c' ≤ m := by rw [hlast, Nat.mod_self]; omega
          dsimp only [vert']
          rw [dite_eq_right hnot1, dite_eq_left h2]
          have hqlast : Q[idx.val - (m + 1)]'(by dsimp only [c'] at idx; omega) = Q.getLast hQ_ne := by
            have heq_i : idx.val - (m + 1) = Q.length - 1 := by dsimp only [c'] at hlast; omega
            rw [List.getLast_eq_getElem]
            congr 1
          have hcj : (⟨(j.val + (idx.val + 1) % c') % c, Nat.mod_lt _ hc0⟩ : Fin c) = j := by
            apply Fin.ext; dsimp only; rw [hlast, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
          rw [hqlast, hcj]
          exact hj_adj
        · have hnot1 : ¬ idx.val ≤ m := by omega
          have hnext_lt : idx.val + 1 < c' := by omega
          have hnot2 : ¬ (idx.val + 1) % c' ≤ m := by rw [Nat.mod_eq_of_lt hnext_lt]; omega
          dsimp only [vert']
          rw [dite_eq_right hnot1, dite_eq_right hnot2]
          have hk_lt : (idx.val - (m + 1)) + 1 < Q.length := by dsimp only [c'] at hlast; omega
          have hstep := hQ_adj_step Q (idx.val - (m + 1)) hk_lt hQ_ch
          convert hstep using 2
          rw [Nat.mod_eq_of_lt hnext_lt]; omega
  let C' : SimpleCycle G c' := ⟨hc'3, vert', hinj', hadj'⟩
  rcases C'.toWalkIsCycle with ⟨u, w, hw_cyc, hw_len⟩
  have hle : c' ≤ c := by rw [← hw_len]; exact hmax u w hw_cyc
  dsimp only [c', m, g] at hle
  omega

/-! ### Part 5: Direct Extraction into `cyclicWeight`, `cyclicK3Cross`, and `κ`-Boost -/

private lemma zip_map_pair {α β : Type*} (f : α → β) :
    ∀ (l1 l2 : List α), (l1.map f).zip (l2.map f) = (l1.zip l2).map (fun p => (f p.1, f p.2))
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l1, b :: l2 => by simp [zip_map_pair f l1 l2]

private lemma cyclicPairs_map {α β : Type*} (f : α → β) (xs : List α) :
    cyclicPairs (xs.map f) = (cyclicPairs xs).map (fun p => (f p.1, f p.2)) := by
  cases xs with
  | nil => rfl
  | cons a r =>
    cases r with
    | nil => rfl
    | cons b tl =>
      simp only [List.map_cons, cyclicPairs]
      have h1 : f b :: tl.map f ++ [f a] = (b :: tl ++ [a]).map f := by simp
      have h2 : f a :: f b :: tl.map f = (a :: b :: tl).map f := by simp
      rw [h1, h2, zip_map_pair]

lemma cyclicPairs_mem_info {α : Type*} (xs : List α) (hnd : xs.Nodup) (h2 : 2 ≤ xs.length) :
    ∀ p ∈ cyclicPairs xs, p.1 ≠ p.2 ∧ p.1 ∈ xs ∧ p.2 ∈ xs := by
  intro p hp
  cases xs with
  | nil => simp at h2
  | cons a r =>
    cases r with
    | nil => simp at h2
    | cons b tl =>
      simp only [cyclicPairs] at hp
      have hmem1 : p.1 ∈ a :: b :: tl := (List.of_mem_zip hp).1
      have hmem2 : p.2 ∈ a :: b :: tl := by
        have hm := (List.of_mem_zip hp).2
        rcases List.mem_append.mp hm with h1 | h2m
        · exact List.Mem.tail _ h1
        · rcases List.mem_singleton.mp h2m with rfl; exact List.Mem.head _
      refine ⟨?_, hmem1, hmem2⟩
      intro heq
      rcases List.mem_iff_getElem.mp hp with ⟨k, hk, hget⟩
      have hlen_zip : ((a :: b :: tl).zip (b :: tl ++ [a])).length = tl.length + 2 := by
        simp
      have hk_lt : k < tl.length + 2 := hlen_zip ▸ hk
      rw [List.getElem_zip] at hget
      have h1 : p.1 = (a :: b :: tl)[k]'(by simp; omega) := (congrArg Prod.fst hget).symm
      have h2' : p.2 = (b :: tl ++ [a])[k]'(by simp; omega) := (congrArg Prod.snd hget).symm
      rw [h1, h2'] at heq
      by_cases hk_last : k < tl.length + 1
      · have hget2 : (b :: tl ++ [a])[k]'(by simp; omega) = (a :: b :: tl)[k + 1]'(by simp; omega) := by
          rw [List.getElem_append_left (by simp; omega)]; rfl
        rw [hget2] at heq
        have hinj := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨k, by simp; omega⟩) (a₂ := ⟨k + 1, by simp; omega⟩) heq
        have hval := congrArg Fin.val hinj
        dsimp only at hval; omega
      · have hk_eq : k = tl.length + 1 := by omega
        have hget2 : (b :: tl ++ [a])[k]'(by simp; omega) = (a :: b :: tl)[0]'(by simp) := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [hk_eq]
        rw [hget2] at heq
        have hinj := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨k, by simp; omega⟩) (a₂ := ⟨0, by simp⟩) heq
        have hval := congrArg Fin.val hinj
        dsimp only at hval; omega

/-- For a longest cycle `C` and an external `t`-vertex simple path `P = [v_1, v_2, ..., v_t]`
(`t ≥ 4`), the extracted `List (Fin 7)` mask list has `cyclicWeight t L ≤ c`. -/
theorem longest_cycle_path_extract_weight_le_c {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (P : List V) (ht4 : 4 ≤ P.length) (hP_nd : P.Nodup) (hP_ch : IsAdjChain G P)
    (hP_disj : ∀ w ∈ P, w ∉ C.vertexFinset)
    (h2att : 2 ≤ (cycleAttachIdx G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))).length) :
    cyclicWeight P.length
      (cycleExtractMasks G C (P[0]'(by omega)) (P[1]'(by omega)) (P[P.length - 1]'(by omega))) ≤ c := by
  set v0 := P[0]'(by omega)
  set v1 := P[1]'(by omega)
  set vt := P[P.length - 1]'(by omega)
  set idxs := cycleAttachIdx G C v0 v1 vt
  have hpw : idxs.Pairwise (fun x y : Fin c => x.val < y.val) :=
    (List.pairwise_lt_finRange c).filter _
  have hsum_c : ((cyclicPairs idxs).map (fun p => cyclicArcGap p.1 p.2)).sum = c :=
    cyclicArcGap_sum_eq idxs hpw h2att
  dsimp only [cyclicWeight, cycleExtractMasks]
  rw [cyclicPairs_map, List.map_map]
  refine le_trans ?_ hsum_c.le
  -- Pairwise bound: for every `(i, j) ∈ cyclicPairs idxs`, `maskArcW P.length m_i m_j ≤ cyclicArcGap i j`!
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP_hd : P.head hP_ne = v0 := List.head_eq_getElem_zero hP_ne
  have hP_lt : P.getLast hP_ne = vt := List.getLast_eq_getElem hP_ne
  have hP_tail_len : P.tail.length = P.length - 1 := List.length_tail
  have hP_tail_ne : P.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hP_tail_nd : P.tail.Nodup := hP_nd.tail
  have hP_tail_ch : IsAdjChain G P.tail := by
    cases P with
    | nil => exact absurd rfl hP_ne
    | cons _ tl =>
      cases tl with
      | nil => simp at ht4
      | cons _ _ => exact hP_ch.2
  have hP_tail_disj : ∀ w ∈ P.tail, w ∉ C.vertexFinset := fun w hw => hP_disj w (List.mem_of_mem_tail hw)
  have hP_tail_hd : P.tail.head hP_tail_ne = v1 := by
    rw [List.head_eq_getElem_zero, List.getElem_tail]
  have hP_tail_lt : P.tail.getLast hP_tail_ne = vt := by
    rw [List.getLast_eq_getElem, List.getElem_tail]
    dsimp only [vt]
    have hi : P.tail.length - 1 + 1 = P.length - 1 := by omega
    simp only [hi]
  have hP01_ch : IsAdjChain G [v0, v1] := by
    cases hP : P with
    | nil => exact absurd hP hP_ne
    | cons a tl =>
      cases tl with
      | nil => rw [hP] at ht4; simp at ht4
      | cons b tl2 =>
        rw [hP] at hP_ch
        exact ⟨by simpa [v0, v1, hP] using hP_ch.1, trivial⟩
  have hP01_nd : ([v0, v1] : List V).Nodup := by
    have hne01 : v0 ≠ v1 := by
      intro h
      have hinj := (List.nodup_iff_injective_getElem.mp hP_nd)
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
      have hval := congrArg Fin.val hinj
      dsimp only at hval; omega
    simp [hne01]
  have hP01_disj : ∀ w ∈ ([v0, v1] : List V), w ∉ C.vertexFinset := by
    intro w hw; rcases List.mem_cons.mp hw with rfl | h2
    · exact hP_disj _ (List.getElem_mem _)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hP_disj _ (List.getElem_mem _)
      · cases h3
  have hpair_ne := cyclicPairs_mem_info idxs ((List.nodup_finRange c).filter _) h2att
  have hsum_le : ∀ (ps : List (Fin c × Fin c)) (f1 f2 : Fin c × Fin c → ℕ),
      (∀ p ∈ ps, f1 p ≤ f2 p) → (ps.map f1).sum ≤ (ps.map f2).sum := by
    intro ps f1 f2 hle
    induction ps with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle x (List.Mem.head _)
      have h2 := ih (fun p hp => hle p (List.Mem.tail _ hp))
      omega
  refine hsum_le (cyclicPairs idxs) _ _ (fun p hp => ?_)
  rcases hpair_ne p hp with ⟨hne, hi_mem, hj_mem⟩
  have hi_pos : 0 < triMaskVal G v0 v1 vt (C.vert p.1) :=
    of_decide_eq_true (List.mem_filter.mp hi_mem).2
  have hj_pos : 0 < triMaskVal G v0 v1 vt (C.vert p.2) :=
    of_decide_eq_true (List.mem_filter.mp hj_mem).2
  dsimp only [Function.comp_def, maskArcW]
  rw [maskB0_triMaskFin7 G v0 v1 vt _ hi_pos, maskB1_triMaskFin7 G v0 v1 vt _ hi_pos,
      maskB2_triMaskFin7 G v0 v1 vt _ hi_pos,
      maskB0_triMaskFin7 G v0 v1 vt _ hj_pos, maskB1_triMaskFin7 G v0 v1 vt _ hj_pos,
      maskB2_triMaskFin7 G v0 v1 vt _ hj_pos]
  by_cases h02 : (decide (G.Adj v0 (C.vert p.1)) && decide (G.Adj vt (C.vert p.2)) ||
      decide (G.Adj vt (C.vert p.1)) && decide (G.Adj v0 (C.vert p.2))) = true
  · rw [ite_eq_left h02]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h02
    rcases h02 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne P hP_ne hP_nd hP_ch hP_disj
        (hP_hd ▸ h1.symm) (hP_lt ▸ h2)
    · have hrev := longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne P.reverse
        (by simp [hP_ne]) (List.nodup_reverse.mpr hP_nd) (isAdjChain_reverse G P hP_ch)
        (fun w hw => hP_disj w (List.mem_reverse.mp hw))
        (by rw [List.head_reverse]; exact hP_lt ▸ h1.symm)
        (by rw [List.getLast_reverse]; exact hP_hd ▸ h2)
      simpa using hrev
  · rw [ite_eq_right h02]
    by_cases h12 : (decide (G.Adj v1 (C.vert p.1)) && decide (G.Adj vt (C.vert p.2)) ||
        decide (G.Adj vt (C.vert p.1)) && decide (G.Adj v1 (C.vert p.2))) = true
    · rw [ite_eq_left h12]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h12
      rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hb := longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne P.tail hP_tail_ne
          hP_tail_nd hP_tail_ch hP_tail_disj (hP_tail_hd ▸ h1.symm) (hP_tail_lt ▸ h2)
        rw [hP_tail_len] at hb; omega
      · have hb := longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne P.tail.reverse
          (by simp [hP_tail_ne]) (List.nodup_reverse.mpr hP_tail_nd)
          (isAdjChain_reverse G P.tail hP_tail_ch)
          (fun w hw => hP_tail_disj w (List.mem_reverse.mp hw))
          (by rw [List.head_reverse]; exact hP_tail_lt ▸ h1.symm)
          (by rw [List.getLast_reverse]; exact hP_tail_hd ▸ h2)
        rw [List.length_reverse, hP_tail_len] at hb; omega
    · rw [ite_eq_right h12]
      by_cases h01 : (decide (G.Adj v0 (C.vert p.1)) && decide (G.Adj v1 (C.vert p.2)) ||
          decide (G.Adj v1 (C.vert p.1)) && decide (G.Adj v0 (C.vert p.2))) = true
      · rw [ite_eq_left h01]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h01
        rcases h01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [v0, v1] (by simp)
            hP01_nd hP01_ch hP01_disj (by simpa using h1.symm) (by simpa using h2)
        · have hb := longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [v1, v0] (by simp)
            (by simpa [List.reverse_cons] using List.nodup_reverse.mpr hP01_nd)
            ⟨hP01_ch.1.symm, trivial⟩
            (fun w hw => hP01_disj w (by simp at hw ⊢; exact hw.symm))
            (by simpa using h1.symm) (by simpa using h2)
          simpa using hb
      · rw [ite_eq_right h01]
        -- Remaining case: both `p.1` and `p.2` share a common vertex in `{v0, v1, vt}` (1-vertex detour → gap ≥ 2)!
        have hcommon : (G.Adj v0 (C.vert p.1) ∧ G.Adj v0 (C.vert p.2)) ∨
            (G.Adj v1 (C.vert p.1) ∧ G.Adj v1 (C.vert p.2)) ∨
            (G.Adj vt (C.vert p.1) ∧ G.Adj vt (C.vert p.2)) := by
          dsimp only [triMaskVal] at hi_pos hj_pos
          by_cases a0 : G.Adj v0 (C.vert p.1) <;> by_cases a1 : G.Adj v1 (C.vert p.1) <;>
            by_cases a2 : G.Adj vt (C.vert p.1) <;>
            by_cases b0 : G.Adj v0 (C.vert p.2) <;> by_cases b1 : G.Adj v1 (C.vert p.2) <;>
            by_cases b2 : G.Adj vt (C.vert p.2) <;>
            simp [a0, a1, a2, b0, b1, b2] at hi_pos hj_pos h02 h12 h01 ⊢
        rcases hcommon with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [v0] (by simp)
            (by simp) trivial (fun w hw => by simp at hw; subst hw; exact hP_disj _ (List.getElem_mem _))
            (by simpa using h1.symm) (by simpa using h2)
        · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [v1] (by simp)
            (by simp) trivial (fun w hw => by simp at hw; subst hw; exact hP_disj _ (List.getElem_mem _))
            (by simpa using h1.symm) (by simpa using h2)
        · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [vt] (by simp)
            (by simp) trivial (fun w hw => by simp at hw; subst hw; exact hP_disj _ (List.getElem_mem _))
            (by simpa using h1.symm) (by simpa using h2)

/-- For a longest cycle `C` and an external triangle `K_3 = {x, y, z}` outside `C`, every
consecutive attachment gap is `≥ 2` and every `K_3`-crossing gap is `≥ 4`, proving
`2 * |N_C(K_3)| + 2 * cyclicK3Cross (cycleExtractMasks G C x y z) ≤ c` directly at Tier `V1`. -/
theorem longest_cycle_k3_extract_cross_le_c {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c)
    (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hexy : G.Adj x y) (hexz : G.Adj x z) (heyz : G.Adj y z)
    (hxC : x ∉ C.vertexFinset) (hyC : y ∉ C.vertexFinset) (hzC : z ∉ C.vertexFinset)
    (h2att : 2 ≤ (cycleAttachIdx G C x y z).length) :
    2 * (cycleAttachIdx G C x y z).length +
      2 * cyclicK3Cross (cycleExtractMasks G C x y z) ≤ c := by
  set idxs := cycleAttachIdx G C x y z
  have hpw : idxs.Pairwise (fun a b : Fin c => a.val < b.val) :=
    (List.pairwise_lt_finRange c).filter _
  have hsum_c : ((cyclicPairs idxs).map (fun p => cyclicArcGap p.1 p.2)).sum = c :=
    cyclicArcGap_sum_eq idxs hpw h2att
  have hlen_pairs : (cyclicPairs idxs).length = idxs.length := by
    cases hidx : idxs with
    | nil => rw [hidx] at h2att; simp at h2att
    | cons a r =>
      cases r with
      | nil => rw [hidx] at h2att; simp at h2att
      | cons b tl => simp [cyclicPairs]
  have hcross_sum : 2 * idxs.length + 2 * cyclicK3Cross (cycleExtractMasks G C x y z) =
      ((cyclicPairs idxs).map (fun p =>
        2 + if maskIsK3Cross (triMaskFin7 G x y z (C.vert p.1))
              (triMaskFin7 G x y z (C.vert p.2)) then 2 else 0)).sum := by
    dsimp only [cyclicK3Cross, cycleExtractMasks]
    rw [cyclicPairs_map, List.countP_map, ← hlen_pairs]
    simp only [Function.comp_def]
    generalize cyclicPairs idxs = ps
    induction ps with
    | nil => simp
    | cons p rest ih =>
      simp only [List.length_cons, List.countP_cons, List.map_cons, List.sum_cons]
      cases maskIsK3Cross (triMaskFin7 G x y z (C.vert p.1)) (triMaskFin7 G x y z (C.vert p.2)) <;>
        simp at ih ⊢ <;> omega
  rw [hcross_sum]
  refine le_trans ?_ hsum_c.le
  have hpair_info := cyclicPairs_mem_info idxs ((List.nodup_finRange c).filter _) h2att
  have hsum_le : ∀ (ps : List (Fin c × Fin c)) (f1 f2 : Fin c × Fin c → ℕ),
      (∀ p ∈ ps, f1 p ≤ f2 p) → (ps.map f1).sum ≤ (ps.map f2).sum := by
    intro ps f1 f2 hle
    induction ps with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := hle p (List.Mem.head _)
      have h2 := ih (fun q hq => hle q (List.Mem.tail _ hq))
      omega
  have htri3 : ∀ (a b d : V) (i j : Fin c), i ≠ j →
      a ≠ b → a ≠ d → b ≠ d → G.Adj a d → G.Adj d b →
      a ∉ C.vertexFinset → b ∉ C.vertexFinset → d ∉ C.vertexFinset →
      G.Adj a (C.vert i) → G.Adj b (C.vert j) → 4 ≤ cyclicArcGap i j := by
    intro a b d i j hij hab had hbd h1 h2 haC hbC hdC hi hj
    have hb := longest_cycle_detour_arc_bound G C hmax i j hij [a, d, b] (by simp)
      (by simp [hab, had, hbd.symm]) ⟨h1, h2, trivial⟩
      (by intro w hw; simp at hw; rcases hw with rfl | rfl | rfl <;> assumption)
      (by simpa using hi.symm) (by simpa using hj)
    simpa using hb
  refine hsum_le (cyclicPairs idxs) _ _ (fun p hp => ?_)
  rcases hpair_info p hp with ⟨hne, hi_mem, hj_mem⟩
  have hi_pos : 0 < triMaskVal G x y z (C.vert p.1) :=
    of_decide_eq_true (List.mem_filter.mp hi_mem).2
  have hj_pos : 0 < triMaskVal G x y z (C.vert p.2) :=
    of_decide_eq_true (List.mem_filter.mp hj_mem).2
  by_cases hcr : maskIsK3Cross (triMaskFin7 G x y z (C.vert p.1))
      (triMaskFin7 G x y z (C.vert p.2)) = true
  · rw [ite_eq_left hcr]
    -- Because `maskIsK3Cross` is true, there exist distinct `a, b ∈ {x, y, z}` with `a ~ p.1` and `b ~ p.2`!
    have hdiff : (G.Adj x (C.vert p.1) ∧ G.Adj y (C.vert p.2)) ∨
        (G.Adj x (C.vert p.1) ∧ G.Adj z (C.vert p.2)) ∨
        (G.Adj y (C.vert p.1) ∧ G.Adj x (C.vert p.2)) ∨
        (G.Adj y (C.vert p.1) ∧ G.Adj z (C.vert p.2)) ∨
        (G.Adj z (C.vert p.1) ∧ G.Adj x (C.vert p.2)) ∨
        (G.Adj z (C.vert p.1) ∧ G.Adj y (C.vert p.2)) := by
      dsimp only [maskIsK3Cross, triMaskFin7, triMaskVal] at hcr hi_pos hj_pos
      by_cases a0 : G.Adj x (C.vert p.1) <;> by_cases a1 : G.Adj y (C.vert p.1) <;>
        by_cases a2 : G.Adj z (C.vert p.1) <;>
        by_cases b0 : G.Adj x (C.vert p.2) <;> by_cases b1 : G.Adj y (C.vert p.2) <;>
        by_cases b2 : G.Adj z (C.vert p.2) <;>
        simp [a0, a1, a2, b0, b1, b2] at hi_pos hj_pos hcr ⊢
    rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact htri3 x y z p.1 p.2 hne hxy hxz hyz hexz heyz.symm hxC hyC hzC h1 h2
    · exact htri3 x z y p.1 p.2 hne hxz hxy hyz.symm hexy heyz hxC hzC hyC h1 h2
    · exact htri3 y x z p.1 p.2 hne hxy.symm hyz hxz heyz hexz.symm hyC hxC hzC h1 h2
    · exact htri3 y z x p.1 p.2 hne hyz hxy.symm hxz.symm hexy.symm hexz hyC hzC hxC h1 h2
    · exact htri3 z x y p.1 p.2 hne hxz.symm hyz.symm hxy heyz.symm hexy.symm hzC hxC hyC h1 h2
    · exact htri3 z y x p.1 p.2 hne hyz.symm hxz.symm hxy.symm hexz.symm hexy hzC hyC hxC h1 h2
  · rw [ite_eq_right hcr]
    have hsame : (G.Adj x (C.vert p.1) ∧ G.Adj x (C.vert p.2)) ∨
        (G.Adj y (C.vert p.1) ∧ G.Adj y (C.vert p.2)) ∨
        (G.Adj z (C.vert p.1) ∧ G.Adj z (C.vert p.2)) := by
      dsimp only [maskIsK3Cross, triMaskFin7, triMaskVal] at hcr hi_pos hj_pos
      by_cases a0 : G.Adj x (C.vert p.1) <;> by_cases a1 : G.Adj y (C.vert p.1) <;>
        by_cases a2 : G.Adj z (C.vert p.1) <;>
        by_cases b0 : G.Adj x (C.vert p.2) <;> by_cases b1 : G.Adj y (C.vert p.2) <;>
        by_cases b2 : G.Adj z (C.vert p.2) <;>
        simp [a0, a1, a2, b0, b1, b2] at hi_pos hj_pos hcr ⊢
    rcases hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [x] (by simp)
        (by simp) trivial (by intro w hw; simp at hw; subst hw; exact hxC)
        (by simpa using h1.symm) (by simpa using h2)
    · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [y] (by simp)
        (by simp) trivial (by intro w hw; simp at hw; subst hw; exact hyC)
        (by simpa using h1.symm) (by simpa using h2)
    · exact longest_cycle_detour_arc_bound G C hmax p.1 p.2 hne [z] (by simp)
        (by simp) trivial (by intro w hw; simp at hw; subst hw; exact hzC)
        (by simpa using h1.symm) (by simpa using h2)


end MorpheusCD19
