-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Mathlib.Tactic.Ring

/-!
# Kelmans Transformation (Edge Shifting) on Simple Graphs

This file defines the Kelmans transformation (also known as the Kelmans edge shift) `G.kelmans u v`
on a `SimpleGraph V` and proves its core structural, dual, connectivity, clique/independence, and
finite degree-potential properties.

Given a graph `G` and vertices `u, v : V`, `G.kelmans u v` transfers every edge `u - w` with
`w ≠ v` and `¬ G.Adj v w` to `v - w`, while keeping all other adjacencies unchanged. Equivalently,
outside `{u, v}`, `u` retains the common neighborhood `N(u) ∩ N(v)`, `v` acquires the union
`N(u) ∪ N(v)`, and the `u - v` adjacency itself is preserved.

## Main definitions

* `SimpleGraph.kelmans`: The Kelmans transformation `G.kelmans u v`.
* `SimpleGraph.Iso.kelmansSwap`: The canonical graph isomorphism `G.kelmans u v ≃g G.kelmans v u`.

## Main results

* `SimpleGraph.kelmans_idem`: Idempotence `(G.kelmans u v).kelmans u v = G.kelmans u v`.
* `SimpleGraph.kelmans_mono`: Monotonicity with respect to subgraph inclusion.
* `SimpleGraph.kelmans_compl`: Complement duality `(Gᶜ).kelmans u v = (G.kelmans v u)ᶜ`.
* `SimpleGraph.kelmans_eq_self_iff`: Fixed-point characterization via neighborhood nesting.
* `SimpleGraph.Connected.kelmans_iff`: Exact connectivity characterization after a Kelmans shift.
* `SimpleGraph.CliqueFree.of_kelmans` / `SimpleGraph.cliqueNum_le_kelmans`: Clique-number
  monotonicity `G.cliqueNum ≤ (G.kelmans u v).cliqueNum`.
* `SimpleGraph.indepNum_le_kelmans`: Dual independence-number monotonicity via complement duality.
* `SimpleGraph.card_edgeFinset_kelmans`: Exact preservation of edge count.
* `SimpleGraph.sum_sq_degrees_kelmans`: Exact quadratic degree-potential increase
  `∑ w, (G.kelmans u v).degree w ^ 2 = ∑ w, G.degree w ^ 2 + 2 * #A * #B`.

## References

* [A. K. Kelmans, *On graphs with randomly deleted edges*, Acta Math. Acad. Sci. Hungar. 37
  (1981), 77–88]
* [P. Csikvári, *On a conjecture of V. Nikiforov*, Discrete Math. 309 (2009), 4522–4526]
* [B. Li and B. Ning, *A strengthening of Erdős–Gallai Theorem and proof of Woodall's conjecture*,
  J. Combin. Theory Ser. B 146 (2021), 76–95]
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} (G H : SimpleGraph V) (u v : V)

/-- The Kelmans transformation `G.kelmans u v` transfers private neighbors of `u` (vertices
adjacent to `u` but neither equal nor adjacent to `v`) to `v`, preserving all other edges. -/
def kelmans (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
    ((a = u ∧ G.Adj u b ∧ (b = v ∨ G.Adj v b)) ∨
     (b = u ∧ G.Adj u a ∧ (a = v ∨ G.Adj v a)) ∨
     (a = v ∧ b ≠ u ∧ (G.Adj v b ∨ G.Adj u b)) ∨
     (b = v ∧ a ≠ u ∧ (G.Adj v a ∨ G.Adj u a)) ∨
     (a ≠ u ∧ b ≠ u ∧ a ≠ v ∧ b ≠ v ∧ G.Adj a b))
  symm := ⟨by
    rintro a b ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h | ⟨h1, h2, h3, h4, hadj⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h4, h3, hadj.symm⟩)))⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelKelmans [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (G.kelmans u v).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-! ### Adjacency and Basic Algebraic Properties -/

@[simp]
theorem kelmans_adj_left_right : (G.kelmans u v).Adj u v ↔ G.Adj u v := by
  constructor
  · rintro ⟨hne, ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩⟩
    · exact h
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · exact (h rfl).elim
    · exact (h rfl).elim
  · intro huv
    exact ⟨huv.ne, Or.inl ⟨rfl, huv, Or.inl rfl⟩⟩

@[simp]
theorem kelmans_adj_right_left : (G.kelmans u v).Adj v u ↔ G.Adj v u := by
  rw [adj_comm, kelmans_adj_left_right, adj_comm]

theorem kelmans_adj_left_iff {w : V} (hwv : w ≠ v) :
    (G.kelmans u v).Adj u w ↔ G.Adj u w ∧ G.Adj v w := by
  constructor
  · rintro ⟨hne, ⟨_, huw, rfl | hvw⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact (hwv rfl).elim
    · exact ⟨huw, hvw⟩
    · exact (hne h.symm).elim
    · exact ⟨by simpa [h] using h.symm ▸ (by simp_all), by simp_all⟩
    · exact (hwv h).elim
    · exact (h rfl).elim
  · rintro ⟨huw, hvw⟩
    exact ⟨huw.ne, Or.inl ⟨rfl, huw, Or.inr hvw⟩⟩

theorem kelmans_adj_right_iff {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.kelmans u v).Adj v w ↔ G.Adj v w ∨ G.Adj u w := by
  constructor
  · rintro ⟨_, ⟨hvu, h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩⟩
    · exact Or.inl (hvu ▸ h)
    · exact (hwu h).elim
    · exact h
    · exact (hwv h).elim
    · exact (h rfl).elim
  · intro h
    exact ⟨hwv.symm, Or.inr (Or.inr (Or.inl ⟨rfl, hwu, h⟩))⟩

theorem kelmans_adj_of_ne {a b : V} (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (G.kelmans u v).Adj a b ↔ G.Adj a b := by
  constructor
  · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, hadj⟩⟩
    · exact (hau h).elim
    · exact (hbu h).elim
    · exact (hav h).elim
    · exact (hbv h).elim
    · exact hadj
  · intro hab
    exact ⟨hab.ne, Or.inr (Or.inr (Or.inr (Or.inr ⟨hau, hbu, hav, hbv, hab⟩)))⟩

@[simp]
theorem kelmans_self : G.kelmans u u = G := by
  ext a b
  by_cases hau : a = u <;> by_cases hbu : b = u
  · subst hau hbu; simp
  · subst hau; simp [kelmans_adj_left_iff G a a hbu]
  · subst hbu
    rw [adj_comm, G.adj_comm, kelmans_adj_left_iff G b b hau]
    simp
  · exact kelmans_adj_of_ne G u u hau hau hbu hbu

@[simp]
theorem kelmans_bot : (⊥ : SimpleGraph V).kelmans u v = ⊥ := by
  ext a b
  simp only [bot_adj, iff_false]
  rintro ⟨_, ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩ | ⟨_, _, _, _, h⟩⟩ <;> exact h

@[simp]
theorem kelmans_top : (⊤ : SimpleGraph V).kelmans u v = ⊤ := by
  ext a b
  simp only [top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  by_cases hau : a = u
  · refine Or.inl ⟨hau, hau ▸ hne, ?_⟩
    by_cases hbv : b = v
    · exact Or.inl hbv
    · exact Or.inr (Ne.symm hbv)
  · by_cases hbu : b = u
    · exact Or.inr (Or.inl ⟨hbu, hbu ▸ hne.symm,
        by by_cases hav : a = v; exacts [Or.inl hav, Or.inr (Ne.symm hav)]⟩)
    · by_cases hav : a = v
      · exact Or.inr (Or.inr (Or.inl ⟨hav, hbu, Or.inl (hav ▸ hne)⟩))
      · by_cases hbv : b = v
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbv, hau, Or.inl (hbv ▸ hne.symm)⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hau, hbu, hav, hbv, hne⟩)))

theorem kelmans_mono {G H : SimpleGraph V} (h : G ≤ H) : G.kelmans u v ≤ H.kelmans u v := by
  rintro a b ⟨hne, h'⟩
  refine ⟨hne, ?_⟩
  rcases h' with ⟨ha, hu, hv⟩ | ⟨hb, hu, hv⟩ | ⟨ha, hb, h1 | h1⟩ | ⟨hb, ha, h1 | h1⟩ |
      ⟨h1, h2, h3, h4, hadj⟩
  · exact Or.inl ⟨ha, h hu, hv.imp_right (h ·)⟩
  · exact Or.inr (Or.inl ⟨hb, h hu, hv.imp_right (h ·)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, Or.inl (h h1)⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, Or.inr (h h1)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha, Or.inl (h h1)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb, ha, Or.inr (h h1)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h hadj⟩)))

/-! ### Neighborhood Nesting, Idempotence, Complement Duality, and Swap Isomorphism -/

/-- After a Kelmans shift `G.kelmans u v`, every neighbor of `u` other than `v` is also a
neighbor of `v`. -/
theorem neighborSet_kelmans_sdiff_subset :
    (G.kelmans u v).neighborSet u \ {v} ⊆ (G.kelmans u v).neighborSet v := by
  intro w ⟨hwu, hwv⟩
  rw [mem_neighborSet] at hwu ⊢
  have hwne_u : w ≠ u := hwu.ne.symm
  rw [kelmans_adj_left_iff G u v hwv] at hwu
  rw [kelmans_adj_right_iff G u v hwne_u hwv]
  exact Or.inl hwu.2

theorem kelmans_eq_self_iff : G.kelmans u v = G ↔ G.neighborSet u \ {v} ⊆ G.neighborSet v := by
  constructor
  · intro h
    rw [← h]
    exact neighborSet_kelmans_sdiff_subset G u v
  · intro hsub
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hau : a = u
      · subst hau
        by_cases hbv : b = v
        · subst hbv; exact kelmans_adj_left_right G a b
        · rw [kelmans_adj_left_iff G a v hbv]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub ⟨h, hbv⟩⟩⟩
      · by_cases hbu : b = u
        · subst hbu
          rw [adj_comm, G.adj_comm]
          by_cases hav : a = v
          · subst hav; exact kelmans_adj_left_right G b a
          · rw [kelmans_adj_left_iff G b v hav]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub ⟨h, hav⟩⟩⟩
        · by_cases hav : a = v
          · subst hav
            rw [kelmans_adj_right_iff G u a hbu (Ne.symm hab)]
            exact ⟨fun h ↦ h.elim id (fun hub ↦ hsub ⟨hub, Ne.symm hab⟩), Or.inl⟩
          · by_cases hbv : b = v
            · subst hbv
              rw [adj_comm, G.adj_comm, kelmans_adj_right_iff G u b hau hab]
              exact ⟨fun h ↦ h.elim id (fun hua ↦ hsub ⟨hua, hab⟩), Or.inl⟩
            · exact kelmans_adj_of_ne G u v hau hav hbu hbv

@[simp]
theorem kelmans_idem : (G.kelmans u v).kelmans u v = G.kelmans u v :=
  (kelmans_eq_self_iff (G.kelmans u v) u v).mpr (neighborSet_kelmans_sdiff_subset G u v)

/-- De Morgan duality for the Kelmans transformation: shifting `u → v` in the complement `Gᶜ`
equals the complement of shifting `v → u` in `G`. -/
theorem kelmans_compl : Gᶜ.kelmans u v = (G.kelmans v u)ᶜ := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hau : a = u
    · subst hau
      by_cases hbv : b = v
      · subst hbv; simp [hab]
      · rw [kelmans_adj_left_iff Gᶜ a v hbv, compl_adj, compl_adj, compl_adj,
          kelmans_adj_right_iff G v a hbv (Ne.symm hab)]
        simp [hab, Ne.symm hbv, not_or]
    · by_cases hbu : b = u
      · subst hbu
        rw [adj_comm, (G.kelmans v b)ᶜ.adj_comm]
        by_cases hav : a = v
        · subst hav; simp [Ne.symm hab]
        · rw [kelmans_adj_left_iff Gᶜ b v hav, compl_adj, compl_adj, compl_adj,
            kelmans_adj_right_iff G v b hav hab]
          simp [Ne.symm hab, Ne.symm hav, not_or]
      · by_cases hav : a = v
        · subst hav
          rw [kelmans_adj_right_iff Gᶜ u a hbu (Ne.symm hab), compl_adj, compl_adj, compl_adj,
            kelmans_adj_left_iff G a u hbu]
          simp [hab, Ne.symm hbu, imp_iff_not_or]
        · by_cases hbv : b = v
          · subst hbv
            rw [adj_comm, (G.kelmans b u)ᶜ.adj_comm,
              kelmans_adj_right_iff Gᶜ u b hau hab, compl_adj, compl_adj, compl_adj,
              kelmans_adj_left_iff G b u hau]
            simp [Ne.symm hab, Ne.symm hau, imp_iff_not_or]
          · rw [kelmans_adj_of_ne Gᶜ u v hau hav hbu hbv, compl_adj, compl_adj,
              kelmans_adj_of_ne G v u hav hau hbv hbu]

/-- Swapping `u` and `v` gives a canonical graph isomorphism between `G.kelmans u v` and
`G.kelmans v u`. -/
def Iso.kelmansSwap [DecidableEq V] : G.kelmans u v ≃g G.kelmans v u where
  toEquiv := Equiv.swap u v
  map_rel_iff' {a b} := by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hab : a = b
      · subst hab; simp
      · by_cases hau : a = u
        · rw [hau]
          by_cases hbv : b = v
          · rw [hbv]
            simp [Equiv.swap_apply_left, Equiv.swap_apply_right, G.adj_comm]
          · have hbu : b ≠ u := fun h ↦ hab (hau.trans h.symm)
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbu hbv]
            rw [kelmans_adj_left_iff G v u hbu, kelmans_adj_left_iff G u v hbv, and_comm]
        · by_cases hbu : b = u
          · rw [hbu]
            by_cases hav : a = v
            · rw [hav]
              simp [Equiv.swap_apply_left, Equiv.swap_apply_right, G.adj_comm]
            · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hau hav]
              rw [(G.kelmans v u).adj_comm, (G.kelmans u v).adj_comm,
                kelmans_adj_left_iff G v u hau, kelmans_adj_left_iff G u v hav, and_comm]
          · by_cases hav : a = v
            · rw [hav]
              have hbv : b ≠ v := fun h ↦ hab (hav.trans h.symm)
              simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hbv]
              rw [kelmans_adj_right_iff G v u hbv hbu,
                kelmans_adj_right_iff G u v hbu hbv, or_comm]
            · by_cases hbv : b = v
              · rw [hbv]
                simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hau hav]
                rw [(G.kelmans v u).adj_comm, (G.kelmans u v).adj_comm,
                  kelmans_adj_right_iff G v u hav hau,
                  kelmans_adj_right_iff G u v hau hav, or_comm]
              · simp only [Equiv.swap_apply_of_ne_of_ne hau hav,
                  Equiv.swap_apply_of_ne_of_ne hbu hbv]
                rw [kelmans_adj_of_ne G v u hav hau hbv hbu,
                  kelmans_adj_of_ne G u v hau hav hbu hbv]

/-! ### Connectivity, Separators, Cliques, and Independent Sets -/

/-- Under a Kelmans shift, every vertex reachable from `v` in `G` without starting at `u`
remains reachable from `v` in `G.kelmans u v`. -/
private theorem reachable_kelmans_right_of_walk {x y : V} (p : G.Walk x y)
    (hy : y = v) (hxu : x ≠ u) : (G.kelmans u v).Reachable x v := by
  induction p with
  | nil => subst hy; exact Reachable.refl _
  | @cons a b _ hab rest ih =>
    by_cases hav : a = v
    · subst hav; exact Reachable.refl _
    · by_cases hbu : b = u
      · subst hbu
        have hstep : (G.kelmans b v).Adj a v := by
          rw [adj_comm, kelmans_adj_right_iff G b v hxu hav]
          exact Or.inr hab.symm
        exact hstep.reachable
      · by_cases hbv : b = v
        · subst hbv
          have hstep : (G.kelmans u b).Adj a b := by
            rw [adj_comm, kelmans_adj_right_iff G u b hxu hav]
            exact Or.inl hab.symm
          exact hstep.reachable
        · have hstep : (G.kelmans u v).Adj a b :=
            (kelmans_adj_of_ne G u v hxu hav hbu hbv).mpr hab
          exact hstep.reachable.trans (ih hy hbu)

/-- Exact characterization of when a Kelmans shift preserves connectivity: for a connected graph
`G`, `G.kelmans u v` is connected if and only if `u = v`, `G.Adj u v`, or `u` and `v` share a
common neighbor in `G`. -/
theorem Connected.kelmans_iff (hG : G.Connected) :
    (G.kelmans u v).Connected ↔ u = v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj v w := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro hK
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      obtain ⟨p⟩ := hK u v
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ w _ huw _ =>
        by_cases hwv : w = v
        · subst hwv
          exact Or.inl ((kelmans_adj_left_right G u w).mp huw)
        · exact Or.inr ⟨w, (kelmans_adj_left_iff G u v hwv).mp huw⟩
  · intro h
    have huv_reach : (G.kelmans u v).Reachable u v := by
      rcases h with rfl | huv | ⟨w, huw, hvw⟩
      · exact Reachable.refl u
      · exact ((kelmans_adj_left_right G u v).mpr huv).reachable
      · have h1 : (G.kelmans u v).Adj u w :=
          (kelmans_adj_left_iff G u v hvw.ne.symm).mpr ⟨huw, hvw⟩
        have h2 : (G.kelmans u v).Adj v w :=
          (kelmans_adj_right_iff G u v huw.ne.symm hvw.ne.symm).mpr (Or.inl hvw)
        exact h1.reachable.trans h2.symm.reachable
    refine ⟨fun x y ↦ ?_⟩
    have hx : (G.kelmans u v).Reachable x v := by
      by_cases hxu : x = u
      · exact hxu ▸ huv_reach
      · obtain ⟨p⟩ := hG x v
        exact reachable_kelmans_right_of_walk G u v p rfl hxu
    have hy : (G.kelmans u v).Reachable y v := by
      by_cases hyu : y = u
      · exact hyu ▸ huv_reach
      · obtain ⟨q⟩ := hG y v
        exact reachable_kelmans_right_of_walk G u v q rfl hyu
    exact hx.trans hy.symm

/-- A Kelmans shift creates no edges crossing a cut separating disjoint sets `X` and `Y`. -/
theorem kelmans_not_adj_of_separator {S X Y : Set V}
    (hdisj : Disjoint X Y) (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    (u ∈ S → v ∈ X → ∀ y ∈ Y, ¬ (G.kelmans u v).Adj u y) ∧
    (u ∈ X → v ∈ Y → ∀ x ∈ X, ¬ (G.kelmans u v).Adj u x) := by
  constructor
  · intro _ hvX y hyY hadj
    by_cases hyv : y = v
    · exact Set.disjoint_left.mp hdisj hvX (hyv ▸ hyY)
    · exact hnoXY v hvX y hyY ((kelmans_adj_left_iff G u v hyv).mp hadj).2
  · intro huX hvY x hxX hadj
    by_cases hxv : x = v
    · exact Set.disjoint_left.mp hdisj hxX (hxv ▸ hvY)
    · exact hnoXY x hxX v hvY ((kelmans_adj_left_iff G u v hxv).mp hadj).2.symm

/-- Every `n`-clique in `G` maps to an `n`-clique in `G.kelmans u v` (either unchanged, or by
replacing `u` with `v` when `u ∈ t` and `v ∉ t`). -/
theorem exists_isNClique_kelmans [DecidableEq V] {t : Finset V} {n : ℕ}
    (ht : G.IsNClique n t) : ∃ t' : Finset V, (G.kelmans u v).IsNClique n t' := by
  by_cases huv : u = v
  · subst huv; exact ⟨t, by simpa using ht⟩
  · by_cases hu : u ∈ t
    · by_cases hv : v ∈ t
      · refine ⟨t, fun a ha b hb hab ↦ ?_, ht.2⟩
        have hadj := ht.1 ha hb hab
        by_cases hau : a = u
        · subst hau
          by_cases hbv : b = v
          · exact hbv ▸ (kelmans_adj_left_right G a v).mpr (hbv ▸ hadj)
          · exact (kelmans_adj_left_iff G a v hbv).mpr ⟨hadj, ht.1 hv hb (Ne.symm hbv)⟩
        · by_cases hbu : b = u
          · subst hbu
            rw [adj_comm]
            by_cases hav : a = v
            · exact hav ▸ (kelmans_adj_left_right G b v).mpr (hav ▸ hadj.symm)
            · exact (kelmans_adj_left_iff G b v hav).mpr ⟨hadj.symm, ht.1 hv ha (Ne.symm hav)⟩
          · by_cases hav : a = v
            · exact hav ▸ (kelmans_adj_right_iff G u v hbu (hav ▸ hab.symm)).mpr
                (Or.inl (hav ▸ hadj))
            · by_cases hbv : b = v
              · rw [adj_comm]
                exact hbv ▸ (kelmans_adj_right_iff G u v hau (hbv ▸ hab)).mpr
                  (Or.inl (hbv ▸ hadj.symm))
              · exact (kelmans_adj_of_ne G u v hau hav hbu hbv).mpr hadj
      · refine ⟨insert v (t.erase u), ?_, ?_⟩
        · intro a ha b hb hab
          simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with ha_v | ⟨hat, hau⟩ <;> rcases hb with hb_v | ⟨hbt, hbu⟩
          · exact (hab (ha_v.trans hb_v.symm)).elim
          · rw [ha_v]
            exact (kelmans_adj_right_iff G u v hbu (fun h ↦ hv (h ▸ hbt))).mpr
              (Or.inr (ht.1 hu hbt (Ne.symm hbu)))
          · rw [hb_v, adj_comm]
            exact (kelmans_adj_right_iff G u v hau (fun h ↦ hv (h ▸ hat))).mpr
              (Or.inr (ht.1 hu hat (Ne.symm hau)))
          · exact (kelmans_adj_of_ne G u v hau (fun h ↦ hv (h ▸ hat))
              hbu (fun h ↦ hv (h ▸ hbt))).mpr (ht.1 hat hbt hab)
        · rw [card_insert_of_notMem (fun h ↦ hv (mem_of_mem_erase h)),
            card_erase_add_one hu, ht.2]
    · refine ⟨t, fun a ha b hb hab ↦ ?_, ht.2⟩
      have hadj := ht.1 ha hb hab
      have hau : a ≠ u := fun h ↦ hu (h ▸ ha)
      have hbu : b ≠ u := fun h ↦ hu (h ▸ hb)
      by_cases hav : a = v
      · exact hav ▸ (kelmans_adj_right_iff G u v hbu (hav ▸ hab.symm)).mpr (Or.inl (hav ▸ hadj))
      · by_cases hbv : b = v
        · rw [adj_comm]
          exact hbv ▸ (kelmans_adj_right_iff G u v hau (hbv ▸ hab)).mpr (Or.inl (hbv ▸ hadj.symm))
        · exact (kelmans_adj_of_ne G u v hau hav hbu hbv).mpr hadj

/-- The Kelmans transformation never decreases the clique number: if `G.kelmans u v` is
`n`-clique-free, then `G` is `n`-clique-free. -/
theorem CliqueFree.of_kelmans {n : ℕ} (h : (G.kelmans u v).CliqueFree n) : G.CliqueFree n := by
  classical
  intro t ht
  obtain ⟨t', ht'⟩ := exists_isNClique_kelmans G u v ht
  exact h t' ht'

/-- The clique number is non-decreasing under any Kelmans transformation. -/
theorem cliqueNum_le_kelmans [Finite V] : G.cliqueNum ≤ (G.kelmans u v).cliqueNum := by
  classical
  obtain ⟨t, ht⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨t', ht'⟩ := exists_isNClique_kelmans G u v ht
  exact ht'.card_eq ▸ ht'.isClique.card_le_cliqueNum

/-- By complement duality, the independence number is also non-decreasing under any Kelmans
transformation. -/
theorem indepNum_le_kelmans [Finite V] : G.indepNum ≤ (G.kelmans u v).indepNum := by
  classical
  rw [← cliqueNum_compl, ← cliqueNum_compl]
  have hle : Gᶜ.cliqueNum ≤ (Gᶜ.kelmans v u).cliqueNum := cliqueNum_le_kelmans Gᶜ v u
  rwa [kelmans_compl] at hle

/-! ### Finite Degree, Edge-Count, and Quadratic Potential Invariants -/

section Finite

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Every vertex outside `{u, v}` preserves its exact degree under `G.kelmans u v`. -/
theorem degree_kelmans_of_ne {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    (G.kelmans u v).degree w = G.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hA : G.Adj u w ∧ ¬ G.Adj v w
  · refine Finset.card_bij (fun x _ ↦ if x = v then u else x) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset] at hx ⊢
      by_cases hxv : x = v
      · simpa [hxv] using hA.1.symm
      · have hxu : x ≠ u := fun h ↦ by
          rw [h, adj_comm, kelmans_adj_left_iff G u v hwv] at hx
          exact hA.2 hx.2
        simpa [hxv] using (kelmans_adj_of_ne G u v hwu hwv hxu hxv).mp hx
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [mem_neighborFinset] at hx₁ hx₂
      have hne_u : ∀ x, (G.kelmans u v).Adj w x → x ≠ u := fun x hx h ↦ by
        rw [h, adj_comm, kelmans_adj_left_iff G u v hwv] at hx
        exact hA.2 hx.2
      by_cases h1 : x₁ = v <;> by_cases h2 : x₂ = v
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at heq
        exact (hne_u x₂ hx₂ heq.symm).elim
      · simp only [h1, h2, ↓reduceIte] at heq
        exact (hne_u x₁ hx₁ heq).elim
      · simpa [h1, h2] using heq
    · intro y hy
      rw [mem_neighborFinset] at hy
      by_cases hyu : y = u
      · refine ⟨v, ?_, by simp [hyu]⟩
        rw [mem_neighborFinset, adj_comm, kelmans_adj_right_iff G u v hwu hwv]
        exact Or.inr hA.1
      · have hyv : y ≠ v := fun h ↦ hA.2 (h ▸ hy).symm
        refine ⟨y, ?_, by simp [hyv]⟩
        rw [mem_neighborFinset]
        exact (kelmans_adj_of_ne G u v hwu hwv hyu hyv).mpr hy
  · congr 1
    ext x
    simp only [mem_neighborFinset]
    by_cases hxu : x = u
    · subst hxu
      rw [adj_comm, G.adj_comm, kelmans_adj_left_iff G x v hwv]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by by_contra hnv; exact hA ⟨h, hnv⟩⟩⟩
    · by_cases hxv : x = v
      · subst hxv
        rw [adj_comm, G.adj_comm, kelmans_adj_right_iff G u x hwu hwv]
        exact ⟨fun h ↦ h.elim id (fun huw ↦ by by_contra hnv; exact hA ⟨huw, hnv⟩), Or.inl⟩
      · exact kelmans_adj_of_ne G u v hwu hwv hxu hxv

theorem neighborFinset_kelmans_left :
    (G.kelmans u v).neighborFinset u =
      G.neighborFinset u \ (G.neighborFinset u \ G.neighborFinset v).erase v := by
  ext x
  simp only [mem_neighborFinset, mem_sdiff, mem_erase]
  by_cases hxv : x = v
  · subst hxv; simp
  · rw [kelmans_adj_left_iff G u v hxv]
    tauto

theorem neighborFinset_kelmans_right (huv : u ≠ v) :
    (G.kelmans u v).neighborFinset v =
      G.neighborFinset v ∪ (G.neighborFinset u \ G.neighborFinset v).erase v := by
  ext x
  simp only [mem_neighborFinset, mem_union, mem_erase, mem_sdiff]
  by_cases hxu : x = u
  · subst hxu
    rw [adj_comm, G.adj_comm]
    simp [kelmans_adj_left_right]
  · by_cases hxv : x = v
    · subst hxv; simp
    · rw [kelmans_adj_right_iff G u v hxu hxv]
      tauto

theorem degree_kelmans_left_add_card :
    (G.kelmans u v).degree u + #((G.neighborFinset u \ G.neighborFinset v).erase v) =
      G.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_kelmans_left]
  exact card_sdiff_add_card_eq_card (erase_subset _ _ |>.trans sdiff_subset)

theorem degree_kelmans_right (huv : u ≠ v) :
    (G.kelmans u v).degree v =
      G.degree v + #((G.neighborFinset u \ G.neighborFinset v).erase v) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_kelmans_right G u v huv]
  refine card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxv hxA ↦ ?_)
  exact (mem_sdiff.mp (mem_erase.mp hxA).2).2 hxv

theorem degree_balance_private_neighbors :
    G.degree v + #((G.neighborFinset u \ G.neighborFinset v).erase v) =
      G.degree u + #((G.neighborFinset v \ G.neighborFinset u).erase u) := by
  let A := (G.neighborFinset u \ G.neighborFinset v).erase v
  let B := (G.neighborFinset v \ G.neighborFinset u).erase u
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  change #(G.neighborFinset v) + #A = #(G.neighborFinset u) + #B
  have hdisjA : Disjoint ((G.neighborFinset v).erase u) A :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp (mem_erase.mp h2).2).2 (mem_erase.mp h1).2
  have hdisjB : Disjoint ((G.neighborFinset u).erase v) B :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_sdiff.mp (mem_erase.mp h2).2).2 (mem_erase.mp h1).2
  have hunion : (G.neighborFinset v).erase u ∪ A = (G.neighborFinset u).erase v ∪ B := by
    ext x
    simp only [A, B, mem_union, mem_erase, mem_sdiff, mem_neighborFinset]
    by_cases hxu : x = u <;> by_cases hxv : x = v <;>
      by_cases hux : G.Adj u x <;> by_cases hvx : G.Adj v x <;> simp_all
  have hcard : #((G.neighborFinset v).erase u) + #A = #((G.neighborFinset u).erase v) + #B := by
    rw [← card_union_of_disjoint hdisjA, ← card_union_of_disjoint hdisjB, hunion]
  by_cases hadj : G.Adj u v
  · have hu : u ∈ G.neighborFinset v := (mem_neighborFinset G v u).mpr hadj.symm
    have hv : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hadj
    have h1 := card_erase_add_one hu
    have h2 := card_erase_add_one hv
    omega
  · have hu : u ∉ G.neighborFinset v := fun h ↦ hadj ((mem_neighborFinset G v u).mp h).symm
    have hv : v ∉ G.neighborFinset u := fun h ↦ hadj ((mem_neighborFinset G u v).mp h)
    rwa [erase_eq_of_notMem hu, erase_eq_of_notMem hv] at hcard

/-- The Kelmans transformation preserves the total degree sum. -/
theorem sum_degrees_kelmans : ∑ w, (G.kelmans u v).degree w = ∑ w, G.degree w := by
  by_cases huv : u = v
  · subst huv
    refine sum_congr rfl fun w _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp [kelmans_self]
  · let R : Finset V := (univ.erase u).erase v
    have hvR : v ∉ R := notMem_erase v _
    have huR : u ∉ insert v R := by simp [R, huv]
    have huniv : (univ : Finset V) = insert u (insert v R) := by
      ext x; by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [R, h1, h2]
    have hR : ∑ w ∈ R, (G.kelmans u v).degree w = ∑ w ∈ R, G.degree w :=
      sum_congr rfl fun w hw ↦ degree_kelmans_of_ne G u v
        (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1
    have hdu := degree_kelmans_left_add_card G u v
    have hdv := degree_kelmans_right G u v huv
    rw [huniv, sum_insert huR, sum_insert hvR, sum_insert huR, sum_insert hvR, hR]
    omega

/-- The Kelmans transformation preserves the exact number of edges. -/
theorem card_edgeFinset_kelmans : #(G.kelmans u v).edgeFinset = #G.edgeFinset := by
  have h1 := (G.kelmans u v).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 := sum_degrees_kelmans G u v
  omega

/-- Exact quadratic degree-potential identity for the Kelmans transformation:
`∑ w, (G.kelmans u v).degree w ^ 2 = ∑ w, G.degree w ^ 2 + 2 * #A * #B`, where
`A = (N(u) \ N(v)).erase v` and `B = (N(v) \ N(u)).erase u`. -/
theorem sum_sq_degrees_kelmans (huv : u ≠ v) :
    ∑ w, (G.kelmans u v).degree w ^ 2 =
      ∑ w, G.degree w ^ 2 +
        2 * #((G.neighborFinset u \ G.neighborFinset v).erase v) *
          #((G.neighborFinset v \ G.neighborFinset u).erase u) := by
  let A := (G.neighborFinset u \ G.neighborFinset v).erase v
  let B := (G.neighborFinset v \ G.neighborFinset u).erase u
  change ∑ w, (G.kelmans u v).degree w ^ 2 = ∑ w, G.degree w ^ 2 + 2 * #A * #B
  let R : Finset V := (univ.erase u).erase v
  have hvR : v ∉ R := notMem_erase v _
  have huR : u ∉ insert v R := by simp [R, huv]
  have huniv : (univ : Finset V) = insert u (insert v R) := by
    ext x; by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp [R, h1, h2]
  have hR : ∑ w ∈ R, (G.kelmans u v).degree w ^ 2 = ∑ w ∈ R, G.degree w ^ 2 :=
    sum_congr rfl fun w hw ↦ by
      rw [degree_kelmans_of_ne G u v
        (mem_erase.mp (mem_erase.mp hw).2).1 (mem_erase.mp hw).1]
  have hdu : (G.kelmans u v).degree u + #A = G.degree u := degree_kelmans_left_add_card G u v
  have hdv : (G.kelmans u v).degree v = G.degree v + #A := degree_kelmans_right G u v huv
  have hbal : G.degree v + #A = G.degree u + #B := degree_balance_private_neighbors G u v
  have hdv_eq : G.degree v = (G.kelmans u v).degree u + #B := by omega
  have hpair : (G.kelmans u v).degree u ^ 2 + (G.kelmans u v).degree v ^ 2 =
      G.degree u ^ 2 + G.degree v ^ 2 + 2 * #A * #B := by
    rw [hdv, ← hdu, hdv_eq]
    ring
  rw [huniv, sum_insert huR, sum_insert hvR, sum_insert huR, sum_insert hvR, hR]
  omega

/-- The quadratic degree potential strictly increases under `G.kelmans u v` if and only if
`u` and `v` both have nonempty private neighborhoods outside `{u, v}`. -/
theorem sum_sq_degrees_lt_kelmans_iff (huv : u ≠ v) :
    ∑ w, G.degree w ^ 2 < ∑ w, (G.kelmans u v).degree w ^ 2 ↔
      ((G.neighborFinset u \ G.neighborFinset v).erase v).Nonempty ∧
      ((G.neighborFinset v \ G.neighborFinset u).erase u).Nonempty := by
  rw [sum_sq_degrees_kelmans G u v huv, Nat.lt_add_right_iff_pos,
    ← Finset.card_pos, ← Finset.card_pos]
  constructor
  · intro h
    exact ⟨Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at h),
      Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at h)⟩
  · rintro ⟨h1, h2⟩
    exact Nat.mul_pos (Nat.mul_pos (by decide) h1) h2

end Finite

end SimpleGraph
