-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Join of Simple Graphs

This file defines the graph join `G.join H` (also denoted `G ∨g H`) of two simple graphs
`G : SimpleGraph V` and `H : SimpleGraph W` on `V ⊕ W`, dual to the disjoint sum `G ⊕g H`
in `Mathlib.Combinatorics.SimpleGraph.Sum`.

In `G ∨g H`, two vertices in `V` are adjacent iff they are adjacent in `G`, two vertices in `W`
are adjacent iff they are adjacent in `H`, and every vertex in `V` is adjacent to every vertex
in `W`.

## Main definitions

* `SimpleGraph.join`: The join of two graphs.
* `SimpleGraph.Iso.joinComm`, `SimpleGraph.Iso.joinAssoc`, `SimpleGraph.Iso.joinCongr`:
  Commutativity, associativity, and congruence graph isomorphisms for joins.
* `SimpleGraph.Embedding.joinInl`, `SimpleGraph.Embedding.joinInr`: Induced embeddings of the
  factors into `G ∨g H`.

## Main results

* `SimpleGraph.compl_join` / `SimpleGraph.compl_sum`: De Morgan duality `(G ∨g H)ᶜ = Gᶜ ⊕g Hᶜ`.
* `SimpleGraph.bot_join_bot`: `(⊥ : SimpleGraph V) ∨g (⊥ : SimpleGraph W)` equals
  `completeBipartiteGraph V W`.
* `SimpleGraph.connected_join`: The join of any two nonempty graphs is connected.
* `SimpleGraph.isClique_join_iff`: Cliques in `G ∨g H` decompose into cliques in `G` and `H`.
* `SimpleGraph.cliqueNum_join`: Additivity `(G ∨g H).cliqueNum = G.cliqueNum + H.cliqueNum`.
* `SimpleGraph.indepNum_join`: `(G ∨g H).indepNum = max G.indepNum H.indepNum`.
* `SimpleGraph.chromaticNumber_join`: Additivity
  `(G ∨g H).chromaticNumber = G.chromaticNumber + H.chromaticNumber`.
* `SimpleGraph.degree_join_inl`, `SimpleGraph.degree_join_inr`, `SimpleGraph.minDegree_join`,
  and `SimpleGraph.card_edgeFinset_join`: Exact degree, minimum-degree, and edge-count formulas.

## Notation

* `G ∨g H`: The graph join of `G` and `H`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {U V V' W W' γ : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {I : SimpleGraph U}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'} {v v' : V} {w w' : W}

/-- The graph join of `G` and `H` on `V ⊕ W`: preserves edges within `G` and `H` and connects
every vertex of `G` to every vertex of `H`. -/
@[simps!]
protected def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inr u, .inr v => H.Adj u v
    | .inl _, .inr _ | .inr _, .inl _ => True
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
  loopless.irrefl
    | .inl v => G.loopless.irrefl v
    | .inr w => H.loopless.irrefl w

@[inherit_doc] infixl:60 " ∨g " => SimpleGraph.join

attribute [grind =] join_adj

instance instDecidableRelJoin [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G ∨g H).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable (G.Adj _ _))
  | .inr _, .inr _ => inferInstanceAs (Decidable (H.Adj _ _))
  | .inl _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isTrue trivial

/-! ### Adjacency, Complement Duality, and Extremal Specializations -/

theorem join_adj_inl : (G ∨g H).Adj (.inl v) (.inl v') ↔ G.Adj v v' := by simp

theorem join_adj_inr : (G ∨g H).Adj (.inr w) (.inr w') ↔ H.Adj w w' := by simp

theorem join_adj_inl_inr (v : V) (w : W) : (G ∨g H).Adj (.inl v) (.inr w) := trivial

theorem join_adj_inr_inl (w : W) (v : V) : (G ∨g H).Adj (.inr w) (.inl v) := trivial

/-- De Morgan duality between graph join and disjoint graph sum. -/
@[simp]
theorem compl_join : (G ∨g H)ᶜ = Gᶜ ⊕g Hᶜ := by
  ext (u | u) (v | v) <;> simp

/-- De Morgan duality between disjoint graph sum and graph join. -/
@[simp]
theorem compl_sum : (G ⊕g H)ᶜ = Gᶜ ∨g Hᶜ := by
  ext (u | u) (v | v) <;> simp

theorem join_mono {G₁ G₂ : SimpleGraph V} {H₁ H₂ : SimpleGraph W}
    (hG : G₁ ≤ G₂) (hH : H₁ ≤ H₂) : G₁ ∨g H₁ ≤ G₂ ∨g H₂ := by
  rintro (u | u) (v | v) h
  · exact hG h
  · trivial
  · trivial
  · exact hH h

@[simp]
theorem top_join_top : (⊤ : SimpleGraph V) ∨g (⊤ : SimpleGraph W) = ⊤ := by
  ext (u | u) (v | v) <;> simp

@[simp]
theorem bot_join_bot : (⊥ : SimpleGraph V) ∨g (⊥ : SimpleGraph W) = completeBipartiteGraph V W := by
  ext (u | u) (v | v) <;> simp

/-! ### Embeddings and Isomorphisms -/

/-- The graph join is commutative up to isomorphism. -/
@[simps!]
def Iso.joinComm : G ∨g H ≃g H ∨g G where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by rintro (u | u) (v | v) <;> simp

/-- The graph join is associative up to isomorphism. -/
@[simps!]
def Iso.joinAssoc : (G ∨g H) ∨g I ≃g G ∨g (H ∨g I) where
  toEquiv := Equiv.sumAssoc V W U
  map_rel_iff' := by rintro ((u | u) | u) ((v | v) | v) <;> simp

/-- Induced embedding of `G` into `G ∨g H`. -/
@[simps]
def Embedding.joinInl : G ↪g G ∨g H where
  toFun := Sum.inl
  inj' _ _ h := Sum.inl.inj h
  map_rel_iff' := Iff.rfl

/-- Induced embedding of `H` into `G ∨g H`. -/
@[simps]
def Embedding.joinInr : H ↪g G ∨g H where
  toFun := Sum.inr
  inj' _ _ h := Sum.inr.inj h
  map_rel_iff' := Iff.rfl

/-- Congruence isomorphism for graph joins. -/
@[simps!, simps toEquiv]
def Iso.joinCongr (f : G ≃g G') (g : H ≃g H') : G ∨g H ≃g G' ∨g H' where
  toEquiv := f.toEquiv.sumCongr g.toEquiv
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp [f.map_rel_iff, g.map_rel_iff]

/-! ### Connectivity, Neighborhoods, and Local Finiteness -/

theorem preconnected_join [Nonempty V] [Nonempty W] : (G ∨g H).Preconnected := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rintro (v₁ | w₁) (v₂ | w₂)
  · exact (Adj.reachable (join_adj_inl_inr v₁ w₀)).trans (Adj.reachable (join_adj_inr_inl w₀ v₂))
  · exact Adj.reachable (join_adj_inl_inr v₁ w₂)
  · exact Adj.reachable (join_adj_inr_inl w₁ v₂)
  · exact (Adj.reachable (join_adj_inr_inl w₁ v₀)).trans (Adj.reachable (join_adj_inl_inr v₀ w₂))

theorem connected_join [Nonempty V] [Nonempty W] : (G ∨g H).Connected where
  preconnected := preconnected_join
  nonempty := ⟨.inl (Classical.arbitrary V)⟩

lemma neighborSet_join_inl (v : V) :
    (G ∨g H).neighborSet (.inl v) = Sum.inl '' G.neighborSet v ∪ Set.range Sum.inr := by
  ext (v' | w') <;> simp

lemma neighborSet_join_inr (w : W) :
    (G ∨g H).neighborSet (.inr w) = Set.range Sum.inl ∪ Sum.inr '' H.neighborSet w := by
  ext (v' | w') <;> simp

/-! ### Cliques and Colorability -/

theorem isClique_join_iff {s : Set (V ⊕ W)} :
    (G ∨g H).IsClique s ↔ G.IsClique (Sum.inl ⁻¹' s) ∧ H.IsClique (Sum.inr ⁻¹' s) := by
  constructor
  · intro hs
    exact ⟨fun a ha b hb hab ↦ hs ha hb (by simpa using hab),
      fun a ha b hb hab ↦ hs ha hb (by simpa using hab)⟩
  · rintro ⟨hG, hH⟩ (u | u) hu (v | v) hv huv
    · exact hG hu hv (fun h ↦ huv (congrArg Sum.inl h))
    · trivial
    · trivial
    · exact hH hu hv (fun h ↦ huv (congrArg Sum.inr h))

/-- The clique number of a graph join is the sum of the clique numbers of its factors. -/
theorem cliqueNum_join [Finite V] [Finite W] :
    (G ∨g H).cliqueNum = G.cliqueNum + H.cliqueNum := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨t, ht⟩ := (G ∨g H).exists_isNClique_cliqueNum
    let tV : Finset V := (t.filterMap Sum.getLeft? (by
      rintro (a | a) (b | b) c ha hb <;> simp_all [Sum.getLeft?]))
    let tW : Finset W := (t.filterMap Sum.getRight? (by
      rintro (a | a) (b | b) c ha hb <;> simp_all [Sum.getRight?]))
    have htV_mem : ∀ v : V, v ∈ tV ↔ Sum.inl v ∈ t := fun v ↦ by
      simp [tV, Sum.getLeft?]
    have htW_mem : ∀ w : W, w ∈ tW ↔ Sum.inr w ∈ t := fun w ↦ by
      simp [tW, Sum.getRight?]
    have hV_clq : G.IsClique (tV : Set V) := fun a ha b hb hab ↦
      ht.1 ((htV_mem a).mp ha) ((htV_mem b).mp hb) (by simpa using hab)
    have hW_clq : H.IsClique (tW : Set W) := fun a ha b hb hab ↦
      ht.1 ((htW_mem a).mp ha) ((htW_mem b).mp hb) (by simpa using hab)
    have hcard : #t = #tV + #tW := by
      have hunion : t = tV.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          tW.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext (v | w)
        · simp [htV_mem]
        · simp [htW_mem]
      have hdisj : Disjoint (tV.map ⟨Sum.inl, Sum.inl_injective⟩)
          (tW.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        rcases mem_map.mp hx1 with ⟨v, _, rfl⟩
        rcases mem_map.mp hx2 with ⟨w, _, hw⟩
        cases hw
      rw [hunion, card_union_of_disjoint hdisj, card_map, card_map]
    rw [← ht.2, hcard]
    exact Nat.add_le_add hV_clq.card_le_cliqueNum hW_clq.card_le_cliqueNum
  · obtain ⟨tV, htV⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨tW, htW⟩ := H.exists_isNClique_cliqueNum
    let t : Finset (V ⊕ W) :=
      tV.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ tW.map ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint (tV.map ⟨Sum.inl, Sum.inl_injective⟩)
        (tW.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      rcases mem_map.mp hx1 with ⟨v, _, rfl⟩
      rcases mem_map.mp hx2 with ⟨w, _, hw⟩
      cases hw
    have ht_clq : (G ∨g H).IsClique (t : Set (V ⊕ W)) := by
      rw [isClique_join_iff]
      refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
      · simp [t] at ha hb
        exact htV.1 ha hb hab
      · simp [t] at ha hb
        exact htW.1 ha hb hab
    have ht_card : #t = G.cliqueNum + H.cliqueNum := by
      rw [card_union_of_disjoint hdisj, card_map, card_map, htV.2, htW.2]
    have : Finite (V ⊕ W) := by
      cases nonempty_fintype V
      cases nonempty_fintype W
      infer_instance
    exact ht_card ▸ ht_clq.card_le_cliqueNum

/-- Every independent set in `G ∨g H` is contained entirely in `V` or entirely in `W`. -/
theorem isIndepSet_join_iff {s : Set (V ⊕ W)} :
    (G ∨g H).IsIndepSet s ↔
      (s ⊆ Set.range Sum.inl ∧ G.IsIndepSet (Sum.inl ⁻¹' s)) ∨
      (s ⊆ Set.range Sum.inr ∧ H.IsIndepSet (Sum.inr ⁻¹' s)) := by
  constructor
  · intro hs
    by_cases hV : ∃ v : V, Sum.inl v ∈ s
    · obtain ⟨v₀, hv₀⟩ := hV
      left
      refine ⟨fun x hx ↦ ?_, fun a ha b hb hab hadj ↦ hs ha hb (by simpa using hab) hadj⟩
      cases x with
      | inl v => exact ⟨v, rfl⟩
      | inr w => exact (hs hv₀ hx (by simp) trivial).elim
    · right
      refine ⟨fun x hx ↦ ?_, fun a ha b hb hab hadj ↦ hs ha hb (by simpa using hab) hadj⟩
      cases x with
      | inl v => exact (hV ⟨v, hx⟩).elim
      | inr w => exact ⟨w, rfl⟩
  · rintro (⟨hsub, hG⟩ | ⟨hsub, hH⟩) x hx y hy hxy hadj
    · rcases hsub hx with ⟨u, rfl⟩
      rcases hsub hy with ⟨v, rfl⟩
      exact hG hx hy (fun h ↦ hxy (congrArg Sum.inl h)) hadj
    · rcases hsub hx with ⟨u, rfl⟩
      rcases hsub hy with ⟨v, rfl⟩
      exact hH hx hy (fun h ↦ hxy (congrArg Sum.inr h)) hadj

/-- The independence number of a graph join is the maximum of the factor independence numbers. -/
theorem indepNum_join [Finite V] [Finite W] :
    (G ∨g H).indepNum = max G.indepNum H.indepNum := by
  classical
  have : Finite (V ⊕ W) := by
    cases nonempty_fintype V
    cases nonempty_fintype W
    infer_instance
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨t, ht⟩ := (G ∨g H)ᶜ.exists_isNClique_cliqueNum
    rw [← cliqueNum_compl, ← ht.2]
    have hind : (G ∨g H).IsIndepSet (t : Set (V ⊕ W)) :=
      fun a ha b hb hab hadj ↦ (ht.1 ha hb hab).2 hadj
    rcases isIndepSet_join_iff.mp hind with ⟨hsub, hG⟩ | ⟨hsub, hH⟩
    · let tV : Finset V := t.filterMap Sum.getLeft? (by
        rintro (a | a) (b | b) c ha hb <;> simp_all [Sum.getLeft?])
      have htV_mem : ∀ v : V, v ∈ tV ↔ Sum.inl v ∈ t := fun v ↦ by
        simp [tV, Sum.getLeft?]
      have ht_eq : t = tV.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext x
        constructor
        · intro hx
          rcases hsub hx with ⟨v, rfl⟩
          exact mem_map.mpr ⟨v, (htV_mem v).mpr hx, rfl⟩
        · intro hx
          rcases mem_map.mp hx with ⟨v, hv, rfl⟩
          exact (htV_mem v).mp hv
      have htV_ind : G.IsIndepSet (tV : Set V) := fun a ha b hb hab ↦
        hG ((htV_mem a).mp ha) ((htV_mem b).mp hb) hab
      rw [ht_eq, card_map]
      exact le_trans htV_ind.card_le_indepNum (le_max_left _ _)
    · let tW : Finset W := t.filterMap Sum.getRight? (by
        rintro (a | a) (b | b) c ha hb <;> simp_all [Sum.getRight?])
      have htW_mem : ∀ w : W, w ∈ tW ↔ Sum.inr w ∈ t := fun w ↦ by
        simp [tW, Sum.getRight?]
      have ht_eq : t = tW.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        constructor
        · intro hx
          rcases hsub hx with ⟨w, rfl⟩
          exact mem_map.mpr ⟨w, (htW_mem w).mpr hx, rfl⟩
        · intro hx
          rcases mem_map.mp hx with ⟨w, hw, rfl⟩
          exact (htW_mem w).mp hw
      have htW_ind : H.IsIndepSet (tW : Set W) := fun a ha b hb hab ↦
        hH ((htW_mem a).mp ha) ((htW_mem b).mp hb) hab
      rw [ht_eq, card_map]
      exact le_trans htW_ind.card_le_indepNum (le_max_right _ _)
  · obtain ⟨tV, htV⟩ := Gᶜ.exists_isNClique_cliqueNum
    have ht_ind : (G ∨g H).IsIndepSet
        ((tV.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isIndepSet_join_iff]
      left
      refine ⟨fun x hx ↦ ?_, fun a ha b hb hab hadj ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨v, _, rfl⟩
        exact ⟨v, rfl⟩
      · simp only [Set.mem_preimage, mem_coe, mem_map, Function.Embedding.coeFn_mk,
          Sum.inl.injEq, exists_eq_right] at ha hb
        exact (htV.1 ha hb hab).2 hadj
    rw [← cliqueNum_compl, ← htV.2]
    simpa [card_map] using ht_ind.card_le_indepNum
  · obtain ⟨tW, htW⟩ := Hᶜ.exists_isNClique_cliqueNum
    have ht_ind : (G ∨g H).IsIndepSet
        ((tW.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isIndepSet_join_iff]
      right
      refine ⟨fun x hx ↦ ?_, fun a ha b hb hab hadj ↦ ?_⟩
      · rcases mem_map.mp hx with ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩
      · simp only [Set.mem_preimage, mem_coe, mem_map, Function.Embedding.coeFn_mk,
          Sum.inr.injEq, exists_eq_right] at ha hb
        exact (htW.1 ha hb hab).2 hadj
    rw [← cliqueNum_compl, ← htW.2]
    simpa [card_map] using ht_ind.card_le_indepNum

/-- A proper coloring of `G` with `m` colors and `H` with `n` colors yields a proper coloring of
`G ∨g H` with `m + n` colors. -/
def Coloring.joinFin {m n : ℕ} (cG : G.Coloring (Fin m)) (cH : H.Coloring (Fin n)) :
    (G ∨g H).Coloring (Fin (m + n)) where
  toFun
    | .inl v => Fin.castAdd n (cG v)
    | .inr w => Fin.natAdd m (cH w)
  map_rel' {x y} hxy := by
    cases x <;> cases y
    · intro h; exact cG.valid hxy (Fin.castAdd_injective m n h)
    · intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
    · intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
    · intro h; exact cH.valid hxy (Fin.natAdd_injective n m h)

theorem Colorable.join {m n : ℕ} (hG : G.Colorable m) (hH : H.Colorable n) :
    (G ∨g H).Colorable (m + n) :=
  ⟨hG.some.joinFin hH.some⟩

/-- `G ∨g H` is `k`-colorable if and only if `k = m + n` with `G` `m`-colorable and `H`
`n`-colorable. -/
theorem colorable_join_iff {k : ℕ} :
    (G ∨g H).Colorable k ↔ ∃ m n, m + n = k ∧ G.Colorable m ∧ H.Colorable n := by
  classical
  constructor
  · rintro ⟨c⟩
    let sV : Finset (Fin k) := univ.filter fun i ↦ ∃ v : V, c (.inl v) = i
    let sW : Finset (Fin k) := univ.filter fun i ↦ ∃ w : W, c (.inr w) = i
    have hdisj : Disjoint sV sW := by
      rw [Finset.disjoint_left]
      intro i hiV hiW
      obtain ⟨v, hv⟩ := (mem_filter.mp hiV).2
      obtain ⟨w, hw⟩ := (mem_filter.mp hiW).2
      exact c.valid (join_adj_inl_inr v w) (hv.trans hw.symm)
    have hcard_le : #sV + #sW ≤ k := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin k)
    let cG : G.Coloring (Fin #sV) :=
      { toFun := fun v ↦ sV.equivFin ⟨c (.inl v), mem_filter.mpr ⟨mem_univ _, v, rfl⟩⟩
        map_rel' := fun hadj h ↦ by
          have := sV.equivFin.injective h
          exact c.valid (join_adj_inl.mpr hadj) (congrArg Subtype.val this) }
    let cH : H.Coloring (Fin #sW) :=
      { toFun := fun w ↦ sW.equivFin ⟨c (.inr w), mem_filter.mpr ⟨mem_univ _, w, rfl⟩⟩
        map_rel' := fun hadj h ↦ by
          have := sW.equivFin.injective h
          exact c.valid (join_adj_inr.mpr hadj) (congrArg Subtype.val this) }
    refine ⟨#sV, k - #sV, by omega, ⟨cG⟩, Colorable.mono (by omega) ⟨cH⟩⟩
  · rintro ⟨m, n, rfl, hG, hH⟩
    exact hG.join hH

/-- The chromatic number of a graph join is the sum of the chromatic numbers of its factors,
unconditionally over arbitrary vertex types. -/
@[simp]
theorem chromaticNumber_join :
    (G ∨g H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  have hiff : ∀ k : ℕ,
      (G ∨g H).chromaticNumber ≤ k ↔ G.chromaticNumber + H.chromaticNumber ≤ k := by
    intro k
    rw [chromaticNumber_le_iff_colorable, colorable_join_iff]
    constructor
    · rintro ⟨m, n, rfl, hG, hH⟩
      exact (add_le_add (chromaticNumber_le_iff_colorable.mpr hG)
        (chromaticNumber_le_iff_colorable.mpr hH)).trans_eq (Nat.cast_add m n).symm
    · intro hle
      cases hG : G.chromaticNumber with
      | top => simp [hG] at hle
      | coe m =>
        cases hH : H.chromaticNumber with
        | top => simp [hG, hH] at hle
        | coe n =>
          rw [hG, hH, ← Nat.cast_add, Nat.cast_le] at hle
          have hGm : G.Colorable m := chromaticNumber_le_iff_colorable.mp hG.le
          have hHn : H.Colorable n := chromaticNumber_le_iff_colorable.mp hH.le
          exact ⟨m, k - m, by omega, hGm, Colorable.mono (by omega) hHn⟩
  cases hL : (G ∨g H).chromaticNumber with
  | top =>
    cases hR : G.chromaticNumber + H.chromaticNumber with
    | top => rfl
    | coe k =>
      have hk := (hiff k).mpr hR.le
      simp [hL] at hk
  | coe a =>
    cases hR : G.chromaticNumber + H.chromaticNumber with
    | top =>
      have ha := (hiff a).mp hL.le
      simp [hR] at ha
    | coe b =>
      have hab : a ≤ b := by
        have := (hiff b).mpr hR.le
        rw [hL, Nat.cast_le] at this
        exact this
      have hba : b ≤ a := by
        have := (hiff a).mp hL.le
        rw [hR, Nat.cast_le] at this
        exact this
      exact congrArg Nat.cast (le_antisymm hab hba)

/-! ### Finite Degrees, Minimum Degree, and Edge Count -/

section Finite

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem neighborFinset_join_inl (v : V) :
    (G ∨g H).neighborFinset (.inl v) =
      (G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (univ : Finset W).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext (v' | w') <;> simp

theorem neighborFinset_join_inr (w : W) :
    (G ∨g H).neighborFinset (.inr w) =
      (univ : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext (v' | w') <;> simp

theorem degree_join_inl (v : V) :
    (G ∨g H).degree (.inl v) = G.degree v + Fintype.card W := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_join_inl,
    card_union_of_disjoint, card_map, card_map, card_univ]
  rw [Finset.disjoint_left]
  rintro x hx1 hx2
  rcases mem_map.mp hx1 with ⟨_, _, rfl⟩
  rcases mem_map.mp hx2 with ⟨_, _, hw⟩
  cases hw

theorem degree_join_inr (w : W) :
    (G ∨g H).degree (.inr w) = H.degree w + Fintype.card V := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_join_inr,
    card_union_of_disjoint, card_map, card_map, card_univ, add_comm]
  rw [Finset.disjoint_left]
  rintro x hx1 hx2
  rcases mem_map.mp hx1 with ⟨_, _, rfl⟩
  rcases mem_map.mp hx2 with ⟨_, _, hw⟩
  cases hw

/-- Exact edge-count formula for the graph join `G ∨g H`. -/
theorem card_edgeFinset_join :
    #(G ∨g H).edgeFinset = #G.edgeFinset + #H.edgeFinset + Fintype.card V * Fintype.card W := by
  have h1 := (G ∨g H).sum_degrees_eq_twice_card_edges
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h1
  simp only [degree_join_inl, degree_join_inr, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul] at h1
  have hmul : Fintype.card W * Fintype.card V = Fintype.card V * Fintype.card W :=
    Nat.mul_comm _ _
  omega

/-- Exact minimum-degree formula for the join of two nonempty finite graphs. -/
theorem minDegree_join [Nonempty V] [Nonempty W] :
    (G ∨g H).minDegree = min (G.minDegree + Fintype.card W) (H.minDegree + Fintype.card V) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      have hle := (G ∨g H).minDegree_le_degree (.inl v)
      rwa [degree_join_inl, ← hv] at hle
    · obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
      have hle := (G ∨g H).minDegree_le_degree (.inr w)
      rwa [degree_join_inr, ← hw] at hle
  · obtain ⟨x, hx⟩ := (G ∨g H).exists_minimal_degree_vertex
    rw [hx]
    cases x with
    | inl v =>
      rw [degree_join_inl]
      exact (min_le_left _ _).trans (Nat.add_le_add_right (G.minDegree_le_degree v) _)
    | inr w =>
      rw [degree_join_inr]
      exact (min_le_right _ _).trans (Nat.add_le_add_right (H.minDegree_le_degree w) _)

end Finite

end SimpleGraph
