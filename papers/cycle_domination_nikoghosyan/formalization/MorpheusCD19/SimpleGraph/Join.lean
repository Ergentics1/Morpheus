-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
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
* `SimpleGraph.Hom.join`, `SimpleGraph.Embedding.join`, `SimpleGraph.Embedding.joinInl`,
  `SimpleGraph.Embedding.joinInr`: Functorial homomorphisms and induced embeddings for joins.
* `SimpleGraph.edgeSetJoinEquiv`: Bijection `(G ∨g H).edgeSet ≃ (G.edgeSet ⊕ H.edgeSet) ⊕ (V × W)`.
* `SimpleGraph.Coloring.join`, `SimpleGraph.Coloring.joinFin`: Proper colorings of `G ∨g H`.

## Main results

* `SimpleGraph.compl_join` / `SimpleGraph.compl_sum`: De Morgan duality `(G ∨g H)ᶜ = Gᶜ ⊕g Hᶜ`.
* `SimpleGraph.sum_sup_completeBipartiteGraph`: Decomposition
  `G ⊕g H ⊔ completeBipartiteGraph V W = G ∨g H`.
* `SimpleGraph.connected_join`: The join of any two nonempty graphs is connected.
* `SimpleGraph.cliqueNum_join`, `SimpleGraph.cliqueNum_sum`, `SimpleGraph.indepNum_join`,
  `SimpleGraph.indepNum_sum`: Dual additivity and max formulas for clique and independence numbers.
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

variable {U U' V V' W W' γ δ : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {I : SimpleGraph U}
  {G' : SimpleGraph V'} {H' : SimpleGraph W'} {I' : SimpleGraph U'} {v v' : V} {w w' : W}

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

/-- The graph join equals the disjoint sum augmented by all cross-edges. -/
theorem sum_sup_completeBipartiteGraph :
    (G ⊕g H) ⊔ completeBipartiteGraph V W = G ∨g H := by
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

/-! ### Homomorphisms, Embeddings, Isomorphisms, and Edge-Set Bijection -/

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

/-- Given homomorphisms `f : G →g G'` and `g : H →g H'`, returns a homomorphism from `G ∨g H` to
`G' ∨g H'` acting as `f` on `V` and `g` on `W`. -/
@[simps]
def Hom.join (f : G →g G') (g : H →g H') : G ∨g H →g G' ∨g H' where
  toFun := Sum.map f g
  map_rel' {u v} := by cases u <;> cases v <;> simp_all [f.map_rel, g.map_rel]

lemma Hom.join_comp_joinComm (f : G →g G') (g : H →g H') :
    comp (join f g) Iso.joinComm.toHom = comp Iso.joinComm.toHom (join g f) := by
  ext (v | w) <;> simp

lemma Hom.join_join_comp_joinAssoc (f : G →g G') (g : H →g H') (h : I →g I') :
    comp (join f (join g h)) Iso.joinAssoc.toHom =
      comp Iso.joinAssoc.toHom (join (join f g) h) := by
  ext ((v | w) | u) <;> simp

/-- Given embeddings `f : G ↪g G'` and `g : H ↪g H'`, returns an embedding from `G ∨g H` to
`G' ∨g H'` acting as `f` on `V` and `g` on `W`. -/
@[simps]
def Embedding.join (f : G ↪g G') (g : H ↪g H') : G ∨g H ↪g G' ∨g H' where
  toFun := Sum.map f g
  inj' := f.injective.sumMap g.injective
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp

lemma Embedding.toHom_join (f : G ↪g G') (g : H ↪g H') :
    (Embedding.join f g).toHom = Hom.join f.toHom g.toHom := rfl

lemma Embedding.join_comp_joinComm (f : G ↪g G') (g : H ↪g H') :
    comp (join g f) Iso.joinComm.toEmbedding = comp Iso.joinComm.toEmbedding (join f g) := by
  ext (v | w) <;> simp

lemma Embedding.join_join_comp_joinAssoc (f : G ↪g G') (g : H ↪g H') (h : I ↪g I') :
    comp (join f (join g h)) Iso.joinAssoc.toEmbedding =
      comp Iso.joinAssoc.toEmbedding (join (join f g) h) := by
  ext ((v | w) | u) <;> simp

/-- Congruence isomorphism for graph joins. -/
@[simps!, simps toEquiv]
def Iso.joinCongr (f : G ≃g G') (g : H ≃g H') : G ∨g H ≃g G' ∨g H' where
  toEquiv := f.toEquiv.sumCongr g.toEquiv
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp [f.map_rel_iff, g.map_rel_iff]

lemma Iso.toHom_joinCongr (f : G ≃g G') (g : H ≃g H') :
    (Iso.joinCongr f g).toHom = Hom.join f.toHom g.toHom := rfl

lemma Iso.toEmbedding_joinCongr (f : G ≃g G') (g : H ≃g H') :
    (Iso.joinCongr f g).toEmbedding = Embedding.join f.toEmbedding g.toEmbedding := rfl

lemma Iso.joinComm_comp_joinCongr (f : G ≃g G') (g : H ≃g H') :
    comp joinComm (joinCongr f g) = comp (joinCongr g f) joinComm := by
  ext (v | w) <;> simp

lemma Iso.joinAssoc_comp_joinCongr (f : G ≃g G') (g : H ≃g H') (h : I ≃g I') :
    comp joinAssoc (joinCongr (joinCongr f g) h) =
      comp (joinCongr f (joinCongr g h)) joinAssoc := by
  ext ((v | w) | u) <;> simp

/-- The edges of the join `G ∨g H` are in canonical bijection with the disjoint sum of the edges
of `G`, the edges of `H`, and all cross-pairs `V × W`. -/
def edgeSetJoinEquiv : (G ∨g H).edgeSet ≃ (G.edgeSet ⊕ H.edgeSet) ⊕ (V × W) where
  toFun := fun ⟨e, he⟩ ↦
    (e.fromRelNdrec (sym := (G ∨g H).symm) he (fun
      | .inl u, .inl v, h => (.inl (.inl ⟨s(u, v), h⟩) : (G.edgeSet ⊕ H.edgeSet) ⊕ (V × W))
      | .inr u, .inr v, h => .inl (.inr ⟨s(u, v), h⟩)
      | .inl u, .inr w, _ => .inr (u, w)
      | .inr w, .inl u, _ => .inr (u, w))
      (by rintro (u | u) (v | v) h <;> simp [Sym2.eq_swap]))
  invFun
    | .inl (.inl ⟨e, he⟩) =>
      (e.fromRelNdrec (sym := G.symm) he
        (fun u v h ↦ (⟨s(.inl u, .inl v), (join_adj_inl (G := G) (H := H)).mpr h⟩ :
          (G ∨g H).edgeSet)) <| by intro u v h; exact Subtype.ext Sym2.eq_swap)
    | .inl (.inr ⟨e, he⟩) =>
      (e.fromRelNdrec (sym := H.symm) he
        (fun u v h ↦ (⟨s(.inr u, .inr v), (join_adj_inr (G := G) (H := H)).mpr h⟩ :
          (G ∨g H).edgeSet)) <| by intro u v h; exact Subtype.ext Sym2.eq_swap)
    | .inr (u, w) => ⟨s(.inl u, .inr w), join_adj_inl_inr (G := G) (H := H) u w⟩
  left_inv := by
    rintro ⟨e, h⟩
    induction e using Sym2.ind with
    | _ x y =>
      cases x <;> cases y
      · rfl
      · rfl
      · exact Subtype.ext Sym2.eq_swap
      · rfl
  right_inv := by
    rintro ((⟨e, he⟩ | ⟨e, he⟩) | ⟨u, w⟩)
    · induction e using Sym2.ind with | _ u v => rfl
    · induction e using Sym2.ind with | _ u v => rfl
    · rfl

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

instance [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [LocallyFinite G] [LocallyFinite H] : LocallyFinite (G ∨g H) := by
  rintro (v | w) <;> simp only [neighborSet_join_inl, neighborSet_join_inr] <;>
    infer_instance

/-! ### Cliques, Independent Sets, and Colorability -/

lemma disjoint_map_inl_inr (s : Finset V) (t : Finset W) :
    Disjoint (s.map ⟨Sum.inl, Sum.inl_injective⟩) (t.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [Finset.disjoint_left]
  rintro _ h1 h2
  rcases mem_map.mp h1 with ⟨_, _, rfl⟩
  rcases mem_map.mp h2 with ⟨_, _, hw⟩
  cases hw

private lemma filterMap_getLeft_mem (t : Finset (V ⊕ W)) (v : V) :
    v ∈ t.filterMap Sum.getLeft? (by rintro (a | a) (b | b) c <;> simp_all [Sum.getLeft?]) ↔
      Sum.inl v ∈ t := by
  simp [Sum.getLeft?]

private lemma filterMap_getRight_mem (t : Finset (V ⊕ W)) (w : W) :
    w ∈ t.filterMap Sum.getRight? (by rintro (a | a) (b | b) c <;> simp_all [Sum.getRight?]) ↔
      Sum.inr w ∈ t := by
  simp [Sum.getRight?]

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

/-- Every clique in `G ⊕g H` lies entirely in `V` or entirely in `W`. -/
theorem isClique_sum_iff {s : Set (V ⊕ W)} :
    (G ⊕g H).IsClique s ↔
      (s ⊆ Set.range Sum.inl ∧ G.IsClique (Sum.inl ⁻¹' s)) ∨
      (s ⊆ Set.range Sum.inr ∧ H.IsClique (Sum.inr ⁻¹' s)) := by
  constructor
  · intro hs
    by_cases hV : ∃ v : V, Sum.inl v ∈ s
    · obtain ⟨v₀, hv₀⟩ := hV
      refine Or.inl ⟨fun x hx ↦ ?_, fun a ha b hb hab ↦ hs ha hb (by simpa using hab)⟩
      cases x with
      | inl v => exact ⟨v, rfl⟩
      | inr w => exact (not_adj_sum_inl_inr v₀ w (hs hv₀ hx (by simp))).elim
    · refine Or.inr ⟨fun x hx ↦ ?_, fun a ha b hb hab ↦ hs ha hb (by simpa using hab)⟩
      cases x with
      | inl v => exact (hV ⟨v, hx⟩).elim
      | inr w => exact ⟨w, rfl⟩
  · rintro (⟨hsub, hG⟩ | ⟨hsub, hH⟩) x hx y hy hxy
    · rcases hsub hx with ⟨u, rfl⟩
      rcases hsub hy with ⟨v, rfl⟩
      exact hG hx hy (fun h ↦ hxy (congrArg Sum.inl h))
    · rcases hsub hx with ⟨u, rfl⟩
      rcases hsub hy with ⟨v, rfl⟩
      exact hH hx hy (fun h ↦ hxy (congrArg Sum.inr h))

/-- Every independent set in `G ∨g H` is contained entirely in `V` or entirely in `W`. -/
theorem isIndepSet_join_iff {s : Set (V ⊕ W)} :
    (G ∨g H).IsIndepSet s ↔
      (s ⊆ Set.range Sum.inl ∧ G.IsIndepSet (Sum.inl ⁻¹' s)) ∨
      (s ⊆ Set.range Sum.inr ∧ H.IsIndepSet (Sum.inr ⁻¹' s)) := by
  simpa only [← isIndepSet_compl, compl_sum, compl_compl] using
    (isClique_sum_iff (G := Gᶜ) (H := Hᶜ) (s := s))

private lemma cliqueNum_le_cliqueNum_join_aux [Finite V] [Finite W] :
    (G ∨g H).cliqueNum ≤ G.cliqueNum + H.cliqueNum := by
  classical
  obtain ⟨t, ht⟩ := (G ∨g H).exists_isNClique_cliqueNum
  let tV := t.filterMap Sum.getLeft? (by rintro (a | a) (b | b) c <;> simp_all [Sum.getLeft?])
  let tW := t.filterMap Sum.getRight? (by rintro (a | a) (b | b) c <;> simp_all [Sum.getRight?])
  have hV : G.IsClique (tV : Set V) := fun a ha b hb hab ↦
    ht.1 ((filterMap_getLeft_mem t a).mp ha) ((filterMap_getLeft_mem t b).mp hb)
      (by simpa using hab)
  have hW : H.IsClique (tW : Set W) := fun a ha b hb hab ↦
    ht.1 ((filterMap_getRight_mem t a).mp ha) ((filterMap_getRight_mem t b).mp hb)
      (by simpa using hab)
  have hunion : t = (tV.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
      (tW.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr tV tW) := by
    ext (v | w)
    · simp [tV, Sum.getLeft?]
    · simp [tW, Sum.getRight?]
  rw [← ht.2, hunion, card_disjUnion, card_map, card_map]
  exact Nat.add_le_add hV.card_le_cliqueNum hW.card_le_cliqueNum

/-- The clique number of a graph join is the sum of the clique numbers of its factors. -/
theorem cliqueNum_join [Finite V] [Finite W] :
    (G ∨g H).cliqueNum = G.cliqueNum + H.cliqueNum := by
  refine le_antisymm cliqueNum_le_cliqueNum_join_aux ?_
  have : Finite (V ⊕ W) := by cases nonempty_fintype V; cases nonempty_fintype W; infer_instance
  obtain ⟨tV, htV⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨tW, htW⟩ := H.exists_isNClique_cliqueNum
  let t := (tV.map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
    (tW.map ⟨Sum.inr, Sum.inr_injective⟩) (disjoint_map_inl_inr tV tW)
  have ht_clq : (G ∨g H).IsClique (t : Set (V ⊕ W)) := by
    rw [isClique_join_iff]
    refine ⟨fun a ha b hb hab ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · simp only [t, coe_disjUnion, Set.mem_preimage, Set.mem_union, mem_coe, mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false] at ha hb
      exact htV.1 ha hb hab
    · simp only [t, coe_disjUnion, Set.mem_preimage, Set.mem_union, mem_coe, mem_map,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        exists_eq_right, false_or] at ha hb
      exact htW.1 ha hb hab
  have ht_card : #t = G.cliqueNum + H.cliqueNum := by
    rw [card_disjUnion, card_map, card_map, htV.2, htW.2]
  exact ht_card ▸ ht_clq.card_le_cliqueNum

private lemma cliqueNum_sum_le_aux [Finite V] [Finite W] :
    (G ⊕g H).cliqueNum ≤ max G.cliqueNum H.cliqueNum := by
  have : Finite (V ⊕ W) := by cases nonempty_fintype V; cases nonempty_fintype W; infer_instance
  obtain ⟨t, ht⟩ := (G ⊕g H).exists_isNClique_cliqueNum
  rw [← ht.2]
  rcases isClique_sum_iff.mp ht.1 with ⟨hsub, hG⟩ | ⟨hsub, hH⟩
  · let tV := t.filterMap Sum.getLeft? (by rintro (a | a) (b | b) c <;> simp_all [Sum.getLeft?])
    have ht_eq : t = tV.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (v | w)
      · simp [tV, Sum.getLeft?]
      · refine iff_of_false (fun hw ↦ ?_) (by simp)
        rcases hsub hw with ⟨_, h⟩; cases h
    have htV : G.IsClique (tV : Set V) := fun a ha b hb hab ↦
      hG ((filterMap_getLeft_mem t a).mp ha) ((filterMap_getLeft_mem t b).mp hb) hab
    rw [ht_eq, card_map]
    exact le_trans htV.card_le_cliqueNum (le_max_left _ _)
  · let tW := t.filterMap Sum.getRight? (by rintro (a | a) (b | b) c <;> simp_all [Sum.getRight?])
    have ht_eq : t = tW.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (v | w)
      · refine iff_of_false (fun hv ↦ ?_) (by simp)
        rcases hsub hv with ⟨_, h⟩; cases h
      · simp [tW, Sum.getRight?]
    have htW : H.IsClique (tW : Set W) := fun a ha b hb hab ↦
      hH ((filterMap_getRight_mem t a).mp ha) ((filterMap_getRight_mem t b).mp hb) hab
    rw [ht_eq, card_map]
    exact le_trans htW.card_le_cliqueNum (le_max_right _ _)

/-- The clique number of a disjoint graph sum is the maximum of the factor clique numbers. -/
theorem cliqueNum_sum [Finite V] [Finite W] :
    (G ⊕g H).cliqueNum = max G.cliqueNum H.cliqueNum := by
  have : Finite (V ⊕ W) := by cases nonempty_fintype V; cases nonempty_fintype W; infer_instance
  refine le_antisymm cliqueNum_sum_le_aux (max_le ?_ ?_)
  · obtain ⟨tV, htV⟩ := G.exists_isNClique_cliqueNum
    have hclq : (G ⊕g H).IsClique
        ((tV.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      intro x hx y hy hxy
      rcases mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases mem_map.mp hy with ⟨b, hb, rfl⟩
      exact htV.1 ha hb (fun h ↦ hxy (congrArg Sum.inl h))
    simpa [card_map, htV.2] using hclq.card_le_cliqueNum
  · obtain ⟨tW, htW⟩ := H.exists_isNClique_cliqueNum
    have hclq : (G ⊕g H).IsClique
        ((tW.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      intro x hx y hy hxy
      rcases mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases mem_map.mp hy with ⟨b, hb, rfl⟩
      exact htW.1 ha hb (fun h ↦ hxy (congrArg Sum.inr h))
    simpa [card_map, htW.2] using hclq.card_le_cliqueNum

/-- The independence number of a graph join is the maximum of the factor independence numbers. -/
theorem indepNum_join [Finite V] [Finite W] :
    (G ∨g H).indepNum = max G.indepNum H.indepNum := by
  rw [← cliqueNum_compl, compl_join, cliqueNum_sum, cliqueNum_compl, cliqueNum_compl]

/-- The independence number of a disjoint graph sum is the sum of the factor independence
numbers. -/
theorem indepNum_sum [Finite V] [Finite W] :
    (G ⊕g H).indepNum = G.indepNum + H.indepNum := by
  rw [← cliqueNum_compl, compl_sum, cliqueNum_join, cliqueNum_compl, cliqueNum_compl]

/-- Color `G ∨g H` with `γ ⊕ δ` given a coloring of `G` with `γ` and a coloring of `H` with `δ`. -/
def Coloring.join (cG : G.Coloring γ) (cH : H.Coloring δ) : (G ∨g H).Coloring (γ ⊕ δ) where
  toFun := Sum.map cG cH
  map_rel' {x y} hxy := by
    cases x <;> cases y <;> simp_all [cG.valid, cH.valid]

/-- A proper coloring of `G` with `m` colors and `H` with `n` colors yields a proper coloring of
`G ∨g H` with `m + n` colors. -/
def Coloring.joinFin {m n : ℕ} (cG : G.Coloring (Fin m)) (cH : H.Coloring (Fin n)) :
    (G ∨g H).Coloring (Fin (m + n)) :=
  (G ∨g H).recolorOfEmbedding
    ⟨Sum.elim (Fin.castAdd n) (Fin.natAdd m), by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Fin.castAdd_injective m n h)
      · exact absurd (congrArg Fin.val h) (by simp; omega)
      · exact absurd (congrArg Fin.val h) (by simp; omega)
      · exact congrArg Sum.inr (Fin.natAdd_injective n m h)⟩
    (cG.join cH)

theorem Colorable.join {m n : ℕ} (hG : G.Colorable m) (hH : H.Colorable n) :
    (G ∨g H).Colorable (m + n) :=
  ⟨hG.some.joinFin hH.some⟩

/-- `G ∨g H` is `k`-colorable if and only if `k = m + n` with `G` `m`-colorable and `H`
`n`-colorable. -/
theorem colorable_join_iff {k : ℕ} :
    (G ∨g H).Colorable k ↔ ∃ m n, m + n = k ∧ G.Colorable m ∧ H.Colorable n := by
  classical
  refine ⟨?_, fun ⟨_, _, h, hG, hH⟩ ↦ h ▸ hG.join hH⟩
  rintro ⟨c⟩
  let sV : Finset (Fin k) := univ.filter fun i ↦ ∃ v : V, c (.inl v) = i
  let sW : Finset (Fin k) := univ.filter fun i ↦ ∃ w : W, c (.inr w) = i
  have hdisj : Disjoint sV sW := Finset.disjoint_left.mpr fun i hiV hiW ↦ by
    obtain ⟨v, hv⟩ := (mem_filter.mp hiV).2
    obtain ⟨w, hw⟩ := (mem_filter.mp hiW).2
    exact c.valid (join_adj_inl_inr v w) (hv.trans hw.symm)
  have hcard_le : #sV + #sW ≤ k := by
    rw [← card_union_of_disjoint hdisj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin k)
  let cG : G.Coloring (Fin #sV) :=
    { toFun := fun v ↦ sV.equivFin ⟨c (.inl v), mem_filter.mpr ⟨mem_univ _, v, rfl⟩⟩
      map_rel' := fun hadj h ↦
        c.valid (join_adj_inl.mpr hadj) (congrArg Subtype.val (sV.equivFin.injective h)) }
  let cH : H.Coloring (Fin #sW) :=
    { toFun := fun w ↦ sW.equivFin ⟨c (.inr w), mem_filter.mpr ⟨mem_univ _, w, rfl⟩⟩
      map_rel' := fun hadj h ↦
        c.valid (join_adj_inr.mpr hadj) (congrArg Subtype.val (sW.equivFin.injective h)) }
  exact ⟨#sV, k - #sV, by omega, ⟨cG⟩, Colorable.mono (by omega) ⟨cH⟩⟩

private lemma chromaticNumber_join_le_coe_iff (k : ℕ) :
    (G ∨g H).chromaticNumber ≤ k ↔ G.chromaticNumber + H.chromaticNumber ≤ k := by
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
        exact ⟨m, k - m, by omega, chromaticNumber_le_iff_colorable.mp hG.le,
          Colorable.mono (by omega) (chromaticNumber_le_iff_colorable.mp hH.le)⟩

/-- The chromatic number of a graph join is the sum of the chromatic numbers of its factors,
unconditionally over arbitrary vertex types. -/
@[simp]
theorem chromaticNumber_join :
    (G ∨g H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  cases hL : (G ∨g H).chromaticNumber with
  | top =>
    cases hR : G.chromaticNumber + H.chromaticNumber with
    | top => rfl
    | coe k =>
      have hk := (chromaticNumber_join_le_coe_iff (G := G) (H := H) k).mpr hR.le
      simp [hL] at hk
  | coe a =>
    cases hR : G.chromaticNumber + H.chromaticNumber with
    | top =>
      have ha := (chromaticNumber_join_le_coe_iff (G := G) (H := H) a).mp hL.le
      simp [hR] at ha
    | coe b =>
      have hab : a ≤ b := by
        simpa [hL] using (chromaticNumber_join_le_coe_iff (G := G) (H := H) b).mpr hR.le
      have hba : b ≤ a := by
        simpa [hR] using (chromaticNumber_join_le_coe_iff (G := G) (H := H) a).mp hL.le
      exact congrArg Nat.cast (le_antisymm hab hba)

/-! ### Finite Degrees, Minimum Degree, and Edge Count -/

section Finite

variable [Fintype V] [Fintype W]

/-- Exact edge-count formula for the graph join `G ∨g H`. -/
theorem card_edgeFinset_join [Fintype G.edgeSet] [Fintype H.edgeSet]
    [Fintype (G ∨g H).edgeSet] :
    #(G ∨g H).edgeFinset = #G.edgeFinset + #H.edgeFinset + Fintype.card V * Fintype.card W := by
  simp only [edgeFinset_card, Fintype.card_congr edgeSetJoinEquiv, Fintype.card_sum,
    Fintype.card_prod]

variable [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem neighborFinset_join_inl (v : V) :
    (G ∨g H).neighborFinset (.inl v) =
      ((G.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((univ : Finset W).map ⟨Sum.inr, Sum.inr_injective⟩)
        (disjoint_map_inl_inr (G.neighborFinset v) univ) := by
  ext (v' | w') <;> simp

theorem neighborFinset_join_inr (w : W) :
    (G ∨g H).neighborFinset (.inr w) =
      ((univ : Finset V).map ⟨Sum.inl, Sum.inl_injective⟩).disjUnion
        ((H.neighborFinset w).map ⟨Sum.inr, Sum.inr_injective⟩)
        (disjoint_map_inl_inr univ (H.neighborFinset w)) := by
  ext (v' | w') <;> simp

theorem degree_join_inl (v : V) :
    (G ∨g H).degree (.inl v) = G.degree v + Fintype.card W := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_join_inl,
    card_disjUnion, card_map, card_map, card_univ]

theorem degree_join_inr (w : W) :
    (G ∨g H).degree (.inr w) = H.degree w + Fintype.card V := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_join_inr,
    card_disjUnion, card_map, card_map, card_univ, add_comm]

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
