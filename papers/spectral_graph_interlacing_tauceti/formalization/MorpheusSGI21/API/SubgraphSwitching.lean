-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.RegularEnsemble
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite-`n` Uniform McKay Subgraph, Short-Cycle, & `R`-Ball Local Tree-Defect Bounds (`OF-1B` Part A)

First-principles Mathlib4 `v4.36.0` foundation (`MorpheusSGI21.API.SubgraphSwitching`) for
Paper `#21` Open Problem 3 (`OF-1B` — uniform random `d`-regular loop-error hierarchy):

1. **Direct Finite-`n` Uniform McKay Subgraph Probability Bounds on `(𝒢_{n,d}, ℙ_{n,d})`:**
   - Exact natural-number switching double-counting (`mckay_cond_edge_card_bound`):
     `|S_{F ∪ {e}}| · (n d - d^2 - 4 d - |dirEdges(F)|) ≤ |S_F| · d^2`.
   - Exact finite-`n` single-edge and inductive `m`-edge subgraph probability bounds
     (`mckay_edge_prob_bound`, `mckay_subgraph_prob_bound`, `mckay_subgraph_prob_double_bound`):
     `ℙ_{n,d}(H ⊆ G) ≤ (d^2 / (n d - d^2 - 4 d - 2 m))^m ≤ (2 d / n)^m`.
2. **Symbolic `n`-Dependent Short-Cycle & `R`-Ball Local Tree-Defect Probability Bounds:**
   - Exact `L`-cycle expectation bound (`short_cycle_expectation_bound`) on `(𝒢_{n,d}, ℙ_{n,d})`:
     `𝔼_{n,d}[C_L^lab] ≤ n^L (d^2 / (n d - d^2 - 4 d - 2 L))^L`.
   - Exact rooted unicyclic `(s, L)`-lasso `R`-ball non-tree probability bound
     (`tree_ball_defect_prob_bound`, `tree_ball_defect_tendsto_zero`):
     `ℙ_{n,d}(Ω_tree(v₀, R)^c) ≤ C_tree(d, R) / n → 0` as `n → ∞`.
-/

namespace MorpheusSGI21.API

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal BigOperators

section McKaySubgraphBounds

/-- Finset of ordered directed edges `(u, v)` of a simple graph `F` on `Fin n`. -/
public noncomputable def dirEdges {n : ℕ} (F : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
  open Classical in
  Finset.univ.filter fun p : Fin n × Fin n => F.Adj p.1 p.2

/-- Exact cardinality of `{G ∈ 𝒢_{n,d} | F ≤ G}`. -/
public noncomputable def subgraphCount (n d : ℕ) (F : SimpleGraph (Fin n)) : ℕ :=
  open Classical in
  (Finset.univ.filter fun G : RegularGraph n d => F ≤ G.1).card

/-- Exact uniform probability `ℙ_{n,d}(F ≤ G)` as a real number in `[0, 1]`. -/
public noncomputable def subgraphProb (n d : ℕ) (F : SimpleGraph (Fin n)) : ℝ :=
  (subgraphCount n d F : ℝ) / (Fintype.card (RegularGraph n d) : ℝ)

/-- Exact bridge between `uniformRegularMeasure n d {G | F ≤ G}` and `subgraphProb n d F`. -/
public theorem uniformRegularMeasure_subgraph_eq (n d : ℕ) (F : SimpleGraph (Fin n)) :
    uniformRegularMeasure n d {G : RegularGraph n d | F ≤ G.1} =
      ENNReal.ofReal (subgraphProb n d F) := by
  classical
  rw [uniformRegularMeasure_apply, subgraphProb]
  have hS : {G : RegularGraph n d | F ≤ G.1} =
      ↑(Finset.univ.filter fun G : RegularGraph n d => F ≤ G.1) := by
    ext G; simp
  rw [hS, Measure.count_apply_finset' (DiscreteMeasurableSpace.forall_measurableSet _)]
  by_cases hcard : Fintype.card (RegularGraph n d) = 0
  · have hEmpty : IsEmpty (RegularGraph n d) := Fintype.card_eq_zero_iff.mp hcard
    have hsub0 : subgraphCount n d F = 0 := by
      simp [subgraphCount, Finset.univ_eq_empty]
    simp [hsub0]
  · have hpos : (0 : ℝ) < (Fintype.card (RegularGraph n d) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hcnt : ((Finset.univ.filter fun G : RegularGraph n d => F ≤ G.1).card : ℝ≥0∞) =
        ENNReal.ofReal (subgraphCount n d F : ℝ) := by
      rw [ENNReal.ofReal_natCast]; rfl
    have hinv : ((Fintype.card (RegularGraph n d) : ℝ≥0∞))⁻¹ =
        ENNReal.ofReal ((Fintype.card (RegularGraph n d) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
    rw [hcnt, hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), div_eq_inv_mul]

/-- Insert an undirected edge `{u, v}` (when `u ≠ v`) into `F : SimpleGraph (Fin n)`. -/
public def insertEdge {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := F.Adj x y ∨ (isPair u v x y ∧ x ≠ y)
  symm := ⟨by
    intro x y h
    rcases h with hadj | ⟨hp, hne⟩
    · exact Or.inl hadj.symm
    · exact Or.inr ⟨isPair_symm hp, hne.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with hadj | ⟨_, hne⟩
    · exact F.ne_of_adj hadj rfl
    · exact hne rfl⟩

public lemma insertEdge_le_iff {n : ℕ} {F G : SimpleGraph (Fin n)} {u v : Fin n} (huv : u ≠ v) :
    insertEdge F u v ≤ G ↔ F ≤ G ∧ G.Adj u v := by
  constructor
  · intro h
    refine ⟨fun x y hxy => h (Or.inl hxy), h (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)⟩
  · rintro ⟨hFG, hadj⟩ x y hxy
    rcases hxy with hF | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact hFG hF
    · exact hadj
    · exact hadj.symm

public lemma dirEdges_insertEdge_card_le {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    (dirEdges (insertEdge F u v)).card ≤ (dirEdges F).card + 2 := by
  classical
  have hsub : dirEdges (insertEdge F u v) ⊆ dirEdges F ∪ {(u, v), (v, u)} := by
    intro p hp
    rcases p with ⟨x, y⟩
    have h := (Finset.mem_filter.mp hp).2
    rcases h with hF | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)
    · exact Finset.mem_union_right _ (by simp)
    · exact Finset.mem_union_right _ (by simp)
  have hpair : ({(u, v), (v, u)} : Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
  calc
    (dirEdges (insertEdge F u v)).card ≤ (dirEdges F ∪ {(u, v), (v, u)}).card :=
      Finset.card_le_card hsub
    _ ≤ (dirEdges F).card + ({(u, v), (v, u)} : Finset (Fin n × Fin n)).card :=
      Finset.card_union_le _ _
    _ ≤ (dirEdges F).card + 2 := Nat.add_le_add_left hpair _

private lemma card_nbr_eq_d {n d : ℕ} (G : RegularGraph n d) (u : Fin n) :
    open Classical in
    (Finset.univ.filter fun w : Fin n => G.1.Adj u w).card = d := by
  classical
  have hset : (G.1.neighborSet u).toFinset = Finset.univ.filter fun w : Fin n => G.1.Adj u w := by
    ext w; simp [SimpleGraph.mem_neighborSet]
  rw [← hset, ← Set.ncard_eq_toFinset_card']
  exact G.2 u

private lemma mckaySwitch_preserves_subgraph {n d : ℕ} {F : SimpleGraph (Fin n)}
    {G : RegularGraph n d} {q : SwitchQuad n}
    (hFG : F ≤ G.1) (hq : SwitchAdmissible G.1 q)
    (hnot1 : ¬ F.Adj q.u₁ q.v₁) (hnot2 : ¬ F.Adj q.u₂ q.v₂) :
    F ≤ (mckaySwitch G q).1 := by
  intro x y hxy
  rw [mckaySwitch_val_of_admissible hq, mckaySwitchGraph_adj]
  refine Or.inl ⟨hFG hxy, ?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnot1 hxy
    · exact hnot1 hxy.symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hnot2 hxy
    · exact hnot2 hxy.symm

/-- **Exact Finite-`n` McKay Switching Double-Counting Cardinality Bound:**
    For EVERY `n, d`, EVERY fixed subgraph `F : SimpleGraph (Fin n)`, and EVERY non-edge
    `{u₁, v₁} ∉ E(F)` (`u₁ ≠ v₁`), whenever `2 d^2 + 4 d + |dirEdges(F)| ≤ n d`:
    `|{G ∈ 𝒢_{n,d} : F ∪ {u₁v₁} ≤ G}| · (n d - d^2 - 4 d - |dirEdges(F)|) ≤
      |{G ∈ 𝒢_{n,d} : F ≤ G}| · d^2`. -/
public theorem mckay_cond_edge_card_bound (n d : ℕ) (F : SimpleGraph (Fin n))
    {u₁ v₁ : Fin n} (huv : u₁ ≠ v₁) (hnotF : ¬ F.Adj u₁ v₁)
    (hnd : 2 * d ^ 2 + 4 * d + (dirEdges F).card ≤ n * d) :
    subgraphCount n d (insertEdge F u₁ v₁) * (n * d - d ^ 2 - 4 * d - (dirEdges F).card) ≤
      subgraphCount n d F * d ^ 2 := by
  classical
  set S_F : Finset (RegularGraph n d) := Finset.univ.filter fun G => F ≤ G.1
  set S1 : Finset (RegularGraph n d) := Finset.univ.filter fun G => insertEdge F u₁ v₁ ≤ G.1
  set S0 : Finset (RegularGraph n d) := Finset.univ.filter fun G => F ≤ G.1 ∧ ¬ G.1.Adj u₁ v₁
  have hS1_eq : S1 = Finset.univ.filter fun G => F ≤ G.1 ∧ G.1.Adj u₁ v₁ := by
    ext G; simp [S1, insertEdge_le_iff huv]
  have hpart : S1.card + S0.card = S_F.card := by
    rw [hS1_eq]
    have hdisj : Disjoint (Finset.univ.filter fun G : RegularGraph n d => F ≤ G.1 ∧ G.1.Adj u₁ v₁) S0 := by
      rw [Finset.disjoint_left]
      intro G h1 h0
      exact (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h1).2.2
    have hunion : (Finset.univ.filter fun G : RegularGraph n d => F ≤ G.1 ∧ G.1.Adj u₁ v₁) ∪ S0 = S_F := by
      ext G
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S0, S_F]
      by_cases h : G.1.Adj u₁ v₁ <;> tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  set P : Finset (RegularGraph n d × (Fin n × Fin n)) :=
    (S1 ×ˢ Finset.univ).filter fun x =>
      SwitchAdmissible x.1.1 ⟨u₁, v₁, x.2.1, x.2.2⟩ ∧ ¬ F.Adj x.2.1 x.2.2
  set Q : Finset (RegularGraph n d × (Fin n × Fin n)) :=
    (S0 ×ˢ Finset.univ).filter fun x =>
      x.1.1.Adj u₁ x.2.1 ∧ x.1.1.Adj v₁ x.2.2
  have hP_lower : S1.card * (n * d - 2 * d ^ 2 - 4 * d - (dirEdges F).card) ≤ P.card := by
    have hP_sigma :
        P.card = ∑ G ∈ S1,
          (Finset.univ.filter fun p : Fin n × Fin n =>
            SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩ ∧ ¬ F.Adj p.1 p.2).card := by
      let f : (Σ _ : RegularGraph n d, Fin n × Fin n) ↪ RegularGraph n d × (Fin n × Fin n) :=
        ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; subst h1; subst h2; rfl⟩
      have hEq : P = (S1.sigma fun G => Finset.univ.filter fun p : Fin n × Fin n =>
          SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩ ∧ ¬ F.Adj p.1 p.2).map f := by
        ext ⟨G, p⟩
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and,
          Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨hG, hcond⟩; exact ⟨G, p, ⟨hG, hcond⟩, rfl⟩
        · rintro ⟨G', p', ⟨hG', hcond⟩, heq⟩
          have h1 : G' = G := congrArg Prod.fst heq
          have h2 : p' = p := congrArg Prod.snd heq
          subst h1; subst h2; exact ⟨hG', hcond⟩
      rw [hEq, Finset.card_map, Finset.card_sigma]
    rw [hP_sigma]
    calc
      S1.card * (n * d - 2 * d ^ 2 - 4 * d - (dirEdges F).card)
          = ∑ _G ∈ S1, (n * d - 2 * d ^ 2 - 4 * d - (dirEdges F).card) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ G ∈ S1,
            (Finset.univ.filter fun p : Fin n × Fin n =>
              SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩ ∧ ¬ F.Adj p.1 p.2).card := by
            refine Finset.sum_le_sum fun G hG => ?_
            have hadj : G.1.Adj u₁ v₁ := by
              rw [hS1_eq] at hG; exact (Finset.mem_filter.mp hG).2.2
            have hdef := switching_boundary_defect_bound G hadj
            set A : Finset (Fin n × Fin n) :=
              Finset.univ.filter fun p => SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩
            set A_good : Finset (Fin n × Fin n) :=
              Finset.univ.filter fun p => SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩ ∧ ¬ F.Adj p.1 p.2
            have hsub : A ⊆ A_good ∪ dirEdges F := by
              intro p hp
              by_cases hFp : F.Adj p.1 p.2
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFp⟩)
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2, hFp⟩)
            have hcardA : A.card = admSwitchCount G u₁ v₁ := rfl
            have hle : A.card ≤ A_good.card + (dirEdges F).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            omega
  have hP_le_Q : P.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn
      (fun x => (mckaySwitch x.1 ⟨u₁, v₁, x.2.1, x.2.2⟩, x.2)) ?_ ?_
    · intro x hx
      rcases x with ⟨G, u₂, v₂⟩
      have hx' := Finset.mem_filter.mp hx
      have hG1 : G ∈ S1 := (Finset.mem_product.mp hx'.1).1
      rw [hS1_eq] at hG1
      have hFG : F ≤ G.1 := (Finset.mem_filter.mp hG1).2.1
      have hq : SwitchAdmissible G.1 ⟨u₁, v₁, u₂, v₂⟩ := hx'.2.1
      have hnot2 : ¬ F.Adj u₂ v₂ := hx'.2.2
      have hpres : F ≤ (mckaySwitch G ⟨u₁, v₁, u₂, v₂⟩).1 :=
        mckaySwitch_preserves_subgraph hFG hq hnotF hnot2
      have hpart_adm := mckaySwitch_admissible hq
      rcases hpart_adm with ⟨_, _, _, _, _, _, he13, he24, hne12, _⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpres, hne12⟩,
          Finset.mem_univ _⟩, he13, he24⟩
    · intro x hx y hy hxy
      rcases x with ⟨G, u₂, v₂⟩
      rcases y with ⟨G', u₂', v₂'⟩
      have hp_eq : (u₂, v₂) = (u₂', v₂') := congrArg Prod.snd hxy
      have hu : u₂ = u₂' := congrArg Prod.fst hp_eq
      have hv : v₂ = v₂' := congrArg Prod.snd hp_eq
      subst hu; subst hv
      have hG_eq : mckaySwitch G ⟨u₁, v₁, u₂, v₂⟩ = mckaySwitch G' ⟨u₁, v₁, u₂, v₂⟩ :=
        congrArg Prod.fst hxy
      have hq : SwitchAdmissible G.1 ⟨u₁, v₁, u₂, v₂⟩ := (Finset.mem_filter.mp hx).2.1
      have hq' : SwitchAdmissible G'.1 ⟨u₁, v₁, u₂, v₂⟩ := (Finset.mem_filter.mp hy).2.1
      have hGG' : G = G' := by
        calc
          G = mckaySwitch (mckaySwitch G ⟨u₁, v₁, u₂, v₂⟩) (SwitchQuad.partner ⟨u₁, v₁, u₂, v₂⟩) :=
              (mckaySwitch_involutive hq).symm
          _ = mckaySwitch (mckaySwitch G' ⟨u₁, v₁, u₂, v₂⟩) (SwitchQuad.partner ⟨u₁, v₁, u₂, v₂⟩) := by
              rw [hG_eq]
          _ = G' := mckaySwitch_involutive hq'
      subst hGG'; rfl
  have hQ_upper : Q.card ≤ S0.card * d ^ 2 := by
    have hQ_sigma :
        Q.card = ∑ H ∈ S0,
          (Finset.univ.filter fun p : Fin n × Fin n => H.1.Adj u₁ p.1 ∧ H.1.Adj v₁ p.2).card := by
      let f : (Σ _ : RegularGraph n d, Fin n × Fin n) ↪ RegularGraph n d × (Fin n × Fin n) :=
        ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; subst h1; subst h2; rfl⟩
      have hEq : Q = (S0.sigma fun H => Finset.univ.filter fun p : Fin n × Fin n =>
          H.1.Adj u₁ p.1 ∧ H.1.Adj v₁ p.2).map f := by
        ext ⟨H, p⟩
        simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, true_and,
          Finset.mem_map, Finset.mem_sigma, Sigma.exists]
        constructor
        · rintro ⟨hH, hcond⟩; exact ⟨H, p, ⟨hH, hcond⟩, rfl⟩
        · rintro ⟨H', p', ⟨hH', hcond⟩, heq⟩
          have h1 : H' = H := congrArg Prod.fst heq
          have h2 : p' = p := congrArg Prod.snd heq
          subst h1; subst h2; exact ⟨hH', hcond⟩
      rw [hEq, Finset.card_map, Finset.card_sigma]
    have hQ_eq : Q.card = S0.card * d ^ 2 := by
      rw [hQ_sigma]
      calc
        ∑ H ∈ S0, (Finset.univ.filter fun p : Fin n × Fin n => H.1.Adj u₁ p.1 ∧ H.1.Adj v₁ p.2).card
            = ∑ H ∈ S0, d ^ 2 := by
              refine Finset.sum_congr rfl fun H _ => ?_
              have hprod :
                  (Finset.univ.filter fun p : Fin n × Fin n => H.1.Adj u₁ p.1 ∧ H.1.Adj v₁ p.2) =
                    (Finset.univ.filter fun w : Fin n => H.1.Adj u₁ w) ×ˢ
                      (Finset.univ.filter fun w : Fin n => H.1.Adj v₁ w) := by
                ext ⟨a, b⟩; simp
              rw [hprod, Finset.card_product, card_nbr_eq_d H u₁, card_nbr_eq_d H v₁, pow_two]
        _ = S0.card * d ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    exact le_of_eq hQ_eq
  have hcomb : S1.card * (n * d - 2 * d ^ 2 - 4 * d - (dirEdges F).card) ≤ S0.card * d ^ 2 :=
    hP_lower.trans (hP_le_Q.trans hQ_upper)
  have hadd :
      (n * d - 2 * d ^ 2 - 4 * d - (dirEdges F).card) + d ^ 2 =
        n * d - d ^ 2 - 4 * d - (dirEdges F).card := by omega
  have hS1_def : subgraphCount n d (insertEdge F u₁ v₁) = S1.card := rfl
  have hSF_def : subgraphCount n d F = S_F.card := rfl
  rw [hS1_def, hSF_def, ← hadd, mul_add]
  calc
    S1.card * (n * d - 2 * d ^ 2 - 4 * d - (dirEdges F).card) + S1.card * d ^ 2
        ≤ S0.card * d ^ 2 + S1.card * d ^ 2 := Nat.add_le_add_right hcomb _
    _ = (S1.card + S0.card) * d ^ 2 := by ring
    _ = S_F.card * d ^ 2 := by rw [hpart]

/-- **Exact Finite-`n` Conditional Edge Probability Bound on `(𝒢_{n,d}, ℙ_{n,d})`:**
    `ℙ_{n,d}(F ∪ {u₁v₁} ≤ G) ≤ (d^2 / (n d - d^2 - 4 d - |dirEdges(F)|)) · ℙ_{n,d}(F ≤ G)`. -/
public theorem mckay_cond_edge_prob_bound (n d : ℕ) [Nonempty (RegularGraph n d)]
    (F : SimpleGraph (Fin n)) {u₁ v₁ : Fin n} (huv : u₁ ≠ v₁) (hnotF : ¬ F.Adj u₁ v₁)
    (hnd : 2 * d ^ 2 + 4 * d + (dirEdges F).card < n * d) :
    subgraphProb n d (insertEdge F u₁ v₁) ≤
      ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ))) *
        subgraphProb n d F := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (RegularGraph n d) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hnat := mckay_cond_edge_card_bound n d F huv hnotF (Nat.le_of_lt hnd)
  have hden_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ) := by
    have hlt : ((2 * d ^ 2 + 4 * d + (dirEdges F).card : ℕ) : ℝ) < ((n * d : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnd
    push_cast at hlt
    have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hcast :
      (subgraphCount n d (insertEdge F u₁ v₁) : ℝ) *
          ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ)) ≤
        (subgraphCount n d F : ℝ) * (d : ℝ) ^ 2 := by
    have hsub_cast :
        ((n * d - d ^ 2 - 4 * d - (dirEdges F).card : ℕ) : ℝ) =
          (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ) := by
      have h1 : d ^ 2 + 4 * d + (dirEdges F).card ≤ n * d := by omega
      have h2 : n * d - d ^ 2 - 4 * d - (dirEdges F).card =
          n * d - (d ^ 2 + 4 * d + (dirEdges F).card) := by omega
      rw [h2, Nat.cast_sub h1]
      push_cast; ring
    have hreal : ((subgraphCount n d (insertEdge F u₁ v₁) *
        (n * d - d ^ 2 - 4 * d - (dirEdges F).card) : ℕ) : ℝ) ≤
        ((subgraphCount n d F * d ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    rwa [hsub_cast] at hreal
  rw [subgraphProb, subgraphProb]
  have hstep :
      (subgraphCount n d (insertEdge F u₁ v₁) : ℝ) ≤
        ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ))) *
          (subgraphCount n d F : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  calc
    (subgraphCount n d (insertEdge F u₁ v₁) : ℝ) / (Fintype.card (RegularGraph n d) : ℝ)
        ≤ (((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ))) *
            (subgraphCount n d F : ℝ)) / (Fintype.card (RegularGraph n d) : ℝ) :=
          div_le_div_of_nonneg_right hstep hcard_pos.le
    _ = ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges F).card : ℝ))) *
          ((subgraphCount n d F : ℝ) / (Fintype.card (RegularGraph n d) : ℝ)) := by ring

/-- **Exact Finite-`n` Single-Edge Probability Bound on `(𝒢_{n,d}, ℙ_{n,d})`:**
    `ℙ_{n,d}(u₁ ~_G v₁) ≤ d^2 / (n d - d^2 - 4 d)` whenever `2 d^2 + 4 d < n d`. -/
public theorem mckay_edge_prob_bound (n d : ℕ) [Nonempty (RegularGraph n d)]
    {u₁ v₁ : Fin n} (huv : u₁ ≠ v₁) (hnd : 2 * d ^ 2 + 4 * d < n * d) :
    uniformRegularMeasure n d {G : RegularGraph n d | G.1.Adj u₁ v₁} ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ))) := by
  have hbot : (dirEdges (⊥ : SimpleGraph (Fin n))).card = 0 := by
    classical simp [dirEdges]
  have hset : {G : RegularGraph n d | G.1.Adj u₁ v₁} =
      {G : RegularGraph n d | insertEdge (⊥ : SimpleGraph (Fin n)) u₁ v₁ ≤ G.1} := by
    ext G; simp [insertEdge_le_iff huv]
  rw [hset, uniformRegularMeasure_subgraph_eq]
  apply ENNReal.ofReal_le_ofReal
  have hcond := mckay_cond_edge_prob_bound n d (⊥ : SimpleGraph (Fin n)) huv (by simp) (by omega)
  rw [hbot] at hcond
  have hprob_bot : subgraphProb n d (⊥ : SimpleGraph (Fin n)) = 1 := by
    classical
    have hcnt : subgraphCount n d (⊥ : SimpleGraph (Fin n)) = Fintype.card (RegularGraph n d) := by
      simp [subgraphCount]
    have hne : (Fintype.card (RegularGraph n d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [subgraphProb, hcnt, div_self hne]
  rw [hprob_bot, mul_one, Nat.cast_zero, sub_zero] at hcond
  exact hcond

/-- Simple graph generated by a list of vertex pairs `edges : List (Fin n × Fin n)`. -/
public def graphOfEdges {n : ℕ} : List (Fin n × Fin n) → SimpleGraph (Fin n)
  | [] => ⊥
  | (u, v) :: rest => insertEdge (graphOfEdges rest) u v

/-- Predicate certifying that every entry in `edges` is a non-loop and pairwise distinct as
    an undirected edge (so each step in the McKay switching induction adds a genuinely new edge). -/
public def EdgeListDistinct {n : ℕ} : List (Fin n × Fin n) → Prop
  | [] => True
  | (u, v) :: rest => u ≠ v ∧ ¬ (graphOfEdges rest).Adj u v ∧ EdgeListDistinct rest

public lemma dirEdges_graphOfEdges_card_le {n : ℕ} (edges : List (Fin n × Fin n)) :
    (dirEdges (graphOfEdges edges)).card ≤ 2 * edges.length := by
  induction edges with
  | nil =>
    classical simp [graphOfEdges, dirEdges]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [graphOfEdges, List.length_cons]
    have hstep := dirEdges_insertEdge_card_le (graphOfEdges rest) u v
    omega

/-- **Exact Finite-`n` Inductive `m`-Edge Subgraph Probability Bound on `(𝒢_{n,d}, ℙ_{n,d})`:**
    For EVERY `m`-edge distinct edge list `edges` whenever `2 d^2 + 4 d + 2 m < n d`:
    `ℙ_{n,d}(H_edges ≤ G) ≤ (d^2 / (n d - d^2 - 4 d - 2 m))^m`. -/
public theorem mckay_subgraph_prob_bound_real (n d : ℕ) [Nonempty (RegularGraph n d)]
    (edges : List (Fin n × Fin n)) (hdist : EdgeListDistinct edges)
    (hnd : 2 * d ^ 2 + 4 * d + 2 * edges.length < n * d) :
    subgraphProb n d (graphOfEdges edges) ≤
      ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (edges.length : ℝ))) ^
        edges.length := by
  suffices hgen : ∀ (M : ℕ) (es : List (Fin n × Fin n)),
      EdgeListDistinct es → es.length ≤ M → 2 * d ^ 2 + 4 * d + 2 * M < n * d →
      subgraphProb n d (graphOfEdges es) ≤
        ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ))) ^
          es.length from
    hgen edges.length edges hdist le_rfl hnd
  intro M es
  induction es with
  | nil =>
    intro _ _ _
    classical
    have hcnt : subgraphCount n d (⊥ : SimpleGraph (Fin n)) = Fintype.card (RegularGraph n d) := by
      simp [subgraphCount]
    have hne : (Fintype.card (RegularGraph n d) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [graphOfEdges, List.length_nil, pow_zero, subgraphProb, hcnt, div_self hne]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    rintro ⟨huv, hnot, hdist_r⟩ hlen hM
    simp only [graphOfEdges, List.length_cons] at hlen ⊢
    have hdir : (dirEdges (graphOfEdges rest)).card ≤ 2 * rest.length :=
      dirEdges_graphOfEdges_card_le rest
    have hcond := mckay_cond_edge_prob_bound n d (graphOfEdges rest) huv hnot (by omega)
    have hdenM_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ) := by
      have hlt : ((2 * d ^ 2 + 4 * d + 2 * M : ℕ) : ℝ) < ((n * d : ℕ) : ℝ) := Nat.cast_lt.mpr hM
      push_cast at hlt
      have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
      linarith
    have hden_ge :
        (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ) ≤
          (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges (graphOfEdges rest)).card : ℝ) := by
      have hle : ((dirEdges (graphOfEdges rest)).card : ℝ) ≤ 2 * (M : ℝ) := by
        have hnat : (dirEdges (graphOfEdges rest)).card ≤ 2 * M := by omega
        exact_mod_cast hnat
      linarith
    have hfac_le :
        (d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - ((dirEdges (graphOfEdges rest)).card : ℝ)) ≤
          (d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hdenM_pos hden_ge
    have hih := ih hdist_r (by omega) hM
    have hprob_nn : 0 ≤ subgraphProb n d (graphOfEdges rest) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hfacM_nn : 0 ≤ (d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ)) :=
      div_nonneg (sq_nonneg _) hdenM_pos.le
    calc
      subgraphProb n d (insertEdge (graphOfEdges rest) u v)
          ≤ ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) -
              ((dirEdges (graphOfEdges rest)).card : ℝ))) * subgraphProb n d (graphOfEdges rest) := hcond
      _ ≤ ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ))) *
            subgraphProb n d (graphOfEdges rest) :=
          mul_le_mul_of_nonneg_right hfac_le hprob_nn
      _ ≤ ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ))) *
            (((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ))) ^ rest.length) :=
          mul_le_mul_of_nonneg_left hih hfacM_nn
      _ = ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (M : ℝ))) ^
            (rest.length + 1) := (pow_succ' _ rest.length).symm

/-- Measure-theoretic version of `mckay_subgraph_prob_bound_real`. -/
public theorem mckay_subgraph_prob_bound (n d : ℕ) [Nonempty (RegularGraph n d)]
    (edges : List (Fin n × Fin n)) (hdist : EdgeListDistinct edges)
    (hnd : 2 * d ^ 2 + 4 * d + 2 * edges.length < n * d) :
    uniformRegularMeasure n d {G : RegularGraph n d | graphOfEdges edges ≤ G.1} ≤
      ENNReal.ofReal
        (((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (edges.length : ℝ))) ^
          edges.length) := by
  rw [uniformRegularMeasure_subgraph_eq]
  exact ENNReal.ofReal_le_ofReal (mckay_subgraph_prob_bound_real n d edges hdist hnd)

/-- Clean `(2 d / n)^m` finite-`n` subgraph probability envelope whenever
    `2 (d^2 + 4 d + 2 m) ≤ n d` (`n ≥ 1, d ≥ 1`). -/
public theorem mckay_subgraph_prob_double_bound (n d : ℕ) [Nonempty (RegularGraph n d)]
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (edges : List (Fin n × Fin n)) (hdist : EdgeListDistinct edges)
    (hnd : 2 * (d ^ 2 + 4 * d + 2 * edges.length) ≤ n * d) :
    uniformRegularMeasure n d {G : RegularGraph n d | graphOfEdges edges ≤ G.1} ≤
      ENNReal.ofReal ((2 * (d : ℝ) / (n : ℝ)) ^ edges.length) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hstrict : 2 * d ^ 2 + 4 * d + 2 * edges.length < n * d := by nlinarith
  have hbase := mckay_subgraph_prob_bound_real n d edges hdist hstrict
  have hnd_r : 2 * ((d : ℝ) ^ 2 + 4 * (d : ℝ) + 2 * (edges.length : ℝ)) ≤ (n : ℝ) * (d : ℝ) := by
    exact_mod_cast hnd
  have hden_ge : (n : ℝ) * (d : ℝ) / 2 ≤
      (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (edges.length : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (edges.length : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) * (d : ℝ) / 2 := by positivity
    linarith
  have hfac_le :
      (d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (edges.length : ℝ)) ≤
        2 * (d : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hden_pos hn_pos]
    nlinarith
  rw [uniformRegularMeasure_subgraph_eq]
  apply ENNReal.ofReal_le_ofReal
  exact hbase.trans (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) hden_pos.le) hfac_le _)

end McKaySubgraphBounds

section ShortCycleAndTreeDefect

private lemma isPair_comm {α : Type*} {a b x y : α} (h : isPair a b x y) : isPair x y a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma graphOfEdges_adj_iff {n : ℕ} (edges : List (Fin n × Fin n)) (x y : Fin n) :
    (graphOfEdges edges).Adj x y ↔ ∃ e ∈ edges, isPair e.1 e.2 x y ∧ x ≠ y := by
  induction edges with
  | nil => simp [graphOfEdges]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [graphOfEdges, insertEdge, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro (hrest | ⟨hp, hne⟩)
      · exact Or.inr (ih.mp hrest)
      · exact Or.inl ⟨hp, hne⟩
    · rintro (⟨hp, hne⟩ | hrest)
      · exact Or.inr ⟨hp, hne⟩
      · exact Or.inl (ih.mpr hrest)

private lemma edgeListDistinct_of_pairwise {n : ℕ} (edges : List (Fin n × Fin n))
    (hnl : ∀ e ∈ edges, e.1 ≠ e.2)
    (hpw : edges.Pairwise fun a b => ¬ isPair a.1 a.2 b.1 b.2) :
    EdgeListDistinct edges := by
  induction edges with
  | nil => trivial
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    rw [List.pairwise_cons] at hpw
    refine ⟨hnl (u, v) (List.mem_cons_self ..), ?_,
      ih (fun x hx => hnl x (List.mem_cons_of_mem _ hx)) hpw.2⟩
    intro hadj
    rcases (graphOfEdges_adj_iff rest u v).mp hadj with ⟨e', he', hp, _⟩
    exact hpw.1 e' he' (isPair_comm hp)

private lemma cycle_no_reverse_edge {L : ℕ} (hL : 3 ≤ L) {i j : Fin L}
    (ha : j.1 = (i.1 + 1) % L) (hb : (j.1 + 1) % L = i.1) : False := by
  have hi := i.2
  by_cases h1 : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt h1] at ha
    rw [ha] at hb
    by_cases h2 : i.1 + 2 < L
    · rw [Nat.mod_eq_of_lt h2] at hb; omega
    · have : i.1 + 1 + 1 = L := by omega
      rw [this, Nat.mod_self] at hb; omega
  · have hiL : i.1 + 1 = L := by omega
    rw [hiL, Nat.mod_self] at ha
    rw [ha, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hb
    omega

/-- Directed edge list of a labeled `L`-cycle (`L ≥ 3`) along an injective map `c : Fin L ↪ Fin n`. -/
public def cycleEdges {n : ℕ} (L : ℕ) (hL : 3 ≤ L) (c : Fin L ↪ Fin n) : List (Fin n × Fin n) :=
  (List.finRange L).map fun i => (c i, c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)

public lemma cycleEdges_length {n : ℕ} (L : ℕ) (hL : 3 ≤ L) (c : Fin L ↪ Fin n) :
    (cycleEdges L hL c).length = L := by
  simp [cycleEdges]

public lemma cycleEdges_distinct {n : ℕ} (L : ℕ) (hL : 3 ≤ L) (c : Fin L ↪ Fin n) :
    EdgeListDistinct (cycleEdges L hL c) := by
  apply edgeListDistinct_of_pairwise
  · intro e he
    simp only [cycleEdges, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    intro heq
    have hval : i.1 = (i.1 + 1) % L := congrArg Fin.val (c.injective heq)
    have hi := i.2
    by_cases hlast : i.1 + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have : i.1 + 1 = L := by omega
      rw [this, Nat.mod_self] at hval; omega
  · rw [cycleEdges, List.pairwise_map]
    refine (List.nodup_finRange L).imp ?_
    intro i j hij hp
    rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hij (c.injective h1.symm)
    · exact cycle_no_reverse_edge hL
        (congrArg Fin.val (c.injective h1)) (congrArg Fin.val (c.injective h2))

/-- Number of labeled `L`-cycles (`Fin L ↪ Fin n`) contained in `G : RegularGraph n d`. -/
public noncomputable def labeledCycleCount {n d : ℕ} (L : ℕ) (hL : 3 ≤ L)
    (G : RegularGraph n d) : ℕ :=
  open Classical in
  (Finset.univ.filter fun c : Fin L ↪ Fin n => graphOfEdges (cycleEdges L hL c) ≤ G.1).card

/-- **Symbolic `n`-Dependent Short-Cycle Expectation Bound on `(𝒢_{n,d}, ℙ_{n,d})`:**
    For EVERY `n, d, L` (`3 ≤ L`) with `2 d^2 + 4 d + 2 L < n d`:
    `𝔼_{n,d}[C_L^lab] ≤ n^L · (d^2 / (n d - d^2 - 4 d - 2 L))^L`. -/
public theorem short_cycle_expectation_bound (n d : ℕ) [Nonempty (RegularGraph n d)]
    (L : ℕ) (hL : 3 ≤ L) (hnd : 2 * d ^ 2 + 4 * d + 2 * L < n * d) :
    uniformRegularExpectReal (fun G : RegularGraph n d => (labeledCycleCount L hL G : ℝ)) ≤
      (n : ℝ) ^ L *
        ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (L : ℝ))) ^ L := by
  classical
  have hlin :
      uniformRegularExpectReal (fun G : RegularGraph n d => (labeledCycleCount L hL G : ℝ)) =
        ∑ c : Fin L ↪ Fin n, subgraphProb n d (graphOfEdges (cycleEdges L hL c)) := by
    simp only [uniformRegularExpectReal, labeledCycleCount, subgraphProb, subgraphCount]
    have hcard_sum : ∀ G : RegularGraph n d,
        ((Finset.univ.filter fun c : Fin L ↪ Fin n =>
            graphOfEdges (cycleEdges L hL c) ≤ G.1).card : ℝ) =
          ∑ c : Fin L ↪ Fin n, if graphOfEdges (cycleEdges L hL c) ≤ G.1 then (1 : ℝ) else 0 := by
      intro G; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [div_eq_inv_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlin]
  have hterm : ∀ c : Fin L ↪ Fin n,
      subgraphProb n d (graphOfEdges (cycleEdges L hL c)) ≤
        ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (L : ℝ))) ^ L := by
    intro c
    have h := mckay_subgraph_prob_bound_real n d (cycleEdges L hL c) (cycleEdges_distinct L hL c)
      (by rwa [cycleEdges_length])
    rwa [cycleEdges_length] at h
  have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L ↪ Fin n)))
    (fun c _ => hterm c)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  have hemb_card : Fintype.card (Fin L ↪ Fin n) ≤ n ^ L := by
    calc
      Fintype.card (Fin L ↪ Fin n) ≤ Fintype.card (Fin L → Fin n) :=
        Fintype.card_le_of_injective (fun f => (f : Fin L → Fin n)) (fun _ _ h => DFunLike.ext' h)
      _ = n ^ L := by simp
  have hemb_r : (Fintype.card (Fin L ↪ Fin n) : ℝ) ≤ (n : ℝ) ^ L := by exact_mod_cast hemb_card
  have hfac_nn :
      0 ≤ ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (L : ℝ))) ^ L := by
    apply pow_nonneg
    apply div_nonneg (sq_nonneg _)
    have hlt : ((2 * d ^ 2 + 4 * d + 2 * L : ℕ) : ℝ) < ((n * d : ℕ) : ℝ) := Nat.cast_lt.mpr hnd
    push_cast at hlt
    have hd2 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
    linarith
  exact hsum_le.trans (mul_le_mul_of_nonneg_right hemb_r hfac_nn)

/-- Directed edge list of a rooted unicyclic `(s, L)`-lasso (`s` path edges from `w(0)` to
    `w(s)` followed by an `L`-cycle on `w(s), ..., w(s + L - 1)`). -/
public def lassoEdges {n : ℕ} (s L : ℕ) (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n) :
    List (Fin n × Fin n) :=
  ((List.finRange s).map fun j =>
      (w ⟨j.1, by omega⟩, w ⟨j.1 + 1, by omega⟩))
    ++ ((List.finRange L).map fun k =>
      (w ⟨s + k.1, by omega⟩,
        w ⟨s + (k.1 + 1) % L, by have := Nat.mod_lt (k.1 + 1) (by omega : 0 < L); omega⟩))

public lemma lassoEdges_length {n : ℕ} (s L : ℕ) (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n) :
    (lassoEdges s L hL w).length = s + L := by
  simp [lassoEdges]

public lemma lassoEdges_distinct {n : ℕ} (s L : ℕ) (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n) :
    EdgeListDistinct (lassoEdges s L hL w) := by
  apply edgeListDistinct_of_pairwise
  · intro e he
    simp only [lassoEdges, List.mem_append, List.mem_map] at he
    rcases he with ⟨j, _, rfl⟩ | ⟨k, _, rfl⟩
    · intro h; have hv := congrArg Fin.val (w.injective h); dsimp at hv; omega
    · intro h; have hv := congrArg Fin.val (w.injective h); dsimp at hv
      have hk := k.2
      by_cases hlast : k.1 + 1 < L
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : k.1 + 1 = L := by omega
        rw [this, Nat.mod_self] at hv; omega
  · rw [lassoEdges, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange s).imp ?_
      intro a b hab hp
      rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (w.injective h1); dsimp at hv; omega
      · have hv1 := congrArg Fin.val (w.injective h1)
        have hv2 := congrArg Fin.val (w.injective h2)
        dsimp at hv1 hv2; omega
    · rw [List.pairwise_map]
      refine (List.nodup_finRange L).imp ?_
      intro i j hij hp
      rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (w.injective h1); dsimp at hv
        exact hij (Fin.ext (by omega))
      · have hv1 := congrArg Fin.val (w.injective h1)
        have hv2 := congrArg Fin.val (w.injective h2)
        dsimp at hv1 hv2
        exact cycle_no_reverse_edge hL (i := i) (j := j) (by omega) (by omega)
    · intro a ha b hb hp
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨j, _, rfl⟩
      rcases hb with ⟨k, _, rfl⟩
      have hj := j.2
      rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hv := congrArg Fin.val (w.injective h1); dsimp at hv; omega
      · have hv := congrArg Fin.val (w.injective h2); dsimp at hv; omega

/-- Rooted `R`-ball non-tree event `Ω_tree(v₀, R)^c ⊆ 𝒢_{n,d}`: graphs containing at least one
    rooted unicyclic `(s, L)`-lasso from `v₀` with `0 ≤ s ≤ R`, `3 ≤ L`, and `2 s + L ≤ 2 R + 1`. -/
public def nonTreeBallEvent (n d : ℕ) (v₀ : Fin n) (R : ℕ) : Set (RegularGraph n d) :=
  { G : RegularGraph n d |
    ∃ s ∈ Finset.range (R + 1),
    ∃ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s),
    ∃ (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n),
      w ⟨0, by omega⟩ = v₀ ∧ graphOfEdges (lassoEdges s L hL w) ≤ G.1 }

/-- Closed-form finite-`n` `R`-ball non-tree probability constant `C_tree(d, R) = O(d^{2R+1})`. -/
public def treeDefectConst (d R : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (R + 1),
    ∑ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s), (2 * (d : ℝ)) ^ (s + L)

private lemma card_rooted_embeddings_le (n m : ℕ) (hm : 1 ≤ m) (v₀ : Fin n) :
    open Classical in
    (Finset.univ.filter fun w : Fin m ↪ Fin n => w ⟨0, by omega⟩ = v₀).card ≤ n ^ (m - 1) := by
  classical
  set S : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun w => w ⟨0, by omega⟩ = v₀
  have hinj : Set.InjOn
      (fun (w : Fin m ↪ Fin n) (i : Fin (m - 1)) => w ⟨i.1 + 1, by omega⟩) (S : Set _) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h0₁ : w₁ ⟨0, by omega⟩ = v₀ := (Finset.mem_filter.mp hw₁).2
    have h0₂ : w₂ ⟨0, by omega⟩ = v₀ := (Finset.mem_filter.mp hw₂).2
    exact DFunLike.ext w₁ w₂ fun ⟨k, hk⟩ => by
      cases k with
      | zero => exact h0₁.trans h0₂.symm
      | succ k' => exact congrFun heq ⟨k', by omega⟩
  calc
    S.card ≤ (Finset.univ : Finset (Fin (m - 1) → Fin n)).card :=
      Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = n ^ (m - 1) := by simp

/-- **Symbolic `n`-Dependent `R`-Ball Local Tree-Defect Probability Bound on `(𝒢_{n,d}, ℙ_{n,d})`:**
    For EVERY `n, d, R` (`n ≥ 1, d ≥ 1`) and EVERY root vertex `v₀ : Fin n`, whenever
    `2 (d^2 + 4 d + 2 (2 R + 1)) ≤ n d`:
    `ℙ_{n,d}(Ω_tree(v₀, R)^c) ≤ C_tree(d, R) / n`. -/
public theorem tree_ball_defect_prob_bound (n d : ℕ) [Nonempty (RegularGraph n d)]
    (hn : 1 ≤ n) (hd : 1 ≤ d) (v₀ : Fin n) (R : ℕ)
    (hnd : 2 * (d ^ 2 + 4 * d + 2 * (2 * R + 1)) ≤ n * d) :
    uniformRegularMeasure n d (nonTreeBallEvent n d v₀ R) ≤
      ENNReal.ofReal (treeDefectConst d R / (n : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcov : nonTreeBallEvent n d v₀ R ⊆
      ⋃ s ∈ Finset.range (R + 1),
      ⋃ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s),
        { G : RegularGraph n d |
          ∃ (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n),
            w ⟨0, by omega⟩ = v₀ ∧ graphOfEdges (lassoEdges s L hL w) ≤ G.1 } := by
    intro G hG
    rcases hG with ⟨s, hs, L, hL_mem, hL, w, hw0, hle⟩
    exact Set.mem_biUnion hs (Set.mem_biUnion hL_mem ⟨hL, w, hw0, hle⟩)
  calc
    uniformRegularMeasure n d (nonTreeBallEvent n d v₀ R)
        ≤ ∑ s ∈ Finset.range (R + 1),
            ∑ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s),
              uniformRegularMeasure n d
                { G : RegularGraph n d |
                  ∃ (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n),
                    w ⟨0, by omega⟩ = v₀ ∧ graphOfEdges (lassoEdges s L hL w) ≤ G.1 } := by
          refine (measure_mono hcov).trans ?_
          refine (measure_biUnion_finset_le _ _).trans ?_
          exact Finset.sum_le_sum fun s _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ Finset.range (R + 1),
          ∑ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s),
            ENNReal.ofReal ((2 * (d : ℝ)) ^ (s + L) / (n : ℝ)) := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun L hL_mem => ?_
          have hL3 : 3 ≤ L := (Finset.mem_Icc.mp hL_mem).1
          have h2sL : s + L ≤ 2 * R + 1 := by
            have h2 := (Finset.mem_Icc.mp hL_mem).2
            omega
          set W : Finset (Fin (s + L) ↪ Fin n) :=
            Finset.univ.filter fun w => w ⟨0, by omega⟩ = v₀
          have hsubW :
              { G : RegularGraph n d |
                ∃ (hL : 3 ≤ L) (w : Fin (s + L) ↪ Fin n),
                  w ⟨0, by omega⟩ = v₀ ∧ graphOfEdges (lassoEdges s L hL w) ≤ G.1 } ⊆
                ⋃ w ∈ W, { G : RegularGraph n d | graphOfEdges (lassoEdges s L hL3 w) ≤ G.1 } := by
            intro G ⟨_, w, hw0, hle⟩
            exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩) hle
          have hW_le : uniformRegularMeasure n d
              (⋃ w ∈ W, { G : RegularGraph n d | graphOfEdges (lassoEdges s L hL3 w) ≤ G.1 }) ≤
                ∑ w ∈ W, ENNReal.ofReal ((2 * (d : ℝ) / (n : ℝ)) ^ (s + L)) := by
            refine (measure_biUnion_finset_le _ _).trans ?_
            refine Finset.sum_le_sum fun w _ => ?_
            have h := mckay_subgraph_prob_double_bound n d hn hd (lassoEdges s L hL3 w)
              (lassoEdges_distinct s L hL3 w) (by rw [lassoEdges_length]; omega)
            rwa [lassoEdges_length] at h
          refine (measure_mono hsubW).trans (hW_le.trans ?_)
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hcardW : (W.card : ℝ) ≤ (n : ℝ) ^ (s + L - 1) := by
            exact_mod_cast card_rooted_embeddings_le n (s + L) (by omega) v₀
          have hpow_nn : 0 ≤ (2 * (d : ℝ) / (n : ℝ)) ^ (s + L) := by positivity
          calc
            (W.card : ℝ) * (2 * (d : ℝ) / (n : ℝ)) ^ (s + L)
                ≤ (n : ℝ) ^ (s + L - 1) * (2 * (d : ℝ) / (n : ℝ)) ^ (s + L) :=
                  mul_le_mul_of_nonneg_right hcardW hpow_nn
            _ = (2 * (d : ℝ)) ^ (s + L) / (n : ℝ) := by
                  rw [div_pow]
                  have hsplit : (n : ℝ) ^ (s + L) = (n : ℝ) ^ (s + L - 1) * (n : ℝ) := by
                    have h1 : s + L = (s + L - 1) + 1 := by omega
                    conv_lhs => rw [h1, pow_succ]
                  rw [hsplit]
                  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
                  have hpow_ne : (n : ℝ) ^ (s + L - 1) ≠ 0 := pow_ne_zero _ hn_ne
                  field_simp
    _ = ENNReal.ofReal (treeDefectConst d R / (n : ℝ)) := by
          have hinner : ∀ s ∈ Finset.range (R + 1),
              ∑ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s),
                  ENNReal.ofReal ((2 * (d : ℝ)) ^ (s + L) / (n : ℝ)) =
                ENNReal.ofReal
                  (∑ L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s), (2 * (d : ℝ)) ^ (s + L) / (n : ℝ)) := by
            intro s _
            exact (ENNReal.ofReal_sum_of_nonneg fun L _ => by positivity).symm
          rw [Finset.sum_congr rfl hinner,
            ← ENNReal.ofReal_sum_of_nonneg (fun s _ => Finset.sum_nonneg fun L _ => by positivity)]
          congr 1
          simp only [treeDefectConst, Finset.sum_div]

/-- Asymptotic vanishing `C_tree(d, R) / n → 0` as `n → ∞` for every fixed `d, R`. -/
public theorem tree_ball_defect_tendsto_zero (d R : ℕ) :
    Tendsto (fun n : ℕ => treeDefectConst d R / (n : ℝ)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using hinv.const_mul (treeDefectConst d R)

end ShortCycleAndTreeDefect

end

end MorpheusSGI21.API
