-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic

/-!
# Duality, Quadratic Domination, Six-Regime Partition, and Graph-Level Kelmans Shift

Mathlib4 `v4.36.0` proofs of Theorems 1–4 of the Paper #19 Palomar companion:
1. `nikoghosyan_real_degree_equiv_and_duality`: exact `ℝ ↔ ℕ` equivalence of
   Nikoghosyan's degree threshold and the exact duality involution `μ = δ - λ + 1`.
2. `nikoghosyan_thm2_implies_thm1_bridge`: over any finite `SimpleGraph V`, proves
   that Nikoghosyan's real minimum-degree condition forbids a disjoint cycle of order
   `≥ (t + 1) * (G.minDegree - t + 1)` and residual component of order `≥ t + 1`.
3. `six_regime_parameter_partition`: exhaustive six-regime decomposition of
   `(lam, G.minDegree, t)` isolating the mixed-regime box `3 ≤ lam ≤ q + 2`,
   `4 ≤ q`, `q + 2 ≤ t ≤ 2 * q - 2`.
4. `kelmans_shift_graph_potential_and_sum`: genuine `SimpleGraph V` Kelmans
   transformation `G[u → v]` for arbitrary finite `G` and `u ≠ v`, proving vertex-wise
   degree invariance off `{u, v}`, exact degree-sum conservation, and exact quadratic
   potential increase `∑ w, d_{G'}(w)^2 = ∑ w, d_G(w)^2 + 2 |A| |B|`.
-/

@[expose] public section

namespace MorpheusCD19

open scoped BigOperators

/-- Six-regime classification of `(lam, delta, t)` in Nikoghosyan's Theorem 2. -/
inductive NikoghosyanRegime where
  | lamOne
  | lamTwo
  | claimIIQuadratic
  | dualityReduction
  | mengerLargeResidual
  | mixedResidual
  deriving DecidableEq, Repr

/-- Explicit constructive six-regime classifier. -/
def classifyRegime (lam delta t : ℕ) : NikoghosyanRegime :=
  if lam = 1 then .lamOne
  else if lam = 2 then .lamTwo
  else if t ≤ delta - lam + 1 then .claimIIQuadratic
  else if delta - lam + 2 < lam then .dualityReduction
  else if 2 * (delta - lam) ≤ t + 1 then .mengerLargeResidual
  else .mixedResidual

/-- Genuine graph-level Kelmans transformation `G[u → v]` transferring private neighbors
of `u` (`A = N(u) \ (N(v) ∪ {v})`) to `v` while preserving all other adjacencies. -/
def kelmansShift {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
    if a = u then G.Adj u b ∧ (b = v ∨ G.Adj v b)
    else if b = u then G.Adj u a ∧ (a = v ∨ G.Adj v a)
    else if a = v then G.Adj v b ∨ G.Adj u b
    else if b = v then G.Adj v a ∨ G.Adj u a
    else G.Adj a b
  symm := ⟨by
    intro a b ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    by_cases hbu : b = u
    · subst hbu
      have hau : a ≠ b := hne
      simp only [hau, ↓reduceIte] at h
      simp only [↓reduceIte]
      exact h
    · by_cases hau : a = u
      · subst hau
        simp only [↓reduceIte] at h
        simp only [hbu, ↓reduceIte]
        exact h
      · simp only [hau, hbu, ↓reduceIte] at h ⊢
        by_cases hbv : b = v
        · subst hbv
          have hav : a ≠ b := hne
          simp only [hav, ↓reduceIte] at h
          simp only [↓reduceIte]
          exact h
        · by_cases hav : a = v
          · subst hav
            simp only [↓reduceIte] at h
            simp only [hbv, ↓reduceIte]
            exact h
          · simp only [hav, hbv, ↓reduceIte] at h ⊢
            exact (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance kelmansShiftDecidableRel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (kelmansShift G u v).Adj := by
  intro a b
  dsimp only [kelmansShift]
  infer_instance

/-- Theorem 1: Exact `ℝ ↔ ℕ` equivalence of Nikoghosyan's degree threshold and exact
duality involution `μ = δ - λ + 1`. -/
theorem nikoghosyan_real_degree_equiv_and_duality (n delta lam : ℕ)
    (hlam1 : 1 ≤ lam) (hlamd : lam ≤ delta) :
    let mu := delta - lam + 1
    ((((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (delta : ℝ)) ↔
      n + 2 ≤ (delta - lam + 2) * (lam + 1)) ∧
    1 ≤ mu ∧ mu ≤ delta ∧
    delta - mu + 1 = lam ∧
    (delta - lam + 2) * (lam + 1) = (delta - mu + 2) * (mu + 1) ∧
    (delta - lam + 2 < lam → mu < lam ∧ lam * (delta - lam + 2) = (mu + 1) * (delta - mu + 1)) := by
  intro mu
  have hpos : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  have hcast_sub : ((delta - lam + 2 : ℕ) : ℝ) = (delta : ℝ) - (lam : ℝ) + 2 := by
    have h1 : ((delta - lam : ℕ) : ℝ) = (delta : ℝ) - (lam : ℝ) := Nat.cast_sub hlamd
    push_cast [h1]
    ring
  have hiff : (((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (delta : ℝ)) ↔
      n + 2 ≤ (delta - lam + 2) * (lam + 1) := by
    constructor
    · intro h
      have h1 : ((n : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (delta : ℝ) - (lam : ℝ) + 2 := by linarith
      have h2 : (n : ℝ) + 2 ≤ ((delta : ℝ) - (lam : ℝ) + 2) * ((lam : ℝ) + 1) :=
        (div_le_iff₀ hpos).mp h1
      have h3 : ((n + 2 : ℕ) : ℝ) ≤ (((delta - lam + 2) * (lam + 1) : ℕ) : ℝ) := by
        push_cast
        rw [← hcast_sub] at h2
        push_cast at h2
        exact h2
      exact_mod_cast h3
    · intro h
      have h3 : ((n + 2 : ℕ) : ℝ) ≤ (((delta - lam + 2) * (lam + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      have h2 : (n : ℝ) + 2 ≤ ((delta : ℝ) - (lam : ℝ) + 2) * ((lam : ℝ) + 1) := by
        have h3' : ((n + 2 : ℕ) : ℝ) ≤ ((delta - lam + 2 : ℕ) : ℝ) * ((lam + 1 : ℕ) : ℝ) := by
          simpa [Nat.cast_mul] using h3
        rw [hcast_sub] at h3'
        push_cast at h3'
        exact h3'
      have h1 : ((n : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (delta : ℝ) - (lam : ℝ) + 2 :=
        (div_le_iff₀ hpos).mpr h2
      linarith
  have hmu1 : 1 ≤ mu := by omega
  have hmud : mu ≤ delta := by omega
  have hinv : delta - mu + 1 = lam := by omega
  have hprod : (delta - lam + 2) * (lam + 1) = (delta - mu + 2) * (mu + 1) := by
    have hA : delta - lam + 2 = mu + 1 := by omega
    have hB : delta - mu + 2 = lam + 1 := by omega
    rw [hA, hB, Nat.mul_comm]
  have hdesc : delta - lam + 2 < lam →
      mu < lam ∧ lam * (delta - lam + 2) = (mu + 1) * (delta - mu + 1) := by
    intro hlt
    have hm : mu < lam := by omega
    have hA : delta - lam + 2 = mu + 1 := by omega
    have hB : delta - mu + 1 = lam := by omega
    rw [hA, hB, Nat.mul_comm]
    exact ⟨hm, rfl⟩
  exact ⟨hiff, hmu1, hmud, hinv, hprod, hdesc⟩

/-- Theorem 2: On any finite `SimpleGraph V`, Nikoghosyan's real minimum-degree bound
implies the exact quadratic-product upper bound on `|V| + 2` and rules out any disjoint
cycle vertex set `C` of size `≥ (t + 1) * (δ - t + 1)` and residual component `H` of size
`≥ t + 1` for every `lam ≤ t ≤ δ - lam`. -/
theorem nikoghosyan_thm2_implies_thm1_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam t : ℕ)
    (hlam_t : lam ≤ t) (ht_dl : t ≤ G.minDegree - lam) (hlam_d : lam ≤ G.minDegree)
    (hdeg : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ)) :
    Fintype.card V + 2 ≤ (t + 1) * (G.minDegree - t + 1) + (t + 1) ∧
    ∀ (C H : Finset V), Disjoint C H →
      (t + 1) * (G.minDegree - t + 1) ≤ C.card → t + 1 ≤ H.card → False := by
  have hpos : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  have hcast_sub : ((G.minDegree - lam + 2 : ℕ) : ℝ) = (G.minDegree : ℝ) - (lam : ℝ) + 2 := by
    have h1 : ((G.minDegree - lam : ℕ) : ℝ) = (G.minDegree : ℝ) - (lam : ℝ) := Nat.cast_sub hlam_d
    push_cast [h1]
    ring
  have hdeg_nat : Fintype.card V + 2 ≤ (G.minDegree - lam + 2) * (lam + 1) := by
    have h1 : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (G.minDegree : ℝ) - (lam : ℝ) + 2 := by
      linarith
    have h2 : (Fintype.card V : ℝ) + 2 ≤ ((G.minDegree : ℝ) - (lam : ℝ) + 2) * ((lam : ℝ) + 1) :=
      (div_le_iff₀ hpos).mp h1
    have h3 : ((Fintype.card V + 2 : ℕ) : ℝ) ≤ (((G.minDegree - lam + 2) * (lam + 1) : ℕ) : ℝ) := by
      push_cast
      rw [← hcast_sub] at h2
      push_cast at h2
      exact h2
    exact_mod_cast h3
  have hquad : (G.minDegree - lam + 2) * (lam + 1) ≤
      (t + 1) * (G.minDegree - t + 1) + (t + 1) := by
    zify [hlam_d, show t ≤ G.minDegree by omega]
    have hu : (0 : ℤ) ≤ (t : ℤ) - (lam : ℤ) := by omega
    have hv : (0 : ℤ) ≤ (G.minDegree : ℤ) - (lam : ℤ) - (t : ℤ) + 1 := by omega
    have hprod : (0 : ℤ) ≤ ((t : ℤ) - (lam : ℤ)) * ((G.minDegree : ℤ) - (lam : ℤ) - (t : ℤ) + 1) :=
      mul_nonneg hu hv
    nlinarith
  have hbound : Fintype.card V + 2 ≤ (t + 1) * (G.minDegree - t + 1) + (t + 1) :=
    le_trans hdeg_nat hquad
  refine ⟨hbound, ?_⟩
  intro C H hdisj hC hH
  have hunion : (C ∪ H).card ≤ Fintype.card V := Finset.card_le_univ (C ∪ H)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  omega

/-- Theorem 3: Exhaustive six-regime decomposition of `(lam, G.minDegree, t)` on any finite
`SimpleGraph V`, isolating the exact mixed-regime discharge box `3 ≤ lam ≤ q + 2`, `4 ≤ q`,
`q + 2 ≤ t ≤ 2 * q - 2` (`q := G.minDegree - lam`). -/
theorem six_regime_parameter_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam t : ℕ)
    (hlam1 : 1 ≤ lam) (hlamd : lam ≤ G.minDegree) (hcbar : lam - 1 ≤ t) :
    let q := G.minDegree - lam
    match classifyRegime lam G.minDegree t with
    | .lamOne => lam = 1 ∧ lam * (q + 2) = G.minDegree + 1
    | .lamTwo => lam = 2 ∧ lam * (q + 2) = 2 * G.minDegree
    | .claimIIQuadratic => 3 ≤ lam ∧ t ≤ q + 1 ∧ lam - 1 ≤ t
    | .dualityReduction => 3 ≤ lam ∧ q + 2 < lam ∧ G.minDegree - lam + 1 < lam
    | .mengerLargeResidual => 3 ≤ lam ∧ q + 2 ≤ t ∧ lam ≤ q + 2 ∧ 2 * q ≤ t + 1
    | .mixedResidual => 3 ≤ lam ∧ 4 ≤ q ∧ lam ≤ q + 2 ∧ q + 2 ≤ t ∧ t ≤ 2 * q - 2 := by
  unfold classifyRegime
  by_cases h1 : lam = 1
  · rw [ite_eq_left h1]; exact ⟨h1, by rw [h1]; omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : lam = 2
    · rw [ite_eq_left h2]; exact ⟨h2, by rw [h2]; omega⟩
    · rw [ite_eq_right h2]
      by_cases h3 : t ≤ G.minDegree - lam + 1
      · rw [ite_eq_left h3]; exact ⟨by omega, h3, hcbar⟩
      · rw [ite_eq_right h3]
        by_cases h4 : G.minDegree - lam + 2 < lam
        · rw [ite_eq_left h4]; exact ⟨by omega, h4, by omega⟩
        · rw [ite_eq_right h4]
          by_cases h5 : 2 * (G.minDegree - lam) ≤ t + 1
          · rw [ite_eq_left h5]; exact ⟨by omega, by omega, by omega, h5⟩
          · rw [ite_eq_right h5]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: under `kelmansShift G u v` (`u ≠ v`), every vertex `w ∉ {u, v}` preserves its
exact degree in `G`. -/
private theorem kelmansShift_degree_eq_other {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v w : V}
    (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v) :
    (kelmansShift G u v).degree w = G.degree w := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hA : G.Adj u w ∧ ¬ G.Adj v w
  · refine Finset.card_bij (fun x _ => if x = v then u else x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      by_cases hxv : x = v
      · subst hxv
        simp only [↓reduceIte]
        exact (G.adj_comm _ _).mp hA.1
      · simp only [hxv, ↓reduceIte]
        have hxu : x ≠ u := by
          intro hEq
          rw [hEq] at hx
          dsimp only [kelmansShift] at hx
          simp only [hwu, ↓reduceIte] at hx
          rcases hx.2 with ⟨_, hvw | hvw⟩
          · exact hwv hvw
          · exact hA.2 hvw
        dsimp only [kelmansShift] at hx
        simp only [hwu, hxu, hwv, hxv, ↓reduceIte] at hx
        exact hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [SimpleGraph.mem_neighborFinset] at hx₁ hx₂
      have hne_u : ∀ x, (kelmansShift G u v).Adj w x → x ≠ u := by
        intro x hx hEq
        rw [hEq] at hx
        dsimp only [kelmansShift] at hx
        simp only [hwu, ↓reduceIte] at hx
        rcases hx.2 with ⟨_, hvw | hvw⟩
        · exact hwv hvw
        · exact hA.2 hvw
      by_cases h1 : x₁ = v <;> by_cases h2 : x₂ = v
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at heq
        exact absurd heq.symm (hne_u x₂ hx₂)
      · simp only [h1, h2, ↓reduceIte] at heq
        exact absurd heq (hne_u x₁ hx₁)
      · simpa [h1, h2] using heq
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      by_cases hyu : y = u
      · rw [hyu]
        refine ⟨v, ?_, by simp⟩
        rw [SimpleGraph.mem_neighborFinset]
        dsimp only [kelmansShift]
        refine ⟨hwv, ?_⟩
        simp only [hwu, huv.symm, hwv, ↓reduceIte]
        exact Or.inr hA.1
      · have hyv : y ≠ v := by
          intro hEq
          rw [hEq] at hy
          exact hA.2 ((G.adj_comm _ _).mp hy)
        refine ⟨y, ?_, by simp [hyv]⟩
        rw [SimpleGraph.mem_neighborFinset]
        dsimp only [kelmansShift]
        refine ⟨G.ne_of_adj hy, ?_⟩
        simp only [hwu, hyu, hwv, hyv, ↓reduceIte]
        exact hy
  · congr 1
    ext x
    simp only [SimpleGraph.mem_neighborFinset]
    dsimp only [kelmansShift]
    by_cases hxu : x = u
    · rw [hxu]
      simp only [hwu, ↓reduceIte]
      constructor
      · intro ⟨_, h1, _⟩; exact (G.adj_comm _ _).mp h1
      · intro hwx
        have huw : G.Adj u w := (G.adj_comm _ _).mp hwx
        have hvw : G.Adj v w := by
          by_contra hnv
          exact hA ⟨huw, hnv⟩
        exact ⟨hwu, huw, Or.inr hvw⟩
    · by_cases hxv : x = v
      · rw [hxv]
        simp only [hwu, huv.symm, hwv, ↓reduceIte]
        constructor
        · intro ⟨_, h1⟩
          rcases h1 with hvw | huw
          · exact (G.adj_comm _ _).mp hvw
          · by_contra hnv
            exact hA ⟨huw, fun h => hnv ((G.adj_comm _ _).mp h)⟩
        · intro hwx
          exact ⟨hwv, Or.inl ((G.adj_comm _ _).mp hwx)⟩
      · simp only [hwu, hxu, hwv, hxv, ↓reduceIte]
        exact ⟨fun h => h.2, fun h => ⟨G.ne_of_adj h, h⟩⟩

/-- Helper: exact degree identities at `u` and `v` under `kelmansShift G u v` (`u ≠ v`). -/
private theorem kelmansShift_degrees_u_v {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    let A := (G.neighborFinset u \ G.neighborFinset v).erase v
    let B := (G.neighborFinset v \ G.neighborFinset u).erase u
    (kelmansShift G u v).degree u + A.card = G.degree u ∧
    (kelmansShift G u v).degree v = G.degree v + A.card ∧
    G.degree v + A.card = G.degree u + B.card := by
  classical
  intro A B
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  let Nu' := (kelmansShift G u v).neighborFinset u
  let Nv' := (kelmansShift G u v).neighborFinset v
  have hNu'_eq : Nu' = Nu \ A := by
    ext x
    simp only [Nu', Nu, A, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_erase]
    dsimp only [kelmansShift]
    constructor
    · intro ⟨_, h⟩
      simp only [↓reduceIte] at h
      refine ⟨h.1, ?_⟩
      intro ⟨hxv, _, hnv⟩
      rcases h.2 with rfl | hvx
      · exact hxv rfl
      · exact hnv hvx
    · intro ⟨hux, hnot⟩
      refine ⟨G.ne_of_adj hux, ?_⟩
      simp only [↓reduceIte]
      refine ⟨hux, ?_⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        by_contra hnv
        exact hnot ⟨hxv, hux, hnv⟩
  have hA_sub_Nu : A ⊆ Nu := by
    intro x hx
    simp only [A, Finset.mem_erase, Finset.mem_sdiff] at hx
    exact hx.2.1
  have hNv'_eq : Nv' = Nv ∪ A := by
    ext x
    simp only [Nv', Nv, A, SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
      Finset.mem_sdiff]
    dsimp only [kelmansShift]
    constructor
    · intro ⟨hne, h⟩
      by_cases hxu : x = u
      · rw [hxu] at h ⊢
        simp only [huv.symm, ↓reduceIte] at h
        exact Or.inl ((G.adj_comm _ _).mp h.1)
      · simp only [huv.symm, hxu, ↓reduceIte] at h
        rcases h with hvx | hux
        · exact Or.inl hvx
        · by_cases hvx2 : G.Adj v x
          · exact Or.inl hvx2
          · exact Or.inr ⟨hne.symm, hux, hvx2⟩
    · intro h
      rcases h with hvx | ⟨hxv, hux, _⟩
      · refine ⟨G.ne_of_adj hvx, ?_⟩
        by_cases hxu : x = u
        · rw [hxu] at hvx ⊢
          simp only [huv.symm, ↓reduceIte]
          exact ⟨(G.adj_comm _ _).mp hvx, Or.inl trivial⟩
        · simp only [huv.symm, hxu, ↓reduceIte]
          exact Or.inl hvx
      · refine ⟨hxv.symm, ?_⟩
        have hxu : x ≠ u := (G.ne_of_adj hux).symm
        simp only [huv.symm, hxu, ↓reduceIte]
        exact Or.inr hux
  have hdisj_Nv_A : Disjoint Nv A := by
    rw [Finset.disjoint_left]
    intro x hxNv hxA
    simp only [A, Finset.mem_erase, Finset.mem_sdiff] at hxA
    exact hxA.2.2 hxNv
  have hdu : (kelmansShift G u v).degree u + A.card = G.degree u := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    change Nu'.card + A.card = Nu.card
    rw [hNu'_eq, Finset.card_sdiff_add_card_eq_card hA_sub_Nu]
  have hdv : (kelmansShift G u v).degree v = G.degree v + A.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    change Nv'.card = Nv.card + A.card
    rw [hNv'_eq, Finset.card_union_of_disjoint hdisj_Nv_A]
  have hbal : G.degree v + A.card = G.degree u + B.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    change Nv.card + A.card = Nu.card + B.card
    have hdisj_Nve_A : Disjoint (Nv.erase u) A := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_erase, A, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2.2 hx1.2
    have hdisj_Nue_B : Disjoint (Nu.erase v) B := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_erase, B, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2.2 hx1.2
    have hunion_eq : Nv.erase u ∪ A = Nu.erase v ∪ B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, A, B, Nu, Nv, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        rcases h with ⟨hxu, hvx⟩ | ⟨hxv, hux, _⟩
        · by_cases hux : G.Adj u x
          · exact Or.inl ⟨(G.ne_of_adj hvx).symm, hux⟩
          · exact Or.inr ⟨hxu, hvx, hux⟩
        · exact Or.inl ⟨hxv, hux⟩
      · intro h
        rcases h with ⟨hxv, hux⟩ | ⟨hxu, hvx, _⟩
        · by_cases hvx : G.Adj v x
          · exact Or.inl ⟨(G.ne_of_adj hux).symm, hvx⟩
          · exact Or.inr ⟨hxv, hux, hvx⟩
        · exact Or.inl ⟨hxu, hvx⟩
    have hcard_eq : (Nv.erase u).card + A.card = (Nu.erase v).card + B.card := by
      rw [← Finset.card_union_of_disjoint hdisj_Nve_A, ← Finset.card_union_of_disjoint hdisj_Nue_B,
        hunion_eq]
    by_cases hadj : G.Adj u v
    · have hu_mem : u ∈ Nv := by
        rw [SimpleGraph.mem_neighborFinset]; exact (G.adj_comm _ _).mp hadj
      have hv_mem : v ∈ Nu := by
        rw [SimpleGraph.mem_neighborFinset]; exact hadj
      have hNv_c : (Nv.erase u).card + 1 = Nv.card := Finset.card_erase_add_one hu_mem
      have hNu_c : (Nu.erase v).card + 1 = Nu.card := Finset.card_erase_add_one hv_mem
      omega
    · have hu_nmem : u ∉ Nv := by
        rw [SimpleGraph.mem_neighborFinset]; exact fun h => hadj ((G.adj_comm _ _).mp h)
      have hv_nmem : v ∉ Nu := by
        rw [SimpleGraph.mem_neighborFinset]; exact hadj
      rw [Finset.erase_eq_of_notMem hu_nmem, Finset.erase_eq_of_notMem hv_nmem] at hcard_eq
      exact hcard_eq
  exact ⟨hdu, hdv, hbal⟩

/-- Theorem 4: Graph-level Kelmans transformation `G' = kelmansShift G u v` for any finite
`SimpleGraph V` and any distinct vertices `u ≠ v : V`:
  1. Preserves every degree outside `{u, v}`;
  2. Preserves the exact total degree sum `∑ w, d_{G'}(w) = ∑ w, d_G(w)`;
  3. Increases the quadratic degree potential by the exact closed form
     `∑ w, d_{G'}(w)^2 = (∑ w, d_G(w)^2) + 2 * |A| * |B|`, where
     `A = (N(u) \ N(v)) \ {v}` and `B = (N(v) \ N(u)) \ {u}`. -/
theorem kelmans_shift_graph_potential_and_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    let G' := kelmansShift G u v
    let A := (G.neighborFinset u \ G.neighborFinset v).erase v
    let B := (G.neighborFinset v \ G.neighborFinset u).erase u
    (∀ w : V, w ≠ u → w ≠ v → G'.degree w = G.degree w) ∧
    (∑ w : V, G'.degree w) = (∑ w : V, G.degree w) ∧
    (∑ w : V, G'.degree w ^ 2) = (∑ w : V, G.degree w ^ 2) + 2 * A.card * B.card := by
  intro G' A B
  have hother : ∀ w : V, w ≠ u → w ≠ v → G'.degree w = G.degree w :=
    fun w hwu hwv => kelmansShift_degree_eq_other G huv hwu hwv
  obtain ⟨hdu, hdv, hbal⟩ := kelmansShift_degrees_u_v G huv
  let R : Finset V := (Finset.univ.erase u).erase v
  have hv_not_R : v ∉ R := Finset.notMem_erase v _
  have hu_not_ins : u ∉ insert v R := by
    simp only [Finset.mem_insert, R, Finset.mem_erase, not_or, not_and]
    exact ⟨huv, fun _ hu _ => hu rfl⟩
  have huniv_eq : (Finset.univ : Finset V) = insert u (insert v R) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, R, Finset.mem_erase, true_iff]
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · exact Or.inr (Or.inr ⟨hxv, hxu, trivial⟩)
  have hsum_R_deg : ∑ w ∈ R, G'.degree w = ∑ w ∈ R, G.degree w := by
    refine Finset.sum_congr rfl ?_
    intro w hw
    simp only [R, Finset.mem_erase] at hw
    exact hother w hw.2.1 hw.1
  have hsum_R_sq : ∑ w ∈ R, G'.degree w ^ 2 = ∑ w ∈ R, G.degree w ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro w hw
    simp only [R, Finset.mem_erase] at hw
    rw [hother w hw.2.1 hw.1]
  have hsum_deg : (∑ w : V, G'.degree w) = (∑ w : V, G.degree w) := by
    rw [huniv_eq, Finset.sum_insert hu_not_ins, Finset.sum_insert hv_not_R,
      Finset.sum_insert hu_not_ins, Finset.sum_insert hv_not_R, hsum_R_deg]
    dsimp only [G']
    omega
  have hpair_sq : (kelmansShift G u v).degree u ^ 2 + (kelmansShift G u v).degree v ^ 2 =
      G.degree u ^ 2 + G.degree v ^ 2 + 2 * A.card * B.card := by
    zify at hdu hdv hbal ⊢
    nlinarith
  have hsum_sq : (∑ w : V, G'.degree w ^ 2) = (∑ w : V, G.degree w ^ 2) + 2 * A.card * B.card := by
    rw [huniv_eq, Finset.sum_insert hu_not_ins, Finset.sum_insert hv_not_R,
      Finset.sum_insert hu_not_ins, Finset.sum_insert hv_not_R, hsum_R_sq]
    dsimp only [G']
    omega
  exact ⟨hother, hsum_deg, hsum_sq⟩

end MorpheusCD19
