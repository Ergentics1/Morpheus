-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic
public import MorpheusCD19.SimpleGraph.Kelmans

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

/-- Paper #19's `kelmansShift G u v` coincides definitionally-extensionally with the general
Mathlib4-style `SimpleGraph.kelmans G u v`. -/
theorem kelmansShift_eq_kelmans {V : Type*} [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    kelmansShift G u v = G.kelmans u v := by
  ext a b
  by_cases hab : a = b
  · subst hab; simp [kelmansShift]
  · by_cases hau : a = u
    · subst hau
      by_cases hbv : b = v
      · subst hbv
        simp only [kelmansShift, SimpleGraph.kelmans_adj_left_right]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hab, h, Or.inl trivial⟩⟩
      · simp only [kelmansShift, SimpleGraph.kelmans_adj_left_iff G a v hbv, hbv, false_or]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hab, h⟩⟩
    · by_cases hbu : b = u
      · subst hbu
        rw [(kelmansShift G b v).adj_comm, (G.kelmans b v).adj_comm]
        by_cases hav : a = v
        · subst hav
          simp only [kelmansShift, SimpleGraph.kelmans_adj_left_right]
          exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨Ne.symm hab, h, Or.inl trivial⟩⟩
        · simp only [kelmansShift, SimpleGraph.kelmans_adj_left_iff G b v hav, hav, false_or]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨Ne.symm hab, h⟩⟩
      · by_cases hav : a = v
        · subst hav
          simp only [kelmansShift, hau, hbu, ↓reduceIte,
            SimpleGraph.kelmans_adj_right_iff G u a hbu (Ne.symm hab)]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hab, h⟩⟩
        · by_cases hbv : b = v
          · subst hbv
            simp only [kelmansShift, hau, hbu, hav, ↓reduceIte]
            rw [(G.kelmans u b).adj_comm, SimpleGraph.kelmans_adj_right_iff G u b hau hab]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hab, h⟩⟩
          · simp only [kelmansShift, hau, hbu, hav, hbv, ↓reduceIte,
              SimpleGraph.kelmans_adj_of_ne G u v hau hav hbu hbv]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hab, h⟩⟩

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
  have hdeg : ∀ w : V, (kelmansShift G u v).degree w = (G.kelmans u v).degree w := fun w ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext x
    simp [kelmansShift_eq_kelmans]
  refine ⟨fun w hwu hwv ↦ (hdeg w).trans (SimpleGraph.degree_kelmans_of_ne G u v hwu hwv), ?_, ?_⟩
  · simpa only [hdeg] using SimpleGraph.sum_degrees_kelmans G u v
  · simpa only [hdeg] using SimpleGraph.sum_sq_degrees_kelmans G u v huv

end MorpheusCD19
