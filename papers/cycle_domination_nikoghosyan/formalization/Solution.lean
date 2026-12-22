-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusCD19

/-!
# Paper #19 Palomar Solution: 8/8 Cycle Domination & Extremal Graph Theory Proofs

Complete zero-gap, zero-compiler-trust, `-DwarningAsError=true` Mathlib4 `v4.36.0`
proofs discharging all 8 research-grade graph-theoretic statements in `Challenge.lean`
(`MorpheusCD19Challenge`) by definitional delegation to `MorpheusCD19.*`.
-/

@[expose] public section

namespace MorpheusCD19Challenge

open scoped BigOperators

/-! ### Standalone Canonical Definitions (Byte-Identical to `Challenge.lean`) -/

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
  symm := Std.Symm.mk (fun a b h =>
    And.intro (Ne.symm h.1)
      (Decidable.byCases (p := b = u)
        (fun hbu =>
          have hau : a ≠ u := fun h' => h.1 (Eq.trans h' (Eq.symm hbu))
          Eq.mpr (ite_eq_left hbu)
            (Eq.mp (Eq.trans (ite_eq_right hau) (ite_eq_left hbu)) h.2))
        (fun hbu =>
          Decidable.byCases (p := a = u)
            (fun hau =>
              Eq.mpr (Eq.trans (ite_eq_right hbu) (ite_eq_left hau))
                (Eq.mp (ite_eq_left hau) h.2))
            (fun hau =>
              have h2 := Eq.mp (Eq.trans (ite_eq_right hau) (ite_eq_right hbu)) h.2
              Eq.mpr (Eq.trans (ite_eq_right hbu) (ite_eq_right hau))
                (Decidable.byCases (p := b = v)
                  (fun hbv =>
                    have hav : a ≠ v := fun h' => h.1 (Eq.trans h' (Eq.symm hbv))
                    Eq.mpr (ite_eq_left hbv)
                      (Eq.mp (Eq.trans (ite_eq_right hav) (ite_eq_left hbv)) h2))
                  (fun hbv =>
                    Decidable.byCases (p := a = v)
                      (fun hav =>
                        Eq.mpr (Eq.trans (ite_eq_right hbv) (ite_eq_left hav))
                          (Eq.mp (ite_eq_left hav) h2))
                      (fun hav =>
                        Eq.mpr (Eq.trans (ite_eq_right hbv) (ite_eq_right hav))
                          ((G.adj_comm a b).mp
                            (Eq.mp (Eq.trans (ite_eq_right hav) (ite_eq_right hbv)) h2)))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance kelmansShiftDecidableRel {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (kelmansShift G u v).Adj :=
  fun _ _ => instDecidableAnd

/-- Parametric Nikoghosyan extremal join graph `H(lam, a) = K_lam ∨ (lam + 1) K_a` on
`Fin (lam + (lam + 1) * a)`. -/
def nikoghosyanJoinGraph (lam a : ℕ) : SimpleGraph (Fin (lam + (lam + 1) * a)) where
  Adj x y := x ≠ y ∧ (x.val < lam ∨ y.val < lam ∨ (x.val - lam) / a = (y.val - lam) / a)
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
        (fun h2 => Or.elim h2 (fun hy => Or.inl hy) (fun hp => Or.inr (Or.inr (Eq.symm hp))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance nikoghosyanJoinGraphDecidable (lam a : ℕ) :
    DecidableRel (nikoghosyanJoinGraph lam a).Adj :=
  fun _ _ => instDecidableAnd

/-- Two `K_4` cliques sharing cut-vertex `0` on `Fin 7`. -/
def twoK4Graph : SimpleGraph (Fin 7) where
  Adj x y := x ≠ y ∧ ((x.val ≤ 3 ∧ y.val ≤ 3) ∨
    ((x.val = 0 ∨ 4 ≤ x.val) ∧ (y.val = 0 ∨ 4 ≤ y.val)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun p => Or.inl (And.intro p.2 p.1))
        (fun p => Or.inr (And.intro p.2 p.1))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance twoK4GraphDecidable : DecidableRel twoK4Graph.Adj :=
  fun _ _ => instDecidableAnd

/-- `K_2 ∨ 3 K_2` on `Fin 8` (identical to `nikoghosyanJoinGraph 2 2`). -/
def pairThreeEdgesGraph : SimpleGraph (Fin 8) :=
  nikoghosyanJoinGraph 2 2

instance pairThreeEdgesGraphDecidable : DecidableRel pairThreeEdgesGraph.Adj :=
  nikoghosyanJoinGraphDecidable 2 2

/-- Li & Ning (2021) Theorem 1.1 sharpness family `K_m ∨ (m + 2) K_1` on `Fin (2 * m + 2)`. -/
def liNingJoinGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 2)) where
  Adj x y := x ≠ y ∧ (x.val < m ∨ y.val < m)
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.symm h.2))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance liNingJoinGraphDecidable (m : ℕ) : DecidableRel (liNingJoinGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-! ### Complete Discharged Theorem Proofs (8/8 Verified) -/

theorem nikoghosyan_real_degree_equiv_and_duality (n delta lam : ℕ)
    (hlam1 : 1 ≤ lam) (hlamd : lam ≤ delta) :
    let mu := delta - lam + 1
    ((((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (delta : ℝ)) ↔
      n + 2 ≤ (delta - lam + 2) * (lam + 1)) ∧
    1 ≤ mu ∧ mu ≤ delta ∧
    delta - mu + 1 = lam ∧
    (delta - lam + 2) * (lam + 1) = (delta - mu + 2) * (mu + 1) ∧
    (delta - lam + 2 < lam → mu < lam ∧ lam * (delta - lam + 2) = (mu + 1) * (delta - mu + 1)) :=
  MorpheusCD19.nikoghosyan_real_degree_equiv_and_duality n delta lam hlam1 hlamd

theorem nikoghosyan_thm2_implies_thm1_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam t : ℕ)
    (hlam_t : lam ≤ t) (ht_dl : t ≤ G.minDegree - lam) (hlam_d : lam ≤ G.minDegree)
    (hdeg : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ)) :
    Fintype.card V + 2 ≤ (t + 1) * (G.minDegree - t + 1) + (t + 1) ∧
    ∀ (C H : Finset V), Disjoint C H →
      (t + 1) * (G.minDegree - t + 1) ≤ C.card → t + 1 ≤ H.card → False :=
  MorpheusCD19.nikoghosyan_thm2_implies_thm1_bridge G lam t hlam_t ht_dl hlam_d hdeg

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

theorem kelmans_shift_graph_potential_and_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    let G' := kelmansShift G u v
    let A := (G.neighborFinset u \ G.neighborFinset v).erase v
    let B := (G.neighborFinset v \ G.neighborFinset u).erase u
    (∀ w : V, w ≠ u → w ≠ v → G'.degree w = G.degree w) ∧
    (∑ w : V, G'.degree w) = (∑ w : V, G.degree w) ∧
    (∑ w : V, G'.degree w ^ 2) = (∑ w : V, G.degree w ^ 2) + 2 * A.card * B.card :=
  MorpheusCD19.kelmans_shift_graph_potential_and_sum G u v huv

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
      (G.minDegree - lam + 2) * (lam + 1) + 1) :=
  MorpheusCD19.nikoghosyan_join_family_exact_extremality lam a hlam2 ha1

theorem twoK4_connectivity_sharpness_witness :
    twoK4Graph.Connected ∧
    twoK4Graph.minDegree = 3 ∧
    ((Fintype.card (Fin 7) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ≤ (twoK4Graph.minDegree : ℝ) ∧
    ¬ (twoK4Graph.induce {v : Fin 7 | v ≠ 0}).Connected ∧
    (∃ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle ∧ c.length = 4) ∧
    (∀ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle → c.length ≤ 4) :=
  MorpheusCD19.twoK4_connectivity_sharpness_witness

theorem pairThreeEdges_degree_sharpness_witness :
    pairThreeEdgesGraph.Connected ∧
    (∀ x : Fin 8, (pairThreeEdgesGraph.induce {v : Fin 8 | v ≠ x}).Connected) ∧
    pairThreeEdgesGraph.minDegree = 3 ∧
    (pairThreeEdgesGraph.minDegree : ℝ) <
      ((Fintype.card (Fin 8) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ∧
    (∃ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle ∧ c.length = 6) ∧
    (∀ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle → c.length ≤ 6) :=
  MorpheusCD19.pairThreeEdges_degree_sharpness_witness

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
      ∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m) :=
  MorpheusCD19.li_ning_woodall_bipartite_sharpness_family m hm2

end MorpheusCD19Challenge
