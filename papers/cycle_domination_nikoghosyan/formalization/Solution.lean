-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusCD19

/-!
# Paper #19 Palomar Solution: 17/17 Cycle Domination & Extremal Graph Theory Proofs

Complete zero-gap, zero-compiler-trust, `-DwarningAsError=true` Mathlib4 `v4.36.0`
proofs discharging all 17 research-grade graph-theoretic and extremal-combinatorial
statements in `Challenge.lean` (`MorpheusCD19Challenge`) by definitional delegation
to `MorpheusCD19.*`.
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

/-- Iterated single-step Kelmans circumference floor recurrence `f_0(c) = c`,
`f_{m+1}(c) = ⌈f_m(c)/2⌉ + 1`. -/
def kelmansIterRec : ℕ → ℕ → ℕ
  | c, 0 => c
  | c, m + 1 => (kelmansIterRec c m + 1) / 2 + 1

/-- 2-step safe Kelmans decay witness `G_12^dbl` on `Fin 12`:
12-cycle plus chords `{0-6, 3-9, 0-3, 6-3, 6-9}`. -/
def g12DblGraph : SimpleGraph (Fin 12) where
  Adj a b :=
    a ≠ b ∧
    (((a.val + 1) % 12 = b.val ∨ (b.val + 1) % 12 = a.val) ∨
     ((a.val = 0 ∧ b.val = 6) ∨ (b.val = 0 ∧ a.val = 6)) ∨
     ((a.val = 3 ∧ b.val = 9) ∨ (b.val = 3 ∧ a.val = 9)) ∨
     ((a.val = 0 ∧ b.val = 3) ∨ (b.val = 0 ∧ a.val = 3)) ∨
     ((a.val = 6 ∧ b.val = 3) ∨ (b.val = 6 ∧ a.val = 3)) ∨
     ((a.val = 6 ∧ b.val = 9) ∨ (b.val = 6 ∧ a.val = 9)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun p => Or.inl (Or.symm p)) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inl (Or.symm p))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inl (Or.symm p)))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))))
                 (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.symm p))))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance g12DblGraphDecidable : DecidableRel g12DblGraph.Adj :=
  fun _ _ => instDecidableAnd

/-- Non-recursive cyclic adjacent-pair decomposition of a list of length `≥ 2`. -/
def cyclicPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | x :: y :: rest => (x :: y :: rest).zip (y :: rest ++ [x])

/-- Bit `0` (`v_1`), bit `1` (`v_2`), and bit `2` (`v_t`) of a 3-bit mask `m : Fin 7` (`m.val + 1 ∈ {1..7}`). -/
def maskB0 (m : Fin 7) : Bool := (m.val + 1) % 2 == 1
def maskB1 (m : Fin 7) : Bool := ((m.val + 1) / 2) % 2 == 1
def maskB2 (m : Fin 7) : Bool := ((m.val + 1) / 4) % 2 == 1
def maskIsA1 (m : Fin 7) : Bool := maskB0 m && !maskB2 m
def maskIsA2 (m : Fin 7) : Bool := maskB2 m && !maskB0 m
def maskIsMulti (m : Fin 7) : Bool :=
  (maskB0 m && maskB1 m) || (maskB0 m && maskB2 m) || (maskB1 m && maskB2 m)

/-- Exact longest-path arc weight on `P = v_1 v_2 ... v_t` (`t ≥ 4`) for 3-bit masks. -/
def maskArcW (t : ℕ) (u v : Fin 7) : ℕ :=
  if (maskB0 u && maskB2 v) || (maskB2 u && maskB0 v) then t + 1
  else if (maskB1 u && maskB2 v) || (maskB2 u && maskB1 v) then t
  else if (maskB0 u && maskB1 v) || (maskB1 u && maskB0 v) then 3
  else 2

/-- `K_3` crossing-arc predicate: every adjacent pair except identical singletons `{1, 2, 4}`. -/
def maskIsK3Cross (u v : Fin 7) : Bool :=
  !(u == v && (u.val == 0 || u.val == 1 || u.val == 3))

def sumB0 (L : List (Fin 7)) : ℕ := L.countP maskB0
def sumB1 (L : List (Fin 7)) : ℕ := L.countP maskB1
def sumB2 (L : List (Fin 7)) : ℕ := L.countP maskB2
def countMulti (L : List (Fin 7)) : ℕ := L.countP maskIsMulti
def singleGroups (L : List (Fin 7)) : ℕ :=
  (if L.any (· == (0 : Fin 7)) then 1 else 0) +
  (if L.any (· == (1 : Fin 7)) then 1 else 0) +
  (if L.any (· == (3 : Fin 7)) then 1 else 0)
def cyclicWeight (t : ℕ) (L : List (Fin 7)) : ℕ :=
  ((cyclicPairs L).map (fun p => maskArcW t p.1 p.2)).sum
def cyclicK3Cross (L : List (Fin 7)) : ℕ :=
  (cyclicPairs L).countP (fun p => maskIsK3Cross p.1 p.2)

/-- Parametric path-petal extremal join family `K_m ∨ (m + 1) P_a` on `Fin (m + (m + 1) * a)`. -/
def pathJoinGraph (m a : ℕ) : SimpleGraph (Fin (m + (m + 1) * a)) where
  Adj x y :=
    x ≠ y ∧
    (x.val < m ∨ y.val < m ∨
      ((x.val - m) / a = (y.val - m) / a ∧
       ((x.val - m) % a + 1 = (y.val - m) % a ∨ (y.val - m) % a + 1 = (x.val - m) % a)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
        (fun h2 => Or.elim h2 (fun hy => Or.inl hy)
          (fun hp => Or.inr (Or.inr (And.intro (Eq.symm hp.1) (Or.symm hp.2)))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance pathJoinGraphDecidable (m a : ℕ) :
    DecidableRel (pathJoinGraph m a).Adj :=
  fun _ _ => instDecidableAnd

/-- Minimal `2`-connected `6`-cycle `C_6 = (0, 1, 2, 3, 4, 5, 0)` on `Fin 6`
(`x = 0, a = 1, u = 2, y = 3, b = 4, v = 5`, non-adjacent pair `(2, 5)`). -/
def c6Graph : SimpleGraph (Fin 6) where
  Adj a b :=
    a ≠ b ∧ ((a.val + 1) % 6 = b.val ∨ (b.val + 1) % 6 = a.val)
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.symm h.2))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance c6GraphDecidable : DecidableRel c6Graph.Adj :=
  fun _ _ => instDecidableAnd

/-- Negative-control graph reproducing Edition 5's misprinted `8`-edge graph on `Fin 6`
(`x = 0, b = 1, u = 2, y = 3, a = 4, v = 5`, edges `{04, 02, 05, 34, 31, 24, 51, 41}`). -/
def ed5OldG6 : SimpleGraph (Fin 6) where
  Adj a b :=
    a ≠ b ∧
    (((a.val = 0 ∧ b.val = 4) ∨ (b.val = 0 ∧ a.val = 4)) ∨
     ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)) ∨
     ((a.val = 0 ∧ b.val = 5) ∨ (b.val = 0 ∧ a.val = 5)) ∨
     ((a.val = 3 ∧ b.val = 4) ∨ (b.val = 3 ∧ a.val = 4)) ∨
     ((a.val = 3 ∧ b.val = 1) ∨ (b.val = 3 ∧ a.val = 1)) ∨
     ((a.val = 2 ∧ b.val = 4) ∨ (b.val = 2 ∧ a.val = 4)) ∨
     ((a.val = 5 ∧ b.val = 1) ∨ (b.val = 5 ∧ a.val = 1)) ∨
     ((a.val = 4 ∧ b.val = 1) ∨ (b.val = 4 ∧ a.val = 1)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun p => Or.inl (Or.symm p)) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inl (Or.symm p))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inl (Or.symm p)))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p)))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p))))))))
                 (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.symm p))))))))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance ed5OldG6Decidable : DecidableRel ed5OldG6.Adj :=
  fun _ _ => instDecidableAnd

/-! ### Complete Discharged Theorem Proofs (17/17 Verified) -/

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

theorem kelmans_shift_cut_transfer_kappa_monotone {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S X Y : Set V) (u v : V)
    (hdisj : Disjoint X Y)
    (hnoXY : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (huv : u ≠ v) :
    ((u ∈ S → v ∈ X → u ∉ Y → ∀ y ∈ Y, ¬ (kelmansShift G u v).Adj u y) ∧
     (u ∈ X → v ∈ Y → ∀ w ∈ X, ¬ (kelmansShift G u v).Adj u w)) ∧
    (∀ l1 l2 p1 p2 : ℕ, 1 ≤ p1 → p1 < l1 → 1 ≤ p2 → p2 < l2 →
      (l1 + l2 + 1) / 2 + 1 ≤ 1 + max p1 (l1 - p1) + max p2 (l2 - p2) ∧
      (l1 + l2 + 1) / 2 + 2 ≤ 2 + max p1 (l1 - p1) + max p2 (l2 - p2)) :=
  MorpheusCD19.kelmans_shift_cut_transfer_kappa_monotone G S X Y u v hdisj hnoXY huv

theorem bondy_v2_charging_and_k4_dirac_annihilation :
    (∀ k delta : ℕ, 4 ≤ k → k ≤ delta →
      ((k : ℝ) + 1) * (delta : ℝ) - (k : ℝ) * ((k : ℝ) - 1) =
        (((delta - k + 2) * (k + 1) - 2 : ℕ) : ℝ)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (t : ℕ), 4 ≤ t →
      (2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) ≤
        cyclicWeight t (x :: y :: tail)) ∧
      ((∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true) →
       (∃ u2 ∈ x :: y :: tail, maskIsA2 u2 = true) →
       2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) + 2 * (t - 2) ≤
        cyclicWeight t (x :: y :: tail)) ∧
      (((∀ m ∈ x :: y :: tail, maskIsA1 m = false) ∨ (∀ m ∈ x :: y :: tail, maskIsA2 m = false)) →
       (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) ≤
        cyclicWeight t (x :: y :: tail))) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (delta e : ℕ),
      6 ≤ delta →
      delta - 2 ≤ sumB0 (x :: y :: tail) →
      delta - 2 ≤ sumB2 (x :: y :: tail) →
      delta - 3 ≤ sumB1 (x :: y :: tail) + e →
      5 * delta - 7 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) ∧
      ((delta - 4 + 2) * 5 - 2) + 5 = 5 * delta - 7 ∧
      5 * delta - 6 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e)) ∧
    (cyclicWeight 4 [4, 6, 6, 6] + 4 = 5 * 6 - 6 ∧
     cyclicWeight 4 [4, 6, 6, 6] + 4 < 5 * 6 - 3) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (k t delta e : ℕ),
      4 ≤ k → k ≤ t → k ≤ delta →
      delta - k + 2 ≤ sumB0 (x :: y :: tail) →
      delta - k + 2 ≤ sumB2 (x :: y :: tail) →
      delta - k + 1 ≤ sumB1 (x :: y :: tail) + e →
      (delta - k + 2) * (k + 1) + k ≤ cyclicWeight t (x :: y :: tail) + (k + e) ∨
      5 * delta - 2 * k + 5 ≤ cyclicWeight t (x :: y :: tail) + (k + e)) ∧
    (∀ delta : ℕ, 12 ≤ delta → 5 * delta - 7 < 6 * (delta - 4) + 6) ∧
    (3 * (27 * 28 / 2) + 21 * (2 * 21 + 2 - 1) = 2037) :=
  MorpheusCD19.bondy_v2_charging_and_k4_dirac_annihilation

theorem jung_shifted_hyperbola_and_minimal_barriers :
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (k t q e : ℕ),
      5 ≤ k → k - 1 ≤ t →
      q + 3 ≤ sumB0 (x :: y :: tail) →
      q + 3 ≤ sumB2 (x :: y :: tail) →
      q + 2 ≤ sumB1 (x :: y :: tail) + e →
      k * (q + 2) + k ≤ cyclicWeight t (x :: y :: tail) ∨
      5 * q + 2 * k + 8 ≤ cyclicWeight t (x :: y :: tail) + e) ∧
    (∀ k q : ℕ, 5 ≤ k →
      (k * (q + 2) ≤ 4 * q + 2 * k + 8 + q ↔ (k - 5) * q ≤ 8)) ∧
    (∀ k q e : ℝ, (4 * q + 2 * k + 8 + q - e) - k * (q + 2) = 8 - (k - 5) * q - e) ∧
    (7 * (3 + 2) ≤ 4 * 3 + 2 * 7 + 8 + 3 ∧
     7 * (4 + 2) ≤ 4 * 4 + 2 * 7 + 8 + 4 ∧
     9 * (2 + 2) ≤ 4 * 2 + 2 * 9 + 8 + 2 ∧
     13 * (1 + 2) ≤ 4 * 1 + 2 * 13 + 8 + 1) ∧
    (4 * 3 + 2 * 8 + 8 + 3 = 39 ∧ 8 * (3 + 2) = 40 ∧
     4 * 5 + 2 * 7 + 8 + 5 = 47 ∧ 7 * (5 + 2) = 49 ∧
     4 * 1 + 2 * 14 + 8 + 1 = 41 ∧ 14 * (1 + 2) = 42) :=
  MorpheusCD19.jung_shifted_hyperbola_and_minimal_barriers

theorem shifted_master_g_hyperbola_and_lam5_wall :
    ((nikoghosyanJoinGraph 5 4).minDegree = 8 ∧
     ∀ (u : Fin 29) (c : (nikoghosyanJoinGraph 5 4).Walk u u), c.IsCycle →
       c.length ≤ 5 * (8 - 5 + 2) ∧ c.length < 5 * (8 - 5 + 2) + 3) ∧
    (∀ q : ℕ, 1 ≤ q →
      (pathJoinGraph (q + 4) 4).minDegree = 5 + q ∧
      (∀ (u : Fin ((q + 4) + (q + 4 + 1) * 4)) (c : (pathJoinGraph (q + 4) 4).Walk u u),
        c.IsCycle → c.length ≤ 5 * (q + 2) + 10 ∧ c.length < 5 * (q + 2) + 13) ∧
      (pathJoinGraph (q + 3) 3).minDegree = 4 + q ∧
      (∀ (u : Fin ((q + 3) + (q + 3 + 1) * 3)) (c : (pathJoinGraph (q + 3) 3).Walk u u),
        c.IsCycle → c.length ≤ 4 * (q + 2) + 4 ∧ c.length < 4 * (q + 2) + 8)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (lam g t q r r2 e : ℕ),
      5 ≤ lam → 2 ≤ g → g ≤ lam - 1 → lam - 1 ≤ t →
      lam + q + 1 - g + r ≤ sumB0 (x :: y :: tail) →
      lam + q + 1 - g + r ≤ sumB2 (x :: y :: tail) →
      lam + q - g + r2 ≤ sumB1 (x :: y :: tail) + e →
      lam * (q + 2) + lam * (lam - g - 1 + r) ≤ cyclicWeight t (x :: y :: tail) ∨
      7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 ≤ cyclicWeight t (x :: y :: tail) + e) ∧
    (∀ lam g q r r2 e : ℝ,
      (7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 - e) - lam * (q + 2) =
        5 * (lam - g) - 2 + 4 * r + r2 - (lam - 5) * q - e ∧
      (5 * (lam - g) - 2 - (lam - 5) * (q - r)) - (5 * (lam - g) - 2 + 4 * r - (lam - 5) * q) =
        (lam - 9) * r ∧
      (4 * (lam - g) - (lam - 4) * (q - r)) - (4 * (lam - g) + 4 * r - (lam - 4) * q) =
        (lam - 8) * r) ∧
    (cyclicWeight 4 [4, 6, 6, 6] = 5 * (1 + 2) + 5 ∧
     cyclicWeight 4 [4, 6, 6, 6] < 5 * (1 + 2) + 8) ∧
    (∀ lam q r r2 : ℕ, 6 ≤ lam → (lam - 5) * q ≤ 5 * (lam - 5) + 4 * r + r2 →
      lam * (q + 2) + 3 ≤ 7 * lam + 5 * q - 5 * 4 - 2 + 4 * r + r2) :=
  MorpheusCD19.shifted_master_g_hyperbola_and_lam5_wall

theorem unconditional_smith_t_le_3_p4_free_closure :
    (∀ k c s : ℕ, 2 ≤ k → 2 * k ≤ c → c ≤ 2 * s → k ≤ s) ∧
    (∀ k a1 a2 r s : ℕ, 2 ≤ k →
      k - 1 ≤ a1 + r → k - 1 ≤ a2 + r → k ≤ a1 + a2 + r →
      let b := if 0 < a1 ∧ 0 < a2 then r + 2 else if 0 < a1 ∨ 0 < a2 then r + 1 else r
      let c := 2 * (a1 + a2 + r) + b
      3 * k ≤ c ∧ (c ≤ 3 * s → k ≤ s)) ∧
    (∀ k a1 a2 r s : ℕ, 2 ≤ k →
      k - 1 ≤ a1 + r → k - 1 ≤ a2 + r →
      let u := a1 + a2 + r
      let c := if 0 < a1 ∧ 0 < a2 then 2 * u + 2 * (r + 2)
               else if 0 < a1 ∨ 0 < a2 then 2 * u + 2 * (r + 1)
               else if r < k then 4 * r + 2 else 4 * r
      4 * k - 2 ≤ c ∧ (c ≤ 4 * s → k ≤ s)) ∧
    (∀ k r1 r2 r3 m s : ℕ, 2 ≤ k →
      k ≤ r1 + r2 + r3 + m →
      k ≤ r1 + m + 2 → k ≤ r2 + m + 2 → k ≤ r3 + m + 2 →
      k ≤ r1 + r2 + m + 1 → k ≤ r1 + r3 + m + 1 → k ≤ r2 + r3 + m + 1 →
      let sg := (if 0 < r1 then 1 else 0) + (if 0 < r2 then 1 else 0) + (if 0 < r3 then 1 else 0)
      let c := 2 * (r1 + r2 + r3 + m) + 2 * (m + sg)
      4 * k ≤ c ∧ (c ≤ 4 * s → k ≤ s)) ∧
    (∀ k t delta : ℕ, 2 ≤ k → 1 ≤ t → k ≤ delta → delta ≤ k + t - 1 →
      (k * (delta - k + 2) + t) / (t + 1) + (k * (k + t - 1 - delta)) / (t + 1) = k) ∧
    (∀ k t delta : ℕ, 2 ≤ k → 1 ≤ t → k ≤ delta →
      ((k - 1) * (t + 1) < k * (delta - k + 2) ↔ k + t - 1 ≤ delta + t / k)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)),
      (1 ≤ countMulti (x :: y :: tail) ∨ 2 ≤ singleGroups (x :: y :: tail)) →
      countMulti (x :: y :: tail) + singleGroups (x :: y :: tail) ≤
        cyclicK3Cross (x :: y :: tail)) :=
  MorpheusCD19.unconditional_smith_t_le_3_p4_free_closure

private theorem kelmansIterRec_eq_morpheus (c : ℕ) :
    ∀ m : ℕ, kelmansIterRec c m = MorpheusCD19.kelmansIterRec c m
  | 0 => rfl
  | m + 1 => by
    change (kelmansIterRec c m + 1) / 2 + 1 = (MorpheusCD19.kelmansIterRec c m + 1) / 2 + 1
    rw [kelmansIterRec_eq_morpheus c m]

theorem iterated_kelmans_recurrence_and_g12dbl_witness :
    (∀ c m : ℕ, 3 ≤ c → kelmansIterRec c m = (c - 2 + (2 ^ m - 1)) / 2 ^ m + 2) ∧
    (∀ c m : ℕ, 3 ≤ c → c - 2 ≤ 2 ^ m → kelmansIterRec c m = 3) ∧
    (let G1 := kelmansShift g12DblGraph 0 6
     let G2 := kelmansShift G1 3 9
     (∀ z : Fin 12, (g12DblGraph.induce {v : Fin 12 | v ≠ z}).Connected) ∧
     (∀ z : Fin 12, (G1.induce {v : Fin 12 | v ≠ z}).Connected) ∧
     (∀ z : Fin 12, (G2.induce {v : Fin 12 | v ≠ z}).Connected) ∧
     (∑ w : Fin 12, g12DblGraph.degree w ^ 2) = 114 ∧
     (∑ w : Fin 12, G1.degree w ^ 2) = 126 ∧
     (∑ w : Fin 12, G2.degree w ^ 2) = 138 ∧
     (∃ (u : Fin 12) (c : g12DblGraph.Walk u u), c.IsCycle ∧ c.length = 12) ∧
     (∃ (u : Fin 12) (c : G2.Walk u u), c.IsCycle ∧ c.length = 6) ∧
     (∀ (u : Fin 12) (c : G2.Walk u u), c.IsCycle → c.length ≤ 6)) := by
  have h := MorpheusCD19.iterated_kelmans_recurrence_and_g12dbl_witness
  refine ⟨fun c m hc => (kelmansIterRec_eq_morpheus c m).trans (h.1 c m hc),
    fun c m hc hle => (kelmansIterRec_eq_morpheus c m).trans (h.2.1 c m hc hle),
    h.2.2⟩

theorem c6_kelmans_non_adj_path_lift_refutation :
    ¬ c6Graph.Adj 2 5 ∧
    (∀ z : Fin 6, (c6Graph.induce {v : Fin 6 | v ≠ z}).Connected) ∧
    (∑ w : Fin 6, c6Graph.degree w ^ 2) = 24 ∧
    (∑ w : Fin 6, (kelmansShift c6Graph 2 5).degree w ^ 2) = 32 ∧
    (∃ p : c6Graph.Walk 0 3, p.IsPath ∧ p.length = 3) ∧
    (∀ p : c6Graph.Walk 0 3, p.IsPath → p.length ≤ 3) ∧
    (∃ p : (kelmansShift c6Graph 2 5).Walk 0 3, p.IsPath ∧ p.length = 4) ∧
    (∃ p : ed5OldG6.Walk 0 3, p.IsPath ∧ p.length = 4) :=
  MorpheusCD19.c6_kelmans_non_adj_path_lift_refutation

theorem graph_v2_external_degree_and_order_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C P : Finset V) (v2 : V) (k : ℕ)
    (hdisj : Disjoint C P) (hk1 : 1 ≤ k) (hkP : k ≤ P.card)
    (hNP : (G.neighborFinset v2 ∩ P).card ≤ k - 1) :
    let e := (G.neighborFinset v2 \ (C ∪ P)).card
    G.minDegree + 1 ≤ (G.neighborFinset v2 ∩ C).card + e + k ∧
    C.card + k + e ≤ Fintype.card V ∧
    (∀ B : ℕ, B ≤ C.card + e → B + k ≤ Fintype.card V) :=
  MorpheusCD19.graph_v2_external_degree_and_order_bridge G C P v2 k hdisj hk1 hkP hNP

theorem k3_two_vertex_cut_connectivity_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (x y z : V) (k : ℕ)
    (hC_ne : C.Nonempty)
    (hxC : x ∉ C) (hyC : y ∉ C) (hzC : z ∉ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hiso : ∀ u : V, (u = x ∨ u = y ∨ u = z) → ∀ v : V, G.Adj u v →
      v = x ∨ v = y ∨ v = z ∨ v ∈ C)
    (hsep : 2 * (C.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card ≤ C.card)
    (hconn : ∀ S : Finset V, S.card < k → (G.induce {w : V | w ∉ S}).Connected) :
    let r1 := (C.filter (fun w => G.Adj x w ∧ ¬ G.Adj y w ∧ ¬ G.Adj z w)).card
    let r2 := (C.filter (fun w => ¬ G.Adj x w ∧ G.Adj y w ∧ ¬ G.Adj z w)).card
    let r3 := (C.filter (fun w => ¬ G.Adj x w ∧ ¬ G.Adj y w ∧ G.Adj z w)).card
    let m := (C.filter (fun w =>
      (G.Adj x w ∧ G.Adj y w) ∨ (G.Adj x w ∧ G.Adj z w) ∨ (G.Adj y w ∧ G.Adj z w))).card
    let sg := (if 0 < r1 then 1 else 0) + (if 0 < r2 then 1 else 0) + (if 0 < r3 then 1 else 0)
    (C.filter (fun w => G.Adj y w ∨ G.Adj z w)).card = r2 + r3 + m ∧
    k ≤ r1 + r2 + r3 + m ∧
    (k ≤ r1 + m + 2 ∧ k ≤ r2 + m + 2 ∧ k ≤ r3 + m + 2) ∧
    (k ≤ r1 + r2 + m + 1 ∧ k ≤ r1 + r3 + m + 1 ∧ k ≤ r2 + r3 + m + 1) ∧
    4 * k ≤ 2 * (r1 + r2 + r3 + m) + 2 * (m + sg) :=
  MorpheusCD19.k3_two_vertex_cut_connectivity_lemma G C x y z k hC_ne hxC hyC hzC hxy hxz hyz hiso hsep hconn

end MorpheusCD19Challenge
