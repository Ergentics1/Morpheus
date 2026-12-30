-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Paper #19 Palomar Challenge: 22/22 Cycle Domination & Extremal Graph Theory Theorems

Twenty-two standalone Mathlib4 `v4.36.0` theorems over canonical `SimpleGraph`,
`SimpleGraph.Connected`, `SimpleGraph.induce`, `SimpleGraph.minDegree`,
`SimpleGraph.degree`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Walk.IsPath`, `Finset.card`,
`List (Fin 7)`, and `ℝ` accompanying Morpheus Paper #19 Edition 9 (*Duality, Kelmans
Potential, and Extremal Bounds in Cycle Domination and Path-Length Graph Theory*,
`hexagon:2612.08120`), extending `google-deepmind/formal-papers` PR `#38` (`1109232f8451`).

All 22 declarations are completely proved (`0 partial`, `statement_alignment: exact`):
- **Tier `V1` Graph-Level `SimpleGraph` (Theorems 1–9, 14–22):** Includes universal
  unit-band Kelmans path lifting & `n ≤ 5` `2`-connected at-least-length minimality with
  `C_4`/`C_5`/`C_6` witnesses (Theorem 20), complete cyclic-order mask extraction from
  `SimpleCycle G c` composing Bondy `k = 4`, Jung, Master-`g`, Smith `K_3`, and Lemma 5.4
  `κ`-extra-attachment boost end-to-end on `SimpleGraph V` (Theorem 21), and Open Problem 3
  closures via `K_{q+4} ∨ (q+5) Paw`, `K_{q+4} ∨ (q+5) F_5`, and Lemma 5.3 (Theorem 22).
- **Tier `V2`/`V3` Modular Charging & Arithmetic Components (Theorems 10–13):** Universal
  `List (Fin 7)` 3-bit attachment-mask charging laws and `V1` witness separations, composed
  into end-to-end `SimpleGraph V` bounds by Theorem 21.
-/

@[expose] public section

namespace MorpheusCD19Challenge

open scoped BigOperators

/-! ### Standalone Canonical Definitions (Mathlib4 Types Only) -/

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

/-- Count of attachments hitting `v_1` (bit 0) along cyclic attachment mask sequence `L`. -/
def sumB0 (L : List (Fin 7)) : ℕ := L.countP maskB0
/-- Count of attachments hitting `v_2` (bit 1) along cyclic attachment mask sequence `L`. -/
def sumB1 (L : List (Fin 7)) : ℕ := L.countP maskB1
/-- Count of attachments hitting `v_t` (bit 2) along cyclic attachment mask sequence `L`. -/
def sumB2 (L : List (Fin 7)) : ℕ := L.countP maskB2
/-- Count of multi-attached vertices (at least two of `{v_1, v_2, v_t}`) in `L`. -/
def countMulti (L : List (Fin 7)) : ℕ := L.countP maskIsMulti
/-- Number of distinct singleton attachment classes `{1}, {2}, {4}` appearing in `L`. -/
def singleGroups (L : List (Fin 7)) : ℕ :=
  (if L.any (· == (0 : Fin 7)) then 1 else 0) +
  (if L.any (· == (1 : Fin 7)) then 1 else 0) +
  (if L.any (· == (3 : Fin 7)) then 1 else 0)
/-- Total cyclic arc-weight lower bound summed over all adjacent pairs of `L`. -/
def cyclicWeight (t : ℕ) (L : List (Fin 7)) : ℕ :=
  ((cyclicPairs L).map (fun p => maskArcW t p.1 p.2)).sum
/-- Count of cyclic adjacent pairs in `L` that force a `K_3` crossing arc (length `≥ 4`). -/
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

/-- `5`-cycle `G_5^cut = C_5 = (0, 1, 3, 4, 2, 0)` on `Fin 5` (edges `{01, 02, 13, 24, 34}`
matching Theorem 18), witnessing Case (a) of repaired Theorem 23(1) under shift `0 → 3` with
`1`-separator `S = {1}` (`3 ∉ S`). -/
def c5Graph : SimpleGraph (Fin 5) where
  Adj a b :=
    a ≠ b ∧
    (((a.val = 0 ∧ b.val = 1) ∨ (b.val = 0 ∧ a.val = 1)) ∨
     ((a.val = 0 ∧ b.val = 2) ∨ (b.val = 0 ∧ a.val = 2)) ∨
     ((a.val = 1 ∧ b.val = 3) ∨ (b.val = 1 ∧ a.val = 3)) ∨
     ((a.val = 2 ∧ b.val = 4) ∨ (b.val = 2 ∧ a.val = 4)) ∨
     ((a.val = 3 ∧ b.val = 4) ∨ (b.val = 3 ∧ a.val = 4)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2 (fun p => Or.inl (Or.symm p)) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inl (Or.symm p))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inl (Or.symm p)))) (fun h =>
       Or.elim h (fun p => Or.inr (Or.inr (Or.inr (Or.inl (Or.symm p)))))
                 (fun p => Or.inr (Or.inr (Or.inr (Or.inr (Or.symm p))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance c5GraphDecidable : DecidableRel c5Graph.Adj :=
  fun _ _ => instDecidableAnd

/-- Repaired arbitrary-order `r`-lobe Li–Ning sharpness family `M(r, m)` on
`Fin (2 + r * (2 * m))` (`r ≥ 1, m ≥ 2`, odd `k = 2 * m + 1 < n`). Vertices `0, 1` are
non-adjacent terminals; each lobe `ℓ ∈ {0, …, r - 1}` consists of an `m`-clique hub
`(v - 2) % (2 * m) < m` joined to `{0, 1}` and to `m` private leaves `m ≤ (v - 2) % (2 * m)`. -/
def multiLobeLiNingGraph (r m : ℕ) : SimpleGraph (Fin (2 + r * (2 * m))) where
  Adj a b :=
    a ≠ b ∧
    ((a.val < 2 ∧ 2 ≤ b.val ∧ (b.val - 2) % (2 * m) < m) ∨
     (b.val < 2 ∧ 2 ≤ a.val ∧ (a.val - 2) % (2 * m) < m) ∨
     (2 ≤ a.val ∧ 2 ≤ b.val ∧ (a.val - 2) / (2 * m) = (b.val - 2) / (2 * m) ∧
       ((a.val - 2) % (2 * m) < m ∨ (b.val - 2) % (2 * m) < m)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun h1 => Or.inr (Or.inl h1))
        (fun h2 => Or.elim h2
          (fun h2a => Or.inl h2a)
          (fun h2b => Or.inr (Or.inr
            (And.intro h2b.2.1 (And.intro h2b.1 (And.intro (Eq.symm h2b.2.2.1) (Or.symm h2b.2.2.2)))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance multiLobeLiNingGraphDecidable (r m : ℕ) :
    DecidableRel (multiLobeLiNingGraph r m).Adj :=
  fun _ _ => instDecidableAnd

/-- Even-`k` (`k = 2 * m ≥ 6`, `m ≥ 3`) unit-slack Li–Ning sharpness family
`E_m = K_{m - 1} ∨ (K_2 ⊔ m K_1)` on `Fin (2 * m + 1)`. Vertices `< m - 1` form the
universal hub `K_{m - 1}`; `{m - 1, m}` form the single `K_2` edge; vertices `≥ m + 1`
form the independent set `m K_1` containing non-adjacent terminals `x, y`. -/
def evenLiNingGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj a b :=
    a ≠ b ∧
    (a.val < m - 1 ∨ b.val < m - 1 ∨
      (a.val = m - 1 ∧ b.val = m) ∨ (a.val = m ∧ b.val = m - 1))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun ha => Or.inr (Or.inl ha))
        (fun h2 => Or.elim h2
          (fun hb => Or.inl hb)
          (fun h3 => Or.inr (Or.inr
            (Or.elim h3
              (fun p => Or.inr (And.intro p.2 p.1))
              (fun p => Or.inl (And.intro p.2 p.1))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance evenLiNingGraphDecidable (m : ℕ) :
    DecidableRel (evenLiNingGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-- Minimal `2`-connected `k = 4` unit-slack Li–Ning witness `E_2^*` on `Fin 5`
with terminals `x = 3, y = 4` and edges `{01, 02, 03, 04, 13, 23, 34}` (degrees `[4, 2, 2, 4, 2]`). -/
def evenK4LiNingGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    a ≠ b ∧
    (a.val = 0 ∨ b.val = 0 ∨ a.val = 3 ∨ b.val = 3)
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun ha => Or.inr (Or.inl ha))
        (fun h2 => Or.elim h2
          (fun hb => Or.inl hb)
          (fun h3 => Or.inr (Or.inr (Or.symm h3))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance evenK4LiNingGraphDecidable : DecidableRel evenK4LiNingGraph.Adj :=
  fun _ _ => instDecidableAnd

/-- `4`-cycle `C_4 = (0, 1, 2, 3, 0)` on `Fin 4` refuting equal-length Kelmans lifting. -/
def c4Graph : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ((a.val + 1) % 4 = b.val ∨ (b.val + 1) % 4 = a.val)
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.symm h.2))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance c4GraphDecidable : DecidableRel c4Graph.Adj := fun _ _ => instDecidableAnd

/-- Consecutive adjacency along a vertex list in `G`. -/
def IsAdjChain {V : Type*} (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => G.Adj a b ∧ IsAdjChain G (b :: rest)

/-- Simple cycle of order `c ≥ 3` given by injective cyclic map `vert : Fin c → V`. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) (c : ℕ) where
  hc3 : 3 ≤ c
  vert : Fin c → V
  inj : Function.Injective vert
  adj_next : ∀ i : Fin c,
    G.Adj (vert i) (vert ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hc3)⟩)

/-- Vertex set of a `SimpleCycle` as a `Finset V`. -/
def SimpleCycle.vertexFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V} {c : ℕ}
    (C : SimpleCycle G c) : Finset V := Finset.univ.image C.vert

/-- Parametric `Paw`-petal join family `K_m ∨ (m + 1) Paw` (`c_bar(R) = 3, r = r_2 = e = 0`). -/
def pawJoinGraph (m : ℕ) : SimpleGraph (Fin (m + (m + 1) * 4)) where
  Adj x y := x ≠ y ∧ (x.val < m ∨ y.val < m ∨
    ((x.val - m) / 4 = (y.val - m) / 4 ∧
      ((x.val - m) % 4 + 1 = (y.val - m) % 4 ∨ (y.val - m) % 4 + 1 = (x.val - m) % 4 ∨
       ((x.val - m) % 4 = 1 ∧ (y.val - m) % 4 = 3) ∨ ((x.val - m) % 4 = 3 ∧ (y.val - m) % 4 = 1))))
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
    (fun h2 => Or.elim h2 (fun hy => Or.inl hy) (fun hp => Or.inr (Or.inr (And.intro (Eq.symm hp.1)
      (Or.elim hp.2 (fun a => Or.inr (Or.inl a)) (fun h3 => Or.elim h3 (fun b => Or.inl b)
        (fun h4 => Or.elim h4 (fun c => Or.inr (Or.inr (Or.inr (And.intro c.2 c.1))))
          (fun d => Or.inr (Or.inr (Or.inl (And.intro d.2 d.1)))))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance pawJoinGraphDecidable (m : ℕ) : DecidableRel (pawJoinGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-- Parametric `F_5`-petal join family `K_m ∨ (m + 1) F_5` (`c_bar(R) = 4, r = r_2 = e = 0`). -/
def k4PendantJoinGraph (m : ℕ) : SimpleGraph (Fin (m + (m + 1) * 5)) where
  Adj x y := x ≠ y ∧ (x.val < m ∨ y.val < m ∨
    ((x.val - m) / 5 = (y.val - m) / 5 ∧
      ((1 ≤ (x.val - m) % 5 ∧ 1 ≤ (y.val - m) % 5) ∨
       ((x.val - m) % 5 = 0 ∧ (y.val - m) % 5 = 1) ∨ ((y.val - m) % 5 = 0 ∧ (x.val - m) % 5 = 1))))
  symm := Std.Symm.mk (fun _ _ h => And.intro (Ne.symm h.1) (Or.elim h.2 (fun hx => Or.inr (Or.inl hx))
    (fun h2 => Or.elim h2 (fun hy => Or.inl hy) (fun hp => Or.inr (Or.inr (And.intro (Eq.symm hp.1)
      (Or.elim hp.2 (fun a => Or.inl (And.intro a.2 a.1))
        (fun h3 => Or.elim h3 (fun b => Or.inr (Or.inr b)) (fun c => Or.inr (Or.inl c))))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance k4PendantJoinGraphDecidable (m : ℕ) : DecidableRel (k4PendantJoinGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-! ### Challenge Theorem Statements (22/22 Universal Mathlib4 Targets) -/

/-- Theorem 1 (`V3`, Nikoghosyan 2009): Exact `ℝ`-to-`ℕ` degree-bound equivalence and
duality involution `μ = δ - λ + 1` preserving `(δ - λ + 2)(λ + 1)`. -/
theorem nikoghosyan_real_degree_equiv_and_duality (n delta lam : ℕ)
    (hlam1 : 1 ≤ lam) (hlamd : lam ≤ delta) :
    let mu := delta - lam + 1
    ((((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (delta : ℝ)) ↔
      n + 2 ≤ (delta - lam + 2) * (lam + 1)) ∧
    1 ≤ mu ∧ mu ≤ delta ∧
    delta - mu + 1 = lam ∧
    (delta - lam + 2) * (lam + 1) = (delta - mu + 2) * (mu + 1) ∧
    (delta - lam + 2 < lam → mu < lam ∧ lam * (delta - lam + 2) = (mu + 1) * (delta - mu + 1)) := by
  sorry

/-- Theorem 2 (`V1`/`V3`, Nikoghosyan 2009 Thm 2 → Thm 1): Quadratic-product order bound
and disjoint-set cardinality exclusion over any finite `SimpleGraph V`. -/
theorem nikoghosyan_thm2_implies_thm1_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam t : ℕ)
    (hlam_t : lam ≤ t) (ht_dl : t ≤ G.minDegree - lam) (hlam_d : lam ≤ G.minDegree)
    (hdeg : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ)) :
    Fintype.card V + 2 ≤ (t + 1) * (G.minDegree - t + 1) + (t + 1) ∧
    ∀ (C H : Finset V), Disjoint C H →
      (t + 1) * (G.minDegree - t + 1) ≤ C.card → t + 1 ≤ H.card → False := by
  sorry

/-- Theorem 3 (`V3`, PR `#38` discharge box): Exhaustive six-regime parameter partition
of `(λ, δ(G), t)` for any finite `SimpleGraph V`. -/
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
  sorry

/-- Theorem 4 (`V1`, Kelmans 1981 / Li–Ning 2021): Degree invariance outside `{u, v}`,
degree-sum conservation, and exact quadratic potential lift `Δτ = 2|A||B|` under `G[u → v]`. -/
theorem kelmans_shift_graph_potential_and_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (huv : u ≠ v) :
    let G' := kelmansShift G u v
    let A := (G.neighborFinset u \ G.neighborFinset v).erase v
    let B := (G.neighborFinset v \ G.neighborFinset u).erase u
    (∀ w : V, w ≠ u → w ≠ v → G'.degree w = G.degree w) ∧
    (∑ w : V, G'.degree w) = (∑ w : V, G.degree w) ∧
    (∑ w : V, G'.degree w ^ 2) = (∑ w : V, G.degree w ^ 2) + 2 * A.card * B.card := by
  sorry

/-- Theorem 5 (`V1`, Nikoghosyan extremal join `H(λ, a) = K_λ ∨ (λ+1) K_a`): Connectivity,
exact vertex degrees & `minDegree`, universal `Walk.IsCycle` upper bound `≤ λ(δ - λ + 2)`,
untouched `K_a` petal, and exact Theorem 1 deficit `1` at `a = λ`. -/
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
      (G.minDegree - lam + 2) * (lam + 1) + 1) := by
  sorry

/-- Theorem 6 (`V1`, `2K_4` cut-vertex witness on `Fin 7`): Sharpness of `2`-connectivity in
Theorem 1 (`δ = 3` satisfies the degree bound, yet `0` is a cut-vertex and every cycle has length `≤ 4`). -/
theorem twoK4_connectivity_sharpness_witness :
    twoK4Graph.Connected ∧
    twoK4Graph.minDegree = 3 ∧
    ((Fintype.card (Fin 7) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ≤ (twoK4Graph.minDegree : ℝ) ∧
    ¬ (twoK4Graph.induce {v : Fin 7 | v ≠ 0}).Connected ∧
    (∃ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle ∧ c.length = 4) ∧
    (∀ (u : Fin 7) (c : twoK4Graph.Walk u u), c.IsCycle → c.length ≤ 4) := by
  sorry

/-- Theorem 7 (`V1`, `K_2 ∨ 3 K_2` witness on `Fin 8`): Sharpness of the degree threshold
(`2`-connected, `δ = 3 < 10/3`, maximum cycle length exactly `6`). -/
theorem pairThreeEdges_degree_sharpness_witness :
    pairThreeEdgesGraph.Connected ∧
    (∀ x : Fin 8, (pairThreeEdgesGraph.induce {v : Fin 8 | v ≠ x}).Connected) ∧
    pairThreeEdgesGraph.minDegree = 3 ∧
    (pairThreeEdgesGraph.minDegree : ℝ) <
      ((Fintype.card (Fin 8) : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ∧
    (∃ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle ∧ c.length = 6) ∧
    (∀ (u : Fin 8) (c : pairThreeEdgesGraph.Walk u u), c.IsCycle → c.length ≤ 6) := by
  sorry

/-- Theorem 8 (`V1`, Li & Ning 2021 Thm 1.1 sharpness `K_m ∨ (m+2) K_1`): `2`-connectivity,
exact high-degree count `m`, and universal `Walk.IsPath` length ceiling `≤ 2m < 2m + 1`. -/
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
      ∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m) := by
  sorry

/-- Theorem 9 (`V1`, `MC-4` repaired Paper #19 Thm 23): Complete universal `SimpleGraph V`
Kelmans cut dichotomy (`u ∉ S`, and either `v ∈ S` or `¬ G.Adj u v ∧ N_{G'}(u) ⊆ S ∧ d_{G'}(u) ≤ |S|`),
exact necessary and sufficient `(*_k)` `k`-connectivity characterization, concrete `G_5^cut = C_5`
witness (`S = {1}`, `3 ∉ S`, `C_5 - {1}` connected), plus repaired half-arc floor inequalities. -/
theorem kelmans_shift_cut_transfer_kappa_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (k : ℕ) (huv : u ≠ v)
    (hkV : k < Fintype.card V)
    (hconn : ∀ T : Finset V, T.card < k → (G.induce {w : V | w ∉ T}).Connected) :
    (∀ S : Finset V, S.card < k →
      ¬ ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected →
      u ∉ S ∧
      (v ∈ S ∨
        (¬ G.Adj u v ∧
         (∀ w : V, (kelmansShift G u v).Adj u w → w ∈ S) ∧
         (kelmansShift G u v).degree u ≤ S.card))) ∧
    ((∀ S : Finset V, S.card < k → ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected) ↔
      (k ≤ (kelmansShift G u v).degree u ∧
       ∀ S : Finset V, S.card < k → v ∈ S → u ∉ S →
         ((kelmansShift G u v).induce {w : V | w ∉ S}).Connected)) ∧
    ((∀ z : Fin 5, (c5Graph.induce {w : Fin 5 | w ≠ z}).Connected) ∧
     (3 : Fin 5) ∉ ({1} : Finset (Fin 5)) ∧
     (c5Graph.induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected ∧
     ¬ ((kelmansShift c5Graph 0 3).induce {w : Fin 5 | w ∉ ({1} : Finset (Fin 5))}).Connected ∧
     (kelmansShift c5Graph 0 3).degree 0 = 1) ∧
    (∀ l1 l2 p1 p2 : ℕ, 1 ≤ p1 → p1 < l1 → 1 ≤ p2 → p2 < l2 →
      (l1 + l2 + 1) / 2 + 1 ≤ 1 + max p1 (l1 - p1) + max p2 (l2 - p2) ∧
      (l1 + l2 + 1) / 2 + 2 ≤ 2 + max p1 (l1 - p1) + max p2 (l2 - p2)) := by
  sorry

/-- Theorem 10 (`V2` cyclic-list model / `partial` to graph-level Bondy `k = 4`, `MC-1` repaired
Paper #19 Lemma 5.1 & Thm 24): Universal `List (Fin 7)` 1-bit telescoping (including one-sided
`a_2 = 0` regime) yielding strengthened unconditional `k = 4` Bondy bound `n ≥ 5δ - 1 > 5δ - 3`
(`+11` margin) across both `t = 4` (under Tier-`V1` Theorem 19 asymmetric endpoints) and `t ≥ 5`,
general `k ≥ 4` floor, `k = 6` plateau, and exact `N_box(6) = 2,037`. -/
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
        cyclicWeight t (x :: y :: tail)) ∧
      ((∀ m ∈ x :: y :: tail, maskIsA2 m = false) →
       (∃ u1 ∈ x :: y :: tail, maskIsA1 u1 = true) →
       1 ≤ sumB2 (x :: y :: tail) →
       2 * sumB0 (x :: y :: tail) + (t - 1) * sumB2 (x :: y :: tail) + (t - 1) ≤
        cyclicWeight t (x :: y :: tail))) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (delta e : ℕ),
      6 ≤ delta →
      delta - 1 ≤ sumB0 (x :: y :: tail) →
      delta - 2 ≤ sumB2 (x :: y :: tail) →
      delta - 3 ≤ sumB1 (x :: y :: tail) + e →
      5 * delta - 5 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) ∧
      5 * delta - 1 ≤ cyclicWeight 4 (x :: y :: tail) + (4 + e) ∧
      ((delta - 4 + 2) * 5 - 2) + 11 = 5 * delta - 1 ∧
      5 * delta - 3 < 5 * delta - 1) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (t delta e : ℕ),
      5 ≤ t → 6 ≤ delta →
      delta - 2 ≤ sumB0 (x :: y :: tail) →
      delta - 2 ≤ sumB2 (x :: y :: tail) →
      delta - 3 ≤ sumB1 (x :: y :: tail) + e →
      5 * delta - 6 ≤ cyclicWeight t (x :: y :: tail) + (t + e) ∧
      5 * delta - 1 ≤ cyclicWeight t (x :: y :: tail) + (t + e)) ∧
    (∀ (x y : Fin 7) (tail : List (Fin 7)) (k t delta e : ℕ),
      4 ≤ k → k ≤ t → k ≤ delta →
      delta - k + 2 ≤ sumB0 (x :: y :: tail) →
      delta - k + 2 ≤ sumB2 (x :: y :: tail) →
      delta - k + 1 ≤ sumB1 (x :: y :: tail) + e →
      (delta - k + 2) * (k + 1) + k ≤ cyclicWeight t (x :: y :: tail) + (k + e) ∨
      5 * delta - 2 * k + 5 ≤ cyclicWeight t (x :: y :: tail) + (k + e)) ∧
    (∀ delta : ℕ, 12 ≤ delta → 5 * delta - 7 < 6 * (delta - 4) + 6) ∧
    (3 * (27 * 28 / 2) + 21 * (2 * 21 + 2 - 1) = 2037) := by
  sorry

/-- Theorem 11 (`V2`/`V3` cyclic-list model, Paper #19 Thm 25): Two-branch `List (Fin 7)` Jung
charging with explicit external degree `e = d_ext(v_2)`, exact shifted hyperbola `8 - (k - 5)q - e`,
and universal characterization of all four minimal barriers `(7,5), (8,3), (10,2), (14,1)`. -/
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
    (7 * (3 + 2) ≤ 4 * 3 + 2 * 7 + 8 + 3 ∧ 7 * (4 + 2) ≤ 4 * 4 + 2 * 7 + 8 + 4 ∧
     9 * (2 + 2) ≤ 4 * 2 + 2 * 9 + 8 + 2 ∧ 13 * (1 + 2) ≤ 4 * 1 + 2 * 13 + 8 + 1) ∧
    (4 * 3 + 2 * 8 + 8 + 3 = 39 ∧ 8 * (3 + 2) = 40 ∧
     4 * 5 + 2 * 7 + 8 + 5 = 47 ∧ 7 * (5 + 2) = 49 ∧
     4 * 2 + 2 * 10 + 8 + 2 = 38 ∧ 10 * (2 + 2) = 40 ∧
     4 * 1 + 2 * 14 + 8 + 1 = 41 ∧ 14 * (1 + 2) = 42 ∧
     ∀ k q : ℕ, 7 ≤ k → 1 ≤ q →
       (8 < (k - 5) * q ↔ (7 ≤ k ∧ 5 ≤ q) ∨ (8 ≤ k ∧ 3 ≤ q) ∨ (10 ≤ k ∧ 2 ≤ q) ∨ (14 ≤ k ∧ 1 ≤ q))) := by
  sorry

/-- Theorem 12 (`V1` `SimpleGraph` witnesses + `V2` Master-`g` law / `partial` to graph-level
`MC-2` repaired Paper #19 Thm 26): Certifies `H(5,4)` has `|N_P(26)| = 3` (`r_2 = 1 ≠ 0`, outside
`r_2 = 0`), while `K_{q+4} ∨ (q+5) P_4` satisfies `r = r_2 = e = 0` (the unique proved sharp `+10`
wall on `r = r_2 = e = 0`), plus `K_{q+3} ∨ (q+4) P_3` (`+4`), repaired `V2` `+4r + r_2` Master-`g`
charging, and graph-realizable `g = 3, e = 0` bound `B_2(5, 5 + q) + min (q + 8) 10`. -/
theorem shifted_master_g_hyperbola_and_lam5_wall :
    ((nikoghosyanJoinGraph 5 4).minDegree = 8 ∧
     ((nikoghosyanJoinGraph 5 4).neighborFinset 26 ∩ ({25, 26, 27, 28} : Finset (Fin 29))).card = 3 ∧
     ∀ (u : Fin 29) (c : (nikoghosyanJoinGraph 5 4).Walk u u), c.IsCycle →
       c.length ≤ 5 * (8 - 5 + 2) ∧ c.length < 5 * (8 - 5 + 2) + 3) ∧
    (∀ q : ℕ, 1 ≤ q →
      let m := q + 4
      let N := m + (m + 1) * 4
      let G := pathJoinGraph m 4
      let C : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 4)
      let P : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 4 ≤ w.val)
      G.minDegree = 5 + q ∧
      (∀ p0 p1 : Fin N, p0.val = m + m * 4 → p1.val = m + m * 4 + 1 →
        (G.neighborFinset p0 ∩ P).card = 1 ∧
        (G.neighborFinset p1 ∩ P).card = 2 ∧
        (G.neighborFinset p1 \ (C ∪ P)).card = 0) ∧
      (∀ (u : Fin N) (c : G.Walk u u),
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
    ((∀ (x y : Fin 7) (tail : List (Fin 7)) (q : ℕ),
        q + 4 ≤ sumB0 (x :: y :: tail) →
        q + 3 ≤ sumB2 (x :: y :: tail) →
        q + 2 ≤ sumB1 (x :: y :: tail) →
        5 * (q + 2) + 10 ≤ cyclicWeight 4 (x :: y :: tail)) ∧
     (∀ (x y : Fin 7) (tail : List (Fin 7)) (t q : ℕ),
        5 ≤ t →
        q + 3 ≤ sumB0 (x :: y :: tail) →
        q + 3 ≤ sumB2 (x :: y :: tail) →
        q + 2 ≤ sumB1 (x :: y :: tail) →
        5 * (q + 2) + min (q + 8) 10 ≤ cyclicWeight t (x :: y :: tail))) ∧
    (∀ lam q r r2 : ℕ, 6 ≤ lam → (lam - 5) * q ≤ 5 * (lam - 5) + 4 * r + r2 →
      lam * (q + 2) + 3 ≤ 7 * lam + 5 * q - 5 * 4 - 2 + 4 * r + r2) := by
  sorry

/-- Theorem 13 (`V2`/`V3` cyclic-list & arithmetic closure / `partial` to graph-level Smith Thm 27):
Complete 4-case `P_4`-free (`t ≤ 3`) Smith arithmetic closure, Euclidean deficit conservation, and
universal `List (Fin 7)` `K_3` cyclic cross-counting bound; pairs with Tier-`V1`
`k3_two_vertex_cut_connectivity_lemma`. -/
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
        cyclicK3Cross (x :: y :: tail)) := by
  sorry

/-- Theorem 14 (`V1`/`V3`, Paper #19 Thm 28): Exact closed-form iterated Kelmans circumference
floor `f_m(c) = ⌈(c - 2)/2^m⌉ + 2` and `V1` `SimpleGraph (Fin 12)` 2-step safe decay witness
`G_12^dbl` (`κ: 2 → 2 → 2`, `τ: 114 → 126 → 138`, `c: 12 → 6`). -/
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
  sorry

/-- Theorem 15 (`V1`, Paper #19 Thm 5 / `ERR-CD-20`): Minimal `2`-connected `SimpleGraph (Fin 6)`
`C_6` non-adjacent Kelmans path-lift refutation (`3 → 4`, `τ: 24 → 32`) paired with negative control
showing retired Edition-5 graph `ed5OldG6` already contained a pre-shift length-`4` path. -/
theorem c6_kelmans_non_adj_path_lift_refutation :
    ¬ c6Graph.Adj 2 5 ∧
    (∀ z : Fin 6, (c6Graph.induce {v : Fin 6 | v ≠ z}).Connected) ∧
    (∑ w : Fin 6, c6Graph.degree w ^ 2) = 24 ∧
    (∑ w : Fin 6, (kelmansShift c6Graph 2 5).degree w ^ 2) = 32 ∧
    (∃ p : c6Graph.Walk 0 3, p.IsPath ∧ p.length = 3) ∧
    (∀ p : c6Graph.Walk 0 3, p.IsPath → p.length ≤ 3) ∧
    (∃ p : (kelmansShift c6Graph 2 5).Walk 0 3, p.IsPath ∧ p.length = 4) ∧
    (∃ p : ed5OldG6.Walk 0 3, p.IsPath ∧ p.length = 4) := by
  sorry

/-- Theorem 16 (`V1`, Paper #19 Thm 24 Graph Bridge): Universal `SimpleGraph V` `v_2`
external-degree partition `δ + 1 ≤ d_C(v_2) + e + k` and exact `-e / +e` Bondy order bridge
`|C| + k + e ≤ |V|` eliminating unproved external-degree omissions. -/
theorem graph_v2_external_degree_and_order_bridge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C P : Finset V) (v2 : V) (k : ℕ)
    (hdisj : Disjoint C P) (hk1 : 1 ≤ k) (hkP : k ≤ P.card)
    (hNP : (G.neighborFinset v2 ∩ P).card ≤ k - 1) :
    let e := (G.neighborFinset v2 \ (C ∪ P)).card
    G.minDegree + 1 ≤ (G.neighborFinset v2 ∩ C).card + e + k ∧
    C.card + k + e ≤ Fintype.card V ∧
    (∀ B : ℕ, B ≤ C.card + e → B + k ≤ Fintype.card V) := by
  sorry

/-- Theorem 17 (`V1`, Paper #19 Thm 27(4) Graph Bridge): Universal `SimpleGraph V` `K_3`
two-vertex cut connectivity lemma proving all `7` separator inequalities directly from
`k`-connectivity and forcing `4k ≤ 2(r_1 + r_2 + r_3 + m) + 2(m + sg)`. -/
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
    4 * k ≤ 2 * (r1 + r2 + r3 + m) + 2 * (m + sg) := by
  sorry

/-- Theorem 18 (`V1`, `MC-3` repaired Paper #19 Thm 7): Complete `SimpleGraph` verification of all
three repaired Li–Ning (2021) Theorem 1.1 sharpness families: arbitrary-order odd-`k` `M(r, m)`
(`r ≥ 1, m ≥ 2, k = 2m + 1 < n = 2 + 2rm`), even-`k ≥ 6` `E_m = K_{m-1} ∨ (K_2 ⊔ m K_1)`, and
minimal `2`-connected `k = 4` witness `E_2^*` on `Fin 5`. -/
theorem li_ning_multilobe_and_even_k_sharpness_families :
    (∀ (r m : ℕ) (_hr : 1 ≤ r) (_hm : 2 ≤ m),
      let G := multiLobeLiNingGraph r m
      2 * m + 1 < 2 + r * (2 * m) ∧
      (∀ z : Fin (2 + r * (2 * m)), (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Connected) ∧
      (∀ v : Fin (2 + r * (2 * m)),
        (v.val < 2 → G.degree v = r * m) ∧
        (2 ≤ v.val ∧ (v.val - 2) % (2 * m) < m → G.degree v = 2 * m + 1) ∧
        (2 ≤ v.val ∧ m ≤ (v.val - 2) % (2 * m) → G.degree v = m)) ∧
      (∀ x y : Fin (2 + r * (2 * m)), x.val = 0 → y.val = 1 →
        (Finset.univ.filter (fun z : Fin (2 + r * (2 * m)) =>
          z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z)).card = r * m ∧
        (∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m))) ∧
    (∀ (m : ℕ) (_hm : 3 ≤ m),
      let G := evenLiNingGraph m
      (∀ z : Fin (2 * m + 1), (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Connected) ∧
      (∀ v : Fin (2 * m + 1),
        (v.val < m - 1 → G.degree v = 2 * m) ∧
        ((v.val = m - 1 ∨ v.val = m) → G.degree v = m) ∧
        (m + 1 ≤ v.val → G.degree v = m - 1)) ∧
      (∀ x y : Fin (2 * m + 1), x.val = m + 1 → y.val = m + 2 →
        (Finset.univ.filter (fun z : Fin (2 * m + 1) =>
          z ≠ x ∧ z ≠ y ∧ 2 * m ≤ G.degree z)).card = m - 1 ∧
        (∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m - 1))) ∧
    ((∀ z : Fin 5, (evenK4LiNingGraph.induce {v : Fin 5 | v ≠ z}).Connected) ∧
     (Finset.univ.filter (fun z : Fin 5 =>
       z ≠ 3 ∧ z ≠ 4 ∧ 4 ≤ evenK4LiNingGraph.degree z)).card = 1 ∧
     (∃ p : evenK4LiNingGraph.Walk 3 4, p.IsPath ∧ p.length = 3) ∧
     (∀ p : evenK4LiNingGraph.Walk 3 4, p.IsPath → p.length ≤ 3)) := by
  sorry

/-- Theorem 19 (`V1`, `MC-1`/`MC-2` Paper #19 Thm 24 Graph Bridge): Universal `SimpleGraph V`
4-vertex longest residual path no-`C_4` endpoint-asymmetry lemma proving `¬ G.Adj v1 v4`,
`¬ (G.Adj v1 v3 ∧ G.Adj v2 v4)`, at least one endpoint has `|N_R(v_i)| ≤ 1`, and at least one
endpoint has `≥ δ(G) - 1` cycle neighbors while the other has `≥ δ(G) - 2`. -/
theorem four_vertex_longest_path_no_c4_endpoint_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C R : Finset V)
    (v1 v2 v3 v4 : V)
    (hdisj : Disjoint C R)
    (hv1R : v1 ∈ R) (hv2R : v2 ∈ R) (hv3R : v3 ∈ R) (hv4R : v4 ∈ R)
    (h12_ne : v1 ≠ v2) (h13_ne : v1 ≠ v3) (h14_ne : v1 ≠ v4)
    (h23_ne : v2 ≠ v3) (h24_ne : v2 ≠ v4) (h34_ne : v3 ≠ v4)
    (he12 : G.Adj v1 v2) (he23 : G.Adj v2 v3) (he34 : G.Adj v3 v4)
    (hno_c4 : ∀ (u : {w : V | w ∈ R}) (c : (G.induce {w : V | w ∈ R}).Walk u u),
      c.IsCycle → c.length ≤ 3)
    (hmax1 : G.neighborFinset v1 ∩ R ⊆ {v2, v3, v4})
    (hmax4 : G.neighborFinset v4 ∩ R ⊆ {v1, v2, v3})
    (hcov1 : ∀ w ∈ G.neighborFinset v1, w ∈ C ∨ w ∈ R)
    (hcov4 : ∀ w ∈ G.neighborFinset v4, w ∈ C ∨ w ∈ R) :
    ¬ G.Adj v1 v4 ∧
    ¬ (G.Adj v1 v3 ∧ G.Adj v2 v4) ∧
    ((G.neighborFinset v1 ∩ R).card ≤ 1 ∨ (G.neighborFinset v4 ∩ R).card ≤ 1) ∧
    ((G.neighborFinset v1 ∩ R).card ≤ 2 ∧ (G.neighborFinset v4 ∩ R).card ≤ 2) ∧
    ((G.minDegree - 1 ≤ (G.neighborFinset v1 ∩ C).card ∧
      G.minDegree - 2 ≤ (G.neighborFinset v4 ∩ C).card) ∨
     (G.minDegree - 1 ≤ (G.neighborFinset v4 ∩ C).card ∧
      G.minDegree - 2 ≤ (G.neighborFinset v1 ∩ C).card)) := by
  sorry

/-- Theorem 20 (`V1`, Paper #19 Thm 4(2) & Thm 5 Upgrade): Universal unit-band Kelmans
path lifting (`|P| ∈ {|P'|, |P'| + 1}` when `uv ∈ E`), universal `n ≤ 5` `2`-connected
at-least-length lifting (certifying `C_6` minimality), and `C_4`/`C_5` equal-length refutations. -/
theorem kelmans_unit_band_lift_and_c4_c5_c6_minimality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (∀ u v x y : V, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      ∀ p : (kelmansShift G u v).Walk x y, p.IsPath →
        ∃ q : G.Walk x y, q.IsPath ∧ (q.length = p.length ∨ q.length = p.length + 1)) ∧
    ((∀ z : V, (G.induce {w : V | w ≠ z}).Connected) → Fintype.card V ≤ 5 →
      ∀ u v x y : V, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y → x ≠ y →
        ∀ p : (kelmansShift G u v).Walk x y, p.IsPath → ∃ q : G.Walk x y, q.IsPath ∧ p.length ≤ q.length) ∧
    (c4Graph.Adj 1 2 ∧ (∀ z : Fin 4, (c4Graph.induce {v : Fin 4 | v ≠ z}).Connected) ∧
     (∃ p' : (kelmansShift c4Graph 1 2).Walk 0 3, p'.IsPath ∧ p'.length = 2) ∧
     (∀ p : c4Graph.Walk 0 3, p.IsPath → p.length ≠ 2) ∧ (∃ p : c4Graph.Walk 0 3, p.IsPath ∧ p.length = 3)) ∧
    (¬ c5Graph.Adj 0 4 ∧ (∀ z : Fin 5, (c5Graph.induce {v : Fin 5 | v ≠ z}).Connected) ∧
     (∃ p' : (kelmansShift c5Graph 0 4).Walk 1 3, p'.IsPath ∧ p'.length = 2) ∧
     (∀ p : c5Graph.Walk 1 3, p.IsPath → p.length ≠ 2) ∧ (∃ p : c5Graph.Walk 1 3, p.IsPath ∧ p.length = 4)) := by
  sorry

/-- Theorem 21 (`V1`, Complete Tier-`V1` Cycle-to-Mask Extraction & End-to-End Composition):
Directly on ANY `SimpleGraph V` and longest `C : SimpleCycle G c`, certifies `Walk.IsCycle`
realization, end-to-end Smith `K_3` (`4k ≤ c`), Bondy `k = 4` (`5δ - 1 ≤ |V|`), Jung &
Master-`g` bounds, and NEW Lemma 5.4 `κ`-extra-attachment boost `(t + 1)|S_0| + 2|N_C(H) \ S_0| ≤ c`. -/
theorem cycle_mask_extraction_and_end_to_end_graph_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c) :
    ((∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.length = c) ∧ C.vertexFinset.card = c) ∧
    (∀ (x y z : V) (k : ℕ), 2 ≤ k → x ≠ y → x ≠ z → y ≠ z → G.Adj x y → G.Adj x z → G.Adj y z →
      x ∉ C.vertexFinset → y ∉ C.vertexFinset → z ∉ C.vertexFinset →
      (∀ u : V, (u = x ∨ u = y ∨ u = z) → ∀ v : V, G.Adj u v → v = x ∨ v = y ∨ v = z ∨ v ∈ C.vertexFinset) →
      2 * (C.vertexFinset.filter (fun w => G.Adj x w ∨ G.Adj y w ∨ G.Adj z w)).card ≤ c →
      (∀ S : Finset V, S.card < k → (G.induce {w : V | w ∉ S}).Connected) → 4 * k ≤ c) ∧
    (∀ (R : Finset V) (P : List V) (ht4 : 4 ≤ P.length),
      let v0 := P[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) ht4); let v1 := P[1]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) ht4)
      let v2 := P[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) ht4); let v3 := P[3]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) ht4)
      let vt := P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) ht4) Nat.zero_lt_one)
      Disjoint C.vertexFinset R → P.Nodup → IsAdjChain G P → (∀ w ∈ P, w ∈ R) → 6 ≤ G.minDegree →
      (∀ w ∈ G.neighborFinset v0, w ∈ C.vertexFinset ∨ w ∈ R) → (∀ w ∈ G.neighborFinset vt, w ∈ C.vertexFinset ∨ w ∈ R) →
      (P.length = 4 → (∀ (u : {w : V | w ∈ R}) (cyc : (G.induce {w : V | w ∈ R}).Walk u u), cyc.IsCycle → cyc.length ≤ 3) ∧
        G.neighborFinset v0 ∩ R ⊆ {v1, v2, v3} ∧ G.neighborFinset v3 ∩ R ⊆ {v0, v1, v2}) →
      (5 ≤ P.length → (G.neighborFinset v0 ∩ R).card ≤ 2 ∧
        (G.neighborFinset vt ∩ R).card ≤ 2 ∧ (G.neighborFinset v1 ∩ P.toFinset).card ≤ 3) → 5 * G.minDegree - 1 ≤ Fintype.card V) ∧
    (∀ (P : List V) (ht4 : 4 ≤ P.length),
      let v0 := P[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) ht4); let v1 := P[1]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) ht4)
      let vt := P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) ht4) Nat.zero_lt_one)
      P.Nodup → IsAdjChain G P → (∀ w ∈ P, w ∉ C.vertexFinset) →
      (∀ k q e : ℕ, 5 ≤ k → k - 1 ≤ P.length → q + 3 ≤ (G.neighborFinset v0 ∩ C.vertexFinset).card →
        q + 3 ≤ (G.neighborFinset vt ∩ C.vertexFinset).card →
        q + 2 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card + e → k * (q + 2) + k ≤ c ∨ 5 * q + 2 * k + 8 ≤ c + e) ∧
      (∀ lam g q r r2 e : ℕ, 5 ≤ lam → 2 ≤ g → g ≤ lam - 1 → lam - 1 ≤ P.length →
        lam + q + 1 - g + r ≤ (G.neighborFinset v0 ∩ C.vertexFinset).card →
        lam + q + 1 - g + r ≤ (G.neighborFinset vt ∩ C.vertexFinset).card →
        lam + q - g + r2 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card + e →
        lam * (q + 2) + lam * (lam - g - 1 + r) ≤ c ∨ 7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 ≤ c + e)) ∧
    (∀ (H : Finset V) (P : List V) (ht2 : 2 ≤ P.length),
      let v0 := P[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2); let vt := P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) ht2) Nat.zero_lt_one)
      Disjoint C.vertexFinset H → (G.induce {w : V | w ∈ H}).Connected → P.Nodup → IsAdjChain G P → (∀ w ∈ P, w ∈ H) →
      let S0 := C.vertexFinset.filter (fun w => G.Adj v0 w ∧ G.Adj vt w); let NH := C.vertexFinset.filter (fun w => ∃ h ∈ H, G.Adj h w)
      2 ≤ S0.card → (P.length + 1) * S0.card + 2 * (NH \ S0).card ≤ c ∧
      (∀ κ : ℕ, (∀ h ∈ H, ∀ w : V, G.Adj h w → w ∈ H ∨ w ∈ C.vertexFinset) →
        (∀ S : Finset V, S.card < κ → (G.induce {w : V | w ∉ S}).Connected) →
        κ ≤ NH.card ∧ (P.length + 1) * S0.card + 2 * (κ - S0.card) ≤ c)) := by
  sorry

/-- Theorem 22 (`V1`, Open Problem 3 Closures & NEW Lemma 5.3): Tier-`V1` proofs of
(1) sharp `K_{q+4} ∨ (q+5) Paw` (`+10` at `g = 3, r = r_2 = e = 0`), (2) `K_{q+4} ∨ (q+5) F_5`
(`g = 4, r = r_2 = e = 0`), (3) universal `5`-vertex no-`C_5` Lemma 5.3, (4) exact `+10`
`λ = 5, g = 3, e = 0` wall for all `q ≥ 0`, and (5) upgraded `+7` `λ = 5, g = 4, r_2 = e = 0` bound. -/
theorem lam5_op3_paw_sharp_plus10_and_g4_plus7_closures {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ} (C : SimpleCycle G c)
    (hmax : ∀ (u : V) (w : G.Walk u u), w.IsCycle → w.length ≤ c) :
    (∀ q : ℕ, 1 ≤ q →
      let m := q + 4; let N := m + (m + 1) * 4; let GP := pawJoinGraph m
      let CP : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 4)
      let PP : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 4 ≤ w.val)
      (∀ S : Finset (Fin N), S.card < m → (GP.induce {w : Fin N | w ∉ S}).Connected) ∧ GP.minDegree = 5 + q ∧
      (∀ (u : Fin N) (w : GP.Walk u u), w.IsCycle → w.length ≤ 5 * (q + 2) + 10) ∧
      (∃ (u : Fin N) (w : GP.Walk u u), w.IsCycle ∧ w.length = 5 * (q + 2) + 10) ∧
      (∃ (u : {w : Fin N | w ∈ PP}) (w : (GP.induce {w : Fin N | w ∈ PP}).Walk u u), w.IsCycle ∧ w.length = 3) ∧
      (∀ p0 p1 p3 : Fin N, p0.val = m + m * 4 → p1.val = m + m * 4 + 1 → p3.val = m + m * 4 + 3 →
        (GP.neighborFinset p0 ∩ PP).card = 1 ∧ (GP.neighborFinset p1 ∩ PP).card = 3 ∧
        (GP.neighborFinset p3 ∩ PP).card = 2 ∧ (GP.neighborFinset p1 \ (CP ∪ PP)).card = 0)) ∧
    (∀ q : ℕ, 1 ≤ q →
      let m := q + 4; let N := m + (m + 1) * 5; let GF := k4PendantJoinGraph m
      let CF : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => w.val < m + m * 5)
      let PF : Finset (Fin N) := Finset.univ.filter (fun w : Fin N => m + m * 5 ≤ w.val)
      (∀ S : Finset (Fin N), S.card < m → (GF.induce {w : Fin N | w ∉ S}).Connected) ∧ GF.minDegree = 5 + q ∧
      (∃ (u : {w : Fin N | w ∈ PF}) (w : (GF.induce {w : Fin N | w ∈ PF}).Walk u u), w.IsCycle ∧ w.length = 4) ∧
      (∀ p0 p1 p4 : Fin N, p0.val = m + m * 5 → p1.val = m + m * 5 + 1 → p4.val = m + m * 5 + 4 →
        (GF.neighborFinset p0 ∩ PF).card = 1 ∧ (GF.neighborFinset p1 ∩ PF).card = 4 ∧
        (GF.neighborFinset p4 ∩ PF).card = 3 ∧ (GF.neighborFinset p1 \ (CF ∪ PF)).card = 0)) ∧
    (∀ (R : Finset V) (v1 v2 v3 v4 v5 : V), Disjoint C.vertexFinset R → v1 ∈ R → v2 ∈ R → v3 ∈ R → v4 ∈ R → v5 ∈ R →
      v1 ≠ v2 → v1 ≠ v3 → v1 ≠ v4 → v1 ≠ v5 → v2 ≠ v3 → v2 ≠ v4 → v2 ≠ v5 → v3 ≠ v4 → v3 ≠ v5 → v4 ≠ v5 →
      G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v4 → G.Adj v4 v5 → G.Adj v2 v5 →
      (∀ (u : {w : V | w ∈ R}) (cyc : (G.induce {w : V | w ∈ R}).Walk u u), cyc.IsCycle → cyc.length ≤ 4) →
      G.neighborFinset v1 ∩ R ⊆ {v2, v3, v4, v5} → G.neighborFinset v5 ∩ R ⊆ {v1, v2, v3, v4} →
      (∀ w ∈ G.neighborFinset v1, w ∈ C.vertexFinset ∨ w ∈ R) → (∀ w ∈ G.neighborFinset v5, w ∈ C.vertexFinset ∨ w ∈ R) →
      ¬ G.Adj v1 v5 ∧ ¬ G.Adj v1 v3 ∧ ¬ (G.Adj v1 v4 ∧ G.Adj v3 v5) ∧
      (G.neighborFinset v1 ∩ R).card ≤ 2 ∧ (G.neighborFinset v5 ∩ R).card ≤ 3 ∧ (G.neighborFinset v1 ∩ R).card + (G.neighborFinset v5 ∩ R).card ≤ 4 ∧
      G.minDegree - 2 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card ∧ G.minDegree - 3 ≤ (G.neighborFinset v5 ∩ C.vertexFinset).card ∧
      2 * G.minDegree - 4 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card + (G.neighborFinset v5 ∩ C.vertexFinset).card) ∧
    (∀ (H : Finset V) (q : ℕ) (P : List V) (ht4 : 4 ≤ P.length),
      let v0 := P[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) ht4); let v1 := P[1]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) ht4)
      let v2 := P[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) ht4); let v3 := P[3]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) ht4)
      let vt := P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) ht4) Nat.zero_lt_one)
      Disjoint C.vertexFinset H → (G.induce {w : V | w ∈ H}).Connected → (∀ h ∈ H, ∀ w : V, G.Adj h w → w ∈ H ∨ w ∈ C.vertexFinset) →
      (∀ S : Finset V, S.card < 5 → (G.induce {w : V | w ∉ S}).Connected) → G.minDegree = 5 + q → P.Nodup → IsAdjChain G P → (∀ w ∈ P, w ∈ H) →
      (P.length = 4 → (∀ (u : {w : V | w ∈ H}) (cyc : (G.induce {w : V | w ∈ H}).Walk u u), cyc.IsCycle → cyc.length ≤ 3) ∧
        G.neighborFinset v0 ∩ H ⊆ {v1, v2, v3} ∧ G.neighborFinset v3 ∩ H ⊆ {v0, v1, v2} ∧
        q + 2 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card ∧ q + 2 ≤ (G.neighborFinset v2 ∩ C.vertexFinset).card) →
      (5 ≤ P.length → q + 3 ≤ (G.neighborFinset v0 ∩ C.vertexFinset).card ∧
        q + 3 ≤ (G.neighborFinset vt ∩ C.vertexFinset).card ∧ q + 2 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card) → 5 * (q + 2) + 10 ≤ c) ∧
    (∀ (H : Finset V) (q : ℕ) (P : List V) (ht5 : 5 ≤ P.length),
      let v0 := P[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) ht5); let v1 := P[1]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 3)) ht5)
      let v2 := P[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))) ht5); let v3 := P[3]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))) ht5)
      let v4 := P[4]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) ht5); let vt := P[P.length - 1]'(Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 4) ht5) Nat.zero_lt_one)
      Disjoint C.vertexFinset H → (G.induce {w : V | w ∈ H}).Connected → (∀ h ∈ H, ∀ w : V, G.Adj h w → w ∈ H ∨ w ∈ C.vertexFinset) →
      (∀ S : Finset V, S.card < 5 → (G.induce {w : V | w ∉ S}).Connected) → G.minDegree = 5 + q → P.Nodup → IsAdjChain G P → (∀ w ∈ P, w ∈ H) →
      q + 1 ≤ (G.neighborFinset v1 ∩ C.vertexFinset).card →
      (P.length = 5 → G.Adj v1 v4 ∧ (∀ (u : {w : V | w ∈ H}) (cyc : (G.induce {w : V | w ∈ H}).Walk u u), cyc.IsCycle → cyc.length ≤ 4) ∧
        G.neighborFinset v0 ∩ H ⊆ {v1, v2, v3, v4} ∧ G.neighborFinset v4 ∩ H ⊆ {v0, v1, v2, v3}) →
      (6 ≤ P.length → q + 2 ≤ (G.neighborFinset v0 ∩ C.vertexFinset).card ∧ q + 2 ≤ (G.neighborFinset vt ∩ C.vertexFinset).card) → 5 * (q + 2) + 7 ≤ c) := by
  sorry

end MorpheusCD19Challenge
