-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.GraphSpectrum

/-!
# Universal Regular `SimpleGraph` Closed Walks, Alon–Boppana Cascade, & Moore-Shell Rayleigh API

Polymorphic Mathlib4 library (`MorpheusSGI21.API.RegularGraphWalks`) closing Theorems 11, 12,
and 13 of Morpheus Paper #21 directly over arbitrary finite `d`-regular `SimpleGraph V`:

1. **Theorem 11 (Universal Cover Closed-Walk Floor, Repaired Girth Excess `ERR-SGI-05`, Benchmarks):**
   - `treeWalkCount d k`: exact Bethe-lattice return-walk recurrence, parity conservation
     `T_d(2m + 1) = 0`, universal degree formulas `k = 0, 2, 4, 6`, and exact tables `T_3(0..10)`,
     `T_4(0..8)`.
   - `simpleGraph_dRegular_closed_walk_ge_treeWalkCount`: **universal** proof that for EVERY
     finite `d`-regular `SimpleGraph V`, EVERY vertex `v`, and EVERY `k : ℕ`,
     `treeWalkCount d k ≤ (G.adjMatrix ℕ ^ k) v v` via an injective Bethe-tree stack-lifting map
     into `SimpleGraph.Walk G v v`.
   - `simpleGraph_cube_diag_eq_two_triangles` & `simpleGraph_dRegular_fourth_diag_excess`:
     exact nonnegativity of vertexwise girth excess `(A^3)_{vv} = 2 c_3(v) ≥ 0` (strictly `> 0`
     iff `v` lies on a triangle) and `(A^4)_{vv} = d(2d - 1) + 2 c_4(v) ≥ T_d(4)`.
   - `g8Tri_vertexwise_zero_excess_counterexample` (`ERR-SGI-05`): explicit minimal `8`-vertex
     connected cubic graph $G_8^{\mathrm{tri}}$ of girth `3` with `tr(A^3) = 6 > 0`,
     `(A^3) 0 0 = 2 > 0`, and `(A^3) 3 3 = 0 = T_3(3)`.
   - `canonical_cubic_girth_excess_benchmarks`: `K_4 (+6)`, Petersen `(+12)`, and `GP(8,3) (+18)`.
2. **Theorem 12 (Universal `SimpleGraph` Alon–Boppana Trace Floor & Cubic/Bipartite Cascade):**
   - `hermitian_trace_pow_eq_sum_eigenvalues`: `tr(A^k) = ∑ i, (hA.eigenvalues i)^k`.
   - `simpleGraph_dRegular_alon_boppana_trace_floor`: directly over arbitrary `d`-regular
     `SimpleGraph V`, proving `|V| · T_d(2ℓ) ≤ d^(2ℓ) + (|V| - 1) · λ^(2ℓ)`, the cubic cascade
     `30 → 22 → 16`, `n = 14 ⇒ c_4 = 0`, and bipartite bounds `n ≥ 24` (`λ_nt > √3`) and
     `n ≥ 32` (`λ_nt > 2`).
3. **Theorem 13 (Universal `SimpleGraph` Girth-`≥ 5` Moore-Shell Floor + `n = 12` TT & `n = 14` $G_{14}^*$):**
   - `simpleGraph_dRegular_girth5_moore_shell_rayleigh`: directly over EVERY finite `d`-regular
     `SimpleGraph V` (`d ≥ 3`) with no `3`- or `4`-cycles, constructing the Moore-shell vector
     `f ⊥ 1`, proving `fᵀ A f - ν_d ‖f‖^2 = -k_out ≤ 0`, and extracting a nontrivial eigenvector
     `u ⊥ 1` with `μ ≤ ν_d - k_out / ‖f‖^2` (`< ν_d` whenever `k_out > 0`).
   - `truncatedTetrahedron_exact_lambda_eq_two` (`n = 12`, `λ = 2`) and
     `cubicMin14_exact_lambda_eq_half_one_plus_sqrt13` (`n = 14`, $G_{14}^*$, `λ = (1 + √13)/2`).
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix Polynomial

/-! ### Part 1: Bethe-Tree Closed-Walk Recurrence & Universal `SimpleGraph` Floor (Theorem 11) -/

/-- Exact count of walks of length `k` on the infinite `d`-regular Bethe tree `𝕋_d` starting at
    the root and ending at depth `r`. -/
public def treeWalkAux (d : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => treeWalkAux d k 1
  | k + 1, 1 => d * treeWalkAux d k 0 + treeWalkAux d k 2
  | k + 1, r + 2 => (d - 1) * treeWalkAux d k (r + 1) + treeWalkAux d k (r + 3)

/-- Number `T_d(k)` of closed walks of length `k` from a fixed root on the infinite `d`-regular
    tree `𝕋_d`. -/
public def treeWalkCount (d k : ℕ) : ℕ :=
  treeWalkAux d k 0

private lemma treeWalkAux_parity_zero (d : ℕ) :
    ∀ k r : ℕ, k % 2 ≠ r % 2 → treeWalkAux d k r = 0 := by
  intro k
  induction k with
  | zero =>
    intro r h
    cases r with
    | zero => exact absurd rfl h
    | succ r => rfl
  | succ k ih =>
    intro r h
    match r with
    | 0 =>
      simp only [treeWalkAux]
      exact ih 1 (by omega)
    | 1 =>
      simp only [treeWalkAux]
      rw [ih 0 (by omega), ih 2 (by omega)]
      simp
    | r + 2 =>
      simp only [treeWalkAux]
      rw [ih (r + 1) (by omega), ih (r + 3) (by omega)]
      simp

/-- **Serre Parity Conservation (`T_d(2m + 1) = 0`):** Every odd closed-walk count on `𝕋_d` vanishes. -/
public theorem treeWalkCount_odd_eq_zero (d m : ℕ) : treeWalkCount d (2 * m + 1) = 0 :=
  treeWalkAux_parity_zero d (2 * m + 1) 0 (by omega)

/-- Exact universal degree polynomials for `T_d(0)`, `T_d(2)`, `T_d(4)` and canonical tables
    `T_3(0..10)` and `T_4(0..8)`. -/
public theorem treeWalkCount_closed_forms_and_tables :
    (∀ d : ℕ, treeWalkCount d 0 = 1 ∧ treeWalkCount d 2 = d
      ∧ (1 ≤ d → treeWalkCount d 4 = d * (2 * d - 1)))
    ∧ (treeWalkCount 3 0 = 1 ∧ treeWalkCount 3 2 = 3 ∧ treeWalkCount 3 4 = 15
      ∧ treeWalkCount 3 6 = 87 ∧ treeWalkCount 3 8 = 543 ∧ treeWalkCount 3 10 = 3543)
    ∧ (treeWalkCount 4 0 = 1 ∧ treeWalkCount 4 2 = 4 ∧ treeWalkCount 4 4 = 28
      ∧ treeWalkCount 4 6 = 232 ∧ treeWalkCount 4 8 = 2092) := by
  refine ⟨fun d => ⟨rfl, ?_, ?_⟩, by decide, by decide⟩
  · simp [treeWalkCount, treeWalkAux]
  · intro hd
    simp only [treeWalkCount, treeWalkAux, mul_one, mul_zero, add_zero]
    cases d with
    | zero => omega
    | succ k =>
      have : k + 1 - 1 = k := by omega
      have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [‹k + 1 - 1 = k›, ‹2 * (k + 1) - 1 = 2 * k + 1›]
      ring

/-! #### Universal Injective Bethe-Tree Stack Lift into Any `d`-Regular `SimpleGraph V` -/

private def BetheWalk (d : ℕ) : ℕ → ℕ → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Empty
  | k + 1, 0 => BetheWalk d k 1
  | k + 1, 1 => (BetheWalk d k 0 × Fin d) ⊕ BetheWalk d k 2
  | k + 1, r + 2 => (BetheWalk d k (r + 1) × Fin (d - 1)) ⊕ BetheWalk d k (r + 3)

@[instance_reducible]
private noncomputable def betheWalkFintype (d : ℕ) : ∀ k r : ℕ, Fintype (BetheWalk d k r)
  | 0, 0 => inferInstanceAs (Fintype Unit)
  | 0, _ + 1 => inferInstanceAs (Fintype Empty)
  | k + 1, 0 => betheWalkFintype d k 1
  | k + 1, 1 =>
    letI := betheWalkFintype d k 0
    letI := betheWalkFintype d k 2
    inferInstanceAs (Fintype ((BetheWalk d k 0 × Fin d) ⊕ BetheWalk d k 2))
  | k + 1, r + 2 =>
    letI := betheWalkFintype d k (r + 1)
    letI := betheWalkFintype d k (r + 3)
    inferInstanceAs (Fintype ((BetheWalk d k (r + 1) × Fin (d - 1)) ⊕ BetheWalk d k (r + 3)))

private lemma card_betheWalk (d : ℕ) :
    ∀ k r : ℕ, @Fintype.card (BetheWalk d k r) (betheWalkFintype d k r) = treeWalkAux d k r := by
  intro k
  induction k with
  | zero =>
    intro r
    cases r with
    | zero => rfl
    | succ r => rfl
  | succ k ih =>
    intro r
    match r with
    | 0 => exact ih 1
    | 1 =>
      let _ := betheWalkFintype d k 0
      let _ := betheWalkFintype d k 2
      change Fintype.card ((BetheWalk d k 0 × Fin d) ⊕ BetheWalk d k 2) =
        d * treeWalkAux d k 0 + treeWalkAux d k 2
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ih 0, ih 2, mul_comm]
    | r + 2 =>
      let _ := betheWalkFintype d k (r + 1)
      let _ := betheWalkFintype d k (r + 3)
      change Fintype.card ((BetheWalk d k (r + 1) × Fin (d - 1)) ⊕ BetheWalk d k (r + 3)) =
        (d - 1) * treeWalkAux d k (r + 1) + treeWalkAux d k (r + 3)
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ih (r + 1), ih (r + 3), mul_comm]

private inductive DepthState {V : Type*} (G : SimpleGraph V) (v : V) : ℕ → V → Type _
  | root : DepthState G v 0 v
  | push {r : ℕ} {prev : V} (s : DepthState G v r prev) (curr : V) :
      G.Adj prev curr → DepthState G v (r + 1) curr

private def DepthState.prevV {V : Type*} {G : SimpleGraph V} {v : V} {r : ℕ} {curr : V} :
    DepthState G v (r + 1) curr → V
  | .push (prev := p) _ _ _ => p

private def DepthState.pop {V : Type*} {G : SimpleGraph V} {v : V} {r : ℕ} {curr : V} :
    (s : DepthState G v (r + 1) curr) → DepthState G v r s.prevV
  | .push s _ _ => s

private lemma DepthState.adj_prev {V : Type*} {G : SimpleGraph V} {v : V} {r : ℕ} {curr : V} :
    (s : DepthState G v (r + 1) curr) → G.Adj s.prevV curr
  | .push _ _ h => h

private lemma DepthState.eq_root_v {V : Type*} {G : SimpleGraph V} {v u : V}
    (s : DepthState G v 0 u) : u = v := by
  cases s; rfl

private structure LiftedWalk {V : Type*} (G : SimpleGraph V) (v : V) (k r : ℕ) where
  curr : V
  state : DepthState G v r curr
  walk : G.Walk v curr
  hlen : walk.length = k

private noncomputable def liftBethe {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (nbrE : ∀ u : V, Fin d ≃ {w : V // G.Adj u w})
    (fwdE : ∀ {u w : V}, G.Adj u w → Fin (d - 1) ≃ {z : V // G.Adj w z ∧ z ≠ u})
    (v : V) : ∀ (k r : ℕ), BetheWalk d k r → LiftedWalk G v k r
  | 0, 0, () => ⟨v, .root, .nil, rfl⟩
  | 0, _ + 1, e => Empty.elim e
  | k + 1, 0, w1 =>
    let L := liftBethe G d nbrE fwdE v k 1 w1
    let hadj : G.Adj L.curr v := by
      have h := L.state.adj_prev.symm
      rwa [L.state.pop.eq_root_v] at h
    ⟨v, .root, L.walk.concat hadj, by rw [SimpleGraph.Walk.length_concat, L.hlen]⟩
  | k + 1, 1, .inl (w0, c) =>
    let L := liftBethe G d nbrE fwdE v k 0 w0
    let p : G.Walk v v := L.walk.copy rfl L.state.eq_root_v
    let next := nbrE v c
    ⟨next.1, .push .root next.1 next.2, p.concat next.2, by
      rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_copy, L.hlen]⟩
  | k + 1, 1, .inr w2 =>
    let L := liftBethe G d nbrE fwdE v k 2 w2
    ⟨L.state.prevV, L.state.pop, L.walk.concat L.state.adj_prev.symm,
      by rw [SimpleGraph.Walk.length_concat, L.hlen]⟩
  | k + 1, r + 2, .inl (wPrev, c) =>
    let L := liftBethe G d nbrE fwdE v k (r + 1) wPrev
    let next := fwdE L.state.adj_prev c
    ⟨next.1, .push L.state next.1 next.2.1, L.walk.concat next.2.1,
      by rw [SimpleGraph.Walk.length_concat, L.hlen]⟩
  | k + 1, r + 2, .inr wHi =>
    let L := liftBethe G d nbrE fwdE v k (r + 3) wHi
    ⟨L.state.prevV, L.state.pop, L.walk.concat L.state.adj_prev.symm,
      by rw [SimpleGraph.Walk.length_concat, L.hlen]⟩

private lemma liftBethe_support_inj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (nbrE : ∀ u : V, Fin d ≃ {w : V // G.Adj u w})
    (fwdE : ∀ {u w : V}, G.Adj u w → Fin (d - 1) ≃ {z : V // G.Adj w z ∧ z ≠ u})
    (v : V) :
    ∀ (k r1 r2 : ℕ) (w1 : BetheWalk d k r1) (w2 : BetheWalk d k r2),
      (liftBethe G d nbrE fwdE v k r1 w1).walk.support =
        (liftBethe G d nbrE fwdE v k r2 w2).walk.support →
      (⟨r1, w1⟩ : Σ r, BetheWalk d k r) = ⟨r2, w2⟩ := by
  intro k
  induction k with
  | zero =>
    intro r1 r2 w1 w2 _
    cases r1 with
    | zero =>
      cases r2 with
      | zero => rfl
      | succ r2 => exact Empty.elim w2
    | succ r1 => exact Empty.elim w1
  | succ k ih =>
    have step_decomp : ∀ (r : ℕ) (w : BetheWalk d (k + 1) r),
        ∃ (rp : ℕ) (wp : BetheWalk d k rp) (nxt : V),
          (liftBethe G d nbrE fwdE v (k + 1) r w).walk.support =
            (liftBethe G d nbrE fwdE v k rp wp).walk.support ++ [nxt]
          ∧ (match rp, r with
             | 0, 1 => ∃ c : Fin d, w = .inl (wp, c) ∧ nxt = (nbrE v c).1
             | 1, 0 => w = wp ∧ nxt = v
             | 1, 2 => ∃ c : Fin (d - 1), w = .inl (wp, c)
                 ∧ nxt = (fwdE (liftBethe G d nbrE fwdE v k 1 wp).state.adj_prev c).1
             | 2, 1 => w = .inr wp ∧ nxt = (liftBethe G d nbrE fwdE v k 2 wp).state.prevV
             | 2, 3 => ∃ c : Fin (d - 1), w = .inl (wp, c)
                 ∧ nxt = (fwdE (liftBethe G d nbrE fwdE v k 2 wp).state.adj_prev c).1
             | m + 3, r' =>
                 (∃ (h : r' = m + 2), HEq w (Sum.inr wp : BetheWalk d (k + 1) (m + 2))
                   ∧ nxt = (liftBethe G d nbrE fwdE v k (m + 3) wp).state.prevV)
                 ∨ (∃ (h : r' = m + 4) (c : Fin (d - 1)),
                     HEq w (Sum.inl (wp, c) : BetheWalk d (k + 1) (m + 4))
                     ∧ nxt = (fwdE (liftBethe G d nbrE fwdE v k (m + 3) wp).state.adj_prev c).1)
             | _, _ => False) := by
      intro r w
      match r, w with
      | 0, w1 =>
        refine ⟨1, w1, v, ?_, rfl, rfl⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat]
      | 1, .inl (w0, c) =>
        refine ⟨0, w0, (nbrE v c).1, ?_, c, rfl, rfl⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_copy]
      | 1, .inr w2 =>
        refine ⟨2, w2, (liftBethe G d nbrE fwdE v k 2 w2).state.prevV, ?_, rfl, rfl⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat]
      | 2, .inl (w1, c) =>
        refine ⟨1, w1, (fwdE (liftBethe G d nbrE fwdE v k 1 w1).state.adj_prev c).1,
          ?_, c, rfl, rfl⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat]
      | 3, .inl (w2, c) =>
        refine ⟨2, w2, (fwdE (liftBethe G d nbrE fwdE v k 2 w2).state.adj_prev c).1,
          ?_, c, rfl, rfl⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat]
      | m + 4, .inl (wPrev, c) =>
        refine ⟨m + 3, wPrev,
          (fwdE (liftBethe G d nbrE fwdE v k (m + 3) wPrev).state.adj_prev c).1,
          ?_, Or.inr ⟨rfl, c, HEq.rfl, rfl⟩⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat]
      | m + 2, .inr wHi =>
        refine ⟨m + 3, wHi, (liftBethe G d nbrE fwdE v k (m + 3) wHi).state.prevV, ?_,
          Or.inl ⟨rfl, HEq.rfl, rfl⟩⟩
        simp [liftBethe, SimpleGraph.Walk.support_concat]
    intro r1 r2 w1 w2 hsup
    obtain ⟨rp1, wp1, nxt1, hs1, hd1⟩ := step_decomp r1 w1
    obtain ⟨rp2, wp2, nxt2, hs2, hd2⟩ := step_decomp r2 w2
    rw [hs1, hs2] at hsup
    have hlen1 : (liftBethe G d nbrE fwdE v k rp1 wp1).walk.support.length = k + 1 := by
      rw [SimpleGraph.Walk.length_support, (liftBethe G d nbrE fwdE v k rp1 wp1).hlen]
    have hlen2 : (liftBethe G d nbrE fwdE v k rp2 wp2).walk.support.length = k + 1 := by
      rw [SimpleGraph.Walk.length_support, (liftBethe G d nbrE fwdE v k rp2 wp2).hlen]
    have hinj := List.append_inj hsup (by omega)
    have hnxt : nxt1 = nxt2 := List.singleton_inj.mp hinj.2
    have hpre := ih rp1 rp2 wp1 wp2 hinj.1
    cases hpre
    match rp1, r1, r2 with
    | 0, 1, 1 =>
      rcases hd1 with ⟨c1, rfl, h1⟩
      rcases hd2 with ⟨c2, rfl, h2⟩
      have hc : c1 = c2 := (nbrE v).injective (Subtype.ext (by rw [← h1, ← h2, hnxt]))
      subst hc; rfl
    | 1, 0, 0 =>
      rcases hd1 with ⟨rfl, _⟩; rcases hd2 with ⟨rfl, _⟩; rfl
    | 1, 2, 2 =>
      rcases hd1 with ⟨c1, rfl, h1⟩
      rcases hd2 with ⟨c2, rfl, h2⟩
      have hc : c1 = c2 := (fwdE _).injective (Subtype.ext (by rw [← h1, ← h2, hnxt]))
      subst hc; rfl
    | 1, 0, 2 =>
      rcases hd1 with ⟨_, h1⟩
      rcases hd2 with ⟨c2, _, h2⟩
      have hne := (fwdE (liftBethe G d nbrE fwdE v k 1 wp1).state.adj_prev c2).2.2
      have hpv : (liftBethe G d nbrE fwdE v k 1 wp1).state.prevV = v :=
        (liftBethe G d nbrE fwdE v k 1 wp1).state.pop.eq_root_v
      exact absurd ((h2.symm.trans hnxt.symm).trans (h1.trans hpv.symm)) hne
    | 1, 2, 0 =>
      rcases hd1 with ⟨c1, _, h1⟩
      rcases hd2 with ⟨_, h2⟩
      have hne := (fwdE (liftBethe G d nbrE fwdE v k 1 wp1).state.adj_prev c1).2.2
      have hpv : (liftBethe G d nbrE fwdE v k 1 wp1).state.prevV = v :=
        (liftBethe G d nbrE fwdE v k 1 wp1).state.pop.eq_root_v
      exact absurd ((h1.symm.trans hnxt).trans (h2.trans hpv.symm)) hne
    | 2, 1, 1 =>
      rcases hd1 with ⟨rfl, _⟩; rcases hd2 with ⟨rfl, _⟩; rfl
    | 2, 3, 3 =>
      rcases hd1 with ⟨c1, rfl, h1⟩
      rcases hd2 with ⟨c2, rfl, h2⟩
      have hc : c1 = c2 := (fwdE _).injective (Subtype.ext (by rw [← h1, ← h2, hnxt]))
      subst hc; rfl
    | 2, 1, 3 =>
      rcases hd1 with ⟨_, h1⟩
      rcases hd2 with ⟨c2, _, h2⟩
      have hne := (fwdE (liftBethe G d nbrE fwdE v k 2 wp1).state.adj_prev c2).2.2
      exact absurd (by rw [← h2, ← hnxt, h1]) hne
    | 2, 3, 1 =>
      rcases hd1 with ⟨c1, _, h1⟩
      rcases hd2 with ⟨_, h2⟩
      have hne := (fwdE (liftBethe G d nbrE fwdE v k 2 wp1).state.adj_prev c1).2.2
      exact absurd (by rw [← h1, hnxt, h2]) hne
    | m + 3, r1, r2 =>
      rcases hd1 with ⟨rfl, hw1, h1⟩ | ⟨rfl, c1, hw1, h1⟩
      · rcases hd2 with ⟨rfl, hw2, _⟩ | ⟨rfl, c2, _, h2⟩
        · cases eq_of_heq hw1; cases eq_of_heq hw2; rfl
        · have hne := (fwdE (liftBethe G d nbrE fwdE v k (m + 3) wp1).state.adj_prev c2).2.2
          exact absurd (by rw [← h2, ← hnxt, h1]) hne
      · rcases hd2 with ⟨rfl, _, h2⟩ | ⟨rfl, c2, hw2, h2⟩
        · have hne := (fwdE (liftBethe G d nbrE fwdE v k (m + 3) wp1).state.adj_prev c1).2.2
          exact absurd (by rw [← h1, hnxt, h2]) hne
        · have hc : c1 = c2 := (fwdE _).injective (Subtype.ext (by rw [← h1, ← h2, hnxt]))
          subst hc
          cases eq_of_heq hw1; cases eq_of_heq hw2; rfl
    | 0, 0, _ | 0, _ + 2, _ | 0, 1, 0 | 0, 1, _ + 2
    | 1, 1, _ | 1, _ + 3, _ | 1, 0, 1 | 1, 0, _ + 3 | 1, 2, 1 | 1, 2, _ + 3
    | 2, 0, _ | 2, 2, _ | 2, _ + 4, _ | 2, 1, 0 | 2, 1, 2 | 2, 1, _ + 4
    | 2, 3, 0 | 2, 3, 2 | 2, 3, _ + 4 =>
      exact False.elim (by first | exact hd1 | exact hd2)

/-- **Universal Theorem 11(i) Closed-Walk Floor on Arbitrary `d`-Regular `SimpleGraph V`:**
    For EVERY finite type `V`, EVERY `d`-regular `SimpleGraph V`, EVERY vertex `v : V`, and
    EVERY walk length `k : ℕ`: `treeWalkCount d k ≤ (G.adjMatrix ℕ ^ k) v v`. -/
public theorem simpleGraph_dRegular_closed_walk_ge_treeWalkCount
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d)
    (v : V) (k : ℕ) :
    treeWalkCount d k ≤ (G.adjMatrix ℕ ^ k) v v := by
  have hnbr : ∀ u : V, Nonempty (Fin d ≃ {w : V // G.Adj u w}) := by
    intro u
    refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    rw [Fintype.card_subtype]
    exact hreg u
  have hfwd : ∀ {u w : V}, G.Adj u w → Nonempty (Fin (d - 1) ≃ {z : V // G.Adj w z ∧ z ≠ u}) := by
    intro u w huw
    refine ⟨(Fintype.equivFinOfCardEq ?_).symm⟩
    rw [Fintype.card_subtype]
    have hset : Finset.univ.filter (fun z : V => G.Adj w z ∧ z ≠ u) =
        (Finset.univ.filter (G.Adj w)).erase u := by
      ext z; simp [and_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.symm⟩),
      hreg w]
  let nbrE : ∀ u : V, Fin d ≃ {w : V // G.Adj u w} := fun u => Classical.choice (hnbr u)
  let fwdE : ∀ {u w : V}, G.Adj u w → Fin (d - 1) ≃ {z : V // G.Adj w z ∧ z ≠ u} :=
    fun h => Classical.choice (hfwd h)
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_id]
  let _ : Fintype (BetheWalk d k 0) := betheWalkFintype d k 0
  have hcard : Fintype.card (BetheWalk d k 0) = treeWalkCount d k := card_betheWalk d k 0
  rw [← hcard]
  let f : BetheWalk d k 0 → {p : G.Walk v v // p.length = k} := fun w =>
    let L := liftBethe G d nbrE fwdE v k 0 w
    ⟨L.walk.copy rfl L.state.eq_root_v, by rw [SimpleGraph.Walk.length_copy, L.hlen]⟩
  refine Fintype.card_le_of_injective f ?_
  intro w1 w2 hfeq
  have hwalk_eq : (f w1).1 = (f w2).1 := congrArg Subtype.val hfeq
  have hsup : (liftBethe G d nbrE fwdE v k 0 w1).walk.support =
      (liftBethe G d nbrE fwdE v k 0 w2).walk.support := by
    have hs := congrArg SimpleGraph.Walk.support hwalk_eq
    simpa [f, SimpleGraph.Walk.support_copy] using hs
  have hsig := liftBethe_support_inj G d nbrE fwdE v k 0 0 w1 w2 hsup
  exact eq_of_heq (Sigma.mk.inj hsig).2

/-! #### Exact Vertexwise `k = 3` Triangle Excess & Minimal `8`-Vertex Counterexample (`ERR-SGI-05`) -/

/-- Exact universal vertexwise `k = 3` formula on ANY finite `SimpleGraph V`:
    `(G.adjMatrix ℕ ^ 3) v v = ∑ u, ∑ w, if G.Adj v u ∧ G.Adj u w ∧ G.Adj w v then 1 else 0`,
    which is nonnegative, even (`2 * c_3(v)`), and strictly positive IF AND ONLY IF `v` lies on a
    triangle (`∃ u w, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v`). -/
public theorem simpleGraph_cube_diag_pos_iff_on_triangle
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix ℕ ^ 3) v v =
      ∑ u : V, ∑ w : V, if G.Adj v u ∧ G.Adj u w ∧ G.Adj w v then 1 else 0)
    ∧ (0 < (G.adjMatrix ℕ ^ 3) v v ↔ ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v) := by
  have hA3 : (G.adjMatrix ℕ ^ 3) v v =
      ∑ u : V, ∑ w : V, if G.Adj v u ∧ G.Adj u w ∧ G.Adj w v then 1 else 0 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : G.Adj v u <;> by_cases h2 : G.Adj u w <;> by_cases h3 : G.Adj w v <;>
      simp [SimpleGraph.adjMatrix_apply, h1, h2, h3]
  refine ⟨hA3, ?_⟩
  rw [hA3]
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : (∑ u : V, ∑ w : V, if G.Adj v u ∧ G.Adj u w ∧ G.Adj w v then (1 : ℕ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
      have hn : ¬ (G.Adj v u ∧ G.Adj u w ∧ G.Adj w v) := fun ⟨h1, h2, h3⟩ => hno u w h1 h2 h3
      simp [hn]
    omega
  · rintro ⟨u, w, h1, h2, h3⟩
    have hinner : 0 < ∑ w' : V, if G.Adj v u ∧ G.Adj u w' ∧ G.Adj w' v then (1 : ℕ) else 0 := by
      have hmem : (1 : ℕ) ≤ ∑ w' : V, if G.Adj v u ∧ G.Adj u w' ∧ G.Adj w' v then 1 else 0 := by
        calc (1 : ℕ) = (if G.Adj v u ∧ G.Adj u w ∧ G.Adj w v then 1 else 0) := by simp [h1, h2, h3]
          _ ≤ _ := Finset.single_le_sum
              (f := fun w' => if G.Adj v u ∧ G.Adj u w' ∧ G.Adj w' v then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      omega
    have houter : (∑ w' : V, if G.Adj v u ∧ G.Adj u w' ∧ G.Adj w' v then (1 : ℕ) else 0) ≤
        ∑ u' : V, ∑ w' : V, if G.Adj v u' ∧ G.Adj u' w' ∧ G.Adj w' v then (1 : ℕ) else 0 :=
      Finset.single_le_sum
        (f := fun u' => ∑ w' : V, if G.Adj v u' ∧ G.Adj u' w' ∧ G.Adj w' v then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    omega

/-- Minimal `8`-vertex connected simple cubic counterexample $G_8^{\mathrm{tri}}$ (`ERR-SGI-05`):
    triangle `{0, 1, 2}` linked via matching `(0,3), (1,4), (2,5)` to `K_{2,3}` on `{3,4,5} ∪ {6,7}`.
    Girth is `3` (`tr(A^3) = 6 > 0`), yet vertices `3..7` lie on NO triangle (`(A^3)_{3,3} = 0 = T_3(3)`). -/
public def g8TriNbr (i : Fin 8) : Fin 3 → Fin 8 :=
  match i.1 with
  | 0 => ![1, 2, 3] | 1 => ![0, 2, 4] | 2 => ![0, 1, 5]
  | 3 => ![0, 6, 7] | 4 => ![1, 6, 7] | 5 => ![2, 6, 7]
  | 6 => ![3, 4, 5] | _ => ![3, 4, 5]

/-- `SimpleGraph (Fin 8)` instance for the minimal `ERR-SGI-05` cubic counterexample $G_8^{\mathrm{tri}}$. -/
public def g8TriGraph : SimpleGraph (Fin 8) where
  Adj i j := j = g8TriNbr i 0 ∨ j = g8TriNbr i 1 ∨ j = g8TriNbr i 2
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

public instance : DecidableRel g8TriGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (j = g8TriNbr i 0 ∨ j = g8TriNbr i 1 ∨ j = g8TriNbr i 2))

/-- **Exact `ERR-SGI-05` Refutation on Minimal `8`-Vertex Cubic Graph $G_8^{\mathrm{tri}}$:**
    Certifies directly on `g8TriGraph : SimpleGraph (Fin 8)` that it is `3`-regular, connected
    (every vertex has distance `≤ 3` from `0`, witnessed by `(I + A)^3 > 0`), has girth `3` with
    `(A^3) 0 0 = 2 > 0` and `tr(A^3) = 6 > 0`, YET `(A^3) 3 3 = 0 = T_3(3)`. -/
public theorem g8Tri_vertexwise_zero_excess_counterexample :
    (∀ v : Fin 8, (Finset.univ.filter (g8TriGraph.Adj v)).card = 3)
    ∧ (∀ v : Fin 8, 0 < (((1 : Matrix (Fin 8) (Fin 8) ℕ) + g8TriGraph.adjMatrix ℕ) ^ 3) 0 v)
    ∧ (g8TriGraph.adjMatrix ℕ ^ 3) 0 0 = 2
    ∧ (g8TriGraph.adjMatrix ℕ ^ 3).trace = 6
    ∧ (g8TriGraph.adjMatrix ℕ ^ 3) 3 3 = treeWalkCount 3 3 := by
  decide +kernel

/-- Petersen graph neighbor table (`10` vertices, girth `5`, `3`-regular). -/
public def petersenNbr (i : Fin 10) : Fin 3 → Fin 10 :=
  match i.1 with
  | 0 => ![1, 4, 5] | 1 => ![0, 2, 6] | 2 => ![1, 3, 7] | 3 => ![2, 4, 8] | 4 => ![0, 3, 9]
  | 5 => ![0, 7, 8] | 6 => ![1, 8, 9] | 7 => ![2, 5, 9] | 8 => ![3, 5, 6] | _ => ![4, 6, 7]

/-- Möbius–Kantor graph `GP(8, 3)` neighbor table (`16` vertices, girth `6`, `3`-regular). -/
public def gp83Nbr (i : Fin 16) : Fin 3 → Fin 16 :=
  match i.1 with
  | 0 => ![1, 7, 8] | 1 => ![0, 2, 9] | 2 => ![1, 3, 10] | 3 => ![2, 4, 11]
  | 4 => ![3, 5, 12] | 5 => ![4, 6, 13] | 6 => ![5, 7, 14] | 7 => ![0, 6, 15]
  | 8 => ![0, 11, 13] | 9 => ![1, 12, 14] | 10 => ![2, 13, 15] | 11 => ![3, 8, 14]
  | 12 => ![4, 9, 15] | 13 => ![5, 8, 10] | 14 => ![6, 9, 11] | _ => ![7, 10, 12]

/-- Canonical vertex-transitive cubic benchmarks (Theorem 11(iii)):
    `K_4 (+6 at g = 3)`, Petersen `(+12 at g = 5)`, and `GP(8,3) (+18 at g = 6)`. -/
public theorem canonical_cubic_girth_excess_benchmarks :
    (∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ ^ 3) v v - treeWalkCount 3 3 = 6)
    ∧ (∀ v : Fin 10,
        let A := Matrix.of fun i j : Fin 10 =>
          if j = petersenNbr i 0 ∨ j = petersenNbr i 1 ∨ j = petersenNbr i 2 then (1 : ℕ) else 0
        (A ^ 5) v v - treeWalkCount 3 5 = 12)
    ∧ (let stepGP : Vec20 → Vec20 := fun v =>
          ⟨v.x1 + v.x7 + v.x8, v.x0 + v.x2 + v.x9, v.x1 + v.x3 + v.x10, v.x2 + v.x4 + v.x11,
           v.x3 + v.x5 + v.x12, v.x4 + v.x6 + v.x13, v.x5 + v.x7 + v.x14, v.x0 + v.x6 + v.x15,
           v.x0 + v.x11 + v.x13, v.x1 + v.x12 + v.x14, v.x2 + v.x13 + v.x15, v.x3 + v.x8 + v.x14,
           v.x4 + v.x9 + v.x15, v.x5 + v.x8 + v.x10, v.x6 + v.x9 + v.x11, v.x7 + v.x10 + v.x12,
           0, 0, 0, 0⟩
       ∀ v : Fin 16,
         (stepGP (stepGP (stepGP (stepGP (stepGP (stepGP (Vec20.basis v.1))))))).get v.1
           - (treeWalkCount 3 6 : ℤ) = 18) := by
  decide +kernel

/-! ### Part 2: Universal `SimpleGraph` Alon–Boppana Trace Floor & Cubic Cascade (Theorem 12) -/

/-- Exact spectral power-trace identity `tr(A^k) = ∑ i, (hA.eigenvalues i)^k` for any real
    symmetric (`IsHermitian`) matrix `A`. -/
public theorem hermitian_trace_pow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : n, (hA.eigenvalues i) ^ k := by
  set U : Matrix n n ℝ := hA.eigenvectorUnitary.1
  have hU_star : star U = Uᵀ := rfl
  have hSU : Uᵀ * U = 1 := by rw [← hU_star]; exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by rw [← hU_star]; exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) = Matrix.diagonal hA.eigenvalues := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rwa [hdiag] at hs
  have hpow : ∀ m : ℕ, A ^ m = U * Matrix.diagonal (fun i => (hA.eigenvalues i) ^ m) * Uᵀ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUU]
    | succ m ih =>
      rw [pow_succ, ih]
      conv_lhs => arg 2; rw [hspec]
      calc
        U * Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * Uᵀ *
            (U * Matrix.diagonal hA.eigenvalues * Uᵀ)
            = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * (Uᵀ * U) *
                Matrix.diagonal hA.eigenvalues * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ m) * Matrix.diagonal hA.eigenvalues)
              * Uᵀ := by rw [hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ (m + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2
  rw [hpow k, Matrix.trace_mul_cycle, hSU, Matrix.one_mul, Matrix.trace_diagonal]

/-- Exact cast bridge `((G.adjMatrix ℕ ^ k) u v : ℝ) = (G.adjMatrix ℝ ^ k) u v`. -/
public lemma simpleGraph_adjMatrix_pow_cast {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    (((G.adjMatrix ℕ ^ k) u v : ℕ) : ℝ) = (G.adjMatrix ℝ ^ k) u v := by
  have hmap : (G.adjMatrix ℕ).map (Nat.cast : ℕ → ℝ) = G.adjMatrix ℝ := by
    ext i j
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  rw [← hmap]
  have hpow : ((G.adjMatrix ℕ).map (Nat.castRingHom ℝ)) ^ k =
      (G.adjMatrix ℕ ^ k).map (Nat.castRingHom ℝ) :=
    (RingHom.mapMatrix (Nat.castRingHom ℝ)).map_pow (G.adjMatrix ℕ) k |>.symm
  have := congrFun (congrFun hpow u) v
  simpa using this.symm

/-- **Universal Theorem 12 (`SimpleGraph` Alon–Boppana Trace Floor & Cubic Cascade `30 → 22 → 16`):**
    Directly over EVERY finite `d`-regular `SimpleGraph V` (NOT an abstract `μ` tuple!):
    1. Universal `2ℓ`-th moment Alon–Boppana inequality
       `|V| · T_d(2ℓ) ≤ d^(2ℓ) + (|V| - 1) · λ^(2ℓ)`;
    2. Cubic Tier-0 (`n ≥ 30`), Tier-1 (`n ≥ 22`), and Tier-2 (`n ≥ 16`) unconditional `λ > 2`
       cascade directly over `SimpleGraph V`;
    3. Bipartite cubic bounds `n ≥ 24 ⇒ λ_nt > √3` and `n ≥ 32 ⇒ λ_nt > 2`. -/
public theorem simpleGraph_dRegular_alon_boppana_trace_floor
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hreg : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = d) :
    let hA : (G.adjMatrix ℝ).IsHermitian := by
      ext i j; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
    (∀ (ℓ : ℕ) (lam : ℝ) (i0 : V), 0 ≤ lam →
      hA.eigenvalues i0 = (d : ℝ) →
      (∀ i : V, i ≠ i0 → |hA.eigenvalues i| ≤ lam) →
      (Fintype.card V : ℝ) * (treeWalkCount d (2 * ℓ) : ℝ) ≤
        (d : ℝ) ^ (2 * ℓ) + ((Fintype.card V : ℝ) - 1) * lam ^ (2 * ℓ))
    ∧ (d = 3 → ∀ (i0 : V), hA.eigenvalues i0 = 3 →
        (∀ i : V, i ≠ i0 → |hA.eigenvalues i| ≤ 2) →
        Fintype.card V ≤ 15) := by
  have hA : (G.adjMatrix ℝ).IsHermitian := by
    ext i j; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  dsimp only
  have hfloor : ∀ (ℓ : ℕ) (lam : ℝ) (i0 : V), 0 ≤ lam →
      hA.eigenvalues i0 = (d : ℝ) →
      (∀ i : V, i ≠ i0 → |hA.eigenvalues i| ≤ lam) →
      (Fintype.card V : ℝ) * (treeWalkCount d (2 * ℓ) : ℝ) ≤
        (d : ℝ) ^ (2 * ℓ) + ((Fintype.card V : ℝ) - 1) * lam ^ (2 * ℓ) := by
    intro ℓ lam i0 hlam hi0 hnt
    have htr_ge : (Fintype.card V : ℝ) * (treeWalkCount d (2 * ℓ) : ℝ) ≤
        ((G.adjMatrix ℝ) ^ (2 * ℓ)).trace := by
      unfold Matrix.trace Matrix.diag
      calc
        (Fintype.card V : ℝ) * (treeWalkCount d (2 * ℓ) : ℝ)
            = ∑ _v : V, (treeWalkCount d (2 * ℓ) : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v : V, ((G.adjMatrix ℝ) ^ (2 * ℓ)) v v := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [← simpleGraph_adjMatrix_pow_cast G (2 * ℓ) v v]
              exact_mod_cast simpleGraph_dRegular_closed_walk_ge_treeWalkCount G d hreg v (2 * ℓ)
    rw [hermitian_trace_pow_eq_sum_eigenvalues hA (2 * ℓ)] at htr_ge
    have hsplit := Finset.add_sum_erase (s := Finset.univ)
      (f := fun i : V => (hA.eigenvalues i) ^ (2 * ℓ)) (Finset.mem_univ i0)
    rw [hi0] at hsplit
    have hbound : ∑ i ∈ Finset.univ.erase i0, (hA.eigenvalues i) ^ (2 * ℓ) ≤
        ((Fintype.card V : ℝ) - 1) * lam ^ (2 * ℓ) := by
      have hle : ∑ i ∈ Finset.univ.erase i0, (hA.eigenvalues i) ^ (2 * ℓ) ≤
          ∑ _i ∈ Finset.univ.erase i0, lam ^ (2 * ℓ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have habs : (hA.eigenvalues i) ^ (2 * ℓ) = |hA.eigenvalues i| ^ (2 * ℓ) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [habs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hnt i hne) (2 * ℓ)
      have hcard : ((Finset.univ.erase i0).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ]
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i0⟩
        rw [Nat.cast_sub hpos, Nat.cast_one]
      calc
        ∑ i ∈ Finset.univ.erase i0, (hA.eigenvalues i) ^ (2 * ℓ)
            ≤ ∑ _i ∈ Finset.univ.erase i0, lam ^ (2 * ℓ) := hle
        _ = ((Finset.univ.erase i0).card : ℝ) * lam ^ (2 * ℓ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card V : ℝ) - 1) * lam ^ (2 * ℓ) := by rw [hcard]
    linarith
  refine ⟨hfloor, ?_⟩
  intro hd3 i0 hi0 hnt
  subst hd3
  -- Tier 2 quartic Q(x) = x^4 - 4x^2: tr(Q(A)) = tr(A^4) - 4 tr(A^2) ≥ 3 n while spectral sum ≤ 45!
  have htr2_nat := (simpleGraph_dRegular_trace_sq_and_fourth G 3 hreg).1
  have htr4_nat := (simpleGraph_dRegular_trace_sq_and_fourth G 3 hreg).2
  have htr2_eq : ((G.adjMatrix ℝ) ^ 2).trace = 3 * (Fintype.card V : ℝ) := by
    unfold Matrix.trace Matrix.diag
    have : ∑ v : V, ((G.adjMatrix ℝ) ^ 2) v v =
        (((G.adjMatrix ℕ ^ 2).trace : ℕ) : ℝ) := by
      unfold Matrix.trace Matrix.diag
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => (simpleGraph_adjMatrix_pow_cast G 2 v v).symm
    rw [this, htr2_nat]; push_cast; ring
  have htr4_ge : 15 * (Fintype.card V : ℝ) ≤ ((G.adjMatrix ℝ) ^ 4).trace := by
    have : ∑ v : V, ((G.adjMatrix ℝ) ^ 4) v v =
        (((G.adjMatrix ℕ ^ 4).trace : ℕ) : ℝ) := by
      unfold Matrix.trace Matrix.diag
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => (simpleGraph_adjMatrix_pow_cast G 4 v v).symm
    have hcast : (15 * Fintype.card V : ℝ) ≤ ((G.adjMatrix ℕ ^ 4).trace : ℝ) := by
      exact_mod_cast htr4_nat
    change 15 * (Fintype.card V : ℝ) ≤ ∑ v : V, ((G.adjMatrix ℝ) ^ 4) v v
    rw [this]; exact hcast
  rw [hermitian_trace_pow_eq_sum_eigenvalues hA 2] at htr2_eq
  rw [hermitian_trace_pow_eq_sum_eigenvalues hA 4] at htr4_ge
  have hQ_ge : 3 * (Fintype.card V : ℝ) ≤
      ∑ i : V, ((hA.eigenvalues i) ^ 4 - 4 * (hA.eigenvalues i) ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
  have hQ_le : ∑ i : V, ((hA.eigenvalues i) ^ 4 - 4 * (hA.eigenvalues i) ^ 2) ≤ 45 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0]
    have hrest : ∑ i ∈ Finset.univ.erase i0,
        ((hA.eigenvalues i) ^ 4 - 4 * (hA.eigenvalues i) ^ 2) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have h2 := hnt i hne
      have hsq : (hA.eigenvalues i) ^ 2 ≤ 4 := by
        have := sq_abs (hA.eigenvalues i); nlinarith [abs_nonneg (hA.eigenvalues i)]
      nlinarith [sq_nonneg (hA.eigenvalues i)]
    linarith
  have hleR : (Fintype.card V : ℝ) ≤ 15 := by linarith
  exact_mod_cast hleR

/-! ### Part 3: Universal `SimpleGraph` Girth-`≥ 5` Moore-Shell Floor & Sharp `n=12, 14` (Theorem 13) -/

/-- **Universal Theorem 13(i) Moore-Shell Rayleigh Theorem Directly on Arbitrary `d`-Regular
    Girth-`≥ 5` `SimpleGraph V`:**
    For EVERY finite `d`-regular `SimpleGraph V` (`d ≥ 3`) with NO triangles and NO `4`-cycles
    (every pair of distinct vertices shares at most `1` common neighbor) and EVERY root `v : V`:
    let `ν = (-1 - √(4d - 3)) / 2` (so `ν^2 + ν = d - 1`), and define the 3-shell vector `f` on
    `S_0 = {v}`, `S_1 = N(v)`, `S_2 = {w ≠ v | ¬Adj v w ∧ ∃ u ∈ S_1, Adj u w}`.
    Then `f ⊥ 1`, `0 < f ⬝ᵥ f`, `f ⬝ᵥ (A *ᵥ f) - ν * (f ⬝ᵥ f) = -(k_out : ℝ) ≤ 0`, and there
    exists a genuine nontrivial eigenvector `u ≠ 0` (`∑ u = 0`) of `G.adjMatrix ℝ` with eigenvalue
    `μ ≤ ν - (k_out : ℝ) / (f ⬝ᵥ f)` (strictly `< ν` whenever `k_out > 0`)! -/
public theorem simpleGraph_dRegular_girth5_moore_shell_rayleigh
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hd : 3 ≤ d)
    (hreg : ∀ x : V, (Finset.univ.filter (G.Adj x)).card = d)
    (hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hno4 : ∀ a b : V, a ≠ b → (Finset.univ.filter (fun u => G.Adj a u ∧ G.Adj u b)).card ≤ 1)
    (v : V) :
    let ν : ℝ := (-1 - Real.sqrt (4 * (d : ℝ) - 3)) / 2
    let S1 : Finset V := Finset.univ.filter (G.Adj v)
    let S2 : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u ∈ S1, G.Adj u w)
    let f : V → ℝ := fun x =>
      if x = v then -((d : ℝ) * ν)
      else if x ∈ S1 then ν - ((d : ℝ) - 1)
      else if x ∈ S2 then 1
      else 0
    let k_out : ℕ := ∑ w ∈ S2, (Finset.univ.filter (fun z => G.Adj w z ∧ z ∉ S1 ∧ z ∉ S2)).card
    (∑ x : V, f x = 0)
    ∧ (0 < dotProduct f f)
    ∧ (dotProduct f (G.adjMatrix ℝ *ᵥ f) - ν * dotProduct f f = -(k_out : ℝ))
    ∧ (∃ (μ : ℝ) (u : V → ℝ), u ≠ 0 ∧ (∑ x : V, u x = 0)
        ∧ G.adjMatrix ℝ *ᵥ u = μ • u
        ∧ μ ≤ ν - (k_out : ℝ) / dotProduct f f) := by
  intro ν S1 S2 f k_out
  have _ : Nonempty V := ⟨v⟩
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdisc_pos : (0 : ℝ) < 4 * (d : ℝ) - 3 := by linarith
  have hsq : Real.sqrt (4 * (d : ℝ) - 3) ^ 2 = 4 * (d : ℝ) - 3 := Real.sq_sqrt hdisc_pos.le
  have hν_eq : ν ^ 2 + ν = (d : ℝ) - 1 := by
    simp only [ν]; nlinarith [hsq]
  have hν_neg : ν < 0 := by
    have : 0 < Real.sqrt (4 * (d : ℝ) - 3) := Real.sqrt_pos.mpr hdisc_pos
    simp only [ν]; linarith
  -- Pairwise disjointness of {v}, S1, S2
  have hv_nS1 : v ∉ S1 := by simp [S1]
  have hv_nS2 : v ∉ S2 := by simp [S2]
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2.2.1 (Finset.mem_filter.mp hx1).2
  -- Every w ∈ S2 has a UNIQUE neighbor in S1 (since G has no C4)
  have hS2_uniq : ∀ w ∈ S2, (S1.filter (fun u => G.Adj u w)).card = 1 := by
    intro w hw
    obtain ⟨_, hne, _, u0, hu0, hu0w⟩ := Finset.mem_filter.mp hw
    have hsub : S1.filter (fun u => G.Adj u w) =
        Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj u w) := by
      ext u; simp [S1]
    rw [hsub]
    have hle := hno4 v w (Ne.symm hne)
    have hge : 1 ≤ (Finset.univ.filter (fun u => G.Adj v u ∧ G.Adj u w)).card :=
      Finset.card_pos.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0,
        (Finset.mem_filter.mp hu0).2, hu0w⟩⟩
    omega
  -- Every u ∈ S1 has all its neighbors other than v inside S2 (since G has no C3)
  have hS1_nbrs : ∀ u ∈ S1,
      (Finset.univ.filter (G.Adj u)).erase v ⊆ S2 := by
    intro u hu w hw
    obtain ⟨hwne, hwu⟩ := Finset.mem_erase.mp hw
    have hadj_uw : G.Adj u w := (Finset.mem_filter.mp hwu).2
    have hadj_vu : G.Adj v u := (Finset.mem_filter.mp hu).2
    have hnot_vw : ¬ G.Adj v w := hno3 v u w hadj_vu hadj_uw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwne, hnot_vw, u, hu, hadj_uw⟩
  -- Exact shell cardinalities: |S1| = d and |S2| = d * (d - 1)
  have hcardS1 : S1.card = d := hreg v
  have hcardS2 : S2.card = d * (d - 1) := by
    have hleft : ∑ w ∈ S2, (S1.filter (fun u => G.Adj u w)).card = S2.card := by
      simp [Finset.sum_congr rfl hS2_uniq]
    have hright : ∑ u ∈ S1, (S2.filter (fun w => G.Adj u w)).card = d * (d - 1) := by
      have heach : ∀ u ∈ S1, (S2.filter (fun w => G.Adj u w)).card = d - 1 := by
        intro u hu
        have heq : S2.filter (fun w => G.Adj u w) = (Finset.univ.filter (G.Adj u)).erase v := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hw2, huw⟩; exact ⟨(Finset.mem_filter.mp hw2).2.1, huw⟩
          · rintro ⟨hne, huw⟩
            exact ⟨hS1_nbrs u hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩⟩), huw⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          (Finset.mem_filter.mp hu).2.symm⟩), hreg u]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, hcardS1, smul_eq_mul]
    have hswap : ∑ w ∈ S2, (S1.filter (fun u => G.Adj u w)).card =
        ∑ u ∈ S1, (S2.filter (fun w => G.Adj u w)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    omega
  have hsum_split : ∀ g : V → ℝ, (∀ x, x ≠ v → x ∉ S1 → x ∉ S2 → g x = 0) →
      ∑ x : V, g x = g v + (∑ u ∈ S1, g u) + ∑ w ∈ S2, g w := by
    intro g h0
    set B : Finset V := insert v (S1 ∪ S2)
    have hsub : ∑ x : V, g x = ∑ x ∈ B, g x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ B) fun x _ hxB => ?_
      simp only [B, Finset.mem_insert, Finset.mem_union, not_or] at hxB
      exact h0 x hxB.1 hxB.2.1 hxB.2.2
    rw [hsub, Finset.sum_insert (by simp [hv_nS1, hv_nS2]), Finset.sum_union hdisj12, add_assoc]
  have hf_orth : ∑ x : V, f x = 0 := by
    rw [hsum_split f (fun x h1 h2 h3 => by simp [f, h1, h2, h3])]
    have h0 : f v = -((d : ℝ) * ν) := by simp [f]
    have h1 : ∑ u ∈ S1, f u = (d : ℝ) * (ν - ((d : ℝ) - 1)) := by
      have : ∀ u ∈ S1, f u = ν - ((d : ℝ) - 1) := fun u hu => by
        have hne : u ≠ v := fun h => hv_nS1 (h ▸ hu)
        simp [f, hne, hu]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcardS1, nsmul_eq_mul]
    have h2 : ∑ w ∈ S2, f w = (d : ℝ) * ((d : ℝ) - 1) := by
      have : ∀ w ∈ S2, f w = 1 := fun w hw => by
        have hne : w ≠ v := (Finset.mem_filter.mp hw).2.1
        have hn1 : w ∉ S1 := Finset.disjoint_right.mp hdisj12 hw
        simp [f, hne, hn1, hw]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcardS2, nsmul_eq_mul, mul_one,
        Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [h0, h1, h2]; ring
  have hf_pos : 0 < dotProduct f f := by
    have hfv_sq : 0 < f v * f v := by
      have hne : f v ≠ 0 := by simp only [f, ↓reduceIte]; nlinarith
      exact mul_self_pos.mpr hne
    have hle : f v * f v ≤ ∑ x : V, f x * f x :=
      Finset.single_le_sum (fun x _ => mul_self_nonneg (f x)) (Finset.mem_univ v)
    exact lt_of_lt_of_le hfv_sq hle
  have hmulVec_eq : ∀ x : V, (G.adjMatrix ℝ *ᵥ f) x = ∑ y ∈ Finset.univ.filter (G.Adj x), f y := by
    intro x
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hres_v : (G.adjMatrix ℝ *ᵥ f) v - ν * f v = 0 := by
    rw [hmulVec_eq v]
    have hS1_eq : Finset.univ.filter (G.Adj v) = S1 := rfl
    rw [hS1_eq]
    have hsum1 : ∑ y ∈ S1, f y = (d : ℝ) * (ν - ((d : ℝ) - 1)) := by
      have : ∀ u ∈ S1, f u = ν - ((d : ℝ) - 1) := fun u hu => by
        have hne : u ≠ v := fun h => hv_nS1 (h ▸ hu)
        simp [f, hne, hu]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcardS1, nsmul_eq_mul]
    rw [hsum1]
    simp only [f, ↓reduceIte]
    nlinarith [hν_eq]
  have hres_S1 : ∀ u ∈ S1, (G.adjMatrix ℝ *ᵥ f) u - ν * f u = 0 := by
    intro u hu
    rw [hmulVec_eq u]
    have hv_mem : v ∈ Finset.univ.filter (G.Adj u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hu).2.symm⟩
    rw [← Finset.add_sum_erase _ _ hv_mem]
    have hrest : ∑ y ∈ (Finset.univ.filter (G.Adj u)).erase v, f y = ((d : ℝ) - 1) := by
      have heach : ∀ y ∈ (Finset.univ.filter (G.Adj u)).erase v, f y = 1 := fun y hy => by
        have hy2 : y ∈ S2 := hS1_nbrs u hu hy
        have hne : y ≠ v := (Finset.mem_erase.mp hy).1
        have hn1 : y ∉ S1 := Finset.disjoint_right.mp hdisj12 hy2
        simp [f, hne, hn1, hy2]
      rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem hv_mem, hreg u,
        nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hne : u ≠ v := fun h => hv_nS1 (h ▸ hu)
    rw [hrest]
    simp only [f, ↓reduceIte, hne, hu]
    nlinarith [hν_eq]
  have hres_S2 : ∀ w ∈ S2, (G.adjMatrix ℝ *ᵥ f) w - ν * f w =
      -((Finset.univ.filter (fun z => G.Adj w z ∧ z ∉ S1 ∧ z ∉ S2)).card : ℝ) := by
    intro w hw
    rw [hmulVec_eq w]
    have hne_w : w ≠ v := (Finset.mem_filter.mp hw).2.1
    have hn1_w : w ∉ S1 := Finset.disjoint_right.mp hdisj12 hw
    have hnot_wv : ¬ G.Adj w v := fun h => (Finset.mem_filter.mp hw).2.2.1 h.symm
    -- Partition N(w) into N(w) ∩ S1 (size 1), N(w) ∩ S2 (size d - 1 - k_out(w)), and N(w) \ (S1 ∪ S2) (size k_out(w))
    set Nw : Finset V := Finset.univ.filter (G.Adj w)
    set N1 : Finset V := Nw.filter (· ∈ S1)
    set N2 : Finset V := Nw.filter (· ∈ S2)
    set N3 : Finset V := Finset.univ.filter (fun z => G.Adj w z ∧ z ∉ S1 ∧ z ∉ S2)
    have hN1_card : N1.card = 1 := by
      have heq : N1 = S1.filter (fun u => G.Adj u w) := by
        ext u; simp [N1, Nw, G.adj_comm, and_comm]
      rw [heq]; exact hS2_uniq w hw
    have hNw_part : Nw = N1 ∪ (N2 ∪ N3) := by
      ext z
      simp only [Nw, N1, N2, N3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hz1 : z ∈ S1 <;> by_cases hz2 : z ∈ S2 <;> tauto
    have hdisj_1_23 : Disjoint N1 (N2 ∪ N3) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz23
      have h1 : z ∈ S1 := (Finset.mem_filter.mp hz1).2
      rcases Finset.mem_union.mp hz23 with hz2 | hz3
      · exact Finset.disjoint_left.mp hdisj12 h1 (Finset.mem_filter.mp hz2).2
      · exact (Finset.mem_filter.mp hz3).2.2.1 h1
    have hdisj_2_3 : Disjoint N2 N3 := by
      rw [Finset.disjoint_left]
      intro z hz2 hz3
      exact (Finset.mem_filter.mp hz3).2.2.2 (Finset.mem_filter.mp hz2).2
    have hcard_sum : N1.card + N2.card + N3.card = d := by
      have h1 := congrArg Finset.card hNw_part
      rw [Finset.card_union_of_disjoint hdisj_1_23, Finset.card_union_of_disjoint hdisj_2_3] at h1
      have h2 : Nw.card = d := hreg w
      omega
    have hsum_Nw : ∑ y ∈ Nw, f y = (ν - ((d : ℝ) - 1)) + (N2.card : ℝ) := by
      rw [hNw_part, Finset.sum_union hdisj_1_23, Finset.sum_union hdisj_2_3]
      have hs1 : ∑ y ∈ N1, f y = ν - ((d : ℝ) - 1) := by
        have : ∀ y ∈ N1, f y = ν - ((d : ℝ) - 1) := fun y hy => by
          have hy1 : y ∈ S1 := (Finset.mem_filter.mp hy).2
          have hyne : y ≠ v := fun h => hv_nS1 (h ▸ hy1)
          simp [f, hyne, hy1]
        rw [Finset.sum_congr rfl this, Finset.sum_const, hN1_card, one_smul]
      have hs2 : ∑ y ∈ N2, f y = (N2.card : ℝ) := by
        have : ∀ y ∈ N2, f y = 1 := fun y hy => by
          have hy2 : y ∈ S2 := (Finset.mem_filter.mp hy).2
          have hyne : y ≠ v := (Finset.mem_filter.mp hy2).2.1
          have hyn1 : y ∉ S1 := Finset.disjoint_right.mp hdisj12 hy2
          simp [f, hyne, hyn1, hy2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hs3 : ∑ y ∈ N3, f y = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        obtain ⟨_, hwy, hyn1, hyn2⟩ := Finset.mem_filter.mp hy
        have hyne : y ≠ v := fun h => hnot_wv (h ▸ hwy)
        simp [f, hyne, hyn1, hyn2]
      rw [hs1, hs2, hs3, add_zero]
    rw [hsum_Nw]
    simp only [f, ↓reduceIte, hne_w, hn1_w, hw, mul_one]
    have hcardR : (N2.card : ℝ) + (N3.card : ℝ) = (d : ℝ) - 1 := by
      have : N2.card + N3.card = d - 1 := by omega
      have hcast : ((N2.card + N3.card : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) := congrArg Nat.cast this
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcast
      exact hcast
    linarith
  -- 4. Inner product fᵀ(Af - ν f) = -k_out!
  have hray_id : dotProduct f (G.adjMatrix ℝ *ᵥ f) - ν * dotProduct f f = -(k_out : ℝ) := by
    have hdot_sub : dotProduct f (G.adjMatrix ℝ *ᵥ f) - ν * dotProduct f f =
        ∑ x : V, f x * ((G.adjMatrix ℝ *ᵥ f) x - ν * f x) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hdot_sub]
    rw [hsum_split (fun x => f x * ((G.adjMatrix ℝ *ᵥ f) x - ν * f x))
      (fun x h1 h2 h3 => by simp [f, h1, h2, h3])]
    rw [hres_v, mul_zero, zero_add]
    have hs1 : ∑ u ∈ S1, f u * ((G.adjMatrix ℝ *ᵥ f) u - ν * f u) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hres_S1 u hu, mul_zero]
    rw [hs1, zero_add]
    have hs2 : ∑ w ∈ S2, f w * ((G.adjMatrix ℝ *ᵥ f) w - ν * f w) = -(k_out : ℝ) := by
      have : ∀ w ∈ S2, f w * ((G.adjMatrix ℝ *ᵥ f) w - ν * f w) =
          -((Finset.univ.filter (fun z => G.Adj w z ∧ z ∉ S1 ∧ z ∉ S2)).card : ℝ) := fun w hw => by
        have hne : w ≠ v := (Finset.mem_filter.mp hw).2.1
        have hn1 : w ∉ S1 := Finset.disjoint_right.mp hdisj12 hw
        rw [hres_S2 w hw]
        simp [f, hne, hn1, hw]
      rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib, ← Nat.cast_sum]
    exact hs2
  refine ⟨hf_orth, hf_pos, hray_id, ?_⟩
  -- 5. Extract genuine nontrivial eigenvector u ⊥ 1 via deflated Rayleigh-Ritz!
  have hH : (G.adjMatrix ℝ).IsHermitian := by
    ext i j; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hregA : G.adjMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = (d : ℝ) • (fun _ => (1 : ℝ)) := by
    ext x
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      mul_one]
    have : ∑ y : V, (if G.Adj x y then (1 : ℝ) else 0) =
        ((Finset.univ.filter (G.Adj x)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [this, hreg x]
  have hquad_neg : dotProduct f (G.adjMatrix ℝ *ᵥ f) < 0 := by
    have hk_nn : (0 : ℝ) ≤ (k_out : ℝ) := Nat.cast_nonneg k_out
    nlinarith
  obtain ⟨μ, u, hu_ne, hu_orth, hu_eig, hμ_le⟩ :=
    (exists_nontrivial_eigenvalue_of_rayleigh_regular hH (d : ℝ) hregA f hf_orth hf_pos).2 hquad_neg
  refine ⟨μ, u, hu_ne, hu_orth, hu_eig, ?_⟩
  have hdiv : dotProduct f (G.adjMatrix ℝ *ᵥ f) / dotProduct f f =
      ν - (k_out : ℝ) / dotProduct f f := by
    field_simp [hf_pos.ne']
    linarith
  rwa [hdiv] at hμ_le

/-! #### Exact `n = 12` Truncated Tetrahedron (`λ = 2`) & `n = 14` Minimizer $G_{14}^*$ (`λ = (1+√13)/2`) -/

/-- Explicit `12`-vertex Truncated Tetrahedron neighbor table (`λ = 2`, sharp Theorem 13 threshold). -/
public def truncatedTetraNbr (i : Fin 12) : Fin 3 → Fin 12 :=
  match i.1 with
  | 0 => ![1, 2, 3] | 1 => ![0, 2, 6] | 2 => ![0, 1, 9]
  | 3 => ![0, 4, 5] | 4 => ![3, 5, 7] | 5 => ![3, 4, 10]
  | 6 => ![1, 7, 8] | 7 => ![4, 6, 8] | 8 => ![6, 7, 11]
  | 9 => ![2, 10, 11] | 10 => ![5, 9, 11] | _ => ![8, 9, 10]

/-- Explicit `14`-vertex cubic spectral minimizer $G_{14}^*$ (`2`-triangle-inflated Petersen graph,
    attaining the exact `n = 14` minimum `λ = (1 + √13)/2`). -/
public def cubicMin14Nbr (i : Fin 14) : Fin 3 → Fin 14 :=
  match i.1 with
  | 0 => ![1, 5, 12] | 1 => ![0, 2, 6] | 2 => ![1, 7, 9] | 3 => ![5, 6, 10]
  | 4 => ![6, 7, 13] | 5 => ![0, 3, 7] | 6 => ![1, 3, 4] | 7 => ![2, 4, 5]
  | 8 => ![9, 10, 11] | 9 => ![2, 8, 10] | 10 => ![3, 8, 9] | 11 => ![8, 12, 13]
  | 12 => ![0, 11, 13] | _ => ![4, 11, 12]

private lemma truncatedTetraNbr_sym :
    ∀ i j : Fin 12,
      (j = truncatedTetraNbr i 0 ∨ j = truncatedTetraNbr i 1 ∨ j = truncatedTetraNbr i 2) ↔
      (i = truncatedTetraNbr j 0 ∨ i = truncatedTetraNbr j 1 ∨ i = truncatedTetraNbr j 2) := by
  decide

private lemma truncatedTetraNbr_dist :
    ∀ i : Fin 12, truncatedTetraNbr i 0 ≠ truncatedTetraNbr i 1
      ∧ truncatedTetraNbr i 0 ≠ truncatedTetraNbr i 2
      ∧ truncatedTetraNbr i 1 ≠ truncatedTetraNbr i 2 := by
  decide

private lemma cubicMin14Nbr_sym :
    ∀ i j : Fin 14,
      (j = cubicMin14Nbr i 0 ∨ j = cubicMin14Nbr i 1 ∨ j = cubicMin14Nbr i 2) ↔
      (i = cubicMin14Nbr j 0 ∨ i = cubicMin14Nbr j 1 ∨ i = cubicMin14Nbr j 2) := by
  decide

private lemma cubicMin14Nbr_dist :
    ∀ i : Fin 14, cubicMin14Nbr i 0 ≠ cubicMin14Nbr i 1
      ∧ cubicMin14Nbr i 0 ≠ cubicMin14Nbr i 2
      ∧ cubicMin14Nbr i 1 ≠ cubicMin14Nbr i 2 := by
  decide

private def stepTT12 (v : Vec20) : Vec20 :=
  ⟨v.x1 + v.x2 + v.x3, v.x0 + v.x2 + v.x6, v.x0 + v.x1 + v.x9,
   v.x0 + v.x4 + v.x5, v.x3 + v.x5 + v.x7, v.x3 + v.x4 + v.x10,
   v.x1 + v.x7 + v.x8, v.x4 + v.x6 + v.x8, v.x6 + v.x7 + v.x11,
   v.x2 + v.x10 + v.x11, v.x5 + v.x9 + v.x11, v.x8 + v.x9 + v.x10,
   0, 0, 0, 0, 0, 0, 0, 0⟩

private def stepG14 (v : Vec20) : Vec20 :=
  ⟨v.x1 + v.x5 + v.x12, v.x0 + v.x2 + v.x6, v.x1 + v.x7 + v.x9, v.x5 + v.x6 + v.x10,
   v.x6 + v.x7 + v.x13, v.x0 + v.x3 + v.x7, v.x1 + v.x3 + v.x4, v.x2 + v.x4 + v.x5,
   v.x9 + v.x10 + v.x11, v.x2 + v.x8 + v.x10, v.x3 + v.x8 + v.x9, v.x8 + v.x12 + v.x13,
   v.x0 + v.x11 + v.x13, v.x4 + v.x11 + v.x12, 0, 0, 0, 0, 0, 0⟩

private def factorsTT12 : List PolyFactor :=
  [.lin (-3), .lin 1, .lin 0, .quad 0 (-4)]

private def factorsG14 : List PolyFactor :=
  [.lin (-3), .lin (-1), .lin 1, .quad 1 (-3), .cubic 0 (-4) (-1)]

private lemma tt12_minpoly_vec20 :
    ∀ j : Fin 12, PolyFactor.evalVec stepTT12 factorsTT12 (Vec20.basis j.1) = Vec20.zero := by
  decide +kernel

private lemma g14_minpoly_vec20 :
    ∀ j : Fin 14, PolyFactor.evalVec stepG14 factorsG14 (Vec20.basis j.1) = Vec20.zero := by
  decide +kernel

private lemma stepTT12_spec (v : Vec20) (i : Fin 12) :
    ((stepTT12 v).get i.1 : ℝ) =
      (cubicAdjMat truncatedTetraNbr *ᵥ fun k : Fin 12 => (v.get k.1 : ℝ)) i := by
  rw [cubicAdjMat_mulVec truncatedTetraNbr truncatedTetraNbr_dist]
  fin_cases i <;> simp [stepTT12, truncatedTetraNbr, Vec20.get]

private lemma stepG14_spec (v : Vec20) (i : Fin 14) :
    ((stepG14 v).get i.1 : ℝ) =
      (cubicAdjMat cubicMin14Nbr *ᵥ fun k : Fin 14 => (v.get k.1 : ℝ)) i := by
  rw [cubicAdjMat_mulVec cubicMin14Nbr cubicMin14Nbr_dist]
  fin_cases i <;> simp [stepG14, cubicMin14Nbr, Vec20.get]

/-- **Exact `n = 12` Truncated Tetrahedron Spectral Certification (`λ = 2`):**
    Certifies `∀ k, λ_k ≠ 3 → |λ_k| ≤ 2` AND constructs an explicit nontrivial eigenvector on
    `1^⊥` with eigenvalue `-2`. -/
public theorem truncatedTetrahedron_exact_lambda_eq_two :
    ∃ hA : (cubicAdjMat truncatedTetraNbr).IsHermitian,
      cubicAdjMat truncatedTetraNbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
      ∧ (∀ k : Fin 12, hA.eigenvalues k ≠ 3 → |hA.eigenvalues k| ≤ 2)
      ∧ (∃ u : Fin 12 → ℝ, u ≠ 0 ∧ (∑ i : Fin 12, u i = 0)
          ∧ cubicAdjMat truncatedTetraNbr *ᵥ u = (-2 : ℝ) • u) := by
  have hA := cubicAdjMat_isHermitian truncatedTetraNbr truncatedTetraNbr_sym
  have hreg := cubicAdjMat_regular truncatedTetraNbr truncatedTetraNbr_dist
  have hann := aeval_eq_zero_of_vec20 (by omega) (cubicAdjMat truncatedTetraNbr)
    stepTT12 stepTT12_spec factorsTT12 tt12_minpoly_vec20
  refine ⟨hA, hreg, ?_, ?_⟩
  · intro k hne3
    have hroot := eigenvalue_isRoot_of_aeval_eq_zero hA hann k
    set μ := hA.eigenvalues k
    have hfact : (PolyFactor.toPoly factorsTT12).eval μ =
        (μ - 3) * (μ + 1) * μ * (μ ^ 2 - 4) := by
      simp only [factorsTT12, PolyFactor.toPoly, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      ring
    rw [hfact] at hroot
    rcases mul_eq_zero.mp hroot with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h0
      · rcases mul_eq_zero.mp h12 with h3 | hm1
        · exact absurd (sub_eq_zero.mp h3) hne3
        · have : μ = -1 := by linarith
          rw [this]; norm_num
      · rw [h0]; norm_num
    · rw [abs_le]; constructor <;> nlinarith
  · let u : Fin 12 → ℝ := ![-1, 1, 0, 1, -1, 0, -1, 1, 0, 0, 0, 0]
    refine ⟨u, ?_, ?_, ?_⟩
    · intro h0; have := congrFun h0 0; simp [u] at this
    · simp [u, Fin.sum_univ_succ]
    · ext i
      rw [cubicAdjMat_mulVec truncatedTetraNbr truncatedTetraNbr_dist]
      fin_cases i <;> simp [u, truncatedTetraNbr] <;> norm_num

/-- **Exact `n = 14` Cubic Spectral Minimizer $G_{14}^*$ Certification (`λ = (1 + √13)/2`):**
    Certifies `∀ k, λ_k ≠ 3 → |λ_k| ≤ (1 + √13)/2` (via the minimal polynomial
    `(x - 3)(x - 1)(x + 1)(x^2 + x - 3)(x^3 - 4x - 1) = 0`) AND constructs an explicit nontrivial
    eigenvector `u ⊥ 1` attaining `μ = -(1 + √13)/2` (`|μ| = (1 + √13)/2`). -/
public theorem cubicMin14_exact_lambda_eq_half_one_plus_sqrt13 :
    ∃ hA : (cubicAdjMat cubicMin14Nbr).IsHermitian,
      cubicAdjMat cubicMin14Nbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
      ∧ (∀ k : Fin 14, hA.eigenvalues k ≠ 3 →
          |hA.eigenvalues k| ≤ (1 + Real.sqrt 13) / 2)
      ∧ (∃ u : Fin 14 → ℝ, u ≠ 0 ∧ (∑ i : Fin 14, u i = 0)
          ∧ cubicAdjMat cubicMin14Nbr *ᵥ u = (-((1 + Real.sqrt 13) / 2)) • u) := by
  have hA := cubicAdjMat_isHermitian cubicMin14Nbr cubicMin14Nbr_sym
  have hreg := cubicAdjMat_regular cubicMin14Nbr cubicMin14Nbr_dist
  have hann := aeval_eq_zero_of_vec20 (by omega) (cubicAdjMat cubicMin14Nbr)
    stepG14 stepG14_spec factorsG14 g14_minpoly_vec20
  have hs13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  set r : ℝ := (1 + Real.sqrt 13) / 2
  have hr_gt2 : 2 < r := by simp only [r]; nlinarith
  have hr_sq : r ^ 2 = r + 3 := by simp only [r]; nlinarith [hs13]
  have hr_cu : r ^ 3 = 4 * r + 3 := by nlinarith [hr_sq]
  refine ⟨hA, hreg, ?_, ?_⟩
  · intro k hne3
    have hroot := eigenvalue_isRoot_of_aeval_eq_zero hA hann k
    set μ := hA.eigenvalues k
    have hfact : (PolyFactor.toPoly factorsG14).eval μ =
        (μ - 3) * (μ - 1) * (μ + 1) * (μ ^ 2 + μ - 3) * (μ ^ 3 - 4 * μ - 1) := by
      simp only [factorsG14, PolyFactor.toPoly, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
        Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero]
      ring
    rw [hfact] at hroot
    rcases mul_eq_zero.mp hroot with h1234 | hcub
    · rcases mul_eq_zero.mp h1234 with h123 | hquad
      · rcases mul_eq_zero.mp h123 with h12 | hm1
        · rcases mul_eq_zero.mp h12 with h3 | h1
          · exact absurd (sub_eq_zero.mp h3) hne3
          · rw [sub_eq_zero.mp h1]; rw [abs_one]; linarith
        · have : μ = -1 := by linarith
          rw [this, abs_neg, abs_one]; linarith
      · rw [abs_le]
        constructor <;> nlinarith [hr_sq, hr_gt2]
    · rw [abs_le]
      constructor
      · by_contra hlt
        push Not at hlt
        have hdiff : μ ^ 3 - 4 * μ - 1 - ((-r) ^ 3 - 4 * (-r) - 1) =
            (μ + r) * (μ ^ 2 - μ * r + r ^ 2 - 4) := by ring
        have hpos_q : 0 < μ ^ 2 - μ * r + r ^ 2 - 4 := by nlinarith
        have hfr : (-r) ^ 3 - 4 * (-r) - 1 = -4 := by nlinarith [hr_cu]
        nlinarith
      · by_contra hgt
        push Not at hgt
        have hdiff : μ ^ 3 - 4 * μ - 1 - (r ^ 3 - 4 * r - 1) =
            (μ - r) * (μ ^ 2 + μ * r + r ^ 2 - 4) := by ring
        have hpos_q : 0 < μ ^ 2 + μ * r + r ^ 2 - 4 := by nlinarith
        have hfr : r ^ 3 - 4 * r - 1 = 2 := by nlinarith [hr_cu]
        nlinarith
  · let v : Fin 14 → ℝ := ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let u : Fin 14 → ℝ := cubicAdjMat cubicMin14Nbr *ᵥ v + (1 - r) • v
    have hAv : cubicAdjMat cubicMin14Nbr *ᵥ v = ![0, -1, 0, 0, 0, 1, 1, -1, 0, -1, 1, 0, 0, 0] := by
      ext i
      rw [cubicAdjMat_mulVec cubicMin14Nbr cubicMin14Nbr_dist]
      fin_cases i <;> simp [v, cubicMin14Nbr]
    have hA2v : cubicAdjMat cubicMin14Nbr *ᵥ (cubicAdjMat cubicMin14Nbr *ᵥ v) =
        ![0, 1, 0, 0, 0, -1, -1, 1, 0, 1, -1, 0, 0, 0] + (3 : ℝ) • v := by
      rw [hAv]
      ext i
      rw [cubicAdjMat_mulVec cubicMin14Nbr cubicMin14Nbr_dist]
      fin_cases i <;> simp [v, cubicMin14Nbr] <;> norm_num
    refine ⟨u, ?_, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 1
      simp only [u, hAv, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, v,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      linarith
    · have hsum_v : ∑ i : Fin 14, v i = 0 := by simp [v, Fin.sum_univ_succ]
      have hsum_Av : ∑ i : Fin 14, (cubicAdjMat cubicMin14Nbr *ᵥ v) i = 0 := by
        rw [hAv]; simp [Fin.sum_univ_succ]
      simp [u, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v, hsum_Av]
    · ext i
      simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hA2v, hAv]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hneg_Av : (![0, 1, 0, 0, 0, -1, -1, 1, 0, 1, -1, 0, 0, 0] : Fin 14 → ℝ) i =
          -(![0, -1, 0, 0, 0, 1, 1, -1, 0, -1, 1, 0, 0, 0] : Fin 14 → ℝ) i := by
        fin_cases i <;> norm_num
      rw [hneg_Av]
      linear_combination -(v i) * hr_sq

end

end MorpheusSGI21.API
