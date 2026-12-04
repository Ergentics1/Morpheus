module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic
public import MorpheusPC2.SpectralSNF

/-!
# Morpheus Paper #08 (`PC-II`) — Pillar 2: Nauru Graph `Y = GP(12, 5)`, Exact Spectrum, `5/5` `𝔽₂`-Elliptic Weil Splitting, Raynaud Cokernel `K(Y)` & Eisenstein Honeycomb Duality

Establishes Tier F1 Mathlib4 proofs of Theorems 4.1 (`thm:nauru_weil`), 4.2 (`thm:tropical`),
and 4.3 (`thm:eisenstein_nauru`) directly on Mathlib4's canonical `SimpleGraph`, `SimpleGraph.Iso`,
`SimpleGraph.adjMatrix`, `Matrix.charpoly`, `Polynomial ℤ`, `ZMod`, `LinearMap.range`, and `AddEquiv`:
- `nauruGraph : SimpleGraph (Fin 24)` (`3`-regular, bipartite, zero `4`-cycles, girth `6` via prime hexagon).
- Exact `24 × 24` characteristic polynomial `(nauruGraph.adjMatrix ℤ).charpoly` in `Polynomial ℤ`.
- Exact Bass–Ihara determinant identity `(1 - X^2)^12 * det(I - X A_Y + 2 X^2 I)` over `Polynomial ℤ`,
  producing Equation (4.1) directly from `nauruGraph.adjMatrix ℤ`.
- All `5/5` `𝔽₂`-elliptic curve isogeny class point counts over `ZMod 2`.
- Real Ramanujan gap inequalities `2 < √5 < 2√2`, exact `+30.90%` gap ratio
  `1 / (3 - √5) = (3 + √5)/4 > 1309/1000`, and `NEG-M24` `m = 18` trace corridor.
- Literal Mathlib4 cokernel group isomorphism of the `23 × 23` reduced Nauru Laplacian:
  `((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) ≃+ ZMod 5 × ZMod 5 × ZMod 5 × ZMod 30 × ZMod 120 × ZMod 360`
  with `Nat.card = 162,000,000 = 2^7 * 3^4 * 5^6`, plus constructive Dhar burning witness `gon(Y) ≤ 6`.
- Exact `SimpleGraph.Iso` `eisensteinHoneycombGraph ≃g nauruGraph` (`36/36` edges) and falsifier `F31`.

License: MIT.
-/

@[expose] public section

namespace MorpheusPC2.NauruSpectral

open Polynomial Matrix MorpheusPC2.SpectralSNF

/-! ### 1. Nauru Graph `Y = GP(12, 5)` as a Canonical Mathlib4 `SimpleGraph (Fin 24)` -/

/-- Decidable adjacency predicate of the Nauru graph `Y = GP(12, 5)` on `Fin 24`:
    `0..11 = u_r` (outer 12-cycle), `12..23 = v_r` (inner `{12/5}`-star), spokes `u_r ~ v_r`. -/
def nauruAdjBool (u v : Fin 24) : Bool :=
  if u.val < 12 && v.val < 12 then
    ((u.val + 1) % 12 == v.val) || ((v.val + 1) % 12 == u.val)
  else if u.val < 12 && v.val ≥ 12 then
    v.val - 12 == u.val
  else if u.val ≥ 12 && v.val < 12 then
    u.val - 12 == v.val
  else
    let ru := u.val - 12
    let rv := v.val - 12
    ((ru + 5) % 12 == rv) || ((rv + 5) % 12 == ru)

/-- The Nauru graph `Y = GP(12, 5)` as a canonical Mathlib4 `SimpleGraph (Fin 24)`. -/
def nauruGraph : SimpleGraph (Fin 24) where
  Adj u v := nauruAdjBool u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 24, nauruAdjBool u v = true → nauruAdjBool v u = true := by decide
    exact h⟩
  loopless := ⟨by
    have h : ∀ u : Fin 24, nauruAdjBool u u ≠ true := by decide
    exact h⟩

instance : DecidableRel nauruGraph.Adj := fun u v =>
  decidable_of_iff (nauruAdjBool u v = true) Iff.rfl

/-- Bipartition coloring of `Y = GP(12, 5)`. -/
def nauruColor (v : Fin 24) : Bool :=
  if v.val < 12 then v.val % 2 == 0 else (v.val - 12) % 2 == 1

private lemma card_univ_filter_fin24 (p : Fin 24 → Bool) :
    (Finset.univ.filter (fun b : Fin 24 => p b = true)).card =
      ((List.finRange 24).filter p).length := by
  have huniv : (Finset.univ : Finset (Fin 24)) = ⟨↑(List.finRange 24), List.nodup_finRange 24⟩ := by
    ext x; exact ⟨fun _ => List.mem_finRange x, fun _ => Finset.mem_univ x⟩
  rw [huniv]
  change (Multiset.filter (fun b : Fin 24 => p b = true) ↑(List.finRange 24)).card = _
  rw [Multiset.filter_coe, Multiset.coe_card]
  have hfun : (fun b : Fin 24 => decide (p b = true)) = p := by
    funext b; cases p b <;> rfl
  rw [hfun]

private lemma nauru_deg3_all :
    (List.finRange 24).all (fun v => ((List.finRange 24).filter (fun w => nauruAdjBool v w)).length == 3) = true :=
  rfl

private lemma nauru_no4_all :
    (List.finRange 24).all (fun a => (List.finRange 24).all (fun c =>
      (a == c) || (((List.finRange 24).filter (fun b => nauruAdjBool a b && nauruAdjBool b c)).length ≤ 1))) = true :=
  rfl

/-- `Y = GP(12, 5)` is `3`-regular, bipartite, has zero `4`-cycles (`≤ 1` common neighbor per
    distinct pair), and contains the length-6 prime hexagon `0--1--2--14--19--12--0` (girth `6`). -/
theorem nauruGraph_combinatorial_invariants :
    nauruGraph.IsRegularOfDegree 3 ∧
    (∀ u v : Fin 24, nauruGraph.Adj u v → nauruColor u ≠ nauruColor v) ∧
    (∀ a c : Fin 24, a ≠ c →
      (Finset.univ.filter (fun b : Fin 24 => nauruGraph.Adj a b ∧ nauruGraph.Adj b c)).card ≤ 1) ∧
    (nauruGraph.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
     nauruGraph.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
     nauruGraph.Adj ⟨2, by decide⟩ ⟨14, by decide⟩ ∧
     nauruGraph.Adj ⟨14, by decide⟩ ⟨19, by decide⟩ ∧
     nauruGraph.Adj ⟨19, by decide⟩ ⟨12, by decide⟩ ∧
     nauruGraph.Adj ⟨12, by decide⟩ ⟨0, by decide⟩) := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro v
    have hdeg : nauruGraph.degree v =
        (Finset.univ.filter (fun w : Fin 24 => nauruAdjBool v w = true)).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, nauruGraph]
    rw [hdeg, card_univ_filter_fin24]
    have hv := List.all_eq_true.mp nauru_deg3_all v (List.mem_finRange v)
    exact beq_iff_eq.mp hv
  · intro a c hac
    have hfilt : (Finset.univ.filter (fun b : Fin 24 => nauruGraph.Adj a b ∧ nauruGraph.Adj b c)) =
        Finset.univ.filter (fun b : Fin 24 => (nauruAdjBool a b && nauruAdjBool b c) = true) := by
      ext b
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, nauruGraph, Bool.and_eq_true]
    rw [hfilt, card_univ_filter_fin24]
    have ha := List.all_eq_true.mp nauru_no4_all a (List.mem_finRange a)
    have hc := List.all_eq_true.mp ha c (List.mem_finRange c)
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact hc.resolve_left hac

/-! ### 2. Exact `24 × 24` Characteristic Polynomial & Bass–Ihara Determinant (`thm:nauru_weil`) -/

private def nauruEigsList : List ℤ :=
  [3, -3, 2, 2, 2, 2, 2, 2, -2, -2, -2, -2, -2, -2, 1, 1, 1, -1, -1, -1, 0, 0, 0, 0]

private def nauruEigFn (i : Fin 24) : ℤ := nauruEigsList.getD i.val 0

private def nauruVList : List (List ℤ) := [
  [1, 1, -3, 1, 1, -2, -1, 3, 3, 1, -1, -2, 1, 3, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0],
  [1, -1, -3, 0, 1, -2, -2, 2, -3, 0, 1, 2, -2, -2, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0],
  [1, 1, -2, -1, 0, -1, -2, 0, 2, -1, 0, -1, 2, 0, -1, 1, -1, -1, -1, -1, 0, 0, 0, 1],
  [1, -1, 0, -2, -1, 0, -1, -2, 0, 2, -1, 0, -1, 2, -1, 0, 0, 1, 0, 0, -1, 0, -1, 0],
  [1, 1, 2, -2, -2, 1, 0, -3, -2, -2, 2, 1, 0, -3, 0, -1, 0, 0, 1, 0, 0, -1, 0, -1],
  [1, -1, 3, -1, -2, 1, 1, -3, 3, 1, -2, -1, 1, 3, 0, 0, -1, 0, 0, 1, 1, 0, 0, 0],
  [1, 1, 3, 0, -1, 1, 1, -2, -3, 0, 1, 1, -1, -2, -1, 1, -1, -1, -1, -1, 0, 1, 0, 0],
  [1, -1, 2, 1, 0, 1, 1, -1, 2, -1, 0, -1, 1, 1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  [1, 1, 1, 1, 1, 1, 1, 0, -1, 1, -1, 1, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1],
  [1, -1, 0, 1, 1, 1, 1, 1, 0, -1, 1, -1, 1, -1, 0, 0, -1, 0, 0, 1, -1, 0, -1, 0],
  [1, 1, -1, 1, 1, 0, 1, 2, 1, 1, -1, 0, -1, 2, -1, 1, -1, -1, -1, -1, 0, -1, 0, -1],
  [1, -1, -2, 1, 1, -1, 0, 3, -2, -1, 1, 1, 0, -3, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0],
  [1, -1, -1, 1, 0, -1, 0, 1, -1, -1, 0, 1, 0, -1, 1, -1, 1, -1, -1, -1, -1, 0, -1, 0],
  [1, 1, -1, 0, 1, -1, -1, 1, 1, 0, -1, -1, 1, 1, 1, 0, 0, 1, 0, 0, 0, -1, 0, -1],
  [1, -1, -1, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0],
  [1, 1, 0, -1, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0],
  [1, -1, 1, -1, -1, 1, 0, -1, 1, 1, -1, -1, 0, 1, 1, -1, 1, -1, -1, -1, 0, 0, 1, 0],
  [1, 1, 1, 0, -1, 0, 1, -1, -1, 0, 1, 0, -1, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  [1, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, -1, 0],
  [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, -1],
  [1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1, 1, -1, -1, -1, 1, 0, 0, 0],
  [1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0],
  [1, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0],
  [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1]
]

private def nauruWList : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
  [0, 1, -2, -2, 0, 1, 4, 1, 0, -2, -2, 1, -2, 4, -3, -2, 1, -2, 6, -2, 1, -2, -3, 4],
  [1, 0, 1, -2, -2, 0, 1, 4, 1, 0, -2, -2, 4, -2, 4, -3, -2, 1, -2, 6, -2, 1, -2, -3],
  [-2, 1, 0, 1, -2, -2, 0, 1, 4, 1, 0, -2, -3, 4, -2, 4, -3, -2, 1, -2, 6, -2, 1, -2],
  [-2, -2, 1, 0, 1, -2, -2, 0, 1, 4, 1, 0, -2, -3, 4, -2, 4, -3, -2, 1, -2, 6, -2, 1],
  [0, -2, -2, 1, 0, 1, -2, -2, 0, 1, 4, 1, 1, -2, -3, 4, -2, 4, -3, -2, 1, -2, 6, -2],
  [1, 0, -2, -2, 1, 0, 1, -2, -2, 0, 1, 4, -2, 1, -2, -3, 4, -2, 4, -3, -2, 1, -2, 6],
  [0, 1, 2, -2, 0, 1, -4, 1, 0, -2, 2, 1, -2, -4, -3, 2, 1, 2, 6, 2, 1, 2, -3, -4],
  [1, 0, 1, 2, -2, 0, 1, -4, 1, 0, -2, 2, -4, -2, -4, -3, 2, 1, 2, 6, 2, 1, 2, -3],
  [2, 1, 0, 1, 2, -2, 0, 1, -4, 1, 0, -2, -3, -4, -2, -4, -3, 2, 1, 2, 6, 2, 1, 2],
  [-2, 2, 1, 0, 1, 2, -2, 0, 1, -4, 1, 0, 2, -3, -4, -2, -4, -3, 2, 1, 2, 6, 2, 1],
  [0, -2, 2, 1, 0, 1, 2, -2, 0, 1, -4, 1, 1, 2, -3, -4, -2, -4, -3, 2, 1, 2, 6, 2],
  [1, 0, -2, 2, 1, 0, 1, 2, -2, 0, 1, -4, 2, 1, 2, -3, -4, -2, -4, -3, 2, 1, 2, 6],
  [-1, 1, -1, -3, -1, 1, -1, -3, -1, 1, -1, -3, 1, 3, 1, -1, 1, 3, 1, -1, 1, 3, 1, -1],
  [-3, -1, 1, -1, -3, -1, 1, -1, -3, -1, 1, -1, -1, 1, 3, 1, -1, 1, 3, 1, -1, 1, 3, 1],
  [-1, -3, -1, 1, -1, -3, -1, 1, -1, -3, -1, 1, 1, -1, 1, 3, 1, -1, 1, 3, 1, -1, 1, 3],
  [-1, -1, -1, 3, -1, -1, -1, 3, -1, -1, -1, 3, -1, 3, -1, -1, -1, 3, -1, -1, -1, 3, -1, -1],
  [3, -1, -1, -1, 3, -1, -1, -1, 3, -1, -1, -1, -1, -1, 3, -1, -1, -1, 3, -1, -1, -1, 3, -1],
  [-1, 3, -1, -1, -1, 3, -1, -1, -1, 3, -1, -1, -1, -1, -1, 3, -1, -1, -1, 3, -1, -1, -1, 3],
  [0, -2, 0, -2, 0, 4, 0, -2, 0, -2, 0, 4, -2, 0, 4, 0, -2, 0, -2, 0, 4, 0, -2, 0],
  [4, 0, -2, 0, -2, 0, 4, 0, -2, 0, -2, 0, 0, -2, 0, 4, 0, -2, 0, -2, 0, 4, 0, -2],
  [0, 4, 0, -2, 0, -2, 0, 4, 0, -2, 0, -2, -2, 0, -2, 0, 4, 0, -2, 0, -2, 0, 4, 0],
  [-2, 0, 4, 0, -2, 0, -2, 0, 4, 0, -2, 0, 0, -2, 0, -2, 0, 4, 0, -2, 0, -2, 0, 4]
]

private def nauruAdjLit : List (List ℤ) := [
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]
]
private def nauruDiagLit : List (List ℤ) := [
  [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
private def nauruEye24ScaledLit : List (List ℤ) := [
  [24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24]
]
private def nauruVListT : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
  [-3, -3, -2, 0, 2, 3, 3, 2, 1, 0, -1, -2, -1, -1, -1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
  [1, 0, -1, -2, -2, -1, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0],
  [1, 1, 0, -1, -2, -2, -1, 0, 1, 1, 1, 1, 0, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0],
  [-2, -2, -1, 0, 1, 1, 1, 1, 1, 1, 0, -1, -1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
  [-1, -2, -2, -1, 0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  [3, 2, 0, -2, -3, -3, -2, -1, 0, 1, 2, 3, 1, 1, 0, -1, -1, -1, 0, 0, 0, 0, 0, 1],
  [3, -3, 2, 0, -2, 3, -3, 2, -1, 0, 1, -2, -1, 1, -1, 0, 1, -1, 1, 0, 0, 0, 0, 0],
  [1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 1, -1, -1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, 0],
  [-1, 1, 0, -1, 2, -2, 1, 0, -1, 1, -1, 1, 0, -1, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0],
  [-2, 2, -1, 0, 1, -1, 1, -1, 1, -1, 0, 1, 1, -1, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0],
  [1, -2, 2, -1, 0, 1, -1, 1, -1, 1, -1, 0, 0, 1, -1, 0, 0, -1, 0, 0, 0, 0, 1, 0],
  [3, -2, 0, 2, -3, 3, -2, 1, 0, -1, 2, -3, -1, 1, 0, -1, 1, -1, 0, 0, 0, 0, 0, 1],
  [0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0],
  [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
  [0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1],
  [0, 0, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, -1, 1, 0, 0, -1, 1, 0, 0],
  [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0],
  [0, 1, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, -1, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 1],
  [0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0],
  [0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1, 0],
  [0, 0, 1, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, -1, 0, 0, 0, 1, 0, -1, 0, 0, 0, 1]
]
private def nauruWListT : List (List ℤ) := [
  [1, 1, 0, 1, -2, -2, 0, 1, 0, 1, 2, -2, 0, 1, -1, -3, -1, -1, 3, -1, 0, 4, 0, -2],
  [1, -1, 1, 0, 1, -2, -2, 0, 1, 0, 1, 2, -2, 0, 1, -1, -3, -1, -1, 3, -2, 0, 4, 0],
  [1, 1, -2, 1, 0, 1, -2, -2, 2, 1, 0, 1, 2, -2, -1, 1, -1, -1, -1, -1, 0, -2, 0, 4],
  [1, -1, -2, -2, 1, 0, 1, -2, -2, 2, 1, 0, 1, 2, -3, -1, 1, 3, -1, -1, -2, 0, -2, 0],
  [1, 1, 0, -2, -2, 1, 0, 1, 0, -2, 2, 1, 0, 1, -1, -3, -1, -1, 3, -1, 0, -2, 0, -2],
  [1, -1, 1, 0, -2, -2, 1, 0, 1, 0, -2, 2, 1, 0, 1, -1, -3, -1, -1, 3, 4, 0, -2, 0],
  [1, 1, 4, 1, 0, -2, -2, 1, -4, 1, 0, -2, 2, 1, -1, 1, -1, -1, -1, -1, 0, 4, 0, -2],
  [1, -1, 1, 4, 1, 0, -2, -2, 1, -4, 1, 0, -2, 2, -3, -1, 1, 3, -1, -1, -2, 0, 4, 0],
  [1, 1, 0, 1, 4, 1, 0, -2, 0, 1, -4, 1, 0, -2, -1, -3, -1, -1, 3, -1, 0, -2, 0, 4],
  [1, -1, -2, 0, 1, 4, 1, 0, -2, 0, 1, -4, 1, 0, 1, -1, -3, -1, -1, 3, -2, 0, -2, 0],
  [1, 1, -2, -2, 0, 1, 4, 1, 2, -2, 0, 1, -4, 1, -1, 1, -1, -1, -1, -1, 0, -2, 0, -2],
  [1, -1, 1, -2, -2, 0, 1, 4, 1, 2, -2, 0, 1, -4, -3, -1, 1, 3, -1, -1, 4, 0, -2, 0],
  [1, -1, -2, 4, -3, -2, 1, -2, -2, -4, -3, 2, 1, 2, 1, -1, 1, -1, -1, -1, -2, 0, -2, 0],
  [1, 1, 4, -2, 4, -3, -2, 1, -4, -2, -4, -3, 2, 1, 3, 1, -1, 3, -1, -1, 0, -2, 0, -2],
  [1, -1, -3, 4, -2, 4, -3, -2, -3, -4, -2, -4, -3, 2, 1, 3, 1, -1, 3, -1, 4, 0, -2, 0],
  [1, 1, -2, -3, 4, -2, 4, -3, 2, -3, -4, -2, -4, -3, -1, 1, 3, -1, -1, 3, 0, 4, 0, -2],
  [1, -1, 1, -2, -3, 4, -2, 4, 1, 2, -3, -4, -2, -4, 1, -1, 1, -1, -1, -1, -2, 0, 4, 0],
  [1, 1, -2, 1, -2, -3, 4, -2, 2, 1, 2, -3, -4, -2, 3, 1, -1, 3, -1, -1, 0, -2, 0, 4],
  [1, -1, 6, -2, 1, -2, -3, 4, 6, 2, 1, 2, -3, -4, 1, 3, 1, -1, 3, -1, -2, 0, -2, 0],
  [1, 1, -2, 6, -2, 1, -2, -3, 2, 6, 2, 1, 2, -3, -1, 1, 3, -1, -1, 3, 0, -2, 0, -2],
  [1, -1, 1, -2, 6, -2, 1, -2, 1, 2, 6, 2, 1, 2, 1, -1, 1, -1, -1, -1, 4, 0, -2, 0],
  [1, 1, -2, 1, -2, 6, -2, 1, 2, 1, 2, 6, 2, 1, 3, 1, -1, 3, -1, -1, 0, 4, 0, -2],
  [1, -1, -3, -2, 1, -2, 6, -2, -3, 2, 1, 2, 6, 2, 1, 3, 1, -1, 3, -1, -2, 0, 4, 0],
  [1, 1, 4, -3, -2, 1, -2, 6, -4, -3, 2, 1, 2, 6, -1, 1, 3, -1, -1, 3, 0, -2, 0, 4]
]
private def nauruAVLit : List (List ℤ) := [
  [3, -3, -6, 2, 2, -4, -2, 6, -6, -2, 2, 4, -2, -6, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0],
  [3, 3, -6, 0, 2, -4, -4, 4, 6, 0, -2, -4, 4, 4, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0],
  [3, -3, -4, -2, 0, -2, -4, 0, -4, 2, 0, 2, -4, 0, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0],
  [3, 3, 0, -4, -2, 0, -2, -4, 0, -4, 2, 0, 2, -4, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [3, -3, 4, -4, -4, 2, 0, -6, 4, 4, -4, -2, 0, 6, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0],
  [3, 3, 6, -2, -4, 2, 2, -6, -6, -2, 4, 2, -2, -6, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0],
  [3, -3, 6, 0, -2, 2, 2, -4, 6, 0, -2, -2, 2, 4, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0],
  [3, 3, 4, 2, 0, 2, 2, -2, -4, 2, 0, 2, -2, -2, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [3, -3, 2, 2, 2, 2, 2, 0, 2, -2, 2, -2, 2, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0],
  [3, 3, 0, 2, 2, 2, 2, 2, 0, 2, -2, 2, -2, 2, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0],
  [3, -3, -2, 2, 2, 0, 2, 4, -2, -2, 2, 0, 2, -4, -1, 1, -1, 1, 1, 1, 0, 0, 0, 0],
  [3, 3, -4, 2, 2, -2, 0, 6, 4, 2, -2, -2, 0, 6, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [3, 3, -2, 2, 0, -2, 0, 2, 2, 2, 0, -2, 0, 2, 1, -1, 1, 1, 1, 1, 0, 0, 0, 0],
  [3, -3, -2, 0, 2, -2, -2, 2, -2, 0, 2, 2, -2, -2, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [3, 3, -2, 0, 0, 0, -2, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [3, -3, 0, -2, 0, 0, 0, -2, 0, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [3, 3, 2, -2, -2, 2, 0, -2, -2, -2, 2, 2, 0, -2, 1, -1, 1, 1, 1, 1, 0, 0, 0, 0],
  [3, -3, 2, 0, -2, 0, 2, -2, 2, 0, -2, 0, 2, 2, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [3, 3, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [3, -3, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
  [3, 3, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, -1, 1, 1, 1, 1, 0, 0, 0, 0],
  [3, -3, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [3, 3, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
  [3, -3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, -2, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0]
]

private lemma nauruAdj_eq_ofListMat :
    nauruGraph.adjMatrix ℤ = ofListMat 24 nauruAdjLit := by
  have hmk : mkListMat 24 (fun i j => if nauruAdjBool i j then (1 : ℤ) else 0) = nauruAdjLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  simp only [nauruGraph, Matrix.of_apply]
  by_cases h : nauruAdjBool i j = true <;> simp [h]

private lemma nauruDiag_eq_ofListMat :
    Matrix.diagonal nauruEigFn = ofListMat 24 nauruDiagLit := by
  have hmk : mkListMat 24 (fun i j => if i = j then nauruEigFn i else 0) = nauruDiagLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.diagonal_apply]

private lemma nauruEye24Scaled_eq :
    (24 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) = ofListMat 24 nauruEye24ScaledLit := by
  have hmk : mkListMat 24 (fun i j => if i = j then (24 : ℤ) else 0) = nauruEye24ScaledLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.one_apply]

private lemma nauru_AV_eq_VD :
    nauruGraph.adjMatrix ℤ * ofListMat 24 nauruVList =
      ofListMat 24 nauruVList * Matrix.diagonal nauruEigFn := by
  rw [nauruAdj_eq_ofListMat, nauruDiag_eq_ofListMat]
  have hL : ofListMat 24 nauruAdjLit * ofListMat 24 nauruVList = ofListMat 24 nauruAVLit :=
    ofListMat_mul_eq_of_listMulT 24 nauruAdjLit nauruVList nauruVListT nauruAVLit rfl rfl rfl rfl
  have hR : ofListMat 24 nauruVList * ofListMat 24 nauruDiagLit = ofListMat 24 nauruAVLit :=
    ofListMat_mul_eq_of_listMulT 24 nauruVList nauruDiagLit nauruDiagLit nauruAVLit rfl rfl rfl rfl
  rw [hL, hR]

private lemma nauru_VW_eq_24 :
    ofListMat 24 nauruVList * ofListMat 24 nauruWList =
      (24 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
  rw [nauruEye24Scaled_eq]
  exact ofListMat_mul_eq_of_listMulT 24 nauruVList nauruWList nauruWListT nauruEye24ScaledLit
    rfl rfl rfl rfl

private lemma nauru_WV_eq_24 :
    ofListMat 24 nauruWList * ofListMat 24 nauruVList =
      (24 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
  rw [nauruEye24Scaled_eq]
  exact ofListMat_mul_eq_of_listMulT 24 nauruWList nauruVList nauruVListT nauruEye24ScaledLit
    rfl rfl rfl rfl

/-- Theorem 4.1 (`thm:nauru_weil`, exact spectrum): The characteristic polynomial of the
    `24 × 24` Nauru adjacency matrix over `ℤ` factors completely into linear factors
    `(X - 3)(X + 3)(X - 2)^6(X + 2)^6(X - 1)^3(X + 1)^3 X^4`. -/
theorem nauruGraph_charpoly :
    (nauruGraph.adjMatrix ℤ).charpoly =
      (X - C 3) * (X + C 3) * (X - C 2) ^ 6 * (X + C 2) ^ 6 *
      (X - C 1) ^ 3 * (X + C 1) ^ 3 * X ^ 4 := by
  rw [charpoly_eq_of_scaled_similarity (nauruGraph.adjMatrix ℤ) (Matrix.diagonal nauruEigFn)
    (ofListMat 24 nauruVList) (ofListMat 24 nauruWList) 24 (by decide)
    nauru_AV_eq_VD nauru_VW_eq_24 nauru_WV_eq_24]
  rw [Matrix.charpoly_diagonal]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, nauruEigFn, nauruEigsList,
    List.getD, Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, map_neg, map_zero, map_one, map_ofNat, sub_neg_eq_add, sub_zero, mul_one]
  generalize (X - 3 : ℤ[X]) = p3m
  generalize (X + 3 : ℤ[X]) = p3p
  generalize (X - 2 : ℤ[X]) = p2m
  generalize (X + 2 : ℤ[X]) = p2p
  generalize (X - 1 : ℤ[X]) = p1m
  generalize (X + 1 : ℤ[X]) = p1p
  generalize (X : ℤ[X]) = px
  ring

/-- Theorem 4.1 (`thm:nauru_weil`, Equation (4.1) Bass–Ihara factorization):
    Directly from `nauruGraph.adjMatrix ℤ`, the Bass–Ihara polynomial `(1 - X^2)^12 * det(I - X A_Y + 2 X^2 I)`
    factors completely into quadratic `𝔽₂`-elliptic Weil polynomials hitting all `5/5` classes
    `a_2 ∈ {+2, +1, 0, -1, -2}` with zero higher-genus factors! -/
theorem nauruGraph_ihara_weil_splitting :
    (1 - X ^ 2) ^ 12 * (iharaMatrix (2 : ℤ) (nauruGraph.adjMatrix ℤ)).det =
      (1 - X ^ 2) ^ 13 * (1 - C 4 * X ^ 2) * (1 + C 2 * X ^ 2) ^ 4 *
      (1 - X + C 2 * X ^ 2) ^ 3 * (1 + X + C 2 * X ^ 2) ^ 3 *
      (1 - C 2 * X + C 2 * X ^ 2) ^ 6 * (1 + C 2 * X + C 2 * X ^ 2) ^ 6 := by
  rw [ihara_det_eq_of_scaled_similarity 2 (nauruGraph.adjMatrix ℤ) (Matrix.diagonal nauruEigFn)
    (ofListMat 24 nauruVList) (ofListMat 24 nauruWList) 24 (by decide)
    nauru_AV_eq_VD nauru_VW_eq_24 nauru_WV_eq_24]
  rw [ihara_det_diagonal]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, nauruEigFn, nauruEigsList,
    List.getD, Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, map_neg, map_zero, map_one, map_ofNat, neg_mul, sub_neg_eq_add,
    zero_mul, sub_zero, one_mul, mul_one]
  have h3 : (1 - 3 * X + 2 * X ^ 2 : ℤ[X]) * (1 + 3 * X + 2 * X ^ 2) =
      (1 - X ^ 2) * (1 - 4 * X ^ 2) := by ring
  rw [← mul_assoc (1 - 3 * X + 2 * X ^ 2), h3]
  generalize (1 - X ^ 2 : ℤ[X]) = q0
  generalize (1 - 4 * X ^ 2 : ℤ[X]) = q4
  generalize (1 + 2 * X ^ 2 : ℤ[X]) = qz
  generalize (1 - X + 2 * X ^ 2 : ℤ[X]) = q1m
  generalize (1 + X + 2 * X ^ 2 : ℤ[X]) = q1p
  generalize (1 - 2 * X + 2 * X ^ 2 : ℤ[X]) = q2m
  generalize (1 + 2 * X + 2 * X ^ 2 : ℤ[X]) = q2p
  ring

/-- The five canonical smooth Weierstrass elliptic curves over `𝔽₂ = ZMod 2`
    (Paper #08 Table 1, `#E(𝔽₂) ∈ {1, 2, 3, 4, 5}`, Frobenius traces `a₂ = 3 - #E(𝔽₂)`). -/
def f2EllipticCurve : Fin 5 → WeierstrassCurve (ZMod 2)
  | ⟨0, _⟩ => ⟨0, 0, 1, 1, 1⟩
  | ⟨1, _⟩ => ⟨1, 1, 0, 0, 1⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0, 0⟩
  | ⟨3, _⟩ => ⟨1, 0, 0, 0, 1⟩
  | ⟨4, _⟩ => ⟨0, 0, 1, 1, 0⟩

private lemma zmod2_isUnit_iff (x : ZMod 2) : IsUnit x ↔ x = 1 := by
  rw [isUnit_iff_ne_zero]
  revert x; decide

private lemma zmod2_units_eq_one (u : (ZMod 2)ˣ) : u = 1 := by
  apply Units.ext
  have hu : IsUnit (u : ZMod 2) := u.isUnit
  exact (zmod2_isUnit_iff _).mp hu

private lemma natCard_affine_point_eq_of_isElliptic
    (W : WeierstrassCurve (ZMod 2)) [W.IsElliptic] :
    Nat.card W.toAffine.Point =
      1 + Fintype.card {p : ZMod 2 × ZMod 2 //
        p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 =
          p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆} := by
  let e : W.toAffine.Point ≃
      Option {p : ZMod 2 × ZMod 2 //
        p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 =
          p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆} :=
    { toFun := fun P => match P with
        | .zero => none
        | .some x y h =>
            some ⟨(x, y), (W.toAffine.equation_iff x y).mp
              ((W.toAffine.equation_iff_nonsingular).mpr h)⟩
      invFun := fun o => match o with
        | none => .zero
        | some ⟨⟨x, y⟩, h⟩ =>
            .some x y ((W.toAffine.equation_iff_nonsingular).mp
              ((W.toAffine.equation_iff x y).mpr h))
      left_inv := fun P => by cases P <;> rfl
      right_inv := fun o => by cases o <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, add_comm]

private abbrev wcEq5 (W₁ W₂ : WeierstrassCurve (ZMod 2)) : Prop :=
  W₁.a₁ = W₂.a₁ ∧ W₁.a₂ = W₂.a₂ ∧ W₁.a₃ = W₂.a₃ ∧ W₁.a₄ = W₂.a₄ ∧ W₁.a₆ = W₂.a₆

private lemma wcEq5_iff (W₁ W₂ : WeierstrassCurve (ZMod 2)) : wcEq5 W₁ W₂ ↔ W₁ = W₂ := by
  cases W₁; cases W₂; simp [wcEq5]

private lemma f2_weierstrass_exhaust_tuple :
    ∀ a₁ a₂ a₃ a₄ a₆ : ZMod 2,
      (WeierstrassCurve.mk a₁ a₂ a₃ a₄ a₆).Δ = 1 →
      ∃ (k : Fin 5) (r s t : ZMod 2),
        wcEq5 ((WeierstrassCurve.VariableChange.mk (1 : (ZMod 2)ˣ) r s t) •
          (WeierstrassCurve.mk a₁ a₂ a₃ a₄ a₆)) (f2EllipticCurve k) := by
  decide

private lemma f2_weierstrass_distinct_tuple :
    ∀ (j k : Fin 5) (r s t : ZMod 2),
      wcEq5 ((WeierstrassCurve.VariableChange.mk (1 : (ZMod 2)ˣ) r s t) •
        f2EllipticCurve j) (f2EllipticCurve k) → j = k := by
  decide

/-- Table 1 of Paper #08 — Complete classification of smooth Weierstrass elliptic curves over `𝔽₂`:
    (1) All five explicit `WeierstrassCurve (ZMod 2)` equations satisfy `IsElliptic` (`IsUnit Δ`),
    (2) Their Mathlib4 affine+infinity `Point` groups have exact cardinalities `1, 2, 3, 4, 5`
        (Frobenius traces `a₂ = 3 - #E(𝔽₂) ∈ {+2, +1, 0, -1, -2}` matching the 5 Weil factors),
    (3) Every smooth `W : WeierstrassCurve (ZMod 2)` (`W.IsElliptic`) is `𝔽₂`-isomorphic via a
        `WeierstrassCurve.VariableChange (ZMod 2)` to one of these exact five models,
    (4) The five models are pairwise non-isomorphic over `𝔽₂`, and
    (5) Every smooth Weierstrass elliptic curve over `𝔽₂` satisfies `1 ≤ #E(𝔽₂) ≤ 5`. -/
theorem f2_elliptic_five_isogeny_classes :
    (∀ k : Fin 5, (f2EllipticCurve k).IsElliptic) ∧
    (∀ k : Fin 5, Nat.card (f2EllipticCurve k).toAffine.Point = k.val + 1) ∧
    (∀ W : WeierstrassCurve (ZMod 2), W.IsElliptic →
      ∃ (k : Fin 5) (C : WeierstrassCurve.VariableChange (ZMod 2)),
        C • W = f2EllipticCurve k) ∧
    (∀ (j k : Fin 5) (C : WeierstrassCurve.VariableChange (ZMod 2)),
      C • f2EllipticCurve j = f2EllipticCurve k → j = k) ∧
    (∀ W : WeierstrassCurve (ZMod 2), W.IsElliptic →
      1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 5) := by
  have hell : ∀ k : Fin 5, (f2EllipticCurve k).IsElliptic := by
    intro k
    refine ⟨(zmod2_isUnit_iff _).mpr ?_⟩
    revert k; decide
  have hcard : ∀ k : Fin 5, Nat.card (f2EllipticCurve k).toAffine.Point = k.val + 1 := by
    intro k
    rw [@natCard_affine_point_eq_of_isElliptic (f2EllipticCurve k) (hell k)]
    revert k; decide
  have hexh : ∀ W : WeierstrassCurve (ZMod 2), W.IsElliptic →
      ∃ (k : Fin 5) (C : WeierstrassCurve.VariableChange (ZMod 2)),
        C • W = f2EllipticCurve k := by
    rintro ⟨a₁, a₂, a₃, a₄, a₆⟩ hW
    have hΔ : (WeierstrassCurve.mk a₁ a₂ a₃ a₄ a₆).Δ = 1 :=
      (zmod2_isUnit_iff _).mp hW.isUnit
    rcases f2_weierstrass_exhaust_tuple a₁ a₂ a₃ a₄ a₆ hΔ with ⟨k, r, s, t, hEq⟩
    exact ⟨k, ⟨1, r, s, t⟩, (wcEq5_iff _ _).mp hEq⟩
  have hdist : ∀ (j k : Fin 5) (C : WeierstrassCurve.VariableChange (ZMod 2)),
      C • f2EllipticCurve j = f2EllipticCurve k → j = k := by
    rintro j k ⟨u, r, s, t⟩ hEq
    rw [zmod2_units_eq_one u] at hEq
    exact f2_weierstrass_distinct_tuple j k r s t ((wcEq5_iff _ _).mpr hEq)
  have hbound : ∀ W : WeierstrassCurve (ZMod 2), W.IsElliptic →
      1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 5 := by
    intro W hW
    rw [@natCard_affine_point_eq_of_isElliptic W hW]
    have hle : Fintype.card {p : ZMod 2 × ZMod 2 //
        p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 =
          p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆} ≤ 4 := by
      calc Fintype.card {p : ZMod 2 × ZMod 2 // _}
          ≤ Fintype.card (ZMod 2 × ZMod 2) := Fintype.card_subtype_le _
        _ = 4 := by decide
    omega
  exact ⟨hell, hcard, hexh, hdist, hbound⟩

/-- The three free bipartition-swapping involutions `g_c : u_r ↔ v_{(5r + c) mod 12}`
    (`c ∈ {2, 6, 10}`) identifying `Y = GP(12, 5)` as the bipartite double of `G_12`. -/
def nauruInvG (c : ℕ) (v : Fin 24) : Fin 24 :=
  if v.val < 12 then
    ⟨12 + (5 * v.val + c) % 12, by omega⟩
  else
    ⟨(5 * (v.val - 12) + c) % 12, by omega⟩

theorem nauru_three_free_involutions :
    ∀ c ∈ ([2, 6, 10] : List ℕ),
      (∀ v : Fin 24, nauruInvG c (nauruInvG c v) = v) ∧
      (∀ v : Fin 24, nauruInvG c v ≠ v) ∧
      (∀ v : Fin 24, nauruColor (nauruInvG c v) ≠ nauruColor v) ∧
      (∀ u v : Fin 24, nauruGraph.Adj u v ↔ nauruGraph.Adj (nauruInvG c u) (nauruInvG c v)) := by
  decide

/-- Real Ramanujan spectral gap inequalities (`2 < √5 < 2√2`), exact `+30.90%` gap transfer
    `1 / (3 - √5) = (3 + √5)/4 > 1309/1000`, and `NEG-M24` `m = 18` Ramanujan trace corridor. -/
theorem nauru_real_ramanujan_gap_and_corridor :
    (2 : ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < 2 * Real.sqrt 2 ∧
    (1 : ℝ) / (3 - Real.sqrt 5) = (3 + Real.sqrt 5) / 4 ∧
    (1309 / 1000 : ℝ) < (3 + Real.sqrt 5) / 4 ∧
    (2 * 2 ^ 18 + 26 - 44 * 2 ^ 9 = 501786 ∧
     2 * 2 ^ 18 + 26 + 44 * 2 ^ 9 = 546842 ∧
     18 * 28560 + 144 = 514224 ∧
     501786 ≤ 514224 ∧ 514224 ≤ 546842 ∧ 546842 < 18 * 31824 + 144) := by
  have h5pos : (0 : ℝ) ≤ 5 := by norm_num
  have h2pos : (0 : ℝ) ≤ 2 := by norm_num
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2pos
  have hlt1 : (2 : ℝ) < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt2 : Real.sqrt 5 < 2 * Real.sqrt 2 := by
    have h8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
      have : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
      rw [← Real.sqrt_sq this, mul_pow, hsq2]; norm_num
    rw [h8]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3ne : (3 : ℝ) - Real.sqrt 5 ≠ 0 := by
    have hlt3 : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨hlt1, hlt2, ?_, ?_, by decide⟩
  · field_simp
    nlinarith [hsq5]
  · have h559 : (559 / 250 : ℝ) < Real.sqrt 5 := by
      have : (559 / 250 : ℝ) = Real.sqrt ((559 / 250 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [this]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith

/-! ### 3. Theorem 4.2 (`thm:tropical`): Literal Mathlib4 Cokernel `K(Y)` & Prime-Hexagon Gonality -/

/-- The `23 × 23` reduced graph Laplacian `L̃_Y = (3I - A_Y)_{1..23, 1..23}` of Nauru `Y`. -/
def nauruReducedLaplacian : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j =>
    if i = j then 3 else -(nauruGraph.adjMatrix ℤ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)

/-- Exact Smith Normal Form invariant factors of `nauruReducedLaplacian`: `[1^17, 5, 5, 5, 30, 120, 360]`. -/
def nauruSnfDiag (i : Fin 23) : ℕ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 5, 30, 120, 360] : List ℕ).getD i.val 1

private def snfUYList : List (List ℤ) := [
  [-25, -6, -5, 12, 8, 7, 0, 8, -16, 2, 1, 26, -9, 12, 2, -1, 5, 0, 46, 0, -2, 5, 0],
  [19, 4, -6, -32, -16, -6, -11, 0, 34, -7, -2, -55, 5, 0, -4, 2, -10, 0, -15, 0, 12, -10, 0],
  [-14, 6, 9, 2, -2, 1, 27, 5, 11, 2, -1, -15, -14, -4, -2, 4, -8, 0, -10, 0, -1, -5, 0],
  [16, 2, 5, 2, 0, -3, -4, -7, -3, -1, 0, -1, 4, -12, 0, 0, 0, 0, -36, 0, -4, 0, 0],
  [-29, -15, -20, 7, 6, 19, -2, 16, 9, -1, 0, -14, -37, -13, 0, 0, -6, 0, -7, 0, -6, -1, 0],
  [-52, 15, -11, -46, -56, -61, -129, -38, 17, -21, -7, -139, 61, 108, -14, 7, -61, 0, 267, 0, 44, -35, 0],
  [-64, -60, -43, -7, 40, 39, 54, 84, 71, -6, 5, 79, -18, -4, 16, 11, 105, -1, -10, 0, 40, 37, 6],
  [-84, 11, 65, -32, 42, 54, 120, 92, 19, -13, 1, 130, -91, 40, 10, 22, 99, -3, 72, -2, 27, 20, 5],
  [56, 18, 25, 14, -14, -43, -55, -59, -34, -2, -1, -9, 67, 0, -2, -2, -15, 0, -31, 0, -5, -5, 0],
  [39, 6, -2, -21, -16, -14, -35, -10, -5, -15, -2, -57, 25, 13, -4, 1, -16, 0, 14, 0, 10, -10, 0],
  [0, 8, -4, -45, -48, -54, -113, -47, 41, -18, -6, -131, 54, 28, -12, 6, -45, 0, 50, 0, 25, -30, 0],
  [-56, 0, -2, -2, -32, -54, -129, -50, -14, -12, -4, -66, 54, 58, -8, 4, -40, 0, 157, 0, 16, -20, 0],
  [13, 3, -1, -15, -8, -4, -4, -2, 17, -3, -1, -27, 4, -3, -2, 1, -5, 0, -17, 0, 5, -5, 0],
  [38, 6, 7, 1, 5, 4, 23, -1, -8, 2, 1, 18, 7, -12, 2, -2, 9, 0, -45, 0, -4, 5, 0],
  [19, 1, -14, -37, 0, 27, 62, 42, 34, -2, 0, -22, -23, 8, 0, -1, 9, 0, 10, 0, 15, 0, 0],
  [0, 4, -2, -17, -16, -16, -32, -12, 14, -6, -2, -44, 16, 14, -4, 2, -15, 0, 28, 0, 10, -10, 0],
  [-4, 3, -5, 2, 13, 21, 47, 31, -33, 2, 2, 42, -6, 45, 4, -4, 13, 0, 119, 0, 8, 10, 0],
  [227, 23, -68, -129, -44, 80, 142, 65, 103, -7, -3, -229, -87, -95, -18, -35, -83, 2, -279, 0, -14, -36, -12],
  [-123, 53, -55, -254, -152, -49, -144, 55, 141, -73, -20, -437, 8, 322, -44, 5, -148, -1, 772, -2, 151, -105, -7],
  [-259, -70, 7, 117, 117, 74, 97, 108, -63, 21, 11, 338, -92, 42, 34, 27, 160, -2, 204, 0, 2, 75, 12],
  [547, -81, 59, 150, 423, 579, 1315, 480, 125, 147, 51, 932, -588, -849, 108, -32, 540, -1, -2214, 0, -252, 265, 6],
  [333, -74, -239, -184, 101, 390, 585, 352, 349, 62, 17, 10, -487, -436, 21, -54, 97, 4, -1027, 2, -87, 60, -11],
  [4153, 1443, -776, 216, -2207, -1629, -3848, -3408, -3143, 99, -128, -5105, 2016, 592, -747, -1409, -5208, 88, 1773, 7, -1440, -1472, -483]
]

private def snfUYinvList : List (List ℤ) := [
  [13, -4, 2, 4, -5, 20, 2, 5, 6, -3, -4, -1, 33, 10, 7, -59, -16, 9, -5, 4, -2, 0, 0],
  [-47, 20, -7, -29, 18, -68, -7, -17, -21, 12, 26, -2, -99, -44, -33, 162, 64, -32, 17, -15, 7, 0, 0],
  [27, -6, 1, 10, 7, 11, 2, 5, -7, -2, -8, 11, 75, 17, 25, -85, -11, -3, -5, -8, -2, 0, 0],
  [2, 7, -3, -10, 16, -29, -4, -9, -16, 9, 7, 19, 30, -8, 4, -8, 23, -24, 9, -15, 4, 0, 0],
  [-21, -36, 19, 16, -90, 226, 35, 79, 84, -70, -19, -131, -186, 14, -50, -13, -97, 160, -79, 77, -27, 0, 0],
  [7, 0, -6, -19, 39, -29, -1, -3, -45, 5, 12, 39, 23, -21, 10, 33, 63, -41, 3, -41, 7, 0, 0],
  [0, 6, 1, 7, -6, 10, -1, -2, 8, 1, -3, 6, -25, 8, 3, -19, -15, 4, 2, 6, 1, 0, 0],
  [-3, 0, 0, 3, -1, -29, 0, 0, 1, 0, -2, -30, 42, 2, 3, 9, -4, 1, 0, 4, -6, 0, 0],
  [3, 11, 5, 27, -32, 59, -1, -1, 39, -1, -14, 11, -74, 34, 8, -95, -70, 30, 1, 31, 1, 0, 0],
  [-1, -35, -13, -63, 53, -134, -14, -33, -58, 32, 34, 38, 195, -67, -34, 154, 123, -81, 33, -48, 14, 0, 0],
  [-8, 15, -2, -8, -101, -220, -53, -116, 140, 82, 33, -98, 301, -8, -126, 8, -113, 0, 114, 136, 7, -2, 0],
  [21, -10, 9, 21, -12, 80, 24, 54, 4, -44, -20, -81, 21, 23, 26, -72, -31, 60, -54, 6, -24, 0, 0],
  [-11, 8, 0, 2, -4, 4, 0, 0, 4, -1, 2, -5, -51, 0, -3, 13, -4, 4, 0, 4, 0, 0, 0],
  [-16, -10, 1, 26, -53, 27, -20, -44, 69, 31, -20, 72, -103, 28, -29, 28, -87, 13, 44, 57, 20, 0, 0],
  [-81, 109, 12, 100, -3, -284, 24, 54, -2, -47, -58, -412, 256, 92, 126, -73, -98, 51, -53, 36, -99, 1, 0],
  [5, -19, 0, -8, -3, 1, 0, 0, 2, 1, 4, -5, 46, -4, -10, 4, 3, 3, 0, 3, 0, 0, 0],
  [-52, 35, -21, -64, 38, -193, -52, -117, -22, 97, 53, 173, -32, -66, -62, 155, 95, -142, 117, -25, 52, 0, 0],
  [-65, -52, 5, -20, 15, -752, 24, 53, -29, -38, -749, -201, -201, -33, -36, -25, 38, 77, -65, -348, -205, 30, -12],
  [4, 10, -1, -5, 10, -10, -1, -2, -10, 3, 7, 7, 13, -2, 7, -37, 11, -12, 2, -10, 1, 0, 0],
  [-8, 97, -1, -29, -6, 1084, 0, 0, 5, 1, 763, 416, -146, -5, 12, 21, 22, -45, 14, 335, 246, -31, 13],
  [57, -65, 11, -30, 63, 90, 74, 163, -108, -126, -6, -246, 268, -41, 46, 26, 128, 85, -163, -81, -68, 0, 0],
  [52, -25, -10, 17, 31, 72, -24, -54, -24, 45, -2, 268, -155, 18, 29, -17, 11, -80, 54, -41, 54, 0, 0],
  [63, 7, -7, 47, -7, -149, -41, -90, 34, 69, -141, 191, -66, 46, 21, -93, -74, -66, 87, -42, 16, 4, -2]
]

private def snfVYList : List (List ℤ) := [
  [-29, 29, 0, 1, 0, 0, 0, 0, 0, 0, -16, 17, -7, 1, 2, 2, -1, -3, 1, 19, 19, -1, 41],
  [-50, 41, -2, -2, 5, -30, -2, -5, -6, 3, -7, 4, -1, -8, -3, 63, 14, -51, 27, 36, 34, -49, 108],
  [-42, 56, 0, 17, 7, -18, 0, 0, -7, 0, 4, -10, 80, 17, 29, -12, -10, -50, 5, 103, -30, -166, 275],
  [-34, 29, 0, 0, 0, -63, 0, 0, 0, 0, -65, -2, 46, -1, -2, 1, 0, 11, -3, -58, -394, 184, -192],
  [-50, 18, 3, -5, -24, -24, 4, 9, 24, -9, -88, -5, -69, -8, -31, 25, -16, 178, -50, -18, -499, 311, -343],
  [-45, 22, -1, -10, 6, -150, 1, 2, -8, -1, -171, 13, -47, -14, -15, 15, 18, 23, -22, -349, -996, 711, -828],
  [-37, 37, 0, 0, 0, -3, 0, 0, 0, 0, -37, 34, -7, 0, 0, 0, 0, 0, 0, -5, -2, 50, -13],
  [-38, 55, 0, 3, 0, 138, 0, 0, 0, 0, 91, 62, 40, 6, 12, 4, -3, -43, 12, 302, 988, -592, 792],
  [-19, 26, 0, 0, 0, 26, 0, 0, 0, 0, 9, 21, 98, 1, 2, -1, 0, -12, 3, 108, 219, -193, 257],
  [-20, 17, -9, -21, 14, -117, -24, -54, -6, 44, 0, 66, 166, -23, -25, 68, 33, -309, 269, 7, 536, -65, 60],
  [-11, 15, -5, -6, -33, -209, -34, -75, 54, 56, -70, 7, 168, -8, -58, 15, -38, -142, 364, 106, -94, 218, -397],
  [-19, 19, 0, 0, 0, -4, 0, 0, 0, 0, -19, 15, 4, 0, 0, 0, 0, 0, 0, 0, -15, 23, -4],
  [-50, 50, 0, 1, 0, 10, 0, 0, 0, 0, -37, 48, -53, 1, 2, 2, -1, -3, 1, 1, 83, 46, 15],
  [-32, 18, 1, 5, -10, -4, 1, 2, 10, -3, -35, 7, 23, 2, -7, 37, -11, 60, -10, 61, -97, 20, 8],
  [-69, 104, 1, 43, 9, 28, 0, 0, -8, -1, 92, -43, 120, 43, 67, -15, -33, -95, 16, 371, 330, -633, 909],
  [-12, 6, 0, -2, 1, -118, 0, 0, -1, 0, -118, -10, 97, -4, -8, -2, 3, 25, -9, -184, -773, 407, -508],
  [-50, 39, -9, -21, 12, -85, -24, -54, -4, 44, -9, 105, -20, -23, -26, 72, 31, -300, 270, -32, 703, 38, -9],
  [-55, 11, 0, -6, 3, -394, 0, 0, -3, 1, -400, -29, -88, -13, -24, -13, 7, 96, -31, -819, -2697, 1772, -2128],
  [-28, 28, 0, 0, 0, -7, 0, 0, 0, 0, -28, 21, 11, 0, 0, 0, 0, 0, 0, 2, -28, 31, -3],
  [-55, 102, 0, 6, 1, 420, 0, 0, -1, 0, 303, 161, -13, 15, 31, 4, -5, -122, 33, 783, 2927, -1633, 2132],
  [-2, -5, 4, -9, 18, -2, 25, 55, -33, -43, -50, -76, 162, -14, 11, 20, 40, 166, -277, -140, -897, 78, -81],
  [-29, 45, -9, 6, 22, -34, -24, -54, -14, 44, 27, 132, 37, 5, 15, 36, 14, -368, 275, 47, 1063, -220, 320],
  [-5, 13, -4, 11, -12, -290, -25, -55, 28, 42, -243, 53, 37, 7, -23, -31, -34, -117, 253, -369, -1028, 959, -1251]
]

private def snfVYinvList : List (List ℤ) := [
  [-60, 0, -23, 34, 0, 13, -61, 40, -56, 16, 1, 27, -2, -2, 6, -13, -24, 2, 100, -1, -1, 6, 0],
  [48, -1, 14, -76, 0, 9, -12, -23, 97, -43, 1, -140, -4, -1, 4, 26, 51, 1, 21, -1, 0, -9, 0],
  [-34, 27, 21, -5, -1, -22, 85, -23, 27, 1, -5, -27, -28, -7, -10, 11, -2, 13, -38, 11, -14, -7, -3],
  [42, -3, 11, 1, 1, -5, 34, -14, 3, 0, 1, 33, -4, 2, -5, 2, 1, -1, -91, 3, 3, 1, 0],
  [-35, 17, -52, 35, -2, 53, -34, 41, 18, -11, 1, -29, -82, -11, 21, -1, -9, 18, 8, 21, -14, 4, 0],
  [-232, 0, 12, -78, 0, 2, -555, -2, 66, -38, 0, -623, 235, -2, 4, 23, 47, 0, 961, -9, 0, -9, 0],
  [-114, -69, -78, -29, -17, 24, 49, 127, 95, -131, 15, 142, 11, 18, 54, -6, 159, -30, -159, -82, 42, -4, 3],
  [-172, 12, 206, -225, 5, 3, 142, 139, -49, -79, 11, 219, -184, 10, -53, 66, 105, 23, -74, -17, 0, -36, -5],
  [83, -27, 45, 33, 2, -60, -32, -88, -36, 34, -1, 19, 145, 18, -26, -15, -17, -24, -29, -6, 21, 4, 3],
  [86, -32, 13, -46, 3, 9, -95, 10, 0, -28, 9, -169, 36, 9, 0, 14, 35, -11, 121, -11, 21, 5, 1],
  [-62, 0, 37, -89, 0, -1, -288, -69, 163, -59, 0, -398, 162, 1, -2, 38, 74, 0, 366, 5, 0, -15, 0],
  [-222, 0, 4, 24, 0, -1, -440, -7, 4, 2, 0, -315, 218, 1, -2, -2, -2, 0, 608, 4, 0, 0, 0],
  [32, 0, 11, -37, 0, 0, 11, -19, 51, -20, 0, -59, -1, 0, 0, 13, 25, 0, -17, 0, 0, -5, 0],
  [101, -15, 12, -7, 1, -16, 111, -18, -21, 8, 1, 90, -17, 7, -6, -3, -1, -11, -164, -8, 10, 2, 1],
  [79, -10, -6, -96, 1, 19, 107, 30, 47, -40, 2, -85, -88, -2, 14, 19, 49, -4, -18, -19, 4, -7, 1],
  [-20, 0, 11, -35, 0, 0, -96, -18, 50, -20, 0, -145, 48, 0, 0, 13, 25, 0, 146, 0, 0, -5, 0],
  [-9, -27, -24, 2, 3, 3, -30, 79, -140, 27, 4, -6, -14, 5, 7, -22, -26, -15, 223, -29, 16, 11, 2],
  [149, 1, -16, -48, 0, 28, 112, -10, 53, -17, 2, -65, -98, -3, 10, 10, 12, 5, -131, 8, -3, 0, 0],
  [-86, 3, 16, -112, -1, 30, -242, 34, 58, -47, 4, -387, 30, -2, 6, 25, 50, 9, 515, -5, -3, -10, -1],
  [-123, 0, -12, 40, 0, 2, -19, 58, -64, 8, 0, 130, -3, -2, 4, -10, -10, 0, 27, -10, 0, 2, 0],
  [77, 0, 0, 0, 0, 0, 170, 0, 0, 0, 0, 149, -77, 0, 0, 0, 0, 0, -268, 0, 0, 0, 0],
  [13, 1, -4, -3, 0, 4, 17, 1, 6, -2, 0, 8, -15, -1, 2, 1, 1, 1, -27, 1, -1, 0, 0],
  [25, 1, -9, 14, 0, 3, -23, -9, -13, 14, 0, -33, 5, 0, 0, -7, -19, 1, 38, 6, -1, 4, 0]
]

private def nauruLapLit : List (List ℤ) := [
  [3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, -1, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, -1, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0, -1],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 3, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 3, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 3, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 3, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 3]
]
private def eye23Lit : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
]
private def nauruSnfDiagLit : List (List ℤ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 360]
]
private def snfUYListT : List (List ℤ) := [
  [-25, 19, -14, 16, -29, -52, -64, -84, 56, 39, 0, -56, 13, 38, 19, 0, -4, 227, -123, -259, 547, 333, 4153],
  [-6, 4, 6, 2, -15, 15, -60, 11, 18, 6, 8, 0, 3, 6, 1, 4, 3, 23, 53, -70, -81, -74, 1443],
  [-5, -6, 9, 5, -20, -11, -43, 65, 25, -2, -4, -2, -1, 7, -14, -2, -5, -68, -55, 7, 59, -239, -776],
  [12, -32, 2, 2, 7, -46, -7, -32, 14, -21, -45, -2, -15, 1, -37, -17, 2, -129, -254, 117, 150, -184, 216],
  [8, -16, -2, 0, 6, -56, 40, 42, -14, -16, -48, -32, -8, 5, 0, -16, 13, -44, -152, 117, 423, 101, -2207],
  [7, -6, 1, -3, 19, -61, 39, 54, -43, -14, -54, -54, -4, 4, 27, -16, 21, 80, -49, 74, 579, 390, -1629],
  [0, -11, 27, -4, -2, -129, 54, 120, -55, -35, -113, -129, -4, 23, 62, -32, 47, 142, -144, 97, 1315, 585, -3848],
  [8, 0, 5, -7, 16, -38, 84, 92, -59, -10, -47, -50, -2, -1, 42, -12, 31, 65, 55, 108, 480, 352, -3408],
  [-16, 34, 11, -3, 9, 17, 71, 19, -34, -5, 41, -14, 17, -8, 34, 14, -33, 103, 141, -63, 125, 349, -3143],
  [2, -7, 2, -1, -1, -21, -6, -13, -2, -15, -18, -12, -3, 2, -2, -6, 2, -7, -73, 21, 147, 62, 99],
  [1, -2, -1, 0, 0, -7, 5, 1, -1, -2, -6, -4, -1, 1, 0, -2, 2, -3, -20, 11, 51, 17, -128],
  [26, -55, -15, -1, -14, -139, 79, 130, -9, -57, -131, -66, -27, 18, -22, -44, 42, -229, -437, 338, 932, 10, -5105],
  [-9, 5, -14, 4, -37, 61, -18, -91, 67, 25, 54, 54, 4, 7, -23, 16, -6, -87, 8, -92, -588, -487, 2016],
  [12, 0, -4, -12, -13, 108, -4, 40, 0, 13, 28, 58, -3, -12, 8, 14, 45, -95, 322, 42, -849, -436, 592],
  [2, -4, -2, 0, 0, -14, 16, 10, -2, -4, -12, -8, -2, 2, 0, -4, 4, -18, -44, 34, 108, 21, -747],
  [-1, 2, 4, 0, 0, 7, 11, 22, -2, 1, 6, 4, 1, -2, -1, 2, -4, -35, 5, 27, -32, -54, -1409],
  [5, -10, -8, 0, -6, -61, 105, 99, -15, -16, -45, -40, -5, 9, 9, -15, 13, -83, -148, 160, 540, 97, -5208],
  [0, 0, 0, 0, 0, 0, -1, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, -2, -1, 4, 88],
  [46, -15, -10, -36, -7, 267, -10, 72, -31, 14, 50, 157, -17, -45, 10, 28, 119, -279, 772, 204, -2214, -1027, 1773],
  [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 7],
  [-2, 12, -1, -4, -6, 44, 40, 27, -5, 10, 25, 16, 5, -4, 15, 10, 8, -14, 151, 2, -252, -87, -1440],
  [5, -10, -5, 0, -1, -35, 37, 20, -5, -10, -30, -20, -5, 5, 0, -10, 10, -36, -105, 75, 265, 60, -1472],
  [0, 0, 0, 0, 0, 0, 6, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, -7, 12, 6, -11, -483]
]
private def snfUYinvListT : List (List ℤ) := [
  [13, -47, 27, 2, -21, 7, 0, -3, 3, -1, -8, 21, -11, -16, -81, 5, -52, -65, 4, -8, 57, 52, 63],
  [-4, 20, -6, 7, -36, 0, 6, 0, 11, -35, 15, -10, 8, -10, 109, -19, 35, -52, 10, 97, -65, -25, 7],
  [2, -7, 1, -3, 19, -6, 1, 0, 5, -13, -2, 9, 0, 1, 12, 0, -21, 5, -1, -1, 11, -10, -7],
  [4, -29, 10, -10, 16, -19, 7, 3, 27, -63, -8, 21, 2, 26, 100, -8, -64, -20, -5, -29, -30, 17, 47],
  [-5, 18, 7, 16, -90, 39, -6, -1, -32, 53, -101, -12, -4, -53, -3, -3, 38, 15, 10, -6, 63, 31, -7],
  [20, -68, 11, -29, 226, -29, 10, -29, 59, -134, -220, 80, 4, 27, -284, 1, -193, -752, -10, 1084, 90, 72, -149],
  [2, -7, 2, -4, 35, -1, -1, 0, -1, -14, -53, 24, 0, -20, 24, 0, -52, 24, -1, 0, 74, -24, -41],
  [5, -17, 5, -9, 79, -3, -2, 0, -1, -33, -116, 54, 0, -44, 54, 0, -117, 53, -2, 0, 163, -54, -90],
  [6, -21, -7, -16, 84, -45, 8, 1, 39, -58, 140, 4, 4, 69, -2, 2, -22, -29, -10, 5, -108, -24, 34],
  [-3, 12, -2, 9, -70, 5, 1, 0, -1, 32, 82, -44, -1, 31, -47, 1, 97, -38, 3, 1, -126, 45, 69],
  [-4, 26, -8, 7, -19, 12, -3, -2, -14, 34, 33, -20, 2, -20, -58, 4, 53, -749, 7, 763, -6, -2, -141],
  [-1, -2, 11, 19, -131, 39, 6, -30, 11, 38, -98, -81, -5, 72, -412, -5, 173, -201, 7, 416, -246, 268, 191],
  [33, -99, 75, 30, -186, 23, -25, 42, -74, 195, 301, 21, -51, -103, 256, 46, -32, -201, 13, -146, 268, -155, -66],
  [10, -44, 17, -8, 14, -21, 8, 2, 34, -67, -8, 23, 0, 28, 92, -4, -66, -33, -2, -5, -41, 18, 46],
  [7, -33, 25, 4, -50, 10, 3, 3, 8, -34, -126, 26, -3, -29, 126, -10, -62, -36, 7, 12, 46, 29, 21],
  [-59, 162, -85, -8, -13, 33, -19, 9, -95, 154, 8, -72, 13, 28, -73, 4, 155, -25, -37, 21, 26, -17, -93],
  [-16, 64, -11, 23, -97, 63, -15, -4, -70, 123, -113, -31, -4, -87, -98, 3, 95, 38, 11, 22, 128, 11, -74],
  [9, -32, -3, -24, 160, -41, 4, 1, 30, -81, 0, 60, 4, 13, 51, 3, -142, 77, -12, -45, 85, -80, -66],
  [-5, 17, -5, 9, -79, 3, 2, 0, 1, 33, 114, -54, 0, 44, -53, 0, 117, -65, 2, 14, -163, 54, 87],
  [4, -15, -8, -15, 77, -41, 6, 4, 31, -48, 136, 6, 4, 57, 36, 3, -25, -348, -10, 335, -81, -41, -42],
  [-2, 7, -2, 4, -27, 7, 1, -6, 1, 14, 7, -24, 0, 20, -99, 0, 52, -205, 1, 246, -68, 54, 16],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 1, 0, 0, 30, 0, -31, 0, 0, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 13, 0, 0, -2]
]
private def snfVYListT : List (List ℤ) := [
  [-29, -50, -42, -34, -50, -45, -37, -38, -19, -20, -11, -19, -50, -32, -69, -12, -50, -55, -28, -55, -2, -29, -5],
  [29, 41, 56, 29, 18, 22, 37, 55, 26, 17, 15, 19, 50, 18, 104, 6, 39, 11, 28, 102, -5, 45, 13],
  [0, -2, 0, 0, 3, -1, 0, 0, 0, -9, -5, 0, 0, 1, 1, 0, -9, 0, 0, 0, 4, -9, -4],
  [1, -2, 17, 0, -5, -10, 0, 3, 0, -21, -6, 0, 1, 5, 43, -2, -21, -6, 0, 6, -9, 6, 11],
  [0, 5, 7, 0, -24, 6, 0, 0, 0, 14, -33, 0, 0, -10, 9, 1, 12, 3, 0, 1, 18, 22, -12],
  [0, -30, -18, -63, -24, -150, -3, 138, 26, -117, -209, -4, 10, -4, 28, -118, -85, -394, -7, 420, -2, -34, -290],
  [0, -2, 0, 0, 4, 1, 0, 0, 0, -24, -34, 0, 0, 1, 0, 0, -24, 0, 0, 0, 25, -24, -25],
  [0, -5, 0, 0, 9, 2, 0, 0, 0, -54, -75, 0, 0, 2, 0, 0, -54, 0, 0, 0, 55, -54, -55],
  [0, -6, -7, 0, 24, -8, 0, 0, 0, -6, 54, 0, 0, 10, -8, -1, -4, -3, 0, -1, -33, -14, 28],
  [0, 3, 0, 0, -9, -1, 0, 0, 0, 44, 56, 0, 0, -3, -1, 0, 44, 1, 0, 0, -43, 44, 42],
  [-16, -7, 4, -65, -88, -171, -37, 91, 9, 0, -70, -19, -37, -35, 92, -118, -9, -400, -28, 303, -50, 27, -243],
  [17, 4, -10, -2, -5, 13, 34, 62, 21, 66, 7, 15, 48, 7, -43, -10, 105, -29, 21, 161, -76, 132, 53],
  [-7, -1, 80, 46, -69, -47, -7, 40, 98, 166, 168, 4, -53, 23, 120, 97, -20, -88, 11, -13, 162, 37, 37],
  [1, -8, 17, -1, -8, -14, 0, 6, 1, -23, -8, 0, 1, 2, 43, -4, -23, -13, 0, 15, -14, 5, 7],
  [2, -3, 29, -2, -31, -15, 0, 12, 2, -25, -58, 0, 2, -7, 67, -8, -26, -24, 0, 31, 11, 15, -23],
  [2, 63, -12, 1, 25, 15, 0, 4, -1, 68, 15, 0, 2, 37, -15, -2, 72, -13, 0, 4, 20, 36, -31],
  [-1, 14, -10, 0, -16, 18, 0, -3, 0, 33, -38, 0, -1, -11, -33, 3, 31, 7, 0, -5, 40, 14, -34],
  [-3, -51, -50, 11, 178, 23, 0, -43, -12, -309, -142, 0, -3, 60, -95, 25, -300, 96, 0, -122, 166, -368, -117],
  [1, 27, 5, -3, -50, -22, 0, 12, 3, 269, 364, 0, 1, -10, 16, -9, 270, -31, 0, 33, -277, 275, 253],
  [19, 36, 103, -58, -18, -349, -5, 302, 108, 7, 106, 0, 1, 61, 371, -184, -32, -819, 2, 783, -140, 47, -369],
  [19, 34, -30, -394, -499, -996, -2, 988, 219, 536, -94, -15, 83, -97, 330, -773, 703, -2697, -28, 2927, -897, 1063, -1028],
  [-1, -49, -166, 184, 311, 711, 50, -592, -193, -65, 218, 23, 46, 20, -633, 407, 38, 1772, 31, -1633, 78, -220, 959],
  [41, 108, 275, -192, -343, -828, -13, 792, 257, 60, -397, -4, 15, 8, 909, -508, -9, -2128, -3, 2132, -81, 320, -1251]
]
private def snfVYinvListT : List (List ℤ) := [
  [-60, 48, -34, 42, -35, -232, -114, -172, 83, 86, -62, -222, 32, 101, 79, -20, -9, 149, -86, -123, 77, 13, 25],
  [0, -1, 27, -3, 17, 0, -69, 12, -27, -32, 0, 0, 0, -15, -10, 0, -27, 1, 3, 0, 0, 1, 1],
  [-23, 14, 21, 11, -52, 12, -78, 206, 45, 13, 37, 4, 11, 12, -6, 11, -24, -16, 16, -12, 0, -4, -9],
  [34, -76, -5, 1, 35, -78, -29, -225, 33, -46, -89, 24, -37, -7, -96, -35, 2, -48, -112, 40, 0, -3, 14],
  [0, 0, -1, 1, -2, 0, -17, 5, 2, 3, 0, 0, 0, 1, 1, 0, 3, 0, -1, 0, 0, 0, 0],
  [13, 9, -22, -5, 53, 2, 24, 3, -60, 9, -1, -1, 0, -16, 19, 0, 3, 28, 30, 2, 0, 4, 3],
  [-61, -12, 85, 34, -34, -555, 49, 142, -32, -95, -288, -440, 11, 111, 107, -96, -30, 112, -242, -19, 170, 17, -23],
  [40, -23, -23, -14, 41, -2, 127, 139, -88, 10, -69, -7, -19, -18, 30, -18, 79, -10, 34, 58, 0, 1, -9],
  [-56, 97, 27, 3, 18, 66, 95, -49, -36, 0, 163, 4, 51, -21, 47, 50, -140, 53, 58, -64, 0, 6, -13],
  [16, -43, 1, 0, -11, -38, -131, -79, 34, -28, -59, 2, -20, 8, -40, -20, 27, -17, -47, 8, 0, -2, 14],
  [1, 1, -5, 1, 1, 0, 15, 11, -1, 9, 0, 0, 0, 1, 2, 0, 4, 2, 4, 0, 0, 0, 0],
  [27, -140, -27, 33, -29, -623, 142, 219, 19, -169, -398, -315, -59, 90, -85, -145, -6, -65, -387, 130, 149, 8, -33],
  [-2, -4, -28, -4, -82, 235, 11, -184, 145, 36, 162, 218, -1, -17, -88, 48, -14, -98, 30, -3, -77, -15, 5],
  [-2, -1, -7, 2, -11, -2, 18, 10, 18, 9, 1, 1, 0, 7, -2, 0, 5, -3, -2, -2, 0, -1, 0],
  [6, 4, -10, -5, 21, 4, 54, -53, -26, 0, -2, -2, 0, -6, 14, 0, 7, 10, 6, 4, 0, 2, 0],
  [-13, 26, 11, 2, -1, 23, -6, 66, -15, 14, 38, -2, 13, -3, 19, 13, -22, 10, 25, -10, 0, 1, -7],
  [-24, 51, -2, 1, -9, 47, 159, 105, -17, 35, 74, -2, 25, -1, 49, 25, -26, 12, 50, -10, 0, 1, -19],
  [2, 1, 13, -1, 18, 0, -30, 23, -24, -11, 0, 0, 0, -11, -4, 0, -15, 5, 9, 0, 0, 1, 1],
  [100, 21, -38, -91, 8, 961, -159, -74, -29, 121, 366, 608, -17, -164, -18, 146, 223, -131, 515, 27, -268, -27, 38],
  [-1, -1, 11, 3, 21, -9, -82, -17, -6, -11, 5, 4, 0, -8, -19, 0, -29, 8, -5, -10, 0, 1, 6],
  [-1, 0, -14, 3, -14, 0, 42, 0, 21, 21, 0, 0, 0, 10, 4, 0, 16, -3, -3, 0, 0, -1, -1],
  [6, -9, -7, 1, 4, -9, -4, -36, 4, 5, -15, 0, -5, 2, -7, -5, 11, 0, -10, 2, 0, 0, 4],
  [0, 0, -3, 0, 0, 0, 3, -5, 3, 1, 0, 0, 0, 1, 1, 0, 2, 0, -1, 0, 0, 0, 0]
]
private def snfUY_LLit : List (List ℤ) := [
  [-60, 0, -23, 34, 0, 13, -61, 40, -56, 16, 1, 27, -2, -2, 6, -13, -24, 2, 100, -1, -1, 6, 0],
  [48, -1, 14, -76, 0, 9, -12, -23, 97, -43, 1, -140, -4, -1, 4, 26, 51, 1, 21, -1, 0, -9, 0],
  [-34, 27, 21, -5, -1, -22, 85, -23, 27, 1, -5, -27, -28, -7, -10, 11, -2, 13, -38, 11, -14, -7, -3],
  [42, -3, 11, 1, 1, -5, 34, -14, 3, 0, 1, 33, -4, 2, -5, 2, 1, -1, -91, 3, 3, 1, 0],
  [-35, 17, -52, 35, -2, 53, -34, 41, 18, -11, 1, -29, -82, -11, 21, -1, -9, 18, 8, 21, -14, 4, 0],
  [-232, 0, 12, -78, 0, 2, -555, -2, 66, -38, 0, -623, 235, -2, 4, 23, 47, 0, 961, -9, 0, -9, 0],
  [-114, -69, -78, -29, -17, 24, 49, 127, 95, -131, 15, 142, 11, 18, 54, -6, 159, -30, -159, -82, 42, -4, 3],
  [-172, 12, 206, -225, 5, 3, 142, 139, -49, -79, 11, 219, -184, 10, -53, 66, 105, 23, -74, -17, 0, -36, -5],
  [83, -27, 45, 33, 2, -60, -32, -88, -36, 34, -1, 19, 145, 18, -26, -15, -17, -24, -29, -6, 21, 4, 3],
  [86, -32, 13, -46, 3, 9, -95, 10, 0, -28, 9, -169, 36, 9, 0, 14, 35, -11, 121, -11, 21, 5, 1],
  [-62, 0, 37, -89, 0, -1, -288, -69, 163, -59, 0, -398, 162, 1, -2, 38, 74, 0, 366, 5, 0, -15, 0],
  [-222, 0, 4, 24, 0, -1, -440, -7, 4, 2, 0, -315, 218, 1, -2, -2, -2, 0, 608, 4, 0, 0, 0],
  [32, 0, 11, -37, 0, 0, 11, -19, 51, -20, 0, -59, -1, 0, 0, 13, 25, 0, -17, 0, 0, -5, 0],
  [101, -15, 12, -7, 1, -16, 111, -18, -21, 8, 1, 90, -17, 7, -6, -3, -1, -11, -164, -8, 10, 2, 1],
  [79, -10, -6, -96, 1, 19, 107, 30, 47, -40, 2, -85, -88, -2, 14, 19, 49, -4, -18, -19, 4, -7, 1],
  [-20, 0, 11, -35, 0, 0, -96, -18, 50, -20, 0, -145, 48, 0, 0, 13, 25, 0, 146, 0, 0, -5, 0],
  [-9, -27, -24, 2, 3, 3, -30, 79, -140, 27, 4, -6, -14, 5, 7, -22, -26, -15, 223, -29, 16, 11, 2],
  [745, 5, -80, -240, 0, 140, 560, -50, 265, -85, 10, -325, -490, -15, 50, 50, 60, 25, -655, 40, -15, 0, 0],
  [-430, 15, 80, -560, -5, 150, -1210, 170, 290, -235, 20, -1935, 150, -10, 30, 125, 250, 45, 2575, -25, -15, -50, -5],
  [-615, 0, -60, 200, 0, 10, -95, 290, -320, 40, 0, 650, -15, -10, 20, -50, -50, 0, 135, -50, 0, 10, 0],
  [2310, 0, 0, 0, 0, 0, 5100, 0, 0, 0, 0, 4470, -2310, 0, 0, 0, 0, 0, -8040, 0, 0, 0, 0],
  [1560, 120, -480, -360, 0, 480, 2040, 120, 720, -240, 0, 960, -1800, -120, 240, 120, 120, 120, -3240, 120, -120, 0, 0],
  [9000, 360, -3240, 5040, 0, 1080, -8280, -3240, -4680, 5040, 0, -11880, 1800, 0, 0, -2520, -6840, 360, 13680, 2160, -360, 1440, 0]
]

private lemma nauruLap_eq_ofListMat :
    nauruReducedLaplacian = ofListMat 23 nauruLapLit := by
  have hmk : mkListMat 23 (fun i j =>
      if i = j then (3 : ℤ)
      else if nauruAdjBool ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ then (-1 : ℤ)
      else 0) = nauruLapLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp only [nauruReducedLaplacian, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, SimpleGraph.adjMatrix_apply]
    simp only [nauruGraph]
    by_cases h : nauruAdjBool ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = true <;> simp [h]

private lemma eye23_eq_ofListMat :
    (1 : Matrix (Fin 23) (Fin 23) ℤ) = ofListMat 23 eye23Lit := by
  have hmk : mkListMat 23 (fun i j => if i = j then (1 : ℤ) else 0) = eye23Lit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.one_apply]

private lemma nauruSnfDiag_eq_ofListMat :
    Matrix.diagonal (fun i : Fin 23 => (nauruSnfDiag i : ℤ)) = ofListMat 23 nauruSnfDiagLit := by
  have hmk : mkListMat 23 (fun i j => if i = j then (nauruSnfDiag i : ℤ) else 0) = nauruSnfDiagLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.diagonal_apply]

private lemma nauru_snf_U1 : ofListMat 23 snfUYList * ofListMat 23 snfUYinvList = 1 := by
  rw [eye23_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfUYList snfUYinvList snfUYinvListT eye23Lit rfl rfl rfl rfl

private lemma nauru_snf_U2 : ofListMat 23 snfUYinvList * ofListMat 23 snfUYList = 1 := by
  rw [eye23_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfUYinvList snfUYList snfUYListT eye23Lit rfl rfl rfl rfl

private lemma nauru_snf_V1 : ofListMat 23 snfVYList * ofListMat 23 snfVYinvList = 1 := by
  rw [eye23_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfVYList snfVYinvList snfVYinvListT eye23Lit rfl rfl rfl rfl

private lemma nauru_snf_V2 : ofListMat 23 snfVYinvList * ofListMat 23 snfVYList = 1 := by
  rw [eye23_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfVYinvList snfVYList snfVYListT eye23Lit rfl rfl rfl rfl

private lemma nauru_snf_UL : ofListMat 23 snfUYList * ofListMat 23 nauruLapLit = ofListMat 23 snfUY_LLit :=
  ofListMat_mul_eq_of_listMulT 23 snfUYList nauruLapLit nauruLapLit snfUY_LLit rfl rfl rfl rfl

private lemma nauru_snf_ULV :
    ofListMat 23 snfUY_LLit * ofListMat 23 snfVYList = ofListMat 23 nauruSnfDiagLit :=
  ofListMat_mul_eq_of_listMulT 23 snfUY_LLit snfVYList snfVYListT nauruSnfDiagLit rfl rfl rfl rfl

private lemma nauru_snf_identities :
    ofListMat 23 snfUYList * ofListMat 23 snfUYinvList = 1 ∧
    ofListMat 23 snfUYinvList * ofListMat 23 snfUYList = 1 ∧
    ofListMat 23 snfVYList * ofListMat 23 snfVYinvList = 1 ∧
    ofListMat 23 snfVYinvList * ofListMat 23 snfVYList = 1 ∧
    ofListMat 23 snfUYList * nauruReducedLaplacian * ofListMat 23 snfVYList =
      Matrix.diagonal (fun i : Fin 23 => (nauruSnfDiag i : ℤ)) := by
  refine ⟨nauru_snf_U1, nauru_snf_U2, nauru_snf_V1, nauru_snf_V2, ?_⟩
  rw [nauruLap_eq_ofListMat, nauruSnfDiag_eq_ofListMat, nauru_snf_UL]
  exact nauru_snf_ULV

/-- Collapse the 17 trivial `ZMod 1` coordinates of `(i : Fin 23) → ZMod (nauruSnfDiag i)`
    to the compact 6-factor invariant presentation `ZMod 5 × ZMod 5 × ZMod 5 × ZMod 30 × ZMod 120 × ZMod 360`. -/
private def nauruSnfPiEquiv :
    ((i : Fin 23) → ZMod (nauruSnfDiag i)) ≃+
      (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 30 × ZMod 120 × ZMod 360) where
  toFun f := (f ⟨17, by decide⟩, f ⟨18, by decide⟩, f ⟨19, by decide⟩,
              f ⟨20, by decide⟩, f ⟨21, by decide⟩, f ⟨22, by decide⟩)
  invFun t i :=
    match i with
    | ⟨17, _⟩ => t.1
    | ⟨18, _⟩ => t.2.1
    | ⟨19, _⟩ => t.2.2.1
    | ⟨20, _⟩ => t.2.2.2.1
    | ⟨21, _⟩ => t.2.2.2.2.1
    | ⟨22, _⟩ => t.2.2.2.2.2
    | ⟨_, _⟩  => 0
  left_inv f := by
    ext i
    fin_cases i
    all_goals first | rfl | (change (0 : ZMod 1) = _; exact Subsingleton.elim _ _)
  right_inv t := by
    rcases t with ⟨a, b, c, d, e, g⟩
    rfl
  map_add' f g := rfl

/-- Theorem 4.2(a) (`thm:tropical`): Literal Mathlib4 additive group isomorphism of the
    Nauru Raynaud / sandpile component group
    `K(Y) = ℤ^23 / im(L̃_Y) ≃+ ℤ/5 ⊕ ℤ/5 ⊕ ℤ/5 ⊕ ℤ/30 ⊕ ℤ/120 ⊕ ℤ/360`
    with exact `5`-smooth cardinality `|K(Y)| = 162,000,000 = 2^7 · 3^4 · 5^6`. -/
theorem nauru_raynaud_cokernel_iso_and_card :
    Nonempty (((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) ≃+
      (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 30 × ZMod 120 × ZMod 360)) ∧
    Nat.card ((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) = 162000000 ∧
    (162000000 = 2 ^ 7 * 3 ^ 4 * 5 ^ 6) := by
  rcases nauru_snf_identities with ⟨hU1, hU2, hV1, hV2, hSNF⟩
  refine ⟨?_, ?_, by decide⟩
  · rcases cokernel_equiv_pi_zmod_of_unimodular nauruReducedLaplacian
      (ofListMat 23 snfUYList) (ofListMat 23 snfUYinvList)
      (ofListMat 23 snfVYList) (ofListMat 23 snfVYinvList)
      nauruSnfDiag hU1 hU2 hV1 hV2 hSNF with ⟨e⟩
    exact ⟨e.trans nauruSnfPiEquiv⟩
  · rw [natCard_cokernel_of_unimodular nauruReducedLaplacian
      (ofListMat 23 snfUYList) (ofListMat 23 snfUYinvList)
      (ofListMat 23 snfVYList) (ofListMat 23 snfVYinvList)
      nauruSnfDiag (by decide) hU1 hU2 hV1 hV2 hSNF]
    decide

/-- Reduced degree-6 prime-hexagon divisor `D_hex = u_0 + u_1 + u_2 + v_0 + v_2 + v_7` on `Fin 24`. -/
def nauruHexDivisorFn (v : Fin 24) : ℤ :=
  if v.val == 0 || v.val == 1 || v.val == 2 || v.val == 12 || v.val == 14 || v.val == 19 then 1 else 0

private def nauruFiringScript (q v : Fin 24) : ℤ :=
  let inH0 (u : Fin 24) : Bool :=
    u.val == 0 || u.val == 1 || u.val == 2 || u.val == 12 || u.val == 14 || u.val == 19
  let inH2A (u : Fin 24) : Bool :=
    u.val == 4 || u.val == 5 || u.val == 6 || u.val == 16 || u.val == 18 || u.val == 23
  let inH2B (u : Fin 24) : Bool :=
    u.val == 8 || u.val == 9 || u.val == 10 || u.val == 15 || u.val == 20 || u.val == 22
  if inH0 q then 0
  else if inH2A q then (if inH0 v then 2 else if inH2A v then 0 else 1)
  else if inH2B q then (if inH0 v then 2 else if inH2B v then 0 else 1)
  else (if inH0 v then 1 else 0)

private lemma nauruLaplacianAction_eq_sum (f : Fin 24 → ℤ) (v : Fin 24) :
    graphLaplacianAction nauruGraph f v =
      ∑ w : Fin 24, if nauruAdjBool v w then f v - f w else 0 := by
  unfold graphLaplacianAction
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, nauruGraph]

/-- Theorem 4.2(b) (`thm:tropical` constructive Baker–Norine upper bound):
    The reduced degree-6 prime-hexagon divisor `D_hex` is effective of degree `6` and has
    Baker–Norine rank `r_Y(D_hex) ≥ 1`, directly proving `gon(Y) ≤ 6`. -/
theorem nauru_divisorial_gonality_le_six :
    IsEffectiveDivisor nauruHexDivisorFn ∧
    divisorDeg nauruHexDivisorFn = 6 ∧
    HasPositiveDivisorRank nauruGraph nauruHexDivisorFn ∧
    HasDivisorialGonalityAtMost nauruGraph 6 := by
  have heff : IsEffectiveDivisor nauruHexDivisorFn := by
    intro v; revert v; decide
  have hdeg : divisorDeg nauruHexDivisorFn = 6 := by
    unfold divisorDeg; decide
  have hpos_aux : ∀ q v : Fin 24,
      0 ≤ nauruHexDivisorFn v -
        ∑ w : Fin 24, if nauruAdjBool v w then nauruFiringScript q v - nauruFiringScript q w else 0 := by
    decide
  have hq_aux : ∀ q : Fin 24,
      1 ≤ nauruHexDivisorFn q -
        ∑ w : Fin 24, if nauruAdjBool q w then nauruFiringScript q q - nauruFiringScript q w else 0 := by
    decide
  have hrank : HasPositiveDivisorRank nauruGraph nauruHexDivisorFn := by
    intro q
    refine ⟨fun v => nauruHexDivisorFn v - graphLaplacianAction nauruGraph (nauruFiringScript q) v,
      ?_, ⟨nauruFiringScript q, fun _ => rfl⟩, ?_⟩
    · intro v
      dsimp only
      rw [nauruLaplacianAction_eq_sum]
      exact hpos_aux q v
    · dsimp only
      rw [nauruLaplacianAction_eq_sum]
      exact hq_aux q
  exact ⟨heff, hdeg, hrank, ⟨nauruHexDivisorFn, heff, hdeg, hrank⟩⟩

/-! ### 4. Theorem 4.3 (`thm:eisenstein_nauru`): Exact `SimpleGraph.Iso` `{6,3}_{(2,2)} ≃g Y` & Falsifier `F31` -/

/-- Fundamental-domain reduction modulo the Eisenstein ideal lattice `Λ_{(2,2)} = ⟨(2,2), (-2,4)⟩`. -/
def eisNormLat (x y : ℕ) : Fin 6 × Fin 2 :=
  let q := y / 2
  (⟨(x + 4 * q) % 6, Nat.mod_lt _ (by decide)⟩, ⟨y % 2, Nat.mod_lt _ (by decide)⟩)

/-- Decidable adjacency of the Eisenstein honeycomb `{6,3}_{(2,2)}` on `Bool × Fin 6 × Fin 2`
    (`false` = sublattice `A`, `true` = sublattice `B`). -/
def eisHoneycombAdjBool (u v : Bool × Fin 6 × Fin 2) : Bool :=
  let checkAB (a : Fin 6 × Fin 2) (b : Fin 6 × Fin 2) : Bool :=
    b == eisNormLat a.1.val a.2.val ||
    b == eisNormLat (a.1.val + 1) a.2.val ||
    b == eisNormLat a.1.val (a.2.val + 1)
  match u.1, v.1 with
  | false, true => checkAB u.2 v.2
  | true, false => checkAB v.2 u.2
  | _, _ => false

/-- The Eisenstein honeycomb `{6,3}_{(2,2)}` on `ℤ[ω]/(2(1 - ω))` as a Mathlib4 `SimpleGraph`. -/
def eisensteinHoneycombGraph : SimpleGraph (Bool × Fin 6 × Fin 2) where
  Adj u v := eisHoneycombAdjBool u v = true
  symm := ⟨by
    have h : ∀ u v, eisHoneycombAdjBool u v = true → eisHoneycombAdjBool v u = true := by decide
    exact h⟩
  loopless := ⟨by
    have h : ∀ u, eisHoneycombAdjBool u u ≠ true := by decide
    exact h⟩

instance : DecidableRel eisensteinHoneycombGraph.Adj := fun u v =>
  decidable_of_iff (eisHoneycombAdjBool u v = true) Iff.rfl

/-- Closed-form vertex map `φ : {6,3}_{(2,2)} → Y = GP(12, 5)`. -/
def eisPhi (u : Bool × Fin 6 × Fin 2) : Fin 24 :=
  let a := u.2.1.val
  let b := u.2.2.val
  if !u.1 then
    if b == 0 then ⟨(12 - (2 * a) % 12) % 12, by omega⟩
    else ⟨12 + (17 - (2 * a) % 12) % 12, by omega⟩
  else
    if b == 0 then ⟨(13 - (2 * a) % 12) % 12, by omega⟩
    else ⟨12 + (12 - (2 * a) % 12) % 12, by omega⟩

/-- Closed-form inverse `φ⁻¹ : Y = GP(12, 5) → {6,3}_{(2,2)}`. -/
def eisPhiInv (v : Fin 24) : Bool × Fin 6 × Fin 2 :=
  if v.val < 12 then
    if v.val % 2 == 0 then
      (false, ⟨((12 - v.val) % 12) / 2, by omega⟩, ⟨0, by decide⟩)
    else
      (true, ⟨((13 - v.val) % 12) / 2, by omega⟩, ⟨0, by decide⟩)
  else
    let r := v.val - 12
    if r % 2 == 1 then
      (false, ⟨((17 - r) % 12) / 2, by omega⟩, ⟨1, by decide⟩)
    else
      (true, ⟨((12 - r) % 12) / 2, by omega⟩, ⟨1, by decide⟩)

/-- Theorem 4.3(a) (`thm:eisenstein_nauru`): Exact Mathlib4 `SimpleGraph.Iso`
    `{6,3}_{(2,2)} ≃g GP(12, 5)` preserving all `36/36` edges bijectively! -/
def eisensteinNauruIso : eisensteinHoneycombGraph ≃g nauruGraph where
  toFun := eisPhi
  invFun := eisPhiInv
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- Eisenstein integer norm `N(a + b ω) = a^2 - a b + b^2` (`ω^2 + ω + 1 = 0`). -/
def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

/-- Theorem 4.3(a) Falsifier `F31`: `N(2(1 - ω)) = 12` vs. collapsed unit-shifted `N(2(1 + ω)) = 4 ≠ 12`. -/
theorem eisenstein_ideal_norm_and_F31 :
    eisNorm 2 (-2) = 12 ∧ eisNorm 2 2 = 4 ∧ eisNorm 2 2 ≠ 12 := by
  decide

end MorpheusPC2.NauruSpectral
