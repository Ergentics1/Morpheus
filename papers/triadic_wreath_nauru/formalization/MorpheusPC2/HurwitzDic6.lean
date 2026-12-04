module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic
public import MorpheusPC2.SpectralSNF
public import MorpheusPC2.FrickeVogtQuaternion
public import MorpheusPC2.CongruenceTwinDuality

/-!
# Morpheus Paper #08 (`PC-II`) — Pillar 5: Dicyclic `Dic₆`, `3`-Adic Companion `Z`, Hurwitz `B₂` (`D = 6, p = 3`), Universal All-Lengths `T₄` Freeness & Raynaud Cokernel `K(Z)`

Establishes Tier F1 Mathlib4 proofs of Proposition 7.1 (`prop:dic6`, `NEG-M21`),
Theorem 7.2 (`thm:hurwitz_dic6`, `F33`, `NEG-M22`), and Theorem 7.3 (`thm:noborel_3adic`, `NEG-M20`)
directly on Mathlib4's canonical `Group`, `SimpleGraph`, `Matrix.charpoly`, `Polynomial ℤ`,
`Quaternion`, `RingHom`, `LinearMap.range`, `AddEquiv`, and `ZMod`:
- Dicyclic group `Dic6` (`|Dic6| = 24`) with unique involution `x^6` (explaining zero cubic Cayley graphs).
- `4`-regular bipartite Ramanujan companion `dic6Graph : SimpleGraph (Fin 24)` (`Z / ⟨x^4⟩ ≅ K_{4,4}`).
- Exact `24 × 24` characteristic polynomial `(dic6Graph.adjMatrix ℤ).charpoly` with irreducible
  quadratic factor `(X^2 - 3)^4`, exact `3`-adic Bass–Ihara determinant with four copies of the
  genus-2 factor `(1 + 3 X^2 + 9 X^4)^4`, real Ramanujan inequality `3 < 2√3`, and canonical
  `3`-adic Schottky obstruction `τ(w_4) = 1156 / 81 > 4` (`NEG-M21`).
- Literal Mathlib4 cokernel isomorphism of the `23 × 23` reduced `Dic6` Laplacian:
  `K(Z) = ℤ^23 / im(L̃_Z) ≃+ ZMod 4 × ZMod 52 × ZMod 52 × ZMod 1820 × ZMod 21840`
  with exact cardinality `429,923,020,800 = 2^12 · 3 · 5^2 · 7^2 · 13^4`, plus constructive Dhar
  burning witness `gon(Z) ≤ 8` and `6`-ring `C_6` projection.
- Hurwitz `B_2 = Quaternion ℚ`: exact amalgam generators `a, b, t_x, t_y`, corrected length-4 relator
  `w_4 = 5 + 6i - 2j + 4k` (`τ = 100/81 < 4`, `S_W = 4/9`), wrong-order relator & falsifier `F33`.
- Genuine `RingHom` `hurwitzMod3Hom : Quaternion (ZMod 3) →+* Matrix (Fin 2) (Fin 2) (ZMod 3)` and
  **universal all-lengths Bruhat–Tits `T_4` freeness** directly on `Quaternion ℤ` products, Hensel
  `356989^2 + 2 ≡ 0 (mod 3^12)`, normalizer tower `[N : Γ_Z] = 576` (`NEG-M22`), and `3`-adic
  Borel Shimura / Strong Approximation bounds (`NEG-M20`).

License: MIT.
-/

@[expose] public section

namespace MorpheusPC2.HurwitzDic6

open Polynomial Matrix MorpheusPC2.SpectralSNF MorpheusPC2.FrickeVogtQuaternion
open MorpheusPC2.CongruenceTwinDuality

/-! ### 1. Dicyclic Group `Dic6` (`|Dic6| = 24`) & Unique Involution `x^6` -/

/-- Elements of the dicyclic group `Dic₆ = ⟨x, y | x¹² = 1, y² = x⁶, y x y⁻¹ = x⁻¹⟩`:
    `⟨false, k⟩ = x^k`, `⟨true, k⟩ = x^k y`. -/
@[ext]
structure Dic6 where
  hasY : Bool
  expX : ZMod 12
  deriving DecidableEq, Repr

def dic6Mul (a b : Dic6) : Dic6 :=
  match a.hasY, b.hasY with
  | false, false => ⟨false, a.expX + b.expX⟩
  | false, true  => ⟨true,  a.expX + b.expX⟩
  | true,  false => ⟨true,  a.expX - b.expX⟩
  | true,  true  => ⟨false, a.expX - b.expX + 6⟩

def dic6One : Dic6 := ⟨false, 0⟩

def dic6Inv (a : Dic6) : Dic6 :=
  if a.hasY then ⟨true, a.expX + 6⟩ else ⟨false, -a.expX⟩

instance : Mul Dic6 := ⟨dic6Mul⟩
instance : One Dic6 := ⟨dic6One⟩
instance : Inv Dic6 := ⟨dic6Inv⟩

instance : Group Dic6 where
  mul_assoc a b c := by
    have h6 : (6 : ZMod 12) = -6 := by decide
    cases a with | mk ya xa =>
    cases b with | mk yb xb =>
    cases c with | mk yc xc =>
    cases ya <;> cases yb <;> cases yc <;> ext <;> simp [HMul.hMul, Mul.mul, dic6Mul]
    all_goals ring_nf
    exact congrArg (fun t => t + xa - xb + xc) h6
  one_mul a := by
    change dic6Mul dic6One a = a
    cases a with | mk ya xa =>
    cases ya <;> ext <;> simp [dic6Mul, dic6One]
  mul_one a := by
    change dic6Mul a dic6One = a
    cases a with | mk ya xa =>
    cases ya <;> ext <;> simp [dic6Mul, dic6One]
  inv_mul_cancel a := by
    change dic6Mul (dic6Inv a) a = dic6One
    cases a with | mk ya xa =>
    cases ya
    · ext <;> simp [dic6Mul, dic6Inv, dic6One]
    · ext
      · rfl
      · simp only [dic6Mul, dic6Inv, dic6One, ↓reduceIte]
        have h12 : (6 : ZMod 12) + 6 = 0 := by decide
        linear_combination h12

def dic6Equiv : Dic6 ≃ Bool × ZMod 12 where
  toFun g := (g.hasY, g.expX)
  invFun p := ⟨p.1, p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨y, x⟩; rfl

instance : Fintype Dic6 := Fintype.ofEquiv _ dic6Equiv.symm

def dic6X : Dic6 := ⟨false, 1⟩
def dic6Y : Dic6 := ⟨true, 0⟩

/-- `|Dic₆| = 24`, presentation relations `x¹² = 1`, `y² = x⁶`, `y x y⁻¹ = x⁻¹`, and
    `x⁶` is the UNIQUE involution of `Dic₆` (ruling out any 3-involution cubic Cayley graph). -/
theorem dic6_group_presentation_and_unique_involution :
    Fintype.card Dic6 = 24 ∧
    dic6X ^ 12 = 1 ∧
    dic6Y ^ 2 = dic6X ^ 6 ∧
    dic6Y * dic6X * dic6Y⁻¹ = dic6X⁻¹ ∧
    (∀ g : Dic6, (g ≠ 1 ∧ g * g = 1) ↔ g = dic6X ^ 6) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  rw [Fintype.card_congr dic6Equiv]
  simp [Fintype.card_prod, ZMod.card]

/-! ### 2. `4`-Regular Ramanujan Companion `Z = Cay(Dic₆, {x, x⁻¹, y, y³})` (`prop:dic6`) -/

def dic6FinMul (u v : Fin 24) : Fin 24 :=
  if u.val < 12 then
    if v.val < 12 then ⟨(u.val + v.val) % 12, by omega⟩
    else ⟨12 + (u.val + (v.val - 12)) % 12, by omega⟩
  else
    let k1 := u.val - 12
    if v.val < 12 then ⟨12 + (k1 + 12 - v.val) % 12, by omega⟩
    else ⟨(k1 + 18 - (v.val - 12)) % 12, by omega⟩

def dic6AdjBool (u v : Fin 24) : Bool :=
  v == dic6FinMul u ⟨1, by decide⟩ ||
  v == dic6FinMul u ⟨11, by decide⟩ ||
  v == dic6FinMul u ⟨12, by decide⟩ ||
  v == dic6FinMul u ⟨18, by decide⟩

/-- The strictly Ramanujan `4`-regular Cayley graph `Z = Cay(Dic₆, {x, x⁻¹, y, y³})` as a `SimpleGraph (Fin 24)`. -/
def dic6Graph : SimpleGraph (Fin 24) where
  Adj u v := dic6AdjBool u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 24, dic6AdjBool u v = true → dic6AdjBool v u = true := by decide
    exact h⟩
  loopless := ⟨by
    have h : ∀ u : Fin 24, dic6AdjBool u u ≠ true := by decide
    exact h⟩

instance : DecidableRel dic6Graph.Adj := fun u v =>
  decidable_of_iff (dic6AdjBool u v = true) Iff.rfl

def dic6Color (v : Fin 24) : Bool :=
  if v.val < 12 then v.val % 2 == 0 else (v.val - 12) % 2 == 1

def dic6QuotK44 (u : Fin 24) : Fin 8 :=
  if u.val < 12 then ⟨u.val % 4, by omega⟩
  else ⟨4 + (u.val - 12) % 4, by omega⟩

private lemma dic6_card_univ_filter_fin24 (p : Fin 24 → Bool) :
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

private lemma dic6_deg4_all :
    (List.finRange 24).all (fun v => ((List.finRange 24).filter (fun w => dic6AdjBool v w)).length == 4) = true :=
  rfl

/-- Proposition 7.1(a): `Z` is `4`-regular, bipartite, and its quotient `Z / ⟨x⁴⟩` is `K_{4,4}`. -/
theorem dic6Graph_regular_bipartite_K44 :
    dic6Graph.IsRegularOfDegree 4 ∧
    (∀ u v : Fin 24, dic6Graph.Adj u v → dic6Color u ≠ dic6Color v) ∧
    (∀ q1 q2 : Fin 8,
      (((q1.val % 4) + (q1.val / 4)) % 2 ≠ ((q2.val % 4) + (q2.val / 4)) % 2) ↔
      ∃ u v : Fin 24, dic6QuotK44 u = q1 ∧ dic6QuotK44 v = q2 ∧ dic6Graph.Adj u v) := by
  refine ⟨?_, by decide, by decide⟩
  intro v
  have hdeg : dic6Graph.degree v =
      (Finset.univ.filter (fun w : Fin 24 => dic6AdjBool v w = true)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, dic6Graph]
  rw [hdeg, dic6_card_univ_filter_fin24]
  have hv := List.all_eq_true.mp dic6_deg4_all v (List.mem_finRange v)
  exact beq_iff_eq.mp hv

/-! ### 3. Block-Diagonal `24 × 24` Characteristic Polynomial & `3`-Adic Bass–Ihara Determinant -/

private def dic6Diag16 (i : Fin 16) : ℤ :=
  ([4, -4, 3, 3, -3, -3, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0] : List ℤ).getD i.val 0

/-- Exact `24 × 24` block-diagonal rational canonical form `B_Z` of `A_Z`:
    diagonal `[4, -4, 3, 3, -3, -3, 1, 1, -1, -1, 0^6]` on indices `0..15`,
    and four `2 × 2` companion blocks `[[0, 3], [1, 0]]` (eigenvalues `±√3`) on `16..23`. -/
private def dic6BlockMatrix : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun i j =>
    if hi : i.val < 16 then
      if i = j then dic6Diag16 ⟨i.val, hi⟩ else 0
    else if (i.val % 2 == 0) && (j.val == i.val + 1) then 3
    else if (i.val % 2 == 1) && (j.val + 1 == i.val) then 1
    else 0

private def dic6VList : List (List ℤ) := [
  [1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 0, -1, 0, -1, -1, 0, 0, -1, 0, 0, 0, 0],
  [1, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, -1, -1, 0, -1, 0, 0, -2, -1, 0, 0, 0, 0, 0],
  [1, 1, 0, -1, 0, -1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0, 0],
  [1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0],
  [1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0],
  [1, -1, -1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0],
  [1, 1, 0, -1, 0, -1, 0, 1, 0, 1, -1, 0, 0, -1, 0, -1, 1, 0, 0, 2, 0, 0, 0, 0],
  [1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, -1, -1, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [1, 1, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1],
  [1, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0],
  [1, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, -2],
  [1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, -1, 0],
  [1, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1],
  [1, 1, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0],
  [1, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2],
  [1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0],
  [1, -1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0]
]

private def dic6WList : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
  [-1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2, 1],
  [1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2],
  [1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, 1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1],
  [1, 1, -2, 1, 1, -2, 1, 1, -2, 1, 1, -2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2],
  [-1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1],
  [-1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2],
  [1, 2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2, 1],
  [-1, 1, 2, 1, -1, -2, -1, 1, 2, 1, -1, -2, 1, -1, -2, -1, 1, 2, 1, -1, -2, -1, 1, 2],
  [-2, 0, 6, 0, -2, 0, 6, 0, -2, 0, 6, 0, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2],
  [0, -2, 0, 6, 0, -2, 0, 6, 0, -2, 0, 6, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0],
  [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 6, 0, -2, 0, 6, 0, -2, 0, 6, 0, -2, 0],
  [-2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, 6, 0, -2, 0, 6, 0, -2, 0, 6, 0, -2],
  [0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, -2, 0, 6, 0, -2, 0, 6, 0, -2, 0, 6, 0],
  [-2, 0, -2, 0, -2, 0, -2, 0, -2, 0, -2, 0, 0, -2, 0, 6, 0, -2, 0, 6, 0, -2, 0, 6],
  [-12, 0, 0, 0, 12, 0, 12, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -4, 0, 4, 0, 8, 0, 4, 0, -4, 0, -8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -12, 0, -12, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, 0, -4, 0, -8, 0, -4, 0, 4, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 12, 0, 12, 0, 0, 0, -12, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 4, 0, 8, 0, 4, 0, -4, 0, -8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, -12, 0, 0, 0, 12, 0, 12],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, -4, 0, -8, 0, -4, 0, 4, 0, 8, 0]
]

private def dic6AdjLit : List (List ℤ) := [
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
]
private def dic6BlockLit : List (List ℤ) := [
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
]
private def dic6BlockLitT : List (List ℤ) := [
  [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0]
]
private def dic6Eye24ScaledLit : List (List ℤ) := [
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
private def dic6VListT : List (List ℤ) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1],
  [-1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  [1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1],
  [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0],
  [1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
  [-1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0],
  [-1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
  [1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0],
  [-1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1],
  [-1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0],
  [-1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
  [0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0],
  [-1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
  [-1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -2, 0, -1, 0, 1, 0, 2, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 0, -2, 0, -1, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -1, 0, 1, 0, 2, 0, 1, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -2, 0, -1, 0, 1, 0, 2, 0, 1, 0]
]
private def dic6WListT : List (List ℤ) := [
  [1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -2, 0, 0, -2, 0, -2, -12, 0, 0, 4, 0, 0, 0, 0],
  [1, -1, -2, -1, -2, 1, 2, -1, 2, 1, 0, -2, -2, 0, -2, 0, 0, -4, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, -2, 1, -2, -1, 2, 1, 2, 6, 0, 0, -2, 0, -2, 0, 0, 0, -4, 0, 0, 0, 0],
  [1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, 6, -2, 0, -2, 0, 0, 4, -12, 0, 0, 0, 0, 0],
  [1, 1, 2, 1, -2, 1, 2, -1, -2, -1, -2, 0, 0, -2, 0, -2, 12, 0, 0, -8, 0, 0, 0, 0],
  [1, -1, 1, 2, 1, -2, -1, 2, -1, -2, 0, -2, -2, 0, -2, 0, 0, 8, -12, 0, 0, 0, 0, 0],
  [1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 6, 0, 0, -2, 0, -2, 12, 0, 0, -4, 0, 0, 0, 0],
  [1, -1, -2, -1, -2, 1, 2, -1, 2, 1, 0, 6, -2, 0, -2, 0, 0, 4, 0, 0, 0, 0, 0, 0],
  [1, 1, -1, -2, 1, -2, -1, 2, 1, 2, -2, 0, 0, -2, 0, -2, 0, 0, 0, 4, 0, 0, 0, 0],
  [1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 0, -2, -2, 0, -2, 0, 0, -4, 12, 0, 0, 0, 0, 0],
  [1, 1, 2, 1, -2, 1, 2, -1, -2, -1, 6, 0, 0, -2, 0, -2, -12, 0, 0, 8, 0, 0, 0, 0],
  [1, -1, 1, 2, 1, -2, -1, 2, -1, -2, 0, 6, -2, 0, -2, 0, 0, -8, 12, 0, 0, 0, 0, 0],
  [1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, -2, 6, 0, -2, 0, 0, 0, 0, 0, -12, 0, 0, 4],
  [1, 1, -2, -1, 2, -1, 2, -1, -2, -1, -2, 0, 0, 6, 0, -2, 0, 0, 0, 0, 0, -4, 0, 0],
  [1, -1, -1, -2, -1, 2, -1, 2, -1, -2, 0, -2, -2, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, -4],
  [1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -2, 0, 0, -2, 0, 6, 0, 0, 0, 0, 0, 4, -12, 0],
  [1, -1, 2, 1, 2, -1, 2, -1, 2, 1, 0, -2, 6, 0, -2, 0, 0, 0, 0, 0, 12, 0, 0, -8],
  [1, 1, 1, 2, -1, 2, -1, 2, 1, 2, -2, 0, 0, 6, 0, -2, 0, 0, 0, 0, 0, 8, -12, 0],
  [1, -1, -1, 1, -1, -1, -1, -1, -1, 1, 0, -2, -2, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, -4],
  [1, 1, -2, -1, 2, -1, 2, -1, -2, -1, -2, 0, 0, -2, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0],
  [1, -1, -1, -2, -1, 2, -1, 2, -1, -2, 0, -2, 6, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 4],
  [1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -2, 0, 0, 6, 0, -2, 0, 0, 0, 0, 0, -4, 12, 0],
  [1, -1, 2, 1, 2, -1, 2, -1, 2, 1, 0, -2, -2, 0, 6, 0, 0, 0, 0, 0, -12, 0, 0, 8],
  [1, 1, 1, 2, -1, 2, -1, 2, 1, 2, -2, 0, 0, -2, 0, 6, 0, 0, 0, 0, 0, -8, 12, 0]
]
private def dic6AVLit : List (List ℤ) := [
  [4, -4, -3, 3, -3, -3, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, -3, -1, 0, 0, 0, 0, 0],
  [4, 4, -3, 0, 3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -3, 0, 0, 0, 0],
  [4, -4, 0, -3, 0, 3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, -3, -2, 0, 0, 0, 0, 0],
  [4, 4, 3, -3, -3, -3, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, -3, 0, 0, 0, 0],
  [4, -4, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [4, 4, 0, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [4, -4, -3, 3, -3, -3, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0],
  [4, 4, -3, 0, 3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0],
  [4, -4, 0, -3, 0, 3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0],
  [4, 4, 3, -3, -3, -3, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0, 0, 0],
  [4, -4, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [4, 4, 0, 3, 0, 3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [4, 4, -3, 3, 3, 3, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -1, 0],
  [4, -4, -3, 0, -3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -3],
  [4, 4, 0, -3, 0, -3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, -2, 0],
  [4, -4, 3, -3, 3, 3, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -3],
  [4, 4, 3, 0, -3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
  [4, -4, 0, 3, 0, -3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [4, 4, -3, 3, 3, 3, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0],
  [4, -4, -3, 0, -3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3],
  [4, 4, 0, -3, 0, -3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0],
  [4, -4, 3, -3, 3, 3, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 3],
  [4, 4, 3, 0, -3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [4, -4, 0, 3, 0, -3, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
]

private lemma dic6Adj_eq_ofListMat :
    dic6Graph.adjMatrix ℤ = ofListMat 24 dic6AdjLit := by
  have hmk : mkListMat 24 (fun i j => if dic6AdjBool i j then (1 : ℤ) else 0) = dic6AdjLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  simp only [dic6Graph, Matrix.of_apply]
  by_cases h : dic6AdjBool i j = true <;> simp [h]

private lemma dic6Block_eq_ofListMat :
    dic6BlockMatrix = ofListMat 24 dic6BlockLit := by
  have hmk : mkListMat 24 (fun i j => dic6BlockMatrix i j) = dic6BlockLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  rfl

private lemma dic6Eye24Scaled_eq :
    (24 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) = ofListMat 24 dic6Eye24ScaledLit := by
  have hmk : mkListMat 24 (fun i j => if i = j then (24 : ℤ) else 0) = dic6Eye24ScaledLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.one_apply]

private lemma dic6_AV_eq_VB :
    dic6Graph.adjMatrix ℤ * ofListMat 24 dic6VList =
      ofListMat 24 dic6VList * dic6BlockMatrix := by
  rw [dic6Adj_eq_ofListMat, dic6Block_eq_ofListMat]
  have hL : ofListMat 24 dic6AdjLit * ofListMat 24 dic6VList = ofListMat 24 dic6AVLit :=
    ofListMat_mul_eq_of_listMulT 24 dic6AdjLit dic6VList dic6VListT dic6AVLit rfl rfl rfl rfl
  have hR : ofListMat 24 dic6VList * ofListMat 24 dic6BlockLit = ofListMat 24 dic6AVLit :=
    ofListMat_mul_eq_of_listMulT 24 dic6VList dic6BlockLit dic6BlockLitT dic6AVLit rfl rfl rfl rfl
  rw [hL, hR]

private lemma dic6_VW_eq_24 :
    ofListMat 24 dic6VList * ofListMat 24 dic6WList =
      (24 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
  rw [dic6Eye24Scaled_eq]
  exact ofListMat_mul_eq_of_listMulT 24 dic6VList dic6WList dic6WListT dic6Eye24ScaledLit
    rfl rfl rfl rfl

private lemma dic6_WV_eq_24 :
    ofListMat 24 dic6WList * ofListMat 24 dic6VList =
      (24 : ℤ) • (1 : Matrix (Fin 24) (Fin 24) ℤ) := by
  rw [dic6Eye24Scaled_eq]
  exact ofListMat_mul_eq_of_listMulT 24 dic6WList dic6VList dic6VListT dic6Eye24ScaledLit
    rfl rfl rfl rfl

/-- General block-diagonal determinant splitting on `Fin (m + n)` via `Matrix.det_fromBlocks_zero₂₁`. -/
private lemma det_split_block_diag {m n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + n)) (Fin (m + n)) R)
    (h12 : ∀ (i : Fin m) (j : Fin n), M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0)
    (h21 : ∀ (i : Fin n) (j : Fin m), M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0) :
    M.det =
      (Matrix.of fun i j : Fin m => M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))).det *
      (Matrix.of fun i j : Fin n => M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))).det := by
  have hre : M.reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin m => M (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)))
        0 0
        (Matrix.of fun i j : Fin n => M (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j))) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact h12 i j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact h21 i j
    · simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  calc M.det = (M.reindex finSumFinEquiv.symm finSumFinEquiv.symm).det :=
        (Matrix.det_reindex_self finSumFinEquiv.symm M).symm
    _ = _ := by rw [hre, Matrix.det_fromBlocks_zero₂₁]

/-- Determinant of any `Fin 24` matrix which is diagonal `d : Fin 16 → R` on `0..15` and
    four identical `2 × 2` blocks `[[a, b], [c, a]]` on `16..23`. -/
private lemma det_fin24_diag16_blocks4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 24) (Fin 24) R) (d : Fin 16 → R) (a b c : R)
    (hM : ∀ i j : Fin 24, M i j =
      if hi : i.val < 16 then
        if i = j then d ⟨i.val, hi⟩ else 0
      else if i = j then a
      else if (i.val % 2 == 0) && (j.val == i.val + 1) then b
      else if (i.val % 2 == 1) && (j.val + 1 == i.val) then c
      else 0) :
    M.det = (∏ i : Fin 16, d i) * (a * a - b * c) ^ 4 := by
  let e16 : Fin 16 ⊕ Fin 8 ≃ Fin 24 := finSumFinEquiv
  have hsplit1 : M.det =
      (Matrix.of fun i j : Fin 16 => M (e16 (Sum.inl i)) (e16 (Sum.inl j))).det *
      (Matrix.of fun i j : Fin 8 => M (e16 (Sum.inr i)) (e16 (Sum.inr j))).det := by
    refine det_split_block_diag (m := 16) (n := 8) M ?_ ?_
    · intro i j; rw [hM]
      have hlt : (finSumFinEquiv (m := 16) (n := 8) (Sum.inl i)).val < 16 := by
        simp [finSumFinEquiv]
      have hne : finSumFinEquiv (m := 16) (n := 8) (Sum.inl i) ≠
          finSumFinEquiv (m := 16) (n := 8) (Sum.inr j) := by
        intro h; have := congrArg Fin.val h; simp [finSumFinEquiv] at this; omega
      simp [hlt, hne]
    · intro i j; rw [hM]
      have hge : ¬((finSumFinEquiv (m := 16) (n := 8) (Sum.inr i)).val < 16) := by
        simp [finSumFinEquiv]
      have hne : finSumFinEquiv (m := 16) (n := 8) (Sum.inr i) ≠
          finSumFinEquiv (m := 16) (n := 8) (Sum.inl j) := by
        intro h; have := congrArg Fin.val h; simp [finSumFinEquiv] at this; omega
      have h1 : ¬(((finSumFinEquiv (m := 16) (n := 8) (Sum.inr i)).val % 2 == 0) &&
          ((finSumFinEquiv (m := 16) (n := 8) (Sum.inl j)).val ==
            (finSumFinEquiv (m := 16) (n := 8) (Sum.inr i)).val + 1)) = true := by
        simp [finSumFinEquiv]; omega
      have h2 : ¬(((finSumFinEquiv (m := 16) (n := 8) (Sum.inr i)).val % 2 == 1) &&
          ((finSumFinEquiv (m := 16) (n := 8) (Sum.inl j)).val + 1 ==
            (finSumFinEquiv (m := 16) (n := 8) (Sum.inr i)).val)) = true := by
        simp [finSumFinEquiv]; omega
      simp [hge, hne, h1, h2]
  let B8 : Matrix (Fin 8) (Fin 8) R :=
    Matrix.of fun i j : Fin 8 => M (e16 (Sum.inr i)) (e16 (Sum.inr j))
  have hB8_ent : ∀ i j : Fin 8, B8 i j =
      if i = j then a
      else if (i.val % 2 == 0) && (j.val == i.val + 1) then b
      else if (i.val % 2 == 1) && (j.val + 1 == i.val) then c
      else 0 := by
    intro i j
    change M (e16 (Sum.inr i)) (e16 (Sum.inr j)) = _
    rw [hM]
    have hge : ¬(16 + i.val < 16) := by omega
    have hval_i : (e16 (Sum.inr i)).val = 16 + i.val := by simp [e16, finSumFinEquiv]
    have hval_j : (e16 (Sum.inr j)).val = 16 + j.val := by simp [e16, finSumFinEquiv]
    have heq_iff : (e16 (Sum.inr i) = e16 (Sum.inr j)) ↔ i = j := by
      constructor
      · intro h; exact Sum.inr.inj (e16.injective h)
      · intro h; rw [h]
    have hmod : (16 + i.val) % 2 = i.val % 2 := by omega
    have hadd1 : (16 + j.val == 16 + i.val + 1) = (j.val == i.val + 1) := by
      simp; omega
    have hsub1 : (16 + j.val + 1 == 16 + i.val) = (j.val + 1 == i.val) := by
      simp; omega
    simp only [heq_iff, hval_i, hval_j, hge, ↓reduceDIte, hmod, hadd1, hsub1]
  have h16 : (Matrix.of fun i j : Fin 16 =>
      M (e16 (Sum.inl i)) (e16 (Sum.inl j))) = Matrix.diagonal d := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_apply]
    rw [hM]
    have hlt : (e16 (Sum.inl i)).val < 16 := by simp [e16, finSumFinEquiv]
    simp only [hlt, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      have hcast : (⟨(e16 (Sum.inl i)).val, hlt⟩ : Fin 16) = i := by
        ext; simp [e16, finSumFinEquiv]
      simp [hcast]
    · have hne : e16 (Sum.inl i) ≠ e16 (Sum.inl j) :=
        fun h => hij (Sum.inl.inj (e16.injective h))
      simp [hij, hne]
  -- Split B8 (2 + 6), B6 (2 + 4), B4 (2 + 2)
  have hB8_det : B8.det = (a * a - b * c) ^ 4 := by
    let e8 : Fin 2 ⊕ Fin 6 ≃ Fin 8 := finSumFinEquiv
    let e6 : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv
    let e4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    have hs1 := det_split_block_diag (m := 2) (n := 6) B8
      (fun i j => by rw [hB8_ent]; fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv])
      (fun i j => by rw [hB8_ent]; fin_cases i <;> fin_cases j <;> simp [finSumFinEquiv])
    let B6 : Matrix (Fin 6) (Fin 6) R :=
      Matrix.of fun i j : Fin 6 => B8 (e8 (Sum.inr i)) (e8 (Sum.inr j))
    have hs2 := det_split_block_diag (m := 2) (n := 4) B6
      (fun i j => by
        change B8 _ _ = 0; rw [hB8_ent]; fin_cases i <;> fin_cases j <;> simp [e8, finSumFinEquiv])
      (fun i j => by
        change B8 _ _ = 0; rw [hB8_ent]; fin_cases i <;> fin_cases j <;> simp [e8, finSumFinEquiv])
    let B4 : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of fun i j : Fin 4 => B6 (e6 (Sum.inr i)) (e6 (Sum.inr j))
    have hs3 := det_split_block_diag (m := 2) (n := 2) B4
      (fun i j => by
        change B8 _ _ = 0; rw [hB8_ent]; fin_cases i <;> fin_cases j <;> simp [e8, e6, finSumFinEquiv])
      (fun i j => by
        change B8 _ _ = 0; rw [hB8_ent]; fin_cases i <;> fin_cases j <;> simp [e8, e6, finSumFinEquiv])
    have hd0 : (Matrix.of fun i j : Fin 2 =>
        B8 (e8 (Sum.inl i)) (e8 (Sum.inl j))).det = a * a - b * c := by
      rw [Matrix.det_fin_two]; simp [hB8_ent, e8, finSumFinEquiv]
    have hd1 : (Matrix.of fun i j : Fin 2 =>
        B6 (e6 (Sum.inl i)) (e6 (Sum.inl j))).det = a * a - b * c := by
      rw [Matrix.det_fin_two]; simp [B6, hB8_ent, e8, e6, finSumFinEquiv]
    have hd2 : (Matrix.of fun i j : Fin 2 =>
        B4 (e4 (Sum.inl i)) (e4 (Sum.inl j))).det = a * a - b * c := by
      rw [Matrix.det_fin_two]; simp [B4, B6, hB8_ent, e8, e6, e4, finSumFinEquiv]
    have hd3 : (Matrix.of fun i j : Fin 2 =>
        B4 (e4 (Sum.inr i)) (e4 (Sum.inr j))).det = a * a - b * c := by
      rw [Matrix.det_fin_two]; simp [B4, B6, hB8_ent, e8, e6, e4, finSumFinEquiv]
    have h4 : B4.det = (a * a - b * c) * (a * a - b * c) := by rw [hs3, hd2, hd3]
    have h6 : B6.det = (a * a - b * c) * B4.det := by rw [hs2, hd1]
    have h8 : B8.det = (a * a - b * c) * B6.det := by rw [hs1, hd0]
    rw [h8, h6, h4]; ring
  rw [hsplit1, h16, Matrix.det_diagonal]
  change (∏ i : Fin 16, d i) * B8.det = _
  rw [hB8_det]

/-- Proposition 7.1(a) (`prop:dic6`, exact spectrum): The `24 × 24` characteristic polynomial of
    `Z = Cay(Dic₆, {x, x⁻¹, y, y³})` over `ℤ` is identically
    `(X - 4)(X + 4)(X - 3)²(X + 3)²(X² - 3)⁴(X - 1)²(X + 1)² X⁶`. -/
theorem dic6Graph_charpoly :
    (dic6Graph.adjMatrix ℤ).charpoly =
      (X - C 4) * (X + C 4) * (X - C 3) ^ 2 * (X + C 3) ^ 2 *
      (X ^ 2 - C 3) ^ 4 * (X - C 1) ^ 2 * (X + C 1) ^ 2 * X ^ 6 := by
  rw [charpoly_eq_of_scaled_similarity (dic6Graph.adjMatrix ℤ) dic6BlockMatrix
    (ofListMat 24 dic6VList) (ofListMat 24 dic6WList) 24 (by decide)
    dic6_AV_eq_VB dic6_VW_eq_24 dic6_WV_eq_24]
  rw [Matrix.charpoly]
  have hdet := det_fin24_diag16_blocks4 (Matrix.charmatrix dic6BlockMatrix)
    (fun i => X - C (dic6Diag16 i)) X (-C 3) (-C 1) (by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.charmatrix_apply_eq]
        simp only [dic6BlockMatrix, Matrix.of_apply]
        by_cases hi : i.val < 16
        · simp [hi]
        · have h1 : ((i.val % 2 == 0) && (i.val == i.val + 1)) = false := by simp
          have h2 : ((i.val % 2 == 1) && (i.val + 1 == i.val)) = false := by simp
          simp [hi, h1, h2]
      · rw [Matrix.charmatrix_apply_ne _ _ _ hij]
        simp only [dic6BlockMatrix, Matrix.of_apply, hij, ↓reduceIte]
        by_cases hi : i.val < 16
        · simp [hi]
        · simp only [hi, ↓reduceDIte]
          by_cases h1 : ((i.val % 2 == 0) && (j.val == i.val + 1)) = true
          · simp [h1]
          · by_cases h2 : ((i.val % 2 == 1) && (j.val + 1 == i.val)) = true
            · simp [h1, h2]
            · simp [h1, h2])
  rw [hdet]
  have hq : (X * X - -C (3 : ℤ) * -C (1 : ℤ) : ℤ[X]) = X ^ 2 - C 3 := by
    simp only [map_one, neg_mul_neg, mul_one, sq]
  rw [hq]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, dic6Diag16, List.getD,
    Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, map_neg, map_zero, map_one, map_ofNat, sub_neg_eq_add, sub_zero, mul_one]
  generalize (X - 4 : ℤ[X]) = p4m
  generalize (X + 4 : ℤ[X]) = p4p
  generalize (X - 3 : ℤ[X]) = p3m
  generalize (X + 3 : ℤ[X]) = p3p
  generalize (X ^ 2 - 3 : ℤ[X]) = pq
  generalize (X - 1 : ℤ[X]) = p1m
  generalize (X + 1 : ℤ[X]) = p1p
  generalize (X : ℤ[X]) = px
  ring

/-- Proposition 7.1(a) (`prop:dic6`, exact `3`-adic Bass–Ihara factorization):
    Directly from `dic6Graph.adjMatrix ℤ`, `(1 - X^2)^24 * det(I - X A_Z + 3 X^2 I)` factors
    over `Polynomial ℤ` into `𝔽₃`-elliptic factors (`a_3 ∈ {0, ±1, ±3}`) plus four copies of the
    genus-2 factor `(1 + 3 X^2 + 9 X^4)`! -/
theorem dic6Graph_ihara_3adic :
    (1 - X ^ 2) ^ 24 * (iharaMatrix (3 : ℤ) (dic6Graph.adjMatrix ℤ)).det =
      (1 - X ^ 2) ^ 25 * (1 - C 9 * X ^ 2) * (1 + C 3 * X ^ 2) ^ 6 *
      (1 - X + C 3 * X ^ 2) ^ 2 * (1 + X + C 3 * X ^ 2) ^ 2 *
      (1 - C 3 * X + C 3 * X ^ 2) ^ 2 * (1 + C 3 * X + C 3 * X ^ 2) ^ 2 *
      (1 + C 3 * X ^ 2 + C 9 * X ^ 4) ^ 4 := by
  rw [ihara_det_eq_of_scaled_similarity 3 (dic6Graph.adjMatrix ℤ) dic6BlockMatrix
    (ofListMat 24 dic6VList) (ofListMat 24 dic6WList) 24 (by decide)
    dic6_AV_eq_VB dic6_VW_eq_24 dic6_WV_eq_24]
  have hdet := det_fin24_diag16_blocks4 (iharaMatrix (3 : ℤ) dic6BlockMatrix)
    (fun i => 1 - C (dic6Diag16 i) * X + C 3 * X ^ 2)
    (1 + C 3 * X ^ 2) (-(C 3 * X)) (-X) (by
      intro i j
      simp only [iharaMatrix, RingHom.mapMatrix_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul,
        dic6BlockMatrix, Matrix.of_apply]
      by_cases hi : i.val < 16
      · simp only [hi, ↓reduceDIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_one, mul_comm X]
        · simp [hij]
      · simp only [hi, ↓reduceDIte]
        by_cases hij : i = j
        · subst hij
          have h1 : ¬((i.val % 2 == 0) && (i.val == i.val + 1)) = true := by simp
          have h2 : ¬((i.val % 2 == 1) && (i.val + 1 == i.val)) = true := by simp
          simp [h1, h2]
        · simp only [hij, ↓reduceIte]
          split_ifs <;> simp [mul_comm])
  rw [hdet]
  have hq : ((1 + C 3 * X ^ 2) * (1 + C 3 * X ^ 2) - -(C 3 * X) * -X : ℤ[X]) =
      1 + C 3 * X ^ 2 + C 9 * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hq]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, dic6Diag16, List.getD,
    Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, map_neg, map_zero, map_one, map_ofNat, neg_mul, sub_neg_eq_add,
    zero_mul, sub_zero, one_mul, mul_one]
  have h4 : (1 - 4 * X + 3 * X ^ 2 : ℤ[X]) * (1 + 4 * X + 3 * X ^ 2) =
      (1 - X ^ 2) * (1 - 9 * X ^ 2) := by ring
  rw [← mul_assoc (1 - 4 * X + 3 * X ^ 2), h4]
  generalize (1 - X ^ 2 : ℤ[X]) = q0
  generalize (1 - 9 * X ^ 2 : ℤ[X]) = q9
  generalize (1 + 3 * X ^ 2 : ℤ[X]) = qz
  generalize (1 - X + 3 * X ^ 2 : ℤ[X]) = q1m
  generalize (1 + X + 3 * X ^ 2 : ℤ[X]) = q1p
  generalize (1 - 3 * X + 3 * X ^ 2 : ℤ[X]) = q3m
  generalize (1 + 3 * X + 3 * X ^ 2 : ℤ[X]) = q3p
  generalize (1 + 3 * X ^ 2 + 9 * X ^ 4 : ℤ[X]) = qg2
  ring

/-- Proposition 7.1(a)&(c) (`NEG-M21`): Strict `3`-adic Ramanujan bound `3 < 2√3` on `ℝ`,
    plus canonical `3`-adic Schottky obstruction `tr(w_4) = 34`, `det(w_4) = 81`, `τ(w_4) = 1156/81 > 4`. -/
theorem dic6_ramanujan_and_canonical_schottky_obstruction :
    (3 : ℝ) < 2 * Real.sqrt 3 ∧
    let gX : Matrix (Fin 2) (Fin 2) ℤ := !![3, 0; 0, 1]
    let gY : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]
    let gYi : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
    let w4 := gY * gX * gYi * gX
    w4.trace = 34 ∧ w4.det = 81 ∧ (w4.trace : ℚ) ^ 2 / (w4.det : ℚ) = 1156 / 81 ∧
    (1156 / 81 : ℚ) > 4 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · have h3pos : (0 : ℝ) ≤ 3 := by norm_num
    have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt h3pos]; norm_num
    have hlt : (3 : ℝ) = Real.sqrt 9 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrt : 2 * Real.sqrt 3 = Real.sqrt 12 := by
      have : (0 : ℝ) ≤ 2 * Real.sqrt 3 := by positivity
      rw [← Real.sqrt_sq this, hsq]
    rw [hrt, hlt]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  · simp [Matrix.det_fin_two]
  · simp [Matrix.trace, Matrix.diag, Matrix.det_fin_two, Matrix.mul_apply]; norm_num

/-! ### 4. Literal Mathlib4 Raynaud Cokernel `K(Z)` & Constructive Gonality Witness `gon(Z) ≤ 8` -/

/-- The `23 × 23` reduced graph Laplacian `L̃_Z = (4I - A_Z)_{1..23, 1..23}` of `Dic₆` companion `Z`. -/
def dic6ReducedLaplacian : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j =>
    if i = j then 4 else -(dic6Graph.adjMatrix ℤ ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩)

/-- Exact Smith Normal Form invariant factors of `dic6ReducedLaplacian`: `[1^18, 4, 52, 52, 1820, 21840]`. -/
def dic6SnfDiag (i : Fin 23) : ℕ :=
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 52, 52, 1820, 21840] : List ℕ).getD i.val 1

private def snfUZList : List (List ℤ) := [
  [-24, 0, 0, 0, 0, -3, -263, -53, -3, -24, 0, 48, 153, 45, 3, 0, 0, -3, 62, 0, 0, 0, 24],
  [-129, 0, 0, 0, 0, -18, 139, 10, -30, 8, 0, -108, -112, -27, 66, 0, 0, -18, 65, 0, 0, -3, -64],
  [-51, 0, 0, 0, 0, -8, -91, 8, 2, 9, 0, -19, 42, -4, 33, 0, 0, -44, 103, 0, 0, -5, -11],
  [-128, 0, 0, 0, 0, 26, -146, -63, 28, -69, 0, -114, 35, -141, -25, 0, 0, -150, 34, 0, 0, 2, -46],
  [-224, 0, 0, 0, 0, 10, 663, 91, 12, -11, 0, -356, -398, -311, 36, 0, 0, -203, -36, 0, 0, -2, -177],
  [-124, 0, 0, 0, 0, -12, -123, -41, -6, -89, 0, 26, 338, 6, -1, 0, 0, -68, 18, 0, 0, 3, 13],
  [13, 0, 0, 0, 0, -2, 250, 153, 16, 42, 0, 58, 92, 65, 39, 0, 0, -27, 47, 0, 0, -10, 31],
  [294, 0, 0, 0, 0, 1, 427, 133, -1, 92, 0, 172, -147, 139, -45, 0, 0, 202, -218, 0, 0, 2, 85],
  [-7, 0, 0, 0, 0, -17, 61, -40, -32, -18, 0, 6, 4, 23, -1, 0, 0, 69, -72, 0, 0, 6, -7],
  [3, 0, 0, 0, 0, 1, 139, -72, -6, -60, 0, -69, -69, -116, -67, 0, 0, 4, -182, 0, 0, 13, -34],
  [-41, 0, 0, 0, 0, -10, -30, -73, -18, -15, 0, -89, -130, -73, -4, 0, 0, 4, -21, 0, 0, 5, -49],
  [-100, 0, 0, 0, 0, -16, -366, -99, -24, -49, 0, 34, 223, 61, 27, 0, 0, -2, 104, 0, 0, 1, 11],
  [-264052324, -614846228, -219796423, 94105111, 500593348, 1666508767, 9444765664, 1978014918, 442855883, 151909751, 98412817, 975086670, 1816436438, -504256884, -70291025, 7614, -175675384, -1301712744, -6960209394, -1471297278, -288156121, 95615905, 417416901],
  [-89, 0, 0, 0, 0, 10, -160, 12, 21, -22, 0, -5, 163, -9, 21, 0, 0, -104, 120, 0, 0, -6, 3],
  [-8, 0, 0, 0, 0, -1, -89, -18, -1, -8, 0, 16, 51, 15, 1, 0, 0, -1, 21, 0, 0, 0, 8],
  [228739883, 162214643, 98206498, -42046995, -224247347, -411728906, 3017298438, 911613300, 307231101, 44627526, -99644483, -820651109, -2574215333, 170322117, 143936211, -3402, -146538379, -262259431, -596155370, 151598103, 128723280, -42143729, -296667079],
  [577901557, 465211129, 261895286, -112129604, -597849851, -1194506895, 5948158814, 1910526076, 672870297, 86394949, -249587173, -2076965469, -6354143183, 470048745, 351194434, -9072, -325515331, -454617980, -514964118, 551018192, 343307937, -112554779, -759228310],
  [965481497, 1029799077, 500408464, -214247936, -1141598259, -2699301696, 2300489334, 1401717129, 653020475, 24166864, -407159972, -3486318938, -9933310970, 966990091, 530087334, -17334, -340112250, 188321329, 3657910517, 1686352908, 656000617, -215784615, -1312694502],
  [-2289272514, -1811508617, -1029654601, 440843208, 2350566926, 4644506515, -24510793109, -7790492168, -2723960330, -357158821, 989920911, 8225562591, 25255732912, -1839460628, -1398233003, 35667, 1314766800, 1918554484, 2600810237, -2087722241, -1349730780, 442424840, 3002075665],
  [3906047, -4001583, -7048, 2844, -4777, 11834585, 256412436, 63599416, 17889519, 3985825, -1967496, -13563312, -62210777, -1926503, 3988732, 0, -7978129, -29940347, -131491840, -17978100, -18081, 23201, -3877680],
  [-81992687, 83284613, 355, 4, 427761, -246426099, -5357636661, -1329105992, -373918091, -83283175, 41213491, 284988368, 1304829191, 40703384, -83303588, 0, 166586759, 624705784, 2743510588, 374427400, 20391, -428100, 81550380],
  [21941386004, 14759737225, 9220855042, -3947878152, -21057528588, -37264548755, 313606767074, 93111509500, 30961616672, 4661314013, -9588927738, -78668628098, -249093509017, 15757300252, 13984626540, -319406, -14700002505, -28153328928, -71477711672, 12120070082, 12087029195, -3954519656, -28317022460],
  [12635436083, -12836873324, -637749, 249008, -64595645, 37981885620, 825706547243, 204837767776, 57626815491, 12835420868, -6351274085, -43917826569, -201086325172, -6274254965, 12837980700, 23, -25673650484, -96278732229, -422829133732, -57708036665, -3907380, 66229403, -12566866724]
]

private def snfUZinvList : List (List ℤ) := [
  [-365, -28, -76, 43, -365, 87, 35, -358, 58, -74, 30, 37, 0, 8, -3669, 0, 0, 0, 0, 0, 0, 0, 0],
  [988, 244, 375, -152, 1676, -476, -65, 1691, -239, 459, -123, -277, 117970884, -3, 10140, 2043953200, 4614762356, 2580206316, 3637479475, -1327141, -3795836996, 116128161, -10008333],
  [2920, -605, -114, 200, -2354, 994, -585, -2113, -17, -946, -4, 1264, -6955126160, 157, 7860, -26023318640, -21352543197, -16331091340, -20116737142, 7213366, 5335379485, -642235844, 55350142],
  [-1003, 34, -888, -867, 3727, -1274, 1003, 2281, 319, 634, 146, -2282, 11612872457, -922, -2657, 38348896706, 22113551870, 19935357181, 23094690523, -8208509, 2887834201, 737308334, -63543823],
  [-253, 198, 260, 267, -809, 145, -72, -399, -37, 75, -14, 329, -5062278024, 271, 10270, -15360119772, -6038984344, -6740042272, -7276414160, 2558129, -4396251128, -232302781, 20020670],
  [-372, -14, -34, 25, -233, 64, 0, -214, 22, -46, 11, 45, 0, 21, -2063, 0, 0, 0, 0, 0, 0, 0, 0],
  [5, -40, -12, -13, -9, 28, -29, -24, -7, -42, -3, 39, 0, -11, -556, 0, 0, 0, 0, 0, 0, 0, 0],
  [372, 112, 43, 44, -24, -65, 69, 33, 15, 112, 6, -84, 0, 43, -326, 0, 0, 0, 0, 0, 0, 0, 0],
  [-228, 71, 16, 21, 38, -59, 62, 58, 15, 80, 8, -78, 0, 14, 1979, 0, 0, 0, 0, 0, 0, 0, 0],
  [-949, -9, 9, 1, -30, 30, -33, -10, -16, -19, -7, 48, 0, 19, 2104, 0, 0, 0, 0, 0, 0, 0, 0],
  [3917, 130, -62, 208, -865, 39, 239, -758, 184, 41, 91, -87, -210790220, 47, -680, -4029166908, -9246162887, -5152185188, -7274958926, 2654785, 7654154010, -232256322, 20016666],
  [1850, -42, 123, -121, 813, -152, -105, 730, -116, 64, -60, -37, 0, -84, 4358, 0, 0, 0, 0, 0, 0, 0, 0],
  [-456, 9, -32, 29, -201, 38, 26, -182, 29, -17, 15, 9, 0, 20, -1088, 0, 0, 0, 0, 0, 0, 0, 0],
  [-423, -33, -74, 46, -382, 95, 29, -370, 56, -81, 30, 53, 0, 11, -3808, 0, 0, 0, 0, 0, 0, 0, 0],
  [-586, 45, 10, 13, 63, -44, 45, 69, 14, 51, 6, -66, 0, -3, 3122, 0, 0, 0, 0, 0, 0, 0, 0],
  [-102, 127, 311, 76, 26, 25, -212, 303, -172, 110, -87, 279, 882453143, 201, -18603, 5288707627, 7981368511, 4927785650, 6639181508, -2409053, -5271181692, 211958667, -18267343],
  [-846, -352, -69, -87, -6, 236, -251, -122, -55, -372, -23, 348, 2042486, -120, -1324, 4770026, -1350722, 667901, -6, 41, 5074204, 0, 0],
  [-5, 80, 19, 21, -14, -45, 48, 20, 8, 81, 3, -66, 0, 35, 614, 0, 0, 0, 0, 0, 0, 0, 0],
  [391, -48, -5, -8, -60, 47, -47, -63, -13, -56, -6, 72, 0, -1, -2547, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2090, 200, -54, 80, -79, -140, 262, -60, 120, 195, 59, -306, 1844125, 12, 8069, 4306797, -1219779, 603166, 0, 37, 4581193, 0, 0],
  [193, -172, 15, -52, -4, 140, -197, -21, -75, -185, -35, 247, -31038610, -15, -2963, -72485418, 20537586, -10148301, 5453, -624, -77112248, 174, -15],
  [-78, 102, 247, 248, -868, 227, -156, -477, -56, -35, -25, 445, 0, 251, -12142, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1450, -4, 5, -3, -54, 43, -44, -27, -22, -21, -11, 54, 0, 33, 3238, 0, 0, 0, 0, 0, 0, 0, 0]
]

private def snfVZList : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -54512187, 0, 19, -130662268, 27073813, -22623191, -27641758, 73315, -6640923001, -401601628, 415337611],
  [365, 28, 76, -43, 365, -87, -35, 358, -58, 74, -30, -37, -221471346, -8, 3745, -530658791, 110724523, -91701988, -110579441, 292825, -26998011940, -1606400260, 1661343272],
  [863, -180, -76, -28, -276, 175, -122, -322, -6, -219, -3, 201, -934459220, -30, 1923, -3939112370, -4043854810, -2830426084, -14453906134, 67702205, 90502092344, -209958723289, 217139768307],
  [-62, -32, -238, -235, 932, -294, 223, 549, 73, 118, 33, -540, 3186759063, -244, -2650, 10431795879, 5824640966, 5338763654, 24595166536, -113547444, 52235603208, 357271163584, -369490610864],
  [-84, 23, 2, 4, 32, -26, 26, 32, 7, 29, 4, -36, -328720248, -1, 1363, -836303392, 35241569, -206073417, -564530770, 2337875, -34218950261, -8200544544, 8481021515],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -48880739, 0, 0, -114148340, 32247973, -15941938, 6999, -52527, -6318333920, 6020, -5880],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4402335, 0, -1, 10467106, -2531766, 1742606, 1462158, -4019, 543204476, 21138767, -21861389],
  [-5, 40, 12, 13, 9, -28, 29, 24, 7, 42, 3, -39, 63067481, 11, 552, 148007045, -39945766, 21703138, 5829224, 36016, 8056831888, 84555300, -87446848],
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262752450, 0, -363, 678374800, -2168031, 179034939, 532542510, -2259029, 26153816387, 7735611576, -8000185893],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 735940756, 0, -2720, 2199760083, 789515174, 932111280, 3957603879, -18040539, 37227388772, 57488311404, -59454536264],
  [974, 14, -19, 48, -215, 21, 48, -195, 44, -9, 22, -5, 283667311, 4, -1392, -33037040, -2033396508, -906786755, -5722467950, 27484261, 120263846404, -83125120249, 85968179795],
  [456, -9, 32, -29, 201, -38, -26, 182, -29, 17, -15, -9, 55816063, -20, 1070, 133543631, -28539204, 22867487, 26195170, -67556, 6824356894, 380438256, -393449793],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1919180, 0, 0, 4490323, -1352210, 672571, 5995, 435, 244016604, -6171, 6736],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1970509, 0, 0, 4612823, -1411683, 703382, 8410, 0, 249428047, -79, 515],
  [63, -35, -14, -16, 8, 20, -23, -12, -5, -35, -3, 23, 164366721, -14, -489, 396612715, -75073279, 72139807, 104777862, -329276, 19694875636, 1521850815, -1573901100],
  [-24, -5, 10, -49, 245, -51, -15, 205, -28, 28, -15, -43, 1327203145, -23, -6638, 4842575607, 3747141408, 2939246991, 14340466662, -66760280, -38125834234, 208310515052, -215435187329],
  [5, -80, -19, -21, 14, 45, -48, -20, -8, -81, -3, 66, 339292897, -35, -2090, 1053426124, 468114260, 486187573, 2147592339, -9853105, 12440243432, 31195960465, -32262929968],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72978894, 0, -369, 235699295, 124821293, 117695572, 536901438, -2476408, 1578053211, 7798991601, -8065733853],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1503418, 0, 0, 3519396, -1077061, 536653, 6414, 0, 190303332, -81, 436],
  [-391, 48, 5, 8, 60, -47, 47, 63, 13, 56, 6, -72, -16855370, 1, 2898, -101426549, -153671584, -94668375, -510696182, 2407112, 5280878642, -7418529064, 7672259375],
  [166, -76, -14, -18, -55, 67, -68, -70, -17, -87, -8, 94, 87634842, -11, -774, -30880643, -683168253, -309814469, -1938040925, 9297683, 39636169252, -28152271215, 29115140640],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1070140118, 0, -4591, 3311126965, 1446483827, 1516949945, 6679874294, -30627108, 40617726531, 97032239237, -100350951629],
  [-26, 6, 5, 5, -9, 0, 1, -2, 0, 4, 0, 1, 270225811, 4, -78, 643832541, -145052579, 106739315, 104767686, -218132, 33371744892, 1521753175, -1573800028]
]

private def snfVZinvList : List (List ℤ) := [
  [-311, -21, -3, 0, -21, 206, -1211, 9, 62, -93, 0, 18, 806, 77, -30, 21, 3, -71, 538, -9, 3, 0, 48],
  [-469, 156, -66, 3, 82, -85, 611, -42, -204, 65, 56, -238, -323, -72, 321, -74, 18, -119, 268, -75, 33, 44, -145],
  [-349, 55, -33, 5, 19, 122, -509, 125, -42, 39, 2, -99, 333, -99, 134, -42, 44, -271, 598, -111, 3, -18, -20],
  [-581, 269, 25, -2, 20, 514, -616, 7, 269, -306, 115, -471, 669, -511, 13, 94, 150, -660, 560, 29, -30, 123, -72],
  [-462, 535, -36, 2, 167, -64, 2985, 0, -68, -54, 188, -859, -1364, -973, 443, -25, 203, -786, -380, -55, -10, 180, -350],
  [-852, 118, 1, -3, -1, 117, -795, -41, 107, -353, 76, -235, 1567, -272, -4, 90, 68, -278, 387, 23, 3, 88, 23],
  [-87, -78, -39, 10, -29, -289, 710, 281, -170, 162, -73, 111, -18, -24, 75, -81, 27, -153, -48, -200, -6, -113, 76],
  [1541, -433, 45, -2, -86, -797, 1939, -33, -184, 367, -177, 749, -1620, 615, -318, -47, -202, 1025, -1795, 85, -1, -169, 166],
  [40, -16, 1, -6, 24, -204, 369, -212, -69, -46, 25, 44, -67, 129, 5, 19, -69, 365, -411, 112, 26, 49, -40],
  [263, 113, 67, -13, 33, -70, 878, -305, 175, -247, 94, -174, -233, -256, -146, 127, -4, 197, -874, 254, -7, 146, -80],
  [-13, 114, 4, -5, 59, 75, 114, -171, 20, -47, 64, -167, -287, -85, 75, 19, -4, 47, -17, 94, 13, 84, -112],
  [-727, 39, -27, -1, 5, 270, -1676, -67, 25, -173, 38, -82, 1263, 93, 71, 22, 2, -96, 884, -5, 23, 42, 9],
  [4702409888, 17997, 2571, 0, 17997, -2952697870, 39278311927, -7713, -53991, -29253215, 0, -15426, -2385797374, -5126341639, 25710, -17997, -2571, 262525035, -34248540894, 7713, -2571, 7187978, -41136],
  [-639, 98, -21, 6, -13, 309, -945, 196, 73, -103, 19, -196, 915, -232, 72, 1, 104, -546, 833, -132, -15, -5, 23],
  [-104, -7, -1, 0, -7, 70, -409, 3, 21, -31, 0, 6, 270, 26, -10, 7, 1, -24, 182, -3, 1, 0, 16],
  [3923115592, -8029, -1147, 0, -8029, -3357056175, 14739680061, 3441, 24087, 13070617, 0, 6882, -12892570661, 2037739647, -11470, 8029, 1147, 105384931, -5519998473, -3441, 1147, -3211648, 18352],
  [8715502400, -19264, -2752, 0, -19264, -7596753094, 29945723376, 8256, 57792, 34860523, 0, 16512, -30335716379, 5507406524, -27520, 19264, 2752, 216514424, -8682317055, -8256, 2752, -8564088, 44032],
  [9107527364, -36652, -5236, 0, -36652, -8658100250, 16774942356, 15708, 109956, 66608902, 0, 31416, -40479885864, 10839667794, -52360, 36652, 5236, 134788745, 9490997000, -15708, 5236, -16363503, 83776],
  [-8800531147, 18879, 2697, 0, 18879, 7648533792, -30688432483, -8091, -56637, -34264093, 0, -16182, 30359223827, -5403335409, 26970, -18879, -2697, -221466404, 9343118582, 8091, -2697, 8417522, -43152],
  [4102469, -14, -2, 0, -14, -3183955, 21998430, 6, 42, -37, 0, 12, -9493688, -174650, -20, 14, 2, 151423, -14199373, -6, 2, -2, 32],
  [-85761445, 0, 0, 0, 0, 66573276, -459679891, 0, 0, 0, 0, 0, 198716430, 3598256, 0, 0, 0, -3170156, 296433433, 0, 0, 0, 0],
  [216251114, -364, -52, 0, -364, -183948064, 834698532, 156, 1092, 674399, 0, 312, -697258715, 104542218, -520, 364, 52, 5949971, -332651506, -156, 52, -165671, 832],
  [31469509, 0, 0, 0, 0, -24428473, 168677747, 0, 0, -4, 0, 0, -72916447, -1320951, 0, 0, 0, 1163277, -108776179, 0, 0, 1, 0]
]

private def dic6LapLit : List (List ℤ) := [
  [4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [-1, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, -1, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, -1, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, -1, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0, 0],
  [-1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -1, 0, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -1, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -1, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4, -1],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 4]
]
private def eye23ZLit : List (List ℤ) := [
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
private def dic6SnfDiagLit : List (List ℤ) := [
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
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1820, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21840]
]
private def snfUZListT : List (List ℤ) := [
  [-24, -129, -51, -128, -224, -124, 13, 294, -7, 3, -41, -100, -264052324, -89, -8, 228739883, 577901557, 965481497, -2289272514, 3906047, -81992687, 21941386004, 12635436083],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -614846228, 0, 0, 162214643, 465211129, 1029799077, -1811508617, -4001583, 83284613, 14759737225, -12836873324],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -219796423, 0, 0, 98206498, 261895286, 500408464, -1029654601, -7048, 355, 9220855042, -637749],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 94105111, 0, 0, -42046995, -112129604, -214247936, 440843208, 2844, 4, -3947878152, 249008],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 500593348, 0, 0, -224247347, -597849851, -1141598259, 2350566926, -4777, 427761, -21057528588, -64595645],
  [-3, -18, -8, 26, 10, -12, -2, 1, -17, 1, -10, -16, 1666508767, 10, -1, -411728906, -1194506895, -2699301696, 4644506515, 11834585, -246426099, -37264548755, 37981885620],
  [-263, 139, -91, -146, 663, -123, 250, 427, 61, 139, -30, -366, 9444765664, -160, -89, 3017298438, 5948158814, 2300489334, -24510793109, 256412436, -5357636661, 313606767074, 825706547243],
  [-53, 10, 8, -63, 91, -41, 153, 133, -40, -72, -73, -99, 1978014918, 12, -18, 911613300, 1910526076, 1401717129, -7790492168, 63599416, -1329105992, 93111509500, 204837767776],
  [-3, -30, 2, 28, 12, -6, 16, -1, -32, -6, -18, -24, 442855883, 21, -1, 307231101, 672870297, 653020475, -2723960330, 17889519, -373918091, 30961616672, 57626815491],
  [-24, 8, 9, -69, -11, -89, 42, 92, -18, -60, -15, -49, 151909751, -22, -8, 44627526, 86394949, 24166864, -357158821, 3985825, -83283175, 4661314013, 12835420868],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 98412817, 0, 0, -99644483, -249587173, -407159972, 989920911, -1967496, 41213491, -9588927738, -6351274085],
  [48, -108, -19, -114, -356, 26, 58, 172, 6, -69, -89, 34, 975086670, -5, 16, -820651109, -2076965469, -3486318938, 8225562591, -13563312, 284988368, -78668628098, -43917826569],
  [153, -112, 42, 35, -398, 338, 92, -147, 4, -69, -130, 223, 1816436438, 163, 51, -2574215333, -6354143183, -9933310970, 25255732912, -62210777, 1304829191, -249093509017, -201086325172],
  [45, -27, -4, -141, -311, 6, 65, 139, 23, -116, -73, 61, -504256884, -9, 15, 170322117, 470048745, 966990091, -1839460628, -1926503, 40703384, 15757300252, -6274254965],
  [3, 66, 33, -25, 36, -1, 39, -45, -1, -67, -4, 27, -70291025, 21, 1, 143936211, 351194434, 530087334, -1398233003, 3988732, -83303588, 13984626540, 12837980700],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7614, 0, 0, -3402, -9072, -17334, 35667, 0, 0, -319406, 23],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -175675384, 0, 0, -146538379, -325515331, -340112250, 1314766800, -7978129, 166586759, -14700002505, -25673650484],
  [-3, -18, -44, -150, -203, -68, -27, 202, 69, 4, 4, -2, -1301712744, -104, -1, -262259431, -454617980, 188321329, 1918554484, -29940347, 624705784, -28153328928, -96278732229],
  [62, 65, 103, 34, -36, 18, 47, -218, -72, -182, -21, 104, -6960209394, 120, 21, -596155370, -514964118, 3657910517, 2600810237, -131491840, 2743510588, -71477711672, -422829133732],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1471297278, 0, 0, 151598103, 551018192, 1686352908, -2087722241, -17978100, 374427400, 12120070082, -57708036665],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -288156121, 0, 0, 128723280, 343307937, 656000617, -1349730780, -18081, 20391, 12087029195, -3907380],
  [0, -3, -5, 2, -2, 3, -10, 2, 6, 13, 5, 1, 95615905, -6, 0, -42143729, -112554779, -215784615, 442424840, 23201, -428100, -3954519656, 66229403],
  [24, -64, -11, -46, -177, 13, 31, 85, -7, -34, -49, 11, 417416901, 3, 8, -296667079, -759228310, -1312694502, 3002075665, -3877680, 81550380, -28317022460, -12566866724]
]
private def snfUZinvListT : List (List ℤ) := [
  [-365, 988, 2920, -1003, -253, -372, 5, 372, -228, -949, 3917, 1850, -456, -423, -586, -102, -846, -5, 391, -2090, 193, -78, -1450],
  [-28, 244, -605, 34, 198, -14, -40, 112, 71, -9, 130, -42, 9, -33, 45, 127, -352, 80, -48, 200, -172, 102, -4],
  [-76, 375, -114, -888, 260, -34, -12, 43, 16, 9, -62, 123, -32, -74, 10, 311, -69, 19, -5, -54, 15, 247, 5],
  [43, -152, 200, -867, 267, 25, -13, 44, 21, 1, 208, -121, 29, 46, 13, 76, -87, 21, -8, 80, -52, 248, -3],
  [-365, 1676, -2354, 3727, -809, -233, -9, -24, 38, -30, -865, 813, -201, -382, 63, 26, -6, -14, -60, -79, -4, -868, -54],
  [87, -476, 994, -1274, 145, 64, 28, -65, -59, 30, 39, -152, 38, 95, -44, 25, 236, -45, 47, -140, 140, 227, 43],
  [35, -65, -585, 1003, -72, 0, -29, 69, 62, -33, 239, -105, 26, 29, 45, -212, -251, 48, -47, 262, -197, -156, -44],
  [-358, 1691, -2113, 2281, -399, -214, -24, 33, 58, -10, -758, 730, -182, -370, 69, 303, -122, 20, -63, -60, -21, -477, -27],
  [58, -239, -17, 319, -37, 22, -7, 15, 15, -16, 184, -116, 29, 56, 14, -172, -55, 8, -13, 120, -75, -56, -22],
  [-74, 459, -946, 634, 75, -46, -42, 112, 80, -19, 41, 64, -17, -81, 51, 110, -372, 81, -56, 195, -185, -35, -21],
  [30, -123, -4, 146, -14, 11, -3, 6, 8, -7, 91, -60, 15, 30, 6, -87, -23, 3, -6, 59, -35, -25, -11],
  [37, -277, 1264, -2282, 329, 45, 39, -84, -78, 48, -87, -37, 9, 53, -66, 279, 348, -66, 72, -306, 247, 445, 54],
  [0, 117970884, -6955126160, 11612872457, -5062278024, 0, 0, 0, 0, 0, -210790220, 0, 0, 0, 0, 882453143, 2042486, 0, 0, 1844125, -31038610, 0, 0],
  [8, -3, 157, -922, 271, 21, -11, 43, 14, 19, 47, -84, 20, 11, -3, 201, -120, 35, -1, 12, -15, 251, 33],
  [-3669, 10140, 7860, -2657, 10270, -2063, -556, -326, 1979, 2104, -680, 4358, -1088, -3808, 3122, -18603, -1324, 614, -2547, 8069, -2963, -12142, 3238],
  [0, 2043953200, -26023318640, 38348896706, -15360119772, 0, 0, 0, 0, 0, -4029166908, 0, 0, 0, 0, 5288707627, 4770026, 0, 0, 4306797, -72485418, 0, 0],
  [0, 4614762356, -21352543197, 22113551870, -6038984344, 0, 0, 0, 0, 0, -9246162887, 0, 0, 0, 0, 7981368511, -1350722, 0, 0, -1219779, 20537586, 0, 0],
  [0, 2580206316, -16331091340, 19935357181, -6740042272, 0, 0, 0, 0, 0, -5152185188, 0, 0, 0, 0, 4927785650, 667901, 0, 0, 603166, -10148301, 0, 0],
  [0, 3637479475, -20116737142, 23094690523, -7276414160, 0, 0, 0, 0, 0, -7274958926, 0, 0, 0, 0, 6639181508, -6, 0, 0, 0, 5453, 0, 0],
  [0, -1327141, 7213366, -8208509, 2558129, 0, 0, 0, 0, 0, 2654785, 0, 0, 0, 0, -2409053, 41, 0, 0, 37, -624, 0, 0],
  [0, -3795836996, 5335379485, 2887834201, -4396251128, 0, 0, 0, 0, 0, 7654154010, 0, 0, 0, 0, -5271181692, 5074204, 0, 0, 4581193, -77112248, 0, 0],
  [0, 116128161, -642235844, 737308334, -232302781, 0, 0, 0, 0, 0, -232256322, 0, 0, 0, 0, 211958667, 0, 0, 0, 0, 174, 0, 0],
  [0, -10008333, 55350142, -63543823, 20020670, 0, 0, 0, 0, 0, 20016666, 0, 0, 0, 0, -18267343, 0, 0, 0, 0, -15, 0, 0]
]
private def snfVZListT : List (List ℤ) := [
  [0, 365, 863, -62, -84, 0, 0, -5, -1, 0, 974, 456, 0, 0, 63, -24, 5, 0, 0, -391, 166, 0, -26],
  [0, 28, -180, -32, 23, 0, 0, 40, 0, 0, 14, -9, 0, 0, -35, -5, -80, 0, 0, 48, -76, 0, 6],
  [0, 76, -76, -238, 2, 0, 0, 12, 0, 0, -19, 32, 0, 0, -14, 10, -19, 0, 0, 5, -14, 0, 5],
  [0, -43, -28, -235, 4, 0, 0, 13, 0, 0, 48, -29, 0, 0, -16, -49, -21, 0, 0, 8, -18, 0, 5],
  [0, 365, -276, 932, 32, 0, 0, 9, 0, 0, -215, 201, 0, 0, 8, 245, 14, 0, 0, 60, -55, 0, -9],
  [0, -87, 175, -294, -26, 0, 0, -28, 0, 0, 21, -38, 0, 0, 20, -51, 45, 0, 0, -47, 67, 0, 0],
  [0, -35, -122, 223, 26, 0, 0, 29, 0, 0, 48, -26, 0, 0, -23, -15, -48, 0, 0, 47, -68, 0, 1],
  [0, 358, -322, 549, 32, 0, 0, 24, 0, 0, -195, 182, 0, 0, -12, 205, -20, 0, 0, 63, -70, 0, -2],
  [0, -58, -6, 73, 7, 0, 0, 7, 0, 0, 44, -29, 0, 0, -5, -28, -8, 0, 0, 13, -17, 0, 0],
  [0, 74, -219, 118, 29, 0, 0, 42, 0, 0, -9, 17, 0, 0, -35, 28, -81, 0, 0, 56, -87, 0, 4],
  [0, -30, -3, 33, 4, 0, 0, 3, 0, 0, 22, -15, 0, 0, -3, -15, -3, 0, 0, 6, -8, 0, 0],
  [0, -37, 201, -540, -36, 0, 0, -39, 0, 0, -5, -9, 0, 0, 23, -43, 66, 0, 0, -72, 94, 0, 1],
  [-54512187, -221471346, -934459220, 3186759063, -328720248, -48880739, 4402335, 63067481, 262752450, 735940756, 283667311, 55816063, 1919180, 1970509, 164366721, 1327203145, 339292897, 72978894, 1503418, -16855370, 87634842, 1070140118, 270225811],
  [0, -8, -30, -244, -1, 0, 0, 11, 0, 0, 4, -20, 0, 0, -14, -23, -35, 0, 0, 1, -11, 0, 4],
  [19, 3745, 1923, -2650, 1363, 0, -1, 552, -363, -2720, -1392, 1070, 0, 0, -489, -6638, -2090, -369, 0, 2898, -774, -4591, -78],
  [-130662268, -530658791, -3939112370, 10431795879, -836303392, -114148340, 10467106, 148007045, 678374800, 2199760083, -33037040, 133543631, 4490323, 4612823, 396612715, 4842575607, 1053426124, 235699295, 3519396, -101426549, -30880643, 3311126965, 643832541],
  [27073813, 110724523, -4043854810, 5824640966, 35241569, 32247973, -2531766, -39945766, -2168031, 789515174, -2033396508, -28539204, -1352210, -1411683, -75073279, 3747141408, 468114260, 124821293, -1077061, -153671584, -683168253, 1446483827, -145052579],
  [-22623191, -91701988, -2830426084, 5338763654, -206073417, -15941938, 1742606, 21703138, 179034939, 932111280, -906786755, 22867487, 672571, 703382, 72139807, 2939246991, 486187573, 117695572, 536653, -94668375, -309814469, 1516949945, 106739315],
  [-27641758, -110579441, -14453906134, 24595166536, -564530770, 6999, 1462158, 5829224, 532542510, 3957603879, -5722467950, 26195170, 5995, 8410, 104777862, 14340466662, 2147592339, 536901438, 6414, -510696182, -1938040925, 6679874294, 104767686],
  [73315, 292825, 67702205, -113547444, 2337875, -52527, -4019, 36016, -2259029, -18040539, 27484261, -67556, 435, 0, -329276, -66760280, -9853105, -2476408, 0, 2407112, 9297683, -30627108, -218132],
  [-6640923001, -26998011940, 90502092344, 52235603208, -34218950261, -6318333920, 543204476, 8056831888, 26153816387, 37227388772, 120263846404, 6824356894, 244016604, 249428047, 19694875636, -38125834234, 12440243432, 1578053211, 190303332, 5280878642, 39636169252, 40617726531, 33371744892],
  [-401601628, -1606400260, -209958723289, 357271163584, -8200544544, 6020, 21138767, 84555300, 7735611576, 57488311404, -83125120249, 380438256, -6171, -79, 1521850815, 208310515052, 31195960465, 7798991601, -81, -7418529064, -28152271215, 97032239237, 1521753175],
  [415337611, 1661343272, 217139768307, -369490610864, 8481021515, -5880, -21861389, -87446848, -8000185893, -59454536264, 85968179795, -393449793, 6736, 515, -1573901100, -215435187329, -32262929968, -8065733853, 436, 7672259375, 29115140640, -100350951629, -1573800028]
]
private def snfVZinvListT : List (List ℤ) := [
  [-311, -469, -349, -581, -462, -852, -87, 1541, 40, 263, -13, -727, 4702409888, -639, -104, 3923115592, 8715502400, 9107527364, -8800531147, 4102469, -85761445, 216251114, 31469509],
  [-21, 156, 55, 269, 535, 118, -78, -433, -16, 113, 114, 39, 17997, 98, -7, -8029, -19264, -36652, 18879, -14, 0, -364, 0],
  [-3, -66, -33, 25, -36, 1, -39, 45, 1, 67, 4, -27, 2571, -21, -1, -1147, -2752, -5236, 2697, -2, 0, -52, 0],
  [0, 3, 5, -2, 2, -3, 10, -2, -6, -13, -5, -1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-21, 82, 19, 20, 167, -1, -29, -86, 24, 33, 59, 5, 17997, -13, -7, -8029, -19264, -36652, 18879, -14, 0, -364, 0],
  [206, -85, 122, 514, -64, 117, -289, -797, -204, -70, 75, 270, -2952697870, 309, 70, -3357056175, -7596753094, -8658100250, 7648533792, -3183955, 66573276, -183948064, -24428473],
  [-1211, 611, -509, -616, 2985, -795, 710, 1939, 369, 878, 114, -1676, 39278311927, -945, -409, 14739680061, 29945723376, 16774942356, -30688432483, 21998430, -459679891, 834698532, 168677747],
  [9, -42, 125, 7, 0, -41, 281, -33, -212, -305, -171, -67, -7713, 196, 3, 3441, 8256, 15708, -8091, 6, 0, 156, 0],
  [62, -204, -42, 269, -68, 107, -170, -184, -69, 175, 20, 25, -53991, 73, 21, 24087, 57792, 109956, -56637, 42, 0, 1092, 0],
  [-93, 65, 39, -306, -54, -353, 162, 367, -46, -247, -47, -173, -29253215, -103, -31, 13070617, 34860523, 66608902, -34264093, -37, 0, 674399, -4],
  [0, 56, 2, 115, 188, 76, -73, -177, 25, 94, 64, 38, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [18, -238, -99, -471, -859, -235, 111, 749, 44, -174, -167, -82, -15426, -196, 6, 6882, 16512, 31416, -16182, 12, 0, 312, 0],
  [806, -323, 333, 669, -1364, 1567, -18, -1620, -67, -233, -287, 1263, -2385797374, 915, 270, -12892570661, -30335716379, -40479885864, 30359223827, -9493688, 198716430, -697258715, -72916447],
  [77, -72, -99, -511, -973, -272, -24, 615, 129, -256, -85, 93, -5126341639, -232, 26, 2037739647, 5507406524, 10839667794, -5403335409, -174650, 3598256, 104542218, -1320951],
  [-30, 321, 134, 13, 443, -4, 75, -318, 5, -146, 75, 71, 25710, 72, -10, -11470, -27520, -52360, 26970, -20, 0, -520, 0],
  [21, -74, -42, 94, -25, 90, -81, -47, 19, 127, 19, 22, -17997, 1, 7, 8029, 19264, 36652, -18879, 14, 0, 364, 0],
  [3, 18, 44, 150, 203, 68, 27, -202, -69, -4, -4, 2, -2571, 104, 1, 1147, 2752, 5236, -2697, 2, 0, 52, 0],
  [-71, -119, -271, -660, -786, -278, -153, 1025, 365, 197, 47, -96, 262525035, -546, -24, 105384931, 216514424, 134788745, -221466404, 151423, -3170156, 5949971, 1163277],
  [538, 268, 598, 560, -380, 387, -48, -1795, -411, -874, -17, 884, -34248540894, 833, 182, -5519998473, -8682317055, 9490997000, 9343118582, -14199373, 296433433, -332651506, -108776179],
  [-9, -75, -111, 29, -55, 23, -200, 85, 112, 254, 94, -5, 7713, -132, -3, -3441, -8256, -15708, 8091, -6, 0, -156, 0],
  [3, 33, 3, -30, -10, 3, -6, -1, 26, -7, 13, 23, -2571, -15, 1, 1147, 2752, 5236, -2697, 2, 0, 52, 0],
  [0, 44, -18, 123, 180, 88, -113, -169, 49, 146, 84, 42, 7187978, -5, 0, -3211648, -8564088, -16363503, 8417522, -2, 0, -165671, 1],
  [48, -145, -20, -72, -350, 23, 76, 166, -40, -80, -112, 9, -41136, 23, 16, 18352, 44032, 83776, -43152, 32, 0, 832, 0]
]
private def snfUZ_LLit : List (List ℤ) := [
  [-311, -21, -3, 0, -21, 206, -1211, 9, 62, -93, 0, 18, 806, 77, -30, 21, 3, -71, 538, -9, 3, 0, 48],
  [-469, 156, -66, 3, 82, -85, 611, -42, -204, 65, 56, -238, -323, -72, 321, -74, 18, -119, 268, -75, 33, 44, -145],
  [-349, 55, -33, 5, 19, 122, -509, 125, -42, 39, 2, -99, 333, -99, 134, -42, 44, -271, 598, -111, 3, -18, -20],
  [-581, 269, 25, -2, 20, 514, -616, 7, 269, -306, 115, -471, 669, -511, 13, 94, 150, -660, 560, 29, -30, 123, -72],
  [-462, 535, -36, 2, 167, -64, 2985, 0, -68, -54, 188, -859, -1364, -973, 443, -25, 203, -786, -380, -55, -10, 180, -350],
  [-852, 118, 1, -3, -1, 117, -795, -41, 107, -353, 76, -235, 1567, -272, -4, 90, 68, -278, 387, 23, 3, 88, 23],
  [-87, -78, -39, 10, -29, -289, 710, 281, -170, 162, -73, 111, -18, -24, 75, -81, 27, -153, -48, -200, -6, -113, 76],
  [1541, -433, 45, -2, -86, -797, 1939, -33, -184, 367, -177, 749, -1620, 615, -318, -47, -202, 1025, -1795, 85, -1, -169, 166],
  [40, -16, 1, -6, 24, -204, 369, -212, -69, -46, 25, 44, -67, 129, 5, 19, -69, 365, -411, 112, 26, 49, -40],
  [263, 113, 67, -13, 33, -70, 878, -305, 175, -247, 94, -174, -233, -256, -146, 127, -4, 197, -874, 254, -7, 146, -80],
  [-13, 114, 4, -5, 59, 75, 114, -171, 20, -47, 64, -167, -287, -85, 75, 19, -4, 47, -17, 94, 13, 84, -112],
  [-727, 39, -27, -1, 5, 270, -1676, -67, 25, -173, 38, -82, 1263, 93, 71, 22, 2, -96, 884, -5, 23, 42, 9],
  [4702409888, 17997, 2571, 0, 17997, -2952697870, 39278311927, -7713, -53991, -29253215, 0, -15426, -2385797374, -5126341639, 25710, -17997, -2571, 262525035, -34248540894, 7713, -2571, 7187978, -41136],
  [-639, 98, -21, 6, -13, 309, -945, 196, 73, -103, 19, -196, 915, -232, 72, 1, 104, -546, 833, -132, -15, -5, 23],
  [-104, -7, -1, 0, -7, 70, -409, 3, 21, -31, 0, 6, 270, 26, -10, 7, 1, -24, 182, -3, 1, 0, 16],
  [3923115592, -8029, -1147, 0, -8029, -3357056175, 14739680061, 3441, 24087, 13070617, 0, 6882, -12892570661, 2037739647, -11470, 8029, 1147, 105384931, -5519998473, -3441, 1147, -3211648, 18352],
  [8715502400, -19264, -2752, 0, -19264, -7596753094, 29945723376, 8256, 57792, 34860523, 0, 16512, -30335716379, 5507406524, -27520, 19264, 2752, 216514424, -8682317055, -8256, 2752, -8564088, 44032],
  [9107527364, -36652, -5236, 0, -36652, -8658100250, 16774942356, 15708, 109956, 66608902, 0, 31416, -40479885864, 10839667794, -52360, 36652, 5236, 134788745, 9490997000, -15708, 5236, -16363503, 83776],
  [-35202124588, 75516, 10788, 0, 75516, 30594135168, -122753729932, -32364, -226548, -137056372, 0, -64728, 121436895308, -21613341636, 107880, -75516, -10788, -885865616, 37372474328, 32364, -10788, 33670088, -172608],
  [213328388, -728, -104, 0, -728, -165565660, 1143918360, 312, 2184, -1924, 0, 624, -493671776, -9081800, -1040, 728, 104, 7873996, -738367396, -312, 104, -104, 1664],
  [-4459595140, 0, 0, 0, 0, 3461810352, -23903354332, 0, 0, 0, 0, 0, 10333254360, 187109312, 0, 0, 0, -164848112, 15414538516, 0, 0, 0, 0],
  [393577027480, -662480, -94640, 0, -662480, -334785476480, 1519151328240, 283920, 1987440, 1227406180, 0, 567840, -1269010861300, 190266836760, -946400, 662480, 94640, 10828947220, -605425740920, -283920, 94640, -301521220, 1514240],
  [687294076560, 0, 0, 0, 0, -533517850320, 3683921994480, 0, 0, -87360, 0, 0, -1592495202480, -28849569840, 0, 0, 0, 25405969680, -2375671749360, 0, 0, 21840, 0]
]

private lemma dic6Lap_eq_ofListMat :
    dic6ReducedLaplacian = ofListMat 23 dic6LapLit := by
  have hmk : mkListMat 23 (fun i j =>
      if i = j then (4 : ℤ)
      else if dic6AdjBool ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ then (-1 : ℤ)
      else 0) = dic6LapLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp only [dic6ReducedLaplacian, Matrix.of_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, SimpleGraph.adjMatrix_apply]
    simp only [dic6Graph]
    by_cases h : dic6AdjBool ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = true <;> simp [h]

private lemma eye23Z_eq_ofListMat :
    (1 : Matrix (Fin 23) (Fin 23) ℤ) = ofListMat 23 eye23ZLit := by
  have hmk : mkListMat 23 (fun i j => if i = j then (1 : ℤ) else 0) = eye23ZLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.one_apply]

private lemma dic6SnfDiag_eq_ofListMat :
    Matrix.diagonal (fun i : Fin 23 => (dic6SnfDiag i : ℤ)) = ofListMat 23 dic6SnfDiagLit := by
  have hmk : mkListMat 23 (fun i j => if i = j then (dic6SnfDiag i : ℤ) else 0) = dic6SnfDiagLit := rfl
  rw [← hmk, ofListMat_mkListMat]
  ext i j
  simp [Matrix.diagonal_apply]

private lemma dic6_snf_U1 : ofListMat 23 snfUZList * ofListMat 23 snfUZinvList = 1 := by
  rw [eye23Z_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfUZList snfUZinvList snfUZinvListT eye23ZLit rfl rfl rfl rfl

private lemma dic6_snf_U2 : ofListMat 23 snfUZinvList * ofListMat 23 snfUZList = 1 := by
  rw [eye23Z_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfUZinvList snfUZList snfUZListT eye23ZLit rfl rfl rfl rfl

private lemma dic6_snf_V1 : ofListMat 23 snfVZList * ofListMat 23 snfVZinvList = 1 := by
  rw [eye23Z_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfVZList snfVZinvList snfVZinvListT eye23ZLit rfl rfl rfl rfl

private lemma dic6_snf_V2 : ofListMat 23 snfVZinvList * ofListMat 23 snfVZList = 1 := by
  rw [eye23Z_eq_ofListMat]
  exact ofListMat_mul_eq_of_listMulT 23 snfVZinvList snfVZList snfVZListT eye23ZLit rfl rfl rfl rfl

private lemma dic6_snf_UL : ofListMat 23 snfUZList * ofListMat 23 dic6LapLit = ofListMat 23 snfUZ_LLit :=
  ofListMat_mul_eq_of_listMulT 23 snfUZList dic6LapLit dic6LapLit snfUZ_LLit rfl rfl rfl rfl

private lemma dic6_snf_ULV :
    ofListMat 23 snfUZ_LLit * ofListMat 23 snfVZList = ofListMat 23 dic6SnfDiagLit :=
  ofListMat_mul_eq_of_listMulT 23 snfUZ_LLit snfVZList snfVZListT dic6SnfDiagLit rfl rfl rfl rfl

private lemma dic6_snf_identities :
    ofListMat 23 snfUZList * ofListMat 23 snfUZinvList = 1 ∧
    ofListMat 23 snfUZinvList * ofListMat 23 snfUZList = 1 ∧
    ofListMat 23 snfVZList * ofListMat 23 snfVZinvList = 1 ∧
    ofListMat 23 snfVZinvList * ofListMat 23 snfVZList = 1 ∧
    ofListMat 23 snfUZList * dic6ReducedLaplacian * ofListMat 23 snfVZList =
      Matrix.diagonal (fun i : Fin 23 => (dic6SnfDiag i : ℤ)) := by
  refine ⟨dic6_snf_U1, dic6_snf_U2, dic6_snf_V1, dic6_snf_V2, ?_⟩
  rw [dic6Lap_eq_ofListMat, dic6SnfDiag_eq_ofListMat, dic6_snf_UL]
  exact dic6_snf_ULV

private def dic6SnfPiEquiv :
    ((i : Fin 23) → ZMod (dic6SnfDiag i)) ≃+
      (ZMod 4 × ZMod 52 × ZMod 52 × ZMod 1820 × ZMod 21840) where
  toFun f := (f ⟨18, by decide⟩, f ⟨19, by decide⟩, f ⟨20, by decide⟩,
              f ⟨21, by decide⟩, f ⟨22, by decide⟩)
  invFun t i :=
    match i with
    | ⟨18, _⟩ => t.1
    | ⟨19, _⟩ => t.2.1
    | ⟨20, _⟩ => t.2.2.1
    | ⟨21, _⟩ => t.2.2.2.1
    | ⟨22, _⟩ => t.2.2.2.2
    | ⟨_, _⟩  => 0
  left_inv f := by
    ext i
    fin_cases i
    all_goals first | rfl | (change (0 : ZMod 1) = _; exact Subsingleton.elim _ _)
  right_inv t := by
    rcases t with ⟨a, b, c, d, e⟩
    rfl
  map_add' f g := rfl

/-- Proposition 7.1(a) (`prop:dic6`): Literal Mathlib4 additive group isomorphism of the
    `Dic₆` Raynaud component group
    `K(Z) = ℤ^23 / im(L̃_Z) ≃+ ℤ/4 ⊕ ℤ/52 ⊕ ℤ/52 ⊕ ℤ/1820 ⊕ ℤ/21840`
    with exact cardinality `|K(Z)| = 429,923,020,800 = 2^12 · 3 · 5^2 · 7^2 · 13^4`. -/
theorem dic6_raynaud_cokernel_iso_and_card :
    Nonempty (((Fin 23 → ℤ) ⧸ LinearMap.range dic6ReducedLaplacian.mulVecLin) ≃+
      (ZMod 4 × ZMod 52 × ZMod 52 × ZMod 1820 × ZMod 21840)) ∧
    Nat.card ((Fin 23 → ℤ) ⧸ LinearMap.range dic6ReducedLaplacian.mulVecLin) = 429923020800 ∧
    (429923020800 = 2 ^ 12 * 3 * 5 ^ 2 * 7 ^ 2 * 13 ^ 4) := by
  rcases dic6_snf_identities with ⟨hU1, hU2, hV1, hV2, hSNF⟩
  refine ⟨?_, ?_, by decide⟩
  · rcases cokernel_equiv_pi_zmod_of_unimodular dic6ReducedLaplacian
      (ofListMat 23 snfUZList) (ofListMat 23 snfUZinvList)
      (ofListMat 23 snfVZList) (ofListMat 23 snfVZinvList)
      dic6SnfDiag hU1 hU2 hV1 hV2 hSNF with ⟨e⟩
    exact ⟨e.trans dic6SnfPiEquiv⟩
  · rw [natCard_cokernel_of_unimodular dic6ReducedLaplacian
      (ofListMat 23 snfUZList) (ofListMat 23 snfUZinvList)
      (ofListMat 23 snfVZList) (ofListMat 23 snfVZinvList)
      dic6SnfDiag (by decide) hU1 hU2 hV1 hV2 hSNF]
    decide

/-- Reduced degree-8 two-coset divisor `D_{Dic_6} = ⟨y⟩ + x⟨y⟩ = {0,1,6,7,12,13,18,19}` on `Fin 24`. -/
def dic6GonDivisorFn (v : Fin 24) : ℤ :=
  if v.val == 0 || v.val == 1 || v.val == 6 || v.val == 7 ||
     v.val == 12 || v.val == 13 || v.val == 18 || v.val == 19 then 1 else 0

def dic6RingProj (u : Fin 24) : ℕ :=
  if u.val < 12 then u.val % 6 else (u.val - 12) % 6

private def dic6FiringScript (q v : Fin 24) : ℤ :=
  let rq := dic6RingProj q
  let rv := dic6RingProj v
  if rq == 0 || rq == 1 then 0
  else if rq == 2 || rq == 5 then (if rv == 0 || rv == 1 then 1 else 0)
  else (if rv == 0 || rv == 1 then 2 else if rv == 2 || rv == 5 then 1 else 0)

private lemma dic6LaplacianAction_eq_sum (f : Fin 24 → ℤ) (v : Fin 24) :
    graphLaplacianAction dic6Graph f v =
      ∑ w : Fin 24, if dic6AdjBool v w then f v - f w else 0 := by
  unfold graphLaplacianAction
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, dic6Graph]

/-- Proposition 7.1(a) (`prop:dic6` constructive Baker–Norine upper bound & `6`-ring):
    The reduced degree-8 two-coset divisor `D_{Dic_6}` is effective of degree `8` and has
    Baker–Norine rank `r_Z(D_{Dic_6}) ≥ 1`, directly proving `gon(Z) ≤ 8`, and `Z` projects
    onto the `6`-ring `C_6`. -/
theorem dic6_gonality_witness_and_six_ring :
    IsEffectiveDivisor dic6GonDivisorFn ∧
    divisorDeg dic6GonDivisorFn = 8 ∧
    HasPositiveDivisorRank dic6Graph dic6GonDivisorFn ∧
    HasDivisorialGonalityAtMost dic6Graph 8 ∧
    (∀ u v : Fin 24, dic6Graph.Adj u v →
      let ru := dic6RingProj u
      let rv := dic6RingProj v
      ru = rv ∨ (ru + 1) % 6 = rv ∨ (rv + 1) % 6 = ru) := by
  have heff : IsEffectiveDivisor dic6GonDivisorFn := by intro v; revert v; decide
  have hdeg : divisorDeg dic6GonDivisorFn = 8 := by unfold divisorDeg; decide
  have hpos_aux : ∀ q v : Fin 24,
      0 ≤ dic6GonDivisorFn v -
        ∑ w : Fin 24, if dic6AdjBool v w then dic6FiringScript q v - dic6FiringScript q w else 0 := by
    decide
  have hq_aux : ∀ q : Fin 24,
      1 ≤ dic6GonDivisorFn q -
        ∑ w : Fin 24, if dic6AdjBool q w then dic6FiringScript q q - dic6FiringScript q w else 0 := by
    decide
  have hrank : HasPositiveDivisorRank dic6Graph dic6GonDivisorFn := by
    intro q
    refine ⟨fun v => dic6GonDivisorFn v - graphLaplacianAction dic6Graph (dic6FiringScript q) v,
      ?_, ⟨dic6FiringScript q, fun _ => rfl⟩, ?_⟩
    · intro v
      dsimp only
      rw [dic6LaplacianAction_eq_sum]
      exact hpos_aux q v
    · dsimp only
      rw [dic6LaplacianAction_eq_sum]
      exact hq_aux q
  exact ⟨heff, hdeg, hrank, ⟨dic6GonDivisorFn, heff, hdeg, hrank⟩, by decide⟩

/-! ### 5. Theorem 7.2 (`thm:hurwitz_dic6`): Hurwitz `B₂ = Quaternion ℚ`, Corrected `w₄`, Falsifier `F33` & Universal All-Lengths `T₄` Projective Freeness -/

def hbA  : Quaternion ℚ := ⟨0, 1, 1, 0⟩
def hbB  : Quaternion ℚ := ⟨0, 1, -1, 0⟩
def hbTx : Quaternion ℚ := ⟨0, 1, 1, 1⟩
def hbTy : Quaternion ℚ := ⟨0, 1, -1, 1⟩
def hbW4 : Quaternion ℚ := ⟨5, 6, -2, 4⟩
def hbTxPert : Quaternion ℚ := ⟨1, 1, 1, 0⟩

/-- Theorem 7.2(a) (`thm:hurwitz_dic6`, `F33`): Hurwitz amalgam `a, b, t_x, t_y` inside
    Mathlib4's `Quaternion ℚ`, exact corrected length-4 relator `w_4 = 5 + 6i - 2j + 4k`
    (`trd = 10, nrd = 81, τ = 100/81 < 4, S_W = 4/9`), wrong-order relator `-1 - 8j + 4k`,
    and falsifier `F33` (`t'_x = 1 + i + j`). -/
theorem hurwitz_amalgam_corrected_w4_and_F33 :
    Quaternion.normSq hbA = 2 ∧ Quaternion.normSq hbB = 2 ∧
    Quaternion.normSq hbTx = 3 ∧ Quaternion.normSq hbTy = 3 ∧
    hbA * hbB = -(hbB * hbA) ∧
    hbTx * hbB = -(hbB * hbTx) ∧
    hbTy * hbA = -(hbA * hbTy) ∧
    ((hbTy * hbB) * (hbTx * hbA) * (hbB * hbTy) * (hbTx * hbA)) = (4 : ℚ) • hbW4 ∧
    ((hbTy * hbB) * (hbTx * hbA) * (hbTy * hbB) * (hbTx * hbA)) = (4 : ℚ) • (⟨-1, 0, -8, 4⟩ : Quaternion ℚ) ∧
    2 * hbW4.re = 10 ∧ Quaternion.normSq hbW4 = 81 ∧
    (2 * hbW4.re) ^ 2 / Quaternion.normSq hbW4 = 100 / 81 ∧ (100 / 81 : ℚ) < 4 ∧
    Quaternion.normSq hbTxPert = 3 ∧ 2 * hbTxPert.re = 2 ∧ hbTxPert * hbB ≠ -(hbB * hbTxPert) := by
  refine ⟨by simp [hbA, Quaternion.normSq_def']; norm_num,
          by simp [hbB, Quaternion.normSq_def']; norm_num,
          by simp [hbTx, Quaternion.normSq_def']; norm_num,
          by simp [hbTy, Quaternion.normSq_def']; norm_num,
          by ext <;> simp [hbA, hbB]; norm_num,
          by ext <;> simp [hbTx, hbB]; norm_num,
          by ext <;> simp [hbTy, hbA],
          by ext <;> simp [hbA, hbB, hbTx, hbTy, hbW4] <;> norm_num,
          by ext <;> simp [hbA, hbB, hbTx, hbTy] <;> norm_num,
          by simp [hbW4]; norm_num,
          by simp [hbW4, Quaternion.normSq_def']; norm_num,
          by simp [hbW4, Quaternion.normSq_def']; norm_num,
          by norm_num,
          by simp [hbTxPert, Quaternion.normSq_def']; norm_num,
          by simp [hbTxPert],
          ?_⟩
  intro h
  have h1 := congrArg QuaternionAlgebra.imI h
  simp [hbTxPert, hbB] at h1
  norm_num at h1

/-- Genuine Mathlib4 ring homomorphism `Quaternion (ZMod 3) →+* Matrix (Fin 2) (Fin 2) (ZMod 3)`
    from the Hensel `3`-adic splitting `√(-2) ≡ 1 (mod 3)`:
    `i ↦ !![1, 1; 1, 2]`, `j ↦ !![0, 2; 1, 0]`, `k ↦ !![1, 2; 2, 2]`. -/
def hurwitzMod3Hom : Quaternion (ZMod 3) →+* Matrix (Fin 2) (Fin 2) (ZMod 3) where
  toFun q :=
    !![q.re + q.imI + q.imK, q.imI + 2 * q.imJ + 2 * q.imK;
       q.imI + q.imJ + 2 * q.imK, q.re + 2 * q.imI + 2 * q.imK]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  map_mul' x y := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(x.imI * y.imI + x.imI * y.imK + x.imJ * y.imI + x.imJ * y.imJ +
        x.imJ * y.imK + x.imK * y.imI + x.imK * y.imJ + 2 * x.imK * y.imK)) * h3
    · linear_combination (-(x.imI * y.imI + 2 * x.imI * y.imK + 2 * x.imJ * y.imI +
        x.imJ * y.imK + x.imK * y.imI + x.imK * y.imJ + 2 * x.imK * y.imK)) * h3
    · linear_combination (-(x.imI * y.imI + 2 * x.imI * y.imK + x.imJ * y.imI +
        x.imK * y.imI + x.imK * y.imJ + 2 * x.imK * y.imK)) * h3
    · linear_combination (-(2 * x.imI * y.imI + 2 * x.imI * y.imK + x.imJ * y.imI +
        x.imJ * y.imJ + 2 * x.imK * y.imI + 2 * x.imK * y.imJ + 3 * x.imK * y.imK)) * h3
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Canonical reduction `RingHom` `Quaternion ℤ →+* Quaternion (ZMod 3)`. -/
def quatIntToZMod3 : Quaternion ℤ →+* Quaternion (ZMod 3) where
  toFun q := ⟨(q.re : ZMod 3), (q.imI : ZMod 3), (q.imJ : ZMod 3), (q.imK : ZMod 3)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> push_cast <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The four `T_4` Bruhat–Tits edge-inverters `e_0 = i+j+k`, `e_1 = -i-j+k`, `e_2 = i-j+k`, `e_3 = -i+j+k`
    directly inside `Quaternion ℤ`. -/
def hurwitzEdgeGen : Fin 4 → Quaternion ℤ
  | ⟨0, _⟩ => ⟨0, 1, 1, 1⟩
  | ⟨1, _⟩ => ⟨0, -1, -1, 1⟩
  | ⟨2, _⟩ => ⟨0, 1, -1, 1⟩
  | ⟨3, _⟩ => ⟨0, -1, 1, 1⟩

/-- Evaluate an arbitrary word of `T_4` edge-inverters as an exact product in `Quaternion ℤ`. -/
def evalHurwitzQuat : List (Fin 4) → Quaternion ℤ
  | [] => 1
  | [m] => hurwitzEdgeGen m
  | n :: m :: rest => hurwitzEdgeGen n * evalHurwitzQuat (m :: rest)

/-- Non-backtracking (reduced) word predicate on `List (Fin 4)`. -/
def IsReducedT4Word : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | n :: m :: rest => n ≠ m ∧ IsReducedT4Word (m :: rest)

private def hasImgLineZMod3 (m : Fin 4) (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : Prop :=
  M ≠ 0 ∧
  match m with
  | ⟨0, _⟩ => M 0 0 = 2 * M 1 0 ∧ M 0 1 = 2 * M 1 1
  | ⟨1, _⟩ => M 1 0 = 0 ∧ M 1 1 = 0
  | ⟨2, _⟩ => M 0 0 = M 1 0 ∧ M 0 1 = M 1 1
  | ⟨3, _⟩ => M 0 0 = 0 ∧ M 0 1 = 0

private lemma hasImgLineZMod3_base :
    ∀ m : Fin 4, hasImgLineZMod3 m (hurwitzMod3Hom (quatIntToZMod3 (hurwitzEdgeGen m))) := by
  intro m
  fin_cases m
  · refine ⟨fun h => ?_, by decide, by decide⟩
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M 0 0) h
    revert h0; decide
  · refine ⟨fun h => ?_, by decide, by decide⟩
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M 0 1) h
    revert h0; decide
  · refine ⟨fun h => ?_, by decide, by decide⟩
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M 0 0) h
    revert h0; decide
  · refine ⟨fun h => ?_, by decide, by decide⟩
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M 1 0) h
    revert h0; decide

private def edgeTupleZ3 : Fin 4 → ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
  | ⟨0, _⟩ => (2, 2, 1, 1)
  | ⟨1, _⟩ => (0, 2, 0, 0)
  | ⟨2, _⟩ => (2, 1, 2, 1)
  | ⟨3, _⟩ => (0, 0, 2, 0)

private def mulTupleZ3 (A B : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

private def hasImgLineTupleZ3 (m : Fin 4) (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : Bool :=
  let (a, b, c, d) := t
  (a != 0 || b != 0 || c != 0 || d != 0) &&
  match m with
  | ⟨0, _⟩ => (a == 2 * c) && (b == 2 * d)
  | ⟨1, _⟩ => (c == 0) && (d == 0)
  | ⟨2, _⟩ => (a == c) && (b == d)
  | ⟨3, _⟩ => (a == 0) && (b == 0)

private lemma hasImgLineTupleZ3_step :
    ∀ (m n : Fin 4), n ≠ m → ∀ (a b c d : ZMod 3),
      hasImgLineTupleZ3 m (a, b, c, d) = true →
      hasImgLineTupleZ3 n (mulTupleZ3 (edgeTupleZ3 n) (a, b, c, d)) = true := by
  decide

private lemma hasImgLine_iff_tuple (m : Fin 4) (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    hasImgLineZMod3 m M ↔ hasImgLineTupleZ3 m (M 0 0, M 0 1, M 1 0, M 1 1) = true := by
  have hne : M ≠ 0 ↔ (M 0 0 != 0 || M 0 1 != 0 || M 1 0 != 0 || M 1 1 != 0) = true := by
    constructor
    · intro h
      by_contra hf
      apply h
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hf
      ext i j; fin_cases i <;> fin_cases j <;> simp [hf]
    · intro h h0
      subst h0
      simp at h
  fin_cases m <;>
    simp only [hasImgLineZMod3, hasImgLineTupleZ3, Bool.and_eq_true, beq_iff_eq, hne]

private lemma edgeMat_eq (n : Fin 4) :
    hurwitzMod3Hom (quatIntToZMod3 (hurwitzEdgeGen n)) =
      let e := edgeTupleZ3 n
      !![e.1, e.2.1; e.2.2.1, e.2.2.2] := by
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma edgeMul_tuple_eq (n : Fin 4) (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    let P := hurwitzMod3Hom (quatIntToZMod3 (hurwitzEdgeGen n)) * M
    (P 0 0, P 0 1, P 1 0, P 1 1) = mulTupleZ3 (edgeTupleZ3 n) (M 0 0, M 0 1, M 1 0, M 1 1) := by
  dsimp only
  rw [edgeMat_eq n]
  simp [Matrix.mul_apply, Fin.sum_univ_two, mulTupleZ3]

private lemma hasImgLineZMod3_step (m n : Fin 4) (M : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hne : n ≠ m) (hM : hasImgLineZMod3 m M) :
    hasImgLineZMod3 n (hurwitzMod3Hom (quatIntToZMod3 (hurwitzEdgeGen n)) * M) := by
  rw [hasImgLine_iff_tuple] at hM ⊢
  rw [edgeMul_tuple_eq n M]
  exact hasImgLineTupleZ3_step m n hne (M 0 0) (M 0 1) (M 1 0) (M 1 1) hM

private lemma hurwitz_reduced_word_hasImgLine :
    ∀ (m : Fin 4) (rest : List (Fin 4)),
      IsReducedT4Word (m :: rest) →
      hasImgLineZMod3 m (hurwitzMod3Hom (quatIntToZMod3 (evalHurwitzQuat (m :: rest))))
  | m, [], _ => hasImgLineZMod3_base m
  | n, m :: rest, ⟨hne, hred⟩ => by
      have ih := hurwitz_reduced_word_hasImgLine m rest hred
      change hasImgLineZMod3 n (hurwitzMod3Hom (quatIntToZMod3 (hurwitzEdgeGen n * evalHurwitzQuat (m :: rest))))
      rw [map_mul, map_mul]
      exact hasImgLineZMod3_step m n _ hne ih

private lemma evalHurwitzQuat_cons (n : Fin 4) (w : List (Fin 4)) :
    evalHurwitzQuat (n :: w) = hurwitzEdgeGen n * evalHurwitzQuat w := by
  cases w with
  | nil => simp [evalHurwitzQuat]
  | cons m rest => rfl

private lemma evalHurwitzQuat_append (w₁ w₂ : List (Fin 4)) :
    evalHurwitzQuat (w₁ ++ w₂) = evalHurwitzQuat w₁ * evalHurwitzQuat w₂ := by
  induction w₁ with
  | nil => simp [evalHurwitzQuat]
  | cons a r ih =>
    simp only [List.cons_append, evalHurwitzQuat_cons, ih, mul_assoc]

private lemma hurwitzEdgeGen_sq (m : Fin 4) :
    hurwitzEdgeGen m * hurwitzEdgeGen m = (-3 : ℤ) • (1 : Quaternion ℤ) := by
  fin_cases m <;> ext <;> decide

private lemma evalHurwitzQuat_reverse_mul (w : List (Fin 4)) :
    evalHurwitzQuat w.reverse * evalHurwitzQuat w = (-3 : ℤ) ^ w.length • (1 : Quaternion ℤ) := by
  induction w with
  | nil => simp [evalHurwitzQuat]
  | cons a r ih =>
    rw [List.reverse_cons, evalHurwitzQuat_append,
      show evalHurwitzQuat [a] = hurwitzEdgeGen a from rfl, evalHurwitzQuat_cons]
    calc (evalHurwitzQuat r.reverse * hurwitzEdgeGen a) * (hurwitzEdgeGen a * evalHurwitzQuat r)
        = evalHurwitzQuat r.reverse * (hurwitzEdgeGen a * hurwitzEdgeGen a) * evalHurwitzQuat r := by
          simp only [mul_assoc]
      _ = evalHurwitzQuat r.reverse * ((-3 : ℤ) • (1 : Quaternion ℤ)) * evalHurwitzQuat r := by
          rw [hurwitzEdgeGen_sq]
      _ = (-3 : ℤ) • (evalHurwitzQuat r.reverse * evalHurwitzQuat r) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      _ = (-3 : ℤ) • ((-3 : ℤ) ^ r.length • (1 : Quaternion ℤ)) := by rw [ih]
      _ = (-3 : ℤ) ^ (a :: r).length • (1 : Quaternion ℤ) := by
          rw [smul_smul, List.length_cons, pow_succ']

private lemma det_hurwitzMod3Hom (q : Quaternion ℤ) :
    (hurwitzMod3Hom (quatIntToZMod3 q)).det = ((Quaternion.normSq q : ℤ) : ZMod 3) := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [hurwitzMod3Hom, quatIntToZMod3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Quaternion.normSq_def']
  push_cast
  linear_combination ((q.re : ZMod 3) * (q.imI : ZMod 3) + (q.re : ZMod 3) * (q.imK : ZMod 3) -
    (q.imI : ZMod 3) * (q.imJ : ZMod 3) - (q.imJ : ZMod 3) ^ 2 -
    2 * (q.imJ : ZMod 3) * (q.imK : ZMod 3) - (q.imK : ZMod 3) ^ 2) * h3

private lemma normSq_evalHurwitzQuat (w : List (Fin 4)) :
    Quaternion.normSq (evalHurwitzQuat w) = 3 ^ w.length := by
  induction w with
  | nil => simp [evalHurwitzQuat]
  | cons a r ih =>
    rw [evalHurwitzQuat_cons, map_mul, ih, List.length_cons, pow_succ']
    have ha : Quaternion.normSq (hurwitzEdgeGen a) = 3 := by
      fin_cases a <;> simp [hurwitzEdgeGen, Quaternion.normSq_def']
    rw [ha]

private lemma hurwitzMod3_smul (c : ℤ) (q : Quaternion ℤ) :
    hurwitzMod3Hom (quatIntToZMod3 (c • q)) =
      (c : ZMod 3) • hurwitzMod3Hom (quatIntToZMod3 q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hurwitzMod3Hom, quatIntToZMod3] <;> ring

private lemma hurwitz_reduced_word_not_proj_scalar (m : Fin 4) (rest : List (Fin 4))
    (hred : IsReducedT4Word (m :: rest)) :
    ∀ c₁ c₂ : ℤ, c₁ ≠ 0 → c₁ • evalHurwitzQuat (m :: rest) ≠ c₂ • (1 : Quaternion ℤ) := by
  intro c₁
  induction hk : c₁.natAbs using Nat.strong_induction_on generalizing c₁ with
  | ind n ih =>
    intro c₂ hc1 heq
    by_cases h3both : (3 : ℤ) ∣ c₁ ∧ (3 : ℤ) ∣ c₂
    · rcases h3both with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      have ha_ne : a ≠ 0 := fun h0 => hc1 (by simp [h0])
      have hlt : a.natAbs < n := by
        rw [← hk]
        have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
        have : (3 * a).natAbs = 3 * a.natAbs := by
          rw [Int.natAbs_mul]; rfl
        omega
      have heq' : a • evalHurwitzQuat (m :: rest) = b • (1 : Quaternion ℤ) := by
        have hre := congrArg QuaternionAlgebra.re heq
        have hi := congrArg QuaternionAlgebra.imI heq
        have hj := congrArg QuaternionAlgebra.imJ heq
        have hk' := congrArg QuaternionAlgebra.imK heq
        simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul] at hre hi hj hk'
        have h3ne : (3 : ℤ) ≠ 0 := by decide
        ext <;> simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
        · exact mul_left_cancel₀ h3ne (by rw [← mul_assoc, ← mul_assoc]; exact hre)
        · exact mul_left_cancel₀ h3ne (by rw [← mul_assoc, ← mul_assoc]; exact hi)
        · exact mul_left_cancel₀ h3ne (by rw [← mul_assoc, ← mul_assoc]; exact hj)
        · exact mul_left_cancel₀ h3ne (by rw [← mul_assoc, ← mul_assoc]; exact hk')
      exact ih a.natAbs hlt a rfl b ha_ne heq'
    · have hmod := congrArg (fun q => hurwitzMod3Hom (quatIntToZMod3 q)) heq
      rw [hurwitzMod3_smul, hurwitzMod3_smul, map_one, map_one] at hmod
      have h3iff : ∀ z : ℤ, (3 : ℤ) ∣ z ↔ (z : ZMod 3) = 0 := fun z => by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).symm
      by_cases h3c1 : (3 : ℤ) ∣ c₁
      · have h3c2 : ¬((3 : ℤ) ∣ c₂) := fun h => h3both ⟨h3c1, h⟩
        have hc1z : (c₁ : ZMod 3) = 0 := (h3iff c₁).mp h3c1
        have hc2z : (c₂ : ZMod 3) ≠ 0 := fun h0 => h3c2 ((h3iff c₂).mpr h0)
        rw [hc1z, zero_smul] at hmod
        have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 3) => M 0 0) hmod
        simp at h00
        exact hc2z h00.symm
      · have hc1z : (c₁ : ZMod 3) ≠ 0 := fun h0 => h3c1 ((h3iff c₁).mpr h0)
        by_cases h3c2 : (3 : ℤ) ∣ c₂
        · have hc2z : (c₂ : ZMod 3) = 0 := (h3iff c₂).mp h3c2
          rw [hc2z, zero_smul] at hmod
          have hM0 : hurwitzMod3Hom (quatIntToZMod3 (evalHurwitzQuat (m :: rest))) = 0 := by
            have := congrArg (fun M => (c₁ : ZMod 3)⁻¹ • M) hmod
            simpa [smul_smul, inv_mul_cancel₀ hc1z] using this
          exact (hurwitz_reduced_word_hasImgLine m rest hred).1 hM0
        · have hc2z : (c₂ : ZMod 3) ≠ 0 := fun h0 => h3c2 ((h3iff c₂).mpr h0)
          have hdet := congrArg Matrix.det hmod
          rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
            det_hurwitzMod3Hom, normSq_evalHurwitzQuat, List.length_cons, pow_succ'] at hdet
          push_cast at hdet
          have h3nat : (3 : ZMod 3) = 0 := by decide
          rw [h3nat, zero_pow (Nat.succ_ne_zero rest.length), mul_zero] at hdet
          have hsq : (c₂ : ZMod 3) ^ 2 ≠ 0 := pow_ne_zero 2 hc2z
          exact hsq hdet.symm

private lemma isReducedT4Word_append_of_ne :
    ∀ (u : List (Fin 4)) (a : Fin 4) (r : List (Fin 4)),
      IsReducedT4Word u → IsReducedT4Word (a :: r) →
      (∀ last, u.getLast? = some last → last ≠ a) →
      IsReducedT4Word (u ++ a :: r)
  | [], _, _, _, hr, _ => hr
  | [x], a, r, _, hr, hlast => ⟨hlast x rfl, hr⟩
  | x :: y :: rest, a, r, ⟨hxy, hy⟩, hr, hlast => by
    refine ⟨hxy, isReducedT4Word_append_of_ne (y :: rest) a r hy hr ?_⟩
    intro last hl
    exact hlast last (by simpa [List.getLast?_cons_cons] using hl)

private lemma isReducedT4Word_reverse :
    ∀ (w : List (Fin 4)), IsReducedT4Word w → IsReducedT4Word w.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, ⟨hxy, hy⟩ => by
    have ih := isReducedT4Word_reverse (y :: rest) hy
    rw [List.reverse_cons]
    refine isReducedT4Word_append_of_ne (y :: rest).reverse x [] ih trivial ?_
    intro last hl
    rw [List.reverse_cons] at hl
    have hlast_y : ((rest.reverse ++ [y]).getLast?) = some y := by simp
    rw [hlast_y] at hl
    have hly : y = last := Option.some.inj hl
    subst hly
    exact hxy.symm

private lemma hurwitz_T4_projective_word_injective :
    ∀ (w₁ w₂ : List (Fin 4)),
      IsReducedT4Word w₁ → IsReducedT4Word w₂ →
      (∃ c₁ c₂ : ℤ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ • evalHurwitzQuat w₁ = c₂ • evalHurwitzQuat w₂) →
      w₁ = w₂
  | [], [], _, _, _ => rfl
  | [], b :: r₂, _, h2, ⟨c₁, c₂, _, hc2, heq⟩ => by
    exfalso
    exact hurwitz_reduced_word_not_proj_scalar b r₂ h2 c₂ c₁ hc2 (by simpa [evalHurwitzQuat] using heq.symm)
  | a :: r₁, [], h1, _, ⟨c₁, c₂, hc1, _, heq⟩ => by
    exfalso
    exact hurwitz_reduced_word_not_proj_scalar a r₁ h1 c₁ c₂ hc1 (by simpa [evalHurwitzQuat] using heq)
  | a :: r₁, b :: r₂, h1, h2, ⟨c₁, c₂, hc1, hc2, heq⟩ => by
    by_cases hab : a = b
    · subst hab
      have h1' : IsReducedT4Word r₁ := by cases r₁ with | nil => trivial | cons _ _ => exact h1.2
      have h2' : IsReducedT4Word r₂ := by cases r₂ with | nil => trivial | cons _ _ => exact h2.2
      have hmul := congrArg (fun q => hurwitzEdgeGen a * q) heq
      rw [evalHurwitzQuat_cons, evalHurwitzQuat_cons, mul_smul_comm, mul_smul_comm,
        ← mul_assoc, ← mul_assoc, hurwitzEdgeGen_sq, smul_mul_assoc, smul_mul_assoc,
        one_mul, one_mul, smul_smul, smul_smul] at hmul
      have hr : r₁ = r₂ := hurwitz_T4_projective_word_injective r₁ r₂ h1' h2'
        ⟨c₁ * (-3), c₂ * (-3), mul_ne_zero hc1 (by decide), mul_ne_zero hc2 (by decide), hmul⟩
      rw [hr]
    · exfalso
      have hmul := congrArg (fun q => evalHurwitzQuat (b :: r₂).reverse * q) heq
      rw [mul_smul_comm, mul_smul_comm, ← evalHurwitzQuat_append, evalHurwitzQuat_reverse_mul,
        smul_smul] at hmul
      have hrev : IsReducedT4Word (b :: r₂).reverse := isReducedT4Word_reverse (b :: r₂) h2
      have hcat : IsReducedT4Word ((b :: r₂).reverse ++ a :: r₁) := by
        refine isReducedT4Word_append_of_ne (b :: r₂).reverse a r₁ hrev h1 ?_
        intro last hl
        rw [List.reverse_cons] at hl
        have hlb : (r₂.reverse ++ [b]).getLast? = some b := by simp
        rw [hlb] at hl
        have : b = last := Option.some.inj hl
        subst this
        exact Ne.symm hab
      cases hu : (b :: r₂).reverse ++ a :: r₁ with
      | nil =>
        have hne : ((b :: r₂).reverse ++ a :: r₁).length > 0 := by simp
        rw [hu] at hne; simp at hne
      | cons m rest =>
        rw [hu] at hcat hmul
        exact hurwitz_reduced_word_not_proj_scalar m rest hcat c₁ (c₂ * (-3) ^ (b :: r₂).length) hc1 hmul

/-- **Theorem 7.2(b) (`thm:hurwitz_dic6`, Universal All-Lengths Bruhat–Tits `T_4` Free Action &
    Projective Word Injectivity):**
    For EVERY nonempty reduced word `w = m :: rest` in `{e₀, e₁, e₂, e₃} ⊂ Quaternion ℤ`,
    its mod-3 matrix image is nonzero, `evalHurwitzQuat w ≠ 0`, AND `evalHurwitzQuat w` NEVER
    lies in the projective scalar class `ℚ · 1`; moreover, distinct reduced words of arbitrary
    lengths NEVER represent the same projective element in `B₂^\times / ℚ^\times`
    (exact all-lengths projective word injectivity / free action on `T_4`). -/
theorem hurwitz_T4_all_lengths_freeness :
    (∀ (m : Fin 4) (rest : List (Fin 4)), IsReducedT4Word (m :: rest) →
      hurwitzMod3Hom (quatIntToZMod3 (evalHurwitzQuat (m :: rest))) ≠ 0 ∧
      evalHurwitzQuat (m :: rest) ≠ 0 ∧
      ∀ c₁ c₂ : ℤ, c₁ ≠ 0 → c₁ • evalHurwitzQuat (m :: rest) ≠ c₂ • (1 : Quaternion ℤ)) ∧
    (∀ (w₁ w₂ : List (Fin 4)), IsReducedT4Word w₁ → IsReducedT4Word w₂ →
      (∃ c₁ c₂ : ℤ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ • evalHurwitzQuat w₁ = c₂ • evalHurwitzQuat w₂) →
      w₁ = w₂) := by
  refine ⟨fun m rest hred => ?_, hurwitz_T4_projective_word_injective⟩
  have hnz3 : hurwitzMod3Hom (quatIntToZMod3 (evalHurwitzQuat (m :: rest))) ≠ 0 :=
    (hurwitz_reduced_word_hasImgLine m rest hred).1
  refine ⟨hnz3, ?_, hurwitz_reduced_word_not_proj_scalar m rest hred⟩
  intro h0
  rw [h0, map_zero, map_zero] at hnz3
  exact hnz3 rfl

/-! ### 5B. Genuine Hurwitz `𝒪_2[1/3] →+* M₂(ZMod 5)` Reduction & `SL₂(𝔽_5)` Surjection -/

/-- Genuine Mathlib4 `RingHom` `Quaternion (ZMod 5) →+* Matrix (Fin 2) (Fin 2) (ZMod 5)`
    via `√(-1) ≡ 2 (mod 5)`: `i ↦ diag(2, 3)`, `j ↦ !![0, 1; 4, 0]`, `k ↦ !![0, 2; 2, 0]`. -/
def hurwitzMod5Hom : Quaternion (ZMod 5) →+* Matrix (Fin 2) (Fin 2) (ZMod 5) where
  toFun q :=
    !![q.re + 2 * q.imI, q.imJ + 2 * q.imK;
       4 * q.imJ + 2 * q.imK, q.re + 3 * q.imI]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_mul' x y := by
    have h5 : (5 : ZMod 5) = 0 := by decide
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(x.imI * y.imI + x.imJ * y.imJ + 2 * x.imK * y.imJ + x.imK * y.imK)) * h5
    · linear_combination (-(x.imI * y.imK + x.imJ * y.imI + x.imK * y.imI)) * h5
    · linear_combination (-(2 * x.imI * y.imJ + 2 * x.imI * y.imK + 2 * x.imJ * y.imI)) * h5
    · linear_combination (-(2 * x.imI * y.imI + x.imJ * y.imJ + x.imJ * y.imK +
        x.imK * y.imJ + x.imK * y.imK)) * h5
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Genuine Mathlib4 `Subring` `HurwitzLoc5Subring ⊂ Quaternion ℚ` (all quaternions with
    coordinates coprime to `5`, containing `ℤ[1, i, j, k][1/3]` and `𝒪_2[1/3]`). -/
def HurwitzLoc5Subring : Subring (Quaternion ℚ) where
  carrier := {q | ¬(5 ∣ q.re.den) ∧ ¬(5 ∣ q.imI.den) ∧ ¬(5 ∣ q.imJ.den) ∧ ¬(5 ∣ q.imK.den)}
  mul_mem' := by
    rintro x y ⟨hxr, hxi, hxj, hxk⟩ ⟨hyr, hyi, hyj, hyk⟩
    have hp5 : Nat.Prime 5 := by decide
    have hadd : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a + b).den) := by
      intro a b ha hb hd
      have h1 : (a + b).den ∣ a.den * b.den := Rat.add_den_dvd a b
      rcases hp5.dvd_mul.mp (dvd_trans hd h1) with h | h
      · exact ha h
      · exact hb h
    have hsub : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a - b).den) := by
      intro a b ha hb; rw [sub_eq_add_neg]; exact hadd ha (by simpa using hb)
    have hmul : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a * b).den) := by
      intro a b ha hb hd
      have h1 : (a * b).den ∣ a.den * b.den := Rat.mul_den_dvd a b
      rcases hp5.dvd_mul.mp (dvd_trans hd h1) with h | h
      · exact ha h
      · exact hb h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (x * y).re = x.re * y.re - x.imI * y.imI - x.imJ * y.imJ - x.imK * y.imK by simp]
      exact hsub (hsub (hsub (hmul hxr hyr) (hmul hxi hyi)) (hmul hxj hyj)) (hmul hxk hyk)
    · rw [show (x * y).imI = x.re * y.imI + x.imI * y.re + x.imJ * y.imK - x.imK * y.imJ by simp]
      exact hsub (hadd (hadd (hmul hxr hyi) (hmul hxi hyr)) (hmul hxj hyk)) (hmul hxk hyj)
    · rw [show (x * y).imJ = x.re * y.imJ - x.imI * y.imK + x.imJ * y.re + x.imK * y.imI by simp]
      exact hadd (hadd (hsub (hmul hxr hyj) (hmul hxi hyk)) (hmul hxj hyr)) (hmul hxk hyi)
    · rw [show (x * y).imK = x.re * y.imK + x.imI * y.imJ - x.imJ * y.imI + x.imK * y.re by simp]
      exact hadd (hsub (hadd (hmul hxr hyk) (hmul hxi hyj)) (hmul hxj hyi)) (hmul hxk hyr)
  one_mem' :=
    ⟨not_dvd_den_of_mul (a := 1) (b := 1) (by decide) (by simp),
     not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
     not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
     not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp)⟩
  add_mem' := by
    rintro x y ⟨hxr, hxi, hxj, hxk⟩ ⟨hyr, hyi, hyj, hyk⟩
    have hp5 : Nat.Prime 5 := by decide
    have hadd : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a + b).den) := by
      intro a b ha hb hd
      rcases hp5.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd a b)) with h | h
      · exact ha h
      · exact hb h
    exact ⟨hadd hxr hyr, hadd hxi hyi, hadd hxj hyj, hadd hxk hyk⟩
  zero_mem' :=
    ⟨not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
     not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
     not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
     not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp)⟩
  neg_mem' := by
    rintro x ⟨hxr, hxi, hxj, hxk⟩
    exact ⟨by simpa using hxr, by simpa using hxi, by simpa using hxj, by simpa using hxk⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Genuine `RingHom` reduction `HurwitzLoc5Subring →+* Quaternion (ZMod 5)`. -/
def hurwitzLoc5ToZMod5 : HurwitzLoc5Subring →+* Quaternion (ZMod 5) where
  toFun x := ⟨ratToZMod 5 x.1.re, ratToZMod 5 x.1.imI, ratToZMod 5 x.1.imJ, ratToZMod 5 x.1.imK⟩
  map_one' := by
    ext
    · rw [Subring.coe_one, QuaternionAlgebra.re_one]
      exact ratToZMod_eq_val_of_mul (a := 1) (b := 1) (by decide) (by norm_num) (by decide)
    · rw [Subring.coe_one, QuaternionAlgebra.imI_one]
      exact ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by norm_num) (by decide)
    · rw [Subring.coe_one, QuaternionAlgebra.imJ_one]
      exact ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by norm_num) (by decide)
    · rw [Subring.coe_one, QuaternionAlgebra.imK_one]
      exact ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by norm_num) (by decide)
  map_mul' x y := by
    have hp5 : Nat.Prime 5 := by decide
    rcases x.2 with ⟨hxr, hxi, hxj, hxk⟩
    rcases y.2 with ⟨hyr, hyi, hyj, hyk⟩
    have hadd : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a + b).den) := by
      intro a b ha hb hd
      rcases hp5.dvd_mul.mp (dvd_trans hd (Rat.add_den_dvd a b)) with h | h
      · exact ha h
      · exact hb h
    have hsub : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a - b).den) := by
      intro a b ha hb; rw [sub_eq_add_neg]; exact hadd ha (by simpa using hb)
    have hmul : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) → ¬(5 ∣ (a * b).den) := by
      intro a b ha hb hd
      rcases hp5.dvd_mul.mp (dvd_trans hd (Rat.mul_den_dvd a b)) with h | h
      · exact ha h
      · exact hb h
    have hr_sub : ∀ {a b : ℚ}, ¬(5 ∣ a.den) → ¬(5 ∣ b.den) →
        ratToZMod 5 (a - b) = ratToZMod 5 a - ratToZMod 5 b := by
      intro a b ha hb
      have hneg : ratToZMod 5 (-b) = -ratToZMod 5 b := by unfold ratToZMod; simp
      rw [sub_eq_add_neg, ratToZMod_add ha (by simpa using hb), hneg, sub_eq_add_neg]
    ext
    · rw [Subring.coe_mul,
        show (x.1 * y.1).re = x.1.re * y.1.re - x.1.imI * y.1.imI - x.1.imJ * y.1.imJ - x.1.imK * y.1.imK by simp,
        hr_sub (hsub (hsub (hmul hxr hyr) (hmul hxi hyi)) (hmul hxj hyj)) (hmul hxk hyk),
        hr_sub (hsub (hmul hxr hyr) (hmul hxi hyi)) (hmul hxj hyj),
        hr_sub (hmul hxr hyr) (hmul hxi hyi),
        ratToZMod_mul hxr hyr, ratToZMod_mul hxi hyi, ratToZMod_mul hxj hyj, ratToZMod_mul hxk hyk]
      simp; ring
    · rw [Subring.coe_mul,
        show (x.1 * y.1).imI = x.1.re * y.1.imI + x.1.imI * y.1.re + x.1.imJ * y.1.imK - x.1.imK * y.1.imJ by simp,
        hr_sub (hadd (hadd (hmul hxr hyi) (hmul hxi hyr)) (hmul hxj hyk)) (hmul hxk hyj),
        ratToZMod_add (hadd (hmul hxr hyi) (hmul hxi hyr)) (hmul hxj hyk),
        ratToZMod_add (hmul hxr hyi) (hmul hxi hyr),
        ratToZMod_mul hxr hyi, ratToZMod_mul hxi hyr, ratToZMod_mul hxj hyk, ratToZMod_mul hxk hyj]
      simp; ring
    · rw [Subring.coe_mul,
        show (x.1 * y.1).imJ = x.1.re * y.1.imJ - x.1.imI * y.1.imK + x.1.imJ * y.1.re + x.1.imK * y.1.imI by simp,
        ratToZMod_add (hadd (hsub (hmul hxr hyj) (hmul hxi hyk)) (hmul hxj hyr)) (hmul hxk hyi),
        ratToZMod_add (hsub (hmul hxr hyj) (hmul hxi hyk)) (hmul hxj hyr),
        hr_sub (hmul hxr hyj) (hmul hxi hyk),
        ratToZMod_mul hxr hyj, ratToZMod_mul hxi hyk, ratToZMod_mul hxj hyr, ratToZMod_mul hxk hyi]
      simp; ring
    · rw [Subring.coe_mul,
        show (x.1 * y.1).imK = x.1.re * y.1.imK + x.1.imI * y.1.imJ - x.1.imJ * y.1.imI + x.1.imK * y.1.re by simp,
        ratToZMod_add (hsub (hadd (hmul hxr hyk) (hmul hxi hyj)) (hmul hxj hyi)) (hmul hxk hyr),
        hr_sub (hadd (hmul hxr hyk) (hmul hxi hyj)) (hmul hxj hyi),
        ratToZMod_add (hmul hxr hyk) (hmul hxi hyj),
        ratToZMod_mul hxr hyk, ratToZMod_mul hxi hyj, ratToZMod_mul hxj hyi, ratToZMod_mul hxk hyr]
      simp
  map_zero' := by
    have h0 : ratToZMod 5 0 = 0 :=
      ratToZMod_eq_val_of_mul (a := 0) (b := 1) (by decide) (by norm_num) (by decide)
    ext <;> simp [h0]
  map_add' x y := by
    rcases x.2 with ⟨hxr, hxi, hxj, hxk⟩
    rcases y.2 with ⟨hyr, hyi, hyj, hyk⟩
    ext
    · exact ratToZMod_add hxr hyr
    · exact ratToZMod_add hxi hyi
    · exact ratToZMod_add hxj hyj
    · exact ratToZMod_add hxk hyk

/-- Embed `hurwitzEdgeGen m : Quaternion ℤ` into `Quaternion ℚ`. -/
def hurwitzEdgeGenQ (m : Fin 4) : Quaternion ℚ :=
  let q := hurwitzEdgeGen m
  ⟨(q.re : ℚ), (q.imI : ℚ), (q.imJ : ℚ), (q.imK : ℚ)⟩

/-- **Theorem 7.2(b)–(c) & Theorem 7.3 (`NEG-M22`, `NEG-M20`):**
    Hensel `3`-adic lift `356989^2 + 2 ≡ 0 (mod 3^12)`, normalizer tower arithmetic
    `[N : Γ_Z] = 576 = 4 * 144 = 6 * 96` & `9 + 10 = 19` Borel pairs, universal prime bound
    `|SL₂(𝔽_p)| ≥ 120` for `p ≥ 5`, AND genuine `RingHom` reduction on the exact localized Hurwitz
    maximal order `R := Subring.closure {i, j, k, (1+i+j+k)/2, 1/3} = 𝒪_2[1/3]`, agreeing pointwise
    on EVERY `x : R` with mod-5 coordinate reduction `ratToZMod 5` into `M₂(ZMod 5)` via
    `√(-1) ≡ 2 (mod 5)`, mapping the three norm-1 even-length `T_4` elements `u_k = (1/3) • (e_0 * e_k)`
    (`k = 1, 2, 3`, `Quaternion.normSq = 1`) SURJECTIVELY onto `SL₂(ZMod 5)` (`= ⊤`, order `120`). -/
theorem hurwitz_hensel_tower_and_mod5_surjection (p : ℕ) [Fact (Nat.Prime p)] (hp : p ≥ 5) :
    (356989 * 356989 + 2) % (3 ^ 12) = 0 ∧
    356989 % 9 = 4 ∧
    (4 * 144 = 576 ∧ 6 * 96 = 576 ∧ 384 / 8 = 48 ∧ 3072 / 64 = 48 ∧ 144 / 48 = 3 ∧ 9 + 10 = 19) ∧
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 120 ∧
    let R : Subring (Quaternion ℚ) :=
      Subring.closure
        ({⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
          (1 / 3 : ℚ) • (1 : Quaternion ℚ)} : Set (Quaternion ℚ))
    ∃ φ : R →+* Matrix (Fin 2) (Fin 2) (ZMod 5),
      (∀ x : R,
        (¬(5 ∣ x.1.re.den) ∧ ¬(5 ∣ x.1.imI.den) ∧ ¬(5 ∣ x.1.imJ.den) ∧ ¬(5 ∣ x.1.imK.den)) ∧
        let r := ratToZMod 5 x.1.re
        let i := ratToZMod 5 x.1.imI
        let j := ratToZMod 5 x.1.imJ
        let k := ratToZMod 5 x.1.imK
        φ x = !![r + 2 * i, j + 2 * k; 4 * j + 2 * k, r + 3 * i]) ∧
      ∃ (u₁ u₂ u₃ : R) (hd₁ : (φ u₁).det = 1) (hd₂ : (φ u₂).det = 1) (hd₃ : (φ u₃).det = 1),
        u₁.1 = (1 / 3 : ℚ) • (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 1) ∧
        u₂.1 = (1 / 3 : ℚ) • (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 2) ∧
        u₃.1 = (1 / 3 : ℚ) • (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 3) ∧
        Quaternion.normSq u₁.1 = 1 ∧ Quaternion.normSq u₂.1 = 1 ∧ Quaternion.normSq u₃.1 = 1 ∧
        Subgroup.closure ({⟨φ u₁, hd₁⟩, ⟨φ u₂, hd₂⟩, ⟨φ u₃, hd₃⟩} :
          Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = ⊤ := by
  refine ⟨by decide, by decide, by decide, (card_SL2_zmod_prime_bounds p).1 hp, ?_⟩
  dsimp only
  let R : Subring (Quaternion ℚ) :=
    Subring.closure
      ({⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
        (1 / 3 : ℚ) • (1 : Quaternion ℚ)} : Set (Quaternion ℚ))
  have hle : R ≤ HurwitzLoc5Subring := by
    rw [Subring.closure_le]
    rintro q (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 1) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num)⟩
    · exact ⟨not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 1) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num)⟩
    · exact ⟨not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 1) (b := 1) (by decide) (by norm_num)⟩
    · exact ⟨not_dvd_den_of_mul (a := 1) (b := 2) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 1) (b := 2) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 1) (b := 2) (by decide) (by norm_num),
        not_dvd_den_of_mul (a := 1) (b := 2) (by decide) (by norm_num)⟩
    · exact ⟨not_dvd_den_of_mul (a := 1) (b := 3) (by decide) (by simp),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp),
        not_dvd_den_of_mul (a := 0) (b := 1) (by decide) (by simp)⟩
  let φ : R →+* Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    (hurwitzMod5Hom.comp hurwitzLoc5ToZMod5).comp (Subring.inclusion hle)
  refine ⟨φ, fun x => ⟨hle x.2, rfl⟩, ?_⟩
  have hi_mem : (⟨0, 1, 0, 0⟩ : Quaternion ℚ) ∈ R := Subring.subset_closure (by simp)
  have hj_mem : (⟨0, 0, 1, 0⟩ : Quaternion ℚ) ∈ R := Subring.subset_closure (by simp)
  have hk_mem : (⟨0, 0, 0, 1⟩ : Quaternion ℚ) ∈ R := Subring.subset_closure (by simp)
  have h13_mem : (1 / 3 : ℚ) • (1 : Quaternion ℚ) ∈ R := Subring.subset_closure (by simp)
  have hgen_mem : ∀ m : Fin 4, hurwitzEdgeGenQ m ∈ R := by
    rintro ⟨m, hm⟩
    match m, hm with
    | 0, _ =>
      rw [show hurwitzEdgeGenQ ⟨0, by decide⟩ = ⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩ + ⟨0, 0, 0, 1⟩ by
        ext <;> simp [hurwitzEdgeGenQ, hurwitzEdgeGen]]
      exact R.add_mem (R.add_mem hi_mem hj_mem) hk_mem
    | 1, _ =>
      rw [show hurwitzEdgeGenQ ⟨1, by decide⟩ = -⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩ + ⟨0, 0, 0, 1⟩ by
        ext <;> simp [hurwitzEdgeGenQ, hurwitzEdgeGen]]
      exact R.add_mem (R.sub_mem (R.neg_mem hi_mem) hj_mem) hk_mem
    | 2, _ =>
      rw [show hurwitzEdgeGenQ ⟨2, by decide⟩ = ⟨0, 1, 0, 0⟩ - ⟨0, 0, 1, 0⟩ + ⟨0, 0, 0, 1⟩ by
        ext <;> simp [hurwitzEdgeGenQ, hurwitzEdgeGen]]
      exact R.add_mem (R.sub_mem hi_mem hj_mem) hk_mem
    | 3, _ =>
      rw [show hurwitzEdgeGenQ ⟨3, by decide⟩ = -⟨0, 1, 0, 0⟩ + ⟨0, 0, 1, 0⟩ + ⟨0, 0, 0, 1⟩ by
        ext <;> simp [hurwitzEdgeGenQ, hurwitzEdgeGen]]
      exact R.add_mem (R.add_mem (R.neg_mem hi_mem) hj_mem) hk_mem
  let q1 : Quaternion ℚ := (1 / 3 : ℚ) • (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 1)
  let q2 : Quaternion ℚ := (1 / 3 : ℚ) • (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 2)
  let q3 : Quaternion ℚ := (1 / 3 : ℚ) • (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 3)
  have hq1_mem : q1 ∈ R := by
    rw [show q1 = ((1 / 3 : ℚ) • (1 : Quaternion ℚ)) * (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 1) by
      dsimp only [q1]; rw [smul_mul_assoc, one_mul]]
    exact R.mul_mem h13_mem (R.mul_mem (hgen_mem 0) (hgen_mem 1))
  have hq2_mem : q2 ∈ R := by
    rw [show q2 = ((1 / 3 : ℚ) • (1 : Quaternion ℚ)) * (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 2) by
      dsimp only [q2]; rw [smul_mul_assoc, one_mul]]
    exact R.mul_mem h13_mem (R.mul_mem (hgen_mem 0) (hgen_mem 2))
  have hq3_mem : q3 ∈ R := by
    rw [show q3 = ((1 / 3 : ℚ) • (1 : Quaternion ℚ)) * (hurwitzEdgeGenQ 0 * hurwitzEdgeGenQ 3) by
      dsimp only [q3]; rw [smul_mul_assoc, one_mul]]
    exact R.mul_mem h13_mem (R.mul_mem (hgen_mem 0) (hgen_mem 3))
  have hq1_r : q1.re * (3 : ℚ) = (1 : ℤ) := by simp [q1, hurwitzEdgeGenQ, hurwitzEdgeGen]
  have hq1_i : q1.imI * (3 : ℚ) = (2 : ℤ) := by simp [q1, hurwitzEdgeGenQ, hurwitzEdgeGen]; norm_num
  have hq1_j : q1.imJ * (3 : ℚ) = (-2 : ℤ) := by simp [q1, hurwitzEdgeGenQ, hurwitzEdgeGen]; norm_num
  have hq1_k : q1.imK * (3 : ℚ) = (0 : ℤ) := by simp [q1, hurwitzEdgeGenQ, hurwitzEdgeGen]
  have hq2_r : q2.re * (3 : ℚ) = (-1 : ℤ) := by simp [q2, hurwitzEdgeGenQ, hurwitzEdgeGen]
  have hq2_i : q2.imI * (3 : ℚ) = (2 : ℤ) := by simp [q2, hurwitzEdgeGenQ, hurwitzEdgeGen]; norm_num
  have hq2_j : q2.imJ * (3 : ℚ) = (0 : ℤ) := by simp [q2, hurwitzEdgeGenQ, hurwitzEdgeGen]
  have hq2_k : q2.imK * (3 : ℚ) = (-2 : ℤ) := by simp [q2, hurwitzEdgeGenQ, hurwitzEdgeGen]; norm_num
  have hq3_r : q3.re * (3 : ℚ) = (-1 : ℤ) := by simp [q3, hurwitzEdgeGenQ, hurwitzEdgeGen]
  have hq3_i : q3.imI * (3 : ℚ) = (0 : ℤ) := by simp [q3, hurwitzEdgeGenQ, hurwitzEdgeGen]
  have hq3_j : q3.imJ * (3 : ℚ) = (-2 : ℤ) := by simp [q3, hurwitzEdgeGenQ, hurwitzEdgeGen]; norm_num
  have hq3_k : q3.imK * (3 : ℚ) = (2 : ℤ) := by simp [q3, hurwitzEdgeGenQ, hurwitzEdgeGen]; norm_num
  let u₁ : R := ⟨q1, hq1_mem⟩
  let u₂ : R := ⟨q2, hq2_mem⟩
  let u₃ : R := ⟨q3, hq3_mem⟩
  have hM1 : φ u₁ = !![(0 : ZMod 5), 1; 4, 4] := by
    have c0 : ratToZMod 5 q1.re = 2 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq1_r (by decide)
    have c1 : ratToZMod 5 q1.imI = 4 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq1_i (by decide)
    have c2 : ratToZMod 5 q1.imJ = 1 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq1_j (by decide)
    have c3 : ratToZMod 5 q1.imK = 0 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq1_k (by decide)
    change !![ratToZMod 5 q1.re + 2 * ratToZMod 5 q1.imI,
              ratToZMod 5 q1.imJ + 2 * ratToZMod 5 q1.imK;
              4 * ratToZMod 5 q1.imJ + 2 * ratToZMod 5 q1.imK,
              ratToZMod 5 q1.re + 3 * ratToZMod 5 q1.imI] = !![(0 : ZMod 5), 1; 4, 4]
    rw [c0, c1, c2, c3]; decide
  have hM2 : φ u₂ = !![(1 : ZMod 5), 2; 2, 0] := by
    have c0 : ratToZMod 5 q2.re = 3 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq2_r (by decide)
    have c1 : ratToZMod 5 q2.imI = 4 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq2_i (by decide)
    have c2 : ratToZMod 5 q2.imJ = 0 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq2_j (by decide)
    have c3 : ratToZMod 5 q2.imK = 1 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq2_k (by decide)
    change !![ratToZMod 5 q2.re + 2 * ratToZMod 5 q2.imI,
              ratToZMod 5 q2.imJ + 2 * ratToZMod 5 q2.imK;
              4 * ratToZMod 5 q2.imJ + 2 * ratToZMod 5 q2.imK,
              ratToZMod 5 q2.re + 3 * ratToZMod 5 q2.imI] = !![(1 : ZMod 5), 2; 2, 0]
    rw [c0, c1, c2, c3]; decide
  have hM3 : φ u₃ = !![(3 : ZMod 5), 4; 2, 3] := by
    have c0 : ratToZMod 5 q3.re = 3 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq3_r (by decide)
    have c1 : ratToZMod 5 q3.imI = 0 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq3_i (by decide)
    have c2 : ratToZMod 5 q3.imJ = 1 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq3_j (by decide)
    have c3 : ratToZMod 5 q3.imK = 4 := ratToZMod_eq_val_of_mul (b := 3) (by decide) hq3_k (by decide)
    change !![ratToZMod 5 q3.re + 2 * ratToZMod 5 q3.imI,
              ratToZMod 5 q3.imJ + 2 * ratToZMod 5 q3.imK;
              4 * ratToZMod 5 q3.imJ + 2 * ratToZMod 5 q3.imK,
              ratToZMod 5 q3.re + 3 * ratToZMod 5 q3.imI] = !![(3 : ZMod 5), 4; 2, 3]
    rw [c0, c1, c2, c3]; decide
  have hd1 : (φ u₁).det = 1 := by rw [hM1, Matrix.det_fin_two]; decide
  have hd2 : (φ u₂).det = 1 := by rw [hM2, Matrix.det_fin_two]; decide
  have hd3 : (φ u₃).det = 1 := by rw [hM3, Matrix.det_fin_two]; decide
  refine ⟨u₁, u₂, u₃, hd1, hd2, hd3, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [u₁, q1, hurwitzEdgeGenQ, hurwitzEdgeGen, Quaternion.normSq_def']; norm_num
  · simp [u₂, q2, hurwitzEdgeGenQ, hurwitzEdgeGen, Quaternion.normSq_def']; norm_num
  · simp [u₃, q3, hurwitzEdgeGenQ, hurwitzEdgeGen, Quaternion.normSq_def']; norm_num
  · set M1 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨φ u₁, hd1⟩
    set M2 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨φ u₂, hd2⟩
    set M3 : Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) := ⟨φ u₃, hd3⟩
    set K := Subgroup.closure ({M1, M2, M3} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)))
    have h1 : M1 ∈ K := Subgroup.subset_closure (by simp)
    have h2 : M2 ∈ K := Subgroup.subset_closure (by simp)
    have h3 : M3 ∈ K := Subgroup.subset_closure (by simp)
    have hE12_eq : M2 * M1 * M1 * M3 = sl2E12 5 := by
      apply Subtype.ext
      change φ u₂ * φ u₁ * φ u₁ * φ u₃ = (sl2E12 5).1
      rw [hM1, hM2, hM3]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [sl2E12, Matrix.mul_apply, Fin.sum_univ_two]; decide)
    have hE21_eq : M1 * M1 * M3 * M2 = sl2E21 5 := by
      apply Subtype.ext
      change φ u₁ * φ u₁ * φ u₃ * φ u₂ = (sl2E21 5).1
      rw [hM1, hM2, hM3]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [sl2E21, Matrix.mul_apply, Fin.sum_univ_two]; decide)
    have hE12 : sl2E12 5 ∈ K := by
      rw [← hE12_eq]
      exact Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.mul_mem K h2 h1) h1) h3
    have hE21 : sl2E21 5 ∈ K := by
      rw [← hE21_eq]
      exact Subgroup.mul_mem K (Subgroup.mul_mem K (Subgroup.mul_mem K h1 h1) h3) h2
    rw [eq_top_iff, ← sl2_eq_closure_elementary 5, Subgroup.closure_le]
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · exact hE12
    · exact hE21

end MorpheusPC2.HurwitzDic6
