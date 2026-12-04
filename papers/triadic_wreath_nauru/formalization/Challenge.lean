module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Quaternion
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Tactic

/-!
# Palomar Challenge Surface — Paper #08 (`PC-II`)

Trusted standalone statement surface for `48` Mathlib4 (`v4.36.0`) theorems backing
Paper #08 (*Uniform Triadic Wreath Products, the Nauru Graph, and Dual-Prime $D=6$
Arithmeticity*, GitHub Release `v1.6.0`, `hexagon:2612.00371`).

## Scope & `NEG-W29` / `NEG-E16` / `NEG-E17` Trust Boundary
- **Imports:** Lean core + pinned Mathlib4 (`v4.36.0`) only; zero custom library imports.
- **Canonical Mathlib4 types only** (zero custom `structure` or `inductive` encodings):
  - **Pillar 0 (Universal Spectral & Baker–Norine):** unimodular SNF cokernel `AddEquiv` &
    `Nat.card`, scaled-similarity invariance of `Matrix.charpoly` and Bass–Ihara determinants over
    `Polynomial ℤ`, and textbook Baker–Norine divisor rank & gonality on `SimpleGraph V`.
  - **Pillar 1 (`UTT`, Parity Kernel, CFS Non-Fusion & 24-Subgroup Census):** directly on
    `Subgroup (Equiv.Perm (Fin 24))`, explicit surjective `ε : uttSubgroup →* Multiplicative (ZMod 2)`
    with `subTPLR.subgroupOf uttSubgroup = ε.ker`, `I_0` vs `I_maj` normalizers, CFS exponent `12`,
    `IsEmpty (uttSubgroup ≃* subTIPLR)`, and complete `∃!` census of all `24` simply transitive subgroups.
  - **Pillar 2 (Nauru `Y = GP(12, 5)`, `5/5` Smooth `𝔽₂` Elliptic Classification, `K(Y)` & `gon(Y) ≤ 6`):**
    `3`-regular bipartite girth-`6` `SimpleGraph (Fin 24)`, exact `24×24` `charpoly` & Eq. (4.1)
    Bass–Ihara Weil splitting, complete `WeierstrassCurve (ZMod 2)` classification (`IsElliptic`,
    exact `toAffine.Point` counts `1..5`, complete `VariableChange` exhaustion & pairwise distinctness),
    real Ramanujan gap `2 < √5 < 2√2`, literal `AddEquiv` `K(Y)` (`Nat.card = 162,000,000`),
    textbook Baker–Norine `HasDivisorialGonalityAtMost nauruGraph 6`, and `{6,3}_{(2,2)} ≃g GP(12, 5)`.
  - **Pillar 3 (Lamé Amalgam, Fricke–Vogt, Rational Classification & `SU(2)` Wilson):**
    `padicValInt 2 (q^2 - p^2) ≠ 1`, universal `2×2` Lamé family, Fricke–Vogt trace laws on
    `QuaternionAlgebra K (-3) 0 D_b`, definite window `0 < x < 3`, 3-part rational classification
    `x ∈ {1/2, 3/2, 5/2}`, `B_3`/`B_5` witnesses, `SU(2)` embedding, and Wilson actions `{5/16, 7/16, 19/32, 4/9}`.
  - **Pillar 4 (Twin Duality, `B_5` Literal Maximal Orders, `𝔓_5`, Explicit `𝒪_5(5/2)[1/2]` Mod-3 `SL₂` & `G_12`):**
    universal twin duality, universal `|SL₂(F)|` & Steinberg generation, explicit localized order
    `R := Subring.closure (range b5Basis52 ∪ {1/2})` with pointwise `ratToZMod 3` `RingHom` surjecting
    onto `SL₂(ZMod 3)`, genuine rank-4 `Subring` orders `O52, O12` proved literally maximal among
    `IsIntegral ℤ` subrings (`∀ O' ≥ O, (∀ x ∈ O', IsIntegral ℤ x) → O' = O`) with `star`-Gram `det = 25`
    and two-sided ramified ideal `𝔓_5 = b·𝒪_5 = 𝒪_5·b` (`𝔓_5² ⊆ 5𝒪_5`), plus `G_12` exact `charpoly` & minpoly.
  - **Pillar 5 (`Dic₆` Companion `Z`, `K(Z)`, `gon(Z) ≤ 8`, Hurwitz `B₂`, All-Lengths `T₄` & Explicit `𝒪_2[1/3]` Mod-5 `SL₂`):**
    `Dic₆ ≤ Sym(24)`, `dic6Graph` (`K_{4,4}` quotient, `charpoly`, `3`-adic Bass–Ihara), literal
    `AddEquiv` `K(Z)` (`Nat.card = 429,923,020,800`), `HasDivisorialGonalityAtMost dic6Graph 8`, Hurwitz
    `B_2` & `w_4`, universal all-lengths `T_4` projective non-scalarity & word injectivity, and explicit
    localized Hurwitz order `R := Subring.closure {i, j, k, (1+i+j+k)/2, 1/3}` with pointwise `ratToZMod 5`
    `RingHom` surjecting onto `SL₂(ZMod 5)`.
- **External compute / classical literature bridges** (`π_Y(m)` table, Dhar lower bounds `gon(Y) ≥ 6`/`gon(Z) ≥ 8`,
  `32` Hurwitz surjections, `19+19` Manin `T_2`/`T_3` sweeps, Tate's theorem, Takeuchi, Strong Approximation,
  Cerednik–Drinfeld, Ribet) are explicitly scoped in `formalization.yaml` and `FORMALIZATION_LEDGER.md`.
-/

@[expose] public section

namespace MorpheusPC2Challenge

open Polynomial Matrix
open scoped Quaternion Matrix

/-! ### Standalone Canonical Definitions (Mathlib4 Types Only, Zero `sorry` in Definitions) -/

/-- Bass–Ihara deformed matrix `I - X • A + q X^2 • I` over `Polynomial R`. -/
noncomputable def iharaMatrix {n : ℕ} {R : Type*} [CommRing R] (q : R)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (Polynomial R) :=
  (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • (Polynomial.C : R →+* Polynomial R).mapMatrix A +
    (Polynomial.C q * Polynomial.X ^ 2) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))

/-- Textbook Baker–Norine effective divisor `D : V → ℤ` (`∀ v, 0 ≤ D v`). -/
def IsEffectiveDivisor {V : Type*} (D : V → ℤ) : Prop :=
  ∀ v : V, 0 ≤ D v

/-- Total degree of a divisor `D : V → ℤ` on a finite graph: `deg(D) = ∑ v, D v`. -/
def divisorDeg {V : Type*} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

/-- Discrete graph Laplacian action `(L_G f)(v) = ∑ w ∈ N_G(v), (f v - f w)`. -/
def graphLaplacianAction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (v : V) : ℤ :=
  ∑ w ∈ G.neighborFinset v, (f v - f w)

/-- Baker–Norine linear equivalence `D₁ ∼ D₂`: `D₂ = D₁ - L_G f` for some firing script `f : V → ℤ`. -/
def DivisorLinearlyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v : V, D₂ v = D₁ v - graphLaplacianAction G f v

/-- Baker–Norine positive rank `r_G(D) ≥ 1`: for every vertex `q`, `D ∼ E` for some effective `E` with `E q ≥ 1`. -/
def HasPositiveDivisorRank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : V → ℤ) : Prop :=
  ∀ q : V, ∃ E : V → ℤ, IsEffectiveDivisor E ∧ DivisorLinearlyEquiv G D E ∧ 1 ≤ E q

/-- Baker–Norine divisorial graph gonality bound `gon(G) ≤ k`: effective divisor of degree `k` and rank `≥ 1`. -/
def HasDivisorialGonalityAtMost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℤ) : Prop :=
  ∃ D : V → ℤ, IsEffectiveDivisor D ∧ divisorDeg D = k ∧ HasPositiveDivisorRank G D

/-- Bijection between `Fin 24` and the 24 major/minor triads `Bool × ZMod 12`. -/
def triadEquiv : Fin 24 ≃ Bool × ZMod 12 where
  toFun v :=
    if v.val < 12 then (false, (v.val : ZMod 12))
    else (true, ((v.val - 12 : ℕ) : ZMod 12))
  invFun p :=
    if p.1 then ⟨12 + p.2.val, Nat.add_lt_add_left p.2.val_lt 12⟩
    else ⟨p.2.val, Nat.lt_trans p.2.val_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 11))⟩
  left_inv v := by revert v; decide
  right_inv p := by revert p; decide

/-- Action of Hook's UTT element `⟨rev, a, b⟩` on `Bool × ZMod 12`. -/
def uttActPair (rev : Bool) (a b : ZMod 12) (p : Bool × ZMod 12) : Bool × ZMod 12 :=
  if !rev then (p.1, if !p.1 then p.2 + a else p.2 + b)
  else (!p.1, if !p.1 then p.2 + a else p.2 + b)

/-- Hook's UTT element `⟨rev, a, b⟩` as an explicit permutation in `Equiv.Perm (Fin 24)`. -/
def uttPerm (rev : Bool) (a b : ZMod 12) : Equiv.Perm (Fin 24) :=
  (triadEquiv.trans
    ({ toFun := uttActPair rev a b
       invFun := if !rev then uttActPair false (-a) (-b) else uttActPair true (-b) (-a)
       left_inv := fun ⟨m, r⟩ => by cases rev <;> cases m <;> simp [uttActPair]
       right_inv := fun ⟨m, r⟩ => by cases rev <;> cases m <;> simp [uttActPair] } :
      Equiv.Perm (Bool × ZMod 12))).trans triadEquiv.symm

def permT1 : Equiv.Perm (Fin 24) := uttPerm false 1 1
def permT3 : Equiv.Perm (Fin 24) := uttPerm false 3 3
def permT6 : Equiv.Perm (Fin 24) := uttPerm false 6 6
def permP  : Equiv.Perm (Fin 24) := uttPerm true 0 0
def permL  : Equiv.Perm (Fin 24) := uttPerm true 4 8
def permR  : Equiv.Perm (Fin 24) := uttPerm true 9 3
def permQ  : Equiv.Perm (Fin 24) := uttPerm true 1 0
def permS_nauru : Equiv.Perm (Fin 24) := uttPerm true 6 6
def permG_nauru : Equiv.Perm (Fin 24) := uttPerm false 1 5

/-- Lewin's pitch-class inversion `I_0 : (r, ±) ↦ (5 - r, ∓)` in `Equiv.Perm (Fin 24)`. -/
def permI0 : Equiv.Perm (Fin 24) :=
  (triadEquiv.trans
    ({ toFun := fun p => (!p.1, 5 - p.2)
       invFun := fun p => (!p.1, 5 - p.2)
       left_inv := fun ⟨m, r⟩ => by cases m <;> simp
       right_inv := fun ⟨m, r⟩ => by cases m <;> simp } :
      Equiv.Perm (Bool × ZMod 12))).trans triadEquiv.symm

/-- Mode-local major inversion `I_maj : (r, +) ↦ (-r, +), (r, -) ↦ (r, -)` in `QUTT`. -/
def permImaj : Equiv.Perm (Fin 24) :=
  (triadEquiv.trans
    ({ toFun := fun p => if !p.1 then (false, -p.2) else (true, p.2)
       invFun := fun p => if !p.1 then (false, -p.2) else (true, p.2)
       left_inv := fun ⟨m, r⟩ => by cases m <;> simp
       right_inv := fun ⟨m, r⟩ => by cases m <;> simp } :
      Equiv.Perm (Bool × ZMod 12))).trans triadEquiv.symm

def uttParityVal (g : Equiv.Perm (Fin 24)) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd ((((g ⟨0, by decide⟩).val + (g ⟨12, by decide⟩).val : ℕ) : ZMod 2))

def uttSubgroup : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {permT1, permP, permL, permR, permQ}

def subTPLR : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {permT1, permP, permL, permR}

def subTI : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {permT1, permI0}

def subPLR : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {permP, permL, permR}

def subTIPLR : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {permT1, permI0, permP, permL, permR}

def IsSimplyTransPerm (H : Subgroup (Equiv.Perm (Fin 24))) : Prop :=
  ∀ u v : Fin 24, ∃! g : H, g.1 u = v

def simplyTransSubgroupPerm (u b : ZMod 12) : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {uttPerm false 1 u, uttPerm true 0 b}

/-- Nauru graph `Y = GP(12, 5)` adjacency predicate on `Fin 24`. -/
def nauruAdjBool (u v : Fin 24) : Bool :=
  if u.val < 12 && v.val < 12 then
    ((u.val + 1) % 12 == v.val) || ((v.val + 1) % 12 == u.val)
  else if u.val < 12 && v.val ≥ 12 then v.val - 12 == u.val
  else if u.val ≥ 12 && v.val < 12 then u.val - 12 == v.val
  else
    let ru := u.val - 12
    let rv := v.val - 12
    ((ru + 5) % 12 == rv) || ((rv + 5) % 12 == ru)

def nauruGraph : SimpleGraph (Fin 24) where
  Adj u v := nauruAdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

instance : DecidableRel nauruGraph.Adj := fun u v =>
  decidable_of_iff (nauruAdjBool u v = true) Iff.rfl

def nauruColor (v : Fin 24) : Bool :=
  if v.val < 12 then v.val % 2 == 0 else (v.val - 12) % 2 == 1

def nauruInvG (c : ℕ) (v : Fin 24) : Fin 24 :=
  if v.val < 12 then
    ⟨12 + (5 * v.val + c) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos 11)) 12⟩
  else
    ⟨(5 * (v.val - 12) + c) % 12,
      Nat.lt_trans (Nat.mod_lt _ (Nat.succ_pos 11)) (Nat.lt_add_of_pos_right (Nat.succ_pos 11))⟩

def nauruReducedLaplacian : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j =>
    if i = j then 3 else -(nauruGraph.adjMatrix ℤ
      ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
      ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)

def nauruHexDivisorFn (v : Fin 24) : ℤ :=
  if v.val == 0 || v.val == 1 || v.val == 2 || v.val == 12 || v.val == 14 || v.val == 19 then 1 else 0

def f2EllipticCurve : Fin 5 → WeierstrassCurve (ZMod 2)
  | ⟨0, _⟩ => ⟨0, 0, 1, 1, 1⟩
  | ⟨1, _⟩ => ⟨1, 1, 0, 0, 1⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0, 0⟩
  | ⟨3, _⟩ => ⟨1, 0, 0, 0, 1⟩
  | ⟨4, _⟩ => ⟨0, 0, 1, 1, 0⟩

def eisNormLat (x y : ℕ) : Fin 6 × Fin 2 :=
  let q := y / 2
  (⟨(x + 4 * q) % 6, Nat.mod_lt _ (by decide)⟩, ⟨y % 2, Nat.mod_lt _ (by decide)⟩)

def eisHoneycombAdjBool (u v : Bool × Fin 6 × Fin 2) : Bool :=
  let checkAB (a : Fin 6 × Fin 2) (b : Fin 6 × Fin 2) : Bool :=
    b == eisNormLat a.1.val a.2.val ||
    b == eisNormLat (a.1.val + 1) a.2.val ||
    b == eisNormLat a.1.val (a.2.val + 1)
  match u.1, v.1 with
  | false, true => checkAB u.2 v.2
  | true, false => checkAB v.2 u.2
  | _, _ => false

def eisensteinHoneycombGraph : SimpleGraph (Bool × Fin 6 × Fin 2) where
  Adj u v := eisHoneycombAdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

def eisNorm (a b : ℤ) : ℤ := a ^ 2 - a * b + b ^ 2

def lameMatA (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, -1; 1, -1]
def lameMatB {R : Type*} [CommRing R] (p : R) : Matrix (Fin 2) (Fin 2) R := !![p, 1; p + 1, -p]
def lameMatT {R : Type*} [CommRing R] (p u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![u, 1; -2 * p * u - (p + 1), -u]

def qTrd {R : Type*} [CommRing R] {a b : R} (q : ℍ[R, a, b]) : R := 2 * q.re
def qNrd {R : Type*} [CommRing R] {a b : R} (q : ℍ[R, a, b]) : R :=
  q.re ^ 2 - a * q.imI ^ 2 - b * q.imJ ^ 2 + a * b * q.imK ^ 2
def qTau {K : Type*} [Field K] {a b : K} (q : ℍ[K, a, b]) : K := (qTrd q) ^ 2 / qNrd q

def fvA {K : Type*} [Field K] (Db : K) : ℍ[K, -3, Db] := ⟨-(1 / 2), 1 / 2, 0, 0⟩
def fvJ {K : Type*} [Field K] (Db : K) : ℍ[K, -3, Db] := ⟨0, 0, 1, 0⟩
def fvT {K : Type*} [Field K] (Db : K) (α γ : K) : ℍ[K, -3, Db] := ⟨0, α, 0, γ⟩

def quatToMat2C : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q :=
    !![(q.re : ℂ) + (q.imI : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I;
       -(q.imJ : ℂ) + (q.imK : ℂ) * Complex.I, (q.re : ℂ) - (q.imI : ℂ) * Complex.I]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

noncomputable def tauReal (q : Quaternion ℝ) : ℝ := (2 * q.re) ^ 2 / Quaternion.normSq q
noncomputable def wilsonAction (q : Quaternion ℝ) : ℝ := 1 - (1 / 2) * Real.sqrt (tauReal q)

def sl2E12 (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

def sl2E21 (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

def ratToZMod (p : ℕ) (r : ℚ) : ZMod p :=
  (r.num : ZMod p) * ((r.den : ZMod p)⁻¹)

def b5Basis52 : Fin 4 → ℍ[ℚ, -3, -5]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => fvA (-5)
  | ⟨2, _⟩ => fvT (-5) (5 / 3) (1 / 3)
  | ⟨3, _⟩ => fvA (-5) * fvT (-5) (5 / 3) (1 / 3)

def b5Basis12 : Fin 4 → ℍ[ℚ, -3, -5]
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => fvA (-5)
  | ⟨2, _⟩ => fvT (-5) (1 / 3) (1 / 3)
  | ⟨3, _⟩ => fvA (-5) * fvT (-5) (1 / 3) (1 / 3)

def b5GramMatrix (basis : Fin 4 → ℍ[ℚ, -3, -5]) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun r c => qTrd (basis r * star (basis c))

def b5LinComb (basis : Fin 4 → ℍ[ℚ, -3, -5]) (v : Fin 4 → ℤ) : ℍ[ℚ, -3, -5] :=
  ∑ i : Fin 4, (v i : ℚ) • basis i

def b5Coord52 (q : ℍ[ℚ, -3, -5]) : Fin 4 → ℚ
  | ⟨0, _⟩ => q.re + q.imI - 5 * q.imJ - 5 * q.imK
  | ⟨1, _⟩ => 2 * q.imI - 10 * q.imK
  | ⟨2, _⟩ => -q.imJ + 3 * q.imK
  | ⟨3, _⟩ => -2 * q.imJ

def g12AdjBool (u v : Fin 12) : Bool :=
  ((u.val + 1) % 12 == v.val) || ((v.val + 1) % 12 == u.val) || ((5 * (u.val + 10)) % 12 == v.val)

def truncTetGraph : SimpleGraph (Fin 12) where
  Adj u v := g12AdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

instance : DecidableRel truncTetGraph.Adj := fun u v =>
  decidable_of_iff (g12AdjBool u v = true) Iff.rfl

def nauruToG12 (v : Fin 24) : Fin 12 :=
  if h : v.val < 12 then ⟨v.val, h⟩
  else ⟨(5 * (v.val - 12 + 10)) % 12, Nat.mod_lt _ (by decide)⟩

/-- Regular representation of `Dic₆ = ⟨x, y | x¹² = 1, y² = x⁶, y x y⁻¹ = x⁻¹⟩` in `Equiv.Perm (Fin 24)`. -/
def dic6FinMul (u v : Fin 24) : Fin 24 :=
  if u.val < 12 then
    if v.val < 12 then
      ⟨(u.val + v.val) % 12,
        Nat.lt_trans (Nat.mod_lt _ (Nat.succ_pos 11)) (Nat.lt_add_of_pos_right (Nat.succ_pos 11))⟩
    else
      ⟨12 + (u.val + (v.val - 12)) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos 11)) 12⟩
  else
    let k1 := u.val - 12
    if v.val < 12 then
      ⟨12 + (k1 + 12 - v.val) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos 11)) 12⟩
    else
      ⟨(k1 + 18 - (v.val - 12)) % 12,
        Nat.lt_trans (Nat.mod_lt _ (Nat.succ_pos 11)) (Nat.lt_add_of_pos_right (Nat.succ_pos 11))⟩

def dic6PermX : Equiv.Perm (Fin 24) where
  toFun u := dic6FinMul ⟨1, by decide⟩ u
  invFun u := dic6FinMul ⟨11, by decide⟩ u
  left_inv := by decide
  right_inv := by decide

def dic6PermY : Equiv.Perm (Fin 24) where
  toFun u := dic6FinMul ⟨12, by decide⟩ u
  invFun u := dic6FinMul ⟨18, by decide⟩ u
  left_inv := by decide
  right_inv := by decide

def dic6Subgroup : Subgroup (Equiv.Perm (Fin 24)) :=
  Subgroup.closure {dic6PermX, dic6PermY}

def dic6AdjBool (u v : Fin 24) : Bool :=
  v == dic6FinMul u ⟨1, by decide⟩ || v == dic6FinMul u ⟨11, by decide⟩ ||
  v == dic6FinMul u ⟨12, by decide⟩ || v == dic6FinMul u ⟨18, by decide⟩

def dic6Graph : SimpleGraph (Fin 24) where
  Adj u v := dic6AdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

instance : DecidableRel dic6Graph.Adj := fun u v =>
  decidable_of_iff (dic6AdjBool u v = true) Iff.rfl

def dic6Color (v : Fin 24) : Bool :=
  if v.val < 12 then v.val % 2 == 0 else (v.val - 12) % 2 == 1

def dic6QuotK44 (u : Fin 24) : Fin 8 :=
  if u.val < 12 then
    ⟨u.val % 4, Nat.lt_trans (Nat.mod_lt _ (Nat.succ_pos 3)) (Nat.lt_add_of_pos_right (Nat.succ_pos 3))⟩
  else
    ⟨4 + (u.val - 12) % 4, Nat.add_lt_add_left (Nat.mod_lt _ (Nat.succ_pos 3)) 4⟩

def dic6ReducedLaplacian : Matrix (Fin 23) (Fin 23) ℤ :=
  Matrix.of fun i j =>
    if i = j then 4 else -(dic6Graph.adjMatrix ℤ
      ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
      ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩)

def dic6GonDivisorFn (v : Fin 24) : ℤ :=
  if v.val == 0 || v.val == 1 || v.val == 6 || v.val == 7 ||
     v.val == 12 || v.val == 13 || v.val == 18 || v.val == 19 then 1 else 0

def dic6RingProj (u : Fin 24) : ℕ :=
  if u.val < 12 then u.val % 6 else (u.val - 12) % 6

def hbA  : Quaternion ℚ := ⟨0, 1, 1, 0⟩
def hbB  : Quaternion ℚ := ⟨0, 1, -1, 0⟩
def hbTx : Quaternion ℚ := ⟨0, 1, 1, 1⟩
def hbTy : Quaternion ℚ := ⟨0, 1, -1, 1⟩
def hbW4 : Quaternion ℚ := ⟨5, 6, -2, 4⟩
def hbTxPert : Quaternion ℚ := ⟨1, 1, 1, 0⟩

def hurwitzMod3Hom : Quaternion (ZMod 3) →+* Matrix (Fin 2) (Fin 2) (ZMod 3) where
  toFun q :=
    !![q.re + q.imI + q.imK, q.imI + 2 * q.imJ + 2 * q.imK;
       q.imI + q.imJ + 2 * q.imK, q.re + 2 * q.imI + 2 * q.imK]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> decide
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
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

def quatIntToZMod3 : Quaternion ℤ →+* Quaternion (ZMod 3) where
  toFun q := ⟨(q.re : ZMod 3), (q.imI : ZMod 3), (q.imJ : ZMod 3), (q.imK : ZMod 3)⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
      QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> push_cast <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

def hurwitzEdgeGen : Fin 4 → Quaternion ℤ
  | ⟨0, _⟩ => ⟨0, 1, 1, 1⟩
  | ⟨1, _⟩ => ⟨0, -1, -1, 1⟩
  | ⟨2, _⟩ => ⟨0, 1, -1, 1⟩
  | ⟨3, _⟩ => ⟨0, -1, 1, 1⟩

def hurwitzEdgeGenQ (m : Fin 4) : Quaternion ℚ :=
  let q := hurwitzEdgeGen m
  ⟨(q.re : ℚ), (q.imI : ℚ), (q.imJ : ℚ), (q.imK : ℚ)⟩

def evalHurwitzQuat : List (Fin 4) → Quaternion ℤ
  | [] => 1
  | [m] => hurwitzEdgeGen m
  | n :: m :: rest => hurwitzEdgeGen n * evalHurwitzQuat (m :: rest)

def IsReducedT4Word : List (Fin 4) → Prop
  | [] => True
  | [_] => True
  | n :: m :: rest => n ≠ m ∧ IsReducedT4Word (m :: rest)

-- ============================================================================
-- Pillar 0: Universal Spectral Similarity & Unimodular SNF Cokernel Framework
-- ============================================================================

theorem cokernel_equiv_pi_zmod_of_unimodular {n : ℕ}
    (L U Uinv V Vinv : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ)
    (hU1 : U * Uinv = 1) (hU2 : Uinv * U = 1)
    (hV1 : V * Vinv = 1) (hV2 : Vinv * V = 1)
    (hSNF : U * L * V = Matrix.diagonal (fun i => (d i : ℤ))) :
    Nonempty (((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) ≃+ ((i : Fin n) → ZMod (d i))) := by
  sorry

theorem natCard_cokernel_of_unimodular {n : ℕ}
    (L U Uinv V Vinv : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ)
    (hd : ∀ i, d i ≠ 0)
    (hU1 : U * Uinv = 1) (hU2 : Uinv * U = 1)
    (hV1 : V * Vinv = 1) (hV2 : Vinv * V = 1)
    (hSNF : U * L * V = Matrix.diagonal (fun i => (d i : ℤ))) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) = ∏ i : Fin n, d i := by
  sorry

theorem charpoly_eq_of_scaled_similarity {n : ℕ}
    (A B V W : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hAV : A * V = V * B) (hVW : V * W = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hWV : W * V = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    A.charpoly = B.charpoly := by
  sorry

theorem ihara_det_eq_of_scaled_similarity {n : ℕ} (q : ℤ)
    (A B V W : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hAV : A * V = V * B) (hVW : V * W = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hWV : W * V = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (iharaMatrix q A).det = (iharaMatrix q B).det := by
  sorry

theorem ihara_det_diagonal {n : ℕ} {R : Type*} [CommRing R] (q : R) (lam : Fin n → R) :
    (iharaMatrix q (Matrix.diagonal lam)).det =
      ∏ i : Fin n, (1 - Polynomial.C (lam i) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2) := by
  sorry

-- ============================================================================
-- Pillar 1: Triadic Wreath Product UTT, Non-Fusion & 24-Subgroup Census
-- ============================================================================

theorem card_uttSubgroup : Nat.card uttSubgroup = 288 := by sorry

theorem subTPLR_eq_even_parity_and_card :
    (∃ ε : uttSubgroup →* Multiplicative (ZMod 2),
      Function.Surjective ε ∧
      (∀ g : uttSubgroup, ε g = uttParityVal g.1) ∧
      subTPLR ≤ uttSubgroup ∧
      subTPLR.subgroupOf uttSubgroup = ε.ker) ∧
    Nat.card subTPLR = 144 ∧
    permQ ∈ uttSubgroup ∧
    permQ ∉ subTPLR ∧
    orderOf permQ = 24 := by
  sorry

theorem permI0_normalizes_and_not_mem_utt :
    permI0 ∉ uttSubgroup ∧
    permI0⁻¹ = permI0 ∧
    ∀ g ∈ uttSubgroup, permI0 * g * permI0⁻¹ ∈ uttSubgroup := by
  sorry

theorem permImaj_not_normalizing_utt :
    ∃ g ∈ uttSubgroup, permImaj * g * permImaj⁻¹ ∉ uttSubgroup := by
  sorry

theorem cfs_commute_and_exponent_twelve :
    (∀ x ∈ subTI, ∀ y ∈ subPLR, Commute x y) ∧
    (∀ g ∈ subTIPLR, g ^ 12 = 1) := by
  sorry

theorem not_mulEquiv_utt_subTIPLR : IsEmpty (uttSubgroup ≃* subTIPLR) := by sorry

theorem utt_simplyTrans_classification_and_count :
    Fintype.card {p : ZMod 12 × ZMod 12 // IsUnit p.1 ∧ (p.1 - 1) * p.2 = 0} = 24 ∧
    (∀ (u b : ZMod 12), IsUnit u → (u - 1) * b = 0 →
      simplyTransSubgroupPerm u b ≤ uttSubgroup ∧ IsSimplyTransPerm (simplyTransSubgroupPerm u b)) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 24)), H ≤ uttSubgroup → IsSimplyTransPerm H →
      ∃! p : {p : ZMod 12 × ZMod 12 // IsUnit p.1 ∧ (p.1 - 1) * p.2 = 0},
        H = simplyTransSubgroupPerm p.1.1 p.1.2) := by
  sorry

theorem nauru_generators_decomp_and_M5 :
    permS_nauru = permT6 * permP ∧
    permG_nauru = permT3 * (permL * permR) ^ 2 ∧
    permS_nauru ∈ subTPLR ∧
    permG_nauru ∈ subTPLR ∧
    permS_nauru ∈ simplyTransSubgroupPerm 5 0 ∧
    permG_nauru ∈ simplyTransSubgroupPerm 5 0 := by
  sorry

-- ============================================================================
-- Pillar 2: Nauru Graph GP(12,5), Exact Spectrum, 5/5 F2-Elliptic, K(Y) & Eisenstein Iso
-- ============================================================================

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
  sorry

theorem nauruGraph_charpoly :
    (nauruGraph.adjMatrix ℤ).charpoly =
      (X - C 3) * (X + C 3) * (X - C 2) ^ 6 * (X + C 2) ^ 6 *
      (X - C 1) ^ 3 * (X + C 1) ^ 3 * X ^ 4 := by
  sorry

theorem nauruGraph_ihara_weil_splitting :
    (1 - X ^ 2) ^ 12 * (iharaMatrix (2 : ℤ) (nauruGraph.adjMatrix ℤ)).det =
      (1 - X ^ 2) ^ 13 * (1 - C 4 * X ^ 2) * (1 + C 2 * X ^ 2) ^ 4 *
      (1 - X + C 2 * X ^ 2) ^ 3 * (1 + X + C 2 * X ^ 2) ^ 3 *
      (1 - C 2 * X + C 2 * X ^ 2) ^ 6 * (1 + C 2 * X + C 2 * X ^ 2) ^ 6 := by
  sorry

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
  sorry

theorem nauru_three_free_involutions :
    ∀ c ∈ ([2, 6, 10] : List ℕ),
      (∀ v : Fin 24, nauruInvG c (nauruInvG c v) = v) ∧
      (∀ v : Fin 24, nauruInvG c v ≠ v) ∧
      (∀ v : Fin 24, nauruColor (nauruInvG c v) ≠ nauruColor v) ∧
      (∀ u v : Fin 24, nauruGraph.Adj u v ↔ nauruGraph.Adj (nauruInvG c u) (nauruInvG c v)) := by
  sorry

theorem nauru_real_ramanujan_gap_and_corridor :
    (2 : ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < 2 * Real.sqrt 2 ∧
    (1 : ℝ) / (3 - Real.sqrt 5) = (3 + Real.sqrt 5) / 4 ∧
    (1309 / 1000 : ℝ) < (3 + Real.sqrt 5) / 4 ∧
    (2 * 2 ^ 18 + 26 - 44 * 2 ^ 9 = 501786 ∧
     2 * 2 ^ 18 + 26 + 44 * 2 ^ 9 = 546842 ∧
     18 * 28560 + 144 = 514224 ∧
     501786 ≤ 514224 ∧ 514224 ≤ 546842 ∧ 546842 < 18 * 31824 + 144) := by
  sorry

theorem nauru_raynaud_cokernel_iso_and_card :
    Nonempty (((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) ≃+
      (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 30 × ZMod 120 × ZMod 360)) ∧
    Nat.card ((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) = 162000000 ∧
    (162000000 = 2 ^ 7 * 3 ^ 4 * 5 ^ 6) := by
  sorry

theorem nauru_divisorial_gonality_le_six :
    IsEffectiveDivisor nauruHexDivisorFn ∧
    divisorDeg nauruHexDivisorFn = 6 ∧
    HasPositiveDivisorRank nauruGraph nauruHexDivisorFn ∧
    HasDivisorialGonalityAtMost nauruGraph 6 := by
  sorry

theorem eisenstein_nauru_iso_and_F31 :
    Nonempty (eisensteinHoneycombGraph ≃g nauruGraph) ∧
    eisNorm 2 (-2) = 12 ∧ eisNorm 2 2 = 4 ∧ eisNorm 2 2 ≠ 12 := by
  sorry

-- ============================================================================
-- Pillar 3: Lamé Amalgam, Fricke–Vogt Law, Rational Classification & SU(2) Wilson
-- ============================================================================

theorem split_involution_obstruction_padicVal (p q : ℤ) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (8 : ℤ) ∣ (q ^ 2 - p ^ 2) ∧ padicValInt 2 (q ^ 2 - p ^ 2) ≠ 1 := by
  sorry

theorem lame_family_universal_identities {R : Type*} [CommRing R] (p u : R) :
    (lameMatA R) ^ 3 = 1 ∧
    lameMatT p u * lameMatB p = -(lameMatB p * lameMatT p u) ∧
    (lameMatB p).det = -(p ^ 2 + p + 1) ∧
    (lameMatT p u).det = (p + 1) + 2 * p * u - u ^ 2 ∧
    (lameMatT 1 u * lameMatA R).trace = 3 * (u + 1) ∧
    (lameMatT 1 u * lameMatA R).det = 2 + 2 * u - u ^ 2 := by
  sorry

theorem qNrd_mul {R : Type*} [CommRing R] {a b : R} (x y : ℍ[R, a, b]) :
    qNrd (x * y) = qNrd x * qNrd y := by
  sorry

theorem fricke_vogt_traceless_anticomm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {Db : K} (hDb : Db ≠ 0) (α β γ : K) :
    (⟨0, α, β, γ⟩ : ℍ[K, -3, Db]) * fvJ Db = -(fvJ Db * (⟨0, α, β, γ⟩ : ℍ[K, -3, Db])) ↔ β = 0 := by
  sorry

theorem fricke_vogt_universal_law {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (Db α γ : K) (hα : α ≠ 0) (hden : α ^ 2 - Db * γ ^ 2 ≠ 0) :
    let a := fvA Db
    let t := fvT Db α γ
    let ta := t * a
    let ta2 := t * (a ^ 2)
    let x := qTau ta
    a ^ 3 = 1 ∧
    x = 3 * α ^ 2 / (α ^ 2 - Db * γ ^ 2) ∧
    Db * (γ / α) ^ 2 = (x - 3) / x ∧
    qTau (ta * ta2) = (x - 1) ^ 2 ∧
    qTau (ta ^ 2 * ta2) = x * (x - 2) ^ 2 ∧
    qTau (ta ^ 3 * ta2) = (x ^ 2 - 3 * x + 1) ^ 2 ∧
    qTau (ta ^ 6) = (x ^ 3 - 6 * x ^ 2 + 9 * x - 2) ^ 2 := by
  sorry

theorem definite_window_of_fricke_vogt (Db α γ : ℝ) (hDb : Db < 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    let x := qTau (fvT Db α γ * fvA Db)
    0 < x ∧ x < 3 := by
  sorry

theorem rational_arithmetic_classification :
    (∀ x : ℚ,
      (∃ (m : ℤ) (e : ℕ), (x ^ 3 - 6 * x ^ 2 + 9 * x - 2) ^ 2 = (m : ℚ) / (2 : ℚ) ^ e) →
      ∃ k : ℕ, x.den = 2 ^ k) ∧
    (∀ p u : ℤ, p % 4 = 1 → (2 : ℤ) ∣ u →
      let M := lameMatT (p : ℚ) (u : ℚ) * lameMatA ℚ
      M.det ≠ 0 →
      let x : ℚ := M.trace ^ 2 / M.det
      2 ∣ x.den ∧ ¬(4 ∣ x.den)) ∧
    (∀ x : ℚ,
      (0 < x ∧ x < 3 ∧ ¬(4 ∣ x.den) ∧
       (x - 1) ^ 2 ≠ 0 ∧ x * (x - 2) ^ 2 ≠ 0 ∧
       (∃ (m : ℤ) (e : ℕ), (x ^ 3 - 6 * x ^ 2 + 9 * x - 2) ^ 2 = (m : ℚ) / (2 : ℚ) ^ e)) ↔
      (x = 1 / 2 ∨ x = 3 / 2 ∨ x = 5 / 2)) := by
  sorry

theorem b3_and_b5_rational_arithmetic_witnesses :
    let a3 : ℍ[ℚ, -3, -1] := fvA (-1)
    let b3 : ℍ[ℚ, -3, -1] := fvJ (-1)
    let t3 : ℍ[ℚ, -3, -1] := fvT (-1) 1 1
    let g6_3 : ℍ[ℚ, -3, -1] := ⟨11 / 2, -(3 / 2), 9 / 2, -(3 / 2)⟩
    let a5 : ℍ[ℚ, -3, -5] := fvA (-5)
    let t52 : ℍ[ℚ, -3, -5] := fvT (-5) (5 / 3) (1 / 3)
    let t12 : ℍ[ℚ, -3, -5] := fvT (-5) (1 / 3) (1 / 3)
    (t3 * b3 = -(b3 * t3) ∧ qNrd t3 = 6 ∧ qTau (t3 * a3) = 3 / 2 ∧
      (t3 * a3) ^ 6 = (27 : ℚ) • g6_3 ∧ qTrd g6_3 = 11 ∧ qNrd g6_3 = 64 ∧
      qTau g6_3 = 121 / 64) ∧
    (qNrd t52 = 10 ∧ qTau (t52 * a5) = 5 / 2 ∧
      qTau ((t52 * a5) ^ 6) = 121 / 64 ∧
      qTau ((t52 * a5) ^ 6 * (t52 * a5 ^ 2) ^ 2) = 169 / 256) ∧
    (qNrd t12 = 2 ∧ qTau (t12 * a5) = 1 / 2 ∧
      qTau ((t12 * a5) ^ 6) = 81 / 64) ∧
    (((9 / 2 : ℚ) ^ 3 - 6 * (9 / 2 : ℚ) ^ 2 + 9 * (9 / 2 : ℚ) - 2) ^ 2 = 4225 / 64 ∧
      (4225 / 64 : ℚ) > 4) ∧
    ((38 * 38 - 38 + 2 : ℤ) % 64 = 0 ∧ (38 : ℤ) % 2 = 0) := by
  sorry

theorem quatToMat2C_mem_specialUnitaryGroup (q : Quaternion ℝ) (hq : q ≠ 0) :
    ((Real.sqrt (Quaternion.normSq q) : ℂ)⁻¹) • quatToMat2C q ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  sorry

theorem su2_wilson_action_bounds (q : Quaternion ℝ) (hq : q ≠ 0) :
    0 ≤ tauReal q ∧ tauReal q ≤ 4 ∧
    0 ≤ wilsonAction q ∧ wilsonAction q ≤ 1 ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (121 / 64) = 5 / 16) ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (81 / 64) = 7 / 16) ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (169 / 256) = 19 / 32) ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (100 / 81) = 4 / 9) ∧
    ((49 / 4 : ℝ) > 4 ∧ (1156 / 81 : ℝ) > 4 ∧ (7225 / 256 : ℝ) > 4 ∧ (4225 / 64 : ℝ) > 4) := by
  sorry

-- ============================================================================
-- Pillar 4: Universal Twin Duality, All-Primes |SL₂(F)|, B₅ Ideal & G₁₂ Spectrum
-- ============================================================================

theorem universal_twin_duality {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (Db α γ : K) (hDb : Db ≠ 0) (hden : α ^ 2 - Db * γ ^ 2 ≠ 0) :
    qTau ((fvJ Db * fvT Db α γ) * fvA Db) + qTau (fvT Db α γ * fvA Db) = 3 := by
  sorry

theorem card_SL2_fin_field (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  sorry

theorem sl2_zmod_prime_bounds_and_mod3_surjection (p : ℕ) [Fact (Nat.Prime p)] :
    (p ≥ 5 → Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 120) ∧
    (p ≥ 7 → Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) ≥ 336) ∧
    Subgroup.closure ({sl2E12 p, sl2E21 p} : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ ∧
    (∀ q : ℍ[ℚ, -3, -5], q = ∑ i : Fin 4, b5Coord52 q i • b5Basis52 i) ∧
    let R : Subring (ℍ[ℚ, -3, -5]) :=
      Subring.closure (Set.range b5Basis52 ∪ {(1 / 2 : ℚ) • (1 : ℍ[ℚ, -3, -5])})
    ∃ φ : R →+* Matrix (Fin 2) (Fin 2) (ZMod 3),
      (∀ x : R,
        (∀ i : Fin 4, ¬(3 ∣ (b5Coord52 x.1 i).den)) ∧
        let c0 := ratToZMod 3 (b5Coord52 x.1 0)
        let c1 := ratToZMod 3 (b5Coord52 x.1 1)
        let c2 := ratToZMod 3 (b5Coord52 x.1 2)
        let c3 := ratToZMod 3 (b5Coord52 x.1 3)
        φ x = !![c0 + 2 * c3, c1 + c2; 2 * c1 + 2 * c2 + c3, c0 + 2 * c1 + 2 * c3]) ∧
      ∃ (g₁ g₂ : R) (hg₁ : (φ g₁).det = 1) (hg₂ : (φ g₂).det = 1),
        g₁.1 = fvA (-5) ∧
        g₂.1 = (-(1 / 10 : ℚ)) • (fvT (-5) (5 / 3) (1 / 3) * fvA (-5) * fvT (-5) (5 / 3) (1 / 3)) ∧
        qNrd g₁.1 = 1 ∧ qNrd g₂.1 = 1 ∧
        Subgroup.closure ({⟨φ g₁, hg₁⟩, ⟨φ g₂, hg₂⟩} :
          Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤ := by
  sorry

theorem b5_ramified_ideal_and_congruence_indices :
    Function.Injective (b5LinComb b5Basis52) ∧
    Function.Injective (b5LinComb b5Basis12) ∧
    (∃ O52 O12 : Subring (ℍ[ℚ, -3, -5]),
      (O52 : Set (ℍ[ℚ, -3, -5])) = Set.range (b5LinComb b5Basis52) ∧
      (O12 : Set (ℍ[ℚ, -3, -5])) = Set.range (b5LinComb b5Basis12) ∧
      (∀ x ∈ O52, IsIntegral ℤ x) ∧
      (∀ x ∈ O12, IsIntegral ℤ x) ∧
      (∀ O' : Subring (ℍ[ℚ, -3, -5]), O52 ≤ O' → (∀ x ∈ O', IsIntegral ℤ x) → O' = O52) ∧
      (∀ O' : Subring (ℍ[ℚ, -3, -5]), O12 ≤ O' → (∀ x ∈ O', IsIntegral ℤ x) → O' = O12) ∧
      fvJ (-5) ∈ O52 ∧ fvJ (-5) ∈ O12 ∧
      fvJ (-5) * fvJ (-5) = (-5 : ℚ) • (1 : ℍ[ℚ, -3, -5]) ∧
      (∀ x ∈ O52, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) ↔
        ((∃ y ∈ O52, x = fvJ (-5) * y) ∧ (∃ y ∈ O52, x = y * fvJ (-5)))) ∧
      (∀ x ∈ O12, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) ↔
        ((∃ y ∈ O12, x = fvJ (-5) * y) ∧ (∃ y ∈ O12, x = y * fvJ (-5)))) ∧
      (∀ x ∈ O52, ∀ y ∈ O52, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) → (∃ l : ℤ, qNrd y = 5 * (l : ℚ)) →
        ∃ z ∈ O52, x * y = (5 : ℚ) • z) ∧
      (∀ x ∈ O12, ∀ y ∈ O12, (∃ k : ℤ, qNrd x = 5 * (k : ℚ)) → (∃ l : ℤ, qNrd y = 5 * (l : ℚ)) →
        ∃ z ∈ O12, x * y = (5 : ℚ) • z) ∧
      (∀ i : Fin 4,
        (∃ v : Fin 4 → ℤ, fvJ (-5) * b5Basis52 i = b5LinComb b5Basis52 v * fvJ (-5)) ∧
        (∃ v : Fin 4 → ℤ, (2 : ℚ) • (fvT (-5) (5 / 3) (1 / 3) * b5Basis52 i) =
          b5LinComb b5Basis52 v * fvT (-5) (5 / 3) (1 / 3)) ∧
        (∃ v : Fin 4 → ℤ, fvJ (-5) * b5Basis12 i = b5LinComb b5Basis12 v * fvJ (-5)) ∧
        (∃ v : Fin 4 → ℤ, (2 : ℚ) • (fvT (-5) (1 / 3) (1 / 3) * b5Basis12 i) =
          b5LinComb b5Basis12 v * fvT (-5) (1 / 3) (1 / 3)))) ∧
    (b5GramMatrix b5Basis52).det = 25 ∧
    (b5GramMatrix b5Basis12).det = 25 ∧
    (∀ v : Fin 4 → ℤ, ∃ n : ℤ, qNrd (b5LinComb b5Basis52 v) = (n : ℚ)) ∧
    (∀ v : Fin 4 → ℤ, ∃ n : ℤ, qNrd (b5LinComb b5Basis12 v) = (n : ℚ)) ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} = 25 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis52 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} = 150 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 5 * (k : ℚ)} = 25 ∧
    Nat.card {v : Fin 4 → Fin 5 // ∃ k : ℤ, qNrd (b5LinComb b5Basis12 (fun i => (v i : ℤ))) = 1 + 5 * (k : ℚ)} = 150 ∧
    (12 * 3 = 36 ∧ 36 * 4 = 144 ∧ 3 * 3 = 9 ∧ 9 * 4 = 36 ∧ 150 / 2 / 25 = 3) := by
  sorry

theorem nauru_bipartite_double_of_G12 :
    truncTetGraph.IsRegularOfDegree 3 ∧
    (∀ v : Fin 24, nauruToG12 (nauruInvG 2 v) = nauruToG12 v) ∧
    (∀ u v : Fin 24, nauruGraph.Adj u v → truncTetGraph.Adj (nauruToG12 u) (nauruToG12 v)) ∧
    (∀ x y : Fin 12, truncTetGraph.Adj x y ↔
      ∃ u v : Fin 24, nauruToG12 u = x ∧ nauruToG12 v = y ∧ nauruGraph.Adj u v) := by
  sorry

theorem truncTetGraph_charpoly_and_minpoly :
    (truncTetGraph.adjMatrix ℤ).charpoly =
      (X - C 3) * (X - C 2) ^ 3 * X ^ 2 * (X + C 1) ^ 3 * (X + C 2) ^ 3 ∧
    let A := truncTetGraph.adjMatrix ℤ
    A * (A - (3 : ℤ) • 1) * (A + 1) * (A * A - (4 : ℤ) • 1) = 0 := by
  sorry

-- ============================================================================
-- Pillar 5: Dic₆ Companion Z, 3-Adic Bass–Ihara, K(Z), Hurwitz B₂ & T₄ Freeness
-- ============================================================================

theorem dic6_perm_presentation_and_unique_involution :
    Nat.card dic6Subgroup = 24 ∧
    dic6PermX ^ 12 = 1 ∧
    dic6PermY ^ 2 = dic6PermX ^ 6 ∧
    dic6PermY * dic6PermX * dic6PermY⁻¹ = dic6PermX⁻¹ ∧
    (∀ g : dic6Subgroup, (g.1 ≠ 1 ∧ g.1 * g.1 = 1) ↔ g.1 = dic6PermX ^ 6) := by
  sorry

theorem dic6Graph_regular_bipartite_K44 :
    dic6Graph.IsRegularOfDegree 4 ∧
    (∀ u v : Fin 24, dic6Graph.Adj u v → dic6Color u ≠ dic6Color v) ∧
    (∀ q1 q2 : Fin 8,
      (((q1.val % 4) + (q1.val / 4)) % 2 ≠ ((q2.val % 4) + (q2.val / 4)) % 2) ↔
      ∃ u v : Fin 24, dic6QuotK44 u = q1 ∧ dic6QuotK44 v = q2 ∧ dic6Graph.Adj u v) := by
  sorry

theorem dic6Graph_charpoly :
    (dic6Graph.adjMatrix ℤ).charpoly =
      (X - C 4) * (X + C 4) * (X - C 3) ^ 2 * (X + C 3) ^ 2 *
      (X ^ 2 - C 3) ^ 4 * (X - C 1) ^ 2 * (X + C 1) ^ 2 * X ^ 6 := by
  sorry

theorem dic6Graph_ihara_3adic :
    (1 - X ^ 2) ^ 24 * (iharaMatrix (3 : ℤ) (dic6Graph.adjMatrix ℤ)).det =
      (1 - X ^ 2) ^ 25 * (1 - C 9 * X ^ 2) * (1 + C 3 * X ^ 2) ^ 6 *
      (1 - X + C 3 * X ^ 2) ^ 2 * (1 + X + C 3 * X ^ 2) ^ 2 *
      (1 - C 3 * X + C 3 * X ^ 2) ^ 2 * (1 + C 3 * X + C 3 * X ^ 2) ^ 2 *
      (1 + C 3 * X ^ 2 + C 9 * X ^ 4) ^ 4 := by
  sorry

theorem dic6_ramanujan_and_canonical_schottky_obstruction :
    (3 : ℝ) < 2 * Real.sqrt 3 ∧
    let gX : Matrix (Fin 2) (Fin 2) ℤ := !![3, 0; 0, 1]
    let gY : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]
    let gYi : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
    let w4 := gY * gX * gYi * gX
    w4.trace = 34 ∧ w4.det = 81 ∧ (w4.trace : ℚ) ^ 2 / (w4.det : ℚ) = 1156 / 81 ∧
    (1156 / 81 : ℚ) > 4 := by
  sorry

theorem dic6_raynaud_cokernel_iso_and_card :
    Nonempty (((Fin 23 → ℤ) ⧸ LinearMap.range dic6ReducedLaplacian.mulVecLin) ≃+
      (ZMod 4 × ZMod 52 × ZMod 52 × ZMod 1820 × ZMod 21840)) ∧
    Nat.card ((Fin 23 → ℤ) ⧸ LinearMap.range dic6ReducedLaplacian.mulVecLin) = 429923020800 ∧
    (429923020800 = 2 ^ 12 * 3 * 5 ^ 2 * 7 ^ 2 * 13 ^ 4) := by
  sorry

theorem dic6_gonality_witness_and_six_ring :
    IsEffectiveDivisor dic6GonDivisorFn ∧
    divisorDeg dic6GonDivisorFn = 8 ∧
    HasPositiveDivisorRank dic6Graph dic6GonDivisorFn ∧
    HasDivisorialGonalityAtMost dic6Graph 8 ∧
    (∀ u v : Fin 24, dic6Graph.Adj u v →
      let ru := dic6RingProj u
      let rv := dic6RingProj v
      ru = rv ∨ (ru + 1) % 6 = rv ∨ (rv + 1) % 6 = ru) := by
  sorry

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
  sorry

theorem hurwitz_T4_all_lengths_freeness :
    (∀ (m : Fin 4) (rest : List (Fin 4)), IsReducedT4Word (m :: rest) →
      hurwitzMod3Hom (quatIntToZMod3 (evalHurwitzQuat (m :: rest))) ≠ 0 ∧
      evalHurwitzQuat (m :: rest) ≠ 0 ∧
      ∀ c₁ c₂ : ℤ, c₁ ≠ 0 → c₁ • evalHurwitzQuat (m :: rest) ≠ c₂ • (1 : Quaternion ℤ)) ∧
    (∀ (w₁ w₂ : List (Fin 4)), IsReducedT4Word w₁ → IsReducedT4Word w₂ →
      (∃ c₁ c₂ : ℤ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ • evalHurwitzQuat w₁ = c₂ • evalHurwitzQuat w₂) →
      w₁ = w₂) := by
  sorry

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
  sorry

end MorpheusPC2Challenge
