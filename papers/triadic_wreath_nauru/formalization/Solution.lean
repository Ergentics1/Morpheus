module

public import MorpheusPC2

/-!
# Palomar Proved Solution — Paper #08 (`PC-II`)

Discharges all `48/48` theorems advertised in `Challenge.lean` by delegating to
`MorpheusPC2.SpectralSNF`, `MorpheusPC2.TriadicWreath`, `MorpheusPC2.NauruSpectral`,
`MorpheusPC2.FrickeVogtQuaternion`, `MorpheusPC2.CongruenceTwinDuality`, and
`MorpheusPC2.HurwitzDic6`, using only `[propext, Quot.sound, Classical.choice]` with
zero `sorry`, zero `sorryAx`, and zero `Lean.ofReduceBool`.

License: MIT.
-/

@[expose] public section

namespace MorpheusPC2Challenge

open Polynomial Matrix
open scoped Quaternion Matrix

/-! ### Standalone Canonical Definitions (Byte-Identical to `Challenge.lean`) -/

noncomputable def iharaMatrix {n : ℕ} {R : Type*} [CommRing R] (q : R)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) (Polynomial R) :=
  (1 : Matrix (Fin n) (Fin n) (Polynomial R)) -
    (Polynomial.X : Polynomial R) • (Polynomial.C : R →+* Polynomial R).mapMatrix A +
    (Polynomial.C q * Polynomial.X ^ 2) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))

def IsEffectiveDivisor {V : Type*} (D : V → ℤ) : Prop :=
  ∀ v : V, 0 ≤ D v

def divisorDeg {V : Type*} [Fintype V] (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

def graphLaplacianAction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℤ) (v : V) : ℤ :=
  ∑ w ∈ G.neighborFinset v, (f v - f w)

def DivisorLinearlyEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D₁ D₂ : V → ℤ) : Prop :=
  ∃ f : V → ℤ, ∀ v : V, D₂ v = D₁ v - graphLaplacianAction G f v

def HasPositiveDivisorRank {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : V → ℤ) : Prop :=
  ∀ q : V, ∃ E : V → ℤ, IsEffectiveDivisor E ∧ DivisorLinearlyEquiv G D E ∧ 1 ≤ E q

def HasDivisorialGonalityAtMost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℤ) : Prop :=
  ∃ D : V → ℤ, IsEffectiveDivisor D ∧ divisorDeg D = k ∧ HasPositiveDivisorRank G D

def triadEquiv : Fin 24 ≃ Bool × ZMod 12 where
  toFun v :=
    if v.val < 12 then (false, (v.val : ZMod 12))
    else (true, ((v.val - 12 : ℕ) : ZMod 12))
  invFun p :=
    if p.1 then ⟨12 + p.2.val, Nat.add_lt_add_left p.2.val_lt 12⟩
    else ⟨p.2.val, Nat.lt_trans p.2.val_lt (Nat.lt_add_of_pos_right (Nat.succ_pos 11))⟩
  left_inv v := by revert v; decide
  right_inv p := by revert p; decide

def uttActPair (rev : Bool) (a b : ZMod 12) (p : Bool × ZMod 12) : Bool × ZMod 12 :=
  if !rev then (p.1, if !p.1 then p.2 + a else p.2 + b)
  else (!p.1, if !p.1 then p.2 + a else p.2 + b)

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

def permI0 : Equiv.Perm (Fin 24) :=
  (triadEquiv.trans
    ({ toFun := fun p => (!p.1, 5 - p.2)
       invFun := fun p => (!p.1, 5 - p.2)
       left_inv := fun ⟨m, r⟩ => by cases m <;> simp
       right_inv := fun ⟨m, r⟩ => by cases m <;> simp } :
      Equiv.Perm (Bool × ZMod 12))).trans triadEquiv.symm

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

/-! ### Private Definitional & Subgroup Bridges to `MorpheusPC2.*` -/

private lemma triadEquiv_eq : triadEquiv = MorpheusPC2.TriadicWreath.triadEquiv := by
  ext v <;> rfl

private lemma uttPerm_eq (rev : Bool) (a b : ZMod 12) :
    uttPerm rev a b = MorpheusPC2.TriadicWreath.uttToPerm ⟨rev, a, b⟩ := by
  ext v
  change (triadEquiv.symm (uttActPair rev a b (triadEquiv v))).val =
    (MorpheusPC2.TriadicWreath.triadEquiv.symm
      (MorpheusPC2.TriadicWreath.uttActPair ⟨rev, a, b⟩
        (MorpheusPC2.TriadicWreath.triadEquiv v))).val
  rw [← triadEquiv_eq]
  rcases h : triadEquiv v with ⟨m, r⟩
  cases rev <;> cases m <;> rfl

private lemma permI0_eq : permI0 = MorpheusPC2.TriadicWreath.permI0 := by
  ext v
  change (triadEquiv.symm (!(triadEquiv v).1, 5 - (triadEquiv v).2)).val =
    (MorpheusPC2.TriadicWreath.triadEquiv.symm
      (!(MorpheusPC2.TriadicWreath.triadEquiv v).1,
        5 - (MorpheusPC2.TriadicWreath.triadEquiv v).2)).val
  rw [← triadEquiv_eq]

private lemma permImaj_eq : permImaj = MorpheusPC2.TriadicWreath.permImaj := by
  ext v
  change (triadEquiv.symm (if !(triadEquiv v).1 then (false, -(triadEquiv v).2)
      else (true, (triadEquiv v).2))).val =
    (MorpheusPC2.TriadicWreath.triadEquiv.symm
      (MorpheusPC2.TriadicWreath.invImajPair (MorpheusPC2.TriadicWreath.triadEquiv v))).val
  rw [← triadEquiv_eq]
  rcases h : triadEquiv v with ⟨m, r⟩
  cases m <;> rfl

private lemma subTPLR_eq_map :
    subTPLR = MorpheusPC2.TriadicWreath.subTPLR.map MorpheusPC2.TriadicWreath.uttToPerm := by
  rw [subTPLR, MorpheusPC2.TriadicWreath.subTPLR, MonoidHom.map_closure]
  congr 1
  ext x
  simp [permT1, permP, permL, permR, uttPerm_eq, MorpheusPC2.TriadicWreath.genT1,
    MorpheusPC2.TriadicWreath.genP, MorpheusPC2.TriadicWreath.genL, MorpheusPC2.TriadicWreath.genR]

private lemma uttSubgroup_eq_range :
    uttSubgroup = MorpheusPC2.TriadicWreath.uttToPerm.range := by
  apply le_antisymm
  · rw [uttSubgroup, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨MorpheusPC2.TriadicWreath.genT1, (uttPerm_eq _ _ _).symm⟩
    · exact ⟨MorpheusPC2.TriadicWreath.genP, (uttPerm_eq _ _ _).symm⟩
    · exact ⟨MorpheusPC2.TriadicWreath.genL, (uttPerm_eq _ _ _).symm⟩
    · exact ⟨MorpheusPC2.TriadicWreath.genR, (uttPerm_eq _ _ _).symm⟩
    · exact ⟨MorpheusPC2.TriadicWreath.genQ, (uttPerm_eq _ _ _).symm⟩
  · rintro _ ⟨g, rfl⟩
    have hsub : subTPLR ≤ uttSubgroup :=
      Subgroup.closure_mono (by intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)
    have hQ : permQ ∈ uttSubgroup := Subgroup.subset_closure (by simp)
    have hpar : ∀ y : Multiplicative (ZMod 2),
        y = 1 ∨ y = Multiplicative.ofAdd (1 : ZMod 2) := by decide
    rcases hpar (MorpheusPC2.TriadicWreath.parityHom g) with hp | hp
    · have hg : g ∈ MorpheusPC2.TriadicWreath.subTPLR := by
        rw [MorpheusPC2.TriadicWreath.T_PLR_eq_ker_parityHom, MonoidHom.mem_ker]; exact hp
      apply hsub
      rw [subTPLR_eq_map]
      exact ⟨g, hg, rfl⟩
    · have hQg : MorpheusPC2.TriadicWreath.genQ⁻¹ * g ∈ MorpheusPC2.TriadicWreath.subTPLR := by
        rw [MorpheusPC2.TriadicWreath.T_PLR_eq_ker_parityHom, MonoidHom.mem_ker,
          map_mul, map_inv, hp]
        decide
      have hmem : MorpheusPC2.TriadicWreath.uttToPerm (MorpheusPC2.TriadicWreath.genQ⁻¹ * g) ∈
          uttSubgroup := by
        apply hsub
        rw [subTPLR_eq_map]
        exact ⟨_, hQg, rfl⟩
      have hprod := uttSubgroup.mul_mem hQ hmem
      have hQeq : permQ = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genQ :=
        uttPerm_eq true 1 0
      rw [hQeq, ← map_mul, mul_inv_cancel_left] at hprod
      exact hprod

private lemma subTI_eq : subTI = MorpheusPC2.TriadicWreath.subTI := by
  simp [subTI, MorpheusPC2.TriadicWreath.subTI, permT1, uttPerm_eq, permI0_eq,
    MorpheusPC2.TriadicWreath.genT1]

private lemma subPLR_eq : subPLR = MorpheusPC2.TriadicWreath.subPLR := by
  simp [subPLR, MorpheusPC2.TriadicWreath.subPLR, permP, permL, permR, uttPerm_eq,
    MorpheusPC2.TriadicWreath.genP, MorpheusPC2.TriadicWreath.genL, MorpheusPC2.TriadicWreath.genR]

private lemma subTIPLR_eq : subTIPLR = MorpheusPC2.TriadicWreath.subTIPLR := by
  rw [MorpheusPC2.TriadicWreath.subTIPLR, ← subTI_eq, ← subPLR_eq, subTI, subPLR,
    ← Subgroup.closure_union, subTIPLR]
  congr 1
  ext x
  simp
  tauto

private lemma utt_pow_false (u : ZMod 12) :
    ∀ k : ℕ, (⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT) ^ k =
      ⟨false, (k : ZMod 12), u * (k : ZMod 12)⟩
  | 0 => by
      change (⟨false, 0, 0⟩ : MorpheusPC2.TriadicWreath.UTT) = _
      simp
  | k + 1 => by
      rw [pow_succ, utt_pow_false u k]
      change MorpheusPC2.TriadicWreath.uttMul ⟨false, (k : ZMod 12), u * (k : ZMod 12)⟩
        ⟨false, 1, u⟩ = _
      ext
      · rfl
      · simp [MorpheusPC2.TriadicWreath.uttMul]; ring
      · simp [MorpheusPC2.TriadicWreath.uttMul]; ring

private lemma simplyTransSubgroupPerm_eq_map (u b : ZMod 12) (hu : IsUnit u)
    (hcond : (u - 1) * b = 0) :
    simplyTransSubgroupPerm u b =
      (MorpheusPC2.TriadicWreath.simplyTransSubgroup u b hu hcond).map
        MorpheusPC2.TriadicWreath.uttToPerm := by
  have hcl : MorpheusPC2.TriadicWreath.simplyTransSubgroup u b hu hcond =
      Subgroup.closure {(⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT), ⟨true, 0, b⟩} := by
    apply le_antisymm
    · rintro ⟨rev, p, m⟩ hg
      rcases hg with ⟨hr, hm⟩ | ⟨hr, hm⟩
      · simp only [Bool.not_eq_true'] at hr; subst hr
        change m = u * p at hm
        have hmem : (⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT) ^ p.val ∈
            Subgroup.closure {(⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT), ⟨true, 0, b⟩} :=
          Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) p.val
        rw [utt_pow_false u p.val, ZMod.natCast_zmod_val] at hmem
        rw [hm]
        exact hmem
      · subst hr
        change m = b + u * p at hm
        have h1 : (⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT) ^ p.val ∈
            Subgroup.closure {(⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT), ⟨true, 0, b⟩} :=
          Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) p.val
        rw [utt_pow_false u p.val, ZMod.natCast_zmod_val] at h1
        have h2 : (⟨true, 0, b⟩ : MorpheusPC2.TriadicWreath.UTT) ∈
            Subgroup.closure {(⟨false, 1, u⟩ : MorpheusPC2.TriadicWreath.UTT), ⟨true, 0, b⟩} :=
          Subgroup.subset_closure (by simp)
        have hprod := Subgroup.mul_mem _ h2 h1
        have heq : (⟨true, 0, b⟩ : MorpheusPC2.TriadicWreath.UTT) * ⟨false, p, u * p⟩ =
            ⟨true, p, m⟩ := by
          change MorpheusPC2.TriadicWreath.uttMul ⟨true, 0, b⟩ ⟨false, p, u * p⟩ = ⟨true, p, m⟩
          ext
          · rfl
          · simp [MorpheusPC2.TriadicWreath.uttMul]
          · simp [MorpheusPC2.TriadicWreath.uttMul, hm, add_comm]
        rwa [heq] at hprod
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Or.inl ⟨rfl, by simp⟩
      · exact Or.inr ⟨rfl, by simp⟩
  rw [hcl, MonoidHom.map_closure, simplyTransSubgroupPerm]
  congr 1
  ext x
  simp [uttPerm_eq]

private lemma isSimplyTransPerm_iff_comap (H : Subgroup (Equiv.Perm (Fin 24)))
    (hH : H ≤ uttSubgroup) :
    IsSimplyTransPerm H ↔
      MorpheusPC2.TriadicWreath.IsSimplyTransitive (H.comap MorpheusPC2.TriadicWreath.uttToPerm) := by
  have hran : H ≤ MorpheusPC2.TriadicWreath.uttToPerm.range := by rwa [← uttSubgroup_eq_range]
  constructor
  · intro hST u v
    rcases hST u v with ⟨⟨σ, hσ⟩, hσu, huniq⟩
    rcases hran hσ with ⟨g, rfl⟩
    refine ⟨⟨g, hσ⟩, hσu, ?_⟩
    rintro ⟨g', hg'⟩ hg'u
    have hEq := huniq ⟨MorpheusPC2.TriadicWreath.uttToPerm g', hg'⟩ hg'u
    exact Subtype.ext (MorpheusPC2.TriadicWreath.uttToPerm_injective (congrArg Subtype.val hEq))
  · intro hST u v
    rcases hST u v with ⟨⟨g, hg⟩, hgu, huniq⟩
    refine ⟨⟨MorpheusPC2.TriadicWreath.uttToPerm g, hg⟩, hgu, ?_⟩
    rintro ⟨σ, hσ⟩ hσu
    rcases hran hσ with ⟨g', rfl⟩
    have hEq := huniq ⟨g', hσ⟩ hσu
    exact Subtype.ext (congrArg MorpheusPC2.TriadicWreath.uttToPerm (congrArg Subtype.val hEq))

private lemma quatToMat2C_eq :
    quatToMat2C = MorpheusPC2.FrickeVogtQuaternion.quatToMat2C := by
  ext q i j; rfl

private lemma hurwitzMod3Hom_eq :
    hurwitzMod3Hom = MorpheusPC2.HurwitzDic6.hurwitzMod3Hom := by
  ext q i j; rfl

private lemma quatIntToZMod3_eq :
    quatIntToZMod3 = MorpheusPC2.HurwitzDic6.quatIntToZMod3 := by
  ext q <;> rfl

private lemma evalHurwitzQuat_eq :
    ∀ w : List (Fin 4), evalHurwitzQuat w = MorpheusPC2.HurwitzDic6.evalHurwitzQuat w
  | [] => rfl
  | [_] => rfl
  | n :: m :: rest => by
      simp only [evalHurwitzQuat, MorpheusPC2.HurwitzDic6.evalHurwitzQuat]
      rw [evalHurwitzQuat_eq (m :: rest)]
      rfl

private lemma isReducedT4Word_iff :
    ∀ w : List (Fin 4), IsReducedT4Word w ↔ MorpheusPC2.HurwitzDic6.IsReducedT4Word w
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | _ :: m :: rest => and_congr Iff.rfl (isReducedT4Word_iff (m :: rest))

private def dic6FinEquiv : MorpheusPC2.HurwitzDic6.Dic6 ≃ Fin 24 where
  toFun g :=
    if !g.hasY then ⟨g.expX.val, by have := g.expX.val_lt; omega⟩
    else ⟨12 + g.expX.val, by have := g.expX.val_lt; omega⟩
  invFun u :=
    if u.val < 12 then ⟨false, (u.val : ZMod 12)⟩
    else ⟨true, ((u.val - 12 : ℕ) : ZMod 12)⟩
  left_inv g := by revert g; decide
  right_inv u := by revert u; decide

private lemma dic6FinMul_eq (g h : MorpheusPC2.HurwitzDic6.Dic6) :
    dic6FinMul (dic6FinEquiv g) (dic6FinEquiv h) = dic6FinEquiv (g * h) := by
  revert g h; decide

private def dic6ToPerm : MorpheusPC2.HurwitzDic6.Dic6 →* Equiv.Perm (Fin 24) where
  toFun g :=
    { toFun := fun u => dic6FinMul (dic6FinEquiv g) u
      invFun := fun u => dic6FinMul (dic6FinEquiv g⁻¹) u
      left_inv := fun u => by
        obtain ⟨h, rfl⟩ := dic6FinEquiv.surjective u
        dsimp only
        rw [dic6FinMul_eq, dic6FinMul_eq, inv_mul_cancel_left]
      right_inv := fun u => by
        obtain ⟨h, rfl⟩ := dic6FinEquiv.surjective u
        dsimp only
        rw [dic6FinMul_eq, dic6FinMul_eq, mul_inv_cancel_left] }
  map_one' := by
    apply Equiv.ext; intro u
    obtain ⟨h, rfl⟩ := dic6FinEquiv.surjective u
    change dic6FinMul (dic6FinEquiv 1) (dic6FinEquiv h) = dic6FinEquiv h
    rw [dic6FinMul_eq, one_mul]
  map_mul' g1 g2 := by
    apply Equiv.ext; intro u
    obtain ⟨h, rfl⟩ := dic6FinEquiv.surjective u
    change dic6FinMul (dic6FinEquiv (g1 * g2)) (dic6FinEquiv h) =
      dic6FinMul (dic6FinEquiv g1) (dic6FinMul (dic6FinEquiv g2) (dic6FinEquiv h))
    rw [dic6FinMul_eq, dic6FinMul_eq, dic6FinMul_eq, mul_assoc]

private lemma dic6ToPerm_injective : Function.Injective dic6ToPerm := by
  intro g1 g2 h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 24) => σ (dic6FinEquiv 1)) h
  change dic6FinMul (dic6FinEquiv g1) (dic6FinEquiv 1) =
    dic6FinMul (dic6FinEquiv g2) (dic6FinEquiv 1) at h0
  rw [dic6FinMul_eq, dic6FinMul_eq, mul_one, mul_one] at h0
  exact dic6FinEquiv.injective h0

private lemma dic6ToPerm_X : dic6ToPerm MorpheusPC2.HurwitzDic6.dic6X = dic6PermX := by
  ext u; rfl

private lemma dic6ToPerm_Y : dic6ToPerm MorpheusPC2.HurwitzDic6.dic6Y = dic6PermY := by
  ext u; rfl

private lemma dic6Subgroup_eq_range : dic6Subgroup = dic6ToPerm.range := by
  apply le_antisymm
  · rw [dic6Subgroup, Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · exact ⟨MorpheusPC2.HurwitzDic6.dic6X, dic6ToPerm_X⟩
    · exact ⟨MorpheusPC2.HurwitzDic6.dic6Y, dic6ToPerm_Y⟩
  · rintro _ ⟨g, rfl⟩
    have hgen : ∀ x : MorpheusPC2.HurwitzDic6.Dic6,
        x ∈ Subgroup.closure {MorpheusPC2.HurwitzDic6.dic6X, MorpheusPC2.HurwitzDic6.dic6Y} := by
      rintro ⟨hy, k⟩
      have hpow : ∀ n : ℕ, (MorpheusPC2.HurwitzDic6.dic6X : MorpheusPC2.HurwitzDic6.Dic6) ^ n =
          ⟨false, (n : ZMod 12)⟩ := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ, ih]
          ext
          · rfl
          · simp [HMul.hMul, Mul.mul, MorpheusPC2.HurwitzDic6.dic6Mul,
              MorpheusPC2.HurwitzDic6.dic6X]
      have hxMem : MorpheusPC2.HurwitzDic6.dic6X ∈
          Subgroup.closure {MorpheusPC2.HurwitzDic6.dic6X, MorpheusPC2.HurwitzDic6.dic6Y} :=
        Subgroup.subset_closure (by simp)
      have hk : (⟨false, k⟩ : MorpheusPC2.HurwitzDic6.Dic6) ∈
          Subgroup.closure {MorpheusPC2.HurwitzDic6.dic6X, MorpheusPC2.HurwitzDic6.dic6Y} := by
        have hm := Subgroup.pow_mem _ hxMem k.val
        rwa [hpow k.val, ZMod.natCast_zmod_val] at hm
      cases hy
      · exact hk
      · have hyMem : MorpheusPC2.HurwitzDic6.dic6Y ∈
            Subgroup.closure {MorpheusPC2.HurwitzDic6.dic6X, MorpheusPC2.HurwitzDic6.dic6Y} :=
          Subgroup.subset_closure (by simp)
        have hprod := Subgroup.mul_mem _ hk hyMem
        have heq : (⟨false, k⟩ : MorpheusPC2.HurwitzDic6.Dic6) * MorpheusPC2.HurwitzDic6.dic6Y =
            ⟨true, k⟩ := by
          ext <;> simp [HMul.hMul, Mul.mul, MorpheusPC2.HurwitzDic6.dic6Mul,
            MorpheusPC2.HurwitzDic6.dic6Y]
        rwa [heq] at hprod
    have hmap : (Subgroup.closure {MorpheusPC2.HurwitzDic6.dic6X, MorpheusPC2.HurwitzDic6.dic6Y}).map
        dic6ToPerm = dic6Subgroup := by
      rw [MonoidHom.map_closure, dic6Subgroup]
      congr 1; ext σ; simp [dic6ToPerm_X, dic6ToPerm_Y]
    rw [← hmap]
    exact ⟨g, hgen g, rfl⟩

-- ============================================================================
-- Pillar 0: Universal Spectral Similarity & Unimodular SNF Cokernel Framework
-- ============================================================================

theorem cokernel_equiv_pi_zmod_of_unimodular {n : ℕ}
    (L U Uinv V Vinv : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ)
    (hU1 : U * Uinv = 1) (hU2 : Uinv * U = 1)
    (hV1 : V * Vinv = 1) (hV2 : Vinv * V = 1)
    (hSNF : U * L * V = Matrix.diagonal (fun i => (d i : ℤ))) :
    Nonempty (((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) ≃+ ((i : Fin n) → ZMod (d i))) :=
  MorpheusPC2.SpectralSNF.cokernel_equiv_pi_zmod_of_unimodular L U Uinv V Vinv d hU1 hU2 hV1 hV2 hSNF

theorem natCard_cokernel_of_unimodular {n : ℕ}
    (L U Uinv V Vinv : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℕ)
    (hd : ∀ i, d i ≠ 0)
    (hU1 : U * Uinv = 1) (hU2 : Uinv * U = 1)
    (hV1 : V * Vinv = 1) (hV2 : Vinv * V = 1)
    (hSNF : U * L * V = Matrix.diagonal (fun i => (d i : ℤ))) :
    Nat.card ((Fin n → ℤ) ⧸ LinearMap.range L.mulVecLin) = ∏ i : Fin n, d i :=
  MorpheusPC2.SpectralSNF.natCard_cokernel_of_unimodular L U Uinv V Vinv d hd hU1 hU2 hV1 hV2 hSNF

theorem charpoly_eq_of_scaled_similarity {n : ℕ}
    (A B V W : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hAV : A * V = V * B) (hVW : V * W = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hWV : W * V = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    A.charpoly = B.charpoly :=
  MorpheusPC2.SpectralSNF.charpoly_eq_of_scaled_similarity A B V W d hd hAV hVW hWV

theorem ihara_det_eq_of_scaled_similarity {n : ℕ} (q : ℤ)
    (A B V W : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) (hd : d ≠ 0)
    (hAV : A * V = V * B) (hVW : V * W = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hWV : W * V = d • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    (iharaMatrix q A).det = (iharaMatrix q B).det :=
  MorpheusPC2.SpectralSNF.ihara_det_eq_of_scaled_similarity q A B V W d hd hAV hVW hWV

theorem ihara_det_diagonal {n : ℕ} {R : Type*} [CommRing R] (q : R) (lam : Fin n → R) :
    (iharaMatrix q (Matrix.diagonal lam)).det =
      ∏ i : Fin n, (1 - Polynomial.C (lam i) * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2) :=
  MorpheusPC2.SpectralSNF.ihara_det_diagonal q lam

-- ============================================================================
-- Pillar 1: Triadic Wreath Product UTT, Non-Fusion & 24-Subgroup Census
-- ============================================================================

theorem card_uttSubgroup : Nat.card uttSubgroup = 288 := by
  rw [uttSubgroup_eq_range]
  have e := MulEquiv.ofBijective MorpheusPC2.TriadicWreath.uttToPerm.rangeRestrict
    ⟨fun a b h => MorpheusPC2.TriadicWreath.uttToPerm_injective (congrArg Subtype.val h),
     MorpheusPC2.TriadicWreath.uttToPerm.rangeRestrict_surjective⟩
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  exact MorpheusPC2.TriadicWreath.card_UTT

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
  have hsub : subTPLR ≤ uttSubgroup :=
    Subgroup.closure_mono (by intro x hx; rcases hx with rfl | rfl | rfl | rfl <;> simp)
  have hQeq : permQ = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genQ :=
    uttPerm_eq true 1 0
  let eUTT : MorpheusPC2.TriadicWreath.UTT ≃* uttSubgroup :=
    (MulEquiv.ofBijective MorpheusPC2.TriadicWreath.uttToPerm.rangeRestrict
      ⟨fun a b h => MorpheusPC2.TriadicWreath.uttToPerm_injective (congrArg Subtype.val h),
       MorpheusPC2.TriadicWreath.uttToPerm.rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr uttSubgroup_eq_range.symm)
  let ε : uttSubgroup →* Multiplicative (ZMod 2) :=
    MorpheusPC2.TriadicWreath.parityHom.comp eUTT.symm.toMonoidHom
  have heUTT_val : ∀ u : MorpheusPC2.TriadicWreath.UTT,
      (eUTT u).1 = MorpheusPC2.TriadicWreath.uttToPerm u := fun _ => rfl
  refine ⟨⟨ε, MorpheusPC2.TriadicWreath.parityHom_surjective.comp eUTT.symm.surjective, ?_, hsub, ?_⟩,
    ?_, Subgroup.subset_closure (by simp), ?_, ?_⟩
  · intro g
    have hgu : MorpheusPC2.TriadicWreath.uttToPerm (eUTT.symm g) = g.1 := by
      rw [← heUTT_val (eUTT.symm g), eUTT.apply_symm_apply]
    change MorpheusPC2.TriadicWreath.parityHom (eUTT.symm g) = uttParityVal g.1
    rw [← hgu]
    exact (MorpheusPC2.TriadicWreath.uttParityVal_uttToPerm (eUTT.symm g)).symm
  · ext g
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    have hgu : MorpheusPC2.TriadicWreath.uttToPerm (eUTT.symm g) = g.1 := by
      rw [← heUTT_val (eUTT.symm g), eUTT.apply_symm_apply]
    rw [← hgu, subTPLR_eq_map]
    change (MorpheusPC2.TriadicWreath.uttToPerm (eUTT.symm g) ∈
      MorpheusPC2.TriadicWreath.subTPLR.map MorpheusPC2.TriadicWreath.uttToPerm) ↔
      MorpheusPC2.TriadicWreath.parityHom (eUTT.symm g) = 1
    constructor
    · rintro ⟨u, hu, heq⟩
      have := MorpheusPC2.TriadicWreath.uttToPerm_injective heq
      subst this
      rw [MorpheusPC2.TriadicWreath.T_PLR_eq_ker_parityHom, SetLike.mem_coe, MonoidHom.mem_ker] at hu
      exact hu
    · intro hker
      refine ⟨eUTT.symm g, ?_, rfl⟩
      rw [MorpheusPC2.TriadicWreath.T_PLR_eq_ker_parityHom, SetLike.mem_coe, MonoidHom.mem_ker]
      exact hker
  · rw [subTPLR_eq_map]
    have e := Subgroup.equivMapOfInjective MorpheusPC2.TriadicWreath.subTPLR
      MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.uttToPerm_injective
    rw [← Nat.card_congr e.toEquiv]
    exact MorpheusPC2.TriadicWreath.card_subTPLR
  · rw [subTPLR_eq_map, hQeq]
    rintro ⟨g, hg, heq⟩
    have := MorpheusPC2.TriadicWreath.uttToPerm_injective heq
    subst this
    exact MorpheusPC2.TriadicWreath.genQ_not_mem_subTPLR hg
  · rw [hQeq, orderOf_injective MorpheusPC2.TriadicWreath.uttToPerm
      MorpheusPC2.TriadicWreath.uttToPerm_injective MorpheusPC2.TriadicWreath.genQ]
    exact MorpheusPC2.TriadicWreath.orderOf_genQ

theorem permI0_normalizes_and_not_mem_utt :
    permI0 ∉ uttSubgroup ∧
    permI0⁻¹ = permI0 ∧
    ∀ g ∈ uttSubgroup, permI0 * g * permI0⁻¹ ∈ uttSubgroup := by
  rw [uttSubgroup_eq_range, permI0_eq]
  refine ⟨MorpheusPC2.TriadicWreath.permI0_not_mem_uttRange,
          MorpheusPC2.TriadicWreath.permI0_inv, ?_⟩
  intro g hg
  exact (Subgroup.mem_normalizer_iff.mp
    MorpheusPC2.TriadicWreath.permI0_mem_normalizer_uttRange g).mp hg

theorem permImaj_not_normalizing_utt :
    ∃ g ∈ uttSubgroup, permImaj * g * permImaj⁻¹ ∉ uttSubgroup := by
  rw [uttSubgroup_eq_range, permImaj_eq]
  by_contra h
  push Not at h
  apply MorpheusPC2.TriadicWreath.permImaj_not_mem_normalizer_uttRange
  rw [Subgroup.mem_normalizer_iff]
  have hinv : MorpheusPC2.TriadicWreath.permImaj⁻¹ = MorpheusPC2.TriadicWreath.permImaj := by
    ext v
    simp [MorpheusPC2.TriadicWreath.permImaj, MorpheusPC2.TriadicWreath.invImajEquiv,
      Equiv.Perm.inv_def]
  intro g
  constructor
  · exact h g
  · intro hg
    have h2 := h (MorpheusPC2.TriadicWreath.permImaj * g * MorpheusPC2.TriadicWreath.permImaj⁻¹) hg
    have hsq : MorpheusPC2.TriadicWreath.permImaj * MorpheusPC2.TriadicWreath.permImaj = 1 :=
      calc MorpheusPC2.TriadicWreath.permImaj * MorpheusPC2.TriadicWreath.permImaj
          = MorpheusPC2.TriadicWreath.permImaj⁻¹ * MorpheusPC2.TriadicWreath.permImaj := by
            rw [hinv]
        _ = 1 := inv_mul_cancel _
    have heq : MorpheusPC2.TriadicWreath.permImaj *
        (MorpheusPC2.TriadicWreath.permImaj * g * MorpheusPC2.TriadicWreath.permImaj⁻¹) *
        MorpheusPC2.TriadicWreath.permImaj⁻¹ = g := by
      calc MorpheusPC2.TriadicWreath.permImaj *
            (MorpheusPC2.TriadicWreath.permImaj * g * MorpheusPC2.TriadicWreath.permImaj⁻¹) *
            MorpheusPC2.TriadicWreath.permImaj⁻¹
          = (MorpheusPC2.TriadicWreath.permImaj * MorpheusPC2.TriadicWreath.permImaj) * g *
            (MorpheusPC2.TriadicWreath.permImaj⁻¹ * MorpheusPC2.TriadicWreath.permImaj⁻¹) := by
            group
        _ = 1 * g * 1 := by rw [hinv, hsq]
        _ = g := by simp
    rwa [heq] at h2

theorem cfs_commute_and_exponent_twelve :
    (∀ x ∈ subTI, ∀ y ∈ subPLR, Commute x y) ∧
    (∀ g ∈ subTIPLR, g ^ 12 = 1) := by
  rw [subTI_eq, subPLR_eq, subTIPLR_eq]
  exact ⟨MorpheusPC2.TriadicWreath.cfs_commute, MorpheusPC2.TriadicWreath.subTIPLR_pow_twelve⟩

theorem not_mulEquiv_utt_subTIPLR : IsEmpty (uttSubgroup ≃* subTIPLR) := by
  rw [uttSubgroup_eq_range, subTIPLR_eq]
  refine ⟨fun e => ?_⟩
  have e1 := MulEquiv.ofBijective MorpheusPC2.TriadicWreath.uttToPerm.rangeRestrict
    ⟨fun a b h => MorpheusPC2.TriadicWreath.uttToPerm_injective (congrArg Subtype.val h),
     MorpheusPC2.TriadicWreath.uttToPerm.rangeRestrict_surjective⟩
  exact MorpheusPC2.TriadicWreath.not_mulEquiv_UTT_subTIPLR.false (e1.trans e)

theorem utt_simplyTrans_classification_and_count :
    Fintype.card {p : ZMod 12 × ZMod 12 // IsUnit p.1 ∧ (p.1 - 1) * p.2 = 0} = 24 ∧
    (∀ (u b : ZMod 12), IsUnit u → (u - 1) * b = 0 →
      simplyTransSubgroupPerm u b ≤ uttSubgroup ∧ IsSimplyTransPerm (simplyTransSubgroupPerm u b)) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 24)), H ≤ uttSubgroup → IsSimplyTransPerm H →
      ∃! p : {p : ZMod 12 × ZMod 12 // IsUnit p.1 ∧ (p.1 - 1) * p.2 = 0},
        H = simplyTransSubgroupPerm p.1.1 p.1.2) := by
  refine ⟨MorpheusPC2.TriadicWreath.card_simplyTrans_params, ?_, ?_⟩
  · intro u b hu hcond
    have hmap := simplyTransSubgroupPerm_eq_map u b hu hcond
    have hle : simplyTransSubgroupPerm u b ≤ uttSubgroup := by
      rw [hmap, uttSubgroup_eq_range]
      rintro _ ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    refine ⟨hle, ?_⟩
    rw [isSimplyTransPerm_iff_comap _ hle, hmap,
      Subgroup.comap_map_eq_self_of_injective MorpheusPC2.TriadicWreath.uttToPerm_injective]
    exact MorpheusPC2.TriadicWreath.simplyTransSubgroup_isSimplyTransitive u b hu hcond
  · intro H hH hST
    have hST' : MorpheusPC2.TriadicWreath.IsSimplyTransitive
        (H.comap MorpheusPC2.TriadicWreath.uttToPerm) :=
      (isSimplyTransPerm_iff_comap H hH).mp hST
    rcases MorpheusPC2.TriadicWreath.existsUnique_simplyTransSubgroup
      (H.comap MorpheusPC2.TriadicWreath.uttToPerm) hST' with ⟨⟨⟨u, b⟩, hu, hcond⟩, hEq, hUniq⟩
    have hmap_self : (H.comap MorpheusPC2.TriadicWreath.uttToPerm).map
        MorpheusPC2.TriadicWreath.uttToPerm = H := by
      rw [Subgroup.map_comap_eq, uttSubgroup_eq_range] at *
      exact inf_eq_right.mpr hH
    refine ⟨⟨(u, b), hu, hcond⟩, ?_, ?_⟩
    · dsimp only
      rw [simplyTransSubgroupPerm_eq_map u b hu hcond, ← hEq, hmap_self]
    · rintro ⟨⟨u', b'⟩, hu', hcond'⟩ hHeq
      have hcom : H.comap MorpheusPC2.TriadicWreath.uttToPerm =
          MorpheusPC2.TriadicWreath.simplyTransSubgroup u' b' hu' hcond' := by
        rw [hHeq, simplyTransSubgroupPerm_eq_map u' b' hu' hcond',
          Subgroup.comap_map_eq_self_of_injective MorpheusPC2.TriadicWreath.uttToPerm_injective]
      exact hUniq ⟨(u', b'), hu', hcond'⟩ hcom

theorem nauru_generators_decomp_and_M5 :
    permS_nauru = permT6 * permP ∧
    permG_nauru = permT3 * (permL * permR) ^ 2 ∧
    permS_nauru ∈ subTPLR ∧
    permG_nauru ∈ subTPLR ∧
    permS_nauru ∈ simplyTransSubgroupPerm 5 0 ∧
    permG_nauru ∈ simplyTransSubgroupPerm 5 0 := by
  rcases MorpheusPC2.TriadicWreath.nauru_generators_decomp_and_M5 with
    ⟨hS, hG, hSM, hGM, hST, hGT⟩
  have h1 : permS_nauru = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genS_nauru :=
    uttPerm_eq true 6 6
  have h2 : permG_nauru = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genG_nauru :=
    uttPerm_eq false 1 5
  have hT6 : permT6 = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genT6 :=
    uttPerm_eq false 6 6
  have hT3 : permT3 = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genT3 :=
    uttPerm_eq false 3 3
  have hP : permP = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genP :=
    uttPerm_eq true 0 0
  have hL : permL = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genL :=
    uttPerm_eq true 4 8
  have hR : permR = MorpheusPC2.TriadicWreath.uttToPerm MorpheusPC2.TriadicWreath.genR :=
    uttPerm_eq true 9 3
  have hM5 : simplyTransSubgroupPerm 5 0 =
      (MorpheusPC2.TriadicWreath.simplyTransSubgroup 5 0
        (IsUnit.of_mul_eq_one 5 (by decide)) (by decide)).map MorpheusPC2.TriadicWreath.uttToPerm :=
    simplyTransSubgroupPerm_eq_map 5 0 (IsUnit.of_mul_eq_one 5 (by decide)) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, hT6, hP, ← map_mul, hS]
  · rw [h2, hT3, hL, hR, ← map_mul, ← map_pow, ← map_mul, hG]
    congr 1
  · rw [subTPLR_eq_map, h1]; exact ⟨_, hST, rfl⟩
  · rw [subTPLR_eq_map, h2]; exact ⟨_, hGT, rfl⟩
  · rw [hM5, h1]; exact ⟨_, hSM, rfl⟩
  · rw [hM5, h2]; exact ⟨_, hGM, rfl⟩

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
     nauruGraph.Adj ⟨12, by decide⟩ ⟨0, by decide⟩) :=
  MorpheusPC2.NauruSpectral.nauruGraph_combinatorial_invariants

theorem nauruGraph_charpoly :
    (nauruGraph.adjMatrix ℤ).charpoly =
      (X - C 3) * (X + C 3) * (X - C 2) ^ 6 * (X + C 2) ^ 6 *
      (X - C 1) ^ 3 * (X + C 1) ^ 3 * X ^ 4 :=
  MorpheusPC2.NauruSpectral.nauruGraph_charpoly

theorem nauruGraph_ihara_weil_splitting :
    (1 - X ^ 2) ^ 12 * (iharaMatrix (2 : ℤ) (nauruGraph.adjMatrix ℤ)).det =
      (1 - X ^ 2) ^ 13 * (1 - C 4 * X ^ 2) * (1 + C 2 * X ^ 2) ^ 4 *
      (1 - X + C 2 * X ^ 2) ^ 3 * (1 + X + C 2 * X ^ 2) ^ 3 *
      (1 - C 2 * X + C 2 * X ^ 2) ^ 6 * (1 + C 2 * X + C 2 * X ^ 2) ^ 6 :=
  MorpheusPC2.NauruSpectral.nauruGraph_ihara_weil_splitting

theorem f2_elliptic_five_isogeny_classes :
    (∀ k : Fin 5, (f2EllipticCurve k).IsElliptic) ∧
    (∀ k : Fin 5, Nat.card (f2EllipticCurve k).toAffine.Point = k.val + 1) ∧
    (∀ W : WeierstrassCurve (ZMod 2), W.IsElliptic →
      ∃ (k : Fin 5) (C : WeierstrassCurve.VariableChange (ZMod 2)),
        C • W = f2EllipticCurve k) ∧
    (∀ (j k : Fin 5) (C : WeierstrassCurve.VariableChange (ZMod 2)),
      C • f2EllipticCurve j = f2EllipticCurve k → j = k) ∧
    (∀ W : WeierstrassCurve (ZMod 2), W.IsElliptic →
      1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 5) :=
  MorpheusPC2.NauruSpectral.f2_elliptic_five_isogeny_classes

theorem nauru_three_free_involutions :
    ∀ c ∈ ([2, 6, 10] : List ℕ),
      (∀ v : Fin 24, nauruInvG c (nauruInvG c v) = v) ∧
      (∀ v : Fin 24, nauruInvG c v ≠ v) ∧
      (∀ v : Fin 24, nauruColor (nauruInvG c v) ≠ nauruColor v) ∧
      (∀ u v : Fin 24, nauruGraph.Adj u v ↔ nauruGraph.Adj (nauruInvG c u) (nauruInvG c v)) :=
  MorpheusPC2.NauruSpectral.nauru_three_free_involutions

theorem nauru_real_ramanujan_gap_and_corridor :
    (2 : ℝ) < Real.sqrt 5 ∧
    Real.sqrt 5 < 2 * Real.sqrt 2 ∧
    (1 : ℝ) / (3 - Real.sqrt 5) = (3 + Real.sqrt 5) / 4 ∧
    (1309 / 1000 : ℝ) < (3 + Real.sqrt 5) / 4 ∧
    (2 * 2 ^ 18 + 26 - 44 * 2 ^ 9 = 501786 ∧
     2 * 2 ^ 18 + 26 + 44 * 2 ^ 9 = 546842 ∧
     18 * 28560 + 144 = 514224 ∧
     501786 ≤ 514224 ∧ 514224 ≤ 546842 ∧ 546842 < 18 * 31824 + 144) :=
  MorpheusPC2.NauruSpectral.nauru_real_ramanujan_gap_and_corridor

theorem nauru_raynaud_cokernel_iso_and_card :
    Nonempty (((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) ≃+
      (ZMod 5 × ZMod 5 × ZMod 5 × ZMod 30 × ZMod 120 × ZMod 360)) ∧
    Nat.card ((Fin 23 → ℤ) ⧸ LinearMap.range nauruReducedLaplacian.mulVecLin) = 162000000 ∧
    (162000000 = 2 ^ 7 * 3 ^ 4 * 5 ^ 6) :=
  MorpheusPC2.NauruSpectral.nauru_raynaud_cokernel_iso_and_card

theorem nauru_divisorial_gonality_le_six :
    IsEffectiveDivisor nauruHexDivisorFn ∧
    divisorDeg nauruHexDivisorFn = 6 ∧
    HasPositiveDivisorRank nauruGraph nauruHexDivisorFn ∧
    HasDivisorialGonalityAtMost nauruGraph 6 :=
  MorpheusPC2.NauruSpectral.nauru_divisorial_gonality_le_six

theorem eisenstein_nauru_iso_and_F31 :
    Nonempty (eisensteinHoneycombGraph ≃g nauruGraph) ∧
    eisNorm 2 (-2) = 12 ∧ eisNorm 2 2 = 4 ∧ eisNorm 2 2 ≠ 12 :=
  ⟨⟨MorpheusPC2.NauruSpectral.eisensteinNauruIso⟩,
   MorpheusPC2.NauruSpectral.eisenstein_ideal_norm_and_F31⟩

-- ============================================================================
-- Pillar 3: Lamé Amalgam, Fricke–Vogt Law, Rational Classification & SU(2) Wilson
-- ============================================================================

theorem split_involution_obstruction_padicVal (p q : ℤ) (hp : p % 2 = 1) (hq : q % 2 = 1) :
    (8 : ℤ) ∣ (q ^ 2 - p ^ 2) ∧ padicValInt 2 (q ^ 2 - p ^ 2) ≠ 1 :=
  MorpheusPC2.FrickeVogtQuaternion.split_involution_obstruction_padicVal p q hp hq

theorem lame_family_universal_identities {R : Type*} [CommRing R] (p u : R) :
    (lameMatA R) ^ 3 = 1 ∧
    lameMatT p u * lameMatB p = -(lameMatB p * lameMatT p u) ∧
    (lameMatB p).det = -(p ^ 2 + p + 1) ∧
    (lameMatT p u).det = (p + 1) + 2 * p * u - u ^ 2 ∧
    (lameMatT 1 u * lameMatA R).trace = 3 * (u + 1) ∧
    (lameMatT 1 u * lameMatA R).det = 2 + 2 * u - u ^ 2 :=
  MorpheusPC2.FrickeVogtQuaternion.lame_family_universal_identities p u

theorem qNrd_mul {R : Type*} [CommRing R] {a b : R} (x y : ℍ[R, a, b]) :
    qNrd (x * y) = qNrd x * qNrd y :=
  MorpheusPC2.FrickeVogtQuaternion.qNrd_mul x y

theorem fricke_vogt_traceless_anticomm {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {Db : K} (hDb : Db ≠ 0) (α β γ : K) :
    (⟨0, α, β, γ⟩ : ℍ[K, -3, Db]) * fvJ Db = -(fvJ Db * (⟨0, α, β, γ⟩ : ℍ[K, -3, Db])) ↔ β = 0 :=
  MorpheusPC2.FrickeVogtQuaternion.fricke_vogt_traceless_anticomm h2 hDb α β γ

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
    qTau (ta ^ 6) = (x ^ 3 - 6 * x ^ 2 + 9 * x - 2) ^ 2 :=
  MorpheusPC2.FrickeVogtQuaternion.fricke_vogt_universal_law h2 h3 Db α γ hα hden

theorem definite_window_of_fricke_vogt (Db α γ : ℝ) (hDb : Db < 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    let x := qTau (fvT Db α γ * fvA Db)
    0 < x ∧ x < 3 :=
  MorpheusPC2.FrickeVogtQuaternion.definite_window_of_fricke_vogt Db α γ hDb hα hγ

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
      (x = 1 / 2 ∨ x = 3 / 2 ∨ x = 5 / 2)) :=
  MorpheusPC2.FrickeVogtQuaternion.rational_arithmetic_classification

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
    ((38 * 38 - 38 + 2 : ℤ) % 64 = 0 ∧ (38 : ℤ) % 2 = 0) :=
  MorpheusPC2.FrickeVogtQuaternion.b3_and_b5_rational_arithmetic_witnesses

theorem quatToMat2C_mem_specialUnitaryGroup (q : Quaternion ℝ) (hq : q ≠ 0) :
    ((Real.sqrt (Quaternion.normSq q) : ℂ)⁻¹) • quatToMat2C q ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [quatToMat2C_eq]
  exact MorpheusPC2.FrickeVogtQuaternion.quatToMat2C_mem_specialUnitaryGroup q hq

theorem su2_wilson_action_bounds (q : Quaternion ℝ) (hq : q ≠ 0) :
    0 ≤ tauReal q ∧ tauReal q ≤ 4 ∧
    0 ≤ wilsonAction q ∧ wilsonAction q ≤ 1 ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (121 / 64) = 5 / 16) ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (81 / 64) = 7 / 16) ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (169 / 256) = 19 / 32) ∧
    (1 - (1 / 2 : ℝ) * Real.sqrt (100 / 81) = 4 / 9) ∧
    ((49 / 4 : ℝ) > 4 ∧ (1156 / 81 : ℝ) > 4 ∧ (7225 / 256 : ℝ) > 4 ∧ (4225 / 64 : ℝ) > 4) :=
  MorpheusPC2.FrickeVogtQuaternion.su2_wilson_action_bounds q hq

-- ============================================================================
-- Pillar 4: Universal Twin Duality, All-Primes |SL₂(F)|, B₅ Ideal & G₁₂ Spectrum
-- ============================================================================

theorem universal_twin_duality {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (Db α γ : K) (hDb : Db ≠ 0) (hden : α ^ 2 - Db * γ ^ 2 ≠ 0) :
    qTau ((fvJ Db * fvT Db α γ) * fvA Db) + qTau (fvT Db α γ * fvA Db) = 3 :=
  MorpheusPC2.CongruenceTwinDuality.universal_twin_duality h2 h3 Db α γ hDb hden

theorem card_SL2_fin_field (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) F) =
      Fintype.card F * (Fintype.card F ^ 2 - 1) :=
  MorpheusPC2.CongruenceTwinDuality.card_SL2_fin_field F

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
          Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤ :=
  MorpheusPC2.CongruenceTwinDuality.sl2_zmod_prime_bounds_and_mod3_surjection p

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
    (12 * 3 = 36 ∧ 36 * 4 = 144 ∧ 3 * 3 = 9 ∧ 9 * 4 = 36 ∧ 150 / 2 / 25 = 3) :=
  MorpheusPC2.CongruenceTwinDuality.b5_ramified_ideal_and_congruence_indices

theorem nauru_bipartite_double_of_G12 :
    truncTetGraph.IsRegularOfDegree 3 ∧
    (∀ v : Fin 24, nauruToG12 (nauruInvG 2 v) = nauruToG12 v) ∧
    (∀ u v : Fin 24, nauruGraph.Adj u v → truncTetGraph.Adj (nauruToG12 u) (nauruToG12 v)) ∧
    (∀ x y : Fin 12, truncTetGraph.Adj x y ↔
      ∃ u v : Fin 24, nauruToG12 u = x ∧ nauruToG12 v = y ∧ nauruGraph.Adj u v) :=
  MorpheusPC2.CongruenceTwinDuality.nauru_bipartite_double_of_G12

theorem truncTetGraph_charpoly_and_minpoly :
    (truncTetGraph.adjMatrix ℤ).charpoly =
      (X - C 3) * (X - C 2) ^ 3 * X ^ 2 * (X + C 1) ^ 3 * (X + C 2) ^ 3 ∧
    let A := truncTetGraph.adjMatrix ℤ
    A * (A - (3 : ℤ) • 1) * (A + 1) * (A * A - (4 : ℤ) • 1) = 0 :=
  MorpheusPC2.CongruenceTwinDuality.truncTetGraph_charpoly_and_minpoly

-- ============================================================================
-- Pillar 5: Dic₆ Companion Z, 3-Adic Bass–Ihara, K(Z), Hurwitz B₂ & T₄ Freeness
-- ============================================================================

theorem dic6_perm_presentation_and_unique_involution :
    Nat.card dic6Subgroup = 24 ∧
    dic6PermX ^ 12 = 1 ∧
    dic6PermY ^ 2 = dic6PermX ^ 6 ∧
    dic6PermY * dic6PermX * dic6PermY⁻¹ = dic6PermX⁻¹ ∧
    (∀ g : dic6Subgroup, (g.1 ≠ 1 ∧ g.1 * g.1 = 1) ↔ g.1 = dic6PermX ^ 6) := by
  rcases MorpheusPC2.HurwitzDic6.dic6_group_presentation_and_unique_involution with
    ⟨hcard, hx12, hy2, hconj, huniq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [dic6Subgroup_eq_range]
    have e := MulEquiv.ofBijective dic6ToPerm.rangeRestrict
      ⟨fun a b h => dic6ToPerm_injective (congrArg Subtype.val h),
       dic6ToPerm.rangeRestrict_surjective⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    exact hcard
  · rw [← dic6ToPerm_X, ← map_pow, hx12, map_one]
  · rw [← dic6ToPerm_X, ← dic6ToPerm_Y, ← map_pow, ← map_pow, hy2]
  · rw [← dic6ToPerm_X, ← dic6ToPerm_Y, ← map_inv, ← map_inv, ← map_mul, ← map_mul, hconj]
  · rintro ⟨σ, hσ⟩
    rw [dic6Subgroup_eq_range] at hσ
    rcases hσ with ⟨g, rfl⟩
    rw [← dic6ToPerm_X, ← map_pow]
    have h1 : dic6ToPerm g ≠ 1 ↔ g ≠ 1 := by
      rw [← map_one dic6ToPerm]; exact dic6ToPerm_injective.ne_iff
    have h2 : dic6ToPerm g * dic6ToPerm g = 1 ↔ g * g = 1 := by
      rw [← map_mul, ← map_one dic6ToPerm]; exact dic6ToPerm_injective.eq_iff
    have h3 : dic6ToPerm g = dic6ToPerm (MorpheusPC2.HurwitzDic6.dic6X ^ 6) ↔
        g = MorpheusPC2.HurwitzDic6.dic6X ^ 6 := dic6ToPerm_injective.eq_iff
    rw [h1, h2, h3]
    exact huniq g

theorem dic6Graph_regular_bipartite_K44 :
    dic6Graph.IsRegularOfDegree 4 ∧
    (∀ u v : Fin 24, dic6Graph.Adj u v → dic6Color u ≠ dic6Color v) ∧
    (∀ q1 q2 : Fin 8,
      (((q1.val % 4) + (q1.val / 4)) % 2 ≠ ((q2.val % 4) + (q2.val / 4)) % 2) ↔
      ∃ u v : Fin 24, dic6QuotK44 u = q1 ∧ dic6QuotK44 v = q2 ∧ dic6Graph.Adj u v) :=
  MorpheusPC2.HurwitzDic6.dic6Graph_regular_bipartite_K44

theorem dic6Graph_charpoly :
    (dic6Graph.adjMatrix ℤ).charpoly =
      (X - C 4) * (X + C 4) * (X - C 3) ^ 2 * (X + C 3) ^ 2 *
      (X ^ 2 - C 3) ^ 4 * (X - C 1) ^ 2 * (X + C 1) ^ 2 * X ^ 6 :=
  MorpheusPC2.HurwitzDic6.dic6Graph_charpoly

theorem dic6Graph_ihara_3adic :
    (1 - X ^ 2) ^ 24 * (iharaMatrix (3 : ℤ) (dic6Graph.adjMatrix ℤ)).det =
      (1 - X ^ 2) ^ 25 * (1 - C 9 * X ^ 2) * (1 + C 3 * X ^ 2) ^ 6 *
      (1 - X + C 3 * X ^ 2) ^ 2 * (1 + X + C 3 * X ^ 2) ^ 2 *
      (1 - C 3 * X + C 3 * X ^ 2) ^ 2 * (1 + C 3 * X + C 3 * X ^ 2) ^ 2 *
      (1 + C 3 * X ^ 2 + C 9 * X ^ 4) ^ 4 :=
  MorpheusPC2.HurwitzDic6.dic6Graph_ihara_3adic

theorem dic6_ramanujan_and_canonical_schottky_obstruction :
    (3 : ℝ) < 2 * Real.sqrt 3 ∧
    let gX : Matrix (Fin 2) (Fin 2) ℤ := !![3, 0; 0, 1]
    let gY : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 2]
    let gYi : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]
    let w4 := gY * gX * gYi * gX
    w4.trace = 34 ∧ w4.det = 81 ∧ (w4.trace : ℚ) ^ 2 / (w4.det : ℚ) = 1156 / 81 ∧
    (1156 / 81 : ℚ) > 4 :=
  MorpheusPC2.HurwitzDic6.dic6_ramanujan_and_canonical_schottky_obstruction

theorem dic6_raynaud_cokernel_iso_and_card :
    Nonempty (((Fin 23 → ℤ) ⧸ LinearMap.range dic6ReducedLaplacian.mulVecLin) ≃+
      (ZMod 4 × ZMod 52 × ZMod 52 × ZMod 1820 × ZMod 21840)) ∧
    Nat.card ((Fin 23 → ℤ) ⧸ LinearMap.range dic6ReducedLaplacian.mulVecLin) = 429923020800 ∧
    (429923020800 = 2 ^ 12 * 3 * 5 ^ 2 * 7 ^ 2 * 13 ^ 4) :=
  MorpheusPC2.HurwitzDic6.dic6_raynaud_cokernel_iso_and_card

theorem dic6_gonality_witness_and_six_ring :
    IsEffectiveDivisor dic6GonDivisorFn ∧
    divisorDeg dic6GonDivisorFn = 8 ∧
    HasPositiveDivisorRank dic6Graph dic6GonDivisorFn ∧
    HasDivisorialGonalityAtMost dic6Graph 8 ∧
    (∀ u v : Fin 24, dic6Graph.Adj u v →
      let ru := dic6RingProj u
      let rv := dic6RingProj v
      ru = rv ∨ (ru + 1) % 6 = rv ∨ (rv + 1) % 6 = ru) :=
  MorpheusPC2.HurwitzDic6.dic6_gonality_witness_and_six_ring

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
    Quaternion.normSq hbTxPert = 3 ∧ 2 * hbTxPert.re = 2 ∧ hbTxPert * hbB ≠ -(hbB * hbTxPert) :=
  MorpheusPC2.HurwitzDic6.hurwitz_amalgam_corrected_w4_and_F33

theorem hurwitz_T4_all_lengths_freeness :
    (∀ (m : Fin 4) (rest : List (Fin 4)), IsReducedT4Word (m :: rest) →
      hurwitzMod3Hom (quatIntToZMod3 (evalHurwitzQuat (m :: rest))) ≠ 0 ∧
      evalHurwitzQuat (m :: rest) ≠ 0 ∧
      ∀ c₁ c₂ : ℤ, c₁ ≠ 0 → c₁ • evalHurwitzQuat (m :: rest) ≠ c₂ • (1 : Quaternion ℤ)) ∧
    (∀ (w₁ w₂ : List (Fin 4)), IsReducedT4Word w₁ → IsReducedT4Word w₂ →
      (∃ c₁ c₂ : ℤ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₁ • evalHurwitzQuat w₁ = c₂ • evalHurwitzQuat w₂) →
      w₁ = w₂) := by
  rcases MorpheusPC2.HurwitzDic6.hurwitz_T4_all_lengths_freeness with ⟨h1, h2⟩
  refine ⟨fun m rest hred => ?_, fun w₁ w₂ hw₁ hw₂ hex => ?_⟩
  · rw [hurwitzMod3Hom_eq, quatIntToZMod3_eq, evalHurwitzQuat_eq]
    exact h1 m rest ((isReducedT4Word_iff _).mp hred)
  · rcases hex with ⟨c₁, c₂, hc₁, hc₂, heq⟩
    rw [evalHurwitzQuat_eq, evalHurwitzQuat_eq] at heq
    exact h2 w₁ w₂ ((isReducedT4Word_iff _).mp hw₁) ((isReducedT4Word_iff _).mp hw₂)
      ⟨c₁, c₂, hc₁, hc₂, heq⟩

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
          Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) = ⊤ :=
  MorpheusPC2.HurwitzDic6.hurwitz_hensel_tower_and_mod5_surjection p hp

end MorpheusPC2Challenge
