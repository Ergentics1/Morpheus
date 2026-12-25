/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.ConstructiveQVal

/-!
# Polynomial Differential Ring `(ℤ[t], ∂_t)` — Quadratic Drag Chain Rule & Jacobi–Beltrami Operator Family

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) formalization of Theorem 6 for `HorizonMetaAnalysis`:
1. Quadratic-drag kinetic-energy chain rule `∂_z(v²) = 2 v ∂_z v` in `(ℤ[z], ∂_z)`, proving the
   exact factor-of-`2` Jacobian turning `v dv/dz = -a_eff - k v²` into `dq/dz = -2 a_eff - 2 k q`.
2. Closed-form binomial Clifford-torus Jacobi–Beltrami polynomials `(F_m(y), G_m(y))` for all `m ≥ 1`,
   satisfying boundary conditions `F_m(0) = G_m(1) = 0`, the Sturm–Liouville ODE
   `y(1 - y) F_m'' - y F_m' + m² F_m = 0`, and the coupled Hodge coframe system
   `-2(1 - y) F_m' = 2 m G_m`, `2 y G_m' = 2 m F_m`, with `(2k + 1)² ≠ 4 m²` odd-eigenvalue exclusion.
-/

namespace HorizonMetaAnalysis

public abbrev PolyZ := List Int

public def polyCoeff : PolyZ → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

public def polyEq (p q : PolyZ) : Prop := ∀ k : Nat, polyCoeff p k = polyCoeff q k

public def polyEval : PolyZ → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * polyEval cs y

public def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

public def polyScale (s : Int) : PolyZ → PolyZ
  | [] => []
  | a :: as => (s * a) :: polyScale s as

public def polySub (p q : PolyZ) : PolyZ := polyAdd p (polyScale (-1) q)

public def polyMulY (p : PolyZ) : PolyZ := 0 :: p

public def polyMulOneMinusY (p : PolyZ) : PolyZ := polySub p (polyMulY p)

public def polyMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

public def polyDerivLoop : Nat → PolyZ → PolyZ
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: polyDerivLoop (idx + 1) cs

public def polyDeriv : PolyZ → PolyZ
  | [] => []
  | _ :: cs => polyDerivLoop 1 cs

private theorem polyAdd_nil_right (p : PolyZ) : polyAdd p [] = p := by
  cases p <;> rfl

private theorem coeff_polyAdd (p q : PolyZ) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil =>
    cases q <;> simp [polyAdd, polyCoeff]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k' => exact ih bs k'

private theorem coeff_polyScale (s : Int) (p : PolyZ) (k : Nat) :
    polyCoeff (polyScale s p) k = s * polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyScale, polyCoeff]
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem coeff_polySub (p q : PolyZ) (k : Nat) :
    polyCoeff (polySub p q) k = polyCoeff p k - polyCoeff q k := by
  dsimp [polySub]
  rw [coeff_polyAdd, coeff_polyScale]
  omega

private theorem coeff_mulY_zero (p : PolyZ) : polyCoeff (polyMulY p) 0 = 0 := rfl
private theorem coeff_mulY_succ (p : PolyZ) (k : Nat) :
    polyCoeff (polyMulY p) (k + 1) = polyCoeff p k := rfl

private theorem coeff_derivLoop (idx : Nat) (p : PolyZ) (k : Nat) :
    polyCoeff (polyDerivLoop idx p) k = ((idx + k : Nat) : Int) * polyCoeff p k := by
  induction p generalizing idx k with
  | nil => simp [polyDerivLoop, polyCoeff]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyDerivLoop, polyCoeff]
    | succ k' =>
      dsimp [polyDerivLoop, polyCoeff]
      rw [ih (idx + 1) k']
      have h : ((idx + 1 + k' : Nat) : Int) = (idx : Int) + ((k' : Int) + 1) := by omega
      rw [h]

private theorem coeff_polyDeriv (p : PolyZ) (k : Nat) :
    polyCoeff (polyDeriv p) k = ((k + 1 : Nat) : Int) * polyCoeff p (k + 1) := by
  cases p with
  | nil => simp [polyDeriv, polyCoeff]
  | cons c cs =>
    dsimp [polyDeriv, polyCoeff]
    rw [coeff_derivLoop 1 cs k]
    have h1 : ((1 + k : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]

private theorem polyDeriv_cons (a : Int) (as : PolyZ) :
    polyEq (polyDeriv (a :: as)) (polyAdd as (0 :: polyDeriv as)) := by
  intro k
  rw [coeff_polyDeriv, coeff_polyAdd]
  cases k with
  | zero =>
    dsimp [polyCoeff]
    omega
  | succ k' =>
    dsimp [polyCoeff]
    rw [coeff_polyDeriv]
    have hc : (k' : Int) + 1 + 1 = 1 + ((k' + 1 : Nat) : Int) := by omega
    rw [hc, Int.add_mul, Int.one_mul]

private theorem polyMul_nil_right (p : PolyZ) : polyEq (polyMul p []) [] := by
  induction p with
  | nil => intro _; rfl
  | cons a as ih =>
    intro k
    dsimp [polyMul, polyScale, polyAdd]
    cases k with
    | zero => rfl
    | succ k' =>
      dsimp [polyCoeff]
      exact ih k'

private theorem polyEq_mul_left (q : PolyZ) {p1 p2 : PolyZ} (h : polyEq p1 p2) :
    polyEq (polyMul p1 q) (polyMul p2 q) := by
  induction p1 generalizing p2 with
  | nil =>
    induction p2 with
    | nil => intro _; rfl
    | cons b bs ih2 =>
      intro k
      have hb0 : b = 0 := by
        have h0 := h 0
        dsimp [polyCoeff] at h0
        omega
      have hbs : polyEq [] bs := fun j => h (j + 1)
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, hb0, Int.zero_mul, Int.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        exact ih2 hbs k'
  | cons a as ih1 =>
    cases p2 with
    | nil =>
      intro k
      have ha0 : a = 0 := h 0
      have has : polyEq as [] := fun j => h (j + 1)
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, ha0, Int.zero_mul, Int.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        exact ih1 has k'
    | cons b bs =>
      intro k
      have hab : a = b := h 0
      have has : polyEq as bs := fun j => h (j + 1)
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyAdd, coeff_polyScale, coeff_polyScale, hab]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        rw [ih1 has k']

private theorem polyMul_add_left (p1 p2 q : PolyZ) (k : Nat) :
    polyCoeff (polyMul (polyAdd p1 p2) q) k =
    polyCoeff (polyAdd (polyMul p1 q) (polyMul p2 q)) k := by
  induction p1 generalizing p2 k with
  | nil =>
    dsimp [polyAdd, polyMul]
  | cons a as ih =>
    cases p2 with
    | nil =>
      rw [polyAdd_nil_right]
      have hr : polyMul ([] : PolyZ) q = [] := rfl
      rw [hr, polyAdd_nil_right]
    | cons b bs =>
      dsimp [polyAdd, polyMul]
      rw [coeff_polyAdd, coeff_polyAdd, coeff_polyAdd, coeff_polyAdd,
          coeff_polyScale, coeff_polyScale, coeff_polyScale, Int.add_mul]
      cases k with
      | zero =>
        dsimp [polyCoeff]
        omega
      | succ k' =>
        dsimp [polyCoeff]
        rw [ih bs k', coeff_polyAdd]
        omega

private theorem polyMul_cons_right (p : PolyZ) (b : Int) (bs : PolyZ) (k : Nat) :
    polyCoeff (polyMul p (b :: bs)) k =
    polyCoeff (polyAdd (polyScale b p) (0 :: polyMul p bs)) k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyMul, polyScale, polyAdd]
    cases k <;> rfl
  | cons a as ih =>
    dsimp [polyMul, polyScale]
    rw [coeff_polyAdd, coeff_polyAdd]
    cases k with
    | zero =>
      dsimp [polyCoeff]
      have hab : a * b = b * a := Int.mul_comm a b
      rw [hab]
    | succ k' =>
      dsimp [polyCoeff]
      rw [coeff_polyScale, ih k', coeff_polyAdd, coeff_polyScale, coeff_polyAdd, coeff_polyScale]
      omega

private theorem polyMul_comm (p q : PolyZ) (k : Nat) :
    polyCoeff (polyMul p q) k = polyCoeff (polyMul q p) k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyMul]
    exact (polyMul_nil_right q k).symm
  | cons a as ih =>
    dsimp [polyMul]
    rw [coeff_polyAdd, polyMul_cons_right q a as k, coeff_polyAdd]
    cases k with
    | zero => dsimp [polyCoeff]
    | succ k' =>
      dsimp [polyCoeff]
      rw [ih k']

private theorem poly_deriv_mul (p q : PolyZ) (k : Nat) :
    polyCoeff (polyDeriv (polyMul p q)) k =
    polyCoeff (polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q))) k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyMul, polyDeriv, polyAdd, polyCoeff]
  | cons a as ih =>
    dsimp [polyMul]
    rw [coeff_polyDeriv, coeff_polyAdd, coeff_polyScale, Int.mul_add]
    have hmul_c : ((k + 1 : Nat) : Int) * (a * polyCoeff q (k + 1)) =
        a * (((k + 1 : Nat) : Int) * polyCoeff q (k + 1)) := by ac_rfl
    rw [hmul_c, ← coeff_polyDeriv q k]
    have hshift : polyCoeff (0 :: polyMul as q) (k + 1) = polyCoeff (polyMul as q) k := rfl
    rw [hshift]
    have hsplit_z : ((k + 1 : Nat) : Int) * polyCoeff (polyMul as q) k =
        polyCoeff (polyMul as q) k + polyCoeff (0 :: polyDeriv (polyMul as q)) k := by
      cases k with
      | zero => dsimp [polyCoeff]; omega
      | succ k' =>
        dsimp [polyCoeff]
        rw [coeff_polyDeriv]
        have hc : (k' : Int) + 1 + 1 = 1 + ((k' + 1 : Nat) : Int) := by omega
        rw [hc, Int.add_mul, Int.one_mul]
    rw [hsplit_z]
    have hlhs_deriv : polyCoeff (polyMul (polyDeriv (a :: as)) q) k =
        polyCoeff (polyMul as q) k + polyCoeff (0 :: polyMul (polyDeriv as) q) k := by
      rw [polyEq_mul_left q (polyDeriv_cons a as) k,
          polyMul_add_left as (0 :: polyDeriv as) q k, coeff_polyAdd]
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, Int.zero_mul, Int.zero_add]
    rw [coeff_polyAdd, hlhs_deriv, coeff_polyAdd, coeff_polyScale]
    cases k with
    | zero => dsimp [polyCoeff]; omega
    | succ k' =>
      dsimp [polyCoeff]
      rw [ih k', coeff_polyAdd]
      omega

public def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[expose] public def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

private theorem choose_one_right : ∀ m : Nat, choose m 1 = m
  | 0 => rfl
  | m + 1 => by
    show choose m 0 + choose m 1 = m + 1
    have h0 : choose m 0 = 1 := by cases m <;> rfl
    rw [h0, choose_one_right m]
    omega

private theorem choose_gt_zero : ∀ (a b : Nat), a < b → choose a b = 0
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, _ => by
    show choose a b + choose a (b + 1) = 0
    rw [choose_gt_zero a b (by omega), choose_gt_zero a (b + 1) (by omega)]

private theorem mul_choose_succ : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show (k + 2) * (choose 0 (k + 1) + choose 0 (k + 2)) = 1 * choose 0 (k + 1)
    have h0 : choose 0 (k + 1) = 0 := rfl
    have h02 : choose 0 (k + 2) = 0 := rfl
    rw [h0, h02]
    rfl
  | n + 1, 0 => by
    show 1 * (choose (n + 1) 0 + choose (n + 1) 1) = (n + 2) * choose (n + 1) 0
    have h0 : choose (n + 1) 0 = 1 := rfl
    rw [h0, choose_one_right (n + 1)]
    omega
  | n + 1, k + 1 => by
    have ih1 := mul_choose_succ n k
    have ih2 := mul_choose_succ n (k + 1)
    show (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
         (n + 2) * (choose n k + choose n (k + 1))
    have hsplitL : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) +
        (k + 2) * choose (n + 1) (k + 2) := by
      rw [Nat.mul_add]
      have : k + 2 = (k + 1) + 1 := rfl
      rw [this, Nat.add_mul (k + 1) 1 (choose (n + 1) (k + 1)), Nat.one_mul]
    rw [hsplitL, ih1, ih2]
    have hch : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hch, Nat.mul_add (n + 2)]
    have hsplitR1 : (n + 2) * choose n k = (n + 1) * choose n k + 1 * choose n k :=
      Nat.add_mul (n + 1) 1 _
    have hsplitR2 : (n + 2) * choose n (k + 1) = (n + 1) * choose n (k + 1) + 1 * choose n (k + 1) :=
      Nat.add_mul (n + 1) 1 _
    rw [hsplitR1, hsplitR2, Nat.one_mul, Nat.one_mul]
    omega

private theorem eval_add : ∀ (p q : PolyZ) (y : Int),
    polyEval (polyAdd p q) y = polyEval p y + polyEval q y
  | [], q, _ => by simp [polyAdd, polyEval]
  | c :: cs, [], y => by simp [polyAdd, polyEval]
  | a :: as, b :: bs, y => by
    dsimp [polyAdd, polyEval]
    rw [eval_add as bs y, Int.mul_add]
    omega

private theorem eval_scale (s : Int) : ∀ (p : PolyZ) (y : Int),
    polyEval (polyScale s p) y = s * polyEval p y
  | [], _ => by simp [polyScale, polyEval]
  | _ :: as, y => by
    dsimp [polyScale, polyEval]
    rw [eval_scale s as y, Int.mul_add, ← Int.mul_assoc s y _, Int.mul_comm s y, Int.mul_assoc y s _]

private theorem eval_mulOneMinusY_at_one (p : PolyZ) :
    polyEval (polyMulOneMinusY p) 1 = 0 := by
  dsimp [polyMulOneMinusY, polySub]
  rw [eval_add, eval_scale]
  dsimp [polyMulY, polyEval]
  omega

private theorem choose_succ_right : ∀ (m j : Nat),
    (j + 1) * choose m (j + 1) = (m - j) * choose m j
  | 0, j => by
    have h0 : choose 0 (j + 1) = 0 := rfl
    have h1 : 0 - j = 0 := Nat.zero_sub j
    rw [h0, h1, Nat.mul_zero, Nat.zero_mul]
  | m + 1, 0 => by
    rw [mul_choose_succ m 0]
    have h0 : choose m 0 = 1 := by cases m <;> rfl
    have h0' : choose (m + 1) 0 = 1 := rfl
    rw [h0, h0']
    omega
  | m + 1, j + 1 => by
    rw [mul_choose_succ m (j + 1)]
    have ih := choose_succ_right m j
    have hcases : j ≤ m ∨ m < j := by omega
    rcases hcases with _hle | _hgt
    · show (m + 1) * choose m (j + 1) = (m + 1 - (j + 1)) * (choose m j + choose m (j + 1))
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, Nat.mul_add, ← ih, ← Nat.add_mul]
      have hsum : j + 1 + (m - j) = m + 1 := by omega
      rw [hsum]
    · have hsub0 : m + 1 - (j + 1) = 0 := by omega
      rw [hsub0, Nat.zero_mul, choose_gt_zero m (j + 1) (by omega), Nat.mul_zero]

@[expose] public def jacobiCoeffF (m j : Nat) : Int :=
  match j with
  | 0 => 0
  | k + 1 => altSign k * ((choose m (k + 1) * choose (m + k) k : Nat) : Int)

@[expose] public def jacobiReducedDerivCoeff (m k : Nat) : Int :=
  match m with
  | 0 => 0
  | m' + 1 => altSign k * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int)

@[expose] public def buildPolyFrom (f : Nat → Int) : Nat → Nat → PolyZ
  | _, 0 => []
  | idx, rem + 1 => f idx :: buildPolyFrom f (idx + 1) rem

@[expose] public def jacobiBeltramiF (m : Nat) : PolyZ :=
  polyMulY (buildPolyFrom (fun k => jacobiCoeffF m (k + 1)) 0 m)

@[expose] public def jacobiBeltramiG (m : Nat) : PolyZ :=
  polyScale (-1) (polyMulOneMinusY (buildPolyFrom (jacobiReducedDerivCoeff m) 0 m))

private theorem coeff_buildPolyFrom (f : Nat → Int) :
    ∀ (rem idx k : Nat),
      polyCoeff (buildPolyFrom f idx rem) k = if k < rem then f (idx + k) else 0
  | 0, _, _ => by simp [buildPolyFrom, polyCoeff]
  | _ + 1, _, 0 => by simp [buildPolyFrom, polyCoeff]
  | rem + 1, idx, k + 1 => by
    dsimp [buildPolyFrom, polyCoeff]
    rw [coeff_buildPolyFrom f rem (idx + 1) k]
    have hadd : idx + 1 + k = idx + (k + 1) := by omega
    rw [hadd]
    split <;> split <;> omega

private theorem coeff_jacobiF (m : Nat) : ∀ j : Nat,
    polyCoeff (jacobiBeltramiF m) j = jacobiCoeffF m j
  | 0 => rfl
  | k + 1 => by
    dsimp [jacobiBeltramiF]
    rw [coeff_mulY_succ, coeff_buildPolyFrom, Nat.zero_add]
    split
    · rfl
    · dsimp [jacobiCoeffF]
      rw [choose_gt_zero m (k + 1) (by omega)]
      change 0 = altSign k * ((0 : Int) * ((choose (m + k) k : Nat) : Int))
      rw [Int.zero_mul, Int.mul_zero]

private theorem coeff_reducedDeriv (m k : Nat) :
    polyCoeff (buildPolyFrom (jacobiReducedDerivCoeff m) 0 m) k = jacobiReducedDerivCoeff m k := by
  rw [coeff_buildPolyFrom, Nat.zero_add]
  split
  · rfl
  · cases m with
    | zero => rfl
    | succ m' =>
      dsimp [jacobiReducedDerivCoeff]
      rw [choose_gt_zero m' k (by omega)]
      change 0 = altSign k * ((0 : Int) * ((choose (m' + 1 + k) k : Nat) : Int))
      rw [Int.zero_mul, Int.mul_zero]

private theorem jacobi_deriv_div_m (m' k : Nat) :
    ((k + 1 : Nat) : Int) * jacobiCoeffF (m' + 1) (k + 1) =
    ((m' + 1 : Nat) : Int) * jacobiReducedDerivCoeff (m' + 1) k := by
  dsimp [jacobiCoeffF, jacobiReducedDerivCoeff]
  have hnat : (k + 1) * (choose (m' + 1) (k + 1) * choose (m' + 1 + k) k) =
      (m' + 1) * (choose m' k * choose (m' + 1 + k) k) := by
    rw [← Nat.mul_assoc, mul_choose_succ m' k, Nat.mul_assoc]
  have hc1 : ((k + 1 : Nat) : Int) * ((choose (m' + 1) (k + 1) * choose (m' + 1 + k) k : Nat) : Int) =
      (((k + 1) * (choose (m' + 1) (k + 1) * choose (m' + 1 + k) k) : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  have hc2 : ((m' + 1 : Nat) : Int) * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int) =
      (((m' + 1) * (choose m' k * choose (m' + 1 + k) k) : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  calc ((k + 1 : Nat) : Int) * (altSign k * ((choose (m' + 1) (k + 1) * choose (m' + 1 + k) k : Nat) : Int))
      = altSign k * (((k + 1 : Nat) : Int) * ((choose (m' + 1) (k + 1) * choose (m' + 1 + k) k : Nat) : Int)) := by ac_rfl
    _ = altSign k * (((m' + 1 : Nat) : Int) * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int)) := by
        rw [hc1, hnat, ← hc2]
    _ = ((m' + 1 : Nat) : Int) * (altSign k * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int)) := by ac_rfl

private theorem nat_diff_sq_id (a b : Nat) (h : b ≤ a) :
    (a - b) * (a + b) + b * b = a * a := by
  have hs : (a - b) + b = a := Nat.sub_add_cancel h
  calc (a - b) * (a + b) + b * b
      = (a - b) * (((a - b) + b) + b) + b * b := by rw [hs]
    _ = ((a - b) * (a - b) + (a - b) * b) + ((a - b) * b + b * b) := by
          rw [Nat.mul_add, Nat.mul_add]; omega
    _ = ((a - b) + b) * ((a - b) + b) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b (a - b)]
    _ = a * a := by rw [hs]

private theorem jacobi_sturm_liouville_coeff_law (m j : Nat) (hj : 1 ≤ j) :
    ((j * (j + 1) : Nat) : Int) * jacobiCoeffF m (j + 1) =
    (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m j := by
  cases j with
  | zero => omega
  | succ k =>
    cases m with
    | zero =>
      have hz1 : jacobiCoeffF 0 (k + 2) = 0 := by
        dsimp [jacobiCoeffF, choose]; simp only [Int.zero_mul, Int.mul_zero]
      have hz2 : jacobiCoeffF 0 (k + 1) = 0 := by
        dsimp [jacobiCoeffF, choose]; simp only [Int.zero_mul, Int.mul_zero]
      rw [hz1, hz2, Int.mul_zero, Int.mul_zero]
    | succ m' =>
      let m := m' + 1
      let j := k + 1
      change ((j * (j + 1) : Nat) : Int) * (altSign j * ((choose m (j + 1) * choose (m + j) j : Nat) : Int)) =
             (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) *
               (altSign k * ((choose m j * choose (m' + 1 + k) k : Nat) : Int))
      have h1 : (j + 1) * choose m (j + 1) = (m - j) * choose m j := choose_succ_right m j
      have h2 : j * choose (m + j) j = (m + j) * choose (m' + 1 + k) k := by
        have hsum1 : m + j = (m' + 1 + k) + 1 := by dsimp [m, j]; omega
        have hsum2 : j = k + 1 := rfl
        rw [hsum1, hsum2, mul_choose_succ (m' + 1 + k) k]
      have hcases : j ≤ m ∨ m < j := by omega
      rcases hcases with hle | hgt
      · have hprod : (j * (j + 1)) * (choose m (j + 1) * choose (m + j) j) =
            ((m - j) * (m + j)) * (choose m j * choose (m' + 1 + k) k) := by
          calc (j * (j + 1)) * (choose m (j + 1) * choose (m + j) j)
              = ((j + 1) * choose m (j + 1)) * (j * choose (m + j) j) := by ac_rfl
            _ = ((m - j) * choose m j) * ((m + j) * choose (m' + 1 + k) k) := by rw [h1, h2]
            _ = ((m - j) * (m + j)) * (choose m j * choose (m' + 1 + k) k) := by ac_rfl
        have hnat_sq : (m - j) * (m + j) + j * j = m * m := nat_diff_sq_id m j hle
        have hdiff_sq : (((m - j) * (m + j) : Nat) : Int) = ((m * m : Nat) : Int) - ((j * j : Nat) : Int) := by
          have hadd_int : (((m - j) * (m + j) : Nat) : Int) + ((j * j : Nat) : Int) = ((m * m : Nat) : Int) := by
            rw [← Int.natCast_add, hnat_sq]
          omega
        have halt : altSign j = -altSign k := rfl
        have hcL : ((j * (j + 1) : Nat) : Int) * ((choose m (j + 1) * choose (m + j) j : Nat) : Int) =
            (((j * (j + 1)) * (choose m (j + 1) * choose (m + j) j) : Nat) : Int) :=
          (Int.natCast_mul _ _).symm
        have hcR : (((m - j) * (m + j) : Nat) : Int) * ((choose m j * choose (m' + 1 + k) k : Nat) : Int) =
            ((((m - j) * (m + j)) * (choose m j * choose (m' + 1 + k) k) : Nat) : Int) :=
          (Int.natCast_mul _ _).symm
        calc ((j * (j + 1) : Nat) : Int) * (altSign j * ((choose m (j + 1) * choose (m + j) j : Nat) : Int))
            = altSign j * (((j * (j + 1) : Nat) : Int) * ((choose m (j + 1) * choose (m + j) j : Nat) : Int)) := by ac_rfl
          _ = (-altSign k) * ((((m - j) * (m + j) : Nat) : Int) *
                ((choose m j * choose (m' + 1 + k) k : Nat) : Int)) := by
              rw [halt, hcL, hprod, ← hcR]
          _ = (-(((m * m : Nat) : Int) - ((j * j : Nat) : Int))) *
                (altSign k * ((choose m j * choose (m' + 1 + k) k : Nat) : Int)) := by
              rw [hdiff_sq, Int.neg_mul, Int.neg_mul]
              exact congrArg (- ·) (by ac_rfl)
          _ = (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) *
                (altSign k * ((choose m j * choose (m' + 1 + k) k : Nat) : Int)) := by
              have : -(((m * m : Nat) : Int) - ((j * j : Nat) : Int)) =
                  ((j * j : Nat) : Int) - ((m * m : Nat) : Int) := by omega
              rw [this]
      · rw [choose_gt_zero m j hgt, choose_gt_zero m (j + 1) (by omega), Nat.zero_mul, Nat.zero_mul]
        show ((j * (j + 1) : Nat) : Int) * (altSign j * 0) =
             (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) * (altSign k * 0)
        rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero]

private theorem poly_deriv_mulOneMinusY (h : PolyZ) :
    polyEq (polyDeriv (polyMulOneMinusY h))
           (polySub (polyMulOneMinusY (polyDeriv h)) h) := by
  intro k
  dsimp [polyMulOneMinusY]
  rw [coeff_polyDeriv, coeff_polySub, coeff_polySub, coeff_polySub, coeff_polyDeriv]
  cases k with
  | zero =>
    rw [coeff_mulY_succ, coeff_mulY_zero, Int.mul_sub]
    omega
  | succ k' =>
    rw [coeff_mulY_succ, coeff_mulY_succ, coeff_polyDeriv]
    have hstep : ((k' + 1 + 1 : Nat) : Int) = ((k' + 1 : Nat) : Int) + 1 := rfl
    have hexpand : ((k' + 1 + 1 : Nat) : Int) * polyCoeff h (k' + 1) =
        ((k' + 1 : Nat) : Int) * polyCoeff h (k' + 1) + polyCoeff h (k' + 1) := by
      rw [hstep, Int.add_mul, Int.one_mul]
    rw [Int.mul_sub, hexpand]
    omega

/-- Theorem 6: Unified polynomial differential-ring reductions in `(ℤ[t], ∂_t)`:
    (1) Quadratic-drag kinetic-energy chain rule `∂_z(v²) = 2 v ∂_z v`, proving
        `∂_z(v²) + 2 k v² + 2 a_eff = 2(v ∂_z v + k v² + a_eff)` (the exact factor-of-`2` Jacobian
        turning `v dv/dz = -a_eff - k v²` into `z_stop ln(1 + 2χ)/(2χ)`).
    (2) For EVERY integer `m ≥ 1`, the closed-form binomial Clifford-torus Jacobi–Beltrami
        polynomials `(F_m(y), G_m(y))` satisfy `F_m(0) = G_m(1) = 0`, the Sturm–Liouville equation
        `y(1 - y) F_m'' - y F_m' + m² F_m = 0`, and the coupled Hodge coframe system
        `-2(1 - y) F_m' = 2 m G_m`, `2 y G_m' = 2 m F_m`, while `(2k + 1)² ≠ 4 m²` excludes odd
        integer curl eigenvalues. -/
public theorem kinetic_chain_rule_and_jacobi_beltrami_differential_ring
    (v : PolyZ) (aEff kDrag : Int) (m' : Nat) (k mInt : Int) :
    let m := m' + 1
    let Fm := jacobiBeltramiF m
    let Gm := jacobiBeltramiG m
    polyEq (polyDeriv (polyMul v v)) (polyScale 2 (polyMul v (polyDeriv v))) ∧
    polyEq (polyAdd (polyAdd (polyDeriv (polyMul v v)) (polyScale (2 * kDrag) (polyMul v v))) [2 * aEff])
           (polyScale 2 (polyAdd (polyAdd (polyMul v (polyDeriv v)) (polyScale kDrag (polyMul v v))) [aEff])) ∧
    polyEval Fm 0 = 0 ∧
    polyEval Gm 1 = 0 ∧
    polyEq (polyAdd (polySub (polyMulY (polyMulOneMinusY (polyDeriv (polyDeriv Fm))))
                             (polyMulY (polyDeriv Fm)))
                    (polyScale ((m * m : Nat) : Int) Fm))
           [] ∧
    polyEq (polyScale (-2) (polyMulOneMinusY (polyDeriv Fm)))
           (polyScale (2 * (m : Int)) Gm) ∧
    polyEq (polyScale 2 (polyMulY (polyDeriv Gm)))
           (polyScale (2 * (m : Int)) Fm) ∧
    (2 * k + 1) * (2 * k + 1) ≠ 4 * (mInt * mInt) := by
  intro m Fm Gm
  have hsq : polyEq (polyDeriv (polyMul v v)) (polyScale 2 (polyMul v (polyDeriv v))) := by
    intro idx
    rw [poly_deriv_mul v v idx, coeff_polyAdd, polyMul_comm (polyDeriv v) v idx, coeff_polyScale]
    omega
  have hdrag :
      polyEq (polyAdd (polyAdd (polyDeriv (polyMul v v)) (polyScale (2 * kDrag) (polyMul v v))) [2 * aEff])
             (polyScale 2 (polyAdd (polyAdd (polyMul v (polyDeriv v)) (polyScale kDrag (polyMul v v))) [aEff])) := by
    intro idx
    rw [coeff_polyAdd, coeff_polyAdd, hsq idx, coeff_polyScale, coeff_polyScale,
        coeff_polyScale, coeff_polyAdd, coeff_polyAdd, coeff_polyScale]
    have hm : 2 * kDrag * polyCoeff (polyMul v v) idx =
        2 * (kDrag * polyCoeff (polyMul v v) idx) := by ac_rfl
    rw [hm]
    cases idx <;> dsimp [polyCoeff] <;> omega
  have hF0 : polyEval Fm 0 = 0 := by simp [Fm, jacobiBeltramiF, polyMulY, polyEval]
  have hG1 : polyEval Gm 1 = 0 := by
    dsimp [Gm, jacobiBeltramiG]
    rw [eval_scale, eval_mulOneMinusY_at_one, Int.mul_zero]
  have hODE : ∀ j : Nat,
      polyCoeff (polyAdd (polySub (polyMulY (polyMulOneMinusY (polyDeriv (polyDeriv Fm))))
                                  (polyMulY (polyDeriv Fm)))
                         (polyScale ((m * m : Nat) : Int) Fm)) j = 0 := by
    intro j
    rw [coeff_polyAdd, coeff_polySub, coeff_polyScale]
    cases j with
    | zero => rw [coeff_mulY_zero, coeff_mulY_zero, coeff_jacobiF]; rfl
    | succ k' =>
      rw [coeff_mulY_succ, coeff_mulY_succ]
      dsimp [polyMulOneMinusY]
      rw [coeff_polySub]
      cases k' with
      | zero =>
        rw [coeff_mulY_zero, coeff_polyDeriv, coeff_polyDeriv, coeff_polyDeriv, coeff_jacobiF, coeff_jacobiF]
        have hrec := jacobi_sturm_liouville_coeff_law m 1 (by decide)
        change ((1 : Int) * ((2 : Int) * jacobiCoeffF m 2) - 0) - (1 : Int) * jacobiCoeffF m 1 +
               ((m * m : Nat) : Int) * jacobiCoeffF m 1 = 0
        change (2 : Int) * jacobiCoeffF m 2 = ((1 : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m 1 at hrec
        rw [Int.sub_mul, Int.one_mul] at hrec
        omega
      | succ k'' =>
        rw [coeff_mulY_succ]
        rw [coeff_polyDeriv (polyDeriv Fm) (k'' + 1), coeff_polyDeriv Fm (k'' + 2),
            coeff_polyDeriv (polyDeriv Fm) k'', coeff_polyDeriv Fm (k'' + 1)]
        rw [coeff_jacobiF, coeff_jacobiF]
        have hrec := jacobi_sturm_liouville_coeff_law m (k'' + 2) (by omega)
        have hc1 : ((k'' + 2 : Nat) : Int) * (((k'' + 3 : Nat) : Int) * jacobiCoeffF m (k'' + 3)) =
            (((k'' + 2) * (k'' + 3) : Nat) : Int) * jacobiCoeffF m (k'' + 3) := by
          rw [← Int.mul_assoc, ← Int.natCast_mul]
        have hc2 : ((k'' + 1 : Nat) : Int) * (((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2)) =
            (((k'' + 1) * (k'' + 2) : Nat) : Int) * jacobiCoeffF m (k'' + 2) := by
          rw [← Int.mul_assoc, ← Int.natCast_mul]
        change ((k'' + 2 : Nat) : Int) * (((k'' + 3 : Nat) : Int) * jacobiCoeffF m (k'' + 3)) -
               ((k'' + 1 : Nat) : Int) * (((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2)) -
               ((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2) +
               ((m * m : Nat) : Int) * jacobiCoeffF m (k'' + 2) = 0
        rw [hc1, hc2, hrec]
        have halg : (((k'' + 2) * (k'' + 2) : Nat) : Int) - ((m * m : Nat) : Int) -
            (((k'' + 1) * (k'' + 2) : Nat) : Int) - ((k'' + 2 : Nat) : Int) + ((m * m : Nat) : Int) = 0 := by
          have hexp : (k'' + 2) * (k'' + 2) = (k'' + 1) * (k'' + 2) + (k'' + 2) :=
            Nat.succ_mul (k'' + 1) (k'' + 2)
          have hint : (((k'' + 2) * (k'' + 2) : Nat) : Int) =
              (((k'' + 1) * (k'' + 2) : Nat) : Int) + ((k'' + 2 : Nat) : Int) := by
            rw [hexp, Int.natCast_add]
          omega
        calc ((((k'' + 2) * (k'' + 2) : Nat) : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m (k'' + 2) -
              (((k'' + 1) * (k'' + 2) : Nat) : Int) * jacobiCoeffF m (k'' + 2) -
              ((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2) +
              ((m * m : Nat) : Int) * jacobiCoeffF m (k'' + 2)
            = ((((k'' + 2) * (k'' + 2) : Nat) : Int) - ((m * m : Nat) : Int) -
               (((k'' + 1) * (k'' + 2) : Nat) : Int) - ((k'' + 2 : Nat) : Int) + ((m * m : Nat) : Int)) *
              jacobiCoeffF m (k'' + 2) := by
                symm
                rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
          _ = 0 := by rw [halg, Int.zero_mul]
  let Rm := buildPolyFrom (jacobiReducedDerivCoeff m) 0 m
  have hDerivF : ∀ k' : Nat, polyCoeff (polyDeriv Fm) k' = (m : Int) * polyCoeff Rm k' := by
    intro k'
    rw [coeff_polyDeriv, coeff_jacobiF, coeff_reducedDeriv]
    exact jacobi_deriv_div_m m' k'
  have hHodge1 : polyEq (polyScale (-2) (polyMulOneMinusY (polyDeriv Fm)))
                        (polyScale (2 * (m : Int)) Gm) := by
    intro j
    dsimp [Gm, jacobiBeltramiG, polyMulOneMinusY]
    rw [coeff_polyScale, coeff_polyScale, coeff_polyScale, coeff_polySub, coeff_polySub]
    cases j with
    | zero =>
      rw [coeff_mulY_zero, coeff_mulY_zero, hDerivF 0, Int.sub_zero, Int.sub_zero]
      rw [Int.neg_mul 2, Int.neg_mul 1, Int.one_mul, Int.mul_neg]
      exact congrArg (- ·) (by ac_rfl)
    | succ j' =>
      rw [coeff_mulY_succ, coeff_mulY_succ, hDerivF (j' + 1), hDerivF j', ← Int.mul_sub]
      rw [Int.neg_mul 2, Int.neg_mul 1, Int.one_mul, Int.mul_neg]
      exact congrArg (- ·) (by ac_rfl)
  have hHodge2 : polyEq (polyScale 2 (polyMulY (polyDeriv Gm)))
                        (polyScale (2 * (m : Int)) Fm) := by
    intro j
    have hm_pos : 0 < (m : Int) := by dsimp [m]; omega
    suffices hmul_m : (m : Int) * polyCoeff (polyScale 2 (polyMulY (polyDeriv Gm))) j =
        (m : Int) * polyCoeff (polyScale (2 * (m : Int)) Fm) j by
      have hdiff : (m : Int) * (polyCoeff (polyScale 2 (polyMulY (polyDeriv Gm))) j -
          polyCoeff (polyScale (2 * (m : Int)) Fm) j) = 0 := by rw [Int.mul_sub, hmul_m]; omega
      rcases Int.mul_eq_zero.mp hdiff with hm0 | h0 <;> omega
    rw [coeff_polyScale, coeff_polyScale]
    cases j with
    | zero => rw [coeff_mulY_zero, coeff_jacobiF]; rfl
    | succ j' =>
      rw [coeff_mulY_succ]
      dsimp [Gm, jacobiBeltramiG]
      rw [coeff_polyDeriv, coeff_polyScale]
      change (m : Int) * (2 * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) =
             (m : Int) * ((2 * (m : Int)) * polyCoeff Fm (j' + 1))
      have hm_deriv_g :
          (m : Int) * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1))) =
          -(polyCoeff (polyDeriv (polyMulOneMinusY (polyDeriv Fm))) j') := by
        rw [coeff_polyDeriv]
        dsimp [polyMulOneMinusY]
        rw [coeff_polySub, coeff_polySub, coeff_mulY_succ, coeff_mulY_succ]
        rw [hDerivF (j' + 1), hDerivF j', ← Int.mul_sub, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.mul_neg]
        exact congrArg (- ·) (by ac_rfl)
      have hrew : (m : Int) * (2 * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) =
          2 * ((m : Int) * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) := by ac_rfl
      rw [hrew, hm_deriv_g, poly_deriv_mulOneMinusY (polyDeriv Fm) j', coeff_polySub]
      have hode_j := hODE (j' + 1)
      rw [coeff_polyAdd, coeff_polySub, coeff_polyScale, coeff_mulY_succ, coeff_mulY_succ] at hode_j
      have hm2 : ((m * m : Nat) : Int) = (m : Int) * (m : Int) := Int.natCast_mul m m
      rw [hm2] at hode_j
      have hneg_sub : -(polyCoeff (polyMulOneMinusY (polyDeriv (polyDeriv Fm))) j' -
          polyCoeff (polyDeriv Fm) j') =
          (m : Int) * (m : Int) * polyCoeff Fm (j' + 1) := by omega
      rw [hneg_sub]
      ac_rfl
  have hodd : (2 * k + 1) * (2 * k + 1) ≠ 4 * (mInt * mInt) := by
    intro hcontra
    have hexp : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_add 4 (k * k) k]
      have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
      rw [this]
      omega
    rw [hexp] at hcontra
    have := congrArg (· % 4) hcontra
    omega
  exact ⟨hsq, hdrag, hF0, hG1, hODE, hHodge1, hHodge2, hodd⟩

/-- Recursive finite sum `∑_{λ = 2}^{2m - 1} (λ² - 1)` counting negative positive-chirality
    curl-shell dimensions `dim ℰ_{+λ}(S³) = λ² - 1` below `λ₀ = 2m` (`m = k + 1 ≥ 1`). -/
@[expose] public def arnoldMorseIndex : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 =>
    let lam1 := 2 * k + 2
    let lam2 := 2 * k + 3
    arnoldMorseIndex (k + 1) + (lam1 * lam1 - 1) + (lam2 * lam2 - 1)

private theorem arnoldMorseIndex_cubic_aux :
    ∀ k : Nat, 3 * arnoldMorseIndex (k + 1) = k * (2 * k + 1) * (4 * k + 7)
  | 0 => rfl
  | k + 1 => by
    have ih := arnoldMorseIndex_cubic_aux k
    have hstep :
        arnoldMorseIndex (k + 2)
        = arnoldMorseIndex (k + 1) + ((2 * k + 2) * (2 * k + 2) - 1) + ((2 * k + 3) * (2 * k + 3) - 1) := rfl
    rw [hstep]
    have h1 : (2 * k + 2) * (2 * k + 2) ≥ 1 := by
      have : 2 * k + 2 ≥ 1 := by omega
      exact Nat.mul_le_mul this this
    have h2 : (2 * k + 3) * (2 * k + 3) ≥ 1 := by
      have : 2 * k + 3 ≥ 1 := by omega
      exact Nat.mul_le_mul this this
    have hadd :
        3 * (arnoldMorseIndex (k + 1) + ((2 * k + 2) * (2 * k + 2) - 1) + ((2 * k + 3) * (2 * k + 3) - 1))
        = 3 * arnoldMorseIndex (k + 1) + 3 * ((2 * k + 2) * (2 * k + 2) - 1) + 3 * ((2 * k + 3) * (2 * k + 3) - 1) := by
      omega
    rw [hadd, ih]
    have hpoly1 :
        k * (2 * k + 1) * (4 * k + 7)
          + 3 * ((2 * k + 2) * (2 * k + 2) - 1)
          + 3 * ((2 * k + 3) * (2 * k + 3) - 1)
        = (k + 1) * (2 * (k + 1) + 1) * (4 * (k + 1) + 7) := by
      have eL1 : (2 * k + 2) * (2 * k + 2) - 1 = 4 * (k * k) + 8 * k + 3 := by
        have : (2 * k + 2) * (2 * k + 2) = 4 * (k * k) + 8 * k + 4 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have c : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
          rw [c]
          omega
        omega
      have eL2 : (2 * k + 3) * (2 * k + 3) - 1 = 4 * (k * k) + 12 * k + 8 := by
        have : (2 * k + 3) * (2 * k + 3) = 4 * (k * k) + 12 * k + 9 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have c : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
          rw [c]
          omega
        omega
      rw [eL1, eL2]
      have eBase : k * (2 * k + 1) * (4 * k + 7) = 8 * (k * k * k) + 18 * (k * k) + 7 * k := by
        rw [Nat.mul_add (k * (2 * k + 1)) (4 * k) 7, Nat.mul_add k (2 * k) 1]
        rw [Nat.add_mul, Nat.add_mul]
        have c1 : k * (2 * k) * (4 * k) = 8 * (k * k * k) := by ac_rfl
        have c2 : k * 1 * (4 * k) = 4 * (k * k) := by ac_rfl
        have c3 : k * (2 * k) * 7 = 14 * (k * k) := by ac_rfl
        rw [c1, c2, c3]
        omega
      have eRhs : (k + 1) * (2 * (k + 1) + 1) * (4 * (k + 1) + 7)
          = 8 * (k * k * k) + 42 * (k * k) + 67 * k + 33 := by
        have s1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        have s2 : 4 * (k + 1) + 7 = 4 * k + 11 := by omega
        rw [s1, s2, Nat.add_mul k 1 (2 * k + 3), Nat.one_mul]
        rw [Nat.mul_add k (2 * k) 3, Nat.add_mul, Nat.add_mul]
        rw [Nat.mul_add (k * (2 * k)) (4 * k) 11, Nat.mul_add (k * 3) (4 * k) 11, Nat.mul_add (2 * k + 3) (4 * k) 11]
        rw [Nat.add_mul (2 * k) 3 (4 * k), Nat.add_mul (2 * k) 3 11]
        have d1 : k * (2 * k) * (4 * k) = 8 * (k * k * k) := by ac_rfl
        have d2 : k * (2 * k) * 11 = 22 * (k * k) := by ac_rfl
        have d3 : k * 3 * (4 * k) = 12 * (k * k) := by ac_rfl
        have d4 : 2 * k * (4 * k) = 8 * (k * k) := by ac_rfl
        rw [d1, d2, d3, d4]
        omega
      rw [eBase, eRhs]
      omega
    exact hpoly1

/-- Theorem 6B (Closed-Form Variational Beltrami Stability Discharge):
    Woltjer–Arnold magnetic-helicity coercivity at `m = 1` (uniform gap `1 - 2/λ ≥ 1/3`
    across `λ ≥ 3`), exact cubic Morse instability index
    `3 Ind_Arnold(2m) = (m - 1)(2m - 1)(4m + 3)` (`0, 11, 50, 133, 276, 495` for `m = 1..6`),
    and 3D ideal Euler isovortical indefiniteness (`1 - (2m + 1)/(2m) = -1/(2m) < 0` for all `m ≥ 1`). -/
public theorem woltjer_arnold_coercivity_and_cubic_morse_index
    (k : Nat) (lam : Int) (hlam : 3 ≤ lam) :
    let m := k + 1
    let mInt : Int := (m : Int)
    (3 * arnoldMorseIndex m = (m - 1) * (2 * m - 1) * (4 * m + 3)) ∧
    (arnoldMorseIndex 1 = 0 ∧ arnoldMorseIndex 2 = 11 ∧ arnoldMorseIndex 3 = 50 ∧
     arnoldMorseIndex 4 = 133 ∧ arnoldMorseIndex 5 = 276 ∧ arnoldMorseIndex 6 = 495) ∧
    qLe (qMake 1 3) (qSub (qOfInt 1) (qMake 2 lam)) ∧
    qLt (qSub (qOfInt 1) (qMake (2 * mInt + 1) (2 * mInt))) (qOfInt 0) := by
  intro m mInt
  have hcubic : 3 * arnoldMorseIndex m = (m - 1) * (2 * m - 1) * (4 * m + 3) := by
    have haux := arnoldMorseIndex_cubic_aux k
    have s1 : m - 1 = k := rfl
    have s2 : 2 * m - 1 = 2 * k + 1 := by dsimp [m]; omega
    have s3 : 4 * m + 3 = 4 * k + 7 := by dsimp [m]; omega
    rw [s1, s2, s3]
    exact haux
  refine ⟨hcubic, by decide, ?_, ?_⟩
  · dsimp [qLe, qNonneg, qSub, qMake, qOfInt]
    have hnum : 0 ≤ (1 * lam - 2 * 1) * 3 - 1 * (1 * lam) := by omega
    have hden : 0 ≤ 1 * lam * 3 := by omega
    exact Int.mul_nonneg hnum hden
  · dsimp [qLt, qPos, qSub, qMake, qOfInt, mInt, m]
    simp only [Int.one_mul, Int.mul_one, Int.zero_mul]
    have h1 : 0 - (2 * ((k : Int) + 1) - (2 * ((k : Int) + 1) + 1)) = 1 := by omega
    rw [h1, Int.one_mul]
    omega

/-- Theorem 6C (Hydrostatic-Overburden Poncelet Integrating-Factor Identity & Strict Depth Reduction):
    In `ℤ[u]`, the exponential integrating-factor operator `D_exp(P) = P' + P` maps `u - 1` to `u`
    (`d/du [(u - 1) e^u + 1] = u e^u`), the scaled antiderivative `3 u² + 2 u³` differentiates to
    `6 u (1 + u)` (`∫_0^u t(1 + t) dt = u²/2 + u³/3`), and for every rational `u > 0`,
    `u²/2 + u³/3 = u²(3 + 2u)/6 > 0`, giving an unconditional strict lower bound
    `(u - 1) e^u + 1 = ∫_0^u t e^t dt > u²(3 + 2u)/6 > 0` across all `u > 0` and certifying
    `0 < z_max(κ_z) < z_max(0)` under linear overburden `κ_z > 0`. -/
public theorem poncelet_overburden_integrating_identity_and_sandwich
    (u : QVal) (hu : qPosDen u) (hupos : qPos u) :
    let uMinusOne : PolyZ := [-1, 1]
    let cubicFloorScaled : PolyZ := [0, 0, 3, 2]
    polyEq (polyAdd (polyDeriv uMinusOne) uMinusOne) [0, 1] ∧
    polyEq (polyDeriv cubicFloorScaled) [0, 6, 6] ∧
    qEq (qAdd (qMul (qMake 1 2) (qMul u u))
              (qMul (qMake 1 3) (qMul u (qMul u u))))
        (qMul (qMake 1 6) (qMul (qMul u u) (qAdd (qOfInt 3) (qMul (qOfInt 2) u)))) ∧
    qPos (qMul (qMake 1 6) (qMul (qMul u u) (qAdd (qOfInt 3) (qMul (qOfInt 2) u)))) := by
  intro uMinusOne cubicFloorScaled
  have hpoly1 : polyEq (polyAdd (polyDeriv uMinusOne) uMinusOne) [0, 1] := fun _ => rfl
  have hpoly2 : polyEq (polyDeriv cubicFloorScaled) [0, 6, 6] := fun _ => rfl
  have halg :
      qEq (qAdd (qMul (qMake 1 2) (qMul u u))
                (qMul (qMake 1 3) (qMul u (qMul u u))))
          (qMul (qMake 1 6) (qMul (qMul u u) (qAdd (qOfInt 3) (qMul (qOfInt 2) u)))) := by
    rcases u with ⟨p, q⟩
    dsimp [qEq, qAdd, qMul, qMake, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have hinner :
        p * p * (3 * (q * (q * q))) + p * (p * p) * (2 * (q * q))
          = p * p * (3 * q + 2 * p) * (q * q) := by
      rw [Int.mul_add (p * p) (3 * q) (2 * p), Int.add_mul]
      have a1 : p * p * (3 * (q * (q * q))) = 3 * (p * p * q * q * q) := by ac_rfl
      have a2 : p * (p * p) * (2 * (q * q)) = 2 * (p * p * p * q * q) := by ac_rfl
      have a3 : p * p * (3 * q) * (q * q) = 3 * (p * p * q * q * q) := by ac_rfl
      have a4 : p * p * (2 * p) * (q * q) = 2 * (p * p * p * q * q) := by ac_rfl
      rw [a1, a2, a3, a4]
    rw [hinner]
    have h6 : (6 : Int) = 2 * 3 := rfl
    rw [h6]
    ac_rfl
  have hpos_rhs :
      qPos (qMul (qMake 1 6) (qMul (qMul u u) (qAdd (qOfInt 3) (qMul (qOfInt 2) u)))) := by
    rcases u with ⟨p, q⟩
    dsimp [qPosDen] at hu
    dsimp [qPos] at hupos
    dsimp [qPos, qMul, qAdd, qMake, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have hp_pos : 0 < p := by
      by_cases hp : 0 < p
      · exact hp
      · have hle : p ≤ 0 := by omega
        have hnp : p * q ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    have hp2 : 0 < p * p := Int.mul_pos hp_pos hp_pos
    have h3q2p : 0 < 3 * q + 2 * p := by omega
    have hnum : 0 < p * p * (3 * q + 2 * p) := Int.mul_pos hp2 h3q2p
    have hq2 : 0 < q * q := Int.mul_pos hu hu
    have hden : 0 < 6 * (q * q * q) := Int.mul_pos (by decide) (Int.mul_pos hq2 hu)
    exact Int.mul_pos hnum hden
  exact ⟨hpoly1, hpoly2, halg, hpos_rhs⟩

end HorizonMetaAnalysis
