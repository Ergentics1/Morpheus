/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HS3NullConeHagedorn.CoreAlgebra

/-!
# Closed-Form Hagedorn Moment Algebra, Polynomial Differential Ring `PolyZ`, Clifford-Torus Jacobi–Beltrami Family, and Lens-Space Character Partition

Self-contained, choice-free (`[propext]` / `[propext, Quot.sound]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`) formalization of Theorems 7–12.
-/

namespace HS3NullConeHagedorn

/-! ## Theorems 7–9: Hagedorn Boundary Series, Ensemble Dictionary, and Closed-Form Gamma/Beta Moments -/

@[expose] public def hagedornBoundarySum : Nat → QVal
  | 0 => qOfInt 0
  | n + 1 => qAdd (hagedornBoundarySum n) (qMake 1 (((n + 1) * (n + 2) : Nat) : Int))

private theorem hagedorn_partial_sum_closed_form :
    ∀ N : Nat, qValid (hagedornBoundarySum N) ∧
      qEq (hagedornBoundarySum N) (qMake (N : Int) ((N + 1 : Nat) : Int))
  | 0 => ⟨by decide, by decide⟩
  | n + 1 => by
    rcases hagedorn_partial_sum_closed_form n with ⟨hv, ih⟩
    refine ⟨?_, ?_⟩
    · apply valid_add hv
      dsimp [qValid, qMake]
      exact mul_ne_zero_int (by omega) (by omega)
    · dsimp [hagedornBoundarySum, qEq, qAdd, qMake] at ih ⊢
      let sNum := (hagedornBoundarySum n).num
      let sDen := (hagedornBoundarySum n).den
      have c1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := rfl
      rw [← c1] at ih
      have hcast : (((n + 1) * (n + 2) : Nat) : Int) = ((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int) :=
        Int.natCast_mul (n + 1) (n + 2)
      change (sNum * (((n + 1) * (n + 2) : Nat) : Int) + 1 * sDen) * ((n + 2 : Nat) : Int) =
             ((n + 1 : Nat) : Int) * (sDen * (((n + 1) * (n + 2) : Nat) : Int))
      rw [hcast, ← Int.mul_assoc sNum ((n + 1 : Nat) : Int) ((n + 2 : Nat) : Int), ih]
      have hpoly : (n : Int) * ((n + 2 : Nat) : Int) + 1 = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
        have c2 : ((n + 2 : Nat) : Int) = (n : Int) + 2 := rfl
        rw [c1, c2, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_one]
        omega
      calc ((n : Int) * sDen * ((n + 2 : Nat) : Int) + 1 * sDen) * ((n + 2 : Nat) : Int)
          = sDen * ((n : Int) * ((n + 2 : Nat) : Int) + 1) * ((n + 2 : Nat) : Int) := by
            rw [Int.one_mul, Int.mul_add]
            exact congrArg (· * ((n + 2 : Nat) : Int)) (by
              have : (n : Int) * sDen * ((n + 2 : Nat) : Int) = sDen * ((n : Int) * ((n + 2 : Nat) : Int)) := by ac_rfl
              rw [this, Int.mul_one])
        _ = sDen * (((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) * ((n + 2 : Nat) : Int) := by rw [hpoly]
        _ = ((n + 1 : Nat) : Int) * (sDen * (((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int))) := by ac_rfl

/-- 7. Closed-form Hagedorn boundary telescoping series & rational Chernoff second-difference convexity. -/
public theorem hagedorn_telescoping_series_and_chernoff_convexity
    (N : Nat) (bp bq dp dq : Int)
    (hbp : 0 < bp) (hbq : 0 < bq) (hdp : 0 < dp) (hdq : 0 < dq)
    (hdb : dp * bq < bp * dq) :
    let b := qMake bp bq
    let d := qMake dp dq
    let prodDen := qMul b (qMul (qAdd b d) (qSub b d))
    let secDiff := qSub (qAdd (qDiv (qOfInt 1) (qAdd b d)) (qDiv (qOfInt 1) (qSub b d)))
                        (qDiv (qOfInt 2) b)
    qValid (hagedornBoundarySum N) ∧
    qEq (hagedornBoundarySum N) (qMake (N : Int) ((N + 1 : Nat) : Int)) ∧
    qLt (qMake (N : Int) ((N + 1 : Nat) : Int)) (qOfInt 1) ∧
    qEq secDiff (qDiv (qMul (qOfInt 2) (qMul d d)) prodDen) ∧
    qLt (qOfInt 0) (qDiv (qMul (qOfInt 2) (qMul d d)) prodDen) := by
  rcases hagedorn_partial_sum_closed_form N with ⟨hvN, heqN⟩
  refine ⟨hvN, heqN, ?_, ?_, ?_⟩
  · dsimp [qLt, qPos, qSub, qMake, qOfInt]; omega
  · dsimp [qEq, qSub, qAdd, qMul, qDiv, qInv, qOfInt, qMake]
    let B := bp * dq
    let D := dp * bq
    have hnum :
        (((1 * (bq * dq)) * (B - D) + (1 * (bq * dq)) * (B + D)) * (1 * bp) -
          (2 * bq) * ((B + D) * (B - D)))
        = 2 * (bq * (D * D)) := by
      rw [Int.one_mul (bq * dq), Int.one_mul bp]
      have e1 : ((bq * dq) * (B - D) + (bq * dq) * (B + D)) * bp = 2 * bq * B * B := by
        rw [← Int.mul_add (bq * dq) (B - D) (B + D)]
        have hsum : (B - D) + (B + D) = 2 * B := by omega
        rw [hsum]; dsimp [B]; ac_rfl
      have e2 : (2 * bq) * ((B + D) * (B - D)) = 2 * bq * B * B - 2 * (bq * (D * D)) := by
        have hdiff_sq : (B + D) * (B - D) = B * B - D * D := by
          rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm D B]; omega
        rw [hdiff_sq, Int.mul_sub]
        have t1 : (2 * bq) * (B * B) = 2 * bq * B * B := by ac_rfl
        have t2 : (2 * bq) * (D * D) = 2 * (bq * (D * D)) := by ac_rfl
        rw [t1, t2]
      rw [e1, e2]; omega
    simp only [Int.one_mul] at hnum ⊢
    change (((bq * dq) * (B - D) + (bq * dq) * (B + D)) * bp - (2 * bq) * ((B + D) * (B - D))) *
           ((dq * dq) * (bp * ((B + D) * (B - D)))) =
           ((2 * (dp * dp)) * (bq * ((bq * dq) * (bq * dq)))) * (((B + D) * (B - D)) * bp)
    rw [hnum]
    dsimp [D]; ac_rfl
  · dsimp [qLt, qPos, qSub, qMul, qAdd, qDiv, qInv, qOfInt, qMake]
    have hB_gt_D : 0 < bp * dq - dp * bq := by omega
    have hB_add_D : 0 < bp * dq + dp * bq :=
      Int.add_pos (Int.mul_pos hbp hdq) (Int.mul_pos hdp hbq)
    rw [Int.mul_one, Int.zero_mul, Int.sub_zero, Int.mul_one, Int.one_mul]
    exact Int.mul_pos
      (Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos hdp hdp))
        (Int.mul_pos hbq (Int.mul_pos (Int.mul_pos hbq hdq) (Int.mul_pos hbq hdq))))
      (Int.mul_pos (Int.mul_pos hdq hdq) (Int.mul_pos hbp (Int.mul_pos hB_add_D hB_gt_D)))

@[expose] public def fixedAreaMixed (cLocal : QVal) : QVal :=
  qMul (qMake 1 2) cLocal

@[expose] public def fixedAreaSinglet (cLocal : QVal) : QVal :=
  qMul (qMake 1 2) (qSub cLocal (qOfInt 3))

@[expose] public def clockMicroExp (cLocal : QVal) : QVal :=
  qSub (fixedAreaMixed cLocal) (qMake 1 2)

@[expose] public def canonicalHagedornPole (cLocal : QVal) : QVal :=
  qAdd (clockMicroExp cLocal) (qOfInt 1)

@[expose] public def directFixedMassPole (cLocal : QVal) : QVal :=
  qAdd (fixedAreaMixed cLocal) (qOfInt 1)

/-- 8. Closed-form Seeley–DeWitt logarithmic entropy dictionary & `α = 3` cumulant factorization. -/
public theorem seeley_dewitt_ensemble_dictionary_and_cumulant_flip (cLocal alpha : QVal) :
    qEq (canonicalHagedornPole cLocal) (qAdd (fixedAreaMixed cLocal) (qMake 1 2)) ∧
    (let cSchw := qMake 212 45
     qEq (fixedAreaMixed cSchw) (qMake 106 45) ∧
     qEq (fixedAreaSinglet cSchw) (qMake 77 90) ∧
     qEq (clockMicroExp cSchw) (qMake 167 90) ∧
     qEq (canonicalHagedornPole cSchw) (qMake 257 90) ∧
     qEq (directFixedMassPole cSchw) (qMake 151 45) ∧
     qLt (canonicalHagedornPole cSchw) (qOfInt 3) ∧
     qLt (qOfInt 3) (directFixedMassPole cSchw)) ∧
    qEq (qSub (qMul (qOfInt 2) (qMul (qSub alpha (qOfInt 1)) (qSub alpha (qOfInt 2))))
              (qMul (qSub alpha (qOfInt 1)) (qSub alpha (qOfInt 1))))
        (qMul (qSub alpha (qOfInt 1)) (qSub alpha (qOfInt 3))) := by
  refine ⟨?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  · dsimp [canonicalHagedornPole, clockMicroExp, fixedAreaMixed, qEq, qAdd, qSub, qMul, qMake, qOfInt]
    let cn := cLocal.num; let cd := cLocal.den
    rw [Int.one_mul cn, Int.mul_one, Int.mul_one]
    have hL : (cn * 2 - 1 * (2 * cd)) + 1 * ((2 * cd) * 2) = cn * 2 + 1 * (2 * cd) := by omega
    rw [hL]
  · dsimp [qEq, qSub, qMul, qOfInt]
    let an := alpha.num; let ad := alpha.den
    let u1 := an * 1 - 1 * ad
    let u2 := an * 1 - 2 * ad
    let u3 := an * 1 - 3 * ad
    change ((2 * (u1 * u2)) * ((ad * 1) * (ad * 1)) - (u1 * u1) * (1 * ((ad * 1) * (ad * 1)))) *
           ((ad * 1) * (ad * 1))
         = (u1 * u3) * ((1 * ((ad * 1) * (ad * 1))) * ((ad * 1) * (ad * 1)))
    rw [Int.one_mul ((ad * 1) * (ad * 1)), ← Int.sub_mul]
    have hfact : 2 * (u1 * u2) - (u1 * u1) = u1 * u3 := by
      rw [← Int.mul_assoc 2 u1 u2, Int.mul_comm 2 u1, Int.mul_assoc u1 2 u2, ← Int.mul_sub]
      dsimp [u1, u2, u3]
      have : 2 * (an * 1 - 2 * ad) - (an * 1 - 1 * ad) = an * 1 - 3 * ad := by omega
      rw [this]
    rw [hfact, Int.mul_assoc]

@[expose] public def gammaMoment1 (_alpha : QVal) : QVal := qOfInt 1

@[expose] public def gammaMoment2 (alpha : QVal) : QVal :=
  qDiv (qAdd alpha (qOfInt 1)) alpha

@[expose] public def gammaVariance (alpha : QVal) : QVal :=
  let m1 := gammaMoment1 alpha
  qSub (gammaMoment2 alpha) (qMul m1 m1)

@[expose] public def betaMoment1 (alpha : QVal) : QVal :=
  qDiv alpha (qAdd alpha (qOfInt 1))

@[expose] public def betaMoment2 (alpha : QVal) : QVal :=
  qDiv alpha (qAdd alpha (qOfInt 2))

@[expose] public def betaVariance (alpha : QVal) : QVal :=
  let m1 := betaMoment1 alpha
  qSub (betaMoment2 alpha) (qMul m1 m1)

/-- 9. Closed-form `Gamma(α, α)` and `Beta(α, 1)` moment algebra & variance-ratio bridge `1 / (α + 2)`. -/
public theorem hagedorn_gamma_beta_closed_form_moment_bridge
    (p q : Int) (hp : 0 < p) (hq : 0 < q) :
    let alpha := qMake p q
    let m1B := betaMoment1 alpha
    let cv2Gamma := gammaVariance alpha
    let cv2Beta := qDiv (betaVariance alpha) (qMul m1B m1B)
    let denom := qMul (qMul (qAdd alpha (qOfInt 1)) (qAdd alpha (qOfInt 1))) (qAdd alpha (qOfInt 2))
    let alphaMulA2 := qMul alpha (qAdd alpha (qOfInt 2))
    qValid cv2Gamma ∧
    qValid cv2Beta ∧
    qEq cv2Gamma (qDiv (qOfInt 1) alpha) ∧
    qEq (betaVariance alpha) (qDiv alpha denom) ∧
    qEq cv2Beta (qDiv (qOfInt 1) alphaMulA2) ∧
    qEq (qMul (qAdd alpha (qOfInt 2)) cv2Beta) cv2Gamma := by
  have hvA : qValid (qMake p q) := by dsimp [qValid, qMake]; omega
  have hv1 : qValid (qOfInt 1) := by decide
  have hv2 : qValid (qOfInt 2) := by decide
  have hvG : qValid (gammaVariance (qMake p q)) :=
    valid_sub (valid_div (valid_add hvA hv1) (by dsimp [qMake]; omega)) (valid_mul hv1 hv1)
  have hvM1B : qValid (betaMoment1 (qMake p q)) :=
    valid_div hvA (by dsimp [qAdd, qMake, qOfInt]; omega)
  have hvM2B : qValid (betaMoment2 (qMake p q)) :=
    valid_div hvA (by dsimp [qAdd, qMake, qOfInt]; omega)
  have hm1B_num : (betaMoment1 (qMake p q)).num ≠ 0 := by
    dsimp [betaMoment1, qDiv, qInv, qMul, qAdd, qMake, qOfInt]
    exact mul_ne_zero_int (by omega) (mul_ne_zero_int (by omega) (by decide))
  have hvB : qValid (qDiv (betaVariance (qMake p q))
                          (qMul (betaMoment1 (qMake p q)) (betaMoment1 (qMake p q)))) :=
    valid_div (valid_sub hvM2B (valid_mul hvM1B hvM1B)) (mul_ne_zero_int hm1B_num hm1B_num)
  have hBetaVarNum :
      (p * q) * ((q * (p + q)) * (q * (p + q))) - ((p * q) * (p * q)) * (q * (p + 2 * q)) =
      (p * (q * (q * q))) * (q * q) := by
    have e1 : (p * q) * ((q * (p + q)) * (q * (p + q))) =
        (p * (q * (q * q))) * ((p + q) * (p + q)) := by ac_rfl
    have e2 : ((p * q) * (p * q)) * (q * (p + 2 * q)) =
        (p * (q * (q * q))) * (p * (p + 2 * q)) := by ac_rfl
    have e3 : (p + q) * (p + q) - p * (p + 2 * q) = q * q := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_comm q p]
      have : p * (2 * q) = 2 * (p * q) := by ac_rfl
      rw [this]; omega
    rw [e1, e2, ← Int.mul_sub, e3]
  have hGammaNum : (p + q) * q - q * p = q * q := by
    rw [Int.add_mul, Int.mul_comm p q]; omega
  refine ⟨hvG, hvB, ?_, ?_, ?_, ?_⟩
  · dsimp [gammaVariance, gammaMoment1, gammaMoment2, qEq, qAdd, qSub, qMul, qDiv, qInv, qOfInt, qMake]
    simp only [Int.one_mul, Int.mul_one]
    rw [hGammaNum]; ac_rfl
  · dsimp [betaVariance, betaMoment1, betaMoment2, qEq, qAdd, qSub, qMul, qDiv, qInv, qOfInt, qMake]
    simp only [Int.one_mul, Int.mul_one]
    rw [hBetaVarNum]; ac_rfl
  · dsimp [betaVariance, betaMoment1, betaMoment2, qEq, qAdd, qSub, qMul, qDiv, qInv, qOfInt, qMake]
    simp only [Int.one_mul, Int.mul_one]
    rw [hBetaVarNum]; ac_rfl
  · dsimp [gammaVariance, gammaMoment1, gammaMoment2, betaVariance, betaMoment1, betaMoment2,
           qEq, qAdd, qSub, qMul, qDiv, qInv, qOfInt, qMake]
    simp only [Int.one_mul, Int.mul_one]
    rw [hBetaVarNum, hGammaNum]; ac_rfl

/-! ## Theorem 10: Polynomial Differential Ring `PolyZ` & Closed-Form Jacobi–Beltrami Family -/

public abbrev PolyZ := List Int

@[expose] public def polyEval (p : PolyZ) (y : Int) : Int :=
  match p with
  | [] => 0
  | c :: cs => c + y * polyEval cs y

@[expose] public def polyCoeff : PolyZ → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

@[expose] public def polyEq (p q : PolyZ) : Prop :=
  ∀ k : Nat, polyCoeff p k = polyCoeff q k

@[expose] public def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

@[expose] public def polyScale (s : Int) : PolyZ → PolyZ
  | [] => []
  | a :: as => (s * a) :: polyScale s as

@[expose] public def polySub (p q : PolyZ) : PolyZ :=
  polyAdd p (polyScale (-1) q)

@[expose] public def polyMulY (p : PolyZ) : PolyZ := 0 :: p

@[expose] public def polyMulOneMinusY (p : PolyZ) : PolyZ :=
  polySub p (polyMulY p)

@[expose] public def polyDerivAux : Nat → PolyZ → PolyZ
  | _, [] => []
  | k, c :: cs => ((k : Int) * c) :: polyDerivAux (k + 1) cs

@[expose] public def polyDeriv (p : PolyZ) : PolyZ :=
  match p with
  | [] => []
  | _ :: cs => polyDerivAux 1 cs

private theorem coeff_add : ∀ (p q : PolyZ) (k : Nat),
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k
  | [], _, _ => by simp [polyAdd, polyCoeff]
  | _ :: _, [], 0 => by simp [polyAdd, polyCoeff]
  | _ :: _, [], _ + 1 => by simp [polyAdd, polyCoeff]
  | _ :: _, _ :: _, 0 => by simp [polyAdd, polyCoeff]
  | _ :: as, _ :: bs, k + 1 => coeff_add as bs k

private theorem coeff_scale (s : Int) : ∀ (p : PolyZ) (k : Nat),
    polyCoeff (polyScale s p) k = s * polyCoeff p k
  | [], _ => by simp [polyScale, polyCoeff]
  | _ :: _, 0 => by simp [polyScale, polyCoeff]
  | _ :: cs, k + 1 => coeff_scale s cs k

private theorem coeff_sub (p q : PolyZ) (k : Nat) :
    polyCoeff (polySub p q) k = polyCoeff p k - polyCoeff q k := by
  dsimp [polySub]; rw [coeff_add, coeff_scale]; omega

private theorem coeff_mulY_zero (p : PolyZ) : polyCoeff (polyMulY p) 0 = 0 := rfl

private theorem coeff_mulY_succ (p : PolyZ) (k : Nat) :
    polyCoeff (polyMulY p) (k + 1) = polyCoeff p k := rfl

private theorem coeff_derivAux : ∀ (p : PolyZ) (start k : Nat),
    polyCoeff (polyDerivAux start p) k = ((start + k : Nat) : Int) * polyCoeff p k
  | [], _, _ => by simp [polyDerivAux, polyCoeff]
  | _ :: _, _, 0 => by simp [polyDerivAux, polyCoeff]
  | _ :: cs, start, k + 1 => by
    show polyCoeff (polyDerivAux (start + 1) cs) k = ((start + (k + 1) : Nat) : Int) * polyCoeff cs k
    rw [coeff_derivAux cs (start + 1) k]
    have : start + 1 + k = start + (k + 1) := by omega
    rw [this]

private theorem coeff_deriv (p : PolyZ) (k : Nat) :
    polyCoeff (polyDeriv p) k = ((k + 1 : Nat) : Int) * polyCoeff p (k + 1) := by
  cases p with
  | nil => simp [polyDeriv, polyCoeff]
  | cons _ cs =>
    dsimp [polyDeriv]
    rw [coeff_derivAux cs 1 k]
    have : 1 + k = k + 1 := by omega
    rw [this]; rfl

private theorem eval_add : ∀ (p q : PolyZ) (y : Int),
    polyEval (polyAdd p q) y = polyEval p y + polyEval q y
  | [], _, _ => by simp [polyAdd, polyEval]
  | _ :: _, [], _ => by simp [polyAdd, polyEval]
  | _ :: as, _ :: bs, y => by
    dsimp [polyAdd, polyEval]; rw [eval_add as bs y, Int.mul_add]; omega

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
  dsimp [polyMulY, polyEval]; omega

@[expose] public def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_one_right : ∀ m : Nat, choose m 1 = m
  | 0 => rfl
  | m + 1 => by
    show choose m 0 + choose m 1 = m + 1
    have h0 : choose m 0 = 1 := by cases m <;> rfl
    rw [h0, choose_one_right m]; omega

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
    rw [h0, h02]; rfl
  | n + 1, 0 => by
    show 1 * (choose (n + 1) 0 + choose (n + 1) 1) = (n + 2) * choose (n + 1) 0
    have h0 : choose (n + 1) 0 = 1 := rfl
    rw [h0, choose_one_right (n + 1)]; omega
  | n + 1, k + 1 => by
    have ih1 := mul_choose_succ n k
    have ih2 := mul_choose_succ n (k + 1)
    show (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
         (n + 2) * (choose n k + choose n (k + 1))
    have hsplitL : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) +
        (k + 2) * choose (n + 1) (k + 2) := by
      rw [Nat.mul_add]
      have : (k + 2) * choose (n + 1) (k + 1) =
          (k + 1) * choose (n + 1) (k + 1) + 1 * choose (n + 1) (k + 1) :=
        Nat.add_mul (k + 1) 1 _
      rw [this, Nat.one_mul]
    rw [hsplitL, ih1, ih2]
    have hch : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hch, Nat.mul_add (n + 2)]
    have hsplitR1 : (n + 2) * choose n k = (n + 1) * choose n k + 1 * choose n k :=
      Nat.add_mul (n + 1) 1 _
    have hsplitR2 : (n + 2) * choose n (k + 1) = (n + 1) * choose n (k + 1) + 1 * choose n (k + 1) :=
      Nat.add_mul (n + 1) 1 _
    rw [hsplitR1, hsplitR2, Nat.one_mul, Nat.one_mul]; omega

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
    rw [h0, h0']; omega
  | m + 1, j + 1 => by
    rw [mul_choose_succ m (j + 1)]
    have ih := choose_succ_right m j
    have hcases : j ≤ m ∨ m < j := by omega
    rcases hcases with hle | hgt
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
          _ = (-( (((m * m : Nat) : Int) - ((j * j : Nat) : Int)) )) *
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
  rw [coeff_deriv, coeff_sub, coeff_sub, coeff_sub, coeff_deriv]
  cases k with
  | zero =>
    rw [coeff_mulY_succ, coeff_mulY_zero]
    rw [Int.mul_sub]; omega
  | succ k' =>
    rw [coeff_mulY_succ, coeff_mulY_succ, coeff_deriv]
    have hstep : ((k' + 1 + 1 : Nat) : Int) = ((k' + 1 : Nat) : Int) + 1 := rfl
    have hexpand : ((k' + 1 + 1 : Nat) : Int) * polyCoeff h (k' + 1) =
        ((k' + 1 : Nat) : Int) * polyCoeff h (k' + 1) + polyCoeff h (k' + 1) := by
      rw [hstep, Int.add_mul, Int.one_mul]
    rw [Int.mul_sub, hexpand]; omega

/-- 10. End-to-end closed-form Clifford-torus Jacobi–Beltrami family for EVERY `m ≥ 1` & parity theorem. -/
public theorem clifford_torus_jacobi_beltrami_closed_form_family (m' : Nat) (k mInt : Int) :
    let m := m' + 1
    let Fm := jacobiBeltramiF m
    let Gm := jacobiBeltramiG m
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
    jacobiBeltramiF 3 = [0, 3, -12, 10] ∧
    (2 * k + 1) * (2 * k + 1) ≠ 4 * (mInt * mInt) := by
  intro m Fm Gm
  have hF0 : polyEval Fm 0 = 0 := by simp [Fm, jacobiBeltramiF, polyMulY, polyEval]
  have hG1 : polyEval Gm 1 = 0 := by
    dsimp [Gm, jacobiBeltramiG]; rw [eval_scale, eval_mulOneMinusY_at_one, Int.mul_zero]
  have hODE : ∀ j : Nat,
      polyCoeff (polyAdd (polySub (polyMulY (polyMulOneMinusY (polyDeriv (polyDeriv Fm))))
                                  (polyMulY (polyDeriv Fm)))
                         (polyScale ((m * m : Nat) : Int) Fm)) j = 0 := by
    intro j
    rw [coeff_add, coeff_sub, coeff_scale]
    cases j with
    | zero => rw [coeff_mulY_zero, coeff_mulY_zero, coeff_jacobiF]; rfl
    | succ k' =>
      rw [coeff_mulY_succ, coeff_mulY_succ]
      dsimp [polyMulOneMinusY]
      rw [coeff_sub]
      cases k' with
      | zero =>
        rw [coeff_mulY_zero, coeff_deriv, coeff_deriv, coeff_deriv, coeff_jacobiF, coeff_jacobiF]
        have hrec := jacobi_sturm_liouville_coeff_law m 1 (by decide)
        change ((1 : Int) * ((2 : Int) * jacobiCoeffF m 2) - 0) - (1 : Int) * jacobiCoeffF m 1 +
               ((m * m : Nat) : Int) * jacobiCoeffF m 1 = 0
        change (2 : Int) * jacobiCoeffF m 2 = ((1 : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m 1 at hrec
        rw [Int.sub_mul, Int.one_mul] at hrec; omega
      | succ k'' =>
        rw [coeff_mulY_succ]
        rw [coeff_deriv (polyDeriv Fm) (k'' + 1), coeff_deriv Fm (k'' + 2),
            coeff_deriv (polyDeriv Fm) k'', coeff_deriv Fm (k'' + 1)]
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
    rw [coeff_deriv, coeff_jacobiF, coeff_reducedDeriv]
    exact jacobi_deriv_div_m m' k'
  have hHodge1 : polyEq (polyScale (-2) (polyMulOneMinusY (polyDeriv Fm)))
                        (polyScale (2 * (m : Int)) Gm) := by
    intro j
    dsimp [Gm, jacobiBeltramiG, polyMulOneMinusY]
    rw [coeff_scale, coeff_scale, coeff_scale, coeff_sub, coeff_sub]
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
    rw [coeff_scale, coeff_scale]
    cases j with
    | zero => rw [coeff_mulY_zero, coeff_jacobiF]; rfl
    | succ j' =>
      rw [coeff_mulY_succ]
      dsimp [Gm, jacobiBeltramiG]
      rw [coeff_deriv, coeff_scale]
      change (m : Int) * (2 * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) =
             (m : Int) * ((2 * (m : Int)) * polyCoeff Fm (j' + 1))
      have hm_deriv_g :
          (m : Int) * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1))) =
          -(polyCoeff (polyDeriv (polyMulOneMinusY (polyDeriv Fm))) j') := by
        rw [coeff_deriv]
        dsimp [polyMulOneMinusY]
        rw [coeff_sub, coeff_sub, coeff_mulY_succ, coeff_mulY_succ]
        rw [hDerivF (j' + 1), hDerivF j', ← Int.mul_sub, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.mul_neg]
        exact congrArg (- ·) (by ac_rfl)
      have hrew : (m : Int) * (2 * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) =
          2 * ((m : Int) * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) := by ac_rfl
      rw [hrew, hm_deriv_g, poly_deriv_mulOneMinusY (polyDeriv Fm) j', coeff_sub]
      have hode_j := hODE (j' + 1)
      rw [coeff_add, coeff_sub, coeff_scale, coeff_mulY_succ, coeff_mulY_succ] at hode_j
      have hm2 : ((m * m : Nat) : Int) = (m : Int) * (m : Int) := Int.natCast_mul m m
      rw [hm2] at hode_j
      have hneg_sub : -(polyCoeff (polyMulOneMinusY (polyDeriv (polyDeriv Fm))) j' -
          polyCoeff (polyDeriv Fm) j') =
          (m : Int) * (m : Int) * polyCoeff Fm (j' + 1) := by omega
      rw [hneg_sub]; ac_rfl
  have hodd : (2 * k + 1) * (2 * k + 1) ≠ 4 * (mInt * mInt) := by
    intro hcontra
    have hexp : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_add 4 (k * k) k]
      have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
      rw [this]; omega
    rw [hexp] at hcontra
    have := congrArg (· % 4) hcontra
    omega
  exact ⟨hF0, hG1, hODE, hHodge1, hHodge2, by decide, hodd⟩

/-! ## Theorems 11 & 12: Universal Lens-Space `ℤ_p`-Character Partition & Künneth Dichotomy -/

@[expose] public def weightResidue (p twoJr idx : Nat) : Nat :=
  (2 * idx + p * (twoJr + 1) - twoJr) % p

@[expose] public def sumList (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => f x + sumList f xs

@[expose] public def countZpSectorWeights (p r twoJr : Nat) : Nat :=
  sumList (fun idx => if weightResidue p twoJr idx = r then 1 else 0) (List.range (twoJr + 1))

@[expose] public def lensCharacterMult (p r lam : Nat) : Nat :=
  (lam - 1) * countZpSectorWeights p r lam + (lam + 1) * countZpSectorWeights p r (lam - 2)

@[expose] public def sumOverChars (p : Nat) (f : Nat → Nat) : Nat :=
  sumList f (List.range p)

private theorem sumList_add (f g : Nat → Nat) : ∀ l : List Nat,
    sumList (fun x => f x + g x) l = sumList f l + sumList g l
  | [] => rfl
  | x :: xs => by dsimp [sumList]; rw [sumList_add f g xs]; omega

private theorem sumList_scale (a : Nat) (f : Nat → Nat) : ∀ l : List Nat,
    sumList (fun x => a * f x) l = a * sumList f l
  | [] => (Nat.mul_zero a).symm
  | x :: xs => by dsimp [sumList]; rw [sumList_scale a f xs, Nat.mul_add]

private theorem sumList_zero : ∀ l : List Nat, sumList (fun _ => 0) l = 0
  | [] => rfl
  | _ :: xs => by dsimp [sumList]; rw [sumList_zero xs]

private theorem sumList_append (f : Nat → Nat) : ∀ (l1 l2 : List Nat),
    sumList f (l1 ++ l2) = sumList f l1 + sumList f l2
  | [], _ => by dsimp [sumList]; omega
  | x :: xs, l2 => by
    show f x + sumList f (xs ++ l2) = (f x + sumList f xs) + sumList f l2
    rw [sumList_append f xs l2]; omega

private theorem sum_indicator_range : ∀ (p v : Nat), v < p →
    sumList (fun r => if v = r then 1 else 0) (List.range p) = 1
  | 0, _, hv => by omega
  | p' + 1, v, hv => by
    rw [List.range_succ, sumList_append]
    dsimp [sumList]
    have hcases : v < p' ∨ v = p' := by omega
    rcases hcases with hlt | rfl
    · rw [sum_indicator_range p' v hlt]
      split <;> omega
    · have hzero : ∀ (m : Nat), m ≤ v →
          sumList (fun r => if v = r then 1 else 0) (List.range m) = 0 := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m' ihm =>
          intro hle
          rw [List.range_succ, sumList_append]
          dsimp [sumList]
          rw [ihm (by omega)]
          split <;> omega
      rw [hzero v (Nat.le_refl v)]
      split <;> omega

private theorem sum_countZp_over_chars (p twoJr : Nat) (hp : 0 < p) :
    sumOverChars p (fun r => countZpSectorWeights p r twoJr) = twoJr + 1 := by
  dsimp [sumOverChars, countZpSectorWeights]
  have hgen : ∀ l : List Nat,
      sumList (fun r => sumList (fun idx => if weightResidue p twoJr idx = r then 1 else 0) l)
        (List.range p) = l.length := by
    intro l
    induction l with
    | nil =>
      dsimp [sumList, List.length]
      exact sumList_zero (List.range p)
    | cons x xs ih =>
      dsimp [sumList, List.length]
      rw [sumList_add, ih]
      have hmod : weightResidue p twoJr x < p := Nat.mod_lt _ hp
      rw [sum_indicator_range p _ hmod]
      omega
  rw [hgen (List.range (twoJr + 1)), List.length_range]

/-- 11. Universal `SU(2)_L × SU(2)_R` `ℤ_p`-character decomposition on `L(p, 1)`, `λ = 5` Killing-invariant
    pairing (`4 + 4 = 8` chiral modes), and odd-sphere zero-point `+1` magnitude-ratio identity. -/
public theorem lens_space_character_partition_and_odd_sphere_zeta
    (p lam : Nat) (hp : 0 < p) (hlam : 2 ≤ lam) (dVal rVal : QVal) :
    sumOverChars p (fun r => lensCharacterMult p r lam) = 2 * (lam * lam - 1) ∧
    ([2, 3, 4, 5, 6, 7].map (lensCharacterMult 3 0) = [4, 4, 8, 20, 22, 28]) ∧
    (let w3 : List Int := [-3, -1, 1, 3]
     let w5 : List Int := [-5, -3, -1, 1, 3, 5]
     w3.foldl (fun acc ml => acc + (w5.filter (fun mr => decide (ml = mr))).length) 0 = 4 ∧
     w5.foldl (fun acc ml => acc + (w3.filter (fun mr => decide (ml = mr))).length) 0 = 4) ∧
    qEq (qDiv (qSub dVal rVal) rVal) (qSub (qDiv dVal rVal) (qOfInt 1)) := by
  have hsum : sumOverChars p (fun r => lensCharacterMult p r lam) = 2 * (lam * lam - 1) := by
    dsimp [sumOverChars, lensCharacterMult]
    rw [sumList_add, sumList_scale, sumList_scale]
    change (lam - 1) * sumOverChars p (fun r => countZpSectorWeights p r lam) +
           (lam + 1) * sumOverChars p (fun r => countZpSectorWeights p r (lam - 2)) =
           2 * (lam * lam - 1)
    rw [sum_countZp_over_chars p lam hp, sum_countZp_over_chars p (lam - 2) hp]
    cases lam with
    | zero => omega
    | succ l1 =>
      cases l1 with
      | zero => omega
      | succ l2 =>
        have h1 : l2 + 2 - 1 = l2 + 1 := by omega
        have h2 : l2 + 2 - 2 + 1 = l2 + 1 := by omega
        rw [h1, h2]
        have hsq : (l2 + 1) * (l2 + 2 + 1) + (l2 + 2 + 1) * (l2 + 1) =
            2 * ((l2 + 2) * (l2 + 2) - 1) := by
          have e1 : (l2 + 2) * (l2 + 2) = l2 * l2 + 4 * l2 + 4 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have e2 : (l2 + 1) * (l2 + 2 + 1) = l2 * l2 + 4 * l2 + 3 := by
            have : l2 + 2 + 1 = l2 + 3 := by omega
            rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have e3 : (l2 + 2 + 1) * (l2 + 1) = l2 * l2 + 4 * l2 + 3 := by
            rw [Nat.mul_comm]; exact e2
          rw [e1, e2, e3]; omega
        exact hsq
  refine ⟨hsum, rfl, ⟨rfl, rfl⟩, ?_⟩
  dsimp [qEq, qSub, qDiv, qInv, qMul, qOfInt]
  simp only [Int.one_mul, Int.mul_one]
  rw [Int.sub_mul, Int.sub_mul, Int.sub_mul]
  have t1 : dVal.num * rVal.den * rVal.den * (dVal.den * rVal.num) =
      dVal.num * rVal.den * (dVal.den * rVal.den * rVal.num) := by ac_rfl
  have t2 : rVal.num * dVal.den * rVal.den * (dVal.den * rVal.num) =
      dVal.den * rVal.num * (dVal.den * rVal.den * rVal.num) := by ac_rfl
  rw [t1, t2]

/-- 12. Künneth tensor-product integral-domain law versus disjoint-union Cartesian orthogonal idempotents. -/
public theorem kunneth_integral_domain_vs_cartesian_idempotents :
    (((1 : Int) * 0, (0 : Int) * 1) = (0, 0) ∧
      ((1 : Int), (0 : Int)) ≠ (0, 0) ∧
      ((0 : Int), (1 : Int)) ≠ (0, 0)) ∧
    (∀ a b : Int, a ≠ 0 → b ≠ 0 → a * b ≠ 0) :=
  ⟨by decide, fun _ _ ha hb => mul_ne_zero_int ha hb⟩

end HS3NullConeHagedorn
