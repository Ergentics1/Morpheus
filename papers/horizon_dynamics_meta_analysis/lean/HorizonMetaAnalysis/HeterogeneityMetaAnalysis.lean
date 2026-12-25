/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.ConstructiveQVal

/-!
# Cochran–Lagrange Pairwise Heterogeneity, DerSimonian–Laird Shrinkage, & Stratified ANOVA

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) formalization of Theorems 10–12 for `HorizonMetaAnalysis`.
-/

namespace HorizonMetaAnalysis

/-! ## Theorem 10: Cancellation-Free Lagrange–Cochran Pairwise Heterogeneity & `C > 0` -/

/-- Weighted study sum of weights `W = ∑ w_i`. -/
public def metaWeightSum : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: rest => w + metaWeightSum rest

/-- Weighted effect sum `S_y = ∑ w_i y_i`. -/
public def metaWeightedEffectSum : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: rest => w * y + metaWeightedEffectSum rest

/-- Weighted squared-effect sum `S_{yy} = ∑ w_i y_i²`. -/
public def metaWeightedSqSum : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: rest => w * (y * y) + metaWeightedSqSum rest

/-- Sum of squared study weights `S₂ = ∑ w_i²`. -/
public def metaWeightSqSum : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: rest => w * w + metaWeightSqSum rest

/-- Cleared quadratic objective `∑ w_i (W₀ y_i - m)²` for arbitrary scale `W₀` and center `m`. -/
public def metaQuadLoss (w0 m : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: rest => w * ((w0 * y - m) * (w0 * y - m)) + metaQuadLoss w0 m rest

/-- Pairwise sum against a single study `(w₀, y₀)`: `∑_j w₀ w_j (y₀ - y_j)²`. -/
public def metaPairRow (w0 y0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: rest => w0 * w * ((y0 - y) * (y0 - y)) + metaPairRow w0 y0 rest

/-- Full double pairwise sum `∑_i ∑_j w_i w_j (y_i - y_j)²`. -/
public def metaPairwiseDoubleSum (allStudies : List (Int × Int)) : List (Int × Int) → Int
  | [] => 0
  | (w, y) :: rest => metaPairRow w y allStudies + metaPairwiseDoubleSum allStudies rest

/-- Shift every effect measurement by a constant offset `c`: `(w_i, y_i + c)`. -/
public def shiftStudies (c : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (w, y) :: rest => (w, y + c) :: shiftStudies c rest

private theorem metaQuadLoss_expand (w0 m : Int) :
    ∀ studies : List (Int × Int),
      metaQuadLoss w0 m studies =
      (w0 * w0) * metaWeightedSqSum studies -
        2 * w0 * m * metaWeightedEffectSum studies +
        (m * m) * metaWeightSum studies
  | [] => by dsimp [metaQuadLoss, metaWeightedSqSum, metaWeightedEffectSum, metaWeightSum]; omega
  | (w, y) :: rest => by
    dsimp [metaQuadLoss, metaWeightedSqSum, metaWeightedEffectSum, metaWeightSum]
    rw [metaQuadLoss_expand w0 m rest]
    have hsq :
        w * ((w0 * y - m) * (w0 * y - m)) =
        (w0 * w0) * (w * (y * y)) - 2 * w0 * m * (w * y) + (m * m) * w := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : w * (w0 * y * (w0 * y)) = (w0 * w0) * (w * (y * y)) := by ac_rfl
      have a2 : w * (w0 * y * m) = w0 * m * (w * y) := by ac_rfl
      have a3 : w * (m * (w0 * y)) = w0 * m * (w * y) := by ac_rfl
      have a4 : w * (m * m) = (m * m) * w := by ac_rfl
      rw [a1, a2, a3, a4]
      have a5 : 2 * w0 * m * (w * y) = w0 * m * (w * y) + w0 * m * (w * y) := by
        have : 2 * w0 = w0 + w0 := by omega
        rw [this, Int.add_mul, Int.add_mul]
      rw [a5]
      omega
    rw [hsq, Int.mul_add (w0 * w0), Int.mul_add (2 * w0 * m), Int.mul_add (m * m)]
    omega

private theorem metaPairRow_expand (w0 y0 : Int) :
    ∀ studies : List (Int × Int),
      metaPairRow w0 y0 studies =
      w0 * (y0 * y0) * metaWeightSum studies -
        2 * w0 * y0 * metaWeightedEffectSum studies +
        w0 * metaWeightedSqSum studies
  | [] => by dsimp [metaPairRow, metaWeightSum, metaWeightedEffectSum, metaWeightedSqSum]; omega
  | (w, y) :: rest => by
    dsimp [metaPairRow, metaWeightSum, metaWeightedEffectSum, metaWeightedSqSum]
    rw [metaPairRow_expand w0 y0 rest]
    have hsq :
        w0 * w * ((y0 - y) * (y0 - y)) =
        w0 * (y0 * y0) * w - 2 * w0 * y0 * (w * y) + w0 * (w * (y * y)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : w0 * w * (y0 * y0) = w0 * (y0 * y0) * w := by ac_rfl
      have a2 : w0 * w * (y0 * y) = w0 * y0 * (w * y) := by ac_rfl
      have a3 : w0 * w * (y * y0) = w0 * y0 * (w * y) := by ac_rfl
      have a4 : w0 * w * (y * y) = w0 * (w * (y * y)) := by ac_rfl
      rw [a1, a2, a3, a4]
      have a5 : 2 * w0 * y0 * (w * y) = w0 * y0 * (w * y) + w0 * y0 * (w * y) := by
        have : 2 * w0 = w0 + w0 := by omega
        rw [this, Int.add_mul, Int.add_mul]
      rw [a5]
      omega
    rw [hsq, Int.mul_add (w0 * (y0 * y0)), Int.mul_add (2 * w0 * y0), Int.mul_add w0]
    omega

private theorem metaPairwiseDoubleSum_outer (allStudies : List (Int × Int)) :
    ∀ sub : List (Int × Int),
      metaPairwiseDoubleSum allStudies sub =
      metaWeightedSqSum sub * metaWeightSum allStudies -
        2 * metaWeightedEffectSum sub * metaWeightedEffectSum allStudies +
        metaWeightSum sub * metaWeightedSqSum allStudies
  | [] => by dsimp [metaPairwiseDoubleSum, metaWeightedSqSum, metaWeightedEffectSum, metaWeightSum]; omega
  | (w, y) :: rest => by
    dsimp [metaPairwiseDoubleSum, metaWeightedSqSum, metaWeightedEffectSum, metaWeightSum]
    rw [metaPairRow_expand w y allStudies, metaPairwiseDoubleSum_outer allStudies rest]
    have e1 : (w * (y * y) + metaWeightedSqSum rest) * metaWeightSum allStudies =
        w * (y * y) * metaWeightSum allStudies + metaWeightedSqSum rest * metaWeightSum allStudies :=
      Int.add_mul _ _ _
    have e2 : 2 * (w * y + metaWeightedEffectSum rest) * metaWeightedEffectSum allStudies =
        2 * w * y * metaWeightedEffectSum allStudies +
          2 * metaWeightedEffectSum rest * metaWeightedEffectSum allStudies := by
      rw [Int.mul_add 2, Int.add_mul]
      have : 2 * (w * y) = 2 * w * y := by ac_rfl
      rw [this]
    have e3 : (w + metaWeightSum rest) * metaWeightedSqSum allStudies =
        w * metaWeightedSqSum allStudies + metaWeightSum rest * metaWeightedSqSum allStudies :=
      Int.add_mul _ _ _
    rw [e1, e2, e3]
    omega

private theorem metaPairRow_shift (c w0 y0 : Int) :
    ∀ studies : List (Int × Int),
      metaPairRow w0 (y0 + c) (shiftStudies c studies) = metaPairRow w0 y0 studies
  | [] => rfl
  | (w, y) :: rest => by
    dsimp [shiftStudies, metaPairRow]
    rw [metaPairRow_shift c w0 y0 rest]
    have hdiff : (y0 + c) - (y + c) = y0 - y := by omega
    rw [hdiff]

private theorem metaPairwise_shift_aux (c : Int) (allStudies : List (Int × Int)) :
    ∀ sub : List (Int × Int),
      metaPairwiseDoubleSum (shiftStudies c allStudies) (shiftStudies c sub) =
      metaPairwiseDoubleSum allStudies sub
  | [] => rfl
  | (w, y) :: rest => by
    dsimp [shiftStudies, metaPairwiseDoubleSum]
    rw [metaPairRow_shift c w y allStudies, metaPairwise_shift_aux c allStudies rest]

private theorem metaPairRow_nonneg (w0 y0 : Int) (hw0 : 0 ≤ w0) :
    ∀ studies : List (Int × Int),
      (∀ p ∈ studies, 0 ≤ p.1) → 0 ≤ metaPairRow w0 y0 studies
  | [], _ => by dsimp [metaPairRow]; omega
  | (w, y) :: rest, hpos => by
    dsimp [metaPairRow]
    have hw : 0 ≤ w := hpos (w, y) (List.Mem.head rest)
    have hrest : 0 ≤ metaPairRow w0 y0 rest :=
      metaPairRow_nonneg w0 y0 hw0 rest (fun p hp => hpos p (List.Mem.tail (w, y) hp))
    have hww : 0 ≤ w0 * w := Int.mul_nonneg hw0 hw
    have hsq : 0 ≤ (y0 - y) * (y0 - y) := sq_nonneg_int (y0 - y)
    have hterm : 0 ≤ w0 * w * ((y0 - y) * (y0 - y)) := Int.mul_nonneg hww hsq
    omega

private theorem metaPairwise_nonneg_aux (allStudies : List (Int × Int))
    (hall : ∀ p ∈ allStudies, 0 ≤ p.1) :
    ∀ sub : List (Int × Int),
      (∀ p ∈ sub, 0 ≤ p.1) → 0 ≤ metaPairwiseDoubleSum allStudies sub
  | [], _ => by dsimp [metaPairwiseDoubleSum]; omega
  | (w, y) :: rest, hsub => by
    dsimp [metaPairwiseDoubleSum]
    have hw : 0 ≤ w := hsub (w, y) (List.Mem.head rest)
    have hr1 : 0 ≤ metaPairRow w y allStudies := metaPairRow_nonneg w y hw allStudies hall
    have hr2 : 0 ≤ metaPairwiseDoubleSum allStudies rest :=
      metaPairwise_nonneg_aux allStudies hall rest (fun p hp => hsub p (List.Mem.tail (w, y) hp))
    omega

private theorem weightSum_nonneg :
    ∀ studies : List (Int × Int), (∀ p ∈ studies, 0 ≤ p.1) → 0 ≤ metaWeightSum studies
  | [], _ => by decide
  | (w, y) :: rest, hpos => by
    dsimp [metaWeightSum]
    have hw : 0 ≤ w := hpos (w, y) (List.Mem.head rest)
    have hr : 0 ≤ metaWeightSum rest :=
      weightSum_nonneg rest (fun p hp => hpos p (List.Mem.tail (w, y) hp))
    omega

private theorem weightSq_gap_nonneg :
    ∀ studies : List (Int × Int),
      (∀ p ∈ studies, 0 ≤ p.1) →
      metaWeightSqSum studies ≤ metaWeightSum studies * metaWeightSum studies
  | [], _ => by decide
  | (w, y) :: rest, hpos => by
    dsimp [metaWeightSqSum, metaWeightSum]
    have hw : 0 ≤ w := hpos (w, y) (List.Mem.head rest)
    have hrest_pos : ∀ p ∈ rest, 0 ≤ p.1 := fun p hp => hpos p (List.Mem.tail (w, y) hp)
    have ih := weightSq_gap_nonneg rest hrest_pos
    have hwr : 0 ≤ metaWeightSum rest := weightSum_nonneg rest hrest_pos
    have hcross : 0 ≤ w * metaWeightSum rest := Int.mul_nonneg hw hwr
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (metaWeightSum rest) w]
    omega

/-- Theorem 10: Universal Gauss–Markov optimality, cancellation-free & shift-invariant
    Lagrange–Cochran pairwise heterogeneity identity, first-order pairwise input-quantization
    perturbation law (`c` cancels identically before squaring), and Cauchy–Lagrange `W² - S₂ > 0`. -/
public theorem cochran_lagrange_pairwise_heterogeneity_theorem
    (studies : List (Int × Int)) (m c : Int)
    (w1 y1 w2 y2 ei ej : Int) (rest : List (Int × Int)) :
    let W := metaWeightSum studies
    let Sy := metaWeightedEffectSum studies
    let Syy := metaWeightedSqSum studies
    (metaQuadLoss W m studies - metaQuadLoss W Sy studies = W * ((m - Sy) * (m - Sy))) ∧
    (metaQuadLoss W Sy studies = W * (W * Syy - Sy * Sy)) ∧
    (2 * (W * Syy - Sy * Sy) = metaPairwiseDoubleSum studies studies) ∧
    (metaPairwiseDoubleSum (shiftStudies c studies) (shiftStudies c studies) =
      metaPairwiseDoubleSum studies studies) ∧
    (((y1 + c + ei) - (y2 + c + ej)) * ((y1 + c + ei) - (y2 + c + ej)) -
      (y1 - y2) * (y1 - y2) =
      2 * (y1 - y2) * (ei - ej) + (ei - ej) * (ei - ej)) ∧
    ((∀ p ∈ studies, 0 ≤ p.1) → 0 ≤ metaPairwiseDoubleSum studies studies) ∧
    (0 < w1 → 0 < w2 → (∀ p ∈ rest, 0 ≤ p.1) →
      let s2list := (w1, y1) :: (w2, y2) :: rest
      2 * (w1 * w2) ≤ metaWeightSum s2list * metaWeightSum s2list - metaWeightSqSum s2list ∧
      0 < metaWeightSum s2list * metaWeightSum s2list - metaWeightSqSum s2list) := by
  intro W Sy Syy
  have hL_m := metaQuadLoss_expand W m studies
  have hL_Sy := metaQuadLoss_expand W Sy studies
  have hOpt : metaQuadLoss W m studies - metaQuadLoss W Sy studies = W * ((m - Sy) * (m - Sy)) := by
    rw [hL_m, hL_Sy]
    change (W * W) * Syy - 2 * W * m * Sy + (m * m) * W -
           ((W * W) * Syy - 2 * W * Sy * Sy + (Sy * Sy) * W) =
           W * ((m - Sy) * (m - Sy))
    have h1 : 2 * W * m * Sy = W * (2 * (m * Sy)) := by ac_rfl
    have h2 : 2 * W * Sy * Sy = W * (2 * (Sy * Sy)) := by ac_rfl
    have h3 : (m * m) * W = W * (m * m) := by ac_rfl
    have h4 : (Sy * Sy) * W = W * (Sy * Sy) := by ac_rfl
    have h5 : W * ((m - Sy) * (m - Sy)) =
        W * (m * m) - W * (2 * (m * Sy)) + W * (Sy * Sy) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have c1 : Sy * m = m * Sy := Int.mul_comm _ _
      have c2 : W * (2 * (m * Sy)) = W * (m * Sy) + W * (m * Sy) := by
        have : 2 * (m * Sy) = m * Sy + m * Sy := by omega
        rw [this, Int.mul_add]
      rw [c1, c2]
      omega
    have h2_double : W * (2 * (Sy * Sy)) = W * (Sy * Sy) + W * (Sy * Sy) := by
      have : 2 * (Sy * Sy) = Sy * Sy + Sy * Sy := by omega
      rw [this, Int.mul_add]
    rw [h1, h2, h3, h4, h5, h2_double]
    omega
  have hQuadSy : metaQuadLoss W Sy studies = W * (W * Syy - Sy * Sy) := by
    rw [hL_Sy]
    change (W * W) * Syy - 2 * W * Sy * Sy + (Sy * Sy) * W = W * (W * Syy - Sy * Sy)
    rw [Int.mul_sub]
    have a1 : (W * W) * Syy = W * (W * Syy) := by ac_rfl
    have a2 : 2 * W * Sy * Sy = 2 * (W * (Sy * Sy)) := by ac_rfl
    have a3 : (Sy * Sy) * W = W * (Sy * Sy) := by ac_rfl
    rw [a1, a2, a3]
    omega
  have hPair : 2 * (W * Syy - Sy * Sy) = metaPairwiseDoubleSum studies studies := by
    rw [metaPairwiseDoubleSum_outer studies studies]
    change 2 * (W * Syy - Sy * Sy) = Syy * W - 2 * Sy * Sy + W * Syy
    have a1 : Syy * W = W * Syy := Int.mul_comm _ _
    have a2 : 2 * Sy * Sy = 2 * (Sy * Sy) := by ac_rfl
    rw [a1, a2]
    omega
  have hQuant :
      ((y1 + c + ei) - (y2 + c + ej)) * ((y1 + c + ei) - (y2 + c + ej)) -
        (y1 - y2) * (y1 - y2) =
      2 * (y1 - y2) * (ei - ej) + (ei - ej) * (ei - ej) := by
    have hcancel : (y1 + c + ei) - (y2 + c + ej) = (y1 - y2) + (ei - ej) := by omega
    rw [hcancel]
    let dy := y1 - y2
    let de := ei - ej
    change (dy + de) * (dy + de) - dy * dy = 2 * dy * de + de * de
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm de dy]
    have h2 : 2 * dy * de = dy * de + dy * de := by
      have : 2 * dy = dy + dy := by omega
      rw [this, Int.add_mul]
    rw [h2]
    omega
  refine ⟨hOpt, hQuadSy, hPair, metaPairwise_shift_aux c studies studies, hQuant,
          fun hpos => metaPairwise_nonneg_aux studies hpos studies hpos, ?_⟩
  intro hw1 hw2 hrest
  dsimp [metaWeightSum, metaWeightSqSum]
  let wr := metaWeightSum rest
  let sr := metaWeightSqSum rest
  have hgap : sr ≤ wr * wr := weightSq_gap_nonneg rest hrest
  have hwr_nn : 0 ≤ wr := weightSum_nonneg rest hrest
  have hc1 : 0 ≤ w1 * wr := Int.mul_nonneg (by omega) hwr_nn
  have hc2 : 0 ≤ w2 * wr := Int.mul_nonneg (by omega) hwr_nn
  have hw12 : 0 < w1 * w2 := Int.mul_pos hw1 hw2
  change 2 * (w1 * w2) ≤ (w1 + (w2 + wr)) * (w1 + (w2 + wr)) - (w1 * w1 + (w2 * w2 + sr)) ∧
         0 < (w1 + (w2 + wr)) * (w1 + (w2 + wr)) - (w1 * w1 + (w2 * w2 + sr))
  have hexp :
      (w1 + (w2 + wr)) * (w1 + (w2 + wr)) =
      w1 * w1 + w2 * w2 + wr * wr + 2 * (w1 * w2) + 2 * (w1 * wr) + 2 * (w2 * wr) := by
    rw [Int.add_mul, Int.mul_add w1, Int.mul_add w1,
        Int.add_mul w2 wr, Int.mul_add w2, Int.mul_add w2, Int.mul_add wr, Int.mul_add wr]
    have b1 : w2 * w1 = w1 * w2 := Int.mul_comm _ _
    have b2 : wr * w1 = w1 * wr := Int.mul_comm _ _
    have b3 : wr * w2 = w2 * wr := Int.mul_comm _ _
    rw [b1, b2, b3]
    omega
  rw [hexp]
  constructor <;> omega

/-! ## Theorem 11: DerSimonian–Laird `τ̂_DL²`, Higgins–Thompson `I²`, & Weight Shrinkage -/

@[expose] public def dlTauSq (qStat df cScale : QVal) : QVal :=
  qDiv (qSub qStat df) cScale

@[expose] public def higginsISq (qStat df : QVal) : QVal :=
  qDiv (qSub qStat df) qStat

/-- Theorem 11: Whenever `0 < df < Q` and `C > 0` over constructive `QVal` (`PosDen`),
    `0 < I² < 1`, `τ̂_DL² = (df / C) · (I² / (1 - I²))`, and random-effects weights satisfy
    `1 < w_b*(τ²) / w_a*(τ²) < w_b / w_a` whenever `0 < w_a < w_b` and `τ² > 0`. -/
public theorem dersimonian_laird_higgins_bijection_and_shrinkage
    (qStat df cScale : QVal)
    (hqd : qPosDen qStat) (hdfd : qPosDen df) (hcd : qPosDen cScale)
    (hdfPos : qPos df) (hcdPos : qPos cScale) (hGt : qLt df qStat)
    (wa wb tn td : Int) :
    qLt (qOfInt 0) (higginsISq qStat df) ∧
    qLt (higginsISq qStat df) (qOfInt 1) ∧
    qEq (dlTauSq qStat df cScale)
        (qMul (qDiv df cScale)
              (qDiv (higginsISq qStat df) (qSub (qOfInt 1) (higginsISq qStat df)))) ∧
    (0 < wa → wa < wb → 0 < tn → 0 < td →
      wa * (td + tn * wb) < wb * (td + tn * wa) ∧
      (wb * (td + tn * wa)) * wa < (wa * (td + tn * wb)) * wb) := by
  dsimp [qPosDen, qPos, qLt, qSub, qOfInt] at hqd hdfd hcd hdfPos hcdPos hGt
  have hdf_num : 0 < df.num := by
    by_cases h : 0 < df.num
    · exact h
    · have : df.num * df.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  have hdiff_pos : 0 < qStat.num * df.den - df.num * qStat.den := by
    have hqd_df : 0 < qStat.den * df.den := Int.mul_pos hqd hdfd
    by_cases h : 0 < qStat.num * df.den - df.num * qStat.den
    · exact h
    · have : (qStat.num * df.den - df.num * qStat.den) * (qStat.den * df.den) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  have hq_num : 0 < qStat.num := by
    have h1 : 0 < df.num * qStat.den := Int.mul_pos hdf_num hqd
    have h2 : 0 < qStat.num * df.den := by omega
    by_cases h : 0 < qStat.num
    · exact h
    · have : qStat.num * df.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [higginsISq, qLt, qPos, qSub, qDiv, qInv, qMul, qOfInt]
    simp only [Int.zero_mul, Int.mul_one, Int.sub_zero]
    have hd1 : 0 < (qStat.num * df.den - df.num * qStat.den) * qStat.den :=
      Int.mul_pos hdiff_pos hqd
    have hd2 : 0 < qStat.den * df.den * qStat.num :=
      Int.mul_pos (Int.mul_pos hqd hdfd) hq_num
    exact Int.mul_pos hd1 hd2
  · dsimp [higginsISq, qLt, qPos, qSub, qDiv, qInv, qMul, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have hnum_simp :
        qStat.den * df.den * qStat.num -
          (qStat.num * df.den - df.num * qStat.den) * qStat.den =
        df.num * (qStat.den * qStat.den) := by
      rw [Int.sub_mul]
      have e1 : qStat.den * df.den * qStat.num = qStat.num * df.den * qStat.den := by ac_rfl
      have e2 : df.num * qStat.den * qStat.den = df.num * (qStat.den * qStat.den) := by ac_rfl
      rw [e1, e2]
      omega
    rw [hnum_simp]
    have hp1 : 0 < df.num * (qStat.den * qStat.den) :=
      Int.mul_pos hdf_num (Int.mul_pos hqd hqd)
    have hp2 : 0 < qStat.den * df.den * qStat.num :=
      Int.mul_pos (Int.mul_pos hqd hdfd) hq_num
    exact Int.mul_pos hp1 hp2
  · have hvQ : qValid qStat := by dsimp [qValid]; omega
    have hvDf : qValid df := by dsimp [qValid]; omega
    have hvC : qValid cScale := by dsimp [qValid]; omega
    have hqn_nz : qStat.num ≠ 0 := by omega
    have hdn_nz : df.num ≠ 0 := by omega
    have hcn_nz : cScale.num ≠ 0 := by
      by_cases h : cScale.num = 0
      · rw [h, Int.zero_mul] at hcdPos; omega
      · exact h
    have hOneMinus : qEq (qSub (qOfInt 1) (higginsISq qStat df)) (qDiv df qStat) := by
      dsimp [higginsISq, qEq, qSub, qDiv, qInv, qMul, qOfInt]
      simp only [Int.one_mul, Int.mul_one]
      have hnum :
          qStat.den * df.den * qStat.num -
            (qStat.num * df.den - df.num * qStat.den) * qStat.den =
          df.num * (qStat.den * qStat.den) := by
        rw [Int.sub_mul]
        have e1 : qStat.den * df.den * qStat.num = qStat.num * df.den * qStat.den := by ac_rfl
        have e2 : df.num * qStat.den * qStat.den = df.num * (qStat.den * qStat.den) := by ac_rfl
        rw [e1, e2]
        omega
      rw [hnum]
      ac_rfl
    have hOdds :
        qEq (qDiv (higginsISq qStat df) (qSub (qOfInt 1) (higginsISq qStat df)))
            (qDiv (higginsISq qStat df) (qDiv df qStat)) :=
      qEq_div (qEq_refl _) hOneMinus
    have hProd1 :
        qEq (qMul (qDiv df cScale)
                  (qDiv (higginsISq qStat df) (qSub (qOfInt 1) (higginsISq qStat df))))
            (qMul (qDiv df cScale)
                  (qDiv (higginsISq qStat df) (qDiv df qStat))) :=
      qEq_mul (qEq_refl _) hOdds
    have hvI : qValid (higginsISq qStat df) :=
      valid_div (valid_sub hvQ hvDf) hqn_nz
    have hvDfOverQ : qValid (qDiv df qStat) := valid_div hvDf hqn_nz
    have hdfOverQ_num : (qDiv df qStat).num ≠ 0 :=
      mul_ne_zero_int hdn_nz hvQ
    have hvMid :
        qValid (qMul (qDiv df cScale) (qDiv (higginsISq qStat df) (qDiv df qStat))) :=
      valid_mul (valid_div hvDf hcn_nz) (valid_div hvI hdfOverQ_num)
    apply qEq_symm
    apply qEq_trans hvMid hProd1
    dsimp [dlTauSq, higginsISq, qEq, qMul, qDiv, qInv, qSub]
    ac_rfl
  · intro hwa hlt htn htd
    constructor
    · rw [Int.mul_add, Int.mul_add]
      have hsame : wa * (tn * wb) = wb * (tn * wa) := by ac_rfl
      rw [hsame]
      have htd_lt : wa * td < wb * td := Int.mul_lt_mul_of_pos_right hlt htd
      omega
    · have hwab : 0 < wa * wb := Int.mul_pos hwa (by omega)
      have htn_lt : tn * wa < tn * wb := Int.mul_lt_mul_of_pos_left hlt htn
      have hsum_lt : td + tn * wa < td + tn * wb := by omega
      have hmul := Int.mul_lt_mul_of_pos_left hsum_lt hwab
      have l1 : (wb * (td + tn * wa)) * wa = (wa * wb) * (td + tn * wa) := by ac_rfl
      have l2 : (wa * (td + tn * wb)) * wb = (wa * wb) * (td + tn * wb) := by ac_rfl
      rw [l1, l2]
      exact hmul

/-! ## Theorem 12: Multi-Stratum ANOVA Heterogeneity Decomposition & Between-Stratum Bounds -/

public abbrev StratumTriple := Int × Int × Int

private theorem valid_ofInt (n : Int) : qValid (qOfInt n) := by
  dsimp [qValid, qOfInt]
  decide

private theorem qAdd_four_rearr (A B C D : QVal) :
    qEq (qAdd (qAdd A B) (qAdd C D)) (qAdd (qAdd A C) (qAdd B D)) := by
  have hnum : (qAdd (qAdd A B) (qAdd C D)).num = (qAdd (qAdd A C) (qAdd B D)).num := by
    dsimp [qAdd]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have t1 : A.num * B.den * (C.den * D.den) = A.num * C.den * (B.den * D.den) := by ac_rfl
    have t2 : B.num * A.den * (C.den * D.den) = B.num * D.den * (A.den * C.den) := by ac_rfl
    have t3 : C.num * D.den * (A.den * B.den) = C.num * A.den * (B.den * D.den) := by ac_rfl
    have t4 : D.num * C.den * (A.den * B.den) = D.num * B.den * (A.den * C.den) := by ac_rfl
    rw [t1, t2, t3, t4]
    omega
  have hden : (qAdd (qAdd A B) (qAdd C D)).den = (qAdd (qAdd A C) (qAdd B D)).den := by
    dsimp [qAdd]
    ac_rfl
  dsimp [qEq]
  rw [hnum, hden]

private theorem qAdd_sub_rearr (A M G : QVal) :
    qEq (qAdd A (qSub M G)) (qSub (qAdd A M) G) := by
  have hnum : (qAdd A (qSub M G)).num = (qSub (qAdd A M) G).num := by
    dsimp [qAdd, qSub]
    rw [Int.sub_mul, Int.add_mul]
    have t1 : A.num * (M.den * G.den) = A.num * M.den * G.den := by ac_rfl
    have t2 : M.num * G.den * A.den = M.num * A.den * G.den := by ac_rfl
    have t3 : G.num * M.den * A.den = G.num * (A.den * M.den) := by ac_rfl
    rw [t1, t2, t3]
    omega
  have hden : (qAdd A (qSub M G)).den = (qSub (qAdd A M) G).den := by
    dsimp [qAdd, qSub]
    ac_rfl
  dsimp [qEq]
  rw [hnum, hden]

public def strataGrandW : List StratumTriple → Int
  | [] => 0
  | (wg, _, _) :: rest => wg + strataGrandW rest

public def strataGrandSy : List StratumTriple → Int
  | [] => 0
  | (_, syg, _) :: rest => syg + strataGrandSy rest

public def strataGrandSyy : List StratumTriple → Int
  | [] => 0
  | (_, _, syyg) :: rest => syyg + strataGrandSyy rest

public def strataWithinQ : List StratumTriple → QVal
  | [] => qOfInt 0
  | (wg, syg, syyg) :: rest =>
    qAdd (qSub (qOfInt syyg) (qDiv (qOfInt (syg * syg)) (qOfInt wg)))
         (strataWithinQ rest)

public def strataMeanSqSum : List StratumTriple → QVal
  | [] => qOfInt 0
  | (wg, syg, _) :: rest =>
    qAdd (qDiv (qOfInt (syg * syg)) (qOfInt wg))
         (strataMeanSqSum rest)

@[expose] public def strataBetweenQ (strata : List StratumTriple) : QVal :=
  let W := strataGrandW strata
  let Sy := strataGrandSy strata
  qSub (strataMeanSqSum strata) (qDiv (qOfInt (Sy * Sy)) (qOfInt W))

@[expose] public def strataTotalQ (strata : List StratumTriple) : QVal :=
  let W := strataGrandW strata
  let Sy := strataGrandSy strata
  let Syy := strataGrandSyy strata
  qSub (qOfInt Syy) (qDiv (qOfInt (Sy * Sy)) (qOfInt W))

private theorem strataMeanSqSum_valid :
    ∀ strata : List StratumTriple,
      (∀ g ∈ strata, g.1 ≠ 0) → qValid (strataMeanSqSum strata)
  | [], _ => valid_ofInt 0
  | (wg, syg, syyg) :: rest, hnz => by
    dsimp [strataMeanSqSum]
    have hw : wg ≠ 0 := hnz (wg, syg, syyg) (List.Mem.head rest)
    apply valid_add
    · exact valid_div (valid_ofInt (syg * syg)) hw
    · exact strataMeanSqSum_valid rest (fun g hg => hnz g (List.Mem.tail (wg, syg, syyg) hg))

private theorem strataWithinQ_valid :
    ∀ strata : List StratumTriple,
      (∀ g ∈ strata, g.1 ≠ 0) → qValid (strataWithinQ strata)
  | [], _ => valid_ofInt 0
  | (wg, syg, syyg) :: rest, hnz => by
    dsimp [strataWithinQ]
    have hw : wg ≠ 0 := hnz (wg, syg, syyg) (List.Mem.head rest)
    apply valid_add
    · exact valid_sub (valid_ofInt syyg) (valid_div (valid_ofInt (syg * syg)) hw)
    · exact strataWithinQ_valid rest (fun g hg => hnz g (List.Mem.tail (wg, syg, syyg) hg))

private theorem strataWithin_plus_MeanSq :
    ∀ strata : List StratumTriple,
      (∀ g ∈ strata, g.1 ≠ 0) →
      qEq (qAdd (strataWithinQ strata) (strataMeanSqSum strata))
          (qOfInt (strataGrandSyy strata))
  | [], _ => by decide
  | (wg, syg, syyg) :: rest, hnz => by
    dsimp [strataWithinQ, strataMeanSqSum, strataGrandSyy]
    have hw : wg ≠ 0 := hnz (wg, syg, syyg) (List.Mem.head rest)
    have hrest_nz : ∀ g ∈ rest, g.1 ≠ 0 :=
      fun g hg => hnz g (List.Mem.tail (wg, syg, syyg) hg)
    have ih := strataWithin_plus_MeanSq rest hrest_nz
    let A := qSub (qOfInt syyg) (qDiv (qOfInt (syg * syg)) (qOfInt wg))
    let B := strataWithinQ rest
    let C := qDiv (qOfInt (syg * syg)) (qOfInt wg)
    let D := strataMeanSqSum rest
    have hrearr : qEq (qAdd (qAdd A B) (qAdd C D)) (qAdd (qAdd A C) (qAdd B D)) :=
      qAdd_four_rearr A B C D
    have hAC : qEq (qAdd A C) (qOfInt syyg) := by
      dsimp [A, C, qEq, qAdd, qSub, qDiv, qInv, qMul, qOfInt]
      simp only [Int.one_mul, Int.mul_one]
      rw [Int.sub_mul]
      have c1 : syyg * wg * wg = syyg * (wg * wg) := by ac_rfl
      rw [c1]
      omega
    have hsumCong : qEq (qAdd (qAdd A C) (qAdd B D))
                        (qAdd (qOfInt syyg) (qOfInt (strataGrandSyy rest))) :=
      qEq_add hAC ih
    have hvC : qValid C := valid_div (valid_ofInt (syg * syg)) hw
    have hvA : qValid A := valid_sub (valid_ofInt syyg) hvC
    have hvD : qValid D := strataMeanSqSum_valid rest hrest_nz
    have hvB : qValid B := strataWithinQ_valid rest hrest_nz
    have hvMid1 : qValid (qAdd (qAdd A C) (qAdd B D)) :=
      valid_add (valid_add hvA hvC) (valid_add hvB hvD)
    have hStep := qEq_trans hvMid1 hrearr hsumCong
    have hvMid2 : qValid (qAdd (qOfInt syyg) (qOfInt (strataGrandSyy rest))) :=
      valid_add (valid_ofInt syyg) (valid_ofInt (strataGrandSyy rest))
    apply qEq_trans hvMid2 hStep
    dsimp [qEq, qAdd, qOfInt]
    omega

public def homogeneousStratum (muG : Int) : List Int → List (Int × Int)
  | [] => []
  | w :: ws => (w, muG) :: homogeneousStratum muG ws

private theorem homogeneous_pairRow_zero (muG w0 : Int) :
    ∀ ws : List Int, metaPairRow w0 muG (homogeneousStratum muG ws) = 0
  | [] => rfl
  | w :: ws => by
    dsimp [homogeneousStratum, metaPairRow]
    rw [homogeneous_pairRow_zero muG w0 ws]
    have : muG - muG = 0 := by omega
    rw [this]
    simp

private theorem homogeneous_pairwise_zero (muG : Int) (allWs : List Int) :
    ∀ subWs : List Int,
      metaPairwiseDoubleSum (homogeneousStratum muG allWs) (homogeneousStratum muG subWs) = 0
  | [] => rfl
  | w :: ws => by
    dsimp [homogeneousStratum, metaPairwiseDoubleSum]
    rw [homogeneous_pairRow_zero muG w allWs, homogeneous_pairwise_zero muG allWs ws]
    rfl

/-- Theorem 12: Universal multi-stratum meta-analytic ANOVA heterogeneity decomposition
    `Q_within + Q_between = Q_total`, exact vanishing `Q_within = 0` on homogeneous strata,
    and universal pairwise Lagrange–Cochran representation, shift invariance, and non-negativity
    of between-stratum heterogeneity over arbitrary stratum weight-mean pairs `(W_g, μ_g)`. -/
public theorem stratified_anova_heterogeneity_and_between_bounds
    (strata : List StratumTriple)
    (hStrataNz : ∀ g ∈ strata, g.1 ≠ 0)
    (hGrandNz : strataGrandW strata ≠ 0)
    (muG c : Int) (ws : List Int)
    (stratumMeans : List (Int × Int)) :
    let Wb := metaWeightSum stratumMeans
    let Syb := metaWeightedEffectSum stratumMeans
    let Syyb := metaWeightedSqSum stratumMeans
    qEq (qAdd (strataWithinQ strata) (strataBetweenQ strata))
        (strataTotalQ strata) ∧
    (metaPairwiseDoubleSum (homogeneousStratum muG ws) (homogeneousStratum muG ws) = 0) ∧
    (2 * (Wb * Syyb - Syb * Syb) = metaPairwiseDoubleSum stratumMeans stratumMeans) ∧
    (metaPairwiseDoubleSum (shiftStudies c stratumMeans) (shiftStudies c stratumMeans) =
      metaPairwiseDoubleSum stratumMeans stratumMeans) ∧
    ((∀ g ∈ stratumMeans, 0 ≤ g.1) → 0 ≤ metaPairwiseDoubleSum stratumMeans stratumMeans) := by
  intro Wb Syb Syyb
  have hBetweenPair : 2 * (Wb * Syyb - Syb * Syb) = metaPairwiseDoubleSum stratumMeans stratumMeans := by
    rw [metaPairwiseDoubleSum_outer stratumMeans stratumMeans]
    change 2 * (Wb * Syyb - Syb * Syb) = Syyb * Wb - 2 * Syb * Syb + Wb * Syyb
    have a1 : Syyb * Wb = Wb * Syyb := Int.mul_comm _ _
    have a2 : 2 * Syb * Syb = 2 * (Syb * Syb) := by ac_rfl
    rw [a1, a2]
    omega
  refine ⟨?_, homogeneous_pairwise_zero muG ws ws, hBetweenPair,
          metaPairwise_shift_aux c stratumMeans stratumMeans,
          fun hpos => metaPairwise_nonneg_aux stratumMeans hpos stratumMeans hpos⟩
  dsimp [strataBetweenQ, strataTotalQ]
  let W := strataGrandW strata
  let Sy := strataGrandSy strata
  let GTerm := qDiv (qOfInt (Sy * Sy)) (qOfInt W)
  let A := strataWithinQ strata
  let M := strataMeanSqSum strata
  have hrearr : qEq (qAdd A (qSub M GTerm)) (qSub (qAdd A M) GTerm) :=
    qAdd_sub_rearr A M GTerm
  have hAM := strataWithin_plus_MeanSq strata hStrataNz
  have hCong : qEq (qSub (qAdd A M) GTerm) (qSub (qOfInt (strataGrandSyy strata)) GTerm) :=
    qEq_sub hAM (qEq_refl _)
  have hvGTerm : qValid GTerm := valid_div (valid_ofInt (Sy * Sy)) hGrandNz
  have hvM : qValid M := strataMeanSqSum_valid strata hStrataNz
  have hvA : qValid A := strataWithinQ_valid strata hStrataNz
  have hvMid : qValid (qSub (qAdd A M) GTerm) := valid_sub (valid_add hvA hvM) hvGTerm
  exact qEq_trans hvMid hrearr hCong

/-! ## Theorem 13: Subtraction-Free Pairwise REML Score, Frobenius Fisher Information, & Paule–Mandel Law -/

/-- Pairwise weighted deviation `∑_j u_j (y₀ - y_j)` at candidate REML study weights `u_j`. -/
public def remlPairwiseInner (y0 : Int) : List (Int × Int) → Int
  | [] => 0
  | (u, y) :: rest => u * (y0 - y) + remlPairwiseInner y0 rest

/-- Subtraction-free pairwise REML quadratic score numerator
    `∑_i u_i² (∑_j u_j (y_i - y_j))² = W² yᵀ P² y`. -/
public def remlScoreQuadPairwise (allStudies : List (Int × Int)) : List (Int × Int) → Int
  | [] => 0
  | (u, y) :: rest =>
    let d := remlPairwiseInner y allStudies
    (u * u) * (d * d) + remlScoreQuadPairwise allStudies rest

/-- Textbook mean-centered REML quadratic score numerator `∑_i u_i² (W y_i - S_y)²`. -/
public def remlScoreQuadCentered (W Sy : Int) : List (Int × Int) → Int
  | [] => 0
  | (u, y) :: rest =>
    let c := W * y - Sy
    (u * u) * (c * c) + remlScoreQuadCentered W Sy rest

private theorem remlPairwiseInner_expand (y0 : Int) :
    ∀ studies : List (Int × Int),
      remlPairwiseInner y0 studies =
      metaWeightSum studies * y0 - metaWeightedEffectSum studies
  | [] => by dsimp [remlPairwiseInner, metaWeightSum, metaWeightedEffectSum]; omega
  | (u, y) :: rest => by
    dsimp [remlPairwiseInner, metaWeightSum, metaWeightedEffectSum]
    rw [remlPairwiseInner_expand y0 rest, Int.mul_sub, Int.add_mul]
    omega

private theorem remlPairwiseInner_shift (c y0 : Int) :
    ∀ studies : List (Int × Int),
      remlPairwiseInner (y0 + c) (shiftStudies c studies) = remlPairwiseInner y0 studies
  | [] => rfl
  | (u, y) :: rest => by
    dsimp [shiftStudies, remlPairwiseInner]
    rw [remlPairwiseInner_shift c y0 rest]
    have hdiff : (y0 + c) - (y + c) = y0 - y := by omega
    rw [hdiff]

private theorem remlScoreQuadPairwise_eq_centered (allStudies : List (Int × Int)) :
    ∀ sub : List (Int × Int),
      remlScoreQuadPairwise allStudies sub =
      remlScoreQuadCentered (metaWeightSum allStudies) (metaWeightedEffectSum allStudies) sub
  | [] => rfl
  | (u, y) :: rest => by
    dsimp [remlScoreQuadPairwise, remlScoreQuadCentered]
    rw [remlPairwiseInner_expand y allStudies, remlScoreQuadPairwise_eq_centered allStudies rest]

private theorem remlScoreQuadPairwise_shift_aux (c : Int) (allStudies : List (Int × Int)) :
    ∀ sub : List (Int × Int),
      remlScoreQuadPairwise (shiftStudies c allStudies) (shiftStudies c sub) =
      remlScoreQuadPairwise allStudies sub
  | [] => rfl
  | (u, y) :: rest => by
    dsimp [shiftStudies, remlScoreQuadPairwise]
    rw [remlPairwiseInner_shift c y allStudies, remlScoreQuadPairwise_shift_aux c allStudies rest]

private theorem remlScoreQuadPairwise_nonneg_aux (allStudies : List (Int × Int)) :
    ∀ sub : List (Int × Int), 0 ≤ remlScoreQuadPairwise allStudies sub
  | [] => Int.le_refl 0
  | (u, y) :: rest => by
    dsimp [remlScoreQuadPairwise]
    have hu2 : 0 ≤ u * u := sq_nonneg_int u
    have hd2 : 0 ≤ remlPairwiseInner y allStudies * remlPairwiseInner y allStudies :=
      sq_nonneg_int _
    exact Int.add_nonneg (Int.mul_nonneg hu2 hd2) (remlScoreQuadPairwise_nonneg_aux allStudies rest)

/-- Weight-power moments `W = ∑ u_i`, `S₂ = ∑ u_i²`, `S₃ = ∑ u_i³`, `S₄ = ∑ u_i⁴`
    and Frobenius sum-of-squares components for REML Fisher information `tr(P²) = ‖P‖_F²`. -/
public def uMoment1 : List Int → Int
  | [] => 0
  | u :: rest => u + uMoment1 rest

public def uMoment2 : List Int → Int
  | [] => 0
  | u :: rest => u * u + uMoment2 rest

public def uMoment3 : List Int → Int
  | [] => 0
  | u :: rest => u * u * u + uMoment3 rest

public def uMoment4 : List Int → Int
  | [] => 0
  | u :: rest => (u * u) * (u * u) + uMoment4 rest

public def remlDiagFrobeniusSum (W : Int) : List Int → Int
  | [] => 0
  | u :: rest => (u * u) * ((W - u) * (W - u)) + remlDiagFrobeniusSum W rest

public def remlOffDiagFrobeniusSum : List Int → Int
  | [] => 0
  | u :: rest => 2 * (u * u) * uMoment2 rest + remlOffDiagFrobeniusSum rest

private theorem uMoment2_sq_decomp :
    ∀ us : List Int, uMoment2 us * uMoment2 us = uMoment4 us + remlOffDiagFrobeniusSum us
  | [] => rfl
  | u :: rest => by
    dsimp [uMoment2, uMoment4, remlOffDiagFrobeniusSum]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, uMoment2_sq_decomp rest]
    have c1 : u * u * uMoment2 rest + uMoment2 rest * (u * u) = 2 * (u * u) * uMoment2 rest := by
      have hcomm : uMoment2 rest * (u * u) = u * u * uMoment2 rest := Int.mul_comm _ _
      rw [hcomm]
      have h2 : 2 * (u * u) = u * u + u * u := by omega
      rw [h2, Int.add_mul]
    omega

private theorem remlDiagFrobenius_expand (W : Int) :
    ∀ us : List Int,
      remlDiagFrobeniusSum W us =
      (W * W) * uMoment2 us - 2 * W * uMoment3 us + uMoment4 us
  | [] => by dsimp [remlDiagFrobeniusSum, uMoment2, uMoment3, uMoment4]; omega
  | u :: rest => by
    dsimp [remlDiagFrobeniusSum, uMoment2, uMoment3, uMoment4]
    rw [remlDiagFrobenius_expand W rest]
    have hterm :
        (u * u) * ((W - u) * (W - u)) =
        (W * W) * (u * u) - 2 * W * (u * u * u) + (u * u) * (u * u) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : u * u * (W * W) = W * W * (u * u) := by ac_rfl
      have a2 : u * u * (W * u) = W * (u * u * u) := by ac_rfl
      have a3 : u * u * (u * W) = W * (u * u * u) := by ac_rfl
      rw [a1, a2, a3]
      have a4 : 2 * W * (u * u * u) = W * (u * u * u) + W * (u * u * u) := by
        have : 2 * W = W + W := by omega
        rw [this, Int.add_mul]
      rw [a4]
      omega
    rw [hterm, Int.mul_add (W * W), Int.mul_add (2 * W)]
    omega

private theorem uMoment2_nonneg : ∀ us : List Int, 0 ≤ uMoment2 us
  | [] => Int.le_refl 0
  | u :: rest => Int.add_nonneg (sq_nonneg_int u) (uMoment2_nonneg rest)

private theorem remlDiagFrobenius_nonneg (W : Int) :
    ∀ us : List Int, 0 ≤ remlDiagFrobeniusSum W us
  | [] => Int.le_refl 0
  | u :: rest =>
    Int.add_nonneg
      (Int.mul_nonneg (sq_nonneg_int u) (sq_nonneg_int (W - u)))
      (remlDiagFrobenius_nonneg W rest)

private theorem remlOffDiagFrobenius_nonneg :
    ∀ us : List Int, 0 ≤ remlOffDiagFrobeniusSum us
  | [] => Int.le_refl 0
  | u :: rest => by
    dsimp [remlOffDiagFrobeniusSum]
    have h2u : 0 ≤ 2 * (u * u) := Int.mul_nonneg (by decide) (sq_nonneg_int u)
    exact Int.add_nonneg (Int.mul_nonneg h2u (uMoment2_nonneg rest)) (remlOffDiagFrobenius_nonneg rest)

/-- Parameterized random-effects study weight `u(τ²) = w / (1 + w τ²)` over `QVal`. -/
@[expose] public def pmStudyWeight (w tauSq : QVal) : QVal :=
  qDiv w (qAdd (qOfInt 1) (qMul w tauSq))

/-- Theorem 13 (Closed-Form Discharge of Subtraction-Free Pairwise REML & Paule–Mandel Scoring):
    (1) The REML quadratic score residual equals the subtraction-free pairwise double-sum square
        `∑_i u_i² (∑_j u_j (y_i - y_j))² = ∑_i u_i² (W y_i - S_y)² ≥ 0`, cancelling any baseline
        offset `y_i ↦ y_i + c` identically before squaring;
    (2) The cleared REML Fisher-information trace `W² S₂ - 2 W S₃ + S₂²` equals the subtraction-free
        Frobenius sum of squares `∑_i u_i² (W - u_i)² + ∑_{i ≠ j} u_i² u_j² ≥ 0`; and
    (3) Each Paule–Mandel / REML study weight decreases monotonically with exact difference
        `u(τ₁²) - u(τ₂²) = w² (τ₂² - τ₁²) / ((1 + w τ₁²)(1 + w τ₂²))`. -/
public theorem pairwise_reml_score_frobenius_fisher_and_paule_mandel
    (studies : List (Int × Int)) (c : Int) (us : List Int)
    (w tau1 tau2 : QVal)
    (hd1 : (qAdd (qOfInt 1) (qMul w tau1)).num ≠ 0)
    (hd2 : (qAdd (qOfInt 1) (qMul w tau2)).num ≠ 0) :
    let W := metaWeightSum studies
    let Sy := metaWeightedEffectSum studies
    let Wu := uMoment1 us
    (remlScoreQuadPairwise studies studies = remlScoreQuadCentered W Sy studies) ∧
    (remlScoreQuadPairwise (shiftStudies c studies) (shiftStudies c studies) =
      remlScoreQuadPairwise studies studies) ∧
    (0 ≤ remlScoreQuadPairwise studies studies) ∧
    ((Wu * Wu) * uMoment2 us - 2 * Wu * uMoment3 us + uMoment2 us * uMoment2 us =
      remlDiagFrobeniusSum Wu us + remlOffDiagFrobeniusSum us) ∧
    (0 ≤ remlDiagFrobeniusSum Wu us + remlOffDiagFrobeniusSum us) ∧
    qEq (qSub (pmStudyWeight w tau1) (pmStudyWeight w tau2))
        (qDiv (qMul (qMul w w) (qSub tau2 tau1))
              (qMul (qAdd (qOfInt 1) (qMul w tau1)) (qAdd (qOfInt 1) (qMul w tau2)))) := by
  have _ := hd1
  have _ := hd2
  intro W Sy Wu
  refine ⟨remlScoreQuadPairwise_eq_centered studies studies,
          remlScoreQuadPairwise_shift_aux c studies studies,
          remlScoreQuadPairwise_nonneg_aux studies studies,
          ?_,
          Int.add_nonneg (remlDiagFrobenius_nonneg Wu us) (remlOffDiagFrobenius_nonneg us),
          ?_⟩
  · have h1 := remlDiagFrobenius_expand Wu us
    have h2 := uMoment2_sq_decomp us
    omega
  · rcases w with ⟨pw, qw⟩
    rcases tau1 with ⟨p1, q1⟩
    rcases tau2 with ⟨p2, q2⟩
    dsimp [pmStudyWeight, qEq, qSub, qDiv, qInv, qMul, qAdd, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.sub_mul]
    have hcore :
        pw * (qw * q1) * (qw * (qw * q2 + pw * p2)) - pw * (qw * q2) * (qw * (qw * q1 + pw * p1))
        = pw * pw * qw * qw * (p2 * q1 - p1 * q2) := by
      have s1 : pw * (qw * q1) * (qw * (qw * q2 + pw * p2))
          = (pw * qw * qw) * (q1 * (qw * q2 + pw * p2)) := by ac_rfl
      have s2 : pw * (qw * q2) * (qw * (qw * q1 + pw * p1))
          = (pw * qw * qw) * (q2 * (qw * q1 + pw * p1)) := by ac_rfl
      rw [s1, s2, ← Int.mul_sub, Int.mul_add q1, Int.mul_add q2]
      have c0 : q1 * (qw * q2) = q2 * (qw * q1) := by ac_rfl
      have c1 : q1 * (pw * p2) = pw * (p2 * q1) := by ac_rfl
      have c2 : q2 * (pw * p1) = pw * (p1 * q2) := by ac_rfl
      rw [c0, c1, c2]
      have hsub : q2 * (qw * q1) + pw * (p2 * q1) - (q2 * (qw * q1) + pw * (p1 * q2))
          = pw * (p2 * q1) - pw * (p1 * q2) := by omega
      rw [hsub, ← Int.mul_sub]
      ac_rfl
    rw [← Int.sub_mul, hcore]
    ac_rfl

end HorizonMetaAnalysis
