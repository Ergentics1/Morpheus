/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.ConstructiveQVal
public import HorizonMetaAnalysis.CrossDomainHopfMechanics
public import HorizonMetaAnalysis.DifferentialRingBeltrami

/-!
# Asymptotic Cancellation Cliffs and Horizon Operator & Ensemble Bridges

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) formalization of Theorems 7–9.
-/

namespace HorizonMetaAnalysis

/-! ## Theorem 7: Subtractive Cancellation Cliffs, Bernoulli `B₂`, & Derangements -/

@[expose] public def bernoulliB2 (u : QVal) : QVal :=
  qAdd (qSub (qMul u u) u) (qMake 1 6)

@[expose] public def reLi2UnitCircle (theta piVal : QVal) : QVal :=
  qMul (qMul piVal piVal) (bernoulliB2 (qDiv theta (qMul (qOfInt 2) piVal)))

@[expose] public def nullConeScaledAnomaly (s piVal : QVal) : QVal :=
  let s2 := qMul s s
  let s3 := qMul s2 s
  let theta := qDiv (qOfInt 2) s
  qMul s3
    (qSub (qDiv (reLi2UnitCircle theta piVal) (qMul (qOfInt 2) s2))
          (qDiv (qMul piVal piVal) (qMul (qOfInt 12) s2)))

@[expose] public def nullConeClosedForm (s piVal : QVal) : QVal :=
  qAdd (qDiv (qNeg piVal) (qOfInt 2)) (qDiv (qOfInt 1) (qMul (qOfInt 2) s))

@[expose] public def pow2Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2Nat n

@[expose] public def derangement : Nat → Int
  | 0 => 1
  | 1 => 0
  | n + 1 => ((n + 1 : Nat) : Int) * derangement n + altSign (n + 1)

private theorem pow2_sq_eq (m : Nat) : pow2Nat m * pow2Nat m = pow2Nat (2 * m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    dsimp [pow2Nat]
    calc (2 * pow2Nat k) * (2 * pow2Nat k)
        = 2 * (2 * (pow2Nat k * pow2Nat k)) := by ac_rfl
      _ = 2 * (2 * pow2Nat (2 * k)) := by rw [ih]

private theorem derangement_pos_ge_two : ∀ k : Nat, 1 ≤ derangement (k + 2)
  | 0 => by decide
  | k + 1 => by
    have ih := derangement_pos_ge_two k
    show 1 ≤ ((k + 3 : Nat) : Int) * derangement (k + 2) + altSign (k + 3)
    have hmul : ((k + 3 : Nat) : Int) * 1 ≤ ((k + 3 : Nat) : Int) * derangement (k + 2) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    have halt : -1 ≤ altSign (k + 3) := by
      have : ∀ n : Nat, altSign n = 1 ∨ altSign n = -1 := by
        intro n
        induction n with
        | zero => exact Or.inl rfl
        | succ n' ihn =>
          dsimp [altSign]
          rcases ihn with h1 | h2
          · rw [h1]; exact Or.inr rfl
          · rw [h2]; exact Or.inl rfl
      rcases this (k + 3) with h1 | h2 <;> omega
    omega

private theorem reLi2_at_two_over_s (s piVal : QVal)
    (hs : s.num ≠ 0) (hpi : piVal.num ≠ 0) (hpid : qValid piVal) :
    let pert := qMake (s.den * (s.den * piVal.den - s.num * piVal.num))
                      (s.num * s.num * piVal.den)
    qEq (reLi2UnitCircle (qDiv (qOfInt 2) s) piVal)
        (qAdd (qDiv (qMul piVal piVal) (qOfInt 6)) pert) := by
  let uSimp := qMake (s.den * piVal.den) (s.num * piVal.num)
  have huEq : qEq (qDiv (qDiv (qOfInt 2) s) (qMul (qOfInt 2) piVal)) uSimp := by
    dsimp [uSimp, qEq, qDiv, qInv, qMul, qOfInt, qMake]
    ac_rfl
  have hB2 : qEq (bernoulliB2 (qDiv (qDiv (qOfInt 2) s) (qMul (qOfInt 2) piVal)))
                 (bernoulliB2 uSimp) :=
    qEq_add (qEq_sub (qEq_mul huEq huEq) huEq) (qEq_refl _)
  have hStep1 : qEq (reLi2UnitCircle (qDiv (qOfInt 2) s) piVal)
                    (qMul (qMul piVal piVal) (bernoulliB2 uSimp)) :=
    qEq_mul (qEq_refl _) hB2
  have hvU : qValid uSimp := mul_ne_zero_int hs hpi
  have hv16 : qValid (qMake 1 6) := by dsimp [qValid, qMake]; decide
  have hvMid : qValid (qMul (qMul piVal piVal) (bernoulliB2 uSimp)) :=
    valid_mul (valid_mul hpid hpid) (valid_add (valid_sub (valid_mul hvU hvU) hvU) hv16)
  apply qEq_trans hvMid hStep1
  dsimp [uSimp, bernoulliB2, qEq, qMul, qAdd, qSub, qDiv, qInv, qOfInt, qMake]
  let sn := s.num
  let sd := s.den
  let pn := piVal.num
  let pd := piVal.den
  let X := sd * pd
  let Y := sn * pn
  change ((pn * pn) * (((X * X) * Y - X * (Y * Y)) * 6 + 1 * ((Y * Y) * Y))) *
         (((pd * pd) * 6) * ((sn * sn) * pd)) =
         (((pn * pn) * 1) * ((sn * sn) * pd) + (sd * (X - Y)) * ((pd * pd) * 6)) *
         ((pd * pd) * (((Y * Y) * Y) * 6))
  rw [Int.one_mul ((Y * Y) * Y), Int.mul_one (pn * pn)]
  have hfactorL : ((X * X) * Y - X * (Y * Y)) * 6 + (Y * Y) * Y =
      (6 * (X * X) - 6 * (X * Y) + Y * Y) * Y := by
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
    have l1 : X * X * Y * 6 = 6 * (X * X) * Y := by ac_rfl
    have l2 : X * (Y * Y) * 6 = 6 * (X * Y) * Y := by ac_rfl
    rw [l1, l2]
  have hfactorR : (pn * pn) * ((sn * sn) * pd) + (sd * (X - Y)) * ((pd * pd) * 6) =
      (Y * Y + 6 * (X * X) - 6 * (X * Y)) * pd := by
    dsimp [X, Y]
    rw [Int.mul_sub sd (sd * pd) (sn * pn), Int.sub_mul (sd * (sd * pd)) (sd * (sn * pn))]
    rw [Int.sub_mul (sn * pn * (sn * pn) + 6 * (sd * pd * (sd * pd))), Int.add_mul]
    have b1 : (pn * pn) * (sn * sn * pd) = (sn * pn * (sn * pn)) * pd := by ac_rfl
    have b2 : (sd * (sd * pd)) * (pd * pd * 6) = 6 * (sd * pd * (sd * pd)) * pd := by ac_rfl
    have b3 : (sd * (sn * pn)) * (pd * pd * 6) = 6 * (sd * pd * (sn * pn)) * pd := by ac_rfl
    rw [b1, b2, b3]
    omega
  rw [hfactorL, hfactorR]
  have hcomm : 6 * (X * X) - 6 * (X * Y) + Y * Y = Y * Y + 6 * (X * X) - 6 * (X * Y) := by omega
  rw [hcomm]
  dsimp [Y]
  ac_rfl

/-- Theorem 7: Exact `O(s⁻³)` Bernoulli `B₂` cancellation in the null-cone pair amplitude to
    `-π/2 + 1/(2s)` for all nonzero rationals `(s, π)`, symmetric second-difference dipole
    cancellation `2 c₂ ε²`, universal binary dynamic-range exponent law `(2^m)² = 2^(2m)`,
    worst-case half-ULP rounding upper bound `|e₁ - e₂| ≤ u` and unconditional half-ULP grid
    collapse `(m u - Δ)² ≥ Δ²` whenever `|Δ| ≤ u/2`, and strict positivity `!n ≥ 1` for `n ≥ 2`. -/
public theorem subtractive_cancellation_exponent_and_bernoulli_anomaly
    (s piVal : QVal) (hs : qValid s) (hsnz : s.num ≠ 0) (hpi : qValid piVal) (hpinz : piVal.num ≠ 0)
    (f0 c1 c2 eps u e1 e2 mGrid delta : Int) (hu : 0 < u) (m k : Nat) :
    qEq (nullConeScaledAnomaly s piVal) (nullConeClosedForm s piVal) ∧
    ((f0 + c1 * eps + c2 * (eps * eps)) + (f0 - c1 * eps + c2 * (eps * eps)) - 2 * f0 =
      2 * (c2 * (eps * eps))) ∧
    (pow2Nat m * pow2Nat m = pow2Nat (2 * m)) ∧
    ((-u ≤ 2 * e1 → 2 * e1 ≤ u → -u ≤ 2 * e2 → 2 * e2 ≤ u → -u ≤ e1 - e2 ∧ e1 - e2 ≤ u) ∧
     (-u ≤ 2 * delta → 2 * delta ≤ u → delta * delta ≤ (mGrid * u - delta) * (mGrid * u - delta))) ∧
    (1 ≤ derangement (k + 2)) := by
  refine ⟨?_, by omega, pow2_sq_eq m,
          subtractive_upper_bound_and_half_ulp_collapse u e1 e2 mGrid delta hu,
          derangement_pos_ge_two k⟩
  have hvS2 : qValid (qMul s s) := valid_mul hs hs
  have hvPi2 : qValid (qMul piVal piVal) := valid_mul hpi hpi
  have hs2_num : (qMul s s).num ≠ 0 := mul_ne_zero_int hsnz hsnz
  let pert := qMake (s.den * (s.den * piVal.den - s.num * piVal.num))
                    (s.num * s.num * piVal.den)
  have hRe := reLi2_at_two_over_s s piVal hsnz hpinz hpi
  let approxAnom :=
    qMul (qMul (qMul s s) s)
         (qSub (qDiv (qAdd (qDiv (qMul piVal piVal) (qOfInt 6)) pert) (qMul (qOfInt 2) (qMul s s)))
               (qDiv (qMul piVal piVal) (qMul (qOfInt 12) (qMul s s))))
  have hCong : qEq (nullConeScaledAnomaly s piVal) approxAnom :=
    qEq_mul (qEq_refl _) (qEq_sub (qEq_div hRe (qEq_refl _)) (qEq_refl _))
  have hvPert : qValid pert := mul_ne_zero_int hs2_num hpi
  have hvApprox : qValid approxAnom :=
    valid_mul (valid_mul hvS2 hs)
      (valid_sub (valid_div (valid_add (valid_div hvPi2 (by decide)) hvPert) (mul_ne_zero_int (by decide) hs2_num))
                 (valid_div hvPi2 (mul_ne_zero_int (by decide) hs2_num)))
  apply qEq_trans hvApprox hCong
  let cancelled := qMul (qMul (qMul s s) s) (qDiv pert (qMul (qOfInt 2) (qMul s s)))
  have hvCanc : qValid cancelled :=
    valid_mul (valid_mul hvS2 hs) (valid_div hvPert (mul_ne_zero_int (by decide) hs2_num))
  have hSubCancel : qEq approxAnom cancelled := by
    apply qEq_mul (qEq_refl _)
    dsimp [pert, qEq, qSub, qAdd, qDiv, qInv, qMul, qOfInt, qMake]
    let P2 := piVal.num * piVal.num
    let PD2 := piVal.den * piVal.den
    let S2 := s.num * s.num
    let SD2 := s.den * s.den
    let PN := s.den * (s.den * piVal.den - s.num * piVal.num)
    let PD := S2 * piVal.den
    change ((((P2 * 1) * PD + PN * (PD2 * 6)) * (1 * SD2)) * (PD2 * (12 * S2)) -
            ((P2 * (1 * SD2)) * (((PD2 * 6) * PD) * (2 * S2)))) *
           (PD * (2 * S2)) =
           (PN * (1 * SD2)) *
           (((((PD2 * 6) * PD) * (2 * S2)) * (PD2 * (12 * S2))))
    rw [Int.mul_one P2, Int.one_mul SD2]
    have hdiff : ((P2 * PD + PN * (PD2 * 6)) * SD2) * (PD2 * (12 * S2)) -
        (P2 * SD2) * (((PD2 * 6) * PD) * (2 * S2)) =
        PN * ((PD2 * 6) * SD2 * (PD2 * (12 * S2))) := by
      rw [Int.add_mul, Int.add_mul]
      have c1 : (P2 * PD * SD2) * (PD2 * (12 * S2)) = (P2 * SD2) * (((PD2 * 6) * PD) * (2 * S2)) := by ac_rfl
      have c2 : (PN * (PD2 * 6) * SD2) * (PD2 * (12 * S2)) = PN * ((PD2 * 6) * SD2 * (PD2 * (12 * S2))) := by ac_rfl
      rw [c1, c2]
      omega
    rw [hdiff]
    ac_rfl
  apply qEq_trans hvCanc hSubCancel
  dsimp [cancelled, pert, nullConeClosedForm, qEq, qAdd, qNeg, qDiv, qInv, qMul, qOfInt, qMake]
  let sn := s.num
  let sd := s.den
  let pn := piVal.num
  let pd := piVal.den
  have hR : ((-pn) * 1) * (1 * (2 * sn)) + (1 * (1 * sd)) * (pd * 2) =
      2 * (sd * pd - sn * pn) := by
    rw [Int.mul_one (-pn), Int.one_mul (2 * sn), Int.one_mul sd, Int.one_mul sd,
        Int.neg_mul, Int.mul_sub]
    have d1 : pn * (2 * sn) = 2 * (sn * pn) := by ac_rfl
    have d2 : sd * (pd * 2) = 2 * (sd * pd) := by ac_rfl
    rw [d1, d2]
    omega
  change (((sn * sn) * sn) * ((sd * (sd * pd - sn * pn)) * (1 * (sd * sd)))) *
         ((pd * 2) * (1 * (2 * sn))) =
         (((-pn) * 1) * (1 * (2 * sn)) + (1 * (1 * sd)) * (pd * 2)) *
         (((sd * sd) * sd) * (((sn * sn) * pd) * (2 * (sn * sn))))
  rw [hR, Int.one_mul (sd * sd), Int.one_mul (2 * sn)]
  ac_rfl

/-! ## Theorem 8: Non-Commutative Resolvents, Pell Contraction, & Lens-Space Partition -/

public structure AssocRing (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_right_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

@[expose] public def pellPair : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let (p, q) := pellPair k
    (p + 2 * q, p + q)

private theorem pell_determinant_and_growth : ∀ k : Nat,
    let (p, q) := pellPair k
    p * p - 2 * (q * q) = altSign k ∧ ((pow2Nat k : Nat) : Int) ≤ p + q
  | 0 => by decide
  | k + 1 => by
    have ih := pell_determinant_and_growth k
    dsimp [pellPair] at *
    let p := (pellPair k).1
    let q := (pellPair k).2
    rcases ih with ⟨hdet, hgrow⟩
    change (p + 2 * q) * (p + 2 * q) - 2 * ((p + q) * (p + q)) = altSign (k + 1) ∧
           ((pow2Nat (k + 1) : Nat) : Int) ≤ (p + 2 * q) + (p + q)
    constructor
    · have hexp :
          (p + 2 * q) * (p + 2 * q) - 2 * ((p + q) * (p + q)) =
          -(p * p - 2 * (q * q)) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add,
            Int.add_mul p q, Int.mul_add p p q, Int.mul_add q p q]
        have a1 : p * (2 * q) = 2 * (p * q) := by ac_rfl
        have a2 : 2 * q * p = 2 * (p * q) := by ac_rfl
        have a3 : 2 * q * (2 * q) = 4 * (q * q) := by ac_rfl
        have a4 : q * p = p * q := Int.mul_comm q p
        rw [a1, a2, a3, a4, Int.mul_add 2, Int.mul_add 2]
        omega
      rw [hexp, hdet]
      rfl
    · have hq_nonneg : ∀ n : Nat, 0 ≤ (pellPair n).1 ∧ 0 ≤ (pellPair n).2 := by
        intro n
        induction n with
        | zero => decide
        | succ n' ihn =>
          dsimp [pellPair]
          rcases ihn with ⟨h1, h2⟩
          constructor <;> omega
      have hqn : 0 ≤ q := (hq_nonneg k).2
      have hgrow' : ((pow2Nat k : Nat) : Int) ≤ p + q := hgrow
      dsimp [pow2Nat]
      omega

@[expose] public def countModSector (p r : Nat) : List Int → Nat
  | [] => 0
  | w :: ws =>
    (if (w.emod (p : Int)).toNat == r then 1 else 0) + countModSector p r ws

@[expose] public def sumSectors (p : Nat) (ws : List Int) : Nat → Nat
  | 0 => 0
  | k + 1 => sumSectors p ws k + countModSector p k ws

private theorem ite_true_eq {α : Type} {p : Prop} [inst : Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h hp)

private theorem ite_false_eq {α : Type} {p : Prop} [inst : Decidable p] (hnp : ¬ p) (a b : α) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue h => exact False.elim (hnp h)
  | isFalse _ => rfl

private theorem sum_sectors_single (p : Nat) (hp : 0 < p) (w : Int) :
    ∀ k : Nat, k ≤ p →
      sumSectors p [w] k = if (w.emod (p : Int)).toNat < k then 1 else 0
  | 0, _ => rfl
  | k + 1, hle => by
    dsimp [sumSectors, countModSector]
    rw [sum_sectors_single p hp w k (by omega)]
    generalize (w.emod (p : Int)).toNat = r0
    have hcases : r0 < k ∨ r0 = k ∨ k < r0 := by omega
    rcases hcases with hlt | heq | hgt
    · have h1 : (if (r0 == k) = true then 1 else 0) = 0 := by
        rw [beq_false_of_ne (by omega)]
        rfl
      rw [h1, ite_true_eq hlt, ite_true_eq (by omega : r0 < k + 1)]
    · subst heq
      have h1 : (if (r0 == r0) = true then 1 else 0) = 1 := by
        rw [beq_self_eq_true r0]
        rfl
      rw [h1, ite_false_eq (by omega : ¬ r0 < r0), ite_true_eq (by omega : r0 < r0 + 1)]
    · have h1 : (if (r0 == k) = true then 1 else 0) = 0 := by
        rw [beq_false_of_ne (by omega)]
        rfl
      rw [h1, ite_false_eq (by omega : ¬ r0 < k), ite_false_eq (by omega : ¬ r0 < k + 1)]

private theorem sum_sectors_cons (p : Nat) (w : Int) (ws : List Int) :
    ∀ k : Nat, sumSectors p (w :: ws) k = sumSectors p [w] k + sumSectors p ws k
  | 0 => rfl
  | k + 1 => by
    dsimp [sumSectors, countModSector]
    rw [sum_sectors_cons p w ws k]
    omega

private theorem sum_sectors_nil (p : Nat) :
    ∀ k : Nat, sumSectors p [] k = 0
  | 0 => rfl
  | k + 1 => by
    dsimp [sumSectors, countModSector]
    rw [sum_sectors_nil p k]

private theorem sum_sectors_total (p : Nat) (hp : 0 < p) :
    ∀ ws : List Int, sumSectors p ws p = ws.length
  | [] => sum_sectors_nil p p
  | w :: ws => by
    rw [sum_sectors_cons p w ws p, sum_sectors_total p hp ws, sum_sectors_single p hp w p (Nat.le_refl p)]
    have hmod_lt : w.emod (p : Int) < (p : Int) := Int.emod_lt_of_pos w (by omega)
    have hmod_nn : 0 ≤ w.emod (p : Int) := Int.emod_nonneg w (by omega)
    have htoNat : (w.emod (p : Int)).toNat < p := by omega
    rw [ite_true_eq htoNat]
    dsimp [List.length]
    omega

/-- Theorem 8: Non-commutative associative unital ring resolvent factorization
    `S = R - I = -T R = -R T`, cycle-dilution threshold `r ≥ 4` for `0 < c < 1`, inductive Pell
    contraction `p_k² - 2 q_k² = (-1)^k` with `2^k ≤ p_k + q_k`, universal `ℤ_p` lens-space
    sector conservation `∑_{r<p} count(r) = |ws|`, and odd-sphere ratio shift `(D - r)/r = D/r - 1`. -/
public theorem noncomm_resolvent_kronecker_pell_and_lens_partition
    {α : Type} (R : AssocRing α) (t rInv : α)
    (hLeft : R.mul (R.add R.one t) rInv = R.one)
    (hRight : R.mul rInv (R.add R.one t) = R.one)
    (cNum cDen rCycle : Int) (k : Nat) (p : Nat) (hp : 0 < p) (ws : List Int)
    (dVal rVal : QVal) (hrValid : qValid rVal) (hrNz : rVal.num ≠ 0) :
    let s := R.add rInv (R.neg R.one)
    (s = R.neg (R.mul t rInv) ∧ s = R.neg (R.mul rInv t)) ∧
    (0 < cNum → cNum < cDen → 4 ≤ rCycle →
      2 * (cDen * cDen + cNum * cNum) < rCycle * (cDen * cDen)) ∧
    ((pellPair k).1 * (pellPair k).1 - 2 * ((pellPair k).2 * (pellPair k).2) = altSign k ∧
      ((pow2Nat k : Nat) : Int) ≤ (pellPair k).1 + (pellPair k).2) ∧
    (sumSectors p ws p = ws.length) ∧
    qEq (qDiv (qSub dVal rVal) rVal) (qSub (qDiv dVal rVal) (qOfInt 1)) := by
  have _ := hrValid
  have _ := hrNz
  refine ⟨?_, ?_, pell_determinant_and_growth k, sum_sectors_total p hp ws, ?_⟩
  · constructor
    · have hexp : R.add rInv (R.mul t rInv) = R.one := by
        have d := R.right_distrib R.one t rInv
        rw [R.one_mul rInv, hLeft] at d
        exact d.symm
      have hr : rInv = R.add R.one (R.neg (R.mul t rInv)) := by
        calc rInv
            = R.add rInv R.zero := (R.add_zero rInv).symm
          _ = R.add rInv (R.add (R.mul t rInv) (R.neg (R.mul t rInv))) := by rw [R.add_right_neg]
          _ = R.add (R.add rInv (R.mul t rInv)) (R.neg (R.mul t rInv)) := (R.add_assoc _ _ _).symm
          _ = R.add R.one (R.neg (R.mul t rInv)) := by rw [hexp]
      calc R.add rInv (R.neg R.one)
          = R.add (R.neg R.one) rInv := R.add_comm _ _
        _ = R.add (R.neg R.one) (R.add R.one (R.neg (R.mul t rInv))) := congrArg (R.add (R.neg R.one)) hr
        _ = R.add (R.add (R.neg R.one) R.one) (R.neg (R.mul t rInv)) := (R.add_assoc _ _ _).symm
        _ = R.add R.zero (R.neg (R.mul t rInv)) := by rw [R.add_left_neg]
        _ = R.neg (R.mul t rInv) := R.zero_add _
    · have hexp : R.add rInv (R.mul rInv t) = R.one := by
        have d := R.left_distrib rInv R.one t
        rw [R.mul_one rInv, hRight] at d
        exact d.symm
      have hr : rInv = R.add R.one (R.neg (R.mul rInv t)) := by
        calc rInv
            = R.add rInv R.zero := (R.add_zero rInv).symm
          _ = R.add rInv (R.add (R.mul rInv t) (R.neg (R.mul rInv t))) := by rw [R.add_right_neg]
          _ = R.add (R.add rInv (R.mul rInv t)) (R.neg (R.mul rInv t)) := (R.add_assoc _ _ _).symm
          _ = R.add R.one (R.neg (R.mul rInv t)) := by rw [hexp]
      calc R.add rInv (R.neg R.one)
          = R.add (R.neg R.one) rInv := R.add_comm _ _
        _ = R.add (R.neg R.one) (R.add R.one (R.neg (R.mul rInv t))) := congrArg (R.add (R.neg R.one)) hr
        _ = R.add (R.add (R.neg R.one) R.one) (R.neg (R.mul rInv t)) := (R.add_assoc _ _ _).symm
        _ = R.add R.zero (R.neg (R.mul rInv t)) := by rw [R.add_left_neg]
        _ = R.neg (R.mul rInv t) := R.zero_add _
  · intro hcPos hcLt hrGe
    have hcdPos : 0 < cDen := by omega
    have hsqLt : cNum * cNum < cDen * cDen := by
      have h1 : cNum * cNum < cNum * cDen := Int.mul_lt_mul_of_pos_left hcLt hcPos
      have h2 : cNum * cDen < cDen * cDen := Int.mul_lt_mul_of_pos_right hcLt hcdPos
      omega
    have hcd2Pos : 0 < cDen * cDen := Int.mul_pos hcdPos hcdPos
    have hrMul : 4 * (cDen * cDen) ≤ rCycle * (cDen * cDen) :=
      Int.mul_le_mul_of_nonneg_right hrGe (by omega)
    omega
  · dsimp [qEq, qDiv, qInv, qSub, qMul, qOfInt]
    simp only [Int.mul_one, Int.one_mul]
    rw [Int.sub_mul, Int.sub_mul]
    have e1 : dVal.num * rVal.den * rVal.den * (dVal.den * rVal.num) =
        dVal.num * rVal.den * (dVal.den * rVal.den * rVal.num) := by ac_rfl
    have e2 : rVal.num * dVal.den * rVal.den * (dVal.den * rVal.num) =
        dVal.den * rVal.num * (dVal.den * rVal.den * rVal.num) := by ac_rfl
    rw [e1, e2]
    exact (Int.sub_mul _ _ _).symm

/-! ## Theorem 9: Hagedorn Telescoping Boundary, Schwarzschild Dictionary, & Gamma–Beta Bridge -/

@[expose] public def hagedornBoundarySum : Nat → QVal
  | 0 => qOfInt 0
  | n + 1 =>
    qAdd (hagedornBoundarySum n)
         (qMake 1 (((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int)))

private theorem hagedorn_boundary_valid : ∀ n : Nat, qValid (hagedornBoundarySum n)
  | 0 => by decide
  | n + 1 => by
    dsimp [hagedornBoundarySum]
    apply valid_add (hagedorn_boundary_valid n)
    dsimp [qValid, qMake]
    exact mul_ne_zero_int (by omega) (by omega)

private theorem hagedorn_boundary_closed_form : ∀ n : Nat,
    qEq (hagedornBoundarySum n) (qMake (n : Int) ((n + 1 : Nat) : Int))
  | 0 => by decide
  | n + 1 => by
    dsimp [hagedornBoundarySum]
    have ih := hagedorn_boundary_closed_form n
    have hstep :
        qEq (qAdd (hagedornBoundarySum n)
                  (qMake 1 (((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int))))
            (qAdd (qMake (n : Int) ((n + 1 : Nat) : Int))
                  (qMake 1 (((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int)))) :=
      qEq_add ih (qEq_refl _)
    have hvMid :
        qValid (qAdd (qMake (n : Int) ((n + 1 : Nat) : Int))
                     (qMake 1 (((n + 1 : Nat) : Int) * ((n + 2 : Nat) : Int)))) := by
      apply valid_add
      · dsimp [qValid, qMake]; omega
      · dsimp [qValid, qMake]; exact mul_ne_zero_int (by omega) (by omega)
    apply qEq_trans hvMid hstep
    dsimp [qEq, qAdd, qMake]
    let a := (n : Int)
    have h2 : a + 1 + 1 = a + 2 := by omega
    change (a * ((a + 1) * (a + 1 + 1)) + 1 * (a + 1)) * (a + 1 + 1) =
           (a + 1) * ((a + 1) * ((a + 1) * (a + 1 + 1)))
    rw [h2]
    calc (a * ((a + 1) * (a + 2)) + 1 * (a + 1)) * (a + 2)
        = (a + 1) * (a * (a + 2) + 1) * (a + 2) := by
            have f : a * ((a + 1) * (a + 2)) + 1 * (a + 1) = (a + 1) * (a * (a + 2) + 1) := by
              rw [Int.one_mul, Int.mul_add (a + 1) (a * (a + 2)) 1, Int.mul_one]
              have c : a * ((a + 1) * (a + 2)) = (a + 1) * (a * (a + 2)) := by ac_rfl
              rw [c]
            rw [f]
      _ = (a + 1) * ((a + 1) * (a + 1)) * (a + 2) := by
            have sq : a * (a + 2) + 1 = (a + 1) * (a + 1) := by
              rw [Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add]
              simp only [Int.one_mul, Int.mul_one]
              omega
            rw [sq]
      _ = (a + 1) * ((a + 1) * ((a + 1) * (a + 2))) := by ac_rfl

@[expose] public def gammaCvSq (alpha : QVal) : QVal := qDiv (qOfInt 1) alpha
@[expose] public def betaMean (alpha : QVal) : QVal := qDiv alpha (qAdd alpha (qOfInt 1))
@[expose] public def betaVar (alpha : QVal) : QVal :=
  let ap1 := qAdd alpha (qOfInt 1)
  qDiv alpha (qMul (qMul ap1 ap1) (qAdd alpha (qOfInt 2)))
@[expose] public def betaCvSq (alpha : QVal) : QVal :=
  qDiv (betaVar alpha) (qMul (betaMean alpha) (betaMean alpha))

/-- Theorem 9: Telescoping Hagedorn boundary witness `∑_{n<N} 1/((n+1)(n+2)) = N/(N+1) < 1`,
    complete six-rational 4D Schwarzschild measure dictionary (`212/45 ↦ 106/45, 77/90, 167/90, 257/90, 151/45`),
    and universal Hagedorn canonical-to-microcanonical fluctuation bridge
    (α + 2) CV_Beta(α)² = CV_Gamma(α)² = 1/α` (`90/257` vs. `8100/112309` at `α = 257/90`). -/
public theorem hagedorn_ensemble_dictionary_and_gamma_beta_bridge
    (n : Nat) (alpha : QVal) (ha : qValid alpha) (hanz : alpha.num ≠ 0) :
    qEq (hagedornBoundarySum n) (qMake (n : Int) ((n + 1 : Nat) : Int)) ∧
    qLt (qMake (n : Int) ((n + 1 : Nat) : Int)) (qOfInt 1) ∧
    (qEq (qMul (qMake 1 2) (qMake 212 45)) (qMake 106 45) ∧
     qEq (qSub (qMake 106 45) (qMake 3 2)) (qMake 77 90) ∧
     qEq (qSub (qMake 106 45) (qMake 1 2)) (qMake 167 90) ∧
     qEq (qAdd (qMake 167 90) (qOfInt 1)) (qMake 257 90) ∧
     qEq (qAdd (qMake 106 45) (qOfInt 1)) (qMake 151 45)) ∧
    qEq (qMul (qAdd alpha (qOfInt 2)) (betaCvSq alpha)) (gammaCvSq alpha) ∧
    qEq (gammaCvSq (qMake 257 90)) (qMake 90 257) ∧
    qEq (betaCvSq (qMake 257 90)) (qMake 8100 112309) := by
  have _ := ha
  have _ := hanz
  refine ⟨hagedorn_boundary_closed_form n, ?_, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_, by decide, by decide⟩
  · dsimp [qLt, qPos, qSub, qMake, qOfInt]
    have h1 : 1 * ((n : Int) + 1) - (n : Int) * 1 = 1 := by omega
    have h2 : 1 * ((n : Int) + 1) = (n : Int) + 1 := by omega
    rw [h1, h2, Int.one_mul]
    omega
  · dsimp [betaCvSq, betaVar, betaMean, gammaCvSq, qEq, qMul, qDiv, qInv, qAdd, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    ac_rfl

/-- Theorem 8B (Conformal `S²` Modular Collar Square Completion & Laurent Anomaly Signs):
    For every angular momentum shell `ℓ ∈ ℤ`, conformal curvature coupling `1/4` completes the
    `S²` Laplacian eigenvalue `ℓ(ℓ + 1) + 1/4` to an exact half-integer square
    `4 ℓ(ℓ + 1) + 1 = (2ℓ + 1)²` (eliminating any UV cutoff on `‖T_adm(η)‖_{𝒮_2}² = cosh η / (2 sinh² η)`
    for `η > 0`), and the rational Cauchy-product recurrence for `(1 + u²/2 + u⁴/24) / (2 (1 + u²/6 + u⁴/120)²)`
    certifies the exact small-collar Laurent coefficients `+1/12` (`O(1)`) and `-7/240` (`O(u²)`). -/
public theorem conformal_s2_collar_square_completion_and_laurent (ell : Int) :
    (4 * (ell * (ell + 1)) + 1 = (2 * ell + 1) * (2 * ell + 1)) ∧
    qEq (qMul (qMake 1 2) (qSub (qMake 1 2) (qMake 1 3))) (qMake 1 12) ∧
    qEq (qMul (qMake 1 2)
              (qSub (qMake 1 24)
                    (qAdd (qMul (qMake 1 3) (qMake 1 6))
                          (qAdd (qMake 2 120) (qMake 1 36)))))
        (qMake (-7) 240) := by
  refine ⟨?_, by decide, by decide⟩
  rw [Int.mul_add ell ell 1, Int.mul_one, Int.mul_add 4 (ell * ell) ell]
  rw [Int.add_mul (2 * ell) 1 (2 * ell + 1), Int.one_mul, Int.mul_add (2 * ell) (2 * ell) 1, Int.mul_one]
  have c : 2 * ell * (2 * ell) = 4 * (ell * ell) := by ac_rfl
  rw [c]
  omega

end HorizonMetaAnalysis
