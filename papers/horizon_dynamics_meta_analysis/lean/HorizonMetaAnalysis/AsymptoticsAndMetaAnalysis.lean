/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.CrossDomainHopfMechanics

/-!
# Asymptotic Cancellation Cliffs, Horizon Operator/Ensemble Bridges, and Cochran–DerSimonian–Laird Meta-Analysis

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) formalization of Theorems 7–12.
-/

namespace HorizonMetaAnalysis

/-! ## Constructive `QVal` Congruence & Validity Helpers -/

public theorem valid_add {a b : QVal} (ha : qValid a) (hb : qValid b) : qValid (qAdd a b) :=
  mul_ne_zero_int ha hb

public theorem valid_sub {a b : QVal} (ha : qValid a) (hb : qValid b) : qValid (qSub a b) :=
  mul_ne_zero_int ha hb

public theorem valid_mul {a b : QVal} (ha : qValid a) (hb : qValid b) : qValid (qMul a b) :=
  mul_ne_zero_int ha hb

public theorem valid_div {a b : QVal} (ha : qValid a) (hbnz : b.num ≠ 0) : qValid (qDiv a b) :=
  mul_ne_zero_int ha hbnz

public theorem qEq_trans {a b c : QVal} (hb : qValid b) (h1 : qEq a b) (h2 : qEq b c) :
    qEq a c := by
  dsimp [qEq, qValid] at *
  have hmul : (a.num * c.den - c.num * a.den) * b.den = 0 := by
    rw [Int.sub_mul]
    have e1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    have e2 : c.num * a.den * b.den = (c.num * b.den) * a.den := by ac_rfl
    rw [e1, h1, e2, ← h2]
    have e3 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    rw [e3]
    omega
  rcases Int.mul_eq_zero.mp hmul with h0 | hbd
  · omega
  · exact False.elim (hb hbd)

public theorem qEq_add {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qAdd a1 b1) (qAdd a2 b2) := by
  dsimp [qEq, qAdd] at *
  rw [Int.add_mul, Int.add_mul]
  have p1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
  have p2 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by ac_rfl
  have q1 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
  have q2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by ac_rfl
  rw [p1, p2, h1, q1, q2, h2]

public theorem qEq_sub {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qSub a1 b1) (qSub a2 b2) := by
  dsimp [qEq, qSub] at *
  rw [Int.sub_mul, Int.sub_mul]
  have p1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
  have p2 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by ac_rfl
  have q1 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
  have q2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by ac_rfl
  rw [p1, p2, h1, q1, q2, h2]

public theorem qEq_mul {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qMul a1 b1) (qMul a2 b2) := by
  dsimp [qEq, qMul] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [h1, h2]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by ac_rfl

public theorem qEq_div {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qDiv a1 b1) (qDiv a2 b2) := by
  dsimp [qEq, qDiv, qInv, qMul] at *
  calc (a1.num * b1.den) * (a2.den * b2.num)
      = (a1.num * a2.den) * (b2.num * b1.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b1.num * b2.den) := by rw [h1, ← h2]
    _ = (a2.num * b2.den) * (a1.den * b1.num) := by ac_rfl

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

end HorizonMetaAnalysis

