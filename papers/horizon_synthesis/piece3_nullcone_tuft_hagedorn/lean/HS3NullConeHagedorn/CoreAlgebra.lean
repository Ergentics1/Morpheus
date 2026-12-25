/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Closed-Form Rational Field, Bernoulli–Clausen Dilogarithm, Schatten–Riesz Algebra, and Kronecker–Pell Exhaustions

Self-contained, choice-free (`[propext]` / `[propext, Quot.sound]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`) formalization of Theorems 1–6.
-/

namespace HS3NullConeHagedorn

/-! ## Exact Rational Field `QVal` -/

public structure QVal where
  num : Int
  den : Int

@[expose] public def qValid (a : QVal) : Prop := a.den ≠ 0

@[expose] public def qOfInt (n : Int) : QVal := { num := n, den := 1 }

@[expose] public def qMake (n d : Int) : QVal := { num := n, den := d }

@[expose] public def qEq (a b : QVal) : Prop := a.num * b.den = b.num * a.den

@[expose] public def qPos (a : QVal) : Prop := 0 < a.num * a.den

@[expose] public def qNeg (a : QVal) : QVal := { num := -a.num, den := a.den }

@[expose] public def qAdd (a b : QVal) : QVal :=
  { num := a.num * b.den + b.num * a.den, den := a.den * b.den }

@[expose] public def qSub (a b : QVal) : QVal :=
  { num := a.num * b.den - b.num * a.den, den := a.den * b.den }

@[expose] public def qMul (a b : QVal) : QVal :=
  { num := a.num * b.num, den := a.den * b.den }

@[expose] public def qInv (b : QVal) : QVal :=
  { num := b.den, den := b.num }

@[expose] public def qDiv (a b : QVal) : QVal := qMul a (qInv b)

@[expose] public def qLt (a b : QVal) : Prop := qPos (qSub b a)

public instance (a : QVal) : Decidable (qValid a) :=
  inferInstanceAs (Decidable (a.den ≠ 0))

public instance (a b : QVal) : Decidable (qEq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

public instance (a : QVal) : Decidable (qPos a) :=
  inferInstanceAs (Decidable (0 < a.num * a.den))

public instance (a b : QVal) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (0 < (qSub b a).num * (qSub b a).den))

public theorem mul_ne_zero_int {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h0 | h0
  · exact ha h0
  · exact hb h0

public theorem valid_add {a b : QVal} (ha : qValid a) (hb : qValid b) : qValid (qAdd a b) :=
  mul_ne_zero_int ha hb

public theorem valid_sub {a b : QVal} (ha : qValid a) (hb : qValid b) : qValid (qSub a b) :=
  mul_ne_zero_int ha hb

public theorem valid_mul {a b : QVal} (ha : qValid a) (hb : qValid b) : qValid (qMul a b) :=
  mul_ne_zero_int ha hb

public theorem valid_div {a b : QVal} (ha : qValid a) (hb : b.num ≠ 0) : qValid (qDiv a b) :=
  mul_ne_zero_int ha hb

public theorem qEq_refl (a : QVal) : qEq a a := rfl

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

public theorem qEq_mul {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qMul a1 b1) (qMul a2 b2) := by
  dsimp [qEq, qMul] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [h1, h2]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by ac_rfl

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

public theorem qEq_div {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qDiv a1 b1) (qDiv a2 b2) := by
  dsimp [qDiv]
  apply qEq_mul h1
  dsimp [qEq, qInv] at *
  calc b1.den * b2.num = b2.num * b1.den := Int.mul_comm _ _
    _ = b1.num * b2.den := h2.symm
    _ = b2.den * b1.num := Int.mul_comm _ _

/-! ## Theorems 1 & 2: Bernoulli–Clausen Dilogarithm & Euler–Montmort Hölder Algebra -/

/-- Second Bernoulli polynomial `B₂(u) = u² - u + 1/6`. -/
@[expose] public def bernoulliB2 (u : QVal) : QVal :=
  qAdd (qSub (qMul u u) u) (qMake 1 6)

/-- Closed-form real part of the unit-circle dilogarithm `Re Li₂(e^{iθ}) = π² B₂(θ / (2π))` on `(0, 2π)`. -/
@[expose] public def reLi2UnitCircle (theta piVal : QVal) : QVal :=
  qMul (qMul piVal piVal) (bernoulliB2 (qDiv theta (qMul (qOfInt 2) piVal)))

/-- Rescaled null-cone graviton pair real anomaly `Δ_re(s) = s³ (Re Li₂(e^{2i/s})/(2 s²) - π²/(12 s²))`. -/
@[expose] public def nullConeRealAnomaly (s piVal : QVal) : QVal :=
  let theta := qDiv (qOfInt 2) s
  let s2 := qMul s s
  let s3 := qMul s2 s
  qMul s3 (qSub (qDiv (reLi2UnitCircle theta piVal) (qMul (qOfInt 2) s2))
                (qDiv (qMul piVal piVal) (qMul (qOfInt 12) s2)))

/-- Closed-form residual `-π/2 + 1/(2s)`. -/
@[expose] public def nullConeClosedForm (s piVal : QVal) : QVal :=
  qAdd (qDiv (qNeg piVal) (qOfInt 2)) (qDiv (qOfInt 1) (qMul (qOfInt 2) s))

private theorem reLi2_at_two_over_s (s piVal : QVal)
    (hs : s.num ≠ 0) (hpi : piVal.num ≠ 0) (hpid : qValid piVal) :
    let pert := qMake (s.den * (s.den * piVal.den - s.num * piVal.num))
                      (s.num * s.num * piVal.den)
    qEq (reLi2UnitCircle (qDiv (qOfInt 2) s) piVal)
        (qAdd (qDiv (qMul piVal piVal) (qOfInt 6)) pert) := by
  let uSimp := qMake (s.den * piVal.den) (s.num * piVal.num)
  have huEq : qEq (qDiv (qDiv (qOfInt 2) s) (qMul (qOfInt 2) piVal)) uSimp := by
    dsimp [uSimp, qEq, qDiv, qInv, qMul, qOfInt, qMake]; ac_rfl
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
  let sn := s.num; let sd := s.den; let pn := piVal.num; let pd := piVal.den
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
    rw [b1, b2, b3]; omega
  rw [hfactorL, hfactorR]
  have hcomm : 6 * (X * X) - 6 * (X * Y) + Y * Y = Y * Y + 6 * (X * X) - 6 * (X * Y) := by omega
  rw [hcomm]
  dsimp [Y]
  ac_rfl

/-- 1. End-to-end closed-form Bernoulli–Clausen dilogarithm cancellation theorem:
    Proves both denominator validity and `Δ_re(s) = -π/2 + 1/(2s)` directly from `B₂(u) = u² - u + 1/6`
    at `θ = 2/s` for EVERY non-zero rational `s` and `π`. -/
public theorem bernoulli_clausen_closed_form_anomaly (s piVal : QVal)
    (hs : s.num ≠ 0) (hsd : qValid s) (hpi : piVal.num ≠ 0) (hpid : qValid piVal) :
    qValid (nullConeRealAnomaly s piVal) ∧
    qValid (nullConeClosedForm s piVal) ∧
    qEq (nullConeRealAnomaly s piVal) (nullConeClosedForm s piVal) := by
  have hv1 : qValid (qOfInt 1) := by dsimp [qValid, qOfInt]; decide
  have hv2i : qValid (qOfInt 2) := by dsimp [qValid, qOfInt]; decide
  have hv16 : qValid (qMake 1 6) := by dsimp [qValid, qMake]; decide
  have hvS2 : qValid (qMul s s) := valid_mul hsd hsd
  have hvPi2 : qValid (qMul piVal piVal) := valid_mul hpid hpid
  have hvTheta : qValid (qDiv (qOfInt 2) s) := valid_div hv2i hs
  have hvU : qValid (qDiv (qDiv (qOfInt 2) s) (qMul (qOfInt 2) piVal)) :=
    valid_div hvTheta (mul_ne_zero_int (by decide) hpi)
  have hvB2 : qValid (bernoulliB2 (qDiv (qDiv (qOfInt 2) s) (qMul (qOfInt 2) piVal))) :=
    valid_add (valid_sub (valid_mul hvU hvU) hvU) hv16
  have hvRe : qValid (reLi2UnitCircle (qDiv (qOfInt 2) s) piVal) := valid_mul hvPi2 hvB2
  have hs2_num : (qMul s s).num ≠ 0 := mul_ne_zero_int hs hs
  have hvAnom : qValid (nullConeRealAnomaly s piVal) :=
    valid_mul (valid_mul hvS2 hsd)
      (valid_sub (valid_div hvRe (mul_ne_zero_int (by decide) hs2_num))
                 (valid_div hvPi2 (mul_ne_zero_int (by decide) hs2_num)))
  have hvClosed : qValid (nullConeClosedForm s piVal) :=
    valid_add (valid_div hpid (by decide)) (valid_div hv1 (mul_ne_zero_int (by decide) hs))
  refine ⟨hvAnom, hvClosed, ?_⟩
  let pert := qMake (s.den * (s.den * piVal.den - s.num * piVal.num))
                    (s.num * s.num * piVal.den)
  have hRe := reLi2_at_two_over_s s piVal hs hpi hpid
  let approxAnom :=
    qMul (qMul (qMul s s) s)
         (qSub (qDiv (qAdd (qDiv (qMul piVal piVal) (qOfInt 6)) pert) (qMul (qOfInt 2) (qMul s s)))
               (qDiv (qMul piVal piVal) (qMul (qOfInt 12) (qMul s s))))
  have hCong : qEq (nullConeRealAnomaly s piVal) approxAnom :=
    qEq_mul (qEq_refl _) (qEq_sub (qEq_div hRe (qEq_refl _)) (qEq_refl _))
  have hvPert : qValid pert := mul_ne_zero_int hs2_num hpid
  have hvApprox : qValid approxAnom :=
    valid_mul (valid_mul hvS2 hsd)
      (valid_sub (valid_div (valid_add (valid_div hvPi2 (by decide)) hvPert) (mul_ne_zero_int (by decide) hs2_num))
                 (valid_div hvPi2 (mul_ne_zero_int (by decide) hs2_num)))
  apply qEq_trans hvApprox hCong
  -- Cancel `π² / (12 s²)` inside `approxAnom` by transitivity through `s³ * (pert / (2 s²))`!
  let cancelled := qMul (qMul (qMul s s) s) (qDiv pert (qMul (qOfInt 2) (qMul s s)))
  have hvCanc : qValid cancelled :=
    valid_mul (valid_mul hvS2 hsd) (valid_div hvPert (mul_ne_zero_int (by decide) hs2_num))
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
      rw [c1, c2]; omega
    rw [hdiff]
    ac_rfl
  apply qEq_trans hvCanc hSubCancel
  dsimp [cancelled, pert, nullConeClosedForm, qEq, qAdd, qNeg, qDiv, qInv, qMul, qOfInt, qMake]
  let sn := s.num; let sd := s.den; let pn := piVal.num; let pd := piVal.den
  have hR : ((-pn) * 1) * (1 * (2 * sn)) + (1 * (1 * sd)) * (pd * 2) =
      2 * (sd * pd - sn * pn) := by
    rw [Int.mul_one (-pn), Int.one_mul (2 * sn), Int.one_mul sd, Int.one_mul sd,
        Int.neg_mul, Int.mul_sub]
    have d1 : pn * (2 * sn) = 2 * (sn * pn) := by ac_rfl
    have d2 : sd * (pd * 2) = 2 * (sd * pd) := by ac_rfl
    rw [d1, d2]; omega
  change (((sn * sn) * sn) * ((sd * (sd * pd - sn * pn)) * (1 * (sd * sd)))) *
         ((pd * 2) * (1 * (2 * sn))) =
         (((-pn) * 1) * (1 * (2 * sn)) + (1 * (1 * sd)) * (pd * 2)) *
         (((sd * sd) * sd) * (((sn * sn) * pd) * (2 * (sn * sn))))
  rw [hR, Int.one_mul (sd * sd), Int.one_mul (2 * sn)]
  ac_rfl

/-- Euler–Montmort derangement number `!n` (`!0 = 1, !1 = 0, !(n+1) = (n+1) !n + (-1)^(n+1)`). -/
@[expose] public def derangement : Nat → Int
  | 0 => 1
  | n + 1 => ((n + 1 : Nat) : Int) * derangement n + (if (n + 1) % 2 == 0 then 1 else -1)

private theorem derangement_pos_from_two : ∀ k : Nat, 0 < derangement (k + 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have ih := derangement_pos_from_two (k + 1)
    show 0 < ((k + 4 : Nat) : Int) * derangement (k + 3) + (if (k + 4) % 2 == 0 then 1 else -1)
    have hmul : ((k + 4 : Nat) : Int) * 1 ≤ ((k + 4 : Nat) : Int) * derangement (k + 3) :=
      Int.mul_le_mul_of_nonneg_left ih (by omega)
    split <;> omega

/-- 2. Closed-form unit-circle dilogarithm root discriminant, Euler–Montmort derangement positivity
    (`!n > 0` for all `n ≥ 2`), and two-sided rational Raychaudhuri–Hölder envelope sandwich on `(0, 1)`. -/
public theorem dilog_zero_locus_and_derangement_holder_envelope
    (piVal theta : QVal) (p q : Int) (hp : 0 < p) (hpq : p < q) (n : Nat) :
    let u := qMake p q
    let one := qOfInt 1
    let half := qMake 1 2
    let u2 := qMul u u
    let oneMinusU := qSub one u
    qEq (qSub (qMul (qOfInt 3) (qMul theta (qSub (qMul (qOfInt 2) piVal) theta)))
              (qMul (qOfInt 2) (qMul piVal piVal)))
        (qSub (qMul piVal piVal)
              (qMul (qOfInt 3) (qMul (qSub piVal theta) (qSub piVal theta)))) ∧
    0 < derangement (n + 2) ∧
    qLt one (qAdd one (qMul half u2)) ∧
    qLt (qAdd one (qMul half u2)) (qDiv (qAdd oneMinusU (qMul half u2)) oneMinusU) ∧
    qEq (qSub (qDiv (qAdd oneMinusU (qMul half u2)) oneMinusU) one)
        (qDiv u2 (qMul (qOfInt 2) oneMinusU)) := by
  have hq : 0 < q := Int.lt_trans hp hpq
  have hqm : 0 < q - p := Int.sub_pos_of_lt hpq
  refine ⟨?_, derangement_pos_from_two n, ?_, ?_, ?_⟩
  · dsimp [qEq, qSub, qMul, qOfInt]
    let t := theta.num; let td := theta.den; let r := piVal.num; let rd := piVal.den
    let P := r * td
    let T := t * rd
    have h2rt : (2 * r) * td - t * (1 * rd) = 2 * P - T := by
      dsimp [P, T]; rw [Int.one_mul, Int.mul_assoc]
    rw [h2rt]
    change ((3 * (t * (2 * P - T))) * (1 * (rd * rd)) -
            (2 * (r * r)) * (1 * (td * ((1 * rd) * td)))) *
           ((rd * rd) * (1 * ((rd * td) * (rd * td)))) =
           (((r * r) * (1 * ((rd * td) * (rd * td))) -
             (3 * ((P - T) * (P - T))) * (rd * rd)) *
            ((1 * (td * ((1 * rd) * td))) * (1 * (rd * rd))))
    have hL : ((3 * (t * (2 * P - T))) * (1 * (rd * rd)) -
        (2 * (r * r)) * (1 * (td * ((1 * rd) * td)))) *
        ((rd * rd) * (1 * ((rd * td) * (rd * td)))) =
        (3 * (T * (2 * P - T)) - 2 * (P * P)) * ((rd * rd) * (rd * rd) * (rd * td * td)) := by
      rw [Int.sub_mul, Int.sub_mul]
      have a1 : ((3 * (t * (2 * P - T))) * (1 * (rd * rd))) * ((rd * rd) * (1 * ((rd * td) * (rd * td)))) =
          (3 * (T * (2 * P - T))) * ((rd * rd) * (rd * rd) * (rd * td * td)) := by
        dsimp [T]; rw [Int.one_mul, Int.one_mul]; ac_rfl
      have a2 : ((2 * (r * r)) * (1 * (td * ((1 * rd) * td)))) * ((rd * rd) * (1 * ((rd * td) * (rd * td)))) =
          (2 * (P * P)) * ((rd * rd) * (rd * rd) * (rd * td * td)) := by
        dsimp [P]; rw [Int.one_mul, Int.one_mul, Int.one_mul]; ac_rfl
      rw [a1, a2]
    have hR : (((r * r) * (1 * ((rd * td) * (rd * td))) -
        (3 * ((P - T) * (P - T))) * (rd * rd)) *
        ((1 * (td * ((1 * rd) * td))) * (1 * (rd * rd)))) =
        (P * P - 3 * ((P - T) * (P - T))) * ((rd * rd) * (rd * rd) * (rd * td * td)) := by
      rw [Int.sub_mul ((r * r) * (1 * ((rd * td) * (rd * td)))) ((3 * ((P - T) * (P - T))) * (rd * rd))]
      rw [Int.sub_mul (P * P) (3 * ((P - T) * (P - T)))]
      have b1 : ((r * r) * (1 * ((rd * td) * (rd * td)))) * ((1 * (td * ((1 * rd) * td))) * (1 * (rd * rd))) =
          (P * P) * ((rd * rd) * (rd * rd) * (rd * td * td)) := by
        dsimp [P]; rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.one_mul]; ac_rfl
      have b2 : ((3 * ((P - T) * (P - T))) * (rd * rd)) * ((1 * (td * ((1 * rd) * td))) * (1 * (rd * rd))) =
          (3 * ((P - T) * (P - T))) * ((rd * rd) * (rd * rd) * (rd * td * td)) := by
        rw [Int.one_mul, Int.one_mul, Int.one_mul]; ac_rfl
      rw [b1, b2]
    rw [hL, hR]
    have hid : 3 * (T * (2 * P - T)) - 2 * (P * P) = P * P - 3 * ((P - T) * (P - T)) := by
      rw [Int.mul_sub T (2 * P) T, Int.mul_sub 3, Int.sub_mul P T (P - T),
          Int.mul_sub P P T, Int.mul_sub T P T]
      have c1 : T * (2 * P) = 2 * (P * T) := by ac_rfl
      have c2 : T * P = P * T := Int.mul_comm T P
      rw [c1, c2, Int.mul_sub 3, Int.mul_sub 3]
      omega
    rw [hid]
  · dsimp [qLt, qPos, qSub, qAdd, qMul, qMake, qOfInt]
    have hp2 : 0 < p * p := Int.mul_pos hp hp
    have hq2 : 0 < q * q := Int.mul_pos hq hq
    have hnum : (1 * (2 * (q * q)) + 1 * (p * p) * 1) * 1 - 1 * (1 * (2 * (q * q))) = p * p := by omega
    have hden : (1 * (2 * (q * q))) * 1 = 2 * (q * q) := by omega
    rw [hnum, hden]
    exact Int.mul_pos hp2 (by omega)
  · dsimp [qLt, qPos, qSub, qDiv, qInv, qAdd, qMul, qMake, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have s1 : q - p = q - p := rfl
    let Q2 := q * q
    have hdiff_exact :
        (((q - p) * (2 * Q2) + (p * p) * q) * q) * (2 * Q2) -
        (2 * Q2 + p * p) * ((q * (2 * Q2)) * (q - p)) =
        2 * (p * (p * p)) * (q * Q2) := by
      have e1 : (((q - p) * (2 * Q2) + (p * p) * q) * q) * (2 * Q2) =
          (q - p) * q * (2 * Q2) * (2 * Q2) + (p * p) * q * (2 * Q2) * q := by
        rw [Int.add_mul, Int.add_mul]
        have t1 : (q - p) * (2 * Q2) * q * (2 * Q2) = (q - p) * q * (2 * Q2) * (2 * Q2) := by ac_rfl
        have t2 : p * p * q * q * (2 * Q2) = (p * p) * q * (2 * Q2) * q := by ac_rfl
        rw [t1, t2]
      have e2 : (2 * Q2 + p * p) * ((q * (2 * Q2)) * (q - p)) =
          (q - p) * q * (2 * Q2) * (2 * Q2) + (p * p) * q * (2 * Q2) * (q - p) := by
        rw [Int.add_mul]
        have u1 : (2 * Q2) * (q * (2 * Q2) * (q - p)) = (q - p) * q * (2 * Q2) * (2 * Q2) := by ac_rfl
        have u2 : (p * p) * (q * (2 * Q2) * (q - p)) = (p * p) * q * (2 * Q2) * (q - p) := by ac_rfl
        rw [u1, u2]
      rw [e1, e2]
      have e3 : ((q - p) * q * (2 * Q2) * (2 * Q2) + (p * p) * q * (2 * Q2) * q) -
          ((q - p) * q * (2 * Q2) * (2 * Q2) + (p * p) * q * (2 * Q2) * (q - p)) =
          (p * p) * q * (2 * Q2) * (q - (q - p)) := by
        rw [Int.mul_sub ((p * p) * q * (2 * Q2)) q (q - p)]; omega
      rw [e3]
      have hqp : q - (q - p) = p := by omega
      rw [hqp]; ac_rfl
    change 0 < ((((q - p) * (2 * Q2) + (p * p) * q) * q) * (2 * Q2) -
        (2 * Q2 + p * p) * ((q * (2 * Q2)) * (q - p))) *
        (((q * (2 * Q2)) * (q - p)) * (2 * Q2))
    rw [hdiff_exact]
    have hQ2_pos : 0 < Q2 := Int.mul_pos hq hq
    have h2Q2_pos : 0 < 2 * Q2 := by omega
    have hp3 : 0 < p * (p * p) := Int.mul_pos hp (Int.mul_pos hp hp)
    exact Int.mul_pos (Int.mul_pos (by omega) (Int.mul_pos hq hQ2_pos))
      (Int.mul_pos (Int.mul_pos (Int.mul_pos hq h2Q2_pos) hqm) h2Q2_pos)
  · dsimp [qEq, qSub, qDiv, qInv, qAdd, qMul, qMake, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    let Q2 := q * q
    change (((q - p) * (2 * Q2) + (p * p) * q) * q - (q * (2 * Q2)) * (q - p)) *
           (Q2 * (2 * (q - p))) =
           ((p * p) * q) * ((q * (2 * Q2)) * (q - p))
    have hsub : ((q - p) * (2 * Q2) + (p * p) * q) * q - (q * (2 * Q2)) * (q - p) = (p * p) * Q2 := by
      rw [Int.add_mul]
      have t1 : (q - p) * (2 * Q2) * q = (q * (2 * Q2)) * (q - p) := by ac_rfl
      have t2 : p * p * q * q = (p * p) * Q2 := by dsimp [Q2]; ac_rfl
      rw [t1, t2]; omega
    rw [hsub]
    dsimp [Q2]; ac_rfl

/-! ## Theorems 3 & 4: Non-Commutative Associative Unital Algebra Resolvent & Cycle Threshold -/

public structure AssocUnitalAlg (A : Type) where
  zero : A
  one  : A
  add  : A → A → A
  neg  : A → A
  mul  : A → A → A
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm  : ∀ x y, add x y = add y x
  zero_add  : ∀ x, add zero x = x
  add_neg   : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul   : ∀ x, mul one x = x
  mul_one   : ∀ x, mul x one = x
  left_distrib  : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

private theorem alg_add_zero {A : Type} (alg : AssocUnitalAlg A) (x : A) :
    alg.add x alg.zero = x := by rw [alg.add_comm, alg.zero_add]

private theorem alg_neg_add {A : Type} (alg : AssocUnitalAlg A) (x : A) :
    alg.add (alg.neg x) x = alg.zero := by rw [alg.add_comm, alg.add_neg]

private theorem alg_mul_zero {A : Type} (alg : AssocUnitalAlg A) (x : A) :
    alg.mul x alg.zero = alg.zero := by
  have h2 : alg.add (alg.mul x alg.zero) (alg.mul x alg.zero) = alg.mul x alg.zero := by
    rw [← alg.left_distrib, alg.zero_add]
  calc alg.mul x alg.zero
      = alg.add (alg.mul x alg.zero) alg.zero := (alg_add_zero alg _).symm
    _ = alg.add (alg.mul x alg.zero) (alg.add (alg.mul x alg.zero) (alg.neg (alg.mul x alg.zero))) := by
        rw [alg.add_neg]
    _ = alg.add (alg.add (alg.mul x alg.zero) (alg.mul x alg.zero)) (alg.neg (alg.mul x alg.zero)) := by
        rw [← alg.add_assoc]
    _ = alg.add (alg.mul x alg.zero) (alg.neg (alg.mul x alg.zero)) := by rw [h2]
    _ = alg.zero := alg.add_neg _

private theorem alg_zero_mul {A : Type} (alg : AssocUnitalAlg A) (x : A) :
    alg.mul alg.zero x = alg.zero := by
  have h2 : alg.add (alg.mul alg.zero x) (alg.mul alg.zero x) = alg.mul alg.zero x := by
    rw [← alg.right_distrib, alg.zero_add]
  calc alg.mul alg.zero x
      = alg.add (alg.mul alg.zero x) alg.zero := (alg_add_zero alg _).symm
    _ = alg.add (alg.mul alg.zero x) (alg.add (alg.mul alg.zero x) (alg.neg (alg.mul alg.zero x))) := by
        rw [alg.add_neg]
    _ = alg.add (alg.add (alg.mul alg.zero x) (alg.mul alg.zero x)) (alg.neg (alg.mul alg.zero x)) := by
        rw [← alg.add_assoc]
    _ = alg.add (alg.mul alg.zero x) (alg.neg (alg.mul alg.zero x)) := by rw [h2]
    _ = alg.zero := alg.add_neg _

private theorem alg_neg_unique {A : Type} (alg : AssocUnitalAlg A) (x y : A)
    (h : alg.add x y = alg.zero) : y = alg.neg x := by
  calc y = alg.add alg.zero y := (alg.zero_add y).symm
    _ = alg.add (alg.add (alg.neg x) x) y := by rw [alg_neg_add]
    _ = alg.add (alg.neg x) (alg.add x y) := by rw [alg.add_assoc]
    _ = alg.add (alg.neg x) alg.zero := by rw [h]
    _ = alg.neg x := alg_add_zero alg _

private theorem alg_mul_neg {A : Type} (alg : AssocUnitalAlg A) (x y : A) :
    alg.mul x (alg.neg y) = alg.neg (alg.mul x y) := by
  apply alg_neg_unique alg (alg.mul x y)
  rw [← alg.left_distrib, alg.add_neg, alg_mul_zero]

private theorem alg_neg_mul {A : Type} (alg : AssocUnitalAlg A) (x y : A) :
    alg.mul (alg.neg x) y = alg.neg (alg.mul x y) := by
  apply alg_neg_unique alg (alg.mul x y)
  rw [← alg.right_distrib, alg.add_neg, alg_zero_mul]

@[expose] public def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

private theorem sumSq_coercive (c : Int) (hc : 0 ≤ c) :
    ∀ (l : List Int), (∀ x ∈ l, c ≤ x) → (l.length : Int) * (c * c) ≤ sumSq l
  | [], _ => by show (0 : Int) * (c * c) ≤ 0; rw [Int.zero_mul]; exact Int.le_refl 0
  | x :: xs, hall => by
    have hx : c ≤ x := hall x List.mem_cons_self
    have ih := sumSq_coercive c hc xs (fun y hy => hall y (List.mem_cons_of_mem x hy))
    have hsq : c * c ≤ x * x :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hx hc)
        (Int.mul_le_mul_of_nonneg_right hx (Int.le_trans hc hx))
    show ((xs.length + 1 : Nat) : Int) * (c * c) ≤ x * x + sumSq xs
    have hlen : ((xs.length + 1 : Nat) : Int) * (c * c) = c * c + (xs.length : Int) * (c * c) := by
      have ho : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := rfl
      rw [ho, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [hlen]
    exact Int.add_le_add hsq ih

/-- 3. Closed-form non-commutative Schatten–Riesz resolvent equivalence & singular-value divergence. -/
public theorem schatten_riesz_associative_resolvent_equivalence
    {A : Type} (alg : AssocUnitalAlg A) (T R : A)
    (hLeft : alg.mul (alg.add alg.one T) R = alg.one)
    (hRight : alg.mul R (alg.add alg.one T) = alg.one)
    (normSp normOp : A → Int)
    (hNeg : ∀ X, normSp (alg.neg X) = normSp X)
    (hIdeal : ∀ X Y, normSp (alg.mul X Y) ≤ normOp X * normSp Y)
    (c : Int) (hc : 0 ≤ c) (s : List Int) (hs : ∀ x ∈ s, c ≤ x) :
    let S := alg.add R (alg.neg alg.one)
    S = alg.neg (alg.mul T R) ∧
    S = alg.neg (alg.mul R T) ∧
    T = alg.neg (alg.mul S (alg.add alg.one T)) ∧
    T = alg.neg (alg.mul (alg.add alg.one T) S) ∧
    normSp S ≤ normOp R * normSp T ∧
    normSp T ≤ normOp (alg.add alg.one T) * normSp S ∧
    (s.length : Int) * (c * c) ≤ sumSq s := by
  intro S
  have hTR : alg.add (alg.mul T R) S = alg.zero := by
    dsimp [S]
    have hexp : alg.mul (alg.add alg.one T) R = alg.add R (alg.mul T R) := by
      rw [alg.right_distrib, alg.one_mul]
    rw [hLeft] at hexp
    calc alg.add (alg.mul T R) (alg.add R (alg.neg alg.one))
        = alg.add (alg.add R (alg.mul T R)) (alg.neg alg.one) := by
          rw [← alg.add_assoc, alg.add_comm (alg.mul T R) R]
      _ = alg.add alg.one (alg.neg alg.one) := by rw [← hexp]
      _ = alg.zero := alg.add_neg alg.one
  have hS1 : S = alg.neg (alg.mul T R) := alg_neg_unique alg (alg.mul T R) S hTR
  have hRT : alg.add (alg.mul R T) S = alg.zero := by
    dsimp [S]
    have hexp : alg.mul R (alg.add alg.one T) = alg.add R (alg.mul R T) := by
      rw [alg.left_distrib, alg.mul_one]
    rw [hRight] at hexp
    calc alg.add (alg.mul R T) (alg.add R (alg.neg alg.one))
        = alg.add (alg.add R (alg.mul R T)) (alg.neg alg.one) := by
          rw [← alg.add_assoc, alg.add_comm (alg.mul R T) R]
      _ = alg.add alg.one (alg.neg alg.one) := by rw [← hexp]
      _ = alg.zero := alg.add_neg alg.one
  have hS2 : S = alg.neg (alg.mul R T) := alg_neg_unique alg (alg.mul R T) S hRT
  have hT1 : T = alg.neg (alg.mul S (alg.add alg.one T)) := by
    apply alg_neg_unique alg (alg.mul S (alg.add alg.one T)) T
    dsimp [S]
    rw [alg.right_distrib, hRight, alg_neg_mul, alg.one_mul]
    calc alg.add (alg.add alg.one (alg.neg (alg.add alg.one T))) T
        = alg.add alg.one (alg.add (alg.neg (alg.add alg.one T)) T) := by rw [alg.add_assoc]
      _ = alg.add (alg.add alg.one T) (alg.neg (alg.add alg.one T)) := by
          rw [alg.add_comm (alg.neg _) T, ← alg.add_assoc]
      _ = alg.zero := alg.add_neg _
  have hT2 : T = alg.neg (alg.mul (alg.add alg.one T) S) := by
    apply alg_neg_unique alg (alg.mul (alg.add alg.one T) S) T
    dsimp [S]
    rw [alg.left_distrib, hLeft, alg_mul_neg, alg.mul_one]
    calc alg.add (alg.add alg.one (alg.neg (alg.add alg.one T))) T
        = alg.add alg.one (alg.add (alg.neg (alg.add alg.one T)) T) := by rw [alg.add_assoc]
      _ = alg.add (alg.add alg.one T) (alg.neg (alg.add alg.one T)) := by
          rw [alg.add_comm (alg.neg _) T, ← alg.add_assoc]
      _ = alg.zero := alg.add_neg _
  have hBoundS : normSp S ≤ normOp R * normSp T := by
    have hL : normSp S = normSp (alg.mul R T) := by rw [congrArg normSp hS2, hNeg]
    rw [hL]; exact hIdeal R T
  have hBoundT : normSp T ≤ normOp (alg.add alg.one T) * normSp S := by
    have hL : normSp T = normSp (alg.mul (alg.add alg.one T) S) := by
      rw [congrArg normSp hT2, hNeg]
    rw [hL]; exact hIdeal (alg.add alg.one T) S
  exact ⟨hS1, hS2, hT1, hT2, hBoundS, hBoundT, sumSq_coercive c hc s hs⟩

/-- 4. Exact if-and-only-if cycle-rearrangement dilution dichotomy over `QVal` (`4 ≤ r`). -/
public theorem cycle_dilution_iff_threshold_r4 (r : Int) (_hr2 : 2 ≤ r) :
    (∀ (p q : Int), 0 < p → p < q →
      let c := qMake p q
      qLt (qDiv (qAdd (qOfInt 1) c) (qAdd (qOfInt (r - 1)) c)) (qMake 1 2) ∧
      qLt (qMul (qOfInt 2) (qAdd (qOfInt 1) (qMul c c))) (qOfInt r)) ↔
    4 ≤ r := by
  constructor
  · intro hall
    have h45 := (hall 4 5 (by decide) (by decide)).2
    dsimp [qLt, qPos, qSub, qMul, qAdd, qOfInt, qMake] at h45
    omega
  · intro hr4 p q hp hpq
    have hq : 0 < q := Int.lt_trans hp hpq
    dsimp [qLt, qPos, qSub, qDiv, qInv, qAdd, qMul, qOfInt, qMake]
    simp only [Int.one_mul, Int.mul_one]
    constructor
    · have hrm3 : 3 * q ≤ (r - 1) * q := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hq)
      have hnum_pos : 0 < q * ((r - 1) * q + p) - (q + p) * q * 2 := by
        rw [Int.mul_add q ((r - 1) * q) p, Int.add_mul q p q, Int.add_mul (q * q) (p * q) 2,
            Int.mul_comm q p]
        have h3q2 : 3 * (q * q) ≤ q * ((r - 1) * q) := by
          rw [Int.mul_comm q ((r - 1) * q), ← Int.mul_assoc 3 q q]
          exact Int.mul_le_mul_of_nonneg_right hrm3 (Int.le_of_lt hq)
        have hpq_lt : p * q < q * q := Int.mul_lt_mul_of_pos_right hpq hq
        omega
      have hden_pos : 0 < 2 * (q * ((r - 1) * q + p)) :=
        Int.mul_pos (by decide) (Int.mul_pos hq (by omega))
      exact Int.mul_pos hnum_pos hden_pos
    · have hp2_lt : p * p < q * q :=
        Int.lt_trans (Int.mul_lt_mul_of_pos_left hpq hp) (Int.mul_lt_mul_of_pos_right hpq hq)
      have hq2_pos : 0 < q * q := Int.mul_pos hq hq
      have h4_le : 4 * (q * q) ≤ r * (q * q) :=
        Int.mul_le_mul_of_nonneg_right hr4 (Int.le_of_lt hq2_pos)
      exact Int.mul_pos (by omega) hq2_pos

/-! ## Theorems 5 & 6: Projection-Exhaustion Trajectories & Pell Continued Fractions -/

@[expose] public def maxInt (x y : Int) : Int :=
  ((x - y).toNat : Int) + y

private theorem toNat_nonneg_and_le (z : Int) :
    0 ≤ (z.toNat : Int) ∧ z ≤ (z.toNat : Int) :=
  @Int.casesOn (fun w => 0 ≤ (w.toNat : Int) ∧ w ≤ (w.toNat : Int)) z
    (fun n => ⟨Int.natCast_nonneg n, Int.le_refl (n : Int)⟩)
    (fun k => ⟨Int.le_refl 0, Int.le_of_lt (Int.negSucc_lt_zero k)⟩)

@[expose] public def liftExhaustionStep (prev : Int × Int × Int) (uv : Int × Int) :
    Int × Int × Int :=
  let m1 := maxInt (prev.2.1 + uv.1 + 1) (prev.1 + 1)
  let aNew := maxInt (prev.2.2 + uv.2 + 1) m1
  (aNew, aNew - uv.1, aNew - uv.2)

@[expose] public def exhaustionTerminal : (Int × Int × Int) → List (Int × Int) → (Int × Int × Int)
  | state, [] => state
  | state, uv :: rest => exhaustionTerminal (liftExhaustionStep state uv) rest

@[expose] public def threeSectorTrace (abc : Int × Int × Int) (c halfDeltaEta : QVal) : QVal :=
  qMul halfDeltaEta
    (qSub (qSub (qMul (qOfInt abc.1) (qAdd (qOfInt 1) c)) (qOfInt abc.2.1))
          (qMul c (qOfInt abc.2.2)))

private theorem maxInt_ge_alg (d x y : Int) (h0 : 0 ≤ d) (hxy : x - y ≤ d) :
    x ≤ d + y ∧ y ≤ d + y :=
  ⟨by omega, by omega⟩

private theorem maxInt_ge (x y : Int) : x ≤ maxInt x y ∧ y ≤ maxInt x y :=
  maxInt_ge_alg ((x - y).toNat : Int) x y
    (toNat_nonneg_and_le (x - y)).1 (toNat_nonneg_and_le (x - y)).2

private theorem step_advances_alg (p1 p2 p3 u v m1 aNew : Int)
    (hm1a : p2 + u + 1 ≤ m1) (hm1b : p1 + 1 ≤ m1)
    (ha1 : p3 + v + 1 ≤ aNew) (ha2 : m1 ≤ aNew) :
    p1 + 1 ≤ aNew ∧ p2 + 1 ≤ aNew - u ∧ p3 + 1 ≤ aNew - v ∧
    aNew - (aNew - u) = u ∧ aNew - (aNew - v) = v :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem step_advances (prev : Int × Int × Int) (uv : Int × Int) :
    prev.1 + 1 ≤ (liftExhaustionStep prev uv).1 ∧
    prev.2.1 + 1 ≤ (liftExhaustionStep prev uv).2.1 ∧
    prev.2.2 + 1 ≤ (liftExhaustionStep prev uv).2.2 ∧
    (liftExhaustionStep prev uv).1 - (liftExhaustionStep prev uv).2.1 = uv.1 ∧
    (liftExhaustionStep prev uv).1 - (liftExhaustionStep prev uv).2.2 = uv.2 :=
  let m1 := maxInt (prev.2.1 + uv.1 + 1) (prev.1 + 1)
  let aNew := maxInt (prev.2.2 + uv.2 + 1) m1
  have hm1 := maxInt_ge (prev.2.1 + uv.1 + 1) (prev.1 + 1)
  have ha := maxInt_ge (prev.2.2 + uv.2 + 1) m1
  step_advances_alg prev.1 prev.2.1 prev.2.2 uv.1 uv.2 m1 aNew hm1.1 hm1.2 ha.1 ha.2

private theorem rank_nil_alg (a b c : Int) :
    a + (0 : Int) ≤ a ∧ b + (0 : Int) ≤ b ∧ c + (0 : Int) ≤ c :=
  ⟨by omega, by omega, by omega⟩

private theorem rank_cons_alg (i1 i2 i3 m1 m2 m3 f1 f2 f3 : Int) (n : Nat)
    (s1 : i1 + 1 ≤ m1) (s2 : i2 + 1 ≤ m2) (s3 : i3 + 1 ≤ m3)
    (h1 : m1 + (n : Int) ≤ f1) (h2 : m2 + (n : Int) ≤ f2) (h3 : m3 + (n : Int) ≤ f3) :
    i1 + ((n + 1 : Nat) : Int) ≤ f1 ∧
    i2 + ((n + 1 : Nat) : Int) ≤ f2 ∧
    i3 + ((n + 1 : Nat) : Int) ≤ f3 :=
  ⟨by omega, by omega, by omega⟩

private theorem terminal_rank_growth (targets : List (Int × Int)) :
    ∀ (init : Int × Int × Int),
      init.1 + (targets.length : Int) ≤ (exhaustionTerminal init targets).1 ∧
      init.2.1 + (targets.length : Int) ≤ (exhaustionTerminal init targets).2.1 ∧
      init.2.2 + (targets.length : Int) ≤ (exhaustionTerminal init targets).2.2 := by
  induction targets with
  | nil =>
    intro init
    exact rank_nil_alg init.1 init.2.1 init.2.2
  | cons uv rest ih =>
    intro init
    have hs := step_advances init uv
    have hi := ih (liftExhaustionStep init uv)
    exact rank_cons_alg init.1 init.2.1 init.2.2
      (liftExhaustionStep init uv).1 (liftExhaustionStep init uv).2.1 (liftExhaustionStep init uv).2.2
      (exhaustionTerminal (liftExhaustionStep init uv) rest).1
      (exhaustionTerminal (liftExhaustionStep init uv) rest).2.1
      (exhaustionTerminal (liftExhaustionStep init uv) rest).2.2
      rest.length hs.1 hs.2.1 hs.2.2.1 hi.1 hi.2.1 hi.2.2

private theorem bounds_pack_alg (len f1 f2 f3 p1 p2 p3 n1 n2 n3 : Int)
    (t1 : 0 + len ≤ f1) (t2 : 0 + len ≤ f2) (t3 : 0 + len ≤ f3)
    (s1 : p1 + 1 ≤ n1) (s2 : p2 + 1 ≤ n2) (s3 : p3 + 1 ≤ n3) :
    len ≤ f1 ∧ len ≤ f2 ∧ len ≤ f3 ∧ p1 < n1 ∧ p2 < n2 ∧ p3 < n3 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- 5. End-to-end `M`-step Kronecker projection-exhaustion trajectory & closed-form trace theorem. -/
public theorem kronecker_exhaustion_trajectory_and_trace
    (targets : List (Int × Int)) (prev : Int × Int × Int) (uv : Int × Int)
    (c halfDeltaEta : QVal) :
    let fin := exhaustionTerminal (0, 0, 0) targets
    let nxt := liftExhaustionStep prev uv
    (targets.length : Int) ≤ fin.1 ∧
    (targets.length : Int) ≤ fin.2.1 ∧
    (targets.length : Int) ≤ fin.2.2 ∧
    prev.1 < nxt.1 ∧ prev.2.1 < nxt.2.1 ∧ prev.2.2 < nxt.2.2 ∧
    qEq (threeSectorTrace nxt c halfDeltaEta)
        (qMul halfDeltaEta (qAdd (qOfInt uv.1) (qMul c (qOfInt uv.2)))) := by
  intro fin nxt
  have ht := terminal_rank_growth targets (0, 0, 0)
  have hs := step_advances prev uv
  have hb := bounds_pack_alg (targets.length : Int) fin.1 fin.2.1 fin.2.2
    prev.1 prev.2.1 prev.2.2 nxt.1 nxt.2.1 nxt.2.2
    ht.1 ht.2.1 ht.2.2 hs.1 hs.2.1 hs.2.2.1
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, ?_⟩
  let A := nxt.1
  let B := nxt.2.1
  let C := nxt.2.2
  have hu : uv.1 = A - B := hs.2.2.2.1.symm
  have hv : uv.2 = A - C := hs.2.2.2.2.symm
  dsimp [threeSectorTrace, qEq, qMul, qAdd, qSub, qOfInt]
  simp only [Int.one_mul, Int.mul_one]
  change (halfDeltaEta.num * ((A * (c.den + c.num) - B * c.den) * c.den - (c.num * C) * c.den)) *
      (halfDeltaEta.den * c.den) =
      (halfDeltaEta.num * (uv.1 * c.den + c.num * uv.2)) * (halfDeltaEta.den * (c.den * c.den))
  rw [hu, hv]
  have hcore : (A * (c.den + c.num) - B * c.den) * c.den - (c.num * C) * c.den =
      ((A - B) * c.den + c.num * (A - C)) * c.den := by
    rw [← Int.sub_mul]
    apply congrArg (· * c.den)
    rw [Int.mul_add A c.den c.num, Int.sub_mul A B c.den, Int.mul_sub c.num A C,
        Int.mul_comm A c.num]
    omega
  rw [hcore]; ac_rfl

@[expose] public def pellPair : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 =>
    let pq := pellPair k
    (pq.1 + 2 * pq.2, pq.1 + pq.2)

@[expose] public def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

@[expose] public def pow2Int : Nat → Int
  | 0 => 1
  | k + 1 => 2 * pow2Int k

private theorem pell_invariant_and_growth :
    ∀ k : Nat,
      (pellPair k).1 * (pellPair k).1 - 2 * ((pellPair k).2 * (pellPair k).2) = altSign k ∧
      1 ≤ (pellPair k).1 ∧ (k : Int) ≤ (pellPair k).2 ∧ pow2Int k ≤ (pellPair k).1 + (pellPair k).2
  | 0 => by decide
  | k + 1 => by
    rcases pell_invariant_and_growth k with ⟨hdet, hp1, hqk, hpow⟩
    dsimp [pellPair, altSign, pow2Int]
    let p := (pellPair k).1
    let q := (pellPair k).2
    change (p + 2 * q) * (p + 2 * q) - 2 * ((p + q) * (p + q)) = -altSign k ∧
           1 ≤ p + 2 * q ∧ ((k + 1 : Nat) : Int) ≤ p + q ∧ 2 * pow2Int k ≤ (p + 2 * q) + (p + q)
    have halg : (p + 2 * q) * (p + 2 * q) - 2 * ((p + q) * (p + q)) =
        -(p * p - 2 * (q * q)) := by
      rw [Int.add_mul p (2 * q) (p + 2 * q), Int.mul_add p p (2 * q), Int.mul_add (2 * q) p (2 * q)]
      rw [Int.add_mul p q (p + q), Int.mul_add p p q, Int.mul_add q p q]
      rw [Int.mul_add 2 (p * p + p * q) (q * p + q * q),
          Int.mul_add 2 (p * p) (p * q), Int.mul_add 2 (q * p) (q * q)]
      have t1 : p * (2 * q) = 2 * (p * q) := by ac_rfl
      have t2 : 2 * q * p = 2 * (p * q) := by ac_rfl
      have t3 : 2 * q * (2 * q) = 4 * (q * q) := by ac_rfl
      have t4 : q * p = p * q := Int.mul_comm q p
      rw [t1, t2, t3, t4]
      omega
    rw [halg, hdet]
    exact ⟨rfl, by omega, by omega, by omega⟩

private theorem nat_sq_ne_two_mul_sq : ∀ (n p q : Nat),
    p + q ≤ n → 0 < q → p * p ≠ 2 * (q * q)
  | 0, _, q, hle, hq => by omega
  | n + 1, p, q, hle, hq => by
    intro heq
    have hp_even : p % 2 = 0 := by
      have hmod0 : (p * p) % 2 = 0 := by omega
      have hmul : (p * p) % 2 = ((p % 2) * (p % 2)) % 2 := Nat.mul_mod p p 2
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exact h0
      · rw [h1] at hmul; omega
    let p' := p / 2
    have hp_eq : p = 2 * p' := by dsimp [p']; omega
    have hq_sq : q * q = 2 * (p' * p') := by
      rw [hp_eq] at heq
      have hmul : (2 * p') * (2 * p') = 2 * (2 * (p' * p')) := by ac_rfl
      rw [hmul] at heq; omega
    have hp'_pos : 0 < p' := by
      have := Nat.mul_pos hq hq
      rcases Nat.eq_zero_or_pos p' with hz | hpos
      · rw [hz] at hq_sq; omega
      · exact hpos
    exact nat_sq_ne_two_mul_sq n q p' (by dsimp [p']; omega) hp'_pos hq_sq

private theorem nat_sq_ne_three_mul_sq : ∀ (n p q : Nat),
    p + q ≤ n → 0 < q → p * p ≠ 3 * (q * q)
  | 0, _, q, hle, hq => by omega
  | n + 1, p, q, hle, hq => by
    intro heq
    have hp_div3 : p % 3 = 0 := by
      have hmod0 : (p * p) % 3 = 0 := by omega
      have hmul : (p * p) % 3 = ((p % 3) * (p % 3)) % 3 := Nat.mul_mod p p 3
      have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · exact h0
      · rw [h1] at hmul; omega
      · rw [h2] at hmul; omega
    let p' := p / 3
    have hp_eq : p = 3 * p' := by dsimp [p']; omega
    have hq_sq : q * q = 3 * (p' * p') := by
      rw [hp_eq] at heq
      have hmul : (3 * p') * (3 * p') = 3 * (3 * (p' * p')) := by ac_rfl
      rw [hmul] at heq; omega
    have hp'_pos : 0 < p' := by
      have := Nat.mul_pos hq hq
      rcases Nat.eq_zero_or_pos p' with hz | hpos
      · rw [hz] at hq_sq; omega
      · exact hpos
    exact nat_sq_ne_three_mul_sq n q p' (by dsimp [p']; omega) hp'_pos hq_sq

private theorem int_natAbs_sq_eq (z : Int) : ((z.natAbs * z.natAbs : Nat) : Int) = z * z := by
  cases z with
  | ofNat k => rfl
  | negSucc k =>
    simp only [Int.natAbs]
    rw [Int.negSucc_eq k, Int.neg_mul_neg]
    rfl

/-- 6. Irrationality of `√2` and `√3` together with closed-form Pell continued-fraction exponential
    Diophantine contraction (`p_k² - 2 q_k² = (-1)^k`, `2^k ≤ p_k + q_k`, `(p_k/q_k)² - 2 = (-1)^k/q_k²`). -/
public theorem pell_continued_fraction_diophantine_contraction
    (a b : Int) (hb : b ≠ 0) (k : Nat) :
    (a * a ≠ 2 * (b * b) ∧ a * a ≠ 3 * (b * b)) ∧
    (let pq := pellPair (k + 1)
     let r := qMake pq.1 pq.2
     let q2 := qMake (altSign (k + 1)) (pq.2 * pq.2)
     qValid r ∧
     pq.1 * pq.1 - 2 * (pq.2 * pq.2) = altSign (k + 1) ∧
     pow2Int (k + 1) ≤ pq.1 + pq.2 ∧
     qEq (qSub (qMul r r) (qOfInt 2)) q2) := by
  have hb_pos : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  have ha_sq := int_natAbs_sq_eq a
  have hb_sq := int_natAbs_sq_eq b
  have hirr2 : a * a ≠ 2 * (b * b) := by
    intro heq
    have hnat : a.natAbs * a.natAbs = 2 * (b.natAbs * b.natAbs) := by
      apply Int.ofNat.inj
      change ((a.natAbs * a.natAbs : Nat) : Int) = (2 : Int) * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [ha_sq, hb_sq]; exact heq
    exact nat_sq_ne_two_mul_sq (a.natAbs + b.natAbs) a.natAbs b.natAbs (Nat.le_refl _) hb_pos hnat
  have hirr3 : a * a ≠ 3 * (b * b) := by
    intro heq
    have hnat : a.natAbs * a.natAbs = 3 * (b.natAbs * b.natAbs) := by
      apply Int.ofNat.inj
      change ((a.natAbs * a.natAbs : Nat) : Int) = (3 : Int) * ((b.natAbs * b.natAbs : Nat) : Int)
      rw [ha_sq, hb_sq]; exact heq
    exact nat_sq_ne_three_mul_sq (a.natAbs + b.natAbs) a.natAbs b.natAbs (Nat.le_refl _) hb_pos hnat
  rcases pell_invariant_and_growth (k + 1) with ⟨hdet, _, hqk, hpow⟩
  refine ⟨⟨hirr2, hirr3⟩, by dsimp [qValid, qMake]; omega, hdet, hpow, ?_⟩
  dsimp [qEq, qSub, qMul, qOfInt, qMake]
  have hsub : (pellPair (k + 1)).1 * (pellPair (k + 1)).1 * 1 -
      2 * ((pellPair (k + 1)).2 * (pellPair (k + 1)).2) = altSign (k + 1) := by omega
  rw [hsub, Int.mul_one]

end HS3NullConeHagedorn
