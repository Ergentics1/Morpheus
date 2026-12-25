/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Constructive Rational Field `QVal` & Equivalence Congruence Algebra

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) constructive rational arithmetic and decidable
ordering/equivalence infrastructure shared across `HorizonMetaAnalysis`.
-/

namespace HorizonMetaAnalysis

public structure QVal where
  num : Int
  den : Int
  deriving DecidableEq

@[expose] public def qValid (a : QVal) : Prop := a.den ≠ 0
@[expose] public def qPosDen (a : QVal) : Prop := 0 < a.den
@[expose] public def qOfInt (n : Int) : QVal := { num := n, den := 1 }
@[expose] public def qMake (n d : Int) : QVal := { num := n, den := d }
@[expose] public def qEq (a b : QVal) : Prop := a.num * b.den = b.num * a.den
@[expose] public def qPos (a : QVal) : Prop := 0 < a.num * a.den
@[expose] public def qNonneg (a : QVal) : Prop := 0 ≤ a.num * a.den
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
@[expose] public def qLe (a b : QVal) : Prop := qNonneg (qSub b a)

public instance (a : QVal) : Decidable (qValid a) :=
  inferInstanceAs (Decidable (a.den ≠ 0))

public instance (a b : QVal) : Decidable (qEq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

public instance (a : QVal) : Decidable (qPos a) :=
  inferInstanceAs (Decidable (0 < a.num * a.den))

public instance (a : QVal) : Decidable (qNonneg a) :=
  inferInstanceAs (Decidable (0 ≤ a.num * a.den))

public instance (a b : QVal) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (0 < (qSub b a).num * (qSub b a).den))

public instance (a b : QVal) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (0 ≤ (qSub b a).num * (qSub b a).den))

public theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

public theorem sq_pos_int {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne hx with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

public theorem mul_ne_zero_int {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h0 | h0
  · exact ha h0
  · exact hb h0

public theorem qEq_refl (a : QVal) : qEq a a := rfl
public theorem qEq_symm {a b : QVal} (h : qEq a b) : qEq b a := Eq.symm h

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

end HorizonMetaAnalysis
