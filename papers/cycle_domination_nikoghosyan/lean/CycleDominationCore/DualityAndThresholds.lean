/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Cycle Domination Duality, Six-Regime Partition, Arc Spacing, and Kelmans Potential

Self-contained, zero-Mathlib, choice-free Lean 4.36.0 proofs of the six universal algebraic
and combinatorial foundations underlying the discharge of Nikoghosyan (2009) Theorems 1-2
and Li & Ning (2021) Theorem 1.1:
  1. Integer degree-bound equivalence and exact duality involution `lam <-> delta - lam + 1`.
  2. Quadratic product domination proving `Theorem 2 + component bound -> Theorem 1` (CD_lam).
  3. Exhaustive six-regime partition of the `(lam, delta, t)` parameter space.
  4. Universal cyclic arc-partitioning spacing lower bound over arbitrary arc lists.
  5. Exact Kelmans shift degree-sum invariance and strict quadratic potential increase `2*a*b`.
  6. Parametric Nikoghosyan extremal join family `K_lam vee (lam+1) K_a` attaining equality.
-/

public section

namespace CycleDominationCore

/-- Theorem 1: Integer degree-bound equivalence and exact duality involution
`mu = delta - lam + 1` preserving `(delta - lam + 2) * (lam + 1)` and strictly descending
when `delta - lam + 2 < lam`. -/
theorem nikoghosyan_degree_equiv_and_duality (n delta lam : Nat)
    (hlam1 : 1 ≤ lam) (hlamd : lam ≤ delta) :
    let mu := delta - lam + 1
    ((n + 2 ≤ (delta - lam + 2) * (lam + 1)) ↔
      (n + 2 + (lam - 2) * (lam + 1) ≤ delta * (lam + 1) ∨ lam ≤ 1 ∧ n + 2 ≤ (delta + 1) * 2)) ∧
    1 ≤ mu ∧ mu ≤ delta ∧
    delta - mu + 1 = lam ∧
    (delta - lam + 2) * (lam + 1) = (delta - mu + 2) * (mu + 1) ∧
    (delta - lam + 2 < lam → mu < lam ∧ lam * (delta - lam + 2) = (mu + 1) * (delta - mu + 1)) := by
  intro mu
  have h0 : (n + 2 ≤ (delta - lam + 2) * (lam + 1)) ↔
      (n + 2 + (lam - 2) * (lam + 1) ≤ delta * (lam + 1) ∨ lam ≤ 1 ∧ n + 2 ≤ (delta + 1) * 2) := by
    cases Nat.lt_or_ge lam 2 with
    | inl hlt2 =>
      have hlam_eq : lam = 1 := by omega
      subst hlam_eq
      constructor
      · intro h
        have hsub : delta - 1 + 2 = delta + 1 := by omega
        rw [hsub] at h
        exact Or.inr ⟨Nat.le_refl 1, h⟩
      · intro h
        cases h with
        | inl hl =>
          have hsub : 1 - 2 = 0 := rfl
          rw [hsub, Nat.zero_mul, Nat.add_zero] at hl
          have : delta * 2 ≤ (delta - 1 + 2) * 2 := by omega
          exact Nat.le_trans hl this
        | inr hr =>
          have hsub : delta - 1 + 2 = delta + 1 := by omega
          rw [hsub]
          exact hr.2
    | inr hge2 =>
      have hsub : delta - lam + 2 = delta - (lam - 2) := by omega
      have hle_d : lam - 2 ≤ delta := by omega
      have hmul : (delta - (lam - 2)) * (lam + 1) + (lam - 2) * (lam + 1) = delta * (lam + 1) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hle_d]
      constructor
      · intro h
        left
        rw [hsub] at h
        have := Nat.add_le_add_right h ((lam - 2) * (lam + 1))
        rw [hmul] at this
        exact this
      · intro h
        cases h with
        | inl hl =>
          rw [hsub]
          have : n + 2 + (lam - 2) * (lam + 1) ≤
              (delta - (lam - 2)) * (lam + 1) + (lam - 2) * (lam + 1) := by
            rw [hmul]; exact hl
          exact Nat.le_of_add_le_add_right this
        | inr hr =>
          exact absurd hr.1 (Nat.not_le_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hge2))
  have h1 : 1 ≤ mu := by omega
  have h2 : mu ≤ delta := by omega
  have h3 : delta - mu + 1 = lam := by omega
  have h4 : (delta - lam + 2) * (lam + 1) = (delta - mu + 2) * (mu + 1) := by
    have hA : delta - lam + 2 = mu + 1 := by omega
    have hB : delta - mu + 2 = lam + 1 := by omega
    rw [hA, hB, Nat.mul_comm]
  have h5 : delta - lam + 2 < lam →
      mu < lam ∧ lam * (delta - lam + 2) = (mu + 1) * (delta - mu + 1) := by
    intro hlt
    have hm : mu < lam := by omega
    have hA : delta - lam + 2 = mu + 1 := by omega
    have hB : delta - mu + 1 = lam := by omega
    rw [hA, hB, Nat.mul_comm]
    exact ⟨hm, rfl⟩
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Theorem 2: Quadratic product domination bridging Nikoghosyan's Theorem 2 and the
component-circumference bound to Nikoghosyan's Theorem 1 (CD_lam-cycle). For all
`lam <= t <= delta - lam`, the algebraic margin `(t - lam) * (delta - lam - t + 1) >= 0`
yields `(delta - lam + 2) * (lam + 1) <= (t + 1) * (delta - t + 1) + (t + 1)`. -/
theorem thm2_implies_thm1_quadratic_domination (delta lam t : Nat)
    (hlam_t : lam ≤ t) (ht_dl : t ≤ delta - lam) (hlam_d : lam ≤ delta) :
    (t + 1) * (delta - t + 1) + (t + 1) =
      (delta - lam + 2) * (lam + 1) + (t - lam) * (delta - lam - t + 1) ∧
    (delta - lam + 2) * (lam + 1) ≤ (t + 1) * (delta - t + 1) + (t + 1) ∧
    (delta - lam + 2) * (lam + 1) = lam * (delta - lam + 2) + (delta - lam + 2) := by
  -- Express `t = lam + u` and `delta - lam - t = v` cleanly in Nat (zero subtraction, zero Int casts!)
  let u := t - lam
  let v := delta - lam - t
  have ht : t = lam + u := by omega
  have hdt : delta - t = lam + v := by omega
  have hdl : delta - lam = lam + u + v := by omega
  have hnat : (t + 1) * (delta - t + 1) + (t + 1) =
      (delta - lam + 2) * (lam + 1) + (t - lam) * (delta - lam - t + 1) := by
    change (t + 1) * (delta - t + 1) + (t + 1) =
      (delta - lam + 2) * (lam + 1) + u * (v + 1)
    rw [hdt, ht, hdl]
    -- Pure Nat polynomial identity in (lam, u, v)
    have hL : (lam + u + 1) * (lam + v + 1) + (lam + u + 1) =
        lam * lam + lam * v + u * lam + u * v + 3 * lam + 2 * u + v + 2 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul,
          Nat.mul_add, Nat.mul_add, Nat.mul_one,
          Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    have hR : (lam + u + v + 2) * (lam + 1) + u * (v + 1) =
        lam * lam + u * lam + v * lam + u * v + 3 * lam + 2 * u + v + 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul,
          Nat.mul_add, Nat.mul_one]
      omega
    rw [hL, hR, Nat.mul_comm v lam]
    omega
  have hle : (delta - lam + 2) * (lam + 1) ≤ (t + 1) * (delta - t + 1) + (t + 1) := by
    rw [hnat]
    exact Nat.le_add_right _ _
  have hsplit : (delta - lam + 2) * (lam + 1) = lam * (delta - lam + 2) + (delta - lam + 2) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (delta - lam + 2) lam]
  exact ⟨hnat, hle, hsplit⟩

/-- Six-regime classification of every `(lam, delta, t)` instance of Nikoghosyan's Theorem 2. -/
inductive NikoghosyanRegime where
  | lamOne
  | lamTwo
  | claimIIQuadratic
  | dualityReduction
  | mengerLargeResidual
  | mixedResidual
  deriving DecidableEq, Repr

/-- Explicit constructive regime classifier matching `CycleDomination.lean` &
`CycleDominationDischarge.lean`. -/
def classifyRegime (lam delta t : Nat) : NikoghosyanRegime :=
  if lam = 1 then .lamOne
  else if lam = 2 then .lamTwo
  else if t ≤ delta - lam + 1 then .claimIIQuadratic
  else if delta - lam + 2 < lam then .dualityReduction
  else if 2 * (delta - lam) ≤ t + 1 then .mengerLargeResidual
  else .mixedResidual

/-- Theorem 3: Exhaustive six-regime partition of `(lam, delta, t)` showing that whenever
all five unconditional/reductive regimes are bypassed, the remaining mixed regime satisfies
the exact parameter box `3 <= lam <= q + 2`, `4 <= q`, and `q + 2 <= t <= 2*q - 2`
(`q := delta - lam`) discharged by `CycleDominationDischarge.lean`. -/
theorem six_regime_partition_complete (lam delta t : Nat)
    (hlam1 : 1 ≤ lam) (hlamd : lam ≤ delta) (hcbar : lam - 1 ≤ t) :
    let q := delta - lam
    match classifyRegime lam delta t with
    | .lamOne => lam = 1 ∧ lam * (q + 2) = delta + 1
    | .lamTwo => lam = 2 ∧ lam * (q + 2) = 2 * delta
    | .claimIIQuadratic => 3 ≤ lam ∧ t ≤ q + 1 ∧ lam - 1 ≤ t
    | .dualityReduction => 3 ≤ lam ∧ q + 2 < lam ∧ delta - lam + 1 < lam
    | .mengerLargeResidual => 3 ≤ lam ∧ q + 2 ≤ t ∧ lam ≤ q + 2 ∧ 2 * q ≤ t + 1
    | .mixedResidual => 3 ≤ lam ∧ 4 ≤ q ∧ lam ≤ q + 2 ∧ q + 2 ≤ t ∧ t ≤ 2 * q - 2 := by
  dsimp only [classifyRegime]
  cases h1 : decide (lam = 1)
  · have hn1 : lam ≠ 1 := of_decide_eq_false h1
    rw [ite_eq_right hn1]
    cases h2 : decide (lam = 2)
    · have hn2 : lam ≠ 2 := of_decide_eq_false h2
      rw [ite_eq_right hn2]
      cases h3 : decide (t ≤ delta - lam + 1)
      · have hn3 : ¬ t ≤ delta - lam + 1 := of_decide_eq_false h3
        rw [ite_eq_right hn3]
        cases h4 : decide (delta - lam + 2 < lam)
        · have hn4 : ¬ delta - lam + 2 < lam := of_decide_eq_false h4
          rw [ite_eq_right hn4]
          cases h5 : decide (2 * (delta - lam) ≤ t + 1)
          · have hn5 : ¬ 2 * (delta - lam) ≤ t + 1 := of_decide_eq_false h5
            rw [ite_eq_right hn5]
            exact ⟨by omega, by omega, by omega, by omega, by omega⟩
          · have hy5 : 2 * (delta - lam) ≤ t + 1 := of_decide_eq_true h5
            rw [ite_eq_left hy5]
            exact ⟨by omega, by omega, by omega, by omega⟩
        · have hy4 : delta - lam + 2 < lam := of_decide_eq_true h4
          rw [ite_eq_left hy4]
          exact ⟨by omega, by omega, by omega⟩
      · have hy3 : t ≤ delta - lam + 1 := of_decide_eq_true h3
        rw [ite_eq_left hy3]
        exact ⟨by omega, by omega, by omega⟩
    · have hy2 : lam = 2 := of_decide_eq_true h2
      rw [ite_eq_left hy2]
      exact ⟨hy2, by rw [hy2]; omega⟩
  · have hy1 : lam = 1 := of_decide_eq_true h1
    rw [ite_eq_left hy1]
    exact ⟨hy1, by rw [hy1]; omega⟩

/-- Sum of a list of natural numbers (constructive, zero Mathlib). -/
@[expose] def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Pointwise lower-bound relation `a_i >= s_i + 1` on paired arc/bridge lists. -/
def ArcSpacingValid : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, s :: ss => s + 1 ≤ a ∧ ArcSpacingValid as ss
  | _, _ => False

/-- Theorem 4: Universal cyclic arc-partitioning spacing lower bound.
If `r` consecutive cycle arcs have lengths `a_i >= s_i + 1`, then total cycle order
satisfies `sum a_i >= sum s_i + r`. -/
theorem cyclic_arc_partitioning_spacing_lb :
    ∀ (arcs bridges : List Nat),
      ArcSpacingValid arcs bridges →
      sumNat bridges + arcs.length ≤ sumNat arcs
  | [], [], _ => Nat.le_refl 0
  | a :: as, s :: ss, ⟨hhead, htail⟩ => by
    have ih := cyclic_arc_partitioning_spacing_lb as ss htail
    simp only [sumNat, List.length_cons]
    omega
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

/-- Uniform arc lower bound corollary of Theorem 4 (`r` arcs each `>= d` yield `sum >= r * d`). -/
theorem uniform_arc_spacing_lb (d : Nat) :
    ∀ (arcs : List Nat),
      (∀ a ∈ arcs, d ≤ a) →
      arcs.length * d ≤ sumNat arcs
  | [], _ => by simp [sumNat]
  | a :: as, hall => by
    have hhead : d ≤ a := hall a (List.mem_cons_self ..)
    have htail : as.length * d ≤ sumNat as :=
      uniform_arc_spacing_lb d as (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
    simp only [sumNat, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Theorem 5: Exact Kelmans shift degree-sum invariance and strict quadratic potential
increase `tau(G') - tau(G) = 2 * a * b > 0` driving well-founded induction in
Li & Ning (2021) Theorem 1.1. -/
theorem kelmans_strict_quadratic_potential (c a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let du := c + a
    let dv := c + b
    let du' := c
    let dv' := c + b + a
    du' + dv' = du + dv ∧
    du' * du' + dv' * dv' = du * du + dv * dv + 2 * a * b ∧
    du * du + dv * dv < du' * du' + dv' * dv' := by
  intro du dv du' dv'
  have hsum : du' + dv' = du + dv := by omega
  have hquad : du' * du' + dv' * dv' = du * du + dv * dv + 2 * a * b := by
    dsimp only [du, dv, du', dv']
    have e1 : (c + b + a) * (c + b + a) =
        c * c + b * b + a * a + 2 * (c * b) + 2 * (c * a) + 2 * (a * b) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add,
          Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have hcb : b * c = c * b := Nat.mul_comm b c
      have hca : a * c = c * a := Nat.mul_comm a c
      have hab : b * a = a * b := Nat.mul_comm b a
      rw [hcb, hca, hab]
      omega
    have e2 : (c + a) * (c + a) = c * c + 2 * (c * a) + a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm a c]
      omega
    have e3 : (c + b) * (c + b) = c * c + 2 * (c * b) + b * b := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b c]
      omega
    have hassoc : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
    rw [e1, e2, e3, hassoc]
    omega
  have hpos : 0 < 2 * a * b := by
    have h2a : 2 ≤ 2 * a := by omega
    have hprod : 2 * 1 ≤ (2 * a) * b := Nat.mul_le_mul h2a hb
    omega
  have hlt : du * du + dv * dv < du' * du' + dv' * dv' := by omega
  exact ⟨hsum, hquad, hlt⟩

/-- Theorem 6: Parametric Nikoghosyan extremal join family `H(lam, a) = K_lam vee (lam+1) K_a`.
For every `lam >= 2` and clique size `a >= 1`:
  - Order `n = lam + (lam + 1) * a`, minimum degree `delta = lam + a - 1`.
  - Longest cycle order `C_ord = lam * (a + 1) = lam * (delta - lam + 2)` (exact Theorem 2 equality).
  - Residual component `G - C = K_a` has order `a` (`C_ord + a = n`).
  - At `a = lam`, `n + 2 = (delta - lam + 2) * (lam + 1) + 1`, violating Theorem 1's degree
    bound by exact integer deficit `1` while leaving `c_ext(G - C) = lam > lam - 1`. -/
theorem parametric_nikoghosyan_extremal_attainment (lam a : Nat)
    (hlam2 : 2 ≤ lam) (ha1 : 1 ≤ a) :
    let n := lam + (lam + 1) * a
    let delta := lam + a - 1
    let cOrd := lam * (a + 1)
    lam ≤ delta ∧
    cOrd = lam * (delta - lam + 2) ∧
    cOrd + a = n ∧
    (a = lam → n + 2 = (delta - lam + 2) * (lam + 1) + 1 ∧ lam - 1 < a) := by
  intro n delta cOrd
  have h1 : lam ≤ delta := by omega
  have h2 : cOrd = lam * (delta - lam + 2) := by
    have hsub : delta - lam + 2 = a + 1 := by omega
    rw [hsub]
  have h3 : cOrd + a = n := by
    dsimp only [cOrd, n]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega
  have h4 : a = lam → n + 2 = (delta - lam + 2) * (lam + 1) + 1 ∧ lam - 1 < a := by
    intro heq
    have hsub : delta - lam + 2 = lam + 1 := by omega
    rw [hsub]
    dsimp only [n]
    rw [heq]
    have hexp : (lam + 1) * (lam + 1) = lam + (lam + 1) * lam + 1 := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact ⟨by omega, by omega⟩
  exact ⟨h1, h2, h3, h4⟩

end CycleDominationCore
