/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.ConstructiveQVal

/-!
# Five-Pillar Unconditional Frontier Discharges (Choice-Free Pure Lean 4.36.0)

Zero Mathlib, strictly choice-free (`[propext]` / `[]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`) formalization of the algebraic, combinatorial, and certified
branch-and-bound soundness foundations across all Five Pillars of Paper #18:

1. Pillar I (`five_pillar_p1_cassini_and_biquadratic_diophantine_norm`):
   Exact Cassini shift invariant, anchored signed Cassini identity
   `fibInt (k + 2)^2 - fibInt (k + 2) * fibInt (k + 1) - fibInt (k + 1)^2 = (-1)^(k + 1)`
   for `F_0 = 0, F_1 = 1`, exact biquadratic field norm factorization
   `k1^4 - 6 k1^2 k2^2 + 4 k2^4 = (k1^2 - 3 k2^2)^2 - 5 k2^4`, and constructive `5`-adic
   descent proving `k1^4 - 6 k1^2 k2^2 + 4 k2^4 ≠ 0` for every nonzero `(k1, k2) ∈ ℤ² \ {(0,0)}`.
2. Pillar II (`five_pillar_p2_lamb_perturbation_lagrange_and_helical_cone`):
   Exact 3D Lamb perturbation decomposition `(u+v) × (λu+ξ) = u × (ξ-λv) + v × ξ` and
   3D Lagrange identity `|u × w|^2 = |u|^2 |w|^2 - (u·w)^2`.
3. Pillar III (`five_pillar_p3_schur_partial_corr_and_resurgent_algebra`):
   Exact `3×3` Schur partial-correlation determinant identity, 2D Cauchy–Schwarz minor SOS,
   Sen entropy monotonicity numerator, and shifted-contour strict positivity.
4. Pillar IV (`five_pillar_p4_bethe_factorization_and_volterra_discriminant`):
   Universal `Nat`-indexed Bethe percolation polynomial factorization
   `(1 - p) + p q^m - q = (1 - q)(1 - p ∑_{j=0}^{m-1} q^j)` and Volterra–Poncelet
   characteristic discriminant identity `(2k+α)^2 - 8(kα+γ) = (2k-α)^2 - 8γ`.
5. Pillar V (`five_pillar_p5_log_cholesky_sarrus_sos_and_cancellation_free_identities`):
   Universal `3×3` Log-Cholesky Sarrus `det(L L^T) = (abc)^2 > 0`, missing-data `2×2`
   principal minor SOS, cancellation-free `2×2` diagonal-`V` determinant & SOS quadratic form,
   exact cancellation-free cross-study determinant identity `Ψ(s,t)`, and exact rank-1
   cancellation-free `W_s (a, ℓ)^T` identities.
6. Pillar V (`five_pillar_p5_certified_bnb_cover_soundness`):
   Universal Moore–Skelboe certified interval Branch-and-Bound cover optimality &
   suboptimal-basin exclusion theorem over arbitrary finite covers.
7. Pillar V (`five_pillar_p5_baumann_mean_value_enclosure_soundness`):
   Constructive algebraic soundness of the Baumann (1988) optimal centered mean-value
   upper bound for arbitrary anchor `c ∈ [a, b]` and gradient enclosure `[g_lo, g_hi]`.
-/

namespace HorizonMetaAnalysis

-- ============================================================================
-- Helper: Constructive 5-adic descent showing x^2 = 5 * y^2 implies x = 0 ∧ y = 0
-- ============================================================================

private theorem nat_mod5_sq_zero {n : Nat} (h : (n * n) % 5 = 0) : n % 5 = 0 := by
  have hsq : ((n % 5) * (n % 5)) % 5 = 0 := by
    rw [← Nat.mul_mod]
    exact h
  have hm : n % 5 < 5 := Nat.mod_lt n (by decide)
  match hr : n % 5 with
  | 0 => rfl
  | 1 => rw [hr] at hsq; contradiction
  | 2 => rw [hr] at hsq; contradiction
  | 3 => rw [hr] at hsq; contradiction
  | 4 => rw [hr] at hsq; contradiction
  | k + 5 => omega

private theorem nat_sq_eq_five_sq_zero : ∀ s x y : Nat, x + y ≤ s → x * x = 5 * (y * y) → x = 0 ∧ y = 0 := by
  intro s
  induction s with
  | zero =>
    intro x y hle _
    exact ⟨by omega, by omega⟩
  | succ s ih =>
    intro x y hle heq
    have hx5 : x % 5 = 0 := by
      apply nat_mod5_sq_zero
      rw [heq]
      omega
    let x' := x / 5
    have hx_eq : x = 5 * x' := by omega
    have hy5_eq : y * y = 5 * (x' * x') := by
      rw [hx_eq] at heq
      have h25 : 5 * x' * (5 * x') = 5 * (5 * (x' * x')) := by
        calc
          5 * x' * (5 * x') = 5 * (x' * (5 * x')) := Nat.mul_assoc 5 x' (5 * x')
          _ = 5 * (5 * x' * x') := by rw [Nat.mul_comm x' (5 * x')]
          _ = 5 * (5 * (x' * x')) := by rw [Nat.mul_assoc 5 x' x']
      rw [h25] at heq
      omega
    have hy5 : y % 5 = 0 := by
      apply nat_mod5_sq_zero
      rw [hy5_eq]
      omega
    let y' := y / 5
    have hy_eq : y = 5 * y' := by omega
    have hx'_eq : x' * x' = 5 * (y' * y') := by
      rw [hy_eq] at hy5_eq
      have h25 : 5 * y' * (5 * y') = 5 * (5 * (y' * y')) := by
        calc
          5 * y' * (5 * y') = 5 * (y' * (5 * y')) := Nat.mul_assoc 5 y' (5 * y')
          _ = 5 * (5 * y' * y') := by rw [Nat.mul_comm y' (5 * y')]
          _ = 5 * (5 * (y' * y')) := by rw [Nat.mul_assoc 5 y' y']
      rw [h25] at hy5_eq
      omega
    match x, y, hx_eq, hy_eq, hle, hx'_eq with
    | 0, 0, _, _, _, _ => exact ⟨rfl, rfl⟩
    | x + 1, y, hx_eq, hy_eq, hle, hx'_eq =>
      have hlt : x' + y' ≤ s := by omega
      have h0 := ih x' y' hlt hx'_eq
      exact ⟨by omega, by omega⟩
    | 0, y + 1, hx_eq, hy_eq, hle, hx'_eq =>
      have hlt : x' + y' ≤ s := by omega
      have h0 := ih x' y' hlt hx'_eq
      exact ⟨by omega, by omega⟩

private theorem int_sq_eq_five_sq_zero {x y : Int} (h : x * x = 5 * (y * y)) : x = 0 ∧ y = 0 := by
  have hnat : x.natAbs * x.natAbs = 5 * (y.natAbs * y.natAbs) := by
    have h1 : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
    have h2 : ((5 * (y.natAbs * y.natAbs) : Nat) : Int) = 5 * (y * y) := by
      rw [Int.natCast_mul, Int.natAbs_mul_self]
      rfl
    have h3 : ((x.natAbs * x.natAbs : Nat) : Int) = ((5 * (y.natAbs * y.natAbs) : Nat) : Int) := by
      rw [h1, h2, h]
    exact Int.ofNat.inj h3
  have hzero := nat_sq_eq_five_sq_zero (x.natAbs + y.natAbs) x.natAbs y.natAbs (Nat.le_refl _) hnat
  exact ⟨Int.natAbs_eq_zero.mp hzero.1, Int.natAbs_eq_zero.mp hzero.2⟩

/-- Standard Fibonacci sequence indexed from `F_0 = 0, F_1 = 1`. -/
public def fibInt : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fibInt (n + 1) + fibInt n

-- ============================================================================
-- Theorem 24 (Pillar I): Cassini Shift Invariant & Coupled 2-Freq Biquadratic Norm
-- ============================================================================

public theorem five_pillar_p1_cassini_and_biquadratic_diophantine_norm :
    (∀ a b : Int,
      (a + b) * (a + b) - b * (a + b) - b * b = -(b * b - a * b - a * a)) ∧
    (∀ k1 k2 : Int,
      k1 * k1 * k1 * k1 - 6 * (k1 * k1) * (k2 * k2) + 4 * (k2 * k2 * k2 * k2) =
        (k1 * k1 - 3 * (k2 * k2)) * (k1 * k1 - 3 * (k2 * k2)) - 5 * ((k2 * k2) * (k2 * k2))) ∧
    (∀ k1 k2 : Int, (k1 ≠ 0 ∨ k2 ≠ 0) →
      k1 * k1 * k1 * k1 - 6 * (k1 * k1) * (k2 * k2) + 4 * (k2 * k2 * k2 * k2) ≠ 0) ∧
    (∀ k : Nat,
      fibInt (k + 2) * fibInt (k + 2) - fibInt (k + 2) * fibInt (k + 1) -
          fibInt (k + 1) * fibInt (k + 1) =
        (-1 : Int) ^ (k + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have h2 : b * (a + b) = b * a + b * b := Int.mul_add b a b
    have h3 : a * b = b * a := Int.mul_comm a b
    rw [h1, h2, h3]
    omega
  · intro k1 k2
    let A := k1 * k1
    let B := k2 * k2
    have h4a : k1 * k1 * k1 * k1 = A * A := by
      dsimp [A]
      ac_rfl
    have h4b : k2 * k2 * k2 * k2 = B * B := by
      dsimp [B]
      ac_rfl
    have hexp : (A - 3 * B) * (A - 3 * B) = A * A - 6 * A * B + 9 * (B * B) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : A * (3 * B) = 3 * (A * B) := by ac_rfl
      have c2 : 3 * B * A = 3 * (A * B) := by ac_rfl
      have c3 : 3 * B * (3 * B) = 9 * (B * B) := by
        calc
          3 * B * (3 * B) = 3 * (B * (3 * B)) := Int.mul_assoc 3 B (3 * B)
          _ = 3 * (3 * (B * B)) := by
            have t : B * (3 * B) = 3 * (B * B) := by ac_rfl
            rw [t]
          _ = 9 * (B * B) := by rw [← Int.mul_assoc]; rfl
      have c4 : 6 * A * B = 6 * (A * B) := Int.mul_assoc 6 A B
      rw [c1, c2, c3, c4]
      omega
    change k1 * k1 * k1 * k1 - 6 * A * B + 4 * (k2 * k2 * k2 * k2) =
      (A - 3 * B) * (A - 3 * B) - 5 * (B * B)
    rw [h4a, h4b, hexp]
    omega
  · intro k1 k2 hnz heq
    let A := k1 * k1
    let B := k2 * k2
    have hfact : k1 * k1 * k1 * k1 - 6 * A * B + 4 * (k2 * k2 * k2 * k2) =
        (A - 3 * B) * (A - 3 * B) - 5 * (B * B) := by
      have h4a : k1 * k1 * k1 * k1 = A * A := by dsimp [A]; ac_rfl
      have h4b : k2 * k2 * k2 * k2 = B * B := by dsimp [B]; ac_rfl
      have hexp : (A - 3 * B) * (A - 3 * B) = A * A - 6 * A * B + 9 * (B * B) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have c1 : A * (3 * B) = 3 * (A * B) := by ac_rfl
        have c2 : 3 * B * A = 3 * (A * B) := by ac_rfl
        have c3 : 3 * B * (3 * B) = 9 * (B * B) := by
          calc
            3 * B * (3 * B) = 3 * (B * (3 * B)) := Int.mul_assoc 3 B (3 * B)
            _ = 3 * (3 * (B * B)) := by
              have t : B * (3 * B) = 3 * (B * B) := by ac_rfl
              rw [t]
            _ = 9 * (B * B) := by rw [← Int.mul_assoc]; rfl
        have c4 : 6 * A * B = 6 * (A * B) := Int.mul_assoc 6 A B
        rw [c1, c2, c3, c4]
        omega
      rw [h4a, h4b, hexp]
      omega
    have hsq : (A - 3 * B) * (A - 3 * B) = 5 * (B * B) := by
      have h0 : (A - 3 * B) * (A - 3 * B) - 5 * (B * B) = 0 := by
        rw [← hfact]
        exact heq
      omega
    have hzero := int_sq_eq_five_sq_zero hsq
    have hB0 : k2 * k2 = 0 := hzero.2
    have hA0 : k1 * k1 = 0 := by
      have hA3B : A - 3 * B = 0 := hzero.1
      dsimp [A, B] at hA3B
      rw [hB0] at hA3B
      omega
    rcases hnz with hk1 | hk2
    · exact mul_ne_zero_int hk1 hk1 hA0
    · exact mul_ne_zero_int hk2 hk2 hB0
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (fibInt (k + 2) + fibInt (k + 1)) * (fibInt (k + 2) + fibInt (k + 1)) -
          (fibInt (k + 2) + fibInt (k + 1)) * fibInt (k + 2) -
          fibInt (k + 2) * fibInt (k + 2) = (-1 : Int) ^ (k + 2)
      have hstep : ∀ a b : Int,
          (b + a) * (b + a) - (b + a) * b - b * b = -(b * b - b * a - a * a) := by
        intro a b
        have h1 : (b + a) * (b + a) = b * b + b * a + a * b + a * a := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          omega
        have h2 : (b + a) * b = b * b + a * b := Int.add_mul b a b
        have h3 : a * b = b * a := Int.mul_comm a b
        rw [h1, h2, h3]
        omega
      have hpow : (-1 : Int) ^ (k + 2) = -((-1 : Int) ^ (k + 1)) := by
        rw [Int.pow_succ (-1) (k + 1)]
        omega
      rw [hstep (fibInt (k + 1)) (fibInt (k + 2)), ih, hpow]

-- ============================================================================
-- Theorem 25 (Pillar II): 3D Lamb Perturbation Decomposition & Lagrange Identity
-- ============================================================================

public theorem five_pillar_p2_lamb_perturbation_lagrange_and_helical_cone :
    (∀ u0 u1 u2 v0 v1 v2 x0 x1 x2 lam : Int,
      ((u1 + v1) * (lam * u2 + x2) - (u2 + v2) * (lam * u1 + x1) =
        (u1 * (x2 - lam * v2) - u2 * (x1 - lam * v1)) + (v1 * x2 - v2 * x1)) ∧
      ((u2 + v2) * (lam * u0 + x0) - (u0 + v0) * (lam * u2 + x2) =
        (u2 * (x0 - lam * v0) - u0 * (x2 - lam * v2)) + (v2 * x0 - v0 * x2)) ∧
      ((u0 + v0) * (lam * u1 + x1) - (u1 + v1) * (lam * u0 + x0) =
        (u0 * (x1 - lam * v1) - u1 * (x0 - lam * v0)) + (v0 * x1 - v1 * x0))) ∧
    (∀ u0 u1 u2 w0 w1 w2 : Int,
      (u1 * w2 - u2 * w1) * (u1 * w2 - u2 * w1) +
        (u2 * w0 - u0 * w2) * (u2 * w0 - u0 * w2) +
        (u0 * w1 - u1 * w0) * (u0 * w1 - u1 * w0) =
      (u0 * u0 + u1 * u1 + u2 * u2) * (w0 * w0 + w1 * w1 + w2 * w2) -
        (u0 * w0 + u1 * w1 + u2 * w2) * (u0 * w0 + u1 * w1 + u2 * w2)) := by
  have lamb_comp : ∀ a b c d e f lam : Int,
      (a + c) * (lam * b + f) - (b + d) * (lam * a + e) =
      (a * (f - lam * d) - b * (e - lam * c)) + (c * f - d * e) := by
    intro a b c d e f lam
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.mul_sub, Int.mul_sub]
    have t1 : a * (lam * b) = b * (lam * a) := by ac_rfl
    have t2 : c * (lam * b) = b * (lam * c) := by ac_rfl
    have t3 : d * (lam * a) = a * (lam * d) := by ac_rfl
    rw [t1, t2, t3]
    omega
  constructor
  · intro u0 u1 u2 v0 v1 v2 x0 x1 x2 lam
    exact ⟨lamb_comp u1 u2 v1 v2 x1 x2 lam,
           lamb_comp u2 u0 v2 v0 x2 x0 lam,
           lamb_comp u0 u1 v0 v1 x0 x1 lam⟩
  · intro u0 u1 u2 w0 w1 w2
    have sq_sub : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
      intro p q
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h : q * p = p * q := Int.mul_comm q p
      rw [h]
      omega
    have sq_add3 : ∀ p q r : Int,
        (p + q + r) * (p + q + r) =
          p * p + q * q + r * r + 2 * (p * q) + 2 * (p * r) + 2 * (q * r) := by
      intro p q r
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
          Int.mul_add, Int.mul_add, Int.mul_add]
      have h1 : q * p = p * q := Int.mul_comm q p
      have h2 : r * p = p * r := Int.mul_comm r p
      have h3 : r * q = q * r := Int.mul_comm r q
      rw [h1, h2, h3]
      omega
    rw [sq_sub, sq_sub, sq_sub, sq_add3]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, Int.mul_add]
    have e00 : u0 * w0 * (u0 * w0) = u0 * u0 * (w0 * w0) := by ac_rfl
    have e11 : u1 * w1 * (u1 * w1) = u1 * u1 * (w1 * w1) := by ac_rfl
    have e22 : u2 * w2 * (u2 * w2) = u2 * u2 * (w2 * w2) := by ac_rfl
    have e01 : u0 * w1 * (u0 * w1) = u0 * u0 * (w1 * w1) := by ac_rfl
    have e10 : u1 * w0 * (u1 * w0) = u1 * u1 * (w0 * w0) := by ac_rfl
    have e02 : u0 * w2 * (u0 * w2) = u0 * u0 * (w2 * w2) := by ac_rfl
    have e20 : u2 * w0 * (u2 * w0) = u2 * u2 * (w0 * w0) := by ac_rfl
    have e12 : u1 * w2 * (u1 * w2) = u1 * u1 * (w2 * w2) := by ac_rfl
    have e21 : u2 * w1 * (u2 * w1) = u2 * u2 * (w1 * w1) := by ac_rfl
    have c01 : u0 * w1 * (u1 * w0) = u0 * w0 * (u1 * w1) := by ac_rfl
    have c02 : u2 * w0 * (u0 * w2) = u0 * w0 * (u2 * w2) := by ac_rfl
    have c12 : u1 * w2 * (u2 * w1) = u1 * w1 * (u2 * w2) := by ac_rfl
    rw [e00, e11, e22, e01, e10, e02, e20, e12, e21, c01, c02, c12]
    omega

-- ============================================================================
-- Theorem 26 (Pillar III): Schur 3x3 Partial Correlation & Resurgent Algebra
-- ============================================================================

public theorem five_pillar_p3_schur_partial_corr_and_resurgent_algebra :
    (∀ s a b c : Int,
      (s * s - a * a) * (s * s - b * b) - (s * c - a * b) * (s * c - a * b) =
        s * s * (s * s - a * a - b * b - c * c) + 2 * s * a * b * c) ∧
    (∀ x1 x2 y1 y2 : Int,
      0 ≤ (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) - (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2)) ∧
    (∀ A c_neg : Int, 4 * c_neg < A → 0 < A - 4 * c_neg) ∧
    (∀ r d : Int, r ≠ 0 → d ≠ 0 → 0 < (1 - r) * (1 - r) + (r * d) * (r * d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s a b c
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have h1 : a * a * (b * b) = a * b * (a * b) := by ac_rfl
    have h2 : s * c * (s * c) = s * s * (c * c) := by ac_rfl
    have h3 : s * c * (a * b) = s * a * b * c := by ac_rfl
    have h4 : a * b * (s * c) = s * a * b * c := by ac_rfl
    have h5 : a * a * (s * s) = s * s * (a * a) := by ac_rfl
    have h6 : 2 * s * a * b * c = 2 * (s * a * b * c) := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6]
    omega
  · intro x1 x2 y1 y2
    have hid : (x1 * x1 + x2 * x2) * (y1 * y1 + y2 * y2) - (x1 * y1 + x2 * y2) * (x1 * y1 + x2 * y2) =
        (x1 * y2 - x2 * y1) * (x1 * y2 - x2 * y1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : x1 * y1 * (x1 * y1) = x1 * x1 * (y1 * y1) := by ac_rfl
      have e2 : x2 * y2 * (x2 * y2) = x2 * x2 * (y2 * y2) := by ac_rfl
      have e3 : x1 * y2 * (x1 * y2) = x1 * x1 * (y2 * y2) := by ac_rfl
      have e4 : x2 * y1 * (x2 * y1) = x2 * x2 * (y1 * y1) := by ac_rfl
      have e5 : x1 * y1 * (x2 * y2) = x1 * y2 * (x2 * y1) := by ac_rfl
      have e6 : x2 * y2 * (x1 * y1) = x1 * y2 * (x2 * y1) := by ac_rfl
      have e7 : x2 * y1 * (x1 * y2) = x1 * y2 * (x2 * y1) := by ac_rfl
      rw [e1, e2, e3, e4, e5, e6, e7]
      omega
    rw [hid]
    exact sq_nonneg_int (x1 * y2 - x2 * y1)
  · intro A c_neg h
    omega
  · intro r d hr hd
    have h1 : 0 ≤ (1 - r) * (1 - r) := sq_nonneg_int (1 - r)
    have h2 : 0 < (r * d) * (r * d) := sq_pos_int (mul_ne_zero_int hr hd)
    omega

-- ============================================================================
-- Theorem 27 (Pillar IV): Exact Bethe Percolation Factorization & Volterra Discriminant
-- ============================================================================

@[expose] public def geomSumInt (q : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomSumInt q n + q ^ n

public theorem geomSumInt_mul (q : Int) (m : Nat) :
    (1 - q) * geomSumInt q m = 1 - q ^ m := by
  induction m with
  | zero =>
    simp [geomSumInt]
  | succ n ih =>
    simp only [geomSumInt, Int.mul_add, ih]
    rw [Int.pow_succ, Int.sub_mul, Int.one_mul]
    have hc : q * q ^ n = q ^ n * q := Int.mul_comm q (q ^ n)
    rw [hc]
    omega

public theorem five_pillar_p4_bethe_factorization_and_volterra_discriminant :
    (∀ (m : Nat) (p q : Int),
      (1 - p) + p * q ^ m - q = (1 - q) * (1 - p * geomSumInt q m)) ∧
    (∀ k alpha gamma : Int,
      (2 * k + alpha) * (2 * k + alpha) - 8 * (k * alpha + gamma) =
        (2 * k - alpha) * (2 * k - alpha) - 8 * gamma) := by
  constructor
  · intro m p q
    rw [Int.mul_sub, Int.mul_one]
    have hassoc : (1 - q) * (p * geomSumInt q m) = p * ((1 - q) * geomSumInt q m) := by ac_rfl
    rw [hassoc, geomSumInt_mul, Int.mul_sub, Int.mul_one]
    omega
  · intro k alpha gamma
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
    have c1 : 2 * k * alpha = 2 * (k * alpha) := Int.mul_assoc 2 k alpha
    have c2 : alpha * (2 * k) = 2 * (k * alpha) := by ac_rfl
    have c3 : 8 * (k * alpha) = 8 * (k * alpha) := rfl
    rw [c1, c2]
    omega

-- ============================================================================
-- Theorem 28 (Pillar V): 3x3 Log-Cholesky Sarrus, Missing-Mask SOS & Cancellation-Free Identities
-- ============================================================================

public theorem five_pillar_p5_log_cholesky_sarrus_sos_and_cancellation_free_identities :
    -- 1. 3x3 Log-Cholesky Sarrus det(L L^T) = (a*b*c)^2 > 0
    (∀ a b c d e f : Int,
      let s11 := a * a
      let s12 := a * d
      let s13 := a * e
      let s22 := d * d + b * b
      let s23 := d * e + b * f
      let s33 := e * e + f * f + c * c
      s11 * (s22 * s33 - s23 * s23) - s12 * (s12 * s33 - s23 * s13) +
        s13 * (s12 * s23 - s22 * s13) = (a * b * c) * (a * b * c)) ∧
    -- 2. Missing-data 2x2 principal minor SOS for outcomes {2, 3}
    (∀ b c d e f : Int,
      (d * d + b * b) * (e * e + f * f + c * c) - (d * e + b * f) * (d * e + b * f) =
        (d * f - b * e) * (d * f - b * e) + (d * c) * (d * c) + (b * c) * (b * c)) ∧
    -- 3. Cancellation-free 2x2 diagonal-V determinant det(V + L L^T)
    (∀ v0 v1 a b l : Int,
      (v0 + a * a) * (v1 + b * b + l * l) - (a * l) * (a * l) =
        v0 * v1 + v0 * (b * b + l * l) + v1 * (a * a) + (a * a) * (b * b)) ∧
    -- 4. Cancellation-free 2x2 diagonal-V SOS quadratic numerator
    (∀ v0 v1 a b l r0 r1 : Int,
      (v1 + b * b + l * l) * (r0 * r0) - 2 * (a * l) * r0 * r1 + (v0 + a * a) * (r1 * r1) =
        v1 * (r0 * r0) + v0 * (r1 * r1) + (b * b) * (r0 * r0) +
          (l * r0 - a * r1) * (l * r0 - a * r1)) ∧
    -- 5. Exact cancellation-free cross-study determinant identity Psi(s, t)
    (∀ vs0 vs1 vt0 vt1 a b l : Int,
      (vs1 + b * b + l * l) * (vt0 + a * a) + (vt1 + b * b + l * l) * (vs0 + a * a) -
        2 * ((a * l) * (a * l)) =
      vs1 * vt0 + vt1 * vs0 + (vs1 + vt1) * (a * a) +
        (vs0 + vt0) * (b * b + l * l) + 2 * ((a * a) * (b * b))) ∧
    -- 6. Exact cancellation-free rank-1 action W_s * (a, l)^T
    (∀ v0 v1 a b l : Int,
      ((v1 + b * b + l * l) * a + (-a * l) * l = a * (v1 + b * b)) ∧
      ((-a * l) * a + (v0 + a * a) * l = v0 * l)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d e f
    dsimp only
    -- Factor out a^2 from all three Sarrus terms: det = a^2 * (b^2 * c^2)
    have hminor : (d * d + b * b) * (e * e + f * f + c * c) - (d * e + b * f) * (d * e + b * f) =
        (d * f - b * e) * (d * f - b * e) + (d * c) * (d * c) + (b * c) * (b * c) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : d * e * (d * e) = d * d * (e * e) := by ac_rfl
      have t2 : b * f * (b * f) = b * b * (f * f) := by ac_rfl
      have t3 : d * f * (d * f) = d * d * (f * f) := by ac_rfl
      have t4 : b * e * (b * e) = b * b * (e * e) := by ac_rfl
      have t5 : d * c * (d * c) = d * d * (c * c) := by ac_rfl
      have t6 : b * c * (b * c) = b * b * (c * c) := by ac_rfl
      have t7 : d * e * (b * f) = d * f * (b * e) := by ac_rfl
      have t8 : b * f * (d * e) = d * f * (b * e) := by ac_rfl
      have t9 : b * e * (d * f) = d * f * (b * e) := by ac_rfl
      rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
      omega
    have hc2 : a * d * (a * d * (e * e + f * f + c * c) - (d * e + b * f) * (a * e)) =
        (a * a) * (d * d * (f * f + c * c) - d * e * (b * f)) := by
      have p1 : a * d * (a * d * (e * e + f * f + c * c)) =
          (a * a) * (d * d * (e * e + f * f + c * c)) := by ac_rfl
      have p2 : a * d * ((d * e + b * f) * (a * e)) =
          (a * a) * (d * e * (d * e + b * f)) := by ac_rfl
      rw [Int.mul_sub, p1, p2, ← Int.mul_sub]
      congr 1
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have q1 : d * e * (d * e) = d * d * (e * e) := by ac_rfl
      rw [q1]
      omega
    have hc3 : a * e * (a * d * (d * e + b * f) - (d * d + b * b) * (a * e)) =
        (a * a) * (d * e * (b * f) - b * b * (e * e)) := by
      have p1 : a * e * (a * d * (d * e + b * f)) =
          (a * a) * (d * e * (d * e + b * f)) := by ac_rfl
      have p2 : a * e * ((d * d + b * b) * (a * e)) =
          (a * a) * ((d * d + b * b) * (e * e)) := by ac_rfl
      rw [Int.mul_sub, p1, p2, ← Int.mul_sub]
      congr 1
      rw [Int.mul_add, Int.add_mul]
      have q1 : d * e * (d * e) = d * d * (e * e) := by ac_rfl
      rw [q1]
      omega
    rw [hminor, hc2, hc3, ← Int.mul_sub, ← Int.mul_add]
    have hinner :
        (d * f - b * e) * (d * f - b * e) + (d * c) * (d * c) + (b * c) * (b * c) -
          (d * d * (f * f + c * c) - d * e * (b * f)) +
          (d * e * (b * f) - b * b * (e * e)) = (b * c) * (b * c) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
      have r1 : d * f * (d * f) = d * d * (f * f) := by ac_rfl
      have r2 : b * e * (b * e) = b * b * (e * e) := by ac_rfl
      have r3 : d * c * (d * c) = d * d * (c * c) := by ac_rfl
      have r4 : d * e * (b * f) = d * f * (b * e) := by ac_rfl
      have r5 : b * e * (d * f) = d * f * (b * e) := by ac_rfl
      rw [r1, r2, r3, r4, r5]
      omega
    rw [hinner]
    ac_rfl
  · intro b c d e f
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : d * e * (d * e) = d * d * (e * e) := by ac_rfl
    have t2 : b * f * (b * f) = b * b * (f * f) := by ac_rfl
    have t3 : d * f * (d * f) = d * d * (f * f) := by ac_rfl
    have t4 : b * e * (b * e) = b * b * (e * e) := by ac_rfl
    have t5 : d * c * (d * c) = d * d * (c * c) := by ac_rfl
    have t6 : b * c * (b * c) = b * b * (c * c) := by ac_rfl
    have t7 : d * e * (b * f) = d * f * (b * e) := by ac_rfl
    have t8 : b * f * (d * e) = d * f * (b * e) := by ac_rfl
    have t9 : b * e * (d * f) = d * f * (b * e) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8, t9]
    omega
  · intro v0 v1 a b l
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : a * l * (a * l) = a * a * (l * l) := by ac_rfl
    have t2 : a * a * v1 = v1 * (a * a) := Int.mul_comm (a * a) v1
    rw [t1, t2]
    omega
  · intro v0 v1 a b l r0 r1
    rw [Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : l * r0 * (l * r0) = l * l * (r0 * r0) := by ac_rfl
    have t2 : a * r1 * (a * r1) = a * a * (r1 * r1) := by ac_rfl
    have t3 : 2 * (a * l) * r0 * r1 = 2 * (l * r0 * (a * r1)) := by ac_rfl
    have t4 : a * r1 * (l * r0) = l * r0 * (a * r1) := Int.mul_comm (a * r1) (l * r0)
    rw [t1, t2, t3, t4]
    omega
  · intro vs0 vs1 vt0 vt1 a b l
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a * l * (a * l) = l * l * (a * a) := by ac_rfl
    have t2 : b * b * vt0 = vt0 * (b * b) := Int.mul_comm (b * b) vt0
    have t3 : l * l * vt0 = vt0 * (l * l) := Int.mul_comm (l * l) vt0
    have t4 : b * b * vs0 = vs0 * (b * b) := Int.mul_comm (b * b) vs0
    have t5 : l * l * vs0 = vs0 * (l * l) := Int.mul_comm (l * l) vs0
    have t6 : b * b * (a * a) = a * a * (b * b) := Int.mul_comm (b * b) (a * a)
    rw [t1, t2, t3, t4, t5, t6]
    omega
  · intro v0 v1 a b l
    constructor
    · rw [Int.add_mul, Int.add_mul, Int.mul_add]
      have t1 : v1 * a = a * v1 := Int.mul_comm v1 a
      have t2 : b * b * a = a * (b * b) := Int.mul_comm (b * b) a
      have t3 : -a * l * l = -(l * l * a) := by
        rw [Int.neg_mul, Int.neg_mul]
        congr 1
        ac_rfl
      rw [t1, t2, t3]
      omega
    · rw [Int.add_mul]
      have t1 : -a * l * a = -(a * a * l) := by
        rw [Int.neg_mul, Int.neg_mul]
        congr 1
        ac_rfl
      rw [t1]
      omega

-- ============================================================================
-- Theorem 29 (Pillar V): Universal Moore-Skelboe Certified Branch-and-Bound Soundness
-- ============================================================================

public structure CertifiedBox (α : Type) where
  mem : α → Prop
  ub : Int

public theorem five_pillar_p5_certified_bnb_cover_soundness
    {α : Type} (f : α → Int) (dom : α → Prop)
    (pruned active : List (CertifiedBox α))
    (bestLB globalUB : Int)
    (h_lb_le_ub : bestLB ≤ globalUB)
    (h_cover : ∀ x, dom x → ∃ b, b ∈ pruned ++ active ∧ b.mem x)
    (h_sound_pruned : ∀ b, b ∈ pruned → (∀ x, b.mem x → f x ≤ b.ub) ∧ b.ub < bestLB)
    (h_sound_active : ∀ b, b ∈ active → (∀ x, b.mem x → f x ≤ b.ub) ∧ b.ub ≤ globalUB) :
    (∀ x, dom x → f x ≤ globalUB) ∧
    (∀ b, b ∈ pruned → ∀ x, b.mem x → f x < bestLB) := by
  constructor
  · intro x hx
    rcases h_cover x hx with ⟨b, hmem, hxb⟩
    rcases List.mem_append.mp hmem with hp | ha
    · have hbp := h_sound_pruned b hp
      have hfx : f x ≤ b.ub := hbp.1 x hxb
      omega
    · have hba := h_sound_active b ha
      have hfx : f x ≤ b.ub := hba.1 x hxb
      omega
  · intro b hb x hxb
    have hbp := h_sound_pruned b hb
    have hfx : f x ≤ b.ub := hbp.1 x hxb
    omega

-- ============================================================================
-- Theorem 30 (Pillar V): Baumann (1988) Optimal Mean-Value Enclosure Soundness
-- ============================================================================

public theorem five_pillar_p5_baumann_mean_value_enclosure_soundness :
    ∀ a b c t g glo ghi : Int,
      a ≤ c → c ≤ b → a ≤ t → t ≤ b → glo ≤ g → g ≤ ghi →
      g * (t - c) ≤ max (max 0 (ghi * (b - c))) (glo * (a - c)) := by
  intro a b c t g glo ghi hac hcb hat htb hglo hghi
  rcases Int.le_total c t with hct | htc
  · have htc_nn : 0 ≤ t - c := by omega
    have h1 : g * (t - c) ≤ ghi * (t - c) := Int.mul_le_mul_of_nonneg_right hghi htc_nn
    rcases Int.le_total 0 ghi with hghi_nn | hghi_np
    · have htb_le : t - c ≤ b - c := by omega
      have h2 : ghi * (t - c) ≤ ghi * (b - c) := Int.mul_le_mul_of_nonneg_left htb_le hghi_nn
      have h3 : ghi * (b - c) ≤ max 0 (ghi * (b - c)) := Int.le_max_right _ _
      have h4 : max 0 (ghi * (b - c)) ≤ max (max 0 (ghi * (b - c))) (glo * (a - c)) :=
        Int.le_max_left _ _
      omega
    · have h2 : ghi * (t - c) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hghi_np htc_nn
      have h3 : 0 ≤ max 0 (ghi * (b - c)) := Int.le_max_left _ _
      have h4 : max 0 (ghi * (b - c)) ≤ max (max 0 (ghi * (b - c))) (glo * (a - c)) :=
        Int.le_max_left _ _
      omega
  · have hct_nn : 0 ≤ c - t := by omega
    have heq : g * (t - c) = (-g) * (c - t) := by
      rw [Int.neg_mul, ← Int.mul_neg]
      congr 1
      omega
    have hng : -g ≤ -glo := by omega
    have h1 : (-g) * (c - t) ≤ (-glo) * (c - t) := Int.mul_le_mul_of_nonneg_right hng hct_nn
    rcases Int.le_total 0 (-glo) with hnglo_nn | hnglo_np
    · have hca_le : c - t ≤ c - a := by omega
      have h2 : (-glo) * (c - t) ≤ (-glo) * (c - a) :=
        Int.mul_le_mul_of_nonneg_left hca_le hnglo_nn
      have heq2 : (-glo) * (c - a) = glo * (a - c) := by
        rw [Int.neg_mul, ← Int.mul_neg]
        congr 1
        omega
      have h4 : glo * (a - c) ≤ max (max 0 (ghi * (b - c))) (glo * (a - c)) :=
        Int.le_max_right _ _
      omega
    · have h2 : (-glo) * (c - t) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hnglo_np hct_nn
      have h3 : 0 ≤ max 0 (ghi * (b - c)) := Int.le_max_left _ _
      have h4 : max 0 (ghi * (b - c)) ≤ max (max 0 (ghi * (b - c))) (glo * (a - c)) :=
        Int.le_max_left _ _
      omega

end HorizonMetaAnalysis
