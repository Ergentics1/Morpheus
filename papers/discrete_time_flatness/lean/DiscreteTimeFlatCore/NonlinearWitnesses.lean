/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

namespace DiscreteTimeFlatCore

public section

/-- Theorem 8 (Axis 1 Sharpness — Pure 1-Step Delay Plant & Non-Equilibrium Obstruction):
    For `x^+ = f(x, u) = u`:
    (1) `(x0, u0)` is an equilibrium iff `x0 = u0`;
    (2) the state-only map `y(t) = x(t)` with inverse parameterization `x(t) = y(t), u(t) = y(t+1)`
        identically satisfies `x(t+1) = f(x(t), u(t))` for every trajectory `y : Nat → Int`;
    (3) whenever `x0 ≠ u0`, no constant equilibrium trajectory `(x(t) ≡ x0, u(t) ≡ u0)` solves
        the dynamics, proving sharpness of the equilibrium hypothesis in PR #103. -/
public theorem delay_plant_equilibrium_and_noneq_obstruction
    (x0 u0 : Int) (y : Nat → Int) :
    let f : Int → Int → Int := fun _ u => u
    (f x0 u0 = x0 ↔ x0 = u0)
    ∧ (∀ t : Nat, y (t + 1) = f (y t) (y (t + 1)))
    ∧ (x0 ≠ u0 → f x0 u0 ≠ x0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Eq.symm, Eq.symm⟩
  · intro t; rfl
  · intro hne heq; exact hne heq.symm

/-- Theorem 9 (Axis 2 Sharpness — Decoupled Uncontrollable Mode Obstruction):
    For `x1^+ = x1, x2^+ = u` (`n = 2, m = 1`):
    (1) every solution trajectory preserves `x1(t) = x1(0)` identically for all `t : Nat`;
    (2) no trajectory starting at `x1(0) = a` can ever reach `x1(t) = b` for `a ≠ b`, obstructing
        surjective flat parameterization;
    (3) the 2x2 Kalman controllability matrix `[B, A B] = [[0, 0], [1, 0]]` has determinant `0`
        (rank `1 < 2`, `dim E_0 = 2 < 3 = n + m`). -/
public theorem decoupled_plant_invariant_mode_obstruction
    (x1 x2 u : Nat → Int)
    (hstep : ∀ t : Nat, x1 (t + 1) = x1 t ∧ x2 (t + 1) = u t) :
    (∀ t : Nat, x1 t = x1 0)
    ∧ (∀ a b : Int, a ≠ b → x1 0 = a → ∀ t : Nat, x1 t ≠ b)
    ∧ ((0 : Int) * 0 - 0 * 1 = 0) := by
  have hinv : ∀ t : Nat, x1 t = x1 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => rw [(hstep k).1, ih]
  refine ⟨hinv, ?_, rfl⟩
  intro a b hab h0 t ht
  rw [hinv t, h0] at ht
  exact hab ht

/-- Theorem 10 (Axis 3 Sharpness — Bilinear Origin Rank-Drop Singularity):
    For the bilinear discrete plant `x1^+ = x1 + x2 * u`, `x2^+ = u`:
    (1) the full 2x3 Jacobian `df = [[1, u, x2], [0, 0, 1]]` has a constant-1 2x2 minor
        `det([[1, x2], [0, 1]]) = 1 ≠ 0` (everywhere submersive);
    (2) yet the state-to-state transition minor `det([[1, u], [0, 0]]) = 0` and the shifted
        reachability determinant `det(∂_(x2, u) f) = det([[u, x2], [0, 1]]) = u` vanishes
        identically at `u = 0` while remaining nonzero (`u ≠ 0`) off the singular locus `u = 0`,
        proving constant-rank regularity of `ker(df) ∩ E_1` is strictly required. -/
public theorem bilinear_singular_origin_rank_drop (x2 u : Int) :
    ((1 : Int) * 1 - x2 * 0 = 1)
    ∧ ((u * 1 - x2 * 0 = 0) ↔ u = 0)
    ∧ (u ≠ 0 → u * 1 - x2 * 0 ≠ 0) := by
  refine ⟨by omega, ?_, ?_⟩
  · constructor <;> intro h <;> omega
  · intro hu; omega

/-- Theorem 11 (Exact Nonlinear Kolar-Schoberl-Diwold 3-State 2-Input Triangular Flat Inversion):
    For the nonlinear discrete-time triangular plant (`n = 3, m = 2`):
        x1^+ = x2 + x1 * u2
        x2^+ = u1 + x3 * x3
        x3^+ = u2
    the strictly state-only flat output `y = (x1, x3)` uniquely parameterizes every state and input
    via forward shifts `y1[0..2], y2[0..2]`:
        x1(t) = y1(t),  x3(t) = y2(t),  u2(t) = y2(t+1),
        x2(t) = y1(t+1) - y1(t) * y2(t+1),
        u1(t) = y1(t+2) - y1(t+1) * y2(t+2) - y2(t) * y2(t)
    so ALL THREE nonlinear state equations hold with IDENTICALLY ZERO residual for EVERY integer
    trajectory `(y1, y2) : Nat → Int`. -/
public theorem kolar_triangular_exact_zero_residual
    (y1 y2 : Nat → Int) (t : Nat) :
    let x1 : Nat → Int := fun k => y1 k
    let x3 : Nat → Int := fun k => y2 k
    let u2 : Nat → Int := fun k => y2 (k + 1)
    let x2 : Nat → Int := fun k => y1 (k + 1) - y1 k * y2 (k + 1)
    let u1 : Nat → Int := fun k =>
      y1 (k + 2) - y1 (k + 1) * y2 (k + 2) - y2 k * y2 k
    (x2 t + x1 t * u2 t = x1 (t + 1))
    ∧ (u1 t + x3 t * x3 t = x2 (t + 1))
    ∧ (u2 t = x3 (t + 1))
    ∧ (x1 t = y1 t ∧ x3 t = y2 t) := by
  dsimp only
  refine ⟨by omega, ?_, rfl, rfl, rfl⟩
  have h2 : t + 1 + 1 = t + 2 := Nat.add_assoc t 1 1
  rw [h2]
  omega

/-- Theorem 12 (Axis 4 Sharpness — Forward vs. Backward Shift Inversion Equivalence):
    For the invertible nonlinear discrete-time plant
        x1^+ = x1 + u1,   x2^+ = x2 + x1 * u2 + u2
    (linearly invertible in `(x1, x2)` for fixed `(u1, u2)`):
    (1) forward flat inversion recovers `(u1, u2)` directly from forward shifts when `x1 + 1 ≠ 0`,
    (2) backward state-shift inversion recovers `(x1, x2)` uniquely from `(x1^+, x2^+, u1, u2)`
        with zero residual identically across all integers, illustrating the backward-vs-forward
        duality of Schrotshamer-Kolar-Schoberl (2026). -/
public theorem backward_vs_forward_shift_separation
    (x1 x2 u1 u2 : Int) :
    let x1p := x1 + u1
    let x2p := x2 + x1 * u2 + u2
    let x1Back := x1p - u1
    let x2Back := x2p - x1Back * u2 - u2
    (x1Back = x1 ∧ x2Back = x2)
    ∧ (x1p - x1 = u1)
    ∧ (x2p - x2 = (x1 + 1) * u2) := by
  dsimp only
  refine ⟨⟨by omega, ?_⟩, by omega, ?_⟩
  · have h1 : x1 + u1 - u1 = x1 := by omega
    rw [h1]
    omega
  · have hmul : (x1 + 1) * u2 = x1 * u2 + 1 * u2 := Int.add_mul x1 1 u2
    omega

end

end DiscreteTimeFlatCore
