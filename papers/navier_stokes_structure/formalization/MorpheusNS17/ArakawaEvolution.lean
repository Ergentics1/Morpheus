-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic
public import MorpheusNS17.DiscreteAndCritical

/-!
# Morpheus Paper #17 — Global-in-Time Discrete Arakawa 2D Euler Evolution (`MorpheusNS17.ArakawaEvolution`)

Elevates the static 9-point periodic Arakawa (1966) discrete Jacobian cancellations to full
continuous-time and discrete-time PDE evolution theorems on `(ZMod N)²` for every `N ≥ 1`:
1. Discrete periodic Green's first identity (`-Δ_h` self-adjoint and positive semidefinite)
   and exact total circulation cancellation `∑ J_A(ψ, ω) = 0`.
2. Continuous-time discrete 2D Euler–Arakawa ODE evolution (`dω/dt = -J_A(ψ, ω)`, `-Δ_h ψ = ω`):
   exact all-time conservation of kinetic energy `E(t) = E(0)`, enstrophy `Z(t) = Z(0)`,
   circulation `∑ ω(t) = ∑ ω(0)`, nonnegativity `E(t) ≥ 0`, and all-time `ℓ∞` Lyapunov bound
   `|ω(t, p)| ≤ √(2 Z(0))`.
3. Discrete-time implicit-midpoint / Crank–Nicolson scheme for EVERY `Δt > 0` and `n ∈ ℕ`:
   exact unconditional conservation of kinetic energy, enstrophy, circulation, and `ℓ∞` bound,
   paired with a sharpness theorem showing Forward Euler strictly violates enstrophy conservation
   at step 1 for every `Δt > 0`.
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators

/-- 5-point periodic discrete Laplacian `Δ_h ψ` on `(ZMod N)²`. -/
def laplacian2D {N : ℕ} (ψ : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  ψ (p.1 + 1, p.2) + ψ (p.1 - 1, p.2) + ψ (p.1, p.2 + 1) + ψ (p.1, p.2 - 1) - 4 * ψ p

/-- Discrete kinetic energy `E(ψ, ω) = (1 / 2) ∑ ψ · ω` on `(ZMod N)²`. -/
noncomputable def discreteEnergy {N : ℕ} [NeZero N] (ψ ω : ZMod N × ZMod N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, ψ p * ω p

/-- Discrete enstrophy `Z(ω) = (1 / 2) ∑ ω²` on `(ZMod N)²`. -/
noncomputable def discreteEnstrophy {N : ℕ} [NeZero N] (ω : ZMod N × ZMod N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (ω p) ^ 2

private lemma sum_shift_2d {N : ℕ} [NeZero N] (a b : ZMod N) (f : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, f (p.1 + a, p.2 + b) = ∑ p : ZMod N × ZMod N, f p :=
  Fintype.sum_equiv (Equiv.addRight (a, b)) _ _ (fun _ => rfl)

/-- Discrete Green's first identity: `∑ φ (-Δ_h ψ) = ∑ (∇_x φ · ∇_x ψ + ∇_y φ · ∇_y ψ)`. -/
lemma discrete_green_first {N : ℕ} [NeZero N] (φ ψ : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, φ p * (-laplacian2D ψ p) =
      ∑ p : ZMod N × ZMod N,
        ((φ (p.1 + 1, p.2) - φ p) * (ψ (p.1 + 1, p.2) - ψ p) +
         (φ (p.1, p.2 + 1) - φ p) * (ψ (p.1, p.2 + 1) - ψ p)) := by
  have hx1 : ∑ p : ZMod N × ZMod N, φ (p.1 + 1, p.2) * ψ (p.1 + 1, p.2) =
      ∑ p : ZMod N × ZMod N, φ p * ψ p := by
    simpa using sum_shift_2d (1 : ZMod N) 0 (fun p => φ p * ψ p)
  have hy1 : ∑ p : ZMod N × ZMod N, φ (p.1, p.2 + 1) * ψ (p.1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, φ p * ψ p := by
    simpa using sum_shift_2d 0 (1 : ZMod N) (fun p => φ p * ψ p)
  have hx2 : ∑ p : ZMod N × ZMod N, φ (p.1 + 1, p.2) * ψ p =
      ∑ p : ZMod N × ZMod N, φ p * ψ (p.1 - 1, p.2) := by
    rw [← sum_shift_2d (-1 : ZMod N) 0 (fun p => φ (p.1 + 1, p.2) * ψ p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : p.1 + -1 + 1 = p.1 := by ring
    have h2 : p.1 + -1 = p.1 - 1 := by ring
    have h3 : p.2 + 0 = p.2 := add_zero p.2
    rw [h1, h2, h3]
  have hy2 : ∑ p : ZMod N × ZMod N, φ (p.1, p.2 + 1) * ψ p =
      ∑ p : ZMod N × ZMod N, φ p * ψ (p.1, p.2 - 1) := by
    rw [← sum_shift_2d 0 (-1 : ZMod N) (fun p => φ (p.1, p.2 + 1) * ψ p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : p.1 + 0 = p.1 := add_zero p.1
    have h2 : p.2 + -1 + 1 = p.2 := by ring
    have h3 : p.2 + -1 = p.2 - 1 := by ring
    rw [h1, h2, h3]
  have hlhs : ∀ p : ZMod N × ZMod N,
      φ p * (-laplacian2D ψ p) =
      4 * (φ p * ψ p) - φ p * ψ (p.1 + 1, p.2) - φ p * ψ (p.1 - 1, p.2) -
        φ p * ψ (p.1, p.2 + 1) - φ p * ψ (p.1, p.2 - 1) := fun p => by
    unfold laplacian2D; ring
  have hrhs : ∀ p : ZMod N × ZMod N,
      (φ (p.1 + 1, p.2) - φ p) * (ψ (p.1 + 1, p.2) - ψ p) +
      (φ (p.1, p.2 + 1) - φ p) * (ψ (p.1, p.2 + 1) - ψ p) =
      φ (p.1 + 1, p.2) * ψ (p.1 + 1, p.2) + φ (p.1, p.2 + 1) * ψ (p.1, p.2 + 1) +
      2 * (φ p * ψ p) - φ p * ψ (p.1 + 1, p.2) - φ (p.1 + 1, p.2) * ψ p -
      φ p * ψ (p.1, p.2 + 1) - φ (p.1, p.2 + 1) * ψ p := fun p => by ring
  simp_rw [hlhs, hrhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hx1, hy1, hx2, hy2]

/-- Discrete periodic `-Δ_h` is self-adjoint on `(ZMod N)²`. -/
lemma discrete_laplacian_self_adjoint {N : ℕ} [NeZero N] (φ ψ : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, φ p * (-laplacian2D ψ p) =
      ∑ p : ZMod N × ZMod N, (-laplacian2D φ p) * ψ p := by
  rw [discrete_green_first φ ψ]
  have hsymm : ∑ p : ZMod N × ZMod N, (-laplacian2D φ p) * ψ p =
      ∑ p : ZMod N × ZMod N, ψ p * (-laplacian2D φ p) := by
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hsymm, discrete_green_first ψ φ]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- Exact circulation cancellation `∑ J_A(ψ, ω) = 0` on `(ZMod N)²`. -/
lemma arakawa_sum_zero {N : ℕ} [NeZero N] (ψ ω : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, arakawaJ ψ ω p = 0 := by
  have hshift : ∀ p : ZMod N × ZMod N, arakawaJ (fun q => ψ q + 1) ω p = arakawaJ ψ ω p := by
    intro p
    unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp
    ring
  have he1 := (arakawa_jacobian_antisymm_energy_enstrophy N ψ ω).2.1
  have he2 := (arakawa_jacobian_antisymm_energy_enstrophy N (fun q => ψ q + 1) ω).2.1
  simp_rw [hshift] at he2
  have hexp : ∑ p : ZMod N × ZMod N, (ψ p + 1) * arakawaJ ψ ω p =
      (∑ p : ZMod N × ZMod N, ψ p * arakawaJ ψ ω p) + ∑ p : ZMod N × ZMod N, arakawaJ ψ ω p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  linarith

lemma pointwise_abs_le_sqrt_two_enstrophy {N : ℕ} [NeZero N]
    (ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) :
    |ω p| ≤ Real.sqrt (2 * discreteEnstrophy ω) := by
  have hsum_ge : (ω p) ^ 2 ≤ ∑ q : ZMod N × ZMod N, (ω q) ^ 2 :=
    Finset.single_le_sum (fun q _ => sq_nonneg (ω q)) (Finset.mem_univ p)
  have h2Z : 2 * discreteEnstrophy ω = ∑ q : ZMod N × ZMod N, (ω q) ^ 2 := by
    unfold discreteEnstrophy; ring
  rw [h2Z, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsum_ge

/-- 1. Continuous-time discrete 2D Euler–Arakawa ODE evolution on `(ZMod N)²`:
for every `N ≥ 1` and every `C¹` solution `(ψ, ω)` of `dω/dt = -J_A(ψ, ω)` with
discrete periodic Poisson coupling `-Δ_h ψ = ω`, kinetic energy `E(t) ≥ 0`,
enstrophy `Z(t)`, and total circulation `∑ ω(t)` are conserved for all `t ∈ ℝ`,
and the vorticity satisfies the global all-time `ℓ∞` Lyapunov bound `|ω(t, p)| ≤ √(2 Z(0))`. -/
theorem arakawa_continuous_euler_conservation_and_lyapunov {N : ℕ} [NeZero N]
    (ψ ψ' ω : ℝ → ZMod N × ZMod N → ℝ)
    (hψ_deriv : ∀ t p, HasDerivAt (fun s => ψ s p) (ψ' t p) t)
    (hω_deriv : ∀ t p, HasDerivAt (fun s => ω s p) (-arakawaJ (ψ t) (ω t) p) t)
    (hpoisson : ∀ t p, -laplacian2D (ψ t) p = ω t p) :
    (∀ t : ℝ, 0 ≤ discreteEnergy (ψ t) (ω t)) ∧
    (∀ t : ℝ, discreteEnergy (ψ t) (ω t) = discreteEnergy (ψ 0) (ω 0)) ∧
    (∀ t : ℝ, discreteEnstrophy (ω t) = discreteEnstrophy (ω 0)) ∧
    (∀ t : ℝ, ∑ p : ZMod N × ZMod N, ω t p = ∑ p : ZMod N × ZMod N, ω 0 p) ∧
    (∀ t : ℝ, ∀ p : ZMod N × ZMod N, |ω t p| ≤ Real.sqrt (2 * discreteEnstrophy (ω 0))) := by
  -- Step 1: nonnegativity of discrete kinetic energy via discrete Green's first identity.
  have hE_nonneg : ∀ t : ℝ, 0 ≤ discreteEnergy (ψ t) (ω t) := by
    intro t
    unfold discreteEnergy
    have hsum : ∑ p : ZMod N × ZMod N, ψ t p * ω t p =
        ∑ p : ZMod N × ZMod N, ψ t p * (-laplacian2D (ψ t) p) :=
      Finset.sum_congr rfl fun p _ => by rw [hpoisson t p]
    rw [hsum, discrete_green_first]
    have hnn : 0 ≤ ∑ p : ZMod N × ZMod N,
        ((ψ t (p.1 + 1, p.2) - ψ t p) * (ψ t (p.1 + 1, p.2) - ψ t p) +
         (ψ t (p.1, p.2 + 1) - ψ t p) * (ψ t (p.1, p.2 + 1) - ψ t p)) :=
      Finset.sum_nonneg fun p _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    linarith
  -- Step 2: differentiate `-Δ_h ψ(t) = ω(t)` to get `-Δ_h ψ'(t) = -J_A(ψ(t), ω(t))`.
  have hpoisson' : ∀ t p, -laplacian2D (ψ' t) p = -arakawaJ (ψ t) (ω t) p := by
    intro t p
    have hd_lhs : HasDerivAt (fun s => -laplacian2D (ψ s) p) (-laplacian2D (ψ' t) p) t := by
      have h1 := hψ_deriv t (p.1 + 1, p.2)
      have h2 := hψ_deriv t (p.1 - 1, p.2)
      have h3 := hψ_deriv t (p.1, p.2 + 1)
      have h4 := hψ_deriv t (p.1, p.2 - 1)
      have h0 := (hψ_deriv t p).const_mul (4 : ℝ)
      have hlap := (((h1.fun_add h2).fun_add h3).fun_add h4).fun_sub h0
      exact hlap.fun_neg
    have hfun : (fun s => -laplacian2D (ψ s) p) = fun s => ω s p := funext fun s => hpoisson s p
    rw [hfun] at hd_lhs
    exact hd_lhs.unique (hω_deriv t p)
  -- Step 3: `d/dt E(t) = 0`.
  have hE_const : ∀ t : ℝ, discreteEnergy (ψ t) (ω t) = discreteEnergy (ψ 0) (ω 0) := by
    have hdE : ∀ t : ℝ, deriv (fun s => discreteEnergy (ψ s) (ω s)) t = 0 := by
      intro t
      have hterm : ∀ p ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
          HasDerivAt (fun s => ψ s p * ω s p)
            (ψ' t p * ω t p + ψ t p * (-arakawaJ (ψ t) (ω t) p)) t :=
        fun p _ => (hψ_deriv t p).fun_mul (hω_deriv t p)
      have hsum_d := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
      change deriv (fun s => (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, ψ s p * ω s p) t = 0
      rw [hsum_d.deriv]
      have h1 : ∑ p : ZMod N × ZMod N, (ψ' t p * ω t p + ψ t p * (-arakawaJ (ψ t) (ω t) p)) =
          (∑ p : ZMod N × ZMod N, ψ' t p * (-laplacian2D (ψ t) p)) +
          ∑ p : ZMod N × ZMod N, ψ t p * (-arakawaJ (ψ t) (ω t) p) := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ => by rw [hpoisson t p]
      rw [h1, discrete_laplacian_self_adjoint]
      have h2 : ∑ p : ZMod N × ZMod N, (-laplacian2D (ψ' t) p) * ψ t p =
          ∑ p : ZMod N × ZMod N, ψ t p * (-arakawaJ (ψ t) (ω t) p) := by
        refine Finset.sum_congr rfl fun p _ => by rw [hpoisson' t p, mul_comm]
      rw [h2]
      have horth : ∑ p : ZMod N × ZMod N, ψ t p * (-arakawaJ (ψ t) (ω t) p) = 0 := by
        have h := (arakawa_jacobian_antisymm_energy_enstrophy N (ψ t) (ω t)).2.1
        have hneg : ∑ p : ZMod N × ZMod N, ψ t p * (-arakawaJ (ψ t) (ω t) p) =
            -(∑ p : ZMod N × ZMod N, ψ t p * arakawaJ (ψ t) (ω t) p) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hneg, h, neg_zero]
      rw [horth]; ring
    have hdiffE : Differentiable ℝ (fun s => discreteEnergy (ψ s) (ω s)) := by
      intro t
      have hterm : ∀ p ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
          HasDerivAt (fun s => ψ s p * ω s p)
            (ψ' t p * ω t p + ψ t p * (-arakawaJ (ψ t) (ω t) p)) t :=
        fun p _ => (hψ_deriv t p).fun_mul (hω_deriv t p)
      exact ((HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)).differentiableAt
    intro t
    exact is_const_of_deriv_eq_zero hdiffE hdE t 0
  -- Step 4: `d/dt Z(t) = 0`.
  have hZ_const : ∀ t : ℝ, discreteEnstrophy (ω t) = discreteEnstrophy (ω 0) := by
    have hdZ : ∀ t : ℝ, deriv (fun s => discreteEnstrophy (ω s)) t = 0 := by
      intro t
      have hterm : ∀ p ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
          HasDerivAt (fun s => (ω s p) ^ 2)
            (2 * ω t p * (-arakawaJ (ψ t) (ω t) p)) t := fun p _ => by
        simpa [pow_one] using (hω_deriv t p).fun_pow 2
      have hsum_d := (HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
      change deriv (fun s => (1 / 2 : ℝ) * ∑ p : ZMod N × ZMod N, (ω s p) ^ 2) t = 0
      rw [hsum_d.deriv]
      have horth := (arakawa_jacobian_antisymm_energy_enstrophy N (ψ t) (ω t)).2.2
      have hsum : ∑ p : ZMod N × ZMod N, 2 * ω t p * (-arakawaJ (ψ t) (ω t) p) =
          -2 * ∑ p : ZMod N × ZMod N, ω t p * arakawaJ (ψ t) (ω t) p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsum, horth]; ring
    have hdiffZ : Differentiable ℝ (fun s => discreteEnstrophy (ω s)) := by
      intro t
      have hterm : ∀ p ∈ (Finset.univ : Finset (ZMod N × ZMod N)),
          HasDerivAt (fun s => (ω s p) ^ 2)
            (2 * ω t p * (-arakawaJ (ψ t) (ω t) p)) t := fun p _ => by
        simpa [pow_one] using (hω_deriv t p).fun_pow 2
      exact ((HasDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)).differentiableAt
    intro t
    exact is_const_of_deriv_eq_zero hdiffZ hdZ t 0
  -- Step 5: `d/dt (∑ ω) = 0`.
  have hC_const : ∀ t : ℝ, ∑ p : ZMod N × ZMod N, ω t p = ∑ p : ZMod N × ZMod N, ω 0 p := by
    have hdC : ∀ t : ℝ, deriv (fun s => ∑ p : ZMod N × ZMod N, ω s p) t = 0 := by
      intro t
      have hsum_d := HasDerivAt.fun_sum (fun p (_ : p ∈ Finset.univ) => hω_deriv t p)
      rw [hsum_d.deriv, Finset.sum_neg_distrib, arakawa_sum_zero, neg_zero]
    have hdiffC : Differentiable ℝ (fun s => ∑ p : ZMod N × ZMod N, ω s p) :=
      fun t => (HasDerivAt.fun_sum (fun p (_ : p ∈ Finset.univ) => hω_deriv t p)).differentiableAt
    intro t
    exact is_const_of_deriv_eq_zero hdiffC hdC t 0
  refine ⟨hE_nonneg, hE_const, hZ_const, hC_const, ?_⟩
  intro t p
  rw [← hZ_const t]
  exact pointwise_abs_le_sqrt_two_enstrophy (ω t) p

/-- 2. Discrete-time implicit-midpoint / Crank–Nicolson 2D Euler–Arakawa evolution on `(ZMod N)²`:
for every `N ≥ 1`, every time step `Δt > 0`, and every midpoint trajectory `(ψ_n, ω_n)` coupled via
`-Δ_h ψ_n = ω_n`, kinetic energy, enstrophy, circulation, and the `ℓ∞` Lyapunov bound are
unconditionally conserved for every `n ∈ ℕ`, whereas explicit Forward Euler strictly increases
enstrophy at step 1 for every `Δt > 0`. -/
theorem arakawa_midpoint_crank_nicolson_conservation {N : ℕ} [NeZero N] (Δt : ℝ) (hΔt : 0 < Δt)
    (ψ ω : ℕ → ZMod N × ZMod N → ℝ)
    (hstep : ∀ n p,
      (ω (n + 1) p - ω n p) / Δt =
        -arakawaJ (fun q => (ψ n q + ψ (n + 1) q) / 2)
                  (fun q => (ω n q + ω (n + 1) q) / 2) p)
    (hpoisson : ∀ n p, -laplacian2D (ψ n) p = ω n p) :
    (∀ n : ℕ, discreteEnergy (ψ n) (ω n) = discreteEnergy (ψ 0) (ω 0)) ∧
    (∀ n : ℕ, discreteEnstrophy (ω n) = discreteEnstrophy (ω 0)) ∧
    (∀ n : ℕ, ∑ p : ZMod N × ZMod N, ω n p = ∑ p : ZMod N × ZMod N, ω 0 p) ∧
    (∀ n : ℕ, ∀ p : ZMod N × ZMod N, |ω n p| ≤ Real.sqrt (2 * discreteEnstrophy (ω 0))) ∧
    (∃ ψ₀ ω₀ : ZMod 3 × ZMod 3 → ℝ,
      let ω₁ : ZMod 3 × ZMod 3 → ℝ := fun p => ω₀ p - Δt * arakawaJ ψ₀ ω₀ p
      discreteEnstrophy ω₀ < discreteEnstrophy ω₁) := by
  have hΔt_ne : Δt ≠ 0 := ne_of_gt hΔt
  have hstep_mul : ∀ n p,
      ω (n + 1) p - ω n p =
        -Δt * arakawaJ (fun q => (ψ n q + ψ (n + 1) q) / 2)
                       (fun q => (ω n q + ω (n + 1) q) / 2) p := by
    intro n p
    have h := hstep n p
    field_simp [hΔt_ne] at h
    linarith
  have hE_step : ∀ n : ℕ, discreteEnergy (ψ (n + 1)) (ω (n + 1)) = discreteEnergy (ψ n) (ω n) := by
    intro n
    let ψm : ZMod N × ZMod N → ℝ := fun q => (ψ n q + ψ (n + 1) q) / 2
    let ωm : ZMod N × ZMod N → ℝ := fun q => (ω n q + ω (n + 1) q) / 2
    have hdiff_E : discreteEnergy (ψ (n + 1)) (ω (n + 1)) - discreteEnergy (ψ n) (ω n) =
        (1 / 2 : ℝ) * ((∑ p, ψm p * (ω (n + 1) p - ω n p)) +
          ∑ p, (ψ (n + 1) p - ψ n p) * ωm p) := by
      unfold discreteEnergy
      rw [← Finset.sum_add_distrib, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [ψm, ωm]; ring
    have hlap_diff : ∀ p, -laplacian2D (fun q => ψ (n + 1) q - ψ n q) p = ω (n + 1) p - ω n p := by
      intro p
      have h1 := hpoisson (n + 1) p
      have h0 := hpoisson n p
      unfold laplacian2D at h1 h0 ⊢
      linarith
    have hlap_mid : ∀ p, -laplacian2D ψm p = ωm p := by
      intro p
      have h1 := hpoisson (n + 1) p
      have h0 := hpoisson n p
      dsimp only [ψm, ωm]
      unfold laplacian2D at h1 h0 ⊢
      linarith
    have hterm2 : ∑ p : ZMod N × ZMod N, (ψ (n + 1) p - ψ n p) * ωm p =
        ∑ p : ZMod N × ZMod N, ψm p * (ω (n + 1) p - ω n p) := by
      calc ∑ p, (ψ (n + 1) p - ψ n p) * ωm p
          = ∑ p, (ψ (n + 1) p - ψ n p) * (-laplacian2D ψm p) :=
            Finset.sum_congr rfl fun p _ => by rw [hlap_mid p]
        _ = ∑ p, (-laplacian2D (fun q => ψ (n + 1) q - ψ n q) p) * ψm p :=
            discrete_laplacian_self_adjoint (fun q => ψ (n + 1) q - ψ n q) ψm
        _ = ∑ p, ψm p * (ω (n + 1) p - ω n p) :=
            Finset.sum_congr rfl fun p _ => by rw [hlap_diff p, mul_comm]
    have hterm1 : ∑ p : ZMod N × ZMod N, ψm p * (ω (n + 1) p - ω n p) = 0 := by
      have h1 : ∑ p, ψm p * (ω (n + 1) p - ω n p) =
          -Δt * ∑ p, ψm p * arakawaJ ψm ωm p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [hstep_mul n p]; ring
      rw [h1, (arakawa_jacobian_antisymm_energy_enstrophy N ψm ωm).2.1, mul_zero]
    linarith [hdiff_E, hterm2, hterm1]
  have hZ_step : ∀ n : ℕ, discreteEnstrophy (ω (n + 1)) = discreteEnstrophy (ω n) := by
    intro n
    let ψm : ZMod N × ZMod N → ℝ := fun q => (ψ n q + ψ (n + 1) q) / 2
    let ωm : ZMod N × ZMod N → ℝ := fun q => (ω n q + ω (n + 1) q) / 2
    have hdiff_Z : discreteEnstrophy (ω (n + 1)) - discreteEnstrophy (ω n) =
        ∑ p : ZMod N × ZMod N, ωm p * (ω (n + 1) p - ω n p) := by
      unfold discreteEnstrophy
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [ωm]; ring
    have hzero : ∑ p : ZMod N × ZMod N, ωm p * (ω (n + 1) p - ω n p) = 0 := by
      have h1 : ∑ p, ωm p * (ω (n + 1) p - ω n p) =
          -Δt * ∑ p, ωm p * arakawaJ ψm ωm p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [hstep_mul n p]; ring
      rw [h1, (arakawa_jacobian_antisymm_energy_enstrophy N ψm ωm).2.2, mul_zero]
    linarith
  have hC_step : ∀ n : ℕ, ∑ p : ZMod N × ZMod N, ω (n + 1) p = ∑ p : ZMod N × ZMod N, ω n p := by
    intro n
    let ψm : ZMod N × ZMod N → ℝ := fun q => (ψ n q + ψ (n + 1) q) / 2
    let ωm : ZMod N × ZMod N → ℝ := fun q => (ω n q + ω (n + 1) q) / 2
    have hdiff : (∑ p, ω (n + 1) p) - ∑ p, ω n p = -Δt * ∑ p, arakawaJ ψm ωm p := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => hstep_mul n p
    rw [arakawa_sum_zero ψm ωm, mul_zero] at hdiff
    linarith
  have hE_all : ∀ n, discreteEnergy (ψ n) (ω n) = discreteEnergy (ψ 0) (ω 0) := by
    intro n; induction n with | zero => rfl | succ k ih => rw [hE_step k, ih]
  have hZ_all : ∀ n, discreteEnstrophy (ω n) = discreteEnstrophy (ω 0) := by
    intro n; induction n with | zero => rfl | succ k ih => rw [hZ_step k, ih]
  have hC_all : ∀ n, ∑ p, ω n p = ∑ p, ω 0 p := by
    intro n; induction n with | zero => rfl | succ k ih => rw [hC_step k, ih]
  refine ⟨hE_all, hZ_all, hC_all, fun n p => ?_, ?_⟩
  · rw [← hZ_all n]; exact pointwise_abs_le_sqrt_two_enstrophy (ω n) p
  · let ψ₀ : ZMod 3 × ZMod 3 → ℝ := fun p => if p = (0, 0) then 1 else 0
    let ω₀ : ZMod 3 × ZMod 3 → ℝ := fun p => if p = (1, 0) then 1 else 0
    refine ⟨ψ₀, ω₀, ?_⟩
    let J : ZMod 3 × ZMod 3 → ℝ := arakawaJ ψ₀ ω₀
    have hexp : discreteEnstrophy (fun p => ω₀ p - Δt * J p) =
        discreteEnstrophy ω₀ + (Δt ^ 2 / 2) * ∑ p : ZMod 3 × ZMod 3, (J p) ^ 2 := by
      unfold discreteEnstrophy
      have horth : ∑ p : ZMod 3 × ZMod 3, ω₀ p * J p = 0 :=
        (arakawa_jacobian_antisymm_energy_enstrophy 3 ψ₀ ω₀).2.2
      have hsq : ∑ p : ZMod 3 × ZMod 3, (ω₀ p - Δt * J p) ^ 2 =
          (∑ p, (ω₀ p) ^ 2) - 2 * Δt * (∑ p, ω₀ p * J p) + Δt ^ 2 * ∑ p, (J p) ^ 2 := by
        have h : ∀ p : ZMod 3 × ZMod 3,
            (ω₀ p - Δt * J p) ^ 2 = (ω₀ p) ^ 2 - 2 * Δt * (ω₀ p * J p) + Δt ^ 2 * (J p) ^ 2 :=
          fun p => by ring
        simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsq, horth]; ring
    dsimp only
    change discreteEnstrophy ω₀ < discreteEnstrophy (fun p => ω₀ p - Δt * J p)
    rw [hexp]
    have hJ_pos : 0 < (J (1, 1)) ^ 2 := by
      have hval : J (1, 1) = 1 / 12 := by
        dsimp only [J, arakawaJ, arakawaJ_pp, arakawaJ_px, arakawaJ_xp, ψ₀, ω₀]
        norm_num [show ((1 : ZMod 3) + 1) = 2 by decide,
          show ((1 : ZMod 3) - 1) = 0 by decide,
          show ((2 : ZMod 3) ≠ 0) by decide]
      rw [hval]; norm_num
    have hsum_pos : 0 < ∑ p : ZMod 3 × ZMod 3, (J p) ^ 2 :=
      lt_of_lt_of_le hJ_pos (Finset.single_le_sum (fun q _ => sq_nonneg (J q)) (Finset.mem_univ (1, 1)))
    have hterm_pos : 0 < (Δt ^ 2 / 2) * ∑ p : ZMod 3 × ZMod 3, (J p) ^ 2 := by positivity
    linarith

section DiscretePoisson

variable {N : ℕ} [NeZero N]

abbrev Grid2D (N : ℕ) := ZMod N × ZMod N

/-- Discrete periodic negative Laplacian `-Δ_h` as a linear map on `Grid2D N → ℝ`. -/
def negLapLin (N : ℕ) : (Grid2D N → ℝ) →ₗ[ℝ] (Grid2D N → ℝ) where
  toFun ψ p := -laplacian2D ψ p
  map_add' φ ψ := by funext p; unfold laplacian2D; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by funext p; unfold laplacian2D; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Mean-sum linear functional `ω ↦ ∑ p, ω p` on `Grid2D N → ℝ`. -/
def sumLin (N : ℕ) [NeZero N] : (Grid2D N → ℝ) →ₗ[ℝ] ℝ where
  toFun ω := ∑ p : Grid2D N, ω p
  map_add' φ ψ := Finset.sum_add_distrib
  map_smul' c ψ := by simp [Finset.mul_sum]

/-- Zero-mean periodic subspace `V₀ = ker(sumLin N)`. -/
abbrev ZeroMean (N : ℕ) [NeZero N] : Submodule ℝ (Grid2D N → ℝ) := LinearMap.ker (sumLin N)

lemma negLap_sum_zero (ψ : Grid2D N → ℝ) :
    ∑ p : Grid2D N, (-laplacian2D ψ p) = 0 := by
  have h1 : ∑ p : Grid2D N, (-laplacian2D ψ p) =
      ∑ p : Grid2D N, (1 : ℝ) * (-laplacian2D ψ p) := by
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [h1, discrete_green_first (fun _ => (1 : ℝ)) ψ]
  simp

private lemma negLap_eq_zero_const {ψ : Grid2D N → ℝ} (h : ∀ p, -laplacian2D ψ p = 0) :
    ∀ p : Grid2D N, ψ p = ψ (0, 0) := by
  have hsum0 : ∑ p : Grid2D N,
      ((ψ (p.1 + 1, p.2) - ψ p) ^ 2 + (ψ (p.1, p.2 + 1) - ψ p) ^ 2) = 0 := by
    have hgreen := discrete_green_first ψ ψ
    have hlhs : ∑ p : Grid2D N, ψ p * (-laplacian2D ψ p) = 0 := by
      refine Finset.sum_eq_zero fun p _ => by rw [h p, mul_zero]
    rw [hlhs] at hgreen
    have hsq : ∀ p : Grid2D N,
        (ψ (p.1 + 1, p.2) - ψ p) * (ψ (p.1 + 1, p.2) - ψ p) +
        (ψ (p.1, p.2 + 1) - ψ p) * (ψ (p.1, p.2 + 1) - ψ p) =
        (ψ (p.1 + 1, p.2) - ψ p) ^ 2 + (ψ (p.1, p.2 + 1) - ψ p) ^ 2 := fun p => by ring
    simp_rw [hsq] at hgreen
    exact hgreen.symm
  have hstep : ∀ p : Grid2D N, ψ (p.1 + 1, p.2) = ψ p ∧ ψ (p.1, p.2 + 1) = ψ p := by
    intro p
    have hterm0 : (ψ (p.1 + 1, p.2) - ψ p) ^ 2 + (ψ (p.1, p.2 + 1) - ψ p) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
        add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum0 p (Finset.mem_univ p)
    have h1 : (ψ (p.1 + 1, p.2) - ψ p) ^ 2 = 0 := by nlinarith [sq_nonneg (ψ (p.1, p.2 + 1) - ψ p)]
    have h2 : (ψ (p.1, p.2 + 1) - ψ p) ^ 2 = 0 := by nlinarith [sq_nonneg (ψ (p.1 + 1, p.2) - ψ p)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  have hwalk_x : ∀ (m : ℕ) (b : ZMod N), ψ ((m : ZMod N), b) = ψ (0, b) := by
    intro m b
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, (hstep ((k : ZMod N), b)).1, ih]
  have hwalk_y : ∀ (n : ℕ), ψ (0, (n : ZMod N)) = ψ (0, 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, (hstep (0, (k : ZMod N))).2, ih]
  intro p
  have hx : ((p.1.val : ℕ) : ZMod N) = p.1 := ZMod.natCast_zmod_val p.1
  have hy : ((p.2.val : ℕ) : ZMod N) = p.2 := ZMod.natCast_zmod_val p.2
  calc ψ p = ψ (((p.1.val : ℕ) : ZMod N), ((p.2.val : ℕ) : ZMod N)) := by rw [hx, hy]
    _ = ψ (0, ((p.2.val : ℕ) : ZMod N)) := hwalk_x p.1.val _
    _ = ψ (0, 0) := hwalk_y p.2.val

/-- Restricted discrete negative Laplacian `-Δ_h : V₀ →ₗ[ℝ] V₀` on zero-mean fields. -/
def negLapZeroMean (N : ℕ) [NeZero N] : ZeroMean N →ₗ[ℝ] ZeroMean N where
  toFun ψ := ⟨negLapLin N ψ.1, negLap_sum_zero ψ.1⟩
  map_add' φ ψ := Subtype.ext ((negLapLin N).map_add φ.1 ψ.1)
  map_smul' c ψ := Subtype.ext ((negLapLin N).map_smul c ψ.1)

lemma negLapZeroMean_injective : Function.Injective (negLapZeroMean N) := by
  intro φ ψ hEq
  have hdiff : negLapZeroMean N (φ - ψ) = 0 := by rw [map_sub, hEq, sub_self]
  have hlap0 : ∀ p, -laplacian2D (φ.1 - ψ.1) p = 0 := fun p =>
    congrFun (congrArg Subtype.val hdiff) p
  have hconst := negLap_eq_zero_const hlap0
  have hsum0 : ∑ p : Grid2D N, (φ.1 - ψ.1) p = 0 := (φ - ψ).2
  have hsum_c : ∑ p : Grid2D N, (φ.1 - ψ.1) p =
      (Fintype.card (Grid2D N) : ℝ) * (φ.1 - ψ.1) (0, 0) := by
    calc ∑ p : Grid2D N, (φ.1 - ψ.1) p
        = ∑ _p : Grid2D N, (φ.1 - ψ.1) (0, 0) := Finset.sum_congr rfl fun p _ => hconst p
      _ = (Fintype.card (Grid2D N) : ℝ) * (φ.1 - ψ.1) (0, 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Grid2D N) : ℝ) := by
    have hN : 0 < N := NeZero.pos N
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]; positivity
  have hc0 : (φ.1 - ψ.1) (0, 0) = 0 := by nlinarith
  have hsub0 : φ - ψ = 0 := Subtype.ext (funext fun p => by
    change (φ.1 - ψ.1) p = 0
    rw [hconst p, hc0])
  exact sub_eq_zero.mp hsub0

/-- Exact discrete periodic Poisson Green isomorphism `-Δ_h : V₀ ≃ₗ[ℝ] V₀` for every `N ≥ 1`. -/
noncomputable def negLapZeroMeanEquiv (N : ℕ) [NeZero N] : ZeroMean N ≃ₗ[ℝ] ZeroMean N :=
  LinearEquiv.ofBijective (negLapZeroMean N)
    ⟨negLapZeroMean_injective, LinearMap.injective_iff_surjective.mp negLapZeroMean_injective⟩

/-- Orthogonal mean-removal projection onto `ZeroMean N`. -/
noncomputable def zeroMeanProj (N : ℕ) [NeZero N] : (Grid2D N → ℝ) →ₗ[ℝ] ZeroMean N where
  toFun ω :=
    ⟨fun p => ω p - (∑ q : Grid2D N, ω q) / (Fintype.card (Grid2D N) : ℝ), by
      show ∑ p : Grid2D N, (ω p - (∑ q : Grid2D N, ω q) / (Fintype.card (Grid2D N) : ℝ)) = 0
      have hcard_ne : (Fintype.card (Grid2D N) : ℝ) ≠ 0 := by
        have hN : 0 < N := NeZero.pos N
        simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]; positivity
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_ne]; ring⟩
  map_add' φ ψ := Subtype.ext (funext fun p => by
    change (φ p + ψ p) - (∑ q : Grid2D N, (φ q + ψ q)) / (Fintype.card (Grid2D N) : ℝ) =
      (φ p - (∑ q : Grid2D N, φ q) / (Fintype.card (Grid2D N) : ℝ)) +
      (ψ p - (∑ q : Grid2D N, ψ q) / (Fintype.card (Grid2D N) : ℝ))
    rw [Finset.sum_add_distrib, add_div]; ring)
  map_smul' c ψ := Subtype.ext (funext fun p => by
    change c * ψ p - (∑ q : Grid2D N, c * ψ q) / (Fintype.card (Grid2D N) : ℝ) =
      c * (ψ p - (∑ q : Grid2D N, ψ q) / (Fintype.card (Grid2D N) : ℝ))
    rw [← Finset.mul_sum, mul_div_assoc]; ring)

/-- Total linear Poisson Green inverse `G : (Grid2D N → ℝ) →ₗ[ℝ] (Grid2D N → ℝ)`,
mapping every zero-mean `ω` to the unique zero-mean streamfunction `ψ` with `-Δ_h ψ = ω`. -/
noncomputable def poissonInv (N : ℕ) [NeZero N] : (Grid2D N → ℝ) →ₗ[ℝ] (Grid2D N → ℝ) :=
  (ZeroMean N).subtype.comp ((negLapZeroMeanEquiv N).symm.toLinearMap.comp (zeroMeanProj N))

lemma poissonInv_sum_zero (ω : Grid2D N → ℝ) :
    ∑ p : Grid2D N, poissonInv N ω p = 0 :=
  ((negLapZeroMeanEquiv N).symm (zeroMeanProj N ω)).2

lemma negLap_poissonInv {ω : Grid2D N → ℝ} (hω : ∑ p : Grid2D N, ω p = 0) :
    ∀ p : Grid2D N, -laplacian2D (poissonInv N ω) p = ω p := by
  have hproj : (zeroMeanProj N ω).1 = ω := by
    funext p
    show ω p - (∑ q : Grid2D N, ω q) / (Fintype.card (Grid2D N) : ℝ) = ω p
    rw [hω, zero_div, sub_zero]
  have happ : negLapZeroMean N ((negLapZeroMeanEquiv N).symm (zeroMeanProj N ω)) = zeroMeanProj N ω :=
    (negLapZeroMeanEquiv N).apply_symm_apply (zeroMeanProj N ω)
  intro p
  have hp := congrFun (congrArg Subtype.val happ) p
  rw [hproj] at hp
  exact hp

lemma arakawaJ_eq_of_negLap_eq {ψ₁ ψ₂ ω : Grid2D N → ℝ}
    (h1 : ∀ p, -laplacian2D ψ₁ p = ω p) (h2 : ∀ p, -laplacian2D ψ₂ p = ω p) :
    arakawaJ ψ₁ ω = arakawaJ ψ₂ ω := by
  have hdiff : ∀ p, -laplacian2D (fun q => ψ₁ q - ψ₂ q) p = 0 := by
    intro p; have a := h1 p; have b := h2 p; unfold laplacian2D at a b ⊢; linarith
  have hconst := negLap_eq_zero_const hdiff
  let c : ℝ := ψ₁ (0, 0) - ψ₂ (0, 0)
  have hshift : ∀ q, ψ₁ q = ψ₂ q + c := fun q => by
    have hq := hconst q; dsimp only [c] at hq ⊢; linarith
  funext p; unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp; simp_rw [hshift]; ring

end DiscretePoisson

section ThetaTrichotomy

/-- Universal `θ`-method energy and enstrophy defect identity for EVERY Poisson-coupled
2D Euler–Arakawa step `(ψ₀, ω₀) ↦ (ψ₁, ω₁)` on `(ZMod N)²`:
1. `Z(ω₁) - Z(ω₀) = ((1 - 2 θ) Δt² / 2) ∑ J_A(ψ_θ, ω_θ)²`,
2. `E(ψ₁, ω₁) - E(ψ₀, ω₀) = (1 - 2 θ) E(ψ₁ - ψ₀, ω₁ - ω₀)` with `E(ψ₁ - ψ₀, ω₁ - ω₀) ≥ 0`
   and `E(ψ₁ - ψ₀, ω₁ - ω₀) = 0 ↔ ∀ p, J_A(ψ_θ, ω_θ) p = 0`. -/
theorem arakawa_theta_step_energy_enstrophy_defect {N : ℕ} [NeZero N] (Δt θ : ℝ) (hΔt : 0 < Δt)
    (ψ₀ ω₀ ψ₁ ω₁ : Grid2D N → ℝ)
    (hp0 : ∀ p, -laplacian2D ψ₀ p = ω₀ p)
    (hp1 : ∀ p, -laplacian2D ψ₁ p = ω₁ p)
    (hstep : ∀ p,
      (ω₁ p - ω₀ p) / Δt =
        -arakawaJ (fun q => (1 - θ) * ψ₀ q + θ * ψ₁ q)
                  (fun q => (1 - θ) * ω₀ q + θ * ω₁ q) p) :
    let ψθ : Grid2D N → ℝ := fun q => (1 - θ) * ψ₀ q + θ * ψ₁ q
    let ωθ : Grid2D N → ℝ := fun q => (1 - θ) * ω₀ q + θ * ω₁ q
    let Jθ : Grid2D N → ℝ := arakawaJ ψθ ωθ
    discreteEnstrophy ω₁ - discreteEnstrophy ω₀ =
      ((1 - 2 * θ) * Δt ^ 2 / 2) * ∑ p : Grid2D N, (Jθ p) ^ 2 ∧
    discreteEnergy ψ₁ ω₁ - discreteEnergy ψ₀ ω₀ =
      (1 - 2 * θ) * discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) ∧
    0 ≤ discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) ∧
    (discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) = 0 ↔
      ∀ p : Grid2D N, Jθ p = 0) := by
  intro ψθ ωθ Jθ
  have hΔt_ne : Δt ≠ 0 := ne_of_gt hΔt
  have hdw : ∀ p, ω₁ p - ω₀ p = -Δt * Jθ p := by
    intro p; have h := hstep p; field_simp [hΔt_ne] at h; dsimp only [Jθ, ψθ, ωθ]; linarith
  have hlap_diff : ∀ p, -laplacian2D (fun q => ψ₁ q - ψ₀ q) p = ω₁ p - ω₀ p := by
    intro p; have a := hp1 p; have b := hp0 p; unfold laplacian2D at a b ⊢; dsimp only; linarith
  have hlap_θ : ∀ p, -laplacian2D ψθ p = ωθ p := by
    intro p; have a := hp0 p; have b := hp1 p; dsimp only [ψθ, ωθ]
    unfold laplacian2D at a b ⊢; dsimp only; linear_combination (1 - θ) * a + θ * b
  have hZ_def : discreteEnstrophy ω₁ - discreteEnstrophy ω₀ =
      ((1 - 2 * θ) * Δt ^ 2 / 2) * ∑ p : Grid2D N, (Jθ p) ^ 2 := by
    have horth : ∑ p : Grid2D N, ωθ p * Jθ p = 0 :=
      (arakawa_jacobian_antisymm_energy_enstrophy N ψθ ωθ).2.2
    have hpt : ∀ p : Grid2D N,
        (1 / 2 : ℝ) * ((ω₁ p) ^ 2 - (ω₀ p) ^ 2) =
          -Δt * (ωθ p * Jθ p) + ((1 - 2 * θ) * Δt ^ 2 / 2) * (Jθ p) ^ 2 := by
      intro p
      have h1 := hdw p
      have h2 : ω₁ p + ω₀ p = 2 * ωθ p + (1 - 2 * θ) * (ω₁ p - ω₀ p) := by dsimp only [ωθ]; ring
      have h3 : (ω₁ p) ^ 2 - (ω₀ p) ^ 2 = (ω₁ p - ω₀ p) * (ω₁ p + ω₀ p) := by ring
      rw [h3, h2, h1]; ring
    unfold discreteEnstrophy
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [horth]; ring
  have hE_def : discreteEnergy ψ₁ ω₁ - discreteEnergy ψ₀ ω₀ =
      (1 - 2 * θ) * discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) := by
    have hcross : ∑ p : Grid2D N, (ψ₁ p - ψ₀ p) * ωθ p = ∑ p : Grid2D N, ψθ p * (ω₁ p - ω₀ p) := by
      calc ∑ p, (ψ₁ p - ψ₀ p) * ωθ p
          = ∑ p, (ψ₁ p - ψ₀ p) * (-laplacian2D ψθ p) :=
            Finset.sum_congr rfl fun p _ => by rw [hlap_θ p]
        _ = ∑ p, (-laplacian2D (fun q => ψ₁ q - ψ₀ q) p) * ψθ p :=
            discrete_laplacian_self_adjoint (fun q => ψ₁ q - ψ₀ q) ψθ
        _ = ∑ p, ψθ p * (ω₁ p - ω₀ p) :=
            Finset.sum_congr rfl fun p _ => by rw [hlap_diff p, mul_comm]
    have hpair : ∑ p : Grid2D N, (ψ₁ p * ω₁ p - ψ₀ p * ω₀ p) =
        (∑ p, ψθ p * (ω₁ p - ω₀ p)) + (∑ p, (ψ₁ p - ψ₀ p) * ωθ p) +
          (1 - 2 * θ) * ∑ p, (ψ₁ p - ψ₀ p) * (ω₁ p - ω₀ p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [ψθ, ωθ]; ring
    have horthE : ∑ p : Grid2D N, ψθ p * (ω₁ p - ω₀ p) = 0 := by
      have h := (arakawa_jacobian_antisymm_energy_enstrophy N ψθ ωθ).2.1
      have hrew : ∑ p, ψθ p * (ω₁ p - ω₀ p) = -Δt * ∑ p, ψθ p * Jθ p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hdw p]; ring
      rw [hrew, h, mul_zero]
    unfold discreteEnergy
    rw [← mul_sub, ← Finset.sum_sub_distrib, hpair, hcross, horthE]; ring
  have hE_diff_eq : discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) =
      (1 / 2 : ℝ) * ∑ p : Grid2D N,
        (((ψ₁ (p.1 + 1, p.2) - ψ₀ (p.1 + 1, p.2)) - (ψ₁ p - ψ₀ p)) ^ 2 +
         ((ψ₁ (p.1, p.2 + 1) - ψ₀ (p.1, p.2 + 1)) - (ψ₁ p - ψ₀ p)) ^ 2) := by
    unfold discreteEnergy; congr 1
    have h1 : ∑ p : Grid2D N, (ψ₁ p - ψ₀ p) * (ω₁ p - ω₀ p) =
        ∑ p : Grid2D N, (ψ₁ p - ψ₀ p) * (-laplacian2D (fun q => ψ₁ q - ψ₀ q) p) :=
      Finset.sum_congr rfl fun p _ => by rw [hlap_diff p]
    rw [h1, discrete_green_first]; refine Finset.sum_congr rfl fun p _ => by ring
  have hE_nn : 0 ≤ discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) := by
    rw [hE_diff_eq]
    have hnn : 0 ≤ ∑ p : Grid2D N,
        (((ψ₁ (p.1 + 1, p.2) - ψ₀ (p.1 + 1, p.2)) - (ψ₁ p - ψ₀ p)) ^ 2 +
         ((ψ₁ (p.1, p.2 + 1) - ψ₀ (p.1, p.2 + 1)) - (ψ₁ p - ψ₀ p)) ^ 2) :=
      Finset.sum_nonneg fun p _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hE_iff : discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) = 0 ↔
      ∀ p : Grid2D N, Jθ p = 0 := by
    constructor
    · intro h0
      rw [hE_diff_eq] at h0
      have hsum0 : ∑ p : Grid2D N,
          (((ψ₁ (p.1 + 1, p.2) - ψ₀ (p.1 + 1, p.2)) - (ψ₁ p - ψ₀ p)) ^ 2 +
           ((ψ₁ (p.1, p.2 + 1) - ψ₀ (p.1, p.2 + 1)) - (ψ₁ p - ψ₀ p)) ^ 2) = 0 := by linarith
      have hstep0 : ∀ p : Grid2D N,
          (ψ₁ (p.1 + 1, p.2) - ψ₀ (p.1 + 1, p.2) = ψ₁ p - ψ₀ p) ∧
          (ψ₁ (p.1, p.2 + 1) - ψ₀ (p.1, p.2 + 1) = ψ₁ p - ψ₀ p) := by
        intro p
        have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ =>
          add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum0 p (Finset.mem_univ p)
        have ha : ((ψ₁ (p.1 + 1, p.2) - ψ₀ (p.1 + 1, p.2)) - (ψ₁ p - ψ₀ p)) ^ 2 = 0 := by
          nlinarith [sq_nonneg ((ψ₁ (p.1, p.2 + 1) - ψ₀ (p.1, p.2 + 1)) - (ψ₁ p - ψ₀ p))]
        have hb : ((ψ₁ (p.1, p.2 + 1) - ψ₀ (p.1, p.2 + 1)) - (ψ₁ p - ψ₀ p)) ^ 2 = 0 := by
          nlinarith [sq_nonneg ((ψ₁ (p.1 + 1, p.2) - ψ₀ (p.1 + 1, p.2)) - (ψ₁ p - ψ₀ p))]
        exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sub_eq_zero.mp (sq_eq_zero_iff.mp hb)⟩
      intro p
      have hx1 := (hstep0 p).1; have hx2 := (hstep0 (p.1 - 1, p.2)).1
      have hy1 := (hstep0 p).2; have hy2 := (hstep0 (p.1, p.2 - 1)).2
      rw [sub_add_cancel p.1 1] at hx2; rw [sub_add_cancel p.2 1] at hy2
      have hlap0 : -laplacian2D (fun q => ψ₁ q - ψ₀ q) p = 0 := by unfold laplacian2D; linarith
      have hdw0 : -Δt * Jθ p = 0 := by rw [← hdw p, ← hlap_diff p, hlap0]
      exact (mul_eq_zero.mp hdw0).resolve_left (neg_ne_zero.mpr hΔt_ne)
    · intro hJ0
      unfold discreteEnergy
      have hsum0 : ∑ p : Grid2D N, (ψ₁ p - ψ₀ p) * (ω₁ p - ω₀ p) = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [hdw p, hJ0 p, mul_zero, mul_zero]
      rw [hsum0, mul_zero]
  exact ⟨hZ_def, hE_def, hE_nn, hE_iff⟩

/-- Explicit Poisson-coupled Forward Euler counterexample on `(ZMod 3)²`:
for every `Δt > 0`, there exist `(ψ₀, ω₀)` and `(ψ₁, ω₁)` satisfying BOTH discrete Poisson
equations `-Δ_h ψ₀ = ω₀` and `-Δ_h ψ₁ = ω₁` and the Forward Euler step `ω₁ = ω₀ - Δt J_A(ψ₀, ω₀)`
with STRICT simultaneous growth of BOTH kinetic energy and enstrophy. -/
theorem arakawa_coupled_forward_euler_growth (Δt : ℝ) (hΔt : 0 < Δt) :
    ∃ ψ₀ ω₀ ψ₁ ω₁ : ZMod 3 × ZMod 3 → ℝ,
      (∀ p, -laplacian2D ψ₀ p = ω₀ p) ∧
      (∀ p, -laplacian2D ψ₁ p = ω₁ p) ∧
      (∀ p, ω₁ p = ω₀ p - Δt * arakawaJ ψ₀ ω₀ p) ∧
      discreteEnergy ψ₀ ω₀ < discreteEnergy ψ₁ ω₁ ∧
      discreteEnstrophy ω₀ < discreteEnstrophy ω₁ := by
  let ψ₀ : ZMod 3 × ZMod 3 → ℝ := fun p =>
    if p = (0, 0) then 1 else if p = (1, 1) then 2 else 0
  let ω₀ : ZMod 3 × ZMod 3 → ℝ := fun p => -laplacian2D ψ₀ p
  let J₀ : ZMod 3 × ZMod 3 → ℝ := arakawaJ ψ₀ ω₀
  let ω₁ : ZMod 3 × ZMod 3 → ℝ := fun p => ω₀ p - Δt * J₀ p
  let ψ₁ : ZMod 3 × ZMod 3 → ℝ := fun p => ψ₀ p - Δt * poissonInv 3 J₀ p
  have hstep : ∀ p, (ω₁ p - ω₀ p) / Δt =
      -arakawaJ (fun q => (1 - (0 : ℝ)) * ψ₀ q + (0 : ℝ) * ψ₁ q)
                (fun q => (1 - (0 : ℝ)) * ω₀ q + (0 : ℝ) * ω₁ q) p := by
    intro p
    have hΔt_ne : Δt ≠ 0 := ne_of_gt hΔt
    have hfunψ : (fun q => (1 - (0 : ℝ)) * ψ₀ q + (0 : ℝ) * ψ₁ q) = ψ₀ := by funext q; ring
    have hfunω : (fun q => (1 - (0 : ℝ)) * ω₀ q + (0 : ℝ) * ω₁ q) = ω₀ := by funext q; ring
    rw [hfunψ, hfunω]; dsimp only [ω₁, J₀]; field_simp [hΔt_ne]; ring
  have hψ0_eval :
      ψ₀ (0, 0) = 1 ∧ ψ₀ (0, 1) = 0 ∧ ψ₀ (0, 2) = 0 ∧
      ψ₀ (1, 0) = 0 ∧ ψ₀ (1, 1) = 2 ∧ ψ₀ (1, 2) = 0 ∧
      ψ₀ (2, 0) = 0 ∧ ψ₀ (2, 1) = 0 ∧ ψ₀ (2, 2) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ψ₀]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide)]; simp
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    · dsimp only [ψ₀]; rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  have hz3 :
      ((0 : ZMod 3) + 1 = 1) ∧ ((0 : ZMod 3) - 1 = 2) ∧
      ((1 : ZMod 3) + 1 = 2) ∧ ((1 : ZMod 3) - 1 = 0) ∧
      ((2 : ZMod 3) + 1 = 0) ∧ ((2 : ZMod 3) - 1 = 1) := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hω0_eval :
      ω₀ (0, 0) = 4 ∧ ω₀ (0, 1) = -3 ∧ ω₀ (0, 2) = -1 ∧
      ω₀ (1, 0) = -3 ∧ ω₀ (1, 1) = 8 ∧ ω₀ (1, 2) = -2 ∧
      ω₀ (2, 0) = -1 ∧ ω₀ (2, 1) = -2 ∧ ω₀ (2, 2) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [ω₀, laplacian2D];
       simp only [hz3.1, hz3.2.1, hz3.2.2.1, hz3.2.2.2.1, hz3.2.2.2.2.1, hz3.2.2.2.2.2,
         hψ0_eval.1, hψ0_eval.2.1, hψ0_eval.2.2.1, hψ0_eval.2.2.2.1, hψ0_eval.2.2.2.2.1,
         hψ0_eval.2.2.2.2.2.1, hψ0_eval.2.2.2.2.2.2.1, hψ0_eval.2.2.2.2.2.2.2.1,
         hψ0_eval.2.2.2.2.2.2.2.2];
       norm_num)
  have hJ02 : J₀ (0, 2) = 1 / 2 := by
    dsimp only [J₀, arakawaJ, arakawaJ_pp, arakawaJ_px, arakawaJ_xp]
    simp only [hz3.1, hz3.2.1, hz3.2.2.2.2.1, hz3.2.2.2.2.2,
      hψ0_eval.1, hψ0_eval.2.1, hψ0_eval.2.2.2.1, hψ0_eval.2.2.2.2.1,
      hψ0_eval.2.2.2.2.2.1, hψ0_eval.2.2.2.2.2.2.1, hψ0_eval.2.2.2.2.2.2.2.1,
      hψ0_eval.2.2.2.2.2.2.2.2,
      hω0_eval.1, hω0_eval.2.1, hω0_eval.2.2.2.1, hω0_eval.2.2.2.2.1,
      hω0_eval.2.2.2.2.2.1, hω0_eval.2.2.2.2.2.2.1, hω0_eval.2.2.2.2.2.2.2.1,
      hω0_eval.2.2.2.2.2.2.2.2]
    norm_num
  have hp1 : ∀ p, -laplacian2D ψ₁ p = ω₁ p := by
    intro p
    have hinv : -laplacian2D (poissonInv 3 J₀) p = J₀ p :=
      negLap_poissonInv (arakawa_sum_zero ψ₀ ω₀) p
    have hlin : -laplacian2D ψ₁ p = -laplacian2D ψ₀ p - Δt * (-laplacian2D (poissonInv 3 J₀) p) := by
      dsimp only [ψ₁]; unfold laplacian2D; ring
    rw [hlin, hinv]
  have hdef := arakawa_theta_step_energy_enstrophy_defect Δt 0 hΔt ψ₀ ω₀ ψ₁ ω₁
    (fun _ => rfl) hp1 hstep
  have hfunψ : (fun q => (1 - (0 : ℝ)) * ψ₀ q + (0 : ℝ) * ψ₁ q) = ψ₀ := by funext q; ring
  have hfunω : (fun q => (1 - (0 : ℝ)) * ω₀ q + (0 : ℝ) * ω₁ q) = ω₀ := by funext q; ring
  have hJ_nz : ¬ (∀ p : ZMod 3 × ZMod 3, J₀ p = 0) := by
    intro hall; have := hall (0, 2); linarith [hJ02]
  have hE_diff_pos : 0 < discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) := by
    have hne : discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) ≠ 0 := by
      intro h0; have hall := hdef.2.2.2.mp h0; rw [hfunψ, hfunω] at hall; exact hJ_nz hall
    exact lt_of_le_of_ne hdef.2.2.1 hne.symm
  have hZ_sum_pos : 0 < ∑ p : ZMod 3 × ZMod 3, (J₀ p) ^ 2 := by
    have hpt : (0 : ℝ) < (J₀ (0, 2)) ^ 2 := by rw [hJ02]; norm_num
    exact lt_of_lt_of_le hpt (Finset.single_le_sum (fun q _ => sq_nonneg (J₀ q)) (Finset.mem_univ (0, 2)))
  have hZ_eq : discreteEnstrophy ω₁ - discreteEnstrophy ω₀ =
      (Δt ^ 2 / 2) * ∑ p : ZMod 3 × ZMod 3, (J₀ p) ^ 2 := by
    have h := hdef.1; rw [hfunψ, hfunω] at h; linarith
  have hE_eq : discreteEnergy ψ₁ ω₁ - discreteEnergy ψ₀ ω₀ =
      discreteEnergy (fun q => ψ₁ q - ψ₀ q) (fun q => ω₁ q - ω₀ q) := by
    have h := hdef.2.1; linarith
  have hZ_gt : discreteEnstrophy ω₀ < discreteEnstrophy ω₁ := by
    have hpos : 0 < (Δt ^ 2 / 2) * ∑ p : ZMod 3 × ZMod 3, (J₀ p) ^ 2 := by positivity
    linarith
  have hE_gt : discreteEnergy ψ₀ ω₀ < discreteEnergy ψ₁ ω₁ := by linarith
  exact ⟨ψ₀, ω₀, ψ₁, ω₁, fun _ => rfl, hp1, fun _ => rfl, hE_gt, hZ_gt⟩

end ThetaTrichotomy

end MorpheusNS17
