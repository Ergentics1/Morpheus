module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.ZMod.Basic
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
private lemma discrete_green_first {N : ℕ} [NeZero N] (φ ψ : ZMod N × ZMod N → ℝ) :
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
private lemma discrete_laplacian_self_adjoint {N : ℕ} [NeZero N] (φ ψ : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, φ p * (-laplacian2D ψ p) =
      ∑ p : ZMod N × ZMod N, (-laplacian2D φ p) * ψ p := by
  rw [discrete_green_first φ ψ]
  have hsymm : ∑ p : ZMod N × ZMod N, (-laplacian2D φ p) * ψ p =
      ∑ p : ZMod N × ZMod N, ψ p * (-laplacian2D φ p) := by
    refine Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [hsymm, discrete_green_first ψ φ]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- Exact circulation cancellation `∑ J_A(ψ, ω) = 0` on `(ZMod N)²`. -/
private lemma arakawa_sum_zero {N : ℕ} [NeZero N] (ψ ω : ZMod N × ZMod N → ℝ) :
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

private lemma pointwise_abs_le_sqrt_two_enstrophy {N : ℕ} [NeZero N]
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

end MorpheusNS17
