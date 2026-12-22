-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

public import MorpheusDTF20

/-!
# Palomar Solution (`Solution`) — Morpheus Paper #20 (8/8 Mathlib4 Control & Calculus Suite)

Discharges all 8 universally quantified theorems in `MorpheusDTF20Challenge` with zero `sorryAx`
and zero `Lean.ofReduceBool`, using byte-identical pure term-mode definitions matching `Challenge.lean`.
-/

namespace MorpheusDTF20Challenge

@[expose] public section

/-- Pure term-mode Algorithm 1 LTI pushforward distribution `Δ_k ⊆ ℝ^n`. -/
public def algDelta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℕ → Submodule ℝ (Fin n → ℝ) :=
  Nat.rec ⊥ (fun _ prev =>
    Submodule.map (Matrix.mulVecLin A) prev ⊔ LinearMap.range (Matrix.mulVecLin B))

/-- Lifted state-input distribution `E_k = π_x⁻¹(Δ_k) ⊆ ℝ^n × ℝ^m`. -/
public def algE {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
  Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) (algDelta A B k)

/-- `k`-step Kalman controllability subspace `⨆_{j < k} im(A^j B) ⊆ ℝ^n`. -/
public def kalmanSubspace {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ (j : Fin k), LinearMap.range (Matrix.mulVecLin (A ^ (j : ℕ) * B))

/-- Pure term-mode 1-step delay plant `x^+ = u` on `ℝ^1 × ℝ^1`. -/
public def delayF (_x u : Fin 1 → ℝ) : Fin 1 → ℝ := u

/-- Pure term-mode decoupled uncontrollable plant state matrix `x₁^+ = x₁, x₂^+ = u`. -/
public def decA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)

/-- Pure term-mode decoupled uncontrollable plant input matrix `B = [0; 1]`. -/
public def decB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of (fun i _ => if i = 1 then (1 : ℝ) else 0)

/-- Pure term-mode Kolar-Schöberl-Diwold 3-state 2-input nonlinear triangular plant. -/
public def kolarF (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then x 1 + x 0 * u 1
    else if i = 1 then u 0 + x 2 * x 2
    else u 1

/-- Pure term-mode exact global Fréchet derivative `df(x, u)` of `kolarF`. -/
public def kolarDF (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then
      (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
                (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      + (x 0) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
                  (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else if i = 1 then
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      + (2 * x 2) • ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
                      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))

theorem distribution_codistribution_duality
    {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (E : Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))) :
    (Module.finrank ℝ E + Module.finrank ℝ (Submodule.dualAnnihilator E) = n + m)
    ∧ (Module.finrank ℝ E = n + m ↔ Submodule.dualAnnihilator E = ⊥)
    ∧ (Module.finrank ℝ (LinearMap.ker (df.domRestrict E))
        + Module.finrank ℝ (Submodule.map df E) = Module.finrank ℝ E) :=
  MorpheusDTF20.distribution_codistribution_duality df E

theorem algorithm_ascent_termination_and_submersive_drop
    {n m n₁ n₂ m₁ m₂ μ r : ℕ}
    (E : ℕ → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (h0 : m ≤ Module.finrank ℝ (E 0))
    (h_strict : ∀ i, i < r → Module.finrank ℝ (E i) < Module.finrank ℝ (E (i + 1)))
    (hn : n₁ + n₂ = n)
    (hm : m₁ + m₂ = m)
    (hμ : μ ≤ m₂)
    (hn₂ : 1 ≤ n₂) :
    (r ≤ n)
    ∧ (r + 1 ≤ n + 1)
    ∧ (n₁ + (m₁ + (m₂ - μ)) + (n₂ + μ) = n + m)
    ∧ (n₁ < n) :=
  MorpheusDTF20.algorithm_ascent_termination_and_submersive_drop E h0 h_strict hn hm hμ hn₂

theorem kalman_controllability_forward_flat_iff
    {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    (algDelta A B k = kalmanSubspace A B k)
    ∧ (Module.finrank ℝ (algE A B k) = Module.finrank ℝ (kalmanSubspace A B k) + m)
    ∧ (Module.finrank ℝ (algE A B n) = n + m ↔
        Module.finrank ℝ (kalmanSubspace A B n) = n) :=
  MorpheusDTF20.kalman_controllability_forward_flat_iff A B k

theorem shift_jacobian_highest_order_rank_eq
    {n m d : ℕ}
    (dfu : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (dFu : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hinj : Function.Injective dfu) :
    (LinearMap.ker (dfu.comp dFu) = LinearMap.ker dFu)
    ∧ (Module.finrank ℝ (LinearMap.range (dfu.comp dFu))
        = Module.finrank ℝ (LinearMap.range dFu)) :=
  MorpheusDTF20.shift_jacobian_highest_order_rank_eq dfu dFu hinj

theorem state_only_flat_lift_zero_input_fderiv
    {n m nHat p : ℕ}
    (φ : (Fin nHat → ℝ) → (Fin p → ℝ))
    (π : (Fin n → ℝ) → (Fin nHat → ℝ))
    (Φx : (Fin n → ℝ) → (Fin n → ℝ))
    (x₀ : Fin n → ℝ) (u₀ : Fin m → ℝ)
    (LΦx : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (Lπ : (Fin n → ℝ) →L[ℝ] (Fin nHat → ℝ))
    (Lφ : (Fin nHat → ℝ) →L[ℝ] (Fin p → ℝ))
    (hΦx : HasFDerivAt Φx LΦx x₀)
    (hπ : HasFDerivAt π Lπ (Φx x₀))
    (hφ : HasFDerivAt φ Lφ (π (Φx x₀))) :
    let flatOut : (Fin n → ℝ) × (Fin m → ℝ) → (Fin p → ℝ) := fun z => φ (π (Φx z.1))
    HasFDerivAt flatOut
      (Lφ.comp (Lπ.comp (LΦx.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))))
      (x₀, u₀)
    ∧ ∀ v : Fin m → ℝ, fderiv ℝ flatOut (x₀, u₀) (0, v) = 0 :=
  MorpheusDTF20.state_only_flat_lift_zero_input_fderiv φ π Φx x₀ u₀ LΦx Lπ Lφ hΦx hπ hφ

theorem delay_plant_equilibrium_and_noneq_obstruction
    (x₀ u₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) :
    HasFDerivAt (Function.uncurry delayF)
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) (x₀, u₀)
    ∧ (delayF x₀ u₀ = x₀ ↔ x₀ = u₀)
    ∧ (∀ t : ℕ, y (t + 1) = delayF (y t) (y (t + 1)))
    ∧ (x₀ ≠ u₀ → delayF x₀ u₀ ≠ x₀) :=
  MorpheusDTF20.delay_plant_equilibrium_and_noneq_obstruction x₀ u₀ y

theorem decoupled_plant_rank_deficit_and_obstruction
    (x : ℕ → (Fin 2 → ℝ)) (u : ℕ → (Fin 1 → ℝ))
    (hstep : ∀ t : ℕ, x (t + 1) 0 = x t 0 ∧ x (t + 1) 1 = u t 0) :
    (Module.finrank ℝ (algE decA decB 2) = 2)
    ∧ (Module.finrank ℝ (algE decA decB 2) < 2 + 1)
    ∧ (Module.finrank ℝ (Submodule.dualAnnihilator (algE decA decB 2)) = 1)
    ∧ (∀ t : ℕ, x t 0 = x 0 0)
    ∧ (∀ a b : ℝ, a ≠ b → x 0 0 = a → ∀ t : ℕ, x t 0 ≠ b) :=
  MorpheusDTF20.decoupled_plant_rank_deficit_and_obstruction x u hstep

theorem kolar_nonlinear_triangular_fderiv_and_inversion
    (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) (y₁ y₂ : ℕ → ℝ) (t : ℕ) :
    HasFDerivAt (Function.uncurry kolarF) (kolarDF x u) (x, u)
    ∧ Function.Surjective (kolarDF x u)
    ∧ (kolarDF x u (![1, -u 1, 0], ![0, 0]) = 0)
    ∧ (kolarDF x u (![0, 0, 1], ![-2 * x 2, 0]) = 0)
    ∧ (kolarDF x u (![0, -x 0, 0], ![0, 1]) = ![0, 0, 1])
    ∧ (let xSeq : ℕ → (Fin 3 → ℝ) := fun k =>
         ![y₁ k, y₁ (k + 1) - y₁ k * y₂ (k + 1), y₂ k]
       let uSeq : ℕ → (Fin 2 → ℝ) := fun k =>
         ![y₁ (k + 2) - y₁ (k + 1) * y₂ (k + 2) - y₂ k * y₂ k, y₂ (k + 1)]
       kolarF (xSeq t) (uSeq t) = xSeq (t + 1)
       ∧ xSeq t 0 = y₁ t ∧ xSeq t 2 = y₂ t) :=
  MorpheusDTF20.kolar_nonlinear_triangular_fderiv_and_inversion x u y₁ y₂ t

end

end MorpheusDTF20Challenge
