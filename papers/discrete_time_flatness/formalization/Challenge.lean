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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Real.Sqrt

/-!
# Palomar Challenge Surface (`Challenge`) — Morpheus Paper #20 Edition 2 (14/14 Mathlib4 Control & Calculus Suite)

Pure term-mode definitions and 14 standalone universally quantified theorems over canonical
Mathlib4 `v4.36.0` linear algebra, matrix determinant/trace, Fréchet calculus, and real square-root
analysis (`Submodule.dualAnnihilator`, `Module.finrank`, `Matrix.mulVecLin`, `Matrix.det`,
`Matrix.trace`, `LinearMap`, `HasFDerivAt`, `fderiv`, `ContinuousLinearMap`, `Real.sqrt`).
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

/-- Pure term-mode redundant-input `(3, 2)` state matrix `x₀⁺ = x₁, x₁⁺ = x₂, x₂⁺ = u₀ + u₁` (`H6b`). -/
public def redA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 : ℝ) else 0)

/-- Pure term-mode redundant-input `(3, 2)` input matrix `B = [[0,0],[0,0],[1,1]]` (`r_u = 1 < m = 2`). -/
public def redB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of (fun i _ => if i = 2 then (1 : ℝ) else 0)

/-- Pure term-mode globally SFL cubic-input counterexample `x₀⁺ = x₁, x₁⁺ = x₀ + u + u³` (`H1`). -/
public def sflCubicF (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then x 1 else x 0 + u 0 + (u 0) ^ 3

/-- Pure term-mode exact global Fréchet derivative of `sflCubicF`. -/
public def sflCubicDF (_x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
    else
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))
      + (1 + 3 * (u 0) ^ 2) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)))

/-- Pure term-mode Draft II plant (4.1) refuted by `H2`. -/
public def draft2F (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then x 2 - (x 1 - u 0 + 1) * u 1
    else if i = 1 then x 0 - (x 2 - (x 1 - u 0 + 1) * u 1) * u 1
    else x 1 - u 0

/-- Pure term-mode exact global Fréchet derivative of `draft2F`. -/
public def draft2DF (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      - (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      - (x 1 - u 0 + 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else if i = 1 then
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      - (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + ((u 1) ^ 2) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      - ((u 1) ^ 2) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (2 * (x 1 - u 0 + 1) * u 1 - x 2) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      - (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))

/-- Pure term-mode parametric curved Axis 4 witness `f_λ` (`H3`, `H7`). -/
public def axis4F (lam : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then x 2 - u 1 - lam * (x 1 - u 0 + 1) * (u 1) ^ 2
    else if i = 1 then x 0 - (x 1 - u 0 + 1) * u 1
    else x 1 - u 0

/-- Pure term-mode global polynomial inverse `g_λ` of `axis4F lam`. -/
public def axis4G (lam : ℝ) (z : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then z 1 + (z 2 + 1) * u 1
    else if i = 1 then z 2 + u 0
    else z 0 + u 1 + lam * (z 2 + 1) * (u 1) ^ 2

/-- Pure term-mode exact global Fréchet derivative of `axis4F lam`. -/
public def axis4DF (lam : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      - (lam * (u 1) ^ 2) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (lam * (u 1) ^ 2) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      - (1 + 2 * lam * (x 1 - u 0 + 1) * u 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else if i = 1 then
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      - (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      - (x 1 - u 0 + 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      - (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))

/-- Pure term-mode 2D unimodular shear matrix `[[1, p*s], [0, 1]]` (`H9`). -/
public def shearMat2 (p s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then p * s else 0)

/-- Pure term-mode recursive Brunovský lift `Z1(k)` over `ℝ` for the `(L+1, 2)` family (`H8`). -/
public def brunovskyLiftReal (y1 y2 : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec (y1 0) (fun k prev => (y1 (k + 1) - y1 k * y2 (k + 1)) + prev * y2 (k + 1))

/-- Canonical vertical input distribution `E_0 = ker(π_x) = {0} × ℝ^m ⊆ ℝ^n × ℝ^m`. -/
public def verticalInputSubspace (n m : ℕ) : Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
  LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))

/-- Pointwise Algorithm 1 distribution filtration `E_k ⊆ ℝ^n × ℝ^m` generated directly by a
    differential `df : ℝ^n × ℝ^m →ₗ[ℝ] ℝ^n`: `E_0 = ker(π_x)` and `E_{k+1} = π_x⁻¹(df(E_k))`. -/
public def alg1Filtration {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ℕ → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
  Nat.rec (verticalInputSubspace n m) (fun _ prev =>
    Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) (Submodule.map df prev))

/-- Exact step-1 input pushforward rank `r_u(df) = rank(∂_u f) = finrank (im (df ∘ inr))`. -/
public noncomputable def inputPushforwardRank {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.range (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))))

/-- Linearized LTI differential `df(dx, du) = A dx + B du` over `ℝ^n × ℝ^m`. -/
public def ltiDF {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.mulVecLin A).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
    + (Matrix.mulVecLin B).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))

/-- Exact Cartan Lie derivative `(ℒ_w ω)_z(v) = (Dω_z(w(z)))(v) + ω(z)(Dw_z(v))` of a
    differential 1-form `ω : V → (V →L[ℝ] ℝ)` along a vector field `w : V → V` at `z ∈ V`. -/
public noncomputable def lieDeriv1Form {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : V → V) (ω : V → (V →L[ℝ] ℝ)) (z : V) : V →L[ℝ] ℝ :=
  (fderiv ℝ ω z (w z)) + (ω z).comp (fderiv ℝ w z)

/-- Exact Fréchet Lie bracket `[X, Y](z) = DY_z(X(z)) - DX_z(Y(z))` of vector fields on `V`. -/
public noncomputable def lieBracket {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (X Y : V → V) (z : V) : V :=
  fderiv ℝ Y z (X z) - fderiv ℝ X z (Y z)

/-- Global kernel vector field `w(x, u) = (1 + 3 u², 0; -1)` spanning `ker (sflCubicDF x u)`. -/
public def sflKerVec (z : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  (![1 + 3 * (z.2 0) ^ 2, 0], ![-1])

/-- Coordinate differential 1-form `dx_i` on `ℝ^2 × ℝ^1`. -/
public def sflDx (i : Fin 2) :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → (((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ) :=
  fun _ => (ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

/-- Coordinate differential 1-form `du` on `ℝ^2 × ℝ^1`. -/
public def sflDu :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) → (((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ) :=
  fun _ => (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))

/-- First kernel basis vector field `k_1(x, u) = (0, 1, 0; 1, 0)` of `axis4F lam`. -/
public def axis4Ker1 (_p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
  (![0, 1, 0], ![1, 0])

/-- Second kernel basis vector field `k_2(x, u) = (s, 0, 1 + 2 λ s u_2; 0, 1)` of `axis4F lam`. -/
public def axis4Ker2 (lam : ℝ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) : (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
  let s := p.1 1 - p.2 0 + 1
  (![s, 0, 1 + 2 * lam * s * p.2 1], ![0, 1])

/-- Pure term-mode exact global Fréchet derivative of the time-reversed polynomial inverse `axis4G lam`. -/
public def axis4GDF (lam : ℝ) (z : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    if i = 0 then
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      + (u 1) • ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (z 2 + 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
    else if i = 1 then
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      + (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
    else
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      + (lam * (u 1) ^ 2) • ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
      + (1 + 2 * lam * (z 2 + 1) * u 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))

/-- Pure term-mode decoupled `(6, 4)` direct-sum nonlinear plant `F_0 = f_1 ⊕ g_1` (`H4`). -/
public def directSumF0 (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (axis4F 1 x.1 u.1, axis4G 1 x.2 u.2)

/-- Pure term-mode exact global Fréchet derivative of `directSumF0 = f_1 ⊕ g_1`. -/
public def directSumDF0 (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) →L[ℝ]
      ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  ContinuousLinearMap.prod
    ((axis4DF 1 x.1 u.1).comp
      (ContinuousLinearMap.prod
        ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
        ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))))
    ((axis4GDF 1 x.2 u.2).comp
      (ContinuousLinearMap.prod
        ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
          (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))))

/-- Universal distribution-codistribution annihilator duality and restricted rank-nullity over `ℝ`. -/
theorem distribution_codistribution_duality
    {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (E : Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))) :
    (Module.finrank ℝ E + Module.finrank ℝ (Submodule.dualAnnihilator E) = n + m)
    ∧ (Module.finrank ℝ E = n + m ↔ Submodule.dualAnnihilator E = ⊥)
    ∧ (Module.finrank ℝ (LinearMap.ker (df.domRestrict E))
        + Module.finrank ℝ (Submodule.map df E) = Module.finrank ℝ E) := by
  sorry

/-- Constructive Algorithm 1 filtration stabilization `k̄ ≤ n` and submersive state-dimension descent
    for any surjective differential `df : ℝ^n × ℝ^m →ₗ[ℝ] ℝ^n` and nontrivial fiber `Δ₁ ≠ ⊥`. -/
theorem algorithm_ascent_termination_and_submersive_drop
    {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hsurj : Function.Surjective df)
    (Δ₁ : Submodule ℝ (Fin n → ℝ))
    (hΔ₁ : Δ₁ ≠ ⊥) :
    (Module.finrank ℝ (alg1Filtration df 0) = m)
    ∧ (∀ k : ℕ, alg1Filtration df k ≤ alg1Filtration df (k + 1))
    ∧ (∃ k : ℕ, k ≤ n ∧ alg1Filtration df k = alg1Filtration df (k + 1)
        ∧ ∀ j : ℕ, k ≤ j → alg1Filtration df j = alg1Filtration df k)
    ∧ (Module.finrank ℝ (LinearMap.ker df) = m
        ∧ Module.finrank ℝ (Submodule.dualAnnihilator Δ₁) < n
        ∧ Module.finrank ℝ (Submodule.dualAnnihilator Δ₁) + Module.finrank ℝ Δ₁ = n
        ∧ Module.finrank ℝ (Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) Δ₁)
            = Module.finrank ℝ Δ₁ + m
        ∧ Module.finrank ℝ (Submodule.dualAnnihilator Δ₁)
            + (m - Module.finrank ℝ (LinearMap.ker (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))))
            + (Module.finrank ℝ Δ₁
                + Module.finrank ℝ (LinearMap.ker (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))))
            = n + m) := by
  sorry

/-- Universal LTI Algorithm 1 equality `algDelta = kalmanSubspace` and forward-flatness iff Kalman controllability. -/
theorem kalman_controllability_forward_flat_iff
    {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    (algDelta A B k = kalmanSubspace A B k)
    ∧ (Module.finrank ℝ (algE A B k) = Module.finrank ℝ (kalmanSubspace A B k) + m)
    ∧ (Module.finrank ℝ (algE A B n) = n + m ↔
        Module.finrank ℝ (kalmanSubspace A B n) = n) := by
  sorry

/-- Highest-order shift Jacobian kernel and rank conservation under injective input differential `dfu`. -/
theorem shift_jacobian_highest_order_rank_eq
    {n m d : ℕ}
    (dfu : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (dFu : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hinj : Function.Injective dfu) :
    (LinearMap.ker (dfu.comp dFu) = LinearMap.ker dFu)
    ∧ (Module.finrank ℝ (LinearMap.range (dfu.comp dFu))
        = Module.finrank ℝ (LinearMap.range dFu)) := by
  sorry

/-- Chain-rule Fréchet derivative of a lifted state-only flat map and identically zero input derivative. -/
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
    ∧ ∀ v : Fin m → ℝ, fderiv ℝ flatOut (x₀, u₀) (0, v) = 0 := by
  sorry

/-- Pure 1-step delay plant global Fréchet derivative, equilibrium iff, and non-equilibrium obstruction. -/
theorem delay_plant_equilibrium_and_noneq_obstruction
    (x₀ u₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) :
    HasFDerivAt (Function.uncurry delayF)
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) (x₀, u₀)
    ∧ (delayF x₀ u₀ = x₀ ↔ x₀ = u₀)
    ∧ (∀ t : ℕ, y (t + 1) = delayF (y t) (y (t + 1)))
    ∧ (x₀ ≠ u₀ → delayF x₀ u₀ ≠ x₀) := by
  sorry

/-- Decoupled uncontrollable plant rank deficit `finrank (algE 2) = 2 < 3`, dual obstruction, and state invariance. -/
theorem decoupled_plant_rank_deficit_and_obstruction
    (x : ℕ → (Fin 2 → ℝ)) (u : ℕ → (Fin 1 → ℝ))
    (hstep : ∀ t : ℕ, x (t + 1) 0 = x t 0 ∧ x (t + 1) 1 = u t 0) :
    (Module.finrank ℝ (algE decA decB 2) = 2)
    ∧ (Module.finrank ℝ (algE decA decB 2) < 2 + 1)
    ∧ (Module.finrank ℝ (Submodule.dualAnnihilator (algE decA decB 2)) = 1)
    ∧ (∀ t : ℕ, x t 0 = x 0 0)
    ∧ (∀ a b : ℝ, a ≠ b → x 0 0 = a → ∀ t : ℕ, x t 0 ≠ b) := by
  sorry

/-- Kolar `(3, 2)` nonlinear triangular plant global Fréchet derivative, surjectivity, kernel, and flat inversion. -/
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
       ∧ xSeq t 0 = y₁ t ∧ xSeq t 2 = y₂ t) := by
  sorry

/-- Constructive pushforward-ascent horizon `k ≤ n - r_u(df) + 1` (plus `r_u = 0` boundary)
    derived directly from `inputPushforwardRank df`, paired with the `(3, 2)` redundant-input refutation. -/
theorem universal_nonlinear_horizon_from_pushforward_ascent
    {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    (Module.finrank ℝ (alg1Filtration df 1) = inputPushforwardRank df + m
        ∧ inputPushforwardRank df ≤ n
        ∧ inputPushforwardRank df ≤ m
        ∧ (inputPushforwardRank df = 0 → alg1Filtration df 0 = alg1Filtration df 1)
        ∧ (1 ≤ inputPushforwardRank df →
            ∃ k : ℕ, k ≤ n - inputPushforwardRank df + 1
              ∧ alg1Filtration df k = alg1Filtration df (k + 1)
              ∧ ∀ j : ℕ, k ≤ j → alg1Filtration df j = alg1Filtration df k))
    ∧ (inputPushforwardRank (ltiDF redA redB) = 1
        ∧ Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 0) = 2
        ∧ Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 1) = 3
        ∧ Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 2) = 4
        ∧ Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 3) = 5) := by
  sorry

/-- Exact Cartan 1-form Lie derivative `ℒ_w(dx₁) = (6 u) • du` leaking outside `P₁`, exact
    intersection-first `K`-invariance `ℒ_w(dx₂) = 0`, and universal annihilator defect conservation. -/
theorem sfl_cubic_input_intersection_first_duality
    (x : Fin 2 → ℝ) (u : Fin 1 → ℝ)
    (E D : Submodule ℝ ((Fin 2 → ℝ) × (Fin 1 → ℝ)))
    (hDE : D ≤ E) :
    HasFDerivAt (Function.uncurry sflCubicF) (sflCubicDF x u) (x, u)
    ∧ (sflCubicDF x u (sflKerVec (x, u)) = 0)
    ∧ (1 ≤ 1 + 3 * (u 0) ^ 2)
    ∧ (lieDeriv1Form sflKerVec (sflDx 0) (x, u) = (6 * u 0) • sflDu (x, u))
    ∧ (u 0 ≠ 0 → lieDeriv1Form sflKerVec (sflDx 0) (x, u) (0, ![1]) ≠ 0)
    ∧ (sflDx 1 (x, u) (sflKerVec (x, u)) = 0
        ∧ lieDeriv1Form sflKerVec (sflDx 1) (x, u) = 0)
    ∧ (Module.finrank ℝ E - Module.finrank ℝ D
        = Module.finrank ℝ (Submodule.dualAnnihilator D)
          - Module.finrank ℝ (Submodule.dualAnnihilator E)) := by
  sorry

/-- Plant (4.1) dichotomy: global `HasFDerivAt` & Step-0 projectable `w_0` (disproving `D_0 = 0`),
    generic non-equilibrium forward-flatness on `{h_1 ≠ h_1^+, z^+ ≠ 0}`, exact vanishing of
    `h_1 - h_1^+` at every equilibrium, smooth equilibrium-local backward-flat inversion with
    `Y = (x_1^+, x_3^+)` near the origin (`1 + Y_2 ≠ 0`), exact invariant-family tangent relation
    `dx_2(t + 1) = dx_1(t) - u_2(t) * dx_1(t + 1)`, and universal arbitrary-horizon vanishing of
    every smooth forward-reconstruction derivative along the family. -/
theorem draft2_axis4_plant_generic_vs_equilibrium_local
    (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (h1 h1p h2 z zp : ℝ) (hzp : zp ≠ 0) (hh : h1 ≠ h1p) :
    HasFDerivAt (Function.uncurry draft2F) (draft2DF x u) (x, u)
    ∧ (let s := x 1 - u 0 + 1
       let z1 := draft2F x u 0
       draft2DF x u (0, ![s ^ 2, x 2]) = ![-s * z1, -(z1 ^ 2), -(s ^ 2)])
    ∧ (let xv : Fin 3 → ℝ := ![h1 * z, h2 + h1 ^ 2 * z, z - 1]
       let uv : Fin 2 → ℝ := ![h2 + h1 ^ 2 * z - (zp - 1), (z - 1 - h1p * zp) / zp]
       let h2p := draft2F xv uv 1 - h1p ^ 2 * zp
       h2p = (h1 - h1p) * z + h1p ∧ (h2p - h1p) / (h1 - h1p) = z)
    ∧ (∀ xe : Fin 3 → ℝ, ∀ ue : Fin 2 → ℝ,
        draft2F xe ue = xe → xe 2 + 1 ≠ 0 →
        xe 0 / (xe 2 + 1) - draft2F xe ue 0 / (draft2F xe ue 2 + 1) = 0)
    ∧ (∀ Y1 Y2 : ℕ → ℝ, (∀ k : ℕ, 1 + Y2 k ≠ 0) → ∀ t : ℕ,
        let u2 := fun k => (Y2 (k + 1) - Y1 (k + 2)) / (1 + Y2 (k + 2))
        let xSeq := fun k =>
          ![Y1 (k + 1),
            Y1 k - Y1 (k + 1) * ((Y2 k - Y1 (k + 1)) / (1 + Y2 (k + 1))),
            Y2 (k + 1)]
        let uSeq := fun k => ![xSeq k 1 - Y2 (k + 2), u2 k]
        draft2F (xSeq t) (uSeq t) = xSeq (t + 1)
        ∧ draft2F (xSeq t) (uSeq t) 0 = Y1 (t + 2)
        ∧ draft2F (xSeq t) (uSeq t) 2 = Y2 (t + 2))
    ∧ (∀ zSeq : ℕ → ℝ, (∀ k : ℕ, 1 + zSeq (k + 1) ≠ 0) →
        ∀ t : ℕ, ∀ dx : Fin 3 → ℝ, ∀ du : Fin 2 → ℝ,
          let u2t := zSeq t / (1 + zSeq (t + 1))
          draft2F ![0, 0, zSeq t] ![-zSeq (t + 1), u2t] = ![0, 0, zSeq (t + 1)]
          ∧ draft2DF ![0, 0, zSeq t] ![-zSeq (t + 1), u2t] (dx, du) 1
              = dx 0 - u2t * draft2DF ![0, 0, zSeq t] ![-zSeq (t + 1), u2t] (dx, du) 0)
    ∧ (∀ (R : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∀ (A B : (ℕ → ℝ) → Fin (R + 1) → (Fin 2 → ℝ)),
          (∀ zSeq : ℕ → ℝ, (∀ k, |zSeq k| < ε) →
            B (fun k => zSeq (k + 1)) (Fin.last R)
              = -(zSeq 0 / (1 + zSeq 1)) • A (fun k => zSeq (k + 1)) (Fin.last R)) →
          (∀ zSeq : ℕ → ℝ, (∀ k, |zSeq k| < ε) → ∀ j : Fin R,
            B (fun k => zSeq (k + 1)) j.castSucc
              = A zSeq j.succ
                  - (zSeq 0 / (1 + zSeq 1)) • A (fun k => zSeq (k + 1)) j.castSucc) →
          ∀ w : ℕ → ℝ, (∀ k, |w k| < ε) → ∀ j : Fin (R + 1), A w j = 0 ∧ B w j = 0) := by
  sorry

/-- Parametric curved Axis 4 witness `f_λ`, global inverse `g_λ`, kernel basis, quartic barrier
    bound, unrestricted global `ℓ^∞` disk positivity (`ρ ≥ 0`), smooth Citardauq branch across
    `Y_2 = -1`, 2-periodic fold witness, and positive-fiber chart-boundary crossing at `λ_c = 1/16`. -/
theorem parametric_axis4_curved_witness_and_barrier
    (lam : ℝ) (x z : Fin 3 → ℝ) (u : Fin 2 → ℝ) (ρ a1 a2 b2 : ℝ) :
    HasFDerivAt (Function.uncurry (axis4F lam)) (axis4DF lam x u) (x, u)
    ∧ (axis4G lam (axis4F lam x u) u = x ∧ axis4F lam (axis4G lam z u) u = z)
    ∧ (let s := x 1 - u 0 + 1
       axis4DF lam x u (![0, 1, 0], ![1, 0]) = 0
       ∧ axis4DF lam x u (![s, 0, 1 + 2 * lam * s * u 1], ![0, 1]) = 0
       ∧ (lam ≠ 0 → s ≠ 0 → -(4 * lam ^ 2 * s ^ 3) ≠ 0))
    ∧ ((1 / 4 : ℝ) ^ 2 / 2 + 1 / (4 * (1 + 1 / 4 : ℝ) ^ 2) < 1 / 2)
    ∧ (0 < lam → 0 ≤ ρ → 8 * lam * ρ * (ρ + 1) < 1 →
        -ρ ≤ a1 → a1 ≤ ρ → -ρ ≤ a2 → a2 ≤ ρ → -ρ ≤ b2 → b2 ≤ ρ →
        0 < 1 + 4 * lam * (a2 + 1) * (b2 - a1))
    ∧ (∀ y1 y2 y2m : ℝ,
        let Δ := 1 + 4 * lam * (y2 + 1) * (y2m - y1)
        0 ≤ Δ →
        let u2c := 2 * (y2m - y1) / (1 + Real.sqrt Δ)
        (lam * (y2 + 1) * u2c ^ 2 + u2c + y1 - y2m = 0)
        ∧ (y2 = -1 → u2c = y2m - y1)
        ∧ (lam ≠ 0 → y2 + 1 ≠ 0 → u2c = (-1 + Real.sqrt Δ) / (2 * lam * (y2 + 1))))
    ∧ (0 < lam →
        let ρf := (Real.sqrt (4 * lam ^ 2 + 2 * lam) - 2 * lam) / (4 * lam)
        1 + 4 * lam * (ρf + 1) * (-2 * ρf) = 0 ∧ (ρf < 1 ↔ (1 : ℝ) / 16 < lam)) := by
  sorry

/-- First-principles Fréchet Lie-bracket proof of `D_0(f_λ) = ⊥`, direct-sum `(6, 4)` plant
    `F_0 = f_1 ⊕ g_1` global submersivity and dual stall submodule finranks (`7 < 10`, `3 > 0`),
    and universal `ε ≠ 0` Citardauq forward-flat inversion across all `y4 ∈ ℝ`. -/
theorem strictly_two_sided_64_and_eps_bifurcation
    (lam : ℝ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ))
    (hlam : lam ≠ 0) (hs : p.1 1 - p.2 0 + 1 ≠ 0)
    (x6 : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (u4 : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (eps y1 y2 y3 y4 y1p y2p y3p y4p x4p x5p : ℝ)
    (heps : eps ≠ 0) (hy3p : y3p + 1 ≠ 0)
    (hdisc : 0 ≤ 1 + 4 * (y4 + 1) * (y4p - (y1p - y3 + ((y1 - y2p) / (y3p + 1))
      + (y3p + 1) * ((y1 - y2p) / (y3p + 1)) ^ 2) / eps)) :
    (lieBracket (fun _ => (0, ![1, 0])) (axis4Ker2 lam) p
        ∉ verticalInputSubspace 3 2 ⊔ LinearMap.ker (axis4DF lam p.1 p.2).toLinearMap)
    ∧ (∀ v : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) → ((Fin 3 → ℝ) × (Fin 2 → ℝ)),
        (v p).1 = 0 →
        fderiv ℝ v p (axis4Ker2 lam p) ∈ Submodule.span ℝ {v p} →
        lieBracket v (axis4Ker2 lam) p
          ∈ Submodule.span ℝ {v p} ⊔ LinearMap.ker (axis4DF lam p.1 p.2).toLinearMap →
        v p = 0)
    ∧ (HasFDerivAt (Function.uncurry directSumF0) (directSumDF0 x6 u4) (x6, u4)
        ∧ Function.Surjective (directSumDF0 x6 u4))
    ∧ (Module.finrank ℝ ((verticalInputSubspace 3 2).prod
          (⊤ : Submodule ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ)))) = 7
        ∧ Module.finrank ℝ ((verticalInputSubspace 3 2).prod
            (⊤ : Submodule ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ))))
            < Module.finrank ℝ (((Fin 3 → ℝ) × (Fin 2 → ℝ)) × ((Fin 3 → ℝ) × (Fin 2 → ℝ)))
        ∧ Module.finrank ℝ ((⊥ : Submodule ℝ (Module.Dual ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ)))).prod
            (Submodule.dualAnnihilator (verticalInputSubspace 3 2))) = 3
        ∧ 0 < Module.finrank ℝ ((⊥ : Submodule ℝ (Module.Dual ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ)))).prod
            (Submodule.dualAnnihilator (verticalInputSubspace 3 2))))
    ∧ (let u1 := y2 - y3p
       let s0 := y2 - u1 + 1
       let u2 := (y1 - y2p) / (y3p + 1)
       let x4 := (y1p - y3 + u2 + (y3p + 1) * u2 ^ 2) / eps
       let disc := 1 + 4 * (y4 + 1) * (y4p - x4)
       let u4c := 2 * (y4p - x4) / (1 + Real.sqrt disc)
       let x5 := x4p - (y4 + 1) * u4c
       let u3 := x5p - y4
       (y3 - u2 - s0 * u2 ^ 2 + eps * x4 = y1p)
       ∧ (y1 - s0 * u2 = y2p)
       ∧ (y2 - u1 = y3p)
       ∧ (x5 + (y4 + 1) * u4c = x4p)
       ∧ (y4 + u3 = x5p)
       ∧ (x4 + u4c + (y4 + 1) * u4c ^ 2 = y4p)) := by
  sorry

/-- Universal orthogonal Kalman invariance, 2D unimodular shear det/trace, and `(L+1, 2)` Brunovský lift. -/
theorem parallel_chain_prolongation_and_orthogonal_invariance
    {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q * Q.transpose = 1) (j : ℕ) (p s : ℝ) (y1 y2 : ℕ → ℝ) :
    ((Q.transpose * A * Q) ^ j * (Q.transpose * B) = Q.transpose * (A ^ j * B))
    ∧ (kalmanSubspace (Q.transpose * A * Q) (Q.transpose * B) j
        = Submodule.map (Matrix.mulVecLin Q.transpose) (kalmanSubspace A B j))
    ∧ (Module.finrank ℝ (kalmanSubspace (Q.transpose * A * Q) (Q.transpose * B) j)
        = Module.finrank ℝ (kalmanSubspace A B j))
    ∧ (Matrix.det (shearMat2 p s) = 1)
    ∧ (Matrix.trace ((shearMat2 p s).transpose * shearMat2 p s) = 2 + (p * s) ^ 2)
    ∧ (∀ k : ℕ, brunovskyLiftReal y1 y2 k = y1 k) := by
  sorry

end

end MorpheusDTF20Challenge
