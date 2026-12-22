-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusDTF20.GeometricAndKalman
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Fréchet-Derivative Pullback Invariance and Nonlinear Sharpness Witnesses

Universal Mathlib4 `v4.36.0` Fréchet-derivative (`HasFDerivAt`, `fderiv`) and
exact sharpness theorems over `ℝ` backing Morpheus Paper #20 (Theorems 5–8):
  - State-only flat output pullback zero input Fréchet derivative;
  - Pure 1-step delay plant equilibrium & non-equilibrium obstruction;
  - Decoupled uncontrollable mode `dim E_2 = 2 < 3` & invariant-mode obstruction;
  - Kolar-Schöberl-Diwold 3-state 2-input nonlinear triangular system: exact global
    Fréchet derivative, global surjectivity (submersivity), kernel & `k = 1` projectable
    recovery, and exact zero-residual state-only flat output inversion.
-/

namespace MorpheusDTF20

@[expose] public section

/-- Pure term-mode 1-step delay plant `x^+ = u` on `ℝ^1 × ℝ^1`. -/
public def delayF (_x u : Fin 1 → ℝ) : Fin 1 → ℝ := u

/-- Pure term-mode decoupled uncontrollable plant matrices `x₁^+ = x₁, x₂^+ = u`. -/
public def decA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => if i = 0 ∧ j = 0 then (1 : ℝ) else 0)

/-- Pure term-mode decoupled uncontrollable plant input matrix `B = [0; 1]`. -/
public def decB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of (fun i _ => if i = 1 then (1 : ℝ) else 0)

/-- Pure term-mode Kolar-Schöberl-Diwold 3-state 2-input nonlinear triangular plant:
    `x₀^+ = x₁ + x₀ * u₁`, `x₁^+ = u₀ + x₂²`, `x₂^+ = u₁`. -/
public def kolarF (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    if i = 0 then x 1 + x 0 * u 1
    else if i = 1 then u 0 + x 2 * x 2
    else u 1

/-- Pure term-mode exact global Fréchet derivative `df(x, u)` of `kolarF` at `(x, u) ∈ ℝ^3 × ℝ^2`. -/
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

/-- Theorem 5 (State-Only Flat Output Lift Has Identically Zero Input Fréchet Derivative):
    For any differentiable composition `flatOut(x, u) = φ(π(Φx(x)))` over finite-dimensional
    Euclidean spaces, its Fréchet derivative at `(x₀, u₀)` factors through `fst` and vanishes
    identically along every input direction `(0, v) ∈ {0} × ℝ^m`. -/
public theorem state_only_flat_lift_zero_input_fderiv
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
  dsimp only
  have h1 : HasFDerivAt (fun z : (Fin n → ℝ) × (Fin m → ℝ) => Φx z.1)
      (LΦx.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))) (x₀, u₀) :=
    hΦx.comp (x₀, u₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin n → ℝ) (F := Fin m → ℝ))
  have h2 : HasFDerivAt (fun z : (Fin n → ℝ) × (Fin m → ℝ) => π (Φx z.1))
      (Lπ.comp (LΦx.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))) (x₀, u₀) :=
    hπ.comp (x₀, u₀) h1
  have h3 : HasFDerivAt (fun z : (Fin n → ℝ) × (Fin m → ℝ) => φ (π (Φx z.1)))
      (Lφ.comp (Lπ.comp (LΦx.comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))))
      (x₀, u₀) :=
    hφ.comp (x₀, u₀) h2
  refine ⟨h3, ?_⟩
  intro v
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_zero]

/-- Theorem 6 (Axis 1 Sharpness — Pure 1-Step Delay Plant Over `ℝ`):
    For `x^+ = delayF x u = u`:
    (1) `HasFDerivAt (Function.uncurry delayF) snd (x₀, u₀)` globally on `ℝ^1 × ℝ^1`;
    (2) `(x₀, u₀)` is an equilibrium iff `x₀ = u₀`;
    (3) every trajectory `y : ℕ → (Fin 1 → ℝ)` solves `y(t+1) = delayF (y t) (y (t+1))`;
    (4) non-equilibrium pairs `x₀ ≠ u₀` satisfy `delayF x₀ u₀ ≠ x₀`. -/
public theorem delay_plant_equilibrium_and_noneq_obstruction
    (x₀ u₀ : Fin 1 → ℝ) (y : ℕ → (Fin 1 → ℝ)) :
    HasFDerivAt (Function.uncurry delayF)
      (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) (x₀, u₀)
    ∧ (delayF x₀ u₀ = x₀ ↔ x₀ = u₀)
    ∧ (∀ t : ℕ, y (t + 1) = delayF (y t) (y (t + 1)))
    ∧ (x₀ ≠ u₀ → delayF x₀ u₀ ≠ x₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hasFDerivAt_snd (𝕜 := ℝ) (E := Fin 1 → ℝ) (F := Fin 1 → ℝ)
  · exact ⟨Eq.symm, Eq.symm⟩
  · intro t; rfl
  · intro hne heq; exact hne heq.symm

private theorem decA_mul_decB : decA * decB = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [decA, decB, Matrix.mul_apply]

private theorem dec_kalman2_eq :
    kalmanSubspace decA decB 2 = LinearMap.range (Matrix.mulVecLin decB) := by
  unfold kalmanSubspace
  apply le_antisymm
  · refine iSup_le fun j => ?_
    fin_cases j
    · simp only [pow_zero, Matrix.one_mul, le_refl]
    · simp only [pow_one, decA_mul_decB, map_zero, LinearMap.range_zero, bot_le]
  · refine le_iSup_of_le (0 : Fin 2) ?_
    simp only [Fin.val_zero, pow_zero, Matrix.one_mul, le_refl]

private theorem decB_range_finrank :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin decB)) = 1 := by
  have hinj : Function.Injective (Matrix.mulVecLin decB) := by
    intro u v huv
    ext j
    fin_cases j
    have h1 := congr_fun huv (1 : Fin 2)
    simp [decB, Matrix.mulVec, dotProduct] at h1
    exact h1
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Theorem 7 (Axis 2 Sharpness — Decoupled Uncontrollable Mode Rank Deficit & Obstruction):
    For `x₁^+ = x₁, x₂^+ = u` (`decA`, `decB`, `n = 2, m = 1`):
    (1) Algorithm 1 saturates strictly below `n + m = 3`: `finrank (algE decA decB 2) = 2 < 3`;
    (2) its dual annihilator codistribution retains a nontrivial 1-dimensional obstruction
        `finrank (Submodule.dualAnnihilator (algE decA decB 2)) = 1`;
    (3) every solution trajectory obeys `x t 0 = x 0 0`, ruling out flat transitions `a → b`
        for any `a ≠ b : ℝ`. -/
public theorem decoupled_plant_rank_deficit_and_obstruction
    (x : ℕ → (Fin 2 → ℝ)) (u : ℕ → (Fin 1 → ℝ))
    (hstep : ∀ t : ℕ, x (t + 1) 0 = x t 0 ∧ x (t + 1) 1 = u t 0) :
    (Module.finrank ℝ (algE decA decB 2) = 2)
    ∧ (Module.finrank ℝ (algE decA decB 2) < 2 + 1)
    ∧ (Module.finrank ℝ (Submodule.dualAnnihilator (algE decA decB 2)) = 1)
    ∧ (∀ t : ℕ, x t 0 = x 0 0)
    ∧ (∀ a b : ℝ, a ≠ b → x 0 0 = a → ∀ t : ℕ, x t 0 ≠ b) := by
  have hkal := (kalman_controllability_forward_flat_iff decA decB 2).2.1
  rw [dec_kalman2_eq, decB_range_finrank] at hkal
  have hdual := (distribution_codistribution_duality
    (LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)) (algE decA decB 2)).1
  have hinv : ∀ t : ℕ, x t 0 = x 0 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => rw [(hstep k).1, ih]
  refine ⟨hkal, by omega, by omega, hinv, ?_⟩
  intro a b hab h0 t ht
  rw [hinv t, h0] at ht
  exact hab ht

private theorem kolarF_hasFDerivAt (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (Function.uncurry kolarF) (kolarDF x u) (x, u) := by
  unfold kolarDF
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · -- Component 0: x 1 + x 0 * u 1
    simp only [Fin.zero_eta, ↓reduceIte, Function.uncurry, kolarF]
    have hx0 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.1 0)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
    have hx1 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.1 1)
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
    have hu1 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.2 1)
        ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
    have hsum := hx1.add (hx0.mul hu1)
    convert hsum using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp
    ring
  · -- Component 1: u 0 + x 2 * x 2
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Function.uncurry, kolarF]
    have hu0 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.2 0)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
    have hx2 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.1 2)
        ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
    have hsum := hu0.add (hx2.mul hx2)
    convert hsum using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp
    ring
  · -- Component 2: u 1
    have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [Fin.reduceFinMk, h20, h21, ↓reduceIte, Function.uncurry, kolarF]
    exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt

/-- Theorem 8 (Kolar-Schöberl-Diwold Nonlinear 3-State 2-Input Triangular System over `ℝ`):
    For `kolarF(x, u) = (x₁ + x₀ u₁, u₀ + x₂², u₁)` at EVERY `(x, u) ∈ ℝ^3 × ℝ^2`:
    (1) exact global Fréchet derivative `HasFDerivAt (Function.uncurry kolarF) (kolarDF x u) (x, u)`;
    (2) global submersivity: `Function.Surjective (kolarDF x u)` (full rank `3` everywhere);
    (3) exact 2D kernel basis `k₁ = (1, -u₁, 0; 0, 0)` and `k₂ = (0, 0, 1; -2x₂, 0)` in `ker df`,
        and exact `k = 1` projectable vector `∂_{u₂} - x₀ ∂_{x₂}` mapping to constant `e₂`;
    (4) exact zero-residual state-only forward-flat inversion from `y = (x₀, x₂)` for every real
        trajectory `y₁, y₂ : ℕ → ℝ`. -/
public theorem kolar_nonlinear_triangular_fderiv_and_inversion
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
  refine ⟨kolarF_hasFDerivAt x u, ?_, ?_, ?_, ?_, ?_⟩
  · -- Global surjectivity via explicit right inverse
    intro v
    refine ⟨(![0, v 0 - x 0 * v 2, 0], ![v 1, v 2]), ?_⟩
    ext i
    fin_cases i <;> simp [kolarDF, Matrix.cons_val_zero, Matrix.cons_val_one]
  · -- k1 in ker(df)
    ext i
    fin_cases i <;> simp [kolarDF, Matrix.cons_val_zero, Matrix.cons_val_one]
  · -- k2 in ker(df)
    ext i
    fin_cases i <;> simp [kolarDF, Matrix.cons_val_zero, Matrix.cons_val_one]
  · -- Projectable k=1 recovery vector maps to constant e_2
    ext i
    fin_cases i <;> simp [kolarDF, Matrix.cons_val_zero, Matrix.cons_val_one]
  · -- Exact zero-residual state-only flat output inversion
    dsimp only
    refine ⟨?_, rfl, rfl⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, kolarF, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · have h10 : ((1 : Fin 3) = 0) = False := by decide
      simp only [Fin.mk_one, h10, kolarF, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h2 : t + 1 + 1 = t + 2 := Nat.add_assoc t 1 1
      rw [h2]
      ring
    · have h20 : ((2 : Fin 3) = 0) = False := by decide
      have h21 : ((2 : Fin 3) = 1) = False := by decide
      simp only [Fin.reduceFinMk, h20, h21, kolarF, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

end

end MorpheusDTF20
