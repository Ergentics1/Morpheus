-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusDTF20.CalculusAndWitnesses
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Edition 2 Frontiers: Universal Nonlinear Horizon, Intersection-First Duality, Refutations,
# Parametric Curved Axis 4 Barrier & Phase Transition, Singular Perturbation, and Shear Invariance

Universal Mathlib4 `v4.36.0` linear-algebraic, Fréchet-calculus, matrix-determinant, and real
square-root theorems over `ℝ` backing Morpheus Paper #20 Edition 2 (`Theorems 9–14`, hypotheses
`H1–H10` and errata closures `ERR-D1–ERR-D4`).
-/

namespace MorpheusDTF20

@[expose] public section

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

private theorem redB_range_eq :
    LinearMap.range (Matrix.mulVecLin redB) = Submodule.span ℝ {![0, 0, (1 : ℝ)]} := by
  apply le_antisymm
  · rintro y ⟨u, rfl⟩
    have hy : Matrix.mulVecLin redB u = (u 0 + u 1) • ![0, 0, (1 : ℝ)] := by
      ext i
      fin_cases i <;> simp [redB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨![1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [redB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem red_algDelta_vals :
    algDelta redA redB 0 = ⊥
    ∧ algDelta redA redB 1 = Submodule.span ℝ {![0, 0, (1 : ℝ)]}
    ∧ algDelta redA redB 2 = Submodule.span ℝ {![0, (1 : ℝ), 0], ![0, 0, (1 : ℝ)]}
    ∧ algDelta redA redB 3 = ⊤ := by
  have h0 : algDelta redA redB 0 = ⊥ := rfl
  have h1 : algDelta redA redB 1 = Submodule.span ℝ {![0, 0, (1 : ℝ)]} := by
    change Submodule.map (Matrix.mulVecLin redA) ⊥ ⊔ LinearMap.range (Matrix.mulVecLin redB) = _
    rw [Submodule.map_bot, bot_sup_eq, redB_range_eq]
  have hA2 : Matrix.mulVecLin redA ![0, 0, (1 : ℝ)] = ![0, (1 : ℝ), 0] := by
    ext i; fin_cases i <;> simp [redA, Matrix.mulVec, dotProduct]
  have hA1 : Matrix.mulVecLin redA ![0, (1 : ℝ), 0] = ![(1 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> simp [redA, Matrix.mulVec, dotProduct]
  have h2 : algDelta redA redB 2 = Submodule.span ℝ {![0, (1 : ℝ), 0], ![0, 0, (1 : ℝ)]} := by
    change Submodule.map (Matrix.mulVecLin redA) (algDelta redA redB 1)
      ⊔ LinearMap.range (Matrix.mulVecLin redB) = _
    rw [h1, redB_range_eq, Submodule.map_span, Set.image_singleton, hA2, ← Submodule.span_union,
      Set.singleton_union]
  have h3 : algDelta redA redB 3 = ⊤ := by
    change Submodule.map (Matrix.mulVecLin redA) (algDelta redA redB 2)
      ⊔ LinearMap.range (Matrix.mulVecLin redB) = ⊤
    rw [h2, redB_range_eq, Submodule.map_span, Set.image_pair, hA1, hA2, eq_top_iff]
    intro v _
    have hv : v = v 0 • ![(1 : ℝ), 0, 0] + v 1 • ![0, (1 : ℝ), 0] + v 2 • ![0, 0, (1 : ℝ)] := by
      ext i; fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact ⟨h0, h1, h2, h3⟩

private theorem red_finranks :
    Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin redB)) = 1
    ∧ Module.finrank ℝ (algDelta redA redB 1) = 1
    ∧ Module.finrank ℝ (algDelta redA redB 2) = 2
    ∧ Module.finrank ℝ (algDelta redA redB 3) = 3 := by
  rcases red_algDelta_vals with ⟨_, h1, h2, h3⟩
  have hne2 : (![0, 0, (1 : ℝ)] : Fin 3 → ℝ) ≠ 0 := by
    intro h; have := congr_fun h 2; norm_num at this
  have hfr1 : Module.finrank ℝ (Submodule.span ℝ {![0, 0, (1 : ℝ)]}) = 1 :=
    finrank_span_singleton hne2
  have hfr2 : Module.finrank ℝ (Submodule.span ℝ {![0, (1 : ℝ), 0], ![0, 0, (1 : ℝ)]}) = 2 := by
    let v0 : Fin 3 → ℝ := ![0, (1 : ℝ), 0]
    let v1 : Fin 3 → ℝ := ![0, 0, (1 : ℝ)]
    have hli : LinearIndependent ℝ ![v0, v1] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      · have h := congr_fun hg 1
        simp [v0, v1, Fin.sum_univ_two] at h
        exact h
      · have h := congr_fun hg 2
        simp [v0, v1, Fin.sum_univ_two] at h
        exact h
    have hspan : Submodule.span ℝ (Set.range ![v0, v1])
        = Submodule.span ℝ {v0, v1} := by
      congr 1; ext x; simp [or_comm]
    change Module.finrank ℝ (Submodule.span ℝ {v0, v1}) = 2
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hfr3 : Module.finrank ℝ (algDelta redA redB 3) = 3 := by
    rw [h3, finrank_top, Module.finrank_fin_fun]
  exact ⟨by rw [redB_range_eq]; exact hfr1, by rw [h1]; exact hfr1, by rw [h2]; exact hfr2, hfr3⟩

private theorem map_df_vertical_eq_range_inr {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    Submodule.map df (verticalInputSubspace n m)
      = LinearMap.range (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))) := by
  ext y
  simp only [Submodule.mem_map, verticalInputSubspace, LinearMap.mem_ker, LinearMap.fst_apply,
    LinearMap.mem_range, LinearMap.comp_apply, LinearMap.inr_apply]
  constructor
  · rintro ⟨⟨x, u⟩, hx, rfl⟩
    subst hx
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨(0, u), rfl, rfl⟩

/-- Theorem 9 (Hypotheses `H6a` & `H6b` — Constructive Pushforward-Ascent Horizon from
    `inputPushforwardRank df` and Explicit Redundant-Input Refutation over `ℝ`):
    For ANY linear/Fréchet differential `df : ℝ^n × ℝ^m →ₗ[ℝ] ℝ^n` (with ZERO assumed
    dimension or strict-ascent hypotheses):
    (1) `finrank (alg1Filtration df 1) = inputPushforwardRank df + m` (exact equality),
        `inputPushforwardRank df ≤ n`, and `inputPushforwardRank df ≤ m`;
    (2) boundary `r_u = 0` stabilizes immediately at `k = 0` (`E 0 = E 1`), while any
        `1 ≤ r_u` constructively stabilizes at some `k ≤ n - r_u + 1` (`∀ j ≥ k, E j = E k`);
    (3) on `(redA, redB)` (`n = 3, m = 2`), `inputPushforwardRank (ltiDF redA redB) = 1 < 2`
        and `alg1Filtration (ltiDF redA redB)` ascends strictly `2 → 3 → 4 → 5`, refuting
        `r ≤ n - m + 1 = 2` while attaining `r = 3 = n - r_u + 1` sharply. -/
public theorem universal_nonlinear_horizon_from_pushforward_ascent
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
  have hE1_eq : alg1Filtration df 1
      = Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
          (LinearMap.range (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))) := by
    change Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
        (Submodule.map df (verticalInputSubspace n m)) = _
    rw [map_df_vertical_eq_range_inr]
  have hfr1 : Module.finrank ℝ (alg1Filtration df 1) = inputPushforwardRank df + m := by
    rw [hE1_eq, finrank_comap_fst_eq]
    rfl
  have hru_n : inputPushforwardRank df ≤ n := by
    unfold inputPushforwardRank
    calc
      Module.finrank ℝ (LinearMap.range (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))))
          ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun ℝ
  have hru_m : inputPushforwardRank df ≤ m := by
    unfold inputPushforwardRank
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))
    rw [Module.finrank_fin_fun] at hrn
    omega
  have hzero : inputPushforwardRank df = 0 → alg1Filtration df 0 = alg1Filtration df 1 := by
    intro h0
    have hbot : LinearMap.range (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))) = ⊥ :=
      (Submodule.finrank_eq_zero).mp h0
    rw [hE1_eq, hbot]
    exact verticalInputSubspace_eq_comap_bot n m
  have hpos : 1 ≤ inputPushforwardRank df →
      ∃ k : ℕ, k ≤ n - inputPushforwardRank df + 1
        ∧ alg1Filtration df k = alg1Filtration df (k + 1)
        ∧ ∀ j : ℕ, k ≤ j → alg1Filtration df j = alg1Filtration df k := by
    intro hru1
    have hstab : ∃ k : ℕ, k ≤ n - inputPushforwardRank df + 1
        ∧ alg1Filtration df k = alg1Filtration df (k + 1) := by
      by_contra hnone
      push Not at hnone
      have hlt : ∀ i, 1 ≤ i → i < 1 + (n - inputPushforwardRank df + 1) →
          Module.finrank ℝ (alg1Filtration df i) < Module.finrank ℝ (alg1Filtration df (i + 1)) := by
        intro i _ hi
        have hne : alg1Filtration df i ≠ alg1Filtration df (i + 1) := hnone i (by omega)
        exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (alg1Filtration_mono_step df i) hne)
      have hlb := strict_ascent_from_base (alg1Filtration df) 1 (n - inputPushforwardRank df + 1) hlt
      have htop : Module.finrank ℝ (alg1Filtration df (1 + (n - inputPushforwardRank df + 1))) ≤ n + m := by
        calc
          Module.finrank ℝ (alg1Filtration df (1 + (n - inputPushforwardRank df + 1)))
              ≤ Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := Submodule.finrank_le _
          _ = n + m := by rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    rcases hstab with ⟨k, hk, hkeq⟩
    exact ⟨k, hk, hkeq, alg1Filtration_stable_from df hkeq⟩
  rcases red_finranks with ⟨hrB, hd1, hd2, hd3⟩
  have hred_ru : inputPushforwardRank (ltiDF redA redB) = 1 := by
    unfold inputPushforwardRank
    have hcomp : (ltiDF redA redB).comp (LinearMap.inr ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
        = Matrix.mulVecLin redB := by
      ext u i
      simp [ltiDF]
    rw [hcomp]
    exact hrB
  have he0 := (kalman_controllability_forward_flat_iff redA redB 0)
  have he1 := (kalman_controllability_forward_flat_iff redA redB 1)
  have he2 := (kalman_controllability_forward_flat_iff redA redB 2)
  have he3 := (kalman_controllability_forward_flat_iff redA redB 3)
  have hE0 : Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 0) = 2 := by
    rw [alg1Filtration_ltiDF_eq_algE, he0.2.1, ← he0.1, red_algDelta_vals.1, finrank_bot]
  have hE1 : Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 1) = 3 := by
    rw [alg1Filtration_ltiDF_eq_algE, he1.2.1, ← he1.1, hd1]
  have hE2 : Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 2) = 4 := by
    rw [alg1Filtration_ltiDF_eq_algE, he2.2.1, ← he2.1, hd2]
  have hE3 : Module.finrank ℝ (alg1Filtration (ltiDF redA redB) 3) = 5 := by
    rw [alg1Filtration_ltiDF_eq_algE, he3.2.1, ← he3.1, hd3]
  exact ⟨⟨hfr1, hru_n, hru_m, hzero, hpos⟩, ⟨hred_ru, hE0, hE1, hE2, hE3⟩⟩

private theorem sflCubicF_hasFDerivAt (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    HasFDerivAt (Function.uncurry sflCubicF) (sflCubicDF x u) (x, u) := by
  unfold sflCubicDF
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Function.uncurry, sflCubicF]
    exact ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
  · have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Function.uncurry, sflCubicF]
    have hx0 : HasFDerivAt (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) => z.1 0)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
    have hu0 : HasFDerivAt (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) => z.2 0)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
    have hsum := (hx0.add hu0).add (hu0.pow 3)
    convert hsum using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp
    ring

private def sflKerVecDF (u : Fin 1 → ℝ) :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i =>
      if i = 0 then
        (6 * u 0) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)))
      else 0)
    0

private theorem sflKerVec_hasFDerivAt (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    HasFDerivAt sflKerVec (sflKerVecDF u) (x, u) := by
  unfold sflKerVec sflKerVecDF
  refine HasFDerivAt.prodMk ?_ (hasFDerivAt_const (![-1] : Fin 1 → ℝ) (x, u))
  rw [hasFDerivAt_pi]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero]
    have hu0 : HasFDerivAt (fun z : (Fin 2 → ℝ) × (Fin 1 → ℝ) => z.2 0)
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))) (x, u) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 1 → ℝ))).hasFDerivAt
    have h1 := (hasFDerivAt_const (1 : ℝ) (x, u)).add ((hu0.pow 2).const_mul (3 : ℝ))
    convert h1 using 1
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp
    ring
  · have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Matrix.cons_val_one]
    exact hasFDerivAt_const (0 : ℝ) (x, u)

/-- Theorem 10 (Hypothesis `H1` — Exact Cartan 1-Form Lie Derivative `ℒ_w(dx₁) = 6u du`,
    Intersection-First Invariance `ℒ_w(dx₂) = 0`, & `Submodule.dualAnnihilator` Conservation):
    On `x₀⁺ = x₁, x₁⁺ = x₀ + u + u³`:
    (1) exact global Fréchet derivative `HasFDerivAt (Function.uncurry sflCubicF) (sflCubicDF x u) (x, u)`;
    (2) exact kernel vector field `sflKerVec (x, u) ∈ ker (sflCubicDF x u)` with `1 ≤ 1 + 3 u²`;
    (3) exact differential 1-form Cartan Lie derivative `lieDeriv1Form sflKerVec (sflDx 0) (x, u) = (6 * u 0) • sflDu (x, u)`
        (leaking strictly outside `P₁ = span{dx₁, dx₂}` along `(0, ![1])` whenever `u ≠ 0`);
    (4) exact intersection-first `K`-invariance: `dx₂ ∈ K⊥` and `lieDeriv1Form sflKerVec (sflDx 1) (x, u) = 0`;
    (5) universal `Submodule.dualAnnihilator` defect conservation `finrank E - finrank D = finrank D⊥ - finrank E⊥`. -/
public theorem sfl_cubic_input_intersection_first_duality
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
  have hker_deriv : fderiv ℝ sflKerVec (x, u) = sflKerVecDF u :=
    (sflKerVec_hasFDerivAt x u).fderiv
  have hlie0 : lieDeriv1Form sflKerVec (sflDx 0) (x, u) = (6 * u 0) • sflDu (x, u) := by
    unfold lieDeriv1Form sflDx sflDu
    rw [fderiv_const_apply, zero_apply, zero_add, hker_deriv]
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    simp [sflKerVecDF]
  have hlie1 : lieDeriv1Form sflKerVec (sflDx 1) (x, u) = 0 := by
    unfold lieDeriv1Form sflDx
    rw [fderiv_const_apply, zero_apply, zero_add, hker_deriv]
    apply ContinuousLinearMap.ext
    rintro ⟨dx, du⟩
    have h10 : ((1 : Fin 2) = 0) = False := by decide
    simp [sflKerVecDF, h10]
  refine ⟨sflCubicF_hasFDerivAt x u, ?_, ?_, hlie0, ?_, ⟨?_, hlie1⟩, ?_⟩
  · ext i
    fin_cases i <;> simp [sflCubicDF, sflKerVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  · nlinarith [sq_nonneg (u 0)]
  · intro hu h0
    rw [hlie0] at h0
    simp [sflDu] at h0
    exact hu h0
  · simp [sflDx, sflKerVec]
  · have hE := (distribution_codistribution_duality
      (LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)) E).1
    have hD := (distribution_codistribution_duality
      (LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 1 → ℝ)) D).1
    have hle : Module.finrank ℝ D ≤ Module.finrank ℝ E := Submodule.finrank_mono hDE
    omega

private theorem draft2F_hasFDerivAt (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (Function.uncurry draft2F) (draft2DF x u) (x, u) := by
  unfold draft2DF
  rw [hasFDerivAt_pi]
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
  have hx2 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.1 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu0 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu1 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.2 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hs := (hx1.sub hu0).add (hasFDerivAt_const (1 : ℝ) (x, u))
  have hf0 := hx2.sub (hs.mul hu1)
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Function.uncurry, draft2F]
    convert hf0 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, du⟩; simp; ring
  · have h10 : ((1 : Fin 3) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Function.uncurry, draft2F]
    have hf1 := hx0.sub (hf0.mul hu1)
    convert hf1 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, du⟩; simp; ring
  · have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [Fin.reduceFinMk, h20, h21, ↓reduceIte, Function.uncurry, draft2F]
    have hf2 := hx1.sub hu0
    convert hf2 using 1

/-- Theorem 11 (Hypothesis `H2` — Global Fréchet Refutation & Explicit Forward-Flat Rational
    Inversion of Draft II Plant (4.1) over `ℝ`):
    On `draft2F`:
    (1) exact global Fréchet derivative `HasFDerivAt (Function.uncurry draft2F) (draft2DF x u) (x, u)`;
    (2) the vertical field `w_0 = (0; s², x₂)` pushes forward to `(-s x₀⁺, -(x₀⁺)², -s²)`,
        depending solely on `x⁺` (refuting `D_0 = {0}`);
    (3) on `{zp ≠ 0, h1 ≠ h1p}`, the shifted state-only output satisfies `h2p = (h1 - h1p)*z + h1p`
        and recovers `z = (h2p - h1p) / (h1 - h1p)` purely in forward shifts. -/
public theorem refute_draft2_axis4_plant_forward_flat
    (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (h1 h1p h2 z zp : ℝ) (hzp : zp ≠ 0) (hh : h1 ≠ h1p) :
    HasFDerivAt (Function.uncurry draft2F) (draft2DF x u) (x, u)
    ∧ (let s := x 1 - u 0 + 1
       let z1 := draft2F x u 0
       draft2DF x u (0, ![s ^ 2, x 2]) = ![-s * z1, -(z1 ^ 2), -(s ^ 2)])
    ∧ (let xv : Fin 3 → ℝ := ![h1 * z, h2 + h1 ^ 2 * z, z - 1]
       let uv : Fin 2 → ℝ := ![h2 + h1 ^ 2 * z - (zp - 1), (z - 1 - h1p * zp) / zp]
       let h2p := draft2F xv uv 1 - h1p ^ 2 * zp
       h2p = (h1 - h1p) * z + h1p ∧ (h2p - h1p) / (h1 - h1p) = z) := by
  refine ⟨draft2F_hasFDerivAt x u, ?_, ?_⟩
  · dsimp only
    ext i
    fin_cases i <;> simp [draft2DF, draft2F, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  · dsimp only
    have h10 : ((1 : Fin 3) = 0) = False := by decide
    have hstep : draft2F ![h1 * z, h2 + h1 ^ 2 * z, z - 1]
        ![h2 + h1 ^ 2 * z - (zp - 1), (z - 1 - h1p * zp) / zp] 1 - h1p ^ 2 * zp
        = (h1 - h1p) * z + h1p := by
      simp only [draft2F, h10, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hzp]
      ring
    refine ⟨hstep, ?_⟩
    rw [hstep]
    have hdiff : h1 - h1p ≠ 0 := sub_ne_zero.mpr hh
    field_simp [hdiff]
    ring

private theorem axis4F_hasFDerivAt (lam : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (Function.uncurry (axis4F lam)) (axis4DF lam x u) (x, u) := by
  unfold axis4DF
  rw [hasFDerivAt_pi]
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
  have hx2 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.1 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu0 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu1 : HasFDerivAt (fun z : (Fin 3 → ℝ) × (Fin 2 → ℝ) => z.2 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (x, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hs := (hx1.sub hu0).add (hasFDerivAt_const (1 : ℝ) (x, u))
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Function.uncurry, axis4F]
    have hf0 := (hx2.sub hu1).sub ((hs.const_mul lam).mul (hu1.pow 2))
    convert hf0 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, du⟩; simp; ring
  · have h10 : ((1 : Fin 3) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Function.uncurry, axis4F]
    have hf1 := hx0.sub (hs.mul hu1)
    convert hf1 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, du⟩; simp; ring
  · have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [Fin.reduceFinMk, h20, h21, ↓reduceIte, Function.uncurry, axis4F]
    exact hx1.sub hu0

/-- Theorem 12 (Hypotheses `H3` & `H7` repaired — Parametric Curved Axis 4 Witness `f_λ`,
    Global Inverse, Kernel Basis, Curved Barrier Bound, Unrestricted Global Disk Positivity,
    Citardauq Smooth Branch Across `Y_2 = -1`, & Positive-Fiber Chart Crossing at `λ_c = 1/16`):
    For EVERY real `lam`, `(x, u)`, `(z, u)`, and trajectory parameters `(ρ, a1, a2, b2)`:
    (1) `HasFDerivAt (Function.uncurry (axis4F lam)) (axis4DF lam x u) (x, u)`;
    (2) global inverse `axis4G lam (axis4F lam x u) u = x ∧ axis4F lam (axis4G lam z u) u = z`;
    (3) exact 2D kernel basis `v₁, v₂ ∈ ker(axis4DF lam x u)` and nonvanishing `D_0 ≡ {0}` minor `-4 λ² s³ ≠ 0`;
    (4) quartic barrier bound `F(1/4) < 1/2`;
    (5) unrestricted global `ℓ^∞` disk positivity for ALL `ρ ≥ 0` (including `ρ ≥ 1`, dropping `ρ < 1`!):
        `8 λ ρ (ρ + 1) < 1 ∧ |a1|, |a2|, |b2| ≤ ρ → 0 < 1 + 4 λ (a2 + 1)(b2 - a1)`;
    (6) Citardauq smooth branch `u2c = 2(y2m - y1)/(1 + √Δ)` satisfies the quadratic equation for
        EVERY `y2 ∈ ℝ` (including `y2 = -1`, where `u2c = y2m - y1` smoothly with no pole!), and
        equals `(-1 + √Δ)/(2 λ (y2 + 1))` away from `y2 = -1`;
    (7) 2-periodic fold witness attains `Δ_even = 0` at `ρ_fold(λ)`, and `ρ_fold(λ) < 1 ↔ 1/16 < λ`
        marks solely the positive-fiber chart-boundary crossing (`Y_2 > -1`), not a pole. -/
public theorem parametric_axis4_curved_witness_and_barrier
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
  refine ⟨axis4F_hasFDerivAt lam x u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · ext i; fin_cases i <;> simp [axis4G, axis4F]; ring
    · ext i; fin_cases i <;> simp [axis4F, axis4G]; ring
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [axis4DF, Matrix.cons_val_zero, Matrix.cons_val_one]
    · ext i; fin_cases i <;> simp [axis4DF, Matrix.cons_val_zero, Matrix.cons_val_one]
    · intro hlam hs
      have h1 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
      have h2 : (x 1 - u 0 + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hs
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)
  · norm_num
  · intro hlam hρ0 hdisk ha1l ha1u ha2l ha2u hb2l hb2u
    have hprod : -(2 * ρ * (ρ + 1)) ≤ (a2 + 1) * (b2 - a1) := by
      by_cases hpos : 0 ≤ a2 + 1
      · have hle : a2 + 1 ≤ ρ + 1 := by linarith
        have hdiff : -(2 * ρ) ≤ b2 - a1 := by linarith
        have h1 : (a2 + 1) * (-(2 * ρ)) ≤ (a2 + 1) * (b2 - a1) :=
          mul_le_mul_of_nonneg_left hdiff hpos
        nlinarith
      · have hneg : 0 ≤ -(a2 + 1) := by linarith
        have hle : -(a2 + 1) ≤ ρ - 1 := by linarith
        have hdiff : b2 - a1 ≤ 2 * ρ := by linarith
        have h1 : -(a2 + 1) * (b2 - a1) ≤ -(a2 + 1) * (2 * ρ) :=
          mul_le_mul_of_nonneg_left hdiff hneg
        nlinarith
    nlinarith
  · intro y1 y2 y2m
    dsimp only
    intro hΔ
    set Δ : ℝ := 1 + 4 * lam * (y2 + 1) * (y2m - y1)
    set r : ℝ := Real.sqrt Δ
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hsq : r ^ 2 = 1 + 4 * lam * (y2 + 1) * (y2m - y1) := Real.sq_sqrt hΔ
    have h1r : (1 + r : ℝ) ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · field_simp [h1r]
      linear_combination -(y2m - y1) * hsq
    · intro hy2
      have hΔ1 : Δ = 1 := by simp [Δ, hy2]
      have hr1 : r = 1 := by simp [r, hΔ1]
      rw [hr1]
      ring
    · intro hlam hy2ne
      have hden : (2 * lam * (y2 + 1) : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hlam) hy2ne
      field_simp [h1r, hden]
      linear_combination -hsq
  · intro hlam
    dsimp only
    have hrad : 0 ≤ 4 * lam ^ 2 + 2 * lam := by positivity
    set r : ℝ := Real.sqrt (4 * lam ^ 2 + 2 * lam)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hsq : r ^ 2 = 4 * lam ^ 2 + 2 * lam := Real.sq_sqrt hrad
    have h4ne : (4 * lam : ℝ) ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · field_simp [h4ne]
      nlinarith [hsq]
    · have hdiv : (r - 2 * lam) / (4 * lam) < 1 ↔ r < 6 * lam := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * lam)]
        constructor <;> intro h <;> linarith
      rw [hdiv]
      constructor
      · intro hlt
        nlinarith [hr0, hsq]
      · intro h16
        nlinarith [hr0, hsq]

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

private def axis4Ker2DF (lam : ℝ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    ((Fin 3 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ((Fin 3 → ℝ) × (Fin 2 → ℝ)) :=
  let s := p.1 1 - p.2 0 + 1
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i =>
      if i = 0 then
        (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
        - (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))
      else if i = 1 then 0
      else
        (2 * lam * p.2 1) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
        - (2 * lam * p.2 1) • ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)))
        + (2 * lam * s) • ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))))
    0

private theorem axis4Ker2_hasFDerivAt (lam : ℝ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt (axis4Ker2 lam) (axis4Ker2DF lam p) p := by
  unfold axis4Ker2 axis4Ker2DF
  refine HasFDerivAt.prodMk ?_ (hasFDerivAt_const (![0, 1] : Fin 2 → ℝ) p)
  rw [hasFDerivAt_pi]
  have hx1 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu0 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu1 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.2 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hs := (hx1.sub hu0).add (hasFDerivAt_const (1 : ℝ) p)
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Matrix.cons_val_zero]
    convert hs using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, du⟩; simp
  · have h10 : ((1 : Fin 3) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Matrix.cons_val_one]
    exact hasFDerivAt_const (0 : ℝ) p
  · have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [Fin.reduceFinMk, h20, h21, ↓reduceIte, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have h3 := (hasFDerivAt_const (1 : ℝ) p).add (((hs.const_mul (2 * lam)).mul hu1))
    convert h3 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dx, du⟩; simp; ring

private theorem axis4DF_ker_coords (lam : ℝ) (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (k : (Fin 3 → ℝ) × (Fin 2 → ℝ))
    (hk : k ∈ LinearMap.ker (axis4DF lam x u).toLinearMap) :
    k.1 0 = (x 1 - u 0 + 1) * k.2 1
    ∧ k.1 1 = k.2 0
    ∧ k.1 2 = (1 + 2 * lam * (x 1 - u 0 + 1) * u 1) * k.2 1 := by
  have h0 : axis4DF lam x u k = 0 := hk
  have hr2 := congr_fun h0 2
  have hr1 := congr_fun h0 1
  have hr0 := congr_fun h0 0
  simp [axis4DF] at hr2 hr1 hr0
  have hk1 : k.1 1 = k.2 0 := by linarith
  have hk0 : k.1 0 = (x 1 - u 0 + 1) * k.2 1 := by rw [hk1] at hr1; linarith
  have hk2 : k.1 2 = (1 + 2 * lam * (x 1 - u 0 + 1) * u 1) * k.2 1 := by rw [hk1] at hr0; linarith
  exact ⟨hk0, hk1, hk2⟩

private theorem axis4_D0_lieBracket_obstruction (lam : ℝ) (p : (Fin 3 → ℝ) × (Fin 2 → ℝ))
    (hlam : lam ≠ 0) (hs : p.1 1 - p.2 0 + 1 ≠ 0) :
    (lieBracket (fun _ => (0, ![1, 0])) (axis4Ker2 lam) p
        ∉ verticalInputSubspace 3 2 ⊔ LinearMap.ker (axis4DF lam p.1 p.2).toLinearMap)
    ∧ (∀ v : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) → ((Fin 3 → ℝ) × (Fin 2 → ℝ)),
        (v p).1 = 0 →
        fderiv ℝ v p (axis4Ker2 lam p) ∈ Submodule.span ℝ {v p} →
        lieBracket v (axis4Ker2 lam) p
          ∈ Submodule.span ℝ {v p} ⊔ LinearMap.ker (axis4DF lam p.1 p.2).toLinearMap →
        v p = 0) := by
  have hk2d : fderiv ℝ (axis4Ker2 lam) p = axis4Ker2DF lam p :=
    (axis4Ker2_hasFDerivAt lam p).fderiv
  constructor
  · intro hmem
    rcases Submodule.mem_sup.mp hmem with ⟨w, hw, k, hk, hsum⟩
    have hw1 : w.1 = 0 := hw
    rcases axis4DF_ker_coords lam p.1 p.2 k hk with ⟨hk0, _, hk2⟩
    have hbr : lieBracket (fun _ => (0, ![1, 0])) (axis4Ker2 lam) p
        = axis4Ker2DF lam p (0, ![1, 0]) := by
      unfold lieBracket
      rw [hk2d, fderiv_const_apply, zero_apply, sub_zero]
    rw [hbr] at hsum
    have hx0 := congr_fun (congr_arg Prod.fst hsum) 0
    have hx2 := congr_fun (congr_arg Prod.fst hsum) 2
    simp [hw1, axis4Ker2DF] at hx0 hx2
    have h1 : (p.1 1 - p.2 0 + 1) * k.2 1 = -1 := by rw [← hk0, hx0]
    have h2 : (1 + 2 * lam * (p.1 1 - p.2 0 + 1) * p.2 1) * k.2 1 = -(2 * lam * p.2 1) := by
      rw [← hk2, hx2]
    have hk2_val : k.2 1 = 0 := by
      linear_combination h2 - 2 * lam * p.2 1 * h1
    rw [hk2_val, mul_zero] at h1
    linarith
  · intro v hv1 hdv hbr_mem
    have hsub : fderiv ℝ (axis4Ker2 lam) p (v p)
        ∈ Submodule.span ℝ {v p} ⊔ LinearMap.ker (axis4DF lam p.1 p.2).toLinearMap := by
      have heq : fderiv ℝ (axis4Ker2 lam) p (v p)
          = lieBracket v (axis4Ker2 lam) p + fderiv ℝ v p (axis4Ker2 lam p) := by
        unfold lieBracket
        abel
      rw [heq]
      exact Submodule.add_mem _ hbr_mem (Submodule.mem_sup_left hdv)
    rw [hk2d] at hsub
    rcases Submodule.mem_sup.mp hsub with ⟨w, hw, k, hk, hsum⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    rcases axis4DF_ker_coords lam p.1 p.2 k hk with ⟨hk0, hk1, hk2⟩
    have hx0 := congr_fun (congr_arg Prod.fst hsum) 0
    have hx1 := congr_fun (congr_arg Prod.fst hsum) 1
    have hx2 := congr_fun (congr_arg Prod.fst hsum) 2
    have hu0 := congr_fun (congr_arg Prod.snd hsum) 0
    have hu1 := congr_fun (congr_arg Prod.snd hsum) 1
    simp [hv1, axis4Ker2DF] at hx0 hx1 hx2 hu0 hu1
    set s : ℝ := p.1 1 - p.2 0 + 1
    set a1 : ℝ := (v p).2 0
    set a2 : ℝ := (v p).2 1
    have hc1 : k.2 0 = 0 := by linarith [hk1, hx1]
    have h0eq : s * k.2 1 = -a1 := by rw [← hk0, hx0]
    have h2eq : (1 + 2 * lam * s * p.2 1) * k.2 1 = -(2 * lam * p.2 1 * a1) + 2 * lam * s * a2 := by
      rw [← hk2, hx2]
    have hc2 : k.2 1 = 2 * lam * s * a2 := by
      linear_combination h2eq - 2 * lam * p.2 1 * h0eq
    have ha1_eq : a1 = -(2 * lam * s ^ 2 * a2) := by
      rw [hc2] at h0eq
      linear_combination h0eq
    have hta1 : t * a1 = 0 := by linarith [hu0, hc1]
    have hta2 : t * a2 + 2 * lam * s * a2 = 0 := by linarith [hu1, hc2]
    have h2ls : 2 * lam * s ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hlam) hs
    have h2ls2 : 2 * lam * s ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hlam) (pow_ne_zero 2 hs)
    have hta2_zero : t * a2 = 0 := by
      have hmul : (2 * lam * s ^ 2) * (t * a2) = 0 := by
        rw [ha1_eq] at hta1
        linear_combination -hta1
      exact (mul_eq_zero.mp hmul).resolve_left h2ls2
    have ha2_zero : a2 = 0 := by
      have hmul : (2 * lam * s) * a2 = 0 := by linarith [hta2, hta2_zero]
      exact (mul_eq_zero.mp hmul).resolve_left h2ls
    have ha1_zero : a1 = 0 := by rw [ha1_eq, ha2_zero]; ring
    apply Prod.ext
    · exact hv1
    · ext j
      fin_cases j
      · exact ha1_zero
      · exact ha2_zero

private theorem axis4G_hasFDerivAt (lam : ℝ) (z : Fin 3 → ℝ) (u : Fin 2 → ℝ) :
    HasFDerivAt (Function.uncurry (axis4G lam)) (axis4GDF lam z u) (z, u) := by
  unfold axis4GDF
  rw [hasFDerivAt_pi]
  have hz0 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (z, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hz1 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (z, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hz2 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.1 2)
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (z, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu0 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (z, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hu1 : HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 2 → ℝ) => q.2 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))) (z, u) :=
    ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → ℝ))).hasFDerivAt
  have hzp := hz2.add (hasFDerivAt_const (1 : ℝ) (z, u))
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Function.uncurry, axis4G]
    have hg0 := hz1.add (hzp.mul hu1)
    convert hg0 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dz, du⟩; simp; ring
  · have h10 : ((1 : Fin 3) = 0) = False := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, Function.uncurry, axis4G]
    exact hz2.add hu0
  · have h20 : ((2 : Fin 3) = 0) = False := by decide
    have h21 : ((2 : Fin 3) = 1) = False := by decide
    simp only [Fin.reduceFinMk, h20, h21, ↓reduceIte, Function.uncurry, axis4G]
    have hg2 := (hz0.add hu1).add ((hzp.const_mul lam).mul (hu1.pow 2))
    convert hg2 using 1
    apply ContinuousLinearMap.ext; rintro ⟨dz, du⟩; simp; ring

private theorem directSumF0_hasFDerivAt_and_surj
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (u : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    HasFDerivAt (Function.uncurry directSumF0) (directSumDF0 x u) (x, u)
    ∧ Function.Surjective (directSumDF0 x u) := by
  let projA : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) →L[ℝ]
      ((Fin 3 → ℝ) × (Fin 2 → ℝ)) :=
    ContinuousLinearMap.prod
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
  let projB : (((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) →L[ℝ]
      ((Fin 3 → ℝ) × (Fin 2 → ℝ)) :=
    ContinuousLinearMap.prod
      ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
      ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ((Fin 2 → ℝ) × (Fin 2 → ℝ))))
  have hA : HasFDerivAt
      (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        axis4F 1 q.1.1 q.2.1)
      ((axis4DF 1 x.1 u.1).comp projA) (x, u) := by
    change HasFDerivAt (Function.uncurry (axis4F 1) ∘ projA) ((axis4DF 1 x.1 u.1).comp projA) (x, u)
    exact (axis4F_hasFDerivAt 1 x.1 u.1).comp (x, u) projA.hasFDerivAt
  have hB : HasFDerivAt
      (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) =>
        axis4G 1 q.1.2 q.2.2)
      ((axis4GDF 1 x.2 u.2).comp projB) (x, u) := by
    change HasFDerivAt (Function.uncurry (axis4G 1) ∘ projB) ((axis4GDF 1 x.2 u.2).comp projB) (x, u)
    exact (axis4G_hasFDerivAt 1 x.2 u.2).comp (x, u) projB.hasFDerivAt
  refine ⟨hA.prodMk hB, ?_⟩
  rintro ⟨wA, wB⟩
  refine ⟨((![wA 1 + u.1 1 * wA 2, wA 2, wA 0 + (u.1 1) ^ 2 * wA 2],
            ![wB 2 - (u.2 1) ^ 2 * wB 1, wB 0 - u.2 1 * wB 1, wB 1]),
           (0, 0)), ?_⟩
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [directSumDF0, axis4DF, Matrix.cons_val_zero, Matrix.cons_val_one]
  · ext i
    fin_cases i <;> simp [directSumDF0, axis4GDF, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem finrank_submodule_prod {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (S : Submodule ℝ V) (T : Submodule ℝ W) :
    Module.finrank ℝ (S.prod T) = Module.finrank ℝ S + Module.finrank ℝ T := by
  let e : (S.prod T) ≃ₗ[ℝ] S × T :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- Theorem 13 (Hypotheses `H4` & `H10` — First-Principles Lie-Bracket Proof of `D_0(f_λ) = ⊥`,
    Direct-Sum `(6, 4)` Plant `F_0 = f_1 ⊕ g_1` Submersivity & Dual Stall Submodule Finranks,
    and Universal `ε ≠ 0` Singular-Perturbation Citardauq Forward-Flat Inversion over `ℝ`):
    (1) Fréchet Lie-bracket obstruction on `axis4F lam` (`lam ≠ 0`, `s ≠ 0`): `∂_{u₁}` fails
        projectability `[∂_{u₁}, k_2] ∉ E_0 + K`, and NO nonzero vertical vector field `v` with
        `Dv(k_2) ∈ span{v}` satisfies `[v, k_2] ∈ span{v} + K` (proving `D_0(f_λ) = ⊥`);
    (2) Direct-sum `(6, 4)` nonlinear plant `directSumF0 = f_1 ⊕ g_1`: global `HasFDerivAt`,
        global submersivity `Function.Surjective (directSumDF0 x6 u4)`, exact forward stall
        submodule `E_0^A × ⊤_B` of `finrank = 7 < 10`, and exact backward stall codistribution
        `⊥_A × (E_0^B)⊥` of `finrank = 3 > 0` (zero arithmetic stubs);
    (3) For EVERY `ε ≠ 0` and ANY `y4 ∈ ℝ` (dropping `y4 + 1 ≠ 0` via Citardauq rationalization),
        with `y3p + 1 ≠ 0` and nonnegative discriminant, the explicit forward-flat parameterization
        `u4 = 2(y4p - x4)/(1 + √disc)` satisfies all six nonlinear state equations identically. -/
public theorem strictly_two_sided_64_and_eps_bifurcation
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
  rcases axis4_D0_lieBracket_obstruction lam p hlam hs with ⟨hno2d, hno1d⟩
  have hF0 := directSumF0_hasFDerivAt_and_surj x6 u4
  have hE0_fr : Module.finrank ℝ (verticalInputSubspace 3 2) = 2 :=
    finrank_verticalInputSubspace 3 2
  have htop_fr : Module.finrank ℝ (⊤ : Submodule ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ))) = 5 := by
    rw [finrank_top, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hamb_fr :
      Module.finrank ℝ (((Fin 3 → ℝ) × (Fin 2 → ℝ)) × ((Fin 3 → ℝ) × (Fin 2 → ℝ))) = 10 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
  have hfwd_fr :
      Module.finrank ℝ ((verticalInputSubspace 3 2).prod
        (⊤ : Submodule ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ)))) = 7 := by
    rw [finrank_submodule_prod, hE0_fr, htop_fr]
  have hdual_fr : Module.finrank ℝ (Submodule.dualAnnihilator (verticalInputSubspace 3 2)) = 3 := by
    have hd := (distribution_codistribution_duality
      (LinearMap.fst ℝ (Fin 3 → ℝ) (Fin 2 → ℝ)) (verticalInputSubspace 3 2)).1
    rw [hE0_fr] at hd
    omega
  have hbwd_fr :
      Module.finrank ℝ ((⊥ : Submodule ℝ (Module.Dual ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ)))).prod
        (Submodule.dualAnnihilator (verticalInputSubspace 3 2))) = 3 := by
    rw [finrank_submodule_prod, finrank_bot, hdual_fr]
  refine ⟨hno2d, hno1d, hF0, ⟨hfwd_fr, by omega, hbwd_fr, by omega⟩, ?_⟩
  dsimp only
  have hs0 : y2 - (y2 - y3p) + 1 = y3p + 1 := by ring
  refine ⟨?_, ?_, by ring, by ring, by ring, ?_⟩
  · rw [hs0]
    field_simp [heps]
    ring
  · rw [hs0]
    field_simp [hy3p]
    ring
  · set x4 : ℝ := (y1p - y3 + (y1 - y2p) / (y3p + 1)
      + (y3p + 1) * ((y1 - y2p) / (y3p + 1)) ^ 2) / eps
    set r : ℝ := Real.sqrt (1 + 4 * (y4 + 1) * (y4p - x4))
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hsq : r ^ 2 = 1 + 4 * (y4 + 1) * (y4p - x4) := Real.sq_sqrt hdisc
    have h1r : (1 + r : ℝ) ≠ 0 := by linarith
    change x4 + 2 * (y4p - x4) / (1 + r) + (y4 + 1) * (2 * (y4p - x4) / (1 + r)) ^ 2 = y4p
    field_simp [h1r]
    linear_combination -(y4p - x4) * hsq

private theorem ortho_conj_pow {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q * Q.transpose = 1) (j : ℕ) :
    (Q.transpose * A * Q) ^ j = Q.transpose * A ^ j * Q ∨ j = 0 := by
  cases j with
  | zero => exact Or.inr rfl
  | succ k =>
    left
    induction k with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        Q.transpose * A ^ (r + 1) * Q * (Q.transpose * A * Q)
            = Q.transpose * A ^ (r + 1) * (Q * Q.transpose) * A * Q := by simp only [Matrix.mul_assoc]
        _ = Q.transpose * (A ^ (r + 1) * A) * Q := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Theorem 14 (Hypotheses `H8` & `H9` — Orthogonal Kalman Power & Rank Invariance, Unimodular Shear
    Determinant & Frobenius Blowup, and Infinite `(L+1, 2)` Parallel-Chain Brunovský Lift):
    For arbitrary matrices `A, B, Q` (`Q * Q.transpose = 1`), shear parameters `(p, s)`, and
    arbitrary real flat trajectories `y1, y2 : ℕ → ℝ`:
    (1) `(Q.transpose * A * Q) ^ j * (Q.transpose * B) = Q.transpose * (A ^ j * B)` for EVERY `j : ℕ`;
    (2) `kalmanSubspace (Q.transpose * A * Q) (Q.transpose * B) j = Submodule.map (Matrix.mulVecLin Q.transpose) (kalmanSubspace A B j)`
        and `Module.finrank ℝ (kalmanSubspace (Q.transpose * A * Q) (Q.transpose * B) j) = Module.finrank ℝ (kalmanSubspace A B j)`;
    (3) `Matrix.det (shearMat2 p s) = 1` and `Matrix.trace ((shearMat2 p s).transpose * shearMat2 p s) = 2 + (p * s) ^ 2`;
    (4) universal `(L+1, 2)` Brunovský lift `brunovskyLiftReal y1 y2 k = y1 k` for all `k : ℕ`. -/
public theorem parallel_chain_prolongation_and_orthogonal_invariance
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
  have hpow : ∀ r : ℕ, (Q.transpose * A * Q) ^ r * (Q.transpose * B) = Q.transpose * (A ^ r * B) := by
    intro r
    rcases ortho_conj_pow A Q hQ r with hr | rfl
    · rw [hr]
      calc
        Q.transpose * A ^ r * Q * (Q.transpose * B) = Q.transpose * A ^ r * (Q * Q.transpose) * B := by simp only [Matrix.mul_assoc]
        _ = Q.transpose * (A ^ r * B) := by rw [hQ, Matrix.mul_one, Matrix.mul_assoc]
    · simp
  have hsub : kalmanSubspace (Q.transpose * A * Q) (Q.transpose * B) j
      = Submodule.map (Matrix.mulVecLin Q.transpose) (kalmanSubspace A B j) := by
    unfold kalmanSubspace
    rw [Submodule.map_iSup]
    congr 1
    ext r
    rw [hpow r, Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hinjQT : Function.Injective (Matrix.mulVecLin Q.transpose) := by
    intro v w hvw
    have hmul := congr_arg (Matrix.mulVecLin Q) hvw
    simp only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, hQ, Matrix.mulVecLin_one,
      LinearMap.id_apply] at hmul
    exact hmul
  have hfr : Module.finrank ℝ (kalmanSubspace (Q.transpose * A * Q) (Q.transpose * B) j)
      = Module.finrank ℝ (kalmanSubspace A B j) := by
    rw [hsub]
    exact (Submodule.equivMapOfInjective (Matrix.mulVecLin Q.transpose) hinjQT
      (kalmanSubspace A B j)).finrank_eq.symm
  have hdet : Matrix.det (shearMat2 p s) = 1 := by
    rw [Matrix.det_fin_two]
    simp [shearMat2]
  have htr : Matrix.trace ((shearMat2 p s).transpose * shearMat2 p s) = 2 + (p * s) ^ 2 := by
    rw [Matrix.trace_fin_two]
    simp [shearMat2, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    ring
  have hlift : ∀ k : ℕ, brunovskyLiftReal y1 y2 k = y1 k := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      change (y1 (r + 1) - y1 r * y2 (r + 1)) + brunovskyLiftReal y1 y2 r * y2 (r + 1) = y1 (r + 1)
      rw [ih]
      ring
  exact ⟨hpow j, hsub, hfr, hdet, htr, hlift⟩

end

end MorpheusDTF20
