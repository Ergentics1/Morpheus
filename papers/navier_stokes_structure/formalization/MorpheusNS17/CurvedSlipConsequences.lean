-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic
public import MorpheusNS17.CurvedNavierSlip

/-!
# Morpheus Paper #17 — Geometric & Fluid-Mechanical Consequences of Curved Navier-Slip (`MorpheusNS17.CurvedSlipConsequences`)

Elevates the curved Navier-slip boundary identity to concrete PDE, spectral, and rigidity
consequences in 3D incompressible fluid mechanics:
1. Pointwise `C²` divergence-free strain–Dirichlet–enstrophy–divergence theorem via Fréchet
   differentiation and Schwarz symmetry:
   `div((u · ∇) u) = tr((Du)²)` and
   `2 ‖S‖_F² = ‖Du‖_F² + div((u · ∇) u) = ‖ω‖² + 2 div((u · ∇) u)`.
2. Exact boundary normal convective flux `⟨(u · ∇) u, n₀⟩ = -⟨W(u), u⟩` (the negative second
   fundamental form `-II(u, u)`), exact real principal curvatures `κ₁ ≤ κ₂` of `W` on `T_{x₀} ∂Ω`
   with orthonormal principal directions, sharp quadratic-form enclosure
   `κ₁ ‖v‖² ≤ ⟨W v, v⟩ ≤ κ₂ ‖v‖²`, and exact critical Navier-slip friction thresholds:
   - `α ≥ κ₂` guarantees nonnegative Dirichlet-energy boundary coercivity `α ‖u‖² - ⟨W u, u⟩ ≥ 0`;
   - `α ≥ 2 κ₂` guarantees enstrophy domination `α ‖u‖² - 2 ⟨W u, u⟩ ≥ 0` and reversal of
     curvature-driven tangential vorticity production `⟨ω × n₀, u⟩ ≤ 0`.
3. Triaxial Ellipsoid Rigidity & Korn-Kernel Elimination Theorem: on `{a₀ x₀² + a₁ x₁² + a₂ x₂² = 1}`
   (`a₀, a₁, a₂ > 0`), a rigid rotation `u(x) = Ω × x` is everywhere tangent iff
   `(a₁ - a₂) Ω₀ = (a₂ - a₀) Ω₁ = (a₀ - a₁) Ω₂ = 0`, completely eliminating the `α = 0` Korn
   rigid-rotation kernel on every triaxial ellipsoid; moreover, for every `α > 0`, no nonzero rigid
   rotation satisfies the Navier-slip boundary condition even on `S²`.
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators Matrix

/-- Fréchet divergence `∇ · f(x) = ∑ᵢ ∂ᵢ fᵢ(x)` of a 3D vector field `f`. -/
noncomputable def divVec (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => f y i) x (Pi.single i 1)

/-- Convective acceleration `(u · ∇) u(x) = (Du(x)) u(x)` of a 3D vector field `u`. -/
noncomputable def convAccel (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (velGrad u x).mulVec (u x)

private lemma vec_hasFDerivAt_coord {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    HasFDerivAt (fun y => u y i) ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ u x)) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := u x)).comp x
    hu.hasFDerivAt

private lemma fderiv_coord_eq_velGrad {u : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (i j : Fin 3) :
    fderiv ℝ (fun y => u y i) x (Pi.single j 1) = velGrad u x i j := by
  rw [(vec_hasFDerivAt_coord hu i).fderiv]
  rfl

/-- Pointwise `C²` divergence-free identity: `div((u · ∇) u) = tr((Du)²)` and
`2 ‖S‖_F² = ‖Du‖_F² + div((u · ∇) u) = ‖ω‖² + 2 div((u · ∇) u)`. -/
theorem div_free_strain_dirichlet_enstrophy_divergence
    (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ)
    (hu : ContDiffAt ℝ 2 u x₀)
    (hdiv : ∀ᶠ x in nhds x₀, divVec u x = 0) :
    divVec (convAccel u) x₀ = Matrix.trace (velGrad u x₀ * velGrad u x₀) ∧
    2 * frobNormSq3 (strainTensor u x₀) = frobNormSq3 (velGrad u x₀) + divVec (convAccel u) x₀ ∧
    2 * frobNormSq3 (strainTensor u x₀) = normSq3 (vorticity u x₀) + 2 * divVec (convAccel u) x₀ := by
  have hu_cd_ev : ∀ᶠ x in nhds x₀, ContDiffAt ℝ 2 u x := hu.eventually (by simp)
  have hu_diff_ev : ∀ᶠ x in nhds x₀, DifferentiableAt ℝ u x :=
    hu_cd_ev.mono fun x hx => hx.differentiableAt (by norm_num)
  have hu_diff : DifferentiableAt ℝ u x₀ := hu.differentiableAt (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ u) x₀ :=
    (hu.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  -- Fréchet derivative of each Jacobian entry `x ↦ velGrad u x i j`.
  let evalEntry : Fin 3 → Fin 3 → ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) →L[ℝ] ℝ := fun i j =>
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (Pi.single j (1 : ℝ)))
  have hG_entry_hd : ∀ i j : Fin 3,
      HasFDerivAt (fun x => velGrad u x i j)
        ((evalEntry i j).comp (fderiv ℝ (fderiv ℝ u) x₀)) x₀ := by
    intro i j
    have hfun : (fun x => velGrad u x i j) = fun x => evalEntry i j (fderiv ℝ u x) := rfl
    rw [hfun]
    exact (evalEntry i j).hasFDerivAt.comp x₀ hfderiv_diff.hasFDerivAt
  -- Schwarz symmetry on second derivatives of `u`: `∂_i (velGrad u · i j) = ∂_j (velGrad u · i i)`.
  have hsymm : IsSymmSndFDerivAt ℝ u x₀ := hu.isSymmSndFDerivAt (by simp)
  have hG_schwarz : ∀ i j : Fin 3,
      fderiv ℝ (fun x => velGrad u x i j) x₀ (Pi.single i 1) =
        fderiv ℝ (fun x => velGrad u x i i) x₀ (Pi.single j 1) := by
    intro i j
    rw [(hG_entry_hd i j).fderiv, (hG_entry_hd i i).fderiv]
    simp only [evalEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.apply_apply]
    exact congrFun (hsymm (Pi.single i 1) (Pi.single j 1)) i
  -- Differentiate `divVec u x = ∑_i velGrad u x i i = 0` at `x₀` in direction `e_j`.
  have hdiv_ev_eq : divVec u =ᶠ[nhds x₀] fun x => ∑ i : Fin 3, velGrad u x i i := by
    filter_upwards [hu_diff_ev] with x hx
    unfold divVec
    refine Finset.sum_congr rfl fun i _ => fderiv_coord_eq_velGrad hx i i
  have hdiv_hd : HasFDerivAt (fun x => ∑ i : Fin 3, velGrad u x i i)
      (∑ i : Fin 3, (evalEntry i i).comp (fderiv ℝ (fderiv ℝ u) x₀)) x₀ :=
    HasFDerivAt.fun_sum fun i _ => hG_entry_hd i i
  have hdiv_zero_hd : HasFDerivAt (fun x => ∑ i : Fin 3, velGrad u x i i) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x₀ := by
    have h0 : HasFDerivAt (fun _ : Fin 3 → ℝ => (0 : ℝ)) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x₀ :=
      hasFDerivAt_const (0 : ℝ) x₀
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [hdiv_ev_eq, hdiv] with x hx1 hx2
    rw [← hx1, hx2]
  have hdiv_deriv0 : ∀ j : Fin 3,
      ∑ i : Fin 3, fderiv ℝ (fun x => velGrad u x i i) x₀ (Pi.single j 1) = 0 := by
    intro j
    have heq := hdiv_hd.unique hdiv_zero_hd
    have hj := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) heq
    simp only [sum_apply, zero_apply] at hj
    have hrew : ∀ i : Fin 3,
        fderiv ℝ (fun x => velGrad u x i i) x₀ (Pi.single j 1) =
          ((evalEntry i i).comp (fderiv ℝ (fderiv ℝ u) x₀)) (Pi.single j 1) :=
      fun i => by rw [(hG_entry_hd i i).fderiv]
    simp_rw [hrew]
    exact hj
  -- Compute `divVec (convAccel u) x₀ = ∑_i ∂_i (∑_j G_{ij} u_j)`.
  have hconv_coord_hd : ∀ i : Fin 3,
      HasFDerivAt (fun x => convAccel u x i)
        (∑ j : Fin 3,
          (velGrad u x₀ i j • ((ContinuousLinearMap.proj (R := ℝ) j).comp (fderiv ℝ u x₀)) +
           u x₀ j • ((evalEntry i j).comp (fderiv ℝ (fderiv ℝ u) x₀)))) x₀ := by
    intro i
    have hfun : (fun x => convAccel u x i) = fun x => ∑ j : Fin 3, velGrad u x i j * u x j := by
      funext x; simp [convAccel, Matrix.mulVec, dotProduct]
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (hG_entry_hd i j).fun_mul (vec_hasFDerivAt_coord hu_diff j)
  have hdiv_conv : divVec (convAccel u) x₀ = Matrix.trace (velGrad u x₀ * velGrad u x₀) := by
    unfold divVec
    have hterm : ∀ i : Fin 3,
        fderiv ℝ (fun y => convAccel u y i) x₀ (Pi.single i 1) =
          (∑ j : Fin 3, velGrad u x₀ i j * velGrad u x₀ j i) +
          ∑ j : Fin 3, u x₀ j * fderiv ℝ (fun x => velGrad u x i i) x₀ (Pi.single j 1) := by
      intro i
      rw [(hconv_coord_hd i).fderiv]
      simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← (hG_entry_hd i j).fderiv, hG_schwarz i j]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hvanish : ∑ i : Fin 3, ∑ j : Fin 3,
        u x₀ j * fderiv ℝ (fun x => velGrad u x i i) x₀ (Pi.single j 1) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hdiv_deriv0 j, mul_zero]
    rw [hvanish, add_zero]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  -- Algebraic identities connecting `2 ‖S‖_F²`, `‖Du‖_F²`, `‖ω‖²`, and `tr((Du)²)`.
  have halg1 : 2 * frobNormSq3 (strainTensor u x₀) =
      frobNormSq3 (velGrad u x₀) + Matrix.trace (velGrad u x₀ * velGrad u x₀) := by
    simp only [frobNormSq3, strainTensor, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have halg2 : 2 * frobNormSq3 (strainTensor u x₀) =
      normSq3 (vorticity u x₀) + 2 * Matrix.trace (velGrad u x₀ * velGrad u x₀) := by
    simp only [frobNormSq3, strainTensor, normSq3, vorticity, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  exact ⟨hdiv_conv, by rw [hdiv_conv]; exact halg1, by rw [hdiv_conv]; exact halg2⟩

/-- Explicit orthonormal basis `(e₁, e₂)` of the 2D tangent plane `n₀⊥` for any unit vector `n₀ ∈ ℝ³`. -/
private lemma exists_tangent_orthonormal_basis (n₀ : Fin 3 → ℝ) (hn₀ : normSq3 n₀ = 1) :
    ∃ e₁ e₂ : Fin 3 → ℝ,
      normSq3 e₁ = 1 ∧ normSq3 e₂ = 1 ∧
      dot3 e₁ n₀ = 0 ∧ dot3 e₂ n₀ = 0 ∧ dot3 e₁ e₂ = 0 ∧
      ∀ v : Fin 3 → ℝ, dot3 v n₀ = 0 →
        v = (dot3 v e₁) • e₁ + (dot3 v e₂) • e₂ := by
  -- Pick a non-collinear seed `w ⊥ n₀` with `w ≠ 0`.
  have hex_w : ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ dot3 w n₀ = 0 := by
    by_cases h01 : n₀ 0 = 0 ∧ n₀ 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this
      · simp [dot3, Fin.sum_univ_three, h01.1]
    · refine ⟨![-n₀ 1, n₀ 0, 0], ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0; have h1 := congrFun h 1
        simp at h0 h1; exact h01 ⟨h1, h0⟩
      · simp [dot3, Fin.sum_univ_three]; ring
  obtain ⟨w, hw_ne, hw_orth⟩ := hex_w
  let r := eucNorm w
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hw_ne)
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = normSq3 w := Real.sq_sqrt (normSq3_nonneg w)
  let e₁ : Fin 3 → ℝ := (1 / r) • w
  let e₂ : Fin 3 → ℝ := crossProduct n₀ e₁
  have he1_unit : normSq3 e₁ = 1 := by
    have h1 : normSq3 e₁ = (1 / r) ^ 2 * normSq3 w := by
      simp only [e₁, normSq3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1, ← hr_sq]; field_simp [hr_ne]
  have he1_orth : dot3 e₁ n₀ = 0 := by
    have h1 : dot3 e₁ n₀ = (1 / r) * dot3 w n₀ := by
      simp only [e₁, dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1, hw_orth, mul_zero]
  have he2_unit : normSq3 e₂ = 1 := by
    have hlag : normSq3 e₂ = normSq3 n₀ * normSq3 e₁ - (dot3 e₁ n₀) ^ 2 := by
      simp only [e₂, normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hlag, hn₀, he1_unit, he1_orth]; ring
  have he2_orth_n : dot3 e₂ n₀ = 0 := by
    simp only [e₂, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have he12_orth : dot3 e₁ e₂ = 0 := by
    simp only [e₂, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨e₁, e₂, he1_unit, he2_unit, he1_orth, he2_orth_n, he12_orth, ?_⟩
  intro v hv
  let z : Fin 3 → ℝ := v - (dot3 v e₁) • e₁ - (dot3 v e₂) • e₂
  have hz_n : dot3 z n₀ = 0 := by
    have h1 : dot3 z n₀ = dot3 v n₀ - dot3 v e₁ * dot3 e₁ n₀ - dot3 v e₂ * dot3 e₂ n₀ := by
      simp only [z, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1, hv, he1_orth, he2_orth_n]; ring
  have hz_e1 : dot3 z e₁ = 0 := by
    have h1 : dot3 z e₁ = dot3 v e₁ - dot3 v e₁ * normSq3 e₁ - dot3 v e₂ * dot3 e₁ e₂ := by
      simp only [z, dot3, normSq3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1, he1_unit, he12_orth]; ring
  have hz_e2 : dot3 z e₂ = 0 := by
    have h1 : dot3 z e₂ = dot3 v e₂ - dot3 v e₁ * dot3 e₁ e₂ - dot3 v e₂ * normSq3 e₂ := by
      simp only [z, dot3, normSq3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [h1, he12_orth, he2_unit]; ring
  -- Since `z ⊥ n₀` and `z ⊥ e₁`, `z × e₂ = 0` or directly `‖z‖² = (z·n₀)² + (z·e₁)² + (z·e₂)²`!
  -- Actually `z` is parallel to `n₀ × e₁ = e₂`, and `z · e₂ = 0`, so `z = 0` by Lagrange's identity!
  have hz_cross_e1 : normSq3 (crossProduct n₀ z) = normSq3 z := by
    have hlag : normSq3 (crossProduct n₀ z) = normSq3 n₀ * normSq3 z - (dot3 z n₀) ^ 2 := by
      simp only [normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hlag, hn₀, hz_n]; ring
  have hz_norm0 : normSq3 z = 0 := by
    -- Expand `normSq3 (crossProduct z e₂)` using `e₂ = n₀ × e₁`:
    -- In ℝ³, `(a × b) · c` satisfies `‖z‖² (n₀ × e₁)² = ...` Wait: `z · e₁ = 0` & `z · n₀ = 0` ⇒
    -- `z × (n₀ × e₁) = (z · e₁) n₀ - (z · n₀) e₁ = 0`!
    have hbac : crossProduct z e₂ = (dot3 z e₁) • n₀ - (dot3 z n₀) • e₁ := by
      funext i
      simp only [e₂, dot3, crossProduct, LinearMap.mk₂_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    rw [hz_e1, hz_n, zero_smul, zero_smul, sub_zero] at hbac
    have hlag : normSq3 (crossProduct z e₂) = normSq3 z * normSq3 e₂ - (dot3 z e₂) ^ 2 := by
      simp only [normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [hbac, he2_unit, hz_e2] at hlag
    have h0 : normSq3 (0 : Fin 3 → ℝ) = 0 := by simp [normSq3]
    linarith
  have hz0 : z = 0 := by
    by_contra hne
    linarith [normSq3_pos_of_ne_zero hne]
  funext i
  have hi := congrFun hz0 i
  simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Boundary normal convective flux `⟨(u · ∇) u, n₀⟩ = -⟨W u, u⟩`, exact real principal
curvatures `κ₁ ≤ κ₂` with orthonormal principal directions on `T_{x₀} ∂Ω`, and sharp critical
Navier-slip friction thresholds (`α ≥ κ₂` for Dirichlet coercivity, `α ≥ 2 κ₂` for enstrophy
domination and boundary vorticity-production sign reversal). -/
theorem curved_navier_slip_weingarten_flux_and_thresholds
    (φ : (Fin 3 → ℝ) → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ) (α : ℝ)
    (hφ : ContDiffAt ℝ 2 φ x₀) (hg₀ : grad3 φ x₀ ≠ 0)
    (hu_diff : DifferentiableAt ℝ u x₀)
    (hu_tan : dot3 (u x₀) (gaussNormal φ x₀) = 0)
    (hbdry : ∀ v : Fin 3 → ℝ, dot3 v (gaussNormal φ x₀) = 0 →
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = x₀ ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in nhds (0 : ℝ), dot3 (u (γ t)) (gaussNormal φ (γ t)) = 0) :
    let n₀ := gaussNormal φ x₀
    let W := weingartenMap φ x₀
    let S := strainTensor u x₀
    let ω := vorticity u x₀
    dot3 (convAccel u x₀) n₀ = -dot3 (W (u x₀)) (u x₀) ∧
    (∃ κ₁ κ₂ : ℝ, κ₁ ≤ κ₂ ∧
      (∃ d₁ d₂ : Fin 3 → ℝ,
        normSq3 d₁ = 1 ∧ normSq3 d₂ = 1 ∧
        dot3 d₁ n₀ = 0 ∧ dot3 d₂ n₀ = 0 ∧ dot3 d₁ d₂ = 0 ∧
        W d₁ = κ₁ • d₁ ∧ W d₂ = κ₂ • d₂) ∧
      (∀ v : Fin 3 → ℝ, dot3 v n₀ = 0 →
        κ₁ * normSq3 v ≤ dot3 (W v) v ∧ dot3 (W v) v ≤ κ₂ * normSq3 v) ∧
      (κ₂ ≤ α → 0 ≤ α * normSq3 (u x₀) - dot3 (W (u x₀)) (u x₀)) ∧
      (2 * κ₂ ≤ α →
        0 ≤ α * normSq3 (u x₀) - 2 * dot3 (W (u x₀)) (u x₀) ∧
        ((lerayProj n₀).mulVec ((2 • S).mulVec n₀) + α • u x₀ = 0 →
          dot3 (crossProduct ω n₀) (u x₀) ≤ 0))) := by
  have hbase := curved_navier_slip_weingarten_derived φ u x₀ α hφ hg₀ hu_diff hu_tan hbdry
  obtain ⟨hn₀_unit, hW_orth, hW_symm, hPGt, hP2S, hslip_law⟩ := hbase
  let n₀ := gaussNormal φ x₀
  let W := weingartenMap φ x₀
  let G := velGrad u x₀
  let S := strainTensor u x₀
  let ω := vorticity u x₀
  -- 1. Exact normal convective flux `⟨(Du) u, n₀⟩ = -⟨W u, u⟩`.
  have hflux : dot3 (convAccel u x₀) n₀ = -dot3 (W (u x₀)) (u x₀) := by
    have h1 : dot3 (convAccel u x₀) n₀ = dot3 (u x₀) (G.transpose.mulVec n₀) := by
      simp only [convAccel, G, dot3, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Fin.sum_univ_three]
      ring
    have hP_dot : dot3 (u x₀) (G.transpose.mulVec n₀) =
        dot3 (u x₀) ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) := by
      have hsub : ∀ i : Fin 3, ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) i =
          (G.transpose.mulVec n₀) i - n₀ i * dot3 n₀ (G.transpose.mulVec n₀) := by
        intro i
        have hn1 : normSq3 n₀ = 1 := hn₀_unit
        simp only [lerayProj, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dot3, hn1, Fin.sum_univ_three]
        fin_cases i <;> simp <;> ring
      have hexp : dot3 (u x₀) ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) =
          dot3 (u x₀) (G.transpose.mulVec n₀) - dot3 (u x₀) n₀ * dot3 n₀ (G.transpose.mulVec n₀) := by
        simp only [dot3, hsub, Fin.sum_univ_three]; ring
      rw [hexp, hu_tan, zero_mul, sub_zero]
    rw [h1, hP_dot, hPGt]
    simp only [dot3, Pi.neg_apply, Fin.sum_univ_three]; ring
  -- 2. Diagonalize symmetric 2x2 restriction of `W` on `T_{x₀} ∂Ω`!
  obtain ⟨e₁, e₂, he1_u, he2_u, he1_n, he2_n, he12, hbasis⟩ :=
    exists_tangent_orthonormal_basis n₀ hn₀_unit
  let a : ℝ := dot3 (W e₁) e₁
  let b : ℝ := dot3 (W e₁) e₂
  let c : ℝ := dot3 (W e₂) e₂
  have hb_symm : dot3 (W e₂) e₁ = b := by
    have h := hW_symm e₂ e₁ he2_n he1_n
    have hcomm : dot3 e₂ (W e₁) = dot3 (W e₁) e₂ := by
      simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h, hcomm]
  have hWe1 : W e₁ = a • e₁ + b • e₂ := hbasis (W e₁) (hW_orth e₁)
  have hWe2 : W e₂ = b • e₁ + c • e₂ := by
    have h := hbasis (W e₂) (hW_orth e₂)
    rwa [hb_symm] at h
  let Δ : ℝ := Real.sqrt ((a - c) ^ 2 + 4 * b ^ 2)
  have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_sq : Δ ^ 2 = (a - c) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  let κ₁ : ℝ := (a + c - Δ) / 2
  let κ₂ : ℝ := (a + c + Δ) / 2
  have hκ_le : κ₁ ≤ κ₂ := by dsimp only [κ₁, κ₂]; linarith
  -- Quadratic form identity on `T_{x₀} ∂Ω`.
  have hquad : ∀ v : Fin 3 → ℝ, dot3 v n₀ = 0 →
      let x := dot3 v e₁; let y := dot3 v e₂
      normSq3 v = x ^ 2 + y ^ 2 ∧ dot3 (W v) v = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    intro v hv
    let x := dot3 v e₁; let y := dot3 v e₂
    have hv_eq : v = x • e₁ + y • e₂ := hbasis v hv
    have hWv : W v = (a * x + b * y) • e₁ + (b * x + c * y) • e₂ := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, map_smul, hWe1, hWe2]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hns : normSq3 v = x ^ 2 + y ^ 2 := by
      conv_lhs => rw [hv_eq]
      have hexp : normSq3 (x • e₁ + y • e₂) =
          x ^ 2 * normSq3 e₁ + 2 * x * y * dot3 e₁ e₂ + y ^ 2 * normSq3 e₂ := by
        simp only [normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hexp, he1_u, he2_u, he12]; ring
    have hdot : dot3 (W v) v = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
      conv_lhs => rw [hWv, hv_eq]
      have hexp : dot3 ((a * x + b * y) • e₁ + (b * x + c * y) • e₂) (x • e₁ + y • e₂) =
          (a * x + b * y) * x * normSq3 e₁ + ((a * x + b * y) * y + (b * x + c * y) * x) * dot3 e₁ e₂ +
          (b * x + c * y) * y * normSq3 e₂ := by
        simp only [normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [hexp, he1_u, he2_u, he12]; ring
    exact ⟨hns, hdot⟩
  have habs_le : |a - c| ≤ Δ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hdet1 : (a - κ₁) * (c - κ₁) = b ^ 2 := by
    change (a - (a + c - Δ) / 2) * (c - (a + c - Δ) / 2) = b ^ 2
    linear_combination (1 / 4 : ℝ) * hΔ_sq
  have hdet2 : (κ₂ - a) * (κ₂ - c) = b ^ 2 := by
    change ((a + c + Δ) / 2 - a) * ((a + c + Δ) / 2 - c) = b ^ 2
    linear_combination (1 / 4 : ℝ) * hΔ_sq
  have ha1 : 0 ≤ a - κ₁ := by
    have := (abs_le.mp habs_le).1; dsimp only [κ₁]; linarith
  have hc1 : 0 ≤ c - κ₁ := by
    have := (abs_le.mp habs_le).2; dsimp only [κ₁]; linarith
  have ha2 : 0 ≤ κ₂ - a := by
    have := (abs_le.mp habs_le).2; dsimp only [κ₂]; linarith
  have hc2 : 0 ≤ κ₂ - c := by
    have := (abs_le.mp habs_le).1; dsimp only [κ₂]; linarith
  have hencl : ∀ v : Fin 3 → ℝ, dot3 v n₀ = 0 →
      κ₁ * normSq3 v ≤ dot3 (W v) v ∧ dot3 (W v) v ≤ κ₂ * normSq3 v := by
    intro v hv
    obtain ⟨hns, hdot⟩ := hquad v hv
    let x := dot3 v e₁; let y := dot3 v e₂
    rw [hns, hdot]
    constructor
    · by_cases ha0 : a - κ₁ = 0
      · have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [← hdet1, ha0, zero_mul])
        have h1 : (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) - κ₁ * (x ^ 2 + y ^ 2) =
            (a - κ₁) * x ^ 2 + 2 * b * x * y + (c - κ₁) * y ^ 2 := by ring
        have h2 : 0 ≤ (c - κ₁) * y ^ 2 := mul_nonneg hc1 (sq_nonneg y)
        rw [ha0, hb0] at h1
        change κ₁ * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2
        rw [hb0]; linarith
      · have hpos : 0 < a - κ₁ := lt_of_le_of_ne ha1 (Ne.symm ha0)
        have hsq : 0 ≤ ((a - κ₁) * x + b * y) ^ 2 := sq_nonneg _
        have hid : (a - κ₁) * ((a - κ₁) * x ^ 2 + 2 * b * x * y + (c - κ₁) * y ^ 2) =
            ((a - κ₁) * x + b * y) ^ 2 := by linear_combination y ^ 2 * hdet1
        have hnn : 0 ≤ (a - κ₁) * x ^ 2 + 2 * b * x * y + (c - κ₁) * y ^ 2 :=
          nonneg_of_mul_nonneg_right (hid.symm ▸ hsq) hpos
        change κ₁ * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2
        linarith
    · by_cases ha0 : κ₂ - a = 0
      · have hb0 : b = 0 := sq_eq_zero_iff.mp (by rw [← hdet2, ha0, zero_mul])
        have h1 : κ₂ * (x ^ 2 + y ^ 2) - (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
            (κ₂ - a) * x ^ 2 - 2 * b * x * y + (κ₂ - c) * y ^ 2 := by ring
        have h2 : 0 ≤ (κ₂ - c) * y ^ 2 := mul_nonneg hc2 (sq_nonneg y)
        rw [ha0, hb0] at h1
        change a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ κ₂ * (x ^ 2 + y ^ 2)
        rw [hb0]; linarith
      · have hpos : 0 < κ₂ - a := lt_of_le_of_ne ha2 (Ne.symm ha0)
        have hsq : 0 ≤ ((κ₂ - a) * x - b * y) ^ 2 := sq_nonneg _
        have hid : (κ₂ - a) * ((κ₂ - a) * x ^ 2 - 2 * b * x * y + (κ₂ - c) * y ^ 2) =
            ((κ₂ - a) * x - b * y) ^ 2 := by linear_combination y ^ 2 * hdet2
        have hnn : 0 ≤ (κ₂ - a) * x ^ 2 - 2 * b * x * y + (κ₂ - c) * y ^ 2 :=
          nonneg_of_mul_nonneg_right (hid.symm ▸ hsq) hpos
        change a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ κ₂ * (x ^ 2 + y ^ 2)
        linarith
  -- Construct explicit orthonormal eigenvectors `d₁, d₂` for `κ₁, κ₂`!
  have heig : ∃ d₁ d₂ : Fin 3 → ℝ,
      normSq3 d₁ = 1 ∧ normSq3 d₂ = 1 ∧
      dot3 d₁ n₀ = 0 ∧ dot3 d₂ n₀ = 0 ∧ dot3 d₁ d₂ = 0 ∧
      W d₁ = κ₁ • d₁ ∧ W d₂ = κ₂ • d₂ := by
    by_cases hΔ0 : Δ = 0
    · -- Umbilic point (`a = c`, `b = 0`): `(e₁, e₂)` are already eigenvectors with `κ₁ = κ₂ = a`!
      have hsq0 : (a - c) ^ 2 + 4 * b ^ 2 = 0 := by rw [← hΔ_sq, hΔ0]; ring
      have hac : a = c := sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a - c), sq_nonneg b]))
      have hb0 : b = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (a - c), sq_nonneg b])
      have hκ1a : κ₁ = a := by dsimp only [κ₁]; linarith
      have hκ2a : κ₂ = a := by dsimp only [κ₂]; linarith
      refine ⟨e₁, e₂, he1_u, he2_u, he1_n, he2_n, he12, ?_, ?_⟩
      · rw [hWe1, hb0, zero_smul, add_zero, hκ1a]
      · rw [hWe2, hb0, zero_smul, zero_add, ← hac, hκ2a]
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
      -- Pick non-degenerate eigenvector `(p, q)` for `κ₁`, then rotate `(-q, p)` for `κ₂`!
      have hex_pq : ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧
          a * p + b * q = κ₁ * p ∧ b * p + c * q = κ₁ * q := by
        by_cases hge : a ≥ c
        · let u1 : ℝ := -b
          let u2 : ℝ := a - κ₁
          have hu2_pos : 0 < u2 := by dsimp only [u2, κ₁]; linarith
          let rn := Real.sqrt (u1 ^ 2 + u2 ^ 2)
          have hrn_pos : 0 < rn := Real.sqrt_pos.mpr (by positivity)
          have hrn_ne : rn ≠ 0 := ne_of_gt hrn_pos
          have hrn_sq : rn ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt (by positivity)
          refine ⟨u1 / rn, u2 / rn, ?_, ?_, ?_⟩
          · field_simp [hrn_ne]; linarith [hrn_sq]
          · field_simp [hrn_ne]; dsimp only [u1, u2]; ring
          · field_simp [hrn_ne]; dsimp only [u1, u2]; linear_combination hdet1
        · let u1 : ℝ := c - κ₁
          let u2 : ℝ := -b
          have hu1_pos : 0 < u1 := by dsimp only [u1, κ₁]; linarith
          let rn := Real.sqrt (u1 ^ 2 + u2 ^ 2)
          have hrn_pos : 0 < rn := Real.sqrt_pos.mpr (by positivity)
          have hrn_ne : rn ≠ 0 := ne_of_gt hrn_pos
          have hrn_sq : rn ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt (by positivity)
          refine ⟨u1 / rn, u2 / rn, ?_, ?_, ?_⟩
          · field_simp [hrn_ne]; linarith [hrn_sq]
          · field_simp [hrn_ne]; dsimp only [u1, u2]; linear_combination hdet1
          · field_simp [hrn_ne]; dsimp only [u1, u2]; ring
      obtain ⟨p, q, hpq1, heq1, heq2⟩ := hex_pq
      -- Check `(-q, p)` is automatically an eigenvector for `κ₂ = a + c - κ₁`!
      have heq3 : a * (-q) + b * p = κ₂ * (-q) := by
        have htr : κ₁ + κ₂ = a + c := by dsimp only [κ₁, κ₂]; ring
        linear_combination heq2 - q * htr
      have heq4 : b * (-q) + c * p = κ₂ * p := by
        have htr : κ₁ + κ₂ = a + c := by dsimp only [κ₁, κ₂]; ring
        linear_combination -heq1 + p * htr
      let d₁ : Fin 3 → ℝ := p • e₁ + q • e₂
      let d₂ : Fin 3 → ℝ := (-q) • e₁ + p • e₂
      refine ⟨d₁, d₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hexp : normSq3 d₁ = p ^ 2 * normSq3 e₁ + 2 * p * q * dot3 e₁ e₂ + q ^ 2 * normSq3 e₂ := by
          simp only [d₁, normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hexp, he1_u, he2_u, he12]; linarith
      · have hexp : normSq3 d₂ = (-q) ^ 2 * normSq3 e₁ + 2 * (-q) * p * dot3 e₁ e₂ + p ^ 2 * normSq3 e₂ := by
          simp only [d₂, normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hexp, he1_u, he2_u, he12]; linarith
      · have hexp : dot3 d₁ n₀ = p * dot3 e₁ n₀ + q * dot3 e₂ n₀ := by
          simp only [d₁, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hexp, he1_n, he2_n]; ring
      · have hexp : dot3 d₂ n₀ = (-q) * dot3 e₁ n₀ + p * dot3 e₂ n₀ := by
          simp only [d₂, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hexp, he1_n, he2_n]; ring
      · have hexp : dot3 d₁ d₂ = p * (-q) * normSq3 e₁ + (p * p + q * (-q)) * dot3 e₁ e₂ + q * p * normSq3 e₂ := by
          simp only [d₁, d₂, dot3, normSq3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
        rw [hexp, he1_u, he2_u, he12]; ring
      · rw [show W d₁ = p • W e₁ + q • W e₂ by rw [map_add, map_smul, map_smul], hWe1, hWe2]
        funext i; simp only [d₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc p * (a * e₁ i + b * e₂ i) + q * (b * e₁ i + c * e₂ i)
            = (a * p + b * q) * e₁ i + (b * p + c * q) * e₂ i := by ring
          _ = (κ₁ * p) * e₁ i + (κ₁ * q) * e₂ i := by rw [heq1, heq2]
          _ = κ₁ * (p * e₁ i + q * e₂ i) := by ring
      · rw [show W d₂ = (-q) • W e₁ + p • W e₂ by rw [map_add, map_smul, map_smul], hWe1, hWe2]
        funext i; simp only [d₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc -q * (a * e₁ i + b * e₂ i) + p * (b * e₁ i + c * e₂ i)
            = (a * (-q) + b * p) * e₁ i + (b * (-q) + c * p) * e₂ i := by ring
          _ = (κ₂ * (-q)) * e₁ i + (κ₂ * p) * e₂ i := by rw [heq3, heq4]
          _ = κ₂ * (-q * e₁ i + p * e₂ i) := by ring
  have hWu_le : dot3 (W (u x₀)) (u x₀) ≤ κ₂ * normSq3 (u x₀) := (hencl (u x₀) hu_tan).2
  have hns_nn : 0 ≤ normSq3 (u x₀) := normSq3_nonneg (u x₀)
  refine ⟨hflux, κ₁, κ₂, hκ_le, heig, hencl, ?_, ?_⟩
  · intro hα
    have hmul : κ₂ * normSq3 (u x₀) ≤ α * normSq3 (u x₀) := mul_le_mul_of_nonneg_right hα hns_nn
    linarith
  · intro hα
    have hmul : (2 * κ₂) * normSq3 (u x₀) ≤ α * normSq3 (u x₀) :=
      mul_le_mul_of_nonneg_right hα hns_nn
    refine ⟨by linarith, fun hslip => ?_⟩
    have hlaw := hslip_law hslip
    rw [hlaw]
    have hexp : dot3 ((2 : ℝ) • W (u x₀) - α • u x₀) (u x₀) =
        2 * dot3 (W (u x₀)) (u x₀) - α * normSq3 (u x₀) := by
      simp only [dot3, normSq3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hexp]
    linarith

/-- Triaxial Ellipsoid Rigidity & Korn-Kernel Elimination Theorem:
1. On any ellipsoid `E_a = {a₀ x₀² + a₁ x₁² + a₂ x₂² = 1}` (`a₀, a₁, a₂ > 0`), a solid-body
   rotation `u_Ω(x) = Ω × x` is everywhere tangent to `E_a` iff
   `(a₁ - a₂) Ω₀ = 0 ∧ (a₂ - a₀) Ω₁ = 0 ∧ (a₀ - a₁) Ω₂ = 0`.
2. Whenever `a₀, a₁, a₂` are pairwise distinct (any triaxial ellipsoid), ONLY `Ω = 0` is tangent
   to `E_a`, completely eliminating the `α = 0` Korn rigid-rotation kernel.
3. For every positive slip friction `α > 0`, NO nonzero rigid rotation satisfies the Navier-slip
   boundary condition `P_n(2 S n) + α u = 0` even on the unit sphere `S²`. -/
theorem triaxial_ellipsoid_korn_rigidity (a₀ a₁ a₂ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (Ω : Fin 3 → ℝ) :
    let φa : (Fin 3 → ℝ) → ℝ := fun x => a₀ * (x 0) ^ 2 + a₁ * (x 1) ^ 2 + a₂ * (x 2) ^ 2 - 1
    let uΩ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => crossProduct Ω x
    ((∀ x : Fin 3 → ℝ, φa x = 0 → dot3 (uΩ x) (grad3 φa x) = 0) ↔
      ((a₁ - a₂) * Ω 0 = 0 ∧ (a₂ - a₀) * Ω 1 = 0 ∧ (a₀ - a₁) * Ω 2 = 0)) ∧
    (a₀ ≠ a₁ → a₁ ≠ a₂ → a₂ ≠ a₀ →
      (∀ x : Fin 3 → ℝ, φa x = 0 → dot3 (uΩ x) (grad3 φa x) = 0) → Ω = 0) ∧
    (∀ α : ℝ, 0 < α →
      (∀ x₀ : Fin 3 → ℝ, normSq3 x₀ = 1 →
        (lerayProj x₀).mulVec ((2 • strainTensor uΩ x₀).mulVec x₀) + α • uΩ x₀ = 0) → Ω = 0) := by
  intro φa uΩ
  have hφa_hd : ∀ x : Fin 3 → ℝ,
      HasFDerivAt φa
        ((2 * a₀ * x 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
         (2 * a₁ * x 1) • ContinuousLinearMap.proj (R := ℝ) 1 +
         (2 * a₂ * x 2) • ContinuousLinearMap.proj (R := ℝ) 2) x := by
    intro x
    have hterm : ∀ (c : ℝ) (i : Fin 3),
        HasFDerivAt (fun y : Fin 3 → ℝ => c * (y i) ^ 2)
          ((2 * c * x i) • ContinuousLinearMap.proj (R := ℝ) i) x := by
      intro c i
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := x)
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x i) (x i) := by
        simpa [pow_one] using (hasDerivAt_id (x i)).fun_pow 2
      have h1 := (hsq.comp_hasFDerivAt x hp).const_mul c
      convert h1 using 1
      · rfl
      · rw [smul_smul]; congr 1; ring
    exact (((hterm a₀ 0).add (hterm a₁ 1)).add (hterm a₂ 2)).sub_const 1
  have hgrad_a : ∀ x : Fin 3 → ℝ, grad3 φa x = ![2 * a₀ * x 0, 2 * a₁ * x 1, 2 * a₂ * x 2] := by
    intro x; funext i
    simp only [grad3, (hφa_hd x).fderiv, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hdot_eval : ∀ x : Fin 3 → ℝ,
      dot3 (uΩ x) (grad3 φa x) =
        2 * ((a₂ - a₁) * Ω 0 * x 1 * x 2 + (a₀ - a₂) * Ω 1 * x 2 * x 0 + (a₁ - a₀) * Ω 2 * x 0 * x 1) := by
    intro x
    rw [hgrad_a x]
    simp only [uΩ, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hiff : (∀ x : Fin 3 → ℝ, φa x = 0 → dot3 (uΩ x) (grad3 φa x) = 0) ↔
      ((a₁ - a₂) * Ω 0 = 0 ∧ (a₂ - a₀) * Ω 1 = 0 ∧ (a₀ - a₁) * Ω 2 = 0) := by
    constructor
    · intro hall
      -- Test 3 explicit points on `E_a` in the three coordinate planes!
      have h0 : (a₁ - a₂) * Ω 0 = 0 := by
        let x : Fin 3 → ℝ := ![0, 1 / Real.sqrt (2 * a₁), 1 / Real.sqrt (2 * a₂)]
        have hx : φa x = 0 := by
          dsimp only [φa, x]
          have h1 : (1 / Real.sqrt (2 * a₁)) ^ 2 = 1 / (2 * a₁) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          have h2 : (1 / Real.sqrt (2 * a₂)) ^ 2 = 1 / (2 * a₂) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, h1, h2]
          field_simp [ne_of_gt ha₁, ne_of_gt ha₂]; ring
        have hd := hall x hx
        rw [hdot_eval x] at hd
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hd
        have hpos : 0 < (1 / Real.sqrt (2 * a₁)) * (1 / Real.sqrt (2 * a₂)) := by positivity
        nlinarith
      have h1 : (a₂ - a₀) * Ω 1 = 0 := by
        let x : Fin 3 → ℝ := ![1 / Real.sqrt (2 * a₀), 0, 1 / Real.sqrt (2 * a₂)]
        have hx : φa x = 0 := by
          dsimp only [φa, x]
          have h1 : (1 / Real.sqrt (2 * a₀)) ^ 2 = 1 / (2 * a₀) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          have h2 : (1 / Real.sqrt (2 * a₂)) ^ 2 = 1 / (2 * a₂) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, h1, h2]
          field_simp [ne_of_gt ha₀, ne_of_gt ha₂]; ring
        have hd := hall x hx
        rw [hdot_eval x] at hd
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hd
        have hpos : 0 < (1 / Real.sqrt (2 * a₂)) * (1 / Real.sqrt (2 * a₀)) := by positivity
        nlinarith
      have h2 : (a₀ - a₁) * Ω 2 = 0 := by
        let x : Fin 3 → ℝ := ![1 / Real.sqrt (2 * a₀), 1 / Real.sqrt (2 * a₁), 0]
        have hx : φa x = 0 := by
          dsimp only [φa, x]
          have h1 : (1 / Real.sqrt (2 * a₀)) ^ 2 = 1 / (2 * a₀) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          have h2 : (1 / Real.sqrt (2 * a₁)) ^ 2 = 1 / (2 * a₁) := by
            rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, h1, h2]
          field_simp [ne_of_gt ha₀, ne_of_gt ha₁]; ring
        have hd := hall x hx
        rw [hdot_eval x] at hd
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hd
        have hpos : 0 < (1 / Real.sqrt (2 * a₀)) * (1 / Real.sqrt (2 * a₁)) := by positivity
        nlinarith
      exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩ x _
      rw [hdot_eval x]
      have h0' : (a₂ - a₁) * Ω 0 = 0 := by linarith
      have h1' : (a₀ - a₂) * Ω 1 = 0 := by linarith
      have h2' : (a₁ - a₀) * Ω 2 = 0 := by linarith
      rw [h0', h1', h2']; ring
  refine ⟨hiff, ?_, ?_⟩
  · intro h01 h12 h20 hall
    obtain ⟨c0, c1, c2⟩ := hiff.mp hall
    have hΩ0 : Ω 0 = 0 := (mul_eq_zero.mp c0).resolve_left (sub_ne_zero.mpr h12)
    have hΩ1 : Ω 1 = 0 := (mul_eq_zero.mp c1).resolve_left (sub_ne_zero.mpr h20)
    have hΩ2 : Ω 2 = 0 := (mul_eq_zero.mp c2).resolve_left (sub_ne_zero.mpr h01)
    funext i; fin_cases i <;> assumption
  · intro α hα hslip
    have hu0 : ∀ x₀ : Fin 3 → ℝ, normSq3 x₀ = 1 → uΩ x₀ = 0 := by
      intro x₀ hx₀
      have hS0 := (sphere_weingarten_and_solid_body_swirl x₀ Ω hx₀).2.2.2.2.1
      have hcond := hslip x₀ hx₀
      rw [hS0, smul_zero, Matrix.zero_mulVec, Matrix.mulVec_zero, zero_add] at hcond
      exact (smul_eq_zero.mp hcond).resolve_left (ne_of_gt hα)
    have he0 := hu0 ![1, 0, 0] (by simp [normSq3, Fin.sum_univ_three])
    have he1 := hu0 ![0, 1, 0] (by simp [normSq3, Fin.sum_univ_three])
    have hΩ2 : Ω 2 = 0 := by
      have := congrFun he0 1
      simp [uΩ, crossProduct, LinearMap.mk₂_apply] at this; linarith
    have hΩ1 : Ω 1 = 0 := by
      have := congrFun he0 2
      simp [uΩ, crossProduct, LinearMap.mk₂_apply] at this; linarith
    have hΩ0 : Ω 0 = 0 := by
      have := congrFun he1 2
      simp [uΩ, crossProduct, LinearMap.mk₂_apply] at this; linarith
    funext i; fin_cases i <;> assumption

end MorpheusNS17
