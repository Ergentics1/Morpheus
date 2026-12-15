-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Tactic
public import MorpheusNS17.SpectralAlgebra

/-!
# Morpheus Paper #17 — First-Principles Curved Navier-Slip Vorticity (`MorpheusNS17.CurvedNavierSlip`)

Derives the curved-boundary Navier-slip vorticity identity directly from differential-geometric
boundary hypotheses using Mathlib4's Fréchet derivative (`fderiv` / `HasFDerivAt`) and Schwarz's
theorem (`ContDiffAt.isSymmSndFDerivAt`) — with ZERO assumed matrix relations between `Gᵀ n` and `W u`:
1. Given a `C²` level-set defining function `φ : (Fin 3 → ℝ) → ℝ` (`∂Ω = {φ = 0}`) with `∇φ(x₀) ≠ 0`,
   Gauss unit normal `n(x) = ∇φ(x) / ‖∇φ(x)‖`, Weingarten shape operator `W = fderiv ℝ n x₀`,
   and a differentiable velocity field `u` tangent to `∂Ω` along boundary curves:
   - derives `W(v) ⊥ n₀` and symmetry `⟨W v, w⟩ = ⟨v, W w⟩` on `T_{x₀} ∂Ω` via Schwarz symmetry;
   - derives `P_{n₀}(Gᵀ n₀) = -W(u(x₀))` by differentiating `⟨u(γ t), n(γ t)⟩ = 0`;
   - derives `P_{n₀}(2 S n₀) = -2 W(u(x₀)) + ω × n₀` and the Navier-slip boundary vorticity law
     `ω × n₀ = 2 W(u(x₀)) - α u(x₀)`.
2. Explicitly instantiates `φ(x) = ‖x‖² - 1` on `S²` with solid-body swirl `u(x) = Ω × x`,
   deriving `W = P_{x₀}`, `S ≡ 0`, `ω = 2 Ω`, and `ω × n₀ = 2 u(x₀)` (`NEG-NS3`).
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators Matrix

/-- Fréchet gradient `∇φ(x)` of a scalar field `φ : (Fin 3 → ℝ) → ℝ`. -/
noncomputable def grad3 (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ φ x (Pi.single i 1)

/-- Gauss unit normal field `n(x) = ∇φ(x) / ‖∇φ(x)‖` of a level set `{φ = 0}`. -/
noncomputable def gaussNormal (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / eucNorm (grad3 φ x)) • grad3 φ x

/-- Weingarten shape operator `W = D n(x₀)` (Fréchet derivative of the Gauss map). -/
noncomputable def weingartenMap (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  fderiv ℝ (gaussNormal φ) x

/-- Fréchet Jacobian matrix `(Du)_{ij} = ∂_j u_i(x)` of a 3D vector field `u`. -/
noncomputable def velGrad (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ u x (Pi.single j 1) i

/-- Symmetric rate-of-strain tensor `S = (1 / 2) (Du + (Du)ᵀ)`. -/
noncomputable def strainTensor (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (velGrad u x + (velGrad u x).transpose)

/-- Vorticity vector `ω = ∇ × u` extracted from the Fréchet Jacobian `velGrad u x`. -/
noncomputable def vorticity (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let G := velGrad u x
  ![G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1]

private lemma vec3_basis_decomp (v : Fin 3 → ℝ) :
    v = ∑ j : Fin 3, v j • Pi.single j (1 : ℝ) := by
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : (Fin 3 → ℝ) →L[ℝ] F) (v : Fin 3 → ℝ) :
    L v = ∑ j : Fin 3, v j • L (Pi.single j 1) := by
  conv_lhs => rw [vec3_basis_decomp v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => map_smul L (v j) _

private lemma fderiv_vec_eq_mulVec (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x v : Fin 3 → ℝ) :
    fderiv ℝ u x v = (velGrad u x).mulVec v := by
  funext i
  rw [clm_apply_basis (fderiv ℝ u x) v]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, velGrad]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma hasFDerivAt_dot3 {f g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {f' g' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => dot3 (f y) (g y))
      (∑ i : Fin 3,
        (g x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp f') +
         f x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp g'))) x := by
  have hterm : ∀ i : Fin 3,
      HasFDerivAt (fun y => f y i * g y i)
        (g x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp f') +
         f x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp g')) x := by
    intro i
    have hfi : HasFDerivAt (fun y => f y i) ((ContinuousLinearMap.proj (R := ℝ) i).comp f') x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := f x)).comp x hf
    have hgi : HasFDerivAt (fun y => g y i) ((ContinuousLinearMap.proj (R := ℝ) i).comp g') x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := g x)).comp x hg
    have hm := hfi.fun_mul hgi
    convert hm using 1
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) (fun i _ => hterm i)
  exact hsum

private lemma hasFDerivAt_dot3_apply {f g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    {f' g' : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)} (v : Fin 3 → ℝ) :
    (∑ i : Fin 3,
      (g x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp f') +
       f x i • ((ContinuousLinearMap.proj (R := ℝ) i).comp g'))) v =
      dot3 (f' v) (g x) + dot3 (f x) (g' v) := by
  simp [dot3, Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Continuous linear map extracting coordinate vector `(L e₀, L e₁, L e₂)` from a dual vector `L`. -/
private noncomputable def dualToVec3 : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))

private lemma dualToVec3_fderiv (φ : (Fin 3 → ℝ) → ℝ) :
    grad3 φ = fun x => dualToVec3 (fderiv ℝ φ x) := by
  funext x i
  rfl

/-- Exact Fréchet derivative of the Gauss map `gaussNormal φ` at a `C²` nondegenerate point `x₀`,
showing `W(v) = (1 / ‖∇φ‖) P_{n₀}(D(∇φ) v)` and deriving Weingarten symmetry via Schwarz's theorem. -/
private lemma hasFDerivAt_gaussNormal_and_weingarten_symm
    {φ : (Fin 3 → ℝ) → ℝ} {x₀ : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hg₀ : grad3 φ x₀ ≠ 0) :
    DifferentiableAt ℝ (gaussNormal φ) x₀ ∧
    (∀ v : Fin 3 → ℝ, dot3 (weingartenMap φ x₀ v) (gaussNormal φ x₀) = 0) ∧
    (∀ v w : Fin 3 → ℝ,
      dot3 v (gaussNormal φ x₀) = 0 → dot3 w (gaussNormal φ x₀) = 0 →
      dot3 (weingartenMap φ x₀ v) w = dot3 v (weingartenMap φ x₀ w)) := by
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ φ) x₀ :=
    (hφ.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hgrad_hd : HasFDerivAt (grad3 φ) (dualToVec3.comp (fderiv ℝ (fderiv ℝ φ) x₀)) x₀ := by
    rw [dualToVec3_fderiv]
    exact dualToVec3.hasFDerivAt.comp x₀ hfderiv_diff.hasFDerivAt
  let Dg : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := dualToVec3.comp (fderiv ℝ (fderiv ℝ φ) x₀)
  let g₀ : Fin 3 → ℝ := grad3 φ x₀
  let r₀ : ℝ := eucNorm g₀
  have hr₀_sq : r₀ ^ 2 = normSq3 g₀ := Real.sq_sqrt (normSq3_nonneg g₀)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hg₀)
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
  have hns_eq : (fun x => normSq3 (grad3 φ x)) = fun x => dot3 (grad3 φ x) (grad3 φ x) := by
    funext x; simp [normSq3, dot3, sq]
  have hns_hd := hasFDerivAt_dot3 hgrad_hd hgrad_hd
  rw [← hns_eq] at hns_hd
  have hinv_sqrt_real : HasDerivAt (fun t : ℝ => (1 : ℝ) / Real.sqrt t)
      (-(1 : ℝ) / (2 * r₀ ^ 3)) (normSq3 g₀) := by
    have hsq : HasDerivAt Real.sqrt (1 / (2 * r₀)) (normSq3 g₀) := by
      simpa [r₀, eucNorm] using Real.hasDerivAt_sqrt (ne_of_gt (normSq3_pos_of_ne_zero hg₀))
    have hinv := hsq.fun_inv hr₀_ne
    convert hinv using 1
    · funext t; rw [one_div]
    · change -(1 : ℝ) / (2 * r₀ ^ 3) = -(1 / (2 * r₀)) / r₀ ^ 2
      field_simp [hr₀_ne]
  have hscalar_hd := hinv_sqrt_real.comp_hasFDerivAt x₀ hns_hd
  have hgn_hd : HasFDerivAt (gaussNormal φ)
      ((1 / r₀) • Dg +
        ((-(1 : ℝ) / (2 * r₀ ^ 3)) •
          (∑ i : Fin 3,
            (g₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp Dg) +
             g₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp Dg)))).smulRight g₀) x₀ := by
    have := hscalar_hd.fun_smul hgrad_hd
    exact this
  have hW_eq : ∀ v : Fin 3 → ℝ,
      weingartenMap φ x₀ v = (-dot3 (Dg v) g₀ / r₀ ^ 3) • g₀ + (1 / r₀) • Dg v := by
    intro v
    have hf := hgn_hd.fderiv
    change fderiv ℝ (gaussNormal φ) x₀ v = _
    rw [hf]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    have hdot := hasFDerivAt_dot3_apply (f := grad3 φ) (g := grad3 φ) (x := x₀) (f' := Dg) (g' := Dg) v
    have hdot_sym : dot3 g₀ (Dg v) = dot3 (Dg v) g₀ := by
      simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hdot, hdot_sym]
    have hsc : -(1 : ℝ) / (2 * r₀ ^ 3) * (dot3 (Dg v) g₀ + dot3 (Dg v) g₀) =
        -dot3 (Dg v) g₀ / r₀ ^ 3 := by
      field_simp [hr₀_ne]; ring
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsc]; ring
  -- Schwarz symmetry: `dot3 (Dg v) w = dot3 v (Dg w)` for ALL `v, w : Fin 3 → ℝ`!
  have hsymm_raw : IsSymmSndFDerivAt ℝ φ x₀ := hφ.isSymmSndFDerivAt (by simp)
  have hDg_symm : ∀ v w : Fin 3 → ℝ, dot3 (Dg v) w = dot3 v (Dg w) := by
    intro v w
    have hlhs : dot3 (Dg v) w = fderiv ℝ (fderiv ℝ φ) x₀ v w := by
      rw [clm_apply_basis (fderiv ℝ (fderiv ℝ φ) x₀ v) w]
      simp only [dot3, Dg, dualToVec3, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hrhs : dot3 v (Dg w) = fderiv ℝ (fderiv ℝ φ) x₀ w v := by
      rw [clm_apply_basis (fderiv ℝ (fderiv ℝ φ) x₀ w) v]
      simp only [dot3, Dg, dualToVec3, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    rw [hlhs, hrhs]
    exact hsymm_raw v w
  have hgn_def : gaussNormal φ x₀ = (1 / r₀) • g₀ := rfl
  refine ⟨hgn_hd.differentiableAt, ?_, ?_⟩
  · intro v
    rw [hW_eq v, hgn_def]
    have hexp : dot3 ((-dot3 (Dg v) g₀ / r₀ ^ 3) • g₀ + (1 / r₀) • Dg v) ((1 / r₀) • g₀) =
        (-dot3 (Dg v) g₀ / r₀ ^ 3) * (1 / r₀) * normSq3 g₀ + (1 / r₀) * (1 / r₀) * dot3 (Dg v) g₀ := by
      simp only [dot3, normSq3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
      ring
    rw [hexp, ← hr₀_sq]
    field_simp [hr₀_ne]
    ring
  · intro v w hv hw
    rw [hW_eq v, hW_eq w]
    have hvg₀ : dot3 v g₀ = 0 := by
      rw [hgn_def] at hv
      have h1 : dot3 v ((1 / r₀) • g₀) = (1 / r₀) * dot3 v g₀ := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [h1] at hv
      have hinv_ne : (1 / r₀ : ℝ) ≠ 0 := one_div_ne_zero hr₀_ne
      exact (mul_eq_zero.mp hv).resolve_left hinv_ne
    have hwg₀ : dot3 g₀ w = 0 := by
      rw [hgn_def] at hw
      have h1 : dot3 w ((1 / r₀) • g₀) = (1 / r₀) * dot3 g₀ w := by
        simp only [dot3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
      rw [h1] at hw
      have hinv_ne : (1 / r₀ : ℝ) ≠ 0 := one_div_ne_zero hr₀_ne
      exact (mul_eq_zero.mp hw).resolve_left hinv_ne
    have hlhs : dot3 ((-dot3 (Dg v) g₀ / r₀ ^ 3) • g₀ + (1 / r₀) • Dg v) w =
        (-dot3 (Dg v) g₀ / r₀ ^ 3) * dot3 g₀ w + (1 / r₀) * dot3 (Dg v) w := by
      simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have hrhs : dot3 v ((-dot3 (Dg w) g₀ / r₀ ^ 3) • g₀ + (1 / r₀) • Dg w) =
        (-dot3 (Dg w) g₀ / r₀ ^ 3) * dot3 v g₀ + (1 / r₀) * dot3 v (Dg w) := by
      simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    rw [hlhs, hrhs, hwg₀, hvg₀, mul_zero, mul_zero, zero_add, zero_add, hDg_symm v w]

private lemma lerayProj_unit_apply {n w : Fin 3 → ℝ} (hn : normSq3 n = 1) (i : Fin 3) :
    ((lerayProj n).mulVec w) i = w i - n i * dot3 n w := by
  simp only [lerayProj, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, dot3, hn, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

private lemma crossProduct_dot3_right (a b : Fin 3 → ℝ) : dot3 b (crossProduct a b) = 0 := by
  simp only [dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- 1. First-principles differential-geometric derivation of the curved Navier-slip vorticity
boundary law (Theorem 6.1(2), Eq. 6.1): from a `C²` level-set boundary `{φ = 0}` with nonvanishing
gradient `∇φ(x₀) ≠ 0` and a differentiable velocity field `u` tangent to `{φ = 0}` along boundary
curves, derives:
- Weingarten normality `W(v) ⊥ n₀` and symmetry `⟨W v, w⟩ = ⟨v, W w⟩` on `T_{x₀} ∂Ω` (via Schwarz);
- tangential gradient-transpose identity `P_{n₀}(Gᵀ n₀) = -W(u(x₀))` (derived, never assumed);
- curved strain-vorticity boundary law `P_{n₀}(2 S n₀) = -2 W(u(x₀)) + ω × n₀`;
- Navier-slip vorticity boundary law `P_{n₀}(2 S n₀) + α u(x₀) = 0 → ω × n₀ = 2 W(u(x₀)) - α u(x₀)`. -/
theorem curved_navier_slip_weingarten_derived
    (φ : (Fin 3 → ℝ) → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ) (α : ℝ)
    (hφ : ContDiffAt ℝ 2 φ x₀) (hg₀ : grad3 φ x₀ ≠ 0)
    (hu_diff : DifferentiableAt ℝ u x₀)
    (hu_tan : dot3 (u x₀) (gaussNormal φ x₀) = 0)
    (hbdry : ∀ v : Fin 3 → ℝ, dot3 v (gaussNormal φ x₀) = 0 →
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = x₀ ∧ HasDerivAt γ v 0 ∧
        ∀ᶠ t in nhds (0 : ℝ), dot3 (u (γ t)) (gaussNormal φ (γ t)) = 0) :
    let n₀ := gaussNormal φ x₀
    let W := weingartenMap φ x₀
    let G := velGrad u x₀
    let S := strainTensor u x₀
    let ω := vorticity u x₀
    normSq3 n₀ = 1 ∧
    (∀ v : Fin 3 → ℝ, dot3 (W v) n₀ = 0) ∧
    (∀ v w : Fin 3 → ℝ, dot3 v n₀ = 0 → dot3 w n₀ = 0 → dot3 (W v) w = dot3 v (W w)) ∧
    (lerayProj n₀).mulVec (G.transpose.mulVec n₀) = -W (u x₀) ∧
    (lerayProj n₀).mulVec ((2 • S).mulVec n₀) = (-2 : ℝ) • W (u x₀) + crossProduct ω n₀ ∧
    ((lerayProj n₀).mulVec ((2 • S).mulVec n₀) + α • u x₀ = 0 →
      crossProduct ω n₀ = (2 : ℝ) • W (u x₀) - α • u x₀) := by
  have ⟨hgn_diff, hW_orth, hW_symm⟩ := hasFDerivAt_gaussNormal_and_weingarten_symm hφ hg₀
  let n₀ := gaussNormal φ x₀
  let W := weingartenMap φ x₀
  let G := velGrad u x₀
  let S := strainTensor u x₀
  let ω := vorticity u x₀
  have hr₀_pos : 0 < eucNorm (grad3 φ x₀) := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hg₀)
  have hr₀_ne : eucNorm (grad3 φ x₀) ≠ 0 := ne_of_gt hr₀_pos
  have hn₀_unit : normSq3 n₀ = 1 := by
    have hns : normSq3 ((1 / eucNorm (grad3 φ x₀)) • grad3 φ x₀) =
        (1 / eucNorm (grad3 φ x₀)) ^ 2 * normSq3 (grad3 φ x₀) := by
      simp only [normSq3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    change normSq3 ((1 / eucNorm (grad3 φ x₀)) • grad3 φ x₀) = 1
    rw [hns, ← Real.sq_sqrt (normSq3_nonneg (grad3 φ x₀))]
    change (1 / eucNorm (grad3 φ x₀)) ^ 2 * (eucNorm (grad3 φ x₀)) ^ 2 = 1
    field_simp [hr₀_ne]
  have hderiv_orth : ∀ v : Fin 3 → ℝ, dot3 v n₀ = 0 →
      dot3 v (G.transpose.mulVec n₀ + W (u x₀)) = 0 := by
    intro v hv
    obtain ⟨γ, hγ0, hγ_deriv, hγ_ev⟩ := hbdry v hv
    have hdot_fderiv := hasFDerivAt_dot3 hu_diff.hasFDerivAt hgn_diff.hasFDerivAt
    have hdot_fderiv' : HasFDerivAt (fun y => dot3 (u y) (gaussNormal φ y))
        (∑ i : Fin 3,
          (gaussNormal φ x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ u x₀)) +
           u x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ (gaussNormal φ) x₀)))) (γ 0) := by
      rwa [hγ0]
    have hcomp := hdot_fderiv'.comp_hasDerivAt (0 : ℝ) hγ_deriv
    have hconst0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
    have hzero : HasDerivAt (fun t => dot3 (u (γ t)) (gaussNormal φ (γ t))) 0 0 :=
      hconst0.congr_of_eventuallyEq hγ_ev
    have heq := hcomp.unique hzero
    rw [hasFDerivAt_dot3_apply (f := u) (g := gaussNormal φ) (x := x₀)
      (f' := fderiv ℝ u x₀) (g' := fderiv ℝ (gaussNormal φ) x₀) v] at heq
    have hGu : dot3 (fderiv ℝ u x₀ v) n₀ = dot3 v (G.transpose.mulVec n₀) := by
      rw [fderiv_vec_eq_mulVec u x₀ v]
      simp only [dot3, Matrix.mulVec, dotProduct, Matrix.transpose_apply, G, Fin.sum_univ_three]
      ring
    have hWu : dot3 (u x₀) (W v) = dot3 v (W (u x₀)) := by
      have h1 := hW_symm (u x₀) v hu_tan hv
      have hcomm : dot3 (W (u x₀)) v = dot3 v (W (u x₀)) := by
        simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← h1, hcomm]
    have hlin : dot3 v (G.transpose.mulVec n₀ + W (u x₀)) =
        dot3 v (G.transpose.mulVec n₀) + dot3 v (W (u x₀)) := by
      simp only [dot3, Pi.add_apply, Fin.sum_univ_three]; ring
    rw [hlin, ← hGu, ← hWu]
    exact heq
  have hPGt : (lerayProj n₀).mulVec (G.transpose.mulVec n₀) = -W (u x₀) := by
    let z : Fin 3 → ℝ := (lerayProj n₀).mulVec (G.transpose.mulVec n₀) + W (u x₀)
    have hPz_orth : dot3 ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) n₀ = 0 := by
      have h1 : dot3 ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) n₀ =
          dot3 (G.transpose.mulVec n₀) n₀ - normSq3 n₀ * dot3 n₀ (G.transpose.mulVec n₀) := by
        simp only [dot3, normSq3, lerayProj_unit_apply hn₀_unit, Fin.sum_univ_three]; ring
      have hcomm : dot3 (G.transpose.mulVec n₀) n₀ = dot3 n₀ (G.transpose.mulVec n₀) := by
        simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hn₀_unit, hcomm]; ring
    have hz_orth : dot3 z n₀ = 0 := by
      have hlin : dot3 z n₀ = dot3 ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) n₀ +
          dot3 (W (u x₀)) n₀ := by
        simp only [z, dot3, Pi.add_apply, Fin.sum_univ_three]; ring
      rw [hlin, hPz_orth, hW_orth (u x₀), add_zero]
    have hP_dot : dot3 z (G.transpose.mulVec n₀) =
        dot3 z ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) := by
      have hdiff : dot3 z ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) =
          dot3 z (G.transpose.mulVec n₀) - dot3 z n₀ * dot3 n₀ (G.transpose.mulVec n₀) := by
        simp only [dot3, lerayProj_unit_apply hn₀_unit, Fin.sum_univ_three]; ring
      rw [hdiff, hz_orth, zero_mul, sub_zero]
    have hz_norm : normSq3 z = 0 := by
      have hns : normSq3 z = dot3 z ((lerayProj n₀).mulVec (G.transpose.mulVec n₀)) +
          dot3 z (W (u x₀)) := by
        simp only [normSq3, dot3, z, Pi.add_apply, Fin.sum_univ_three]; ring
      rw [hns, ← hP_dot]
      have hlin : dot3 z (G.transpose.mulVec n₀) + dot3 z (W (u x₀)) =
          dot3 z (G.transpose.mulVec n₀ + W (u x₀)) := by
        simp only [dot3, Pi.add_apply, Fin.sum_univ_three]; ring
      rw [hlin]
      exact hderiv_orth z hz_orth
    have hz0 : z = 0 := by
      by_contra hne
      linarith [normSq3_pos_of_ne_zero hne]
    funext i
    have hi := congrFun hz0 i
    simp only [z, Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
    linarith
  have h2S_id : (2 • S).mulVec n₀ = 2 • G.transpose.mulVec n₀ + crossProduct ω n₀ := by
    funext i
    simp only [S, strainTensor, ω, vorticity, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;> ring
  have hP_cross : (lerayProj n₀).mulVec (crossProduct ω n₀) = crossProduct ω n₀ := by
    funext i
    rw [lerayProj_unit_apply hn₀_unit i, crossProduct_dot3_right ω n₀, mul_zero, sub_zero]
  have hP2S : (lerayProj n₀).mulVec ((2 • S).mulVec n₀) = (-2 : ℝ) • W (u x₀) + crossProduct ω n₀ := by
    rw [h2S_id, Matrix.mulVec_add, Matrix.mulVec_smul, hPGt, hP_cross, smul_neg]
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
    ring
  refine ⟨hn₀_unit, hW_orth, hW_symm, hPGt, hP2S, ?_⟩
  intro hslip
  rw [hP2S] at hslip
  funext i
  have hi := congrFun hslip i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Explicit continuous linear map for `x ↦ Ω × x` on `Fin 3 → ℝ`. -/
private noncomputable def crossCLM (Ω : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | 0 => Ω 1 • ContinuousLinearMap.proj (R := ℝ) 2 - Ω 2 • ContinuousLinearMap.proj (R := ℝ) 1
    | 1 => Ω 2 • ContinuousLinearMap.proj (R := ℝ) 0 - Ω 0 • ContinuousLinearMap.proj (R := ℝ) 2
    | 2 => Ω 0 • ContinuousLinearMap.proj (R := ℝ) 1 - Ω 1 • ContinuousLinearMap.proj (R := ℝ) 0

private lemma crossCLM_apply (Ω x : Fin 3 → ℝ) : crossCLM Ω x = crossProduct Ω x := by
  funext i
  match i with
  | 0 =>
    simp [crossCLM, crossProduct, LinearMap.mk₂_apply]
  | 1 =>
    simp [crossCLM, crossProduct, LinearMap.mk₂_apply]
  | 2 =>
    simp [crossCLM, crossProduct, LinearMap.mk₂_apply]

/-- 2. Explicit `S² = {‖x‖² - 1 = 0}` differential-geometric instantiation with solid-body swirl
`u(x) = Ω × x`: derives from `fderiv` that `gaussNormal = id` on `S²`, `weingartenMap = lerayProj x₀`
(the tangential identity), `u` satisfies the exact great-circle boundary tangency hypothesis,
strain vanishes identically `S(x₀) = 0`, `vorticity u x₀ = 2 Ω`, and `ω × n₀ = 2 u(x₀)`
(nonzero whenever `Ω × x₀ ≠ 0`, refuting the flat-wall formula `NEG-NS3`). -/
theorem sphere_weingarten_and_solid_body_swirl (x₀ Ω : Fin 3 → ℝ) (hx₀ : normSq3 x₀ = 1) :
    let φ : (Fin 3 → ℝ) → ℝ := fun x => normSq3 x - 1
    let u : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => crossProduct Ω x
    ContDiffAt ℝ 2 φ x₀ ∧
    gaussNormal φ x₀ = x₀ ∧
    (∀ v : Fin 3 → ℝ, weingartenMap φ x₀ v = (lerayProj x₀).mulVec v) ∧
    (∀ v : Fin 3 → ℝ, dot3 v x₀ = 0 →
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = x₀ ∧ HasDerivAt γ v 0 ∧
        ∀ t : ℝ, φ (γ t) = 0 ∧ dot3 (u (γ t)) (gaussNormal φ (γ t)) = 0) ∧
    strainTensor u x₀ = 0 ∧
    vorticity u x₀ = (2 : ℝ) • Ω ∧
    crossProduct (vorticity u x₀) (gaussNormal φ x₀) = (2 : ℝ) • u x₀ := by
  let φ : (Fin 3 → ℝ) → ℝ := fun x => normSq3 x - 1
  let u : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => crossProduct Ω x
  have hφ_cd : ContDiff ℝ 2 φ := by
    have hfun : φ = fun x : Fin 3 → ℝ => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 - 1 := by
      funext x; simp [φ, normSq3, Fin.sum_univ_three]
    rw [hfun]
    have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : Fin 3 → ℝ => (x i) ^ 2) := fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff (n := 2)).pow 2
    exact (((hc 0).add (hc 1)).add (hc 2)).sub contDiff_const
  have hφ_fderiv : ∀ x : Fin 3 → ℝ,
      HasFDerivAt φ (∑ i : Fin 3, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) i) x := by
    intro x
    have hfun : φ = fun y : Fin 3 → ℝ => (∑ i : Fin 3, (y i) ^ 2) - 1 := by
      funext y; simp [φ, normSq3]
    rw [hfun]
    have hterm : ∀ i : Fin 3, HasFDerivAt (fun y : Fin 3 → ℝ => (y i) ^ 2)
        ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) i) x := by
      intro i
      have hp := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x)
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x i) (x i) := by
        simpa [pow_one] using (hasDerivAt_id (x i)).fun_pow 2
      exact hsq.comp_hasFDerivAt x hp
    simpa using (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) (fun i _ => hterm i)).sub_const 1
  have hgrad_all : ∀ x : Fin 3 → ℝ, grad3 φ x = (2 : ℝ) • x := by
    intro x; funext i
    simp only [grad3, (hφ_fderiv x).fderiv, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    fin_cases i <;> simp
  have hgn_all : ∀ x : Fin 3 → ℝ, normSq3 x ≠ 0 → gaussNormal φ x = (1 / eucNorm x) • x := by
    intro x hx
    have hns : normSq3 ((2 : ℝ) • x) = 4 * normSq3 x := by
      simp only [normSq3, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
    have heuc : eucNorm ((2 : ℝ) • x) = 2 * eucNorm x := by
      rw [eucNorm, hns, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rfl
    unfold gaussNormal
    rw [hgrad_all x, heuc]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    have hx_ne : eucNorm x ≠ 0 := by
      intro h0
      have hsq := Real.sq_sqrt (normSq3_nonneg x)
      change (eucNorm x) ^ 2 = normSq3 x at hsq
      rw [h0, zero_pow (by norm_num)] at hsq
      exact hx hsq.symm
    field_simp [hx_ne]
  have hgn_x₀ : gaussNormal φ x₀ = x₀ := by
    rw [hgn_all x₀ (by rw [hx₀]; norm_num)]
    simp [eucNorm, hx₀]
  have hW_sphere : ∀ v : Fin 3 → ℝ, weingartenMap φ x₀ v = (lerayProj x₀).mulVec v := by
    have hgn_ev : gaussNormal φ =ᶠ[nhds x₀] fun x => (1 / eucNorm x) • x := by
      have hcont : Continuous normSq3 := by
        have hfun : normSq3 = fun x : Fin 3 → ℝ => (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
          funext x; simp [normSq3, Fin.sum_univ_three]
        rw [hfun]; fun_prop
      have hpos : 0 < normSq3 x₀ := by rw [hx₀]; norm_num
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hpos)] with x hx
      exact hgn_all x (ne_of_gt hx)
    have hid : HasFDerivAt (fun x : Fin 3 → ℝ => x) (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) x₀ :=
      hasFDerivAt_id x₀
    have hns_hd := hasFDerivAt_dot3 hid hid
    have hns_eq : normSq3 = fun x => dot3 x x := by funext x; simp [normSq3, dot3, sq]
    rw [← hns_eq] at hns_hd
    have hinv_sqrt : HasDerivAt (fun t : ℝ => (1 : ℝ) / Real.sqrt t) (-(1 / 2 : ℝ)) (normSq3 x₀) := by
      rw [hx₀]
      have hsq : HasDerivAt Real.sqrt (1 / 2 : ℝ) 1 := by
        simpa using Real.hasDerivAt_sqrt (by norm_num : (1 : ℝ) ≠ 0)
      have hinv := hsq.fun_inv (by simp : Real.sqrt 1 ≠ 0)
      convert hinv using 1
      · funext t; rw [one_div]
      · norm_num
    have hsc_hd := hinv_sqrt.comp_hasFDerivAt x₀ hns_hd
    have hprod_hd : HasFDerivAt (fun x : Fin 3 → ℝ => (1 / eucNorm x) • x)
        ((1 / eucNorm x₀) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ) +
          ((-(1 / 2 : ℝ)) •
            (∑ i : Fin 3,
              (x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) +
               x₀ i • ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)))))).smulRight x₀) x₀ :=
      hsc_hd.fun_smul hid
    have heq_fderiv : fderiv ℝ (gaussNormal φ) x₀ = fderiv ℝ (fun x => (1 / eucNorm x) • x) x₀ :=
      hgn_ev.fderiv_eq
    intro v
    change fderiv ℝ (gaussNormal φ) x₀ v = _
    rw [heq_fderiv, hprod_hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    have hdot := hasFDerivAt_dot3_apply (f := fun x => x) (g := fun x => x) (x := x₀)
      (f' := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (g' := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) v
    rw [hdot]
    have hcomm : dot3 v x₀ = dot3 x₀ v := by
      simp only [dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    funext i
    rw [lerayProj_unit_apply hx₀ i]
    simp only [eucNorm, hx₀, Real.sqrt_one, div_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.id_apply, hcomm]
    ring
  have hcurves : ∀ v : Fin 3 → ℝ, dot3 v x₀ = 0 →
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = x₀ ∧ HasDerivAt γ v 0 ∧
        ∀ t : ℝ, φ (γ t) = 0 ∧ dot3 (u (γ t)) (gaussNormal φ (γ t)) = 0 := by
    intro v hv
    by_cases hv0 : v = 0
    · refine ⟨fun _ => x₀, rfl, by simpa [hv0] using hasDerivAt_const (0 : ℝ) x₀, fun _ => ?_⟩
      refine ⟨by simp [φ, hx₀], ?_⟩
      rw [hgn_x₀]
      have hcomm : dot3 (u x₀) x₀ = dot3 x₀ (crossProduct Ω x₀) := by
        simp only [u, dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm, crossProduct_dot3_right]
    · let r := eucNorm v
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hv0)
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_sq : r ^ 2 = normSq3 v := Real.sq_sqrt (normSq3_nonneg v)
      let γ : ℝ → Fin 3 → ℝ := fun t => Real.cos (r * t) • x₀ + (Real.sin (r * t) / r) • v
      refine ⟨γ, ?_, ?_, ?_⟩
      · funext i; simp [γ]
      · have hcos : HasDerivAt (fun t : ℝ => Real.cos (r * t)) 0 0 := by
          have hlin : HasDerivAt (fun t : ℝ => r * t) r 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
          have hc := (Real.hasDerivAt_cos (r * 0)).comp (0 : ℝ) hlin
          have hfun : (Real.cos ∘ fun t : ℝ => r * t) = fun t => Real.cos (r * t) := rfl
          rw [hfun] at hc
          simpa using hc
        have hsin : HasDerivAt (fun t : ℝ => Real.sin (r * t) / r) 1 0 := by
          have hlin : HasDerivAt (fun t : ℝ => r * t) r 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
          have hs := ((Real.hasDerivAt_sin (r * 0)).comp (0 : ℝ) hlin).div_const r
          have hfun : ((Real.sin ∘ fun t : ℝ => r * t) / fun _ => r) = fun t => Real.sin (r * t) / r := rfl
          simpa [hr_ne] using hs
        have h1 : HasDerivAt (fun t : ℝ => Real.cos (r * t) • x₀) ((0 : ℝ) • x₀) 0 :=
          hcos.smul_const x₀
        have h2 : HasDerivAt (fun t : ℝ => (Real.sin (r * t) / r) • v) ((1 : ℝ) • v) 0 :=
          hsin.smul_const v
        have hadd := h1.fun_add h2
        simpa [γ] using hadd
      · intro t
        have hnsγ : normSq3 (γ t) = 1 := by
          have hexp : normSq3 (γ t) = (Real.cos (r * t)) ^ 2 * normSq3 x₀ +
              2 * Real.cos (r * t) * (Real.sin (r * t) / r) * dot3 v x₀ +
              (Real.sin (r * t) / r) ^ 2 * normSq3 v := by
            simp only [γ, normSq3, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
            ring
          rw [hexp, hx₀, hv, mul_one, mul_zero, add_zero, ← hr_sq]
          have h2 : (Real.sin (r * t) / r) ^ 2 * r ^ 2 = (Real.sin (r * t)) ^ 2 := by
            field_simp [hr_ne]
          rw [h2, Real.cos_sq_add_sin_sq]
        refine ⟨by simp [φ, hnsγ], ?_⟩
        rw [hgn_all (γ t) (by rw [hnsγ]; norm_num)]
        simp only [eucNorm, hnsγ, Real.sqrt_one, div_one, one_smul]
        have hcomm : dot3 (u (γ t)) (γ t) = dot3 (γ t) (crossProduct Ω (γ t)) := by
          simp only [u, dot3]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm, crossProduct_dot3_right]
  have hu_fderiv : fderiv ℝ u x₀ = crossCLM Ω := by
    have hfun : u = fun x => crossCLM Ω x := funext fun x => (crossCLM_apply Ω x).symm
    rw [hfun]
    exact (crossCLM Ω).hasFDerivAt.fderiv
  have hG_entry : ∀ i j : Fin 3, velGrad u x₀ i j = (crossProduct Ω (Pi.single j 1)) i := by
    intro i j
    simp only [velGrad, hu_fderiv, crossCLM_apply]
  have hS0 : strainTensor u x₀ = 0 := by
    ext i j
    simp only [strainTensor, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.zero_apply, smul_eq_mul, hG_entry]
    fin_cases i <;> fin_cases j <;>
      simp [crossProduct, LinearMap.mk₂_apply]
  have hω2 : vorticity u x₀ = (2 : ℝ) • Ω := by
    funext i
    simp only [vorticity, hG_entry, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [crossProduct, LinearMap.mk₂_apply] <;> ring
  have hcross2 : crossProduct (vorticity u x₀) (gaussNormal φ x₀) = (2 : ℝ) • u x₀ := by
    rw [hω2, hgn_x₀]
    funext i
    simp only [u, Pi.smul_apply, smul_eq_mul, crossProduct, LinearMap.mk₂_apply]
    fin_cases i <;> simp <;> ring
  exact ⟨hφ_cd.contDiffAt, hgn_x₀, hW_sphere, hcurves, hS0, hω2, hcross2⟩

end MorpheusNS17
