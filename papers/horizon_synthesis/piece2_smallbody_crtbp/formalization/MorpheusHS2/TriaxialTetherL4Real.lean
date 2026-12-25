-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Morpheus HS-II Real Analysis Core — Part 1 (Theorems 1–5)

Universal Lean `4.36.0` + Mathlib4 (`v4.36.0`) real-analysis, trigonometric (`Real.sin`,
`Real.cos`), radical (`Real.sqrt`), and `3×3` matrix-trace (`Matrix.trace`) theorems over
`ℝ` backing Sections 2.1–3.1 of *Triaxial Small-Body Gravity, Extended-Body CRTBP
Equilibria, Cislunar Halo Manifolds, and Bennu Touch-and-Go Guidance*
(`hexagon:2612.02569v1`).
-/

namespace MorpheusHS2

@[expose] public section

/-- Dimensionless second-degree spherical-harmonic gravitational potential bracket
    `W₂(φ, λ) = 1 - J₂ (R₀/r)² P₂(sin φ) + C₂₂ (R₀/r)² P₂₂(sin φ) cos(2λ)`. -/
public noncomputable def degreeTwoPotentialBracket (j2 c22 rhoSq phi lam : ℝ) : ℝ :=
  1 - j2 * rhoSq * ((3 * (Real.sin phi) ^ 2 - 1) / 2)
    + c22 * rhoSq * (3 * (1 - (Real.sin phi) ^ 2)) * Real.cos (2 * lam)

/-- Axis-aligned planar rigid-body quadrupole Hessian perturbation `δU^{(2)}` at the
    equilateral `L₄` libration point (`(Δx², Δy²) = (1/4, 3/4)`, `J_{zz} = 0`). -/
public noncomputable def l4AxisQuadrupoleHessian (jxx jyy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-111 * jxx + 123 * jyy) / 32, 0, 0;
     0, (123 * jxx + 9 * jyy) / 32, 0;
     0, 0, (-12 * jxx - 132 * jyy) / 32]

/-- Theorem 1 (HS-II §2.1 & Ex. 2.2): Evaluating the trigonometric second-degree
    spherical-harmonic potential at `(φ, λ) = (0, 0)` turns `-J₂ P₂(0)` into `+J₂/2`
    (`W₂ = 1 + (3 C₂₂ + J₂/2)(R₀/r)²`, strictly reinforcing ellipticity for `J₂ > 0`),
    and Kaula `4π`-unnormalization (`√5`, `√(5/12)`) of Scheeres et al. (2016, Table 3)
    certifies `c_eq ∈ (0.030846, 0.030847)` over `ℝ`. -/
public theorem hs2_triaxial_equatorial_reinforcement_and_kaula_real
    (j2 c22 rhoSq : ℝ) :
    (degreeTwoPotentialBracket j2 c22 rhoSq 0 0 = 1 + (3 * c22 + j2 / 2) * rhoSq)
    ∧ (0 < j2 → 3 * c22 < 3 * c22 + j2 / 2)
    ∧ ((30846 : ℝ) / 1000000
        < 3 * (Real.sqrt (5 / 12) * ((5819 : ℝ) / 1000000))
            + (Real.sqrt 5 * ((17511 : ℝ) / 1000000)) / 2
      ∧ 3 * (Real.sqrt (5 / 12) * ((5819 : ℝ) / 1000000))
            + (Real.sqrt 5 * ((17511 : ℝ) / 1000000)) / 2
        < (30847 : ℝ) / 1000000) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold degreeTwoPotentialBracket
    rw [Real.sin_zero, mul_zero, Real.cos_zero]
    ring
  · intro hj2
    linarith
  · have hs5_sq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs5_nn : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hs512_sq : Real.sqrt (5 / 12) ^ 2 = (5 / 12 : ℝ) := Real.sq_sqrt (by norm_num)
    have hs512_nn : (0 : ℝ) ≤ Real.sqrt (5 / 12) := Real.sqrt_nonneg (5 / 12)
    have hj2_lo : (39155786 : ℝ) / 1000000000 < Real.sqrt 5 * ((17511 : ℝ) / 1000000) := by
      nlinarith
    have hj2_hi : Real.sqrt 5 * ((17511 : ℝ) / 1000000) < (39155787 : ℝ) / 1000000000 := by
      nlinarith
    have hc22_lo : (3756148 : ℝ) / 1000000000 < Real.sqrt (5 / 12) * ((5819 : ℝ) / 1000000) := by
      nlinarith
    have hc22_hi : Real.sqrt (5 / 12) * ((5819 : ℝ) / 1000000) < (3756149 : ℝ) / 1000000000 := by
      nlinarith
    exact ⟨by linarith, by linarith⟩

/-- Theorem 2 (HS-II §2.1): Universal real-valued three-mass collinear monopole tidal
    acceleration contrast `(1/3)[μ/(r - L)² + μ/r² + μ/(r + L)²] - μ/r²` over `0 < L < r`
    and `0 < μ`, proving exact closed-form factorization and strict positivity. -/
public theorem hs2_collinear_triad_tidal_contrast_real
    (mu r L : ℝ) (hmu : 0 < mu) (hL : 0 < L) (hltr : L < r) :
    ((mu / (r - L) ^ 2 + mu / r ^ 2 + mu / (r + L) ^ 2) / 3 - mu / r ^ 2
      = (mu / r ^ 2) * (2 * (L / r) ^ 2 * (3 - (L / r) ^ 2) / (3 * (1 - (L / r) ^ 2) ^ 2)))
    ∧ (0 < (mu / (r - L) ^ 2 + mu / r ^ 2 + mu / (r + L) ^ 2) / 3 - mu / r ^ 2) := by
  have hr : 0 < r := lt_trans hL hltr
  have hrmL : 0 < r - L := sub_pos.mpr hltr
  have hrpL : 0 < r + L := add_pos hr hL
  have h1m : 0 < 1 - (L / r) ^ 2 := by
    have hdiv : L / r < 1 := (div_lt_one hr).mpr hltr
    have hdiv_pos : 0 < L / r := div_pos hL hr
    nlinarith
  have h3m : 0 < 3 - (L / r) ^ 2 := by linarith
  have hEq :
      (mu / (r - L) ^ 2 + mu / r ^ 2 + mu / (r + L) ^ 2) / 3 - mu / r ^ 2
      = (mu / r ^ 2) * (2 * (L / r) ^ 2 * (3 - (L / r) ^ 2) / (3 * (1 - (L / r) ^ 2) ^ 2)) := by
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hrmL_ne : r - L ≠ 0 := ne_of_gt hrmL
    have hrpL_ne : r + L ≠ 0 := ne_of_gt hrpL
    have h1m_eq : 1 - (L / r) ^ 2 = (r - L) * (r + L) / r ^ 2 := by
      field_simp
      ring
    have h3m_eq : 3 - (L / r) ^ 2 = (3 * r ^ 2 - L ^ 2) / r ^ 2 := by
      field_simp
    rw [h1m_eq, h3m_eq]
    field_simp
    ring
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have hdiv_pos : 0 < L / r := div_pos hL hr
  positivity

/-- Theorem 3 (HS-II §2.2, Thms 2.3–2.4): Equilateral `120°` arm geometry over `ℝ`,
    four-body planar barycentric parallel-axis inertia ratio `1 - (4/3)d + (7/12)d² ≥ 5/21`,
    and universal post-jam torque-free tension sign inversion across `0 < |d| ≤ 1/4`. -/
public theorem hs2_four_body_barycentric_inertia_and_tension_inversion_real (d : ℝ) :
    ((-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1)
    ∧ (((1 - d / 4) ^ 2
          + 2 * ((-(1 - d) / 2 - d / 4) ^ 2 + ((1 - d) * Real.sqrt 3 / 2) ^ 2)
          + (0 - d / 4) ^ 2) / 3
        = 1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2)
    ∧ ((5 : ℝ) / 21 ≤ 1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2)
    ∧ (0 < d → d ≤ 1 / 4 →
        1 < (1 - d / 4) / (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2
        ∧ 1 < (1 - (7 / 8 : ℝ) * d) / (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2)
    ∧ (-1 / 4 ≤ d → d < 0 →
        (1 - d / 4) / (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2 < 1
        ∧ (1 - (7 / 8 : ℝ) * d) / (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2 < 1) := by
  have hs3 : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs3_div : (Real.sqrt 3 / 2) ^ 2 = (3 / 4 : ℝ) := by
    rw [div_pow, hs3]
    norm_num
  have hunit : (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    rw [hs3_div]
    norm_num
  have hinertia :
      ((1 - d / 4) ^ 2
        + 2 * ((-(1 - d) / 2 - d / 4) ^ 2 + ((1 - d) * Real.sqrt 3 / 2) ^ 2)
        + (0 - d / 4) ^ 2) / 3
      = 1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2 := by
    have hscaled : ((1 - d) * Real.sqrt 3 / 2) ^ 2 = (1 - d) ^ 2 * (3 / 4 : ℝ) := by
      calc ((1 - d) * Real.sqrt 3 / 2) ^ 2
          = (1 - d) ^ 2 * (Real.sqrt 3 / 2) ^ 2 := by ring
        _ = (1 - d) ^ 2 * (3 / 4 : ℝ) := by rw [hs3_div]
    rw [hscaled]
    ring
  have hlb : (5 : ℝ) / 21 ≤ 1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2 := by
    have hsq : (0 : ℝ) ≤ (7 / 12 : ℝ) * (d - 8 / 7) ^ 2 := by positivity
    linarith
  have hIpos : 0 < (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2 := by
    have hI : 0 < 1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2 := by linarith
    positivity
  have hfac3 :
      (1 - d / 4) - (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2
      = d * ((29 / 12 : ℝ) - (53 / 18 : ℝ) * d + (14 / 9 : ℝ) * d ^ 2 - (49 / 144 : ℝ) * d ^ 3) := by
    ring
  have hfac12 :
      (1 - (7 / 8 : ℝ) * d) - (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2
      = d * ((43 / 24 : ℝ) - (53 / 18 : ℝ) * d + (14 / 9 : ℝ) * d ^ 2 - (49 / 144 : ℝ) * d ^ 3) := by
    ring
  refine ⟨hunit, hinertia, hlb, ?_, ?_⟩
  · intro hd0 hd14
    have hpoly12 :
        0 < (43 / 24 : ℝ) - (53 / 18 : ℝ) * d + (14 / 9 : ℝ) * d ^ 2 - (49 / 144 : ℝ) * d ^ 3 := by
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have hd3 : d ^ 3 ≤ (1 / 4 : ℝ) * d ^ 2 := by nlinarith
      nlinarith
    have hpoly3 :
        0 < (29 / 12 : ℝ) - (53 / 18 : ℝ) * d + (14 / 9 : ℝ) * d ^ 2 - (49 / 144 : ℝ) * d ^ 3 := by
      linarith
    refine ⟨(one_lt_div hIpos).mpr ?_, (one_lt_div hIpos).mpr ?_⟩
    · nlinarith [hfac3]
    · nlinarith [hfac12]
  · intro hdm14 hd0
    have hpoly12 :
        0 < (43 / 24 : ℝ) - (53 / 18 : ℝ) * d + (14 / 9 : ℝ) * d ^ 2 - (49 / 144 : ℝ) * d ^ 3 := by
      have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
      have hd3 : 0 ≤ -d ^ 3 := by nlinarith
      nlinarith
    have hpoly3 :
        0 < (29 / 12 : ℝ) - (53 / 18 : ℝ) * d + (14 / 9 : ℝ) * d ^ 2 - (49 / 144 : ℝ) * d ^ 3 := by
      linarith
    refine ⟨(div_lt_one hIpos).mpr ?_, (div_lt_one hIpos).mpr ?_⟩
    · nlinarith [hfac3]
    · nlinarith [hfac12]

/-- Theorem 4 (HS-II §3.1, Thm 3.1): Planar CRTBP `L₄` secular discriminant over `ℝ`
    with exact `4 k_s²` cancellation and exact Gascheau–Routh root characterization
    `1 - 27 μ(1 - μ) > 0 ↔ μ < (1 - √(23/27))/2` on `μ < 1/2` with `μ_R ∈ (0, 1/2)`. -/
public theorem hs2_crtbp_l4_stiffness_discriminant_and_routh_real (mu ks : ℝ) :
    ((1 + 2 * ks) ^ 2 - 4 * ((3 / 4 - ks) * (9 / 4 - ks) - (27 / 16 : ℝ) * (1 - 2 * mu) ^ 2)
      = 1 + 16 * ks - 27 * mu * (1 - mu))
    ∧ (mu < 1 / 2 →
        (0 < 1 - 27 * mu * (1 - mu) ↔ mu < (1 - Real.sqrt (23 / 27)) / 2))
    ∧ (0 < (1 - Real.sqrt (23 / 27)) / 2 ∧ (1 - Real.sqrt (23 / 27)) / 2 < 1 / 2) := by
  have hs_sq : Real.sqrt (23 / 27) ^ 2 = (23 / 27 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs_pos : (0 : ℝ) < Real.sqrt (23 / 27) := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt_one : Real.sqrt (23 / 27) < 1 := by nlinarith
  refine ⟨by ring, ?_, ⟨by linarith, by linarith⟩⟩
  intro hmuHalf
  have hfac :
      1 - 27 * mu * (1 - mu)
      = 27 * ((1 / 2 - mu) - Real.sqrt (23 / 27) / 2)
          * ((1 / 2 - mu) + Real.sqrt (23 / 27) / 2) := by
    nlinarith [hs_sq]
  have hsum_pos : 0 < (1 / 2 - mu) + Real.sqrt (23 / 27) / 2 := by linarith
  rw [hfac]
  constructor
  · intro hpos
    nlinarith
  · intro hlt
    have hdiff_pos : 0 < (1 / 2 - mu) - Real.sqrt (23 / 27) / 2 := by linarith
    positivity

/-- Theorem 5 (HS-II §3.1, Thm 3.2): Exact `3×3` `Matrix.trace` Laplace tracelessness
    of the `L₄` quadrupole Hessian, `11 : 1` diagonal anisotropy under equal in-plane
    moments (`J_{xx} = J_{yy}`), universal axis-aligned `y`-destabilization and
    equal-diagonal destabilization (`+84/19 J_{xx}`), and closed-form off-diagonal
    coupling `(15√3 / 8)(1 - 2μ) J₀` over `ℝ`. -/
public theorem hs2_crtbp_l4_quadrupole_hessian_trace_and_anisotropy_real
    (jxx jyy mu : ℝ) :
    (Matrix.trace (l4AxisQuadrupoleHessian jxx jyy) = 0)
    ∧ (jxx = jyy →
        l4AxisQuadrupoleHessian jxx jyy 1 1 = 11 * l4AxisQuadrupoleHessian jxx jyy 0 0)
    ∧ (0 ≤ jxx → 0 ≤ jyy → 0 < jxx + jyy →
        0 < l4AxisQuadrupoleHessian jxx jyy 1 1)
    ∧ (0 < jxx → 19 * jyy = 39 * jxx →
        l4AxisQuadrupoleHessian jxx jyy 0 0 = l4AxisQuadrupoleHessian jxx jyy 1 1
        ∧ 0 < l4AxisQuadrupoleHessian jxx jyy 0 0)
    ∧ ((1 - mu) * (((75 * Real.sqrt 3 / 16) - (135 * Real.sqrt 3 / 16)) * (-jxx / 2))
        + mu * (((-75 * Real.sqrt 3 / 16) + (135 * Real.sqrt 3 / 16)) * (-jxx / 2))
        = (15 * Real.sqrt 3 / 8) * (1 - 2 * mu) * jxx) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [l4AxisQuadrupoleHessian, Matrix.trace, Fin.sum_univ_three]
    ring
  · intro heq
    subst heq
    simp [l4AxisQuadrupoleHessian]
    ring
  · intro hx hy hsum
    simp [l4AxisQuadrupoleHessian]
    linarith
  · intro hx heq
    simp [l4AxisQuadrupoleHessian]
    exact ⟨by linarith, by linarith⟩
  · ring

end

end MorpheusHS2
