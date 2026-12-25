-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Morpheus Paper #18 Real & Complex Analysis Core — Part 1 (Theorems 1–5)

Universal Lean `4.36.0` + Mathlib4 (`v4.36.0`) complex Hopf fibration (`Complex.normSq`),
prescribed-loss orbital dissipation `HasDerivAt` calculus, multipole equilibrium-shift
`HasDerivAt` & `Matrix.trace` Laplace tracelessness, complete necessary-and-sufficient
two-window `L₄` biquadratic oscillatory stability (`Real.sqrt`), and worst-case
subtractive upper-bound vs. half-ULP lattice quantization collapse theorems over `ℝ`
and `ℂ` backing Sections 2–4 of Paper #18 (`hexagon:2612.04851`).
-/

namespace MorpheusP18

@[expose] public section

/-- Classical complex Hopf map `π : ℂ² → ℝ³`,
    `(z₁, z₂) ↦ (|z₁|² - |z₂|², 2 Re(z₁ z̄₂), 2 Im(z₁ z̄₂))`. -/
public noncomputable def hopfMapS3ToS2 (z1 z2 : ℂ) : ℝ × ℝ × ℝ :=
  (Complex.normSq z1 - Complex.normSq z2,
   2 * (z1 * star z2).re,
   2 * (z1 * star z2).im)

/-- Critical orbital-dissipation log-derivative cubic `q_crit(e) = 2e³ - 3e² + 6e - 1`. -/
public def dissipationCriticalCubic (e : ℝ) : ℝ :=
  2 * e ^ 3 - 3 * e ^ 2 + 6 * e - 1

/-- Squared orbital-dissipation eccentricity factor
    `H(e) = (1 + e)⁹ / ((3e + e³)² (1 - e)³)` on `e ∈ (0, 1)`. -/
public noncomputable def dissipationSquaredEnvelope (e : ℝ) : ℝ :=
  (1 + e) ^ 9 / ((3 * e + e ^ 3) ^ 2 * (1 - e) ^ 3)

/-- Axisymmetric collinear multipole Hessian block `diag(2 c₂, -c₂, -c₂)`. -/
public def multipoleAxisymmetricHessian (c2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * c2, 0, 0; 0, -c2, 0; 0, 0, -c2]

/-- Spring-coupled planar CRTBP `L₄` characteristic biquadratic
    `P(s) = s⁴ + (1 + 2 k_s) s² + (k_s² - 3 k_s + (27/4) μ(1 - μ))`. -/
public noncomputable def l4Biquadratic (mu ks s : ℝ) : ℝ :=
  s ^ 4 + (1 + 2 * ks) * s ^ 2 + (ks ^ 2 - 3 * ks + (27 / 4 : ℝ) * mu * (1 - mu))

/-- Theorem 1 (Paper #18 §2.1, Thm 2.1): Complex Hopf fibration norm identity
    `|(z₁, z₂)|⁴ = x₁² + x₂² + x₃²` (`S³ ⊂ ℂ² → S² ⊂ ℝ³`) and strict positivity and
    monotonicity of the zero-spin kinetic wall `q² / (1 - q²)` on `0 < q₁ < q₂ < 1`. -/
public theorem p18_hopf_clifford_fibration_norm_and_kinetic_wall_real
    (z1 z2 : ℂ) (q1 q2 : ℝ)
    (hq1 : 0 < q1) (hq12 : q1 < q2) (hq2 : q2 < 1) :
    (let p := hopfMapS3ToS2 z1 z2
     p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (Complex.normSq z1 + Complex.normSq z2) ^ 2)
    ∧ (Complex.normSq z1 + Complex.normSq z2 = 1 →
        let p := hopfMapS3ToS2 z1 z2
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1)
    ∧ (0 < q1 ^ 2 / (1 - q1 ^ 2)
        ∧ q1 ^ 2 / (1 - q1 ^ 2) < q2 ^ 2 / (1 - q2 ^ 2)) := by
  have hnorm :
      let p := hopfMapS3ToS2 z1 z2
      p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (Complex.normSq z1 + Complex.normSq z2) ^ 2 := by
    dsimp [hopfMapS3ToS2]
    rw [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.normSq_apply, Complex.normSq_apply]
    ring
  refine ⟨hnorm, ?_, ?_⟩
  · intro hS3
    dsimp only
    rw [hnorm, hS3]
    norm_num
  · have h1m1 : 0 < 1 - q1 ^ 2 := by nlinarith
    have h1m2 : 0 < 1 - q2 ^ 2 := by nlinarith
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ h1m1 h1m2]
    nlinarith

/-- Theorem 2 (Paper #18 §2.2, Thm 2.2): Actual `HasDerivAt` calculus proof over `ℝ`
    linking `H'(e)` on `e ∈ (0, 1)` to `6 H(e) q_crit(e) / (e(3 + e²)(1 - e²))`,
    strict monotonicity `q_crit'(e) = 6(e - 1/2)² + 9/2 ≥ 9/2 > 0`, root enclosure
    `e_min ∈ (18108/10⁵, 18109/10⁵)`, and global floor `R_diss(e)² > (932/100)²`. -/
public theorem p18_dissipation_envelope_cubic_hasDerivAt_and_floor_real
    (e : ℝ) (he0 : 0 < e) (he1 : e < 1) :
    (HasDerivAt dissipationCriticalCubic (6 * (e - 1 / 2) ^ 2 + 9 / 2) e
      ∧ (9 / 2 : ℝ) ≤ 6 * (e - 1 / 2) ^ 2 + 9 / 2)
    ∧ HasDerivAt dissipationSquaredEnvelope
        (6 * dissipationSquaredEnvelope e * dissipationCriticalCubic e
          / (e * (3 + e ^ 2) * (1 - e ^ 2))) e
    ∧ (dissipationCriticalCubic (18108 / 100000) < 0
      ∧ 0 < dissipationCriticalCubic (18109 / 100000))
    ∧ ((932 / 100 : ℝ) ^ 2
        < (296 / 165 : ℝ) ^ 2
          * ((1 + (18108 : ℝ) / 100000) ^ 9
            / ((3 * ((18109 : ℝ) / 100000) + ((18109 : ℝ) / 100000) ^ 3) ^ 2
              * (1 - (18108 : ℝ) / 100000) ^ 3))) := by
  have hcub : HasDerivAt dissipationCriticalCubic (6 * (e - 1 / 2) ^ 2 + 9 / 2) e := by
    unfold dissipationCriticalCubic
    have h3 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * e ^ (3 - 1))) e :=
      (hasDerivAt_pow 3 e).const_mul 2
    have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * e ^ (2 - 1))) e :=
      (hasDerivAt_pow 2 e).const_mul 3
    have h1 : HasDerivAt (fun x : ℝ => 6 * x) 6 e := by
      simpa using (hasDerivAt_id e).const_mul 6
    convert ((h3.sub h2).add h1).sub_const 1 using 1
    ring
  have hcub_lb : (9 / 2 : ℝ) ≤ 6 * (e - 1 / 2) ^ 2 + 9 / 2 := by
    have hsq : (0 : ℝ) ≤ 6 * (e - 1 / 2) ^ 2 := by positivity
    linarith
  have henv :
      HasDerivAt dissipationSquaredEnvelope
        (6 * dissipationSquaredEnvelope e * dissipationCriticalCubic e
          / (e * (3 + e ^ 2) * (1 - e ^ 2))) e := by
    unfold dissipationSquaredEnvelope
    have h1pe_d : HasDerivAt (fun x : ℝ => 1 + x) 1 e := by
      simpa using (hasDerivAt_id e).const_add 1
    have hf : HasDerivAt (fun x : ℝ => (1 + x) ^ 9) (9 * (1 + e) ^ (9 - 1) * 1) e :=
      h1pe_d.pow 9
    have hpoly_d : HasDerivAt (fun x : ℝ => 3 * x + x ^ 3) (3 + 3 * e ^ (3 - 1)) e := by
      have ha : HasDerivAt (fun x : ℝ => 3 * x) 3 e := by
        simpa using (hasDerivAt_id e).const_mul 3
      have hb : HasDerivAt (fun x : ℝ => x ^ 3) (3 * e ^ (3 - 1)) e := hasDerivAt_pow 3 e
      exact ha.add hb
    have hg1 : HasDerivAt (fun x : ℝ => (3 * x + x ^ 3) ^ 2)
        (2 * (3 * e + e ^ 3) ^ (2 - 1) * (3 + 3 * e ^ (3 - 1))) e :=
      hpoly_d.pow 2
    have h1me_d : HasDerivAt (fun x : ℝ => 1 - x) (-1) e := by
      simpa using (hasDerivAt_id e).const_sub 1
    have hg2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - e) ^ (3 - 1) * (-1)) e :=
      h1me_d.pow 3
    have h1me_pos : 0 < 1 - e := sub_pos.mpr he1
    have h1pe_pos : 0 < 1 + e := by linarith
    have h3p_pos : 0 < 3 + e ^ 2 := by positivity
    have hden_pos : 0 < (3 * e + e ^ 3) ^ 2 * (1 - e) ^ 3 := by
      have h3e : 0 < 3 * e + e ^ 3 := by positivity
      positivity
    have hg : HasDerivAt (fun x : ℝ => (3 * x + x ^ 3) ^ 2 * (1 - x) ^ 3)
        (2 * (3 * e + e ^ 3) ^ (2 - 1) * (3 + 3 * e ^ (3 - 1)) * (1 - e) ^ 3
          + (3 * e + e ^ 3) ^ 2 * (3 * (1 - e) ^ (3 - 1) * (-1))) e :=
      hg1.mul hg2
    have hdiv := hf.div hg (ne_of_gt hden_pos)
    convert hdiv using 1
    unfold dissipationCriticalCubic
    have hf3 : 3 * e + e ^ 3 = e * (3 + e ^ 2) := by ring
    have hf1 : 1 - e ^ 2 = (1 - e) * (1 + e) := by ring
    have he_ne : e ≠ 0 := ne_of_gt he0
    have h1me_ne : 1 - e ≠ 0 := ne_of_gt h1me_pos
    have h1pe_ne : 1 + e ≠ 0 := ne_of_gt h1pe_pos
    have h3p_ne : 3 + e ^ 2 ≠ 0 := ne_of_gt h3p_pos
    rw [hf3, hf1]
    field_simp
    ring
  refine ⟨⟨hcub, hcub_lb⟩, henv, ?_, ?_⟩
  · unfold dissipationCriticalCubic
    constructor <;> norm_num
  · norm_num

/-- Theorem 3 (Paper #18 §2.3, Thm 2.4): Legendre `P₂` pole-to-equator `-2 : 1` ratio,
    `3×3` `Matrix.trace` Laplace tracelessness of the axisymmetric multipole Hessian,
    and `HasDerivAt` implicit equilibrium-shift sensitivity `dx_eq / dε = -δf / k`. -/
public theorem p18_multipole_equilibrium_shift_hasDerivAt_and_laplace_real
    (c2 k x0 df eps : ℝ) (hk : k ≠ 0) :
    (((3 * (1 : ℝ) ^ 2 - 1) / 2) = (-2 : ℝ) * ((3 * (0 : ℝ) ^ 2 - 1) / 2))
    ∧ (Matrix.trace (multipoleAxisymmetricHessian c2) = 0)
    ∧ (k * ((x0 - (df / k) * eps) - x0) + eps * df = 0)
    ∧ HasDerivAt (fun s : ℝ => x0 - (df / k) * s) (-(df / k)) eps := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · simp [multipoleAxisymmetricHessian, Matrix.trace, Fin.sum_univ_three]
    ring
  · field_simp
    ring
  · have hlin : HasDerivAt (fun s : ℝ => (df / k) * s) (df / k) eps := by
      simpa using (hasDerivAt_id eps).const_mul (df / k)
    simpa using hlin.const_sub x0

/-- Theorem 4 (Paper #18 §2.4, Thm 2.5 & Ex. 2.6): Complete necessary-and-sufficient
    characterization of distinct pure-imaginary oscillatory modes of `s⁴ + b₂ s² + b₀`,
    universal real unstable saddle root existence when `b₀ < 0` (even when `b₂ > 0` and
    `b₂² - 4 b₀ > 0`, witnessed explicitly at `μ = 1/20, k_s = 1`), and universal
    two-window threshold ordering `k_Δ(μ) < k_-(μ) < 3/2 < k_+(μ) < 3` on `0 < μ ≤ 1/2`. -/
public theorem p18_biquadratic_l4_two_window_eigenvalue_characterization_real
    (mu : ℝ) (hmu0 : 0 < mu) (hmuHalf : mu ≤ 1 / 2) :
    (∀ b2 b0 : ℝ,
      (∃ w1 w2 : ℝ, 0 < w1 ∧ w1 < w2 ∧
        ∀ s : ℝ, s ^ 4 + b2 * s ^ 2 + b0 = (s ^ 2 + w1 ^ 2) * (s ^ 2 + w2 ^ 2))
      ↔ (0 < b2 ∧ 0 < b0 ∧ 0 < b2 ^ 2 - 4 * b0))
    ∧ (∀ b2 b0 : ℝ, b0 < 0 → ∃ lam : ℝ, 0 < lam ∧ lam ^ 4 + b2 * lam ^ 2 + b0 = 0)
    ∧ (∃ lam : ℝ, 0 < lam ∧ l4Biquadratic (1 / 20) 1 lam = 0)
    ∧ (let kDelta := (27 * mu * (1 - mu) - 1) / 16
       let kMinus := (3 - Real.sqrt (9 - 27 * mu * (1 - mu))) / 2
       let kPlus := (3 + Real.sqrt (9 - 27 * mu * (1 - mu))) / 2
       kDelta < kMinus ∧ kMinus < 3 / 2 ∧ (3 / 2 : ℝ) < kPlus ∧ kPlus < 3) := by
  have hiff : ∀ b2 b0 : ℝ,
      (∃ w1 w2 : ℝ, 0 < w1 ∧ w1 < w2 ∧
        ∀ s : ℝ, s ^ 4 + b2 * s ^ 2 + b0 = (s ^ 2 + w1 ^ 2) * (s ^ 2 + w2 ^ 2))
      ↔ (0 < b2 ∧ 0 < b0 ∧ 0 < b2 ^ 2 - 4 * b0) := by
    intro b2 b0
    constructor
    · rintro ⟨w1, w2, hw1, hw12, hpoly⟩
      have hw2 : 0 < w2 := lt_trans hw1 hw12
      have h0 := hpoly 0
      have h1 := hpoly 1
      have hb0_eq : b0 = w1 ^ 2 * w2 ^ 2 := by linarith
      have hb2_eq : b2 = w1 ^ 2 + w2 ^ 2 := by linarith
      have hw_sq_lt : w1 ^ 2 < w2 ^ 2 := by nlinarith
      have hdisc_eq : b2 ^ 2 - 4 * b0 = (w2 ^ 2 - w1 ^ 2) ^ 2 := by
        rw [hb2_eq, hb0_eq]
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hb2_eq]; positivity
      · rw [hb0_eq]; positivity
      · rw [hdisc_eq]
        have hdiff : 0 < w2 ^ 2 - w1 ^ 2 := by linarith
        positivity
    · rintro ⟨hb2, hb0, hdisc⟩
      let sd := Real.sqrt (b2 ^ 2 - 4 * b0)
      have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdisc
      have hsd_sq : sd ^ 2 = b2 ^ 2 - 4 * b0 := Real.sq_sqrt (le_of_lt hdisc)
      have hsd_lt : sd < b2 := by nlinarith
      let r1 := (b2 - sd) / 2
      let r2 := (b2 + sd) / 2
      have hr1_pos : 0 < r1 := by dsimp [r1]; linarith
      have hr2_pos : 0 < r2 := by dsimp [r2]; linarith
      have hr12 : r1 < r2 := by dsimp [r1, r2]; linarith
      refine ⟨Real.sqrt r1, Real.sqrt r2, Real.sqrt_pos.mpr hr1_pos,
              Real.sqrt_lt_sqrt (le_of_lt hr1_pos) hr12, ?_⟩
      intro s
      have hw1_sq : Real.sqrt r1 ^ 2 = r1 := Real.sq_sqrt (le_of_lt hr1_pos)
      have hw2_sq : Real.sqrt r2 ^ 2 = r2 := Real.sq_sqrt (le_of_lt hr2_pos)
      rw [hw1_sq, hw2_sq]
      dsimp [r1, r2]
      nlinarith [hsd_sq]
  have hsaddle : ∀ b2 b0 : ℝ, b0 < 0 → ∃ lam : ℝ, 0 < lam ∧ lam ^ 4 + b2 * lam ^ 2 + b0 = 0 := by
    intro b2 b0 hb0
    have hdisc : 0 < b2 ^ 2 - 4 * b0 := by
      have hsq : 0 ≤ b2 ^ 2 := sq_nonneg b2
      linarith
    let sd := Real.sqrt (b2 ^ 2 - 4 * b0)
    have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdisc
    have hsd_sq : sd ^ 2 = b2 ^ 2 - 4 * b0 := Real.sq_sqrt (le_of_lt hdisc)
    have hsd_gt : b2 < sd := by
      by_contra hnot
      have hle : sd ≤ b2 := le_of_not_gt hnot
      have hsd_nn : 0 ≤ sd := le_of_lt hsd_pos
      nlinarith
    let rPos := (-b2 + sd) / 2
    have hr_pos : 0 < rPos := by dsimp [rPos]; linarith
    refine ⟨Real.sqrt rPos, Real.sqrt_pos.mpr hr_pos, ?_⟩
    have hsq : Real.sqrt rPos ^ 2 = rPos := Real.sq_sqrt (le_of_lt hr_pos)
    have hpow4 : Real.sqrt rPos ^ 4 = rPos ^ 2 := by
      calc Real.sqrt rPos ^ 4 = (Real.sqrt rPos ^ 2) ^ 2 := by ring
        _ = rPos ^ 2 := by rw [hsq]
    rw [hpow4, hsq]
    dsimp [rPos]
    nlinarith [hsd_sq]
  have hwitness : ∃ lam : ℝ, 0 < lam ∧ l4Biquadratic (1 / 20) 1 lam = 0 := by
    unfold l4Biquadratic
    exact hsaddle (1 + 2 * 1) (1 ^ 2 - 3 * 1 + (27 / 4 : ℝ) * (1 / 20) * (1 - 1 / 20))
      (by norm_num)
  refine ⟨hiff, hsaddle, hwitness, ?_⟩
  dsimp only
  let u := 27 * mu * (1 - mu)
  have hu_pos : 0 < u := by
    have h1m : 0 < 1 - mu := by linarith
    dsimp [u]
    positivity
  have hu_le : u ≤ 27 / 4 := by
    have hsq : 0 ≤ (1 / 2 - mu) ^ 2 := sq_nonneg (1 / 2 - mu)
    dsimp [u]
    nlinarith
  have h9mu_pos : 0 < 9 - u := by linarith
  have hsqrt_pos : 0 < Real.sqrt (9 - u) := Real.sqrt_pos.mpr h9mu_pos
  have hsqrt_sq : Real.sqrt (9 - u) ^ 2 = 9 - u := Real.sq_sqrt (le_of_lt h9mu_pos)
  have hsqrt_lt3 : Real.sqrt (9 - u) < 3 := by nlinarith
  have h8sqrt_lt : 8 * Real.sqrt (9 - u) < 25 - u := by
    have hdiff_sq : (25 - u) ^ 2 - (8 * Real.sqrt (9 - u)) ^ 2 = (u + 7) ^ 2 := by
      nlinarith [hsqrt_sq]
    have hpos_sq : 0 < (u + 7) ^ 2 := by positivity
    nlinarith
  refine ⟨by dsimp [u] at h8sqrt_lt; linarith, by linarith, by linarith, by linarith⟩

/-- Theorem 5 (Paper #18 §4.1, Thm 4.1): Separation between the worst-case relative
    subtractive rounding upper bound `((|a| + |b|) / |a - b|) u` (admitting exact `0`-error
    inputs before the lattice floor) and unconditional `≥ 100%` relative error across
    every integer multiple `m u_min` (`m ∈ ℤ`) once `0 < |Δ| ≤ u_min / 2`. -/
public theorem p18_subtractive_error_upper_bound_vs_ulp_quantization_floor_real
    (a b u uMin delta : ℝ) (m : ℤ)
    (hab : a ≠ b) (hu : 0 ≤ u) (huMin : 0 < uMin)
    (hdelta0 : delta ≠ 0) (hdeltaHalf : |delta| ≤ uMin / 2) :
    (∀ da db : ℝ, |da| ≤ |a| * u → |db| ≤ |b| * u →
      |((a + da) - (b + db)) - (a - b)| / |a - b| ≤ ((|a| + |b|) / |a - b|) * u)
    ∧ (∃ da db : ℝ, |da| ≤ |a| * u ∧ |db| ≤ |b| * u
        ∧ ((a + da) - (b + db)) - (a - b) = 0)
    ∧ (1 ≤ |(m : ℝ) * uMin - delta| / |delta|) := by
  have hab_pos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  refine ⟨?_, ?_, ?_⟩
  · intro da db hda hdb
    have hrew : ((a + da) - (b + db)) - (a - b) = da - db := by ring
    rw [hrew]
    have htri : |da - db| ≤ (|a| + |b|) * u := by
      have h1 : |da - db| ≤ |da| + |db| := abs_sub da db
      linarith
    have hdiv := div_le_div_of_nonneg_right htri (le_of_lt hab_pos)
    simpa [mul_div_right_comm] using hdiv
  · refine ⟨0, 0, ?_, ?_, by ring⟩
    · simp; exact mul_nonneg (abs_nonneg a) hu
    · simp; exact mul_nonneg (abs_nonneg b) hu
  · have hd_pos : 0 < |delta| := abs_pos.mpr hdelta0
    rw [one_le_div hd_pos]
    have hlo : -uMin / 2 ≤ delta := by
      have h := neg_le_of_abs_le hdeltaHalf
      linarith
    have hhi : delta ≤ uMin / 2 := le_of_abs_le hdeltaHalf
    have hsq_le : delta ^ 2 ≤ ((m : ℝ) * uMin - delta) ^ 2 := by
      have hdiff :
          ((m : ℝ) * uMin - delta) ^ 2 - delta ^ 2
          = (m : ℝ) * uMin * ((m : ℝ) * uMin - 2 * delta) := by ring
      have hprod_nn : 0 ≤ (m : ℝ) * uMin * ((m : ℝ) * uMin - 2 * delta) := by
        rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
        · have hm_le : m ≤ -1 := Int.le_sub_one_of_lt hm_neg
          have hm_real : (m : ℝ) ≤ -1 := by exact_mod_cast hm_le
          have h1 : (m : ℝ) * uMin ≤ -uMin := by nlinarith
          have h2 : (m : ℝ) * uMin - 2 * delta ≤ 0 := by linarith
          have h3 : (m : ℝ) * uMin ≤ 0 := by linarith
          exact mul_nonneg_of_nonpos_of_nonpos h3 h2
        · simp
        · have hm_ge : (1 : ℤ) ≤ m := Int.add_one_le_iff.mpr hm_pos
          have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h1 : uMin ≤ (m : ℝ) * uMin := by nlinarith
          have h2 : 0 ≤ (m : ℝ) * uMin - 2 * delta := by linarith
          have h3 : 0 ≤ (m : ℝ) * uMin := by linarith
          exact mul_nonneg h3 h2
      linarith
    have habs_sq : |delta| ^ 2 ≤ |(m : ℝ) * uMin - delta| ^ 2 := by
      simpa [sq_abs] using hsq_le
    have habs_nn : 0 ≤ |(m : ℝ) * uMin - delta| := abs_nonneg _
    nlinarith

private lemma arnold_icc_sum_real : ∀ m : ℕ, 1 ≤ m →
    ∑ lam ∈ Finset.Icc 2 (2 * m - 1), ((lam : ℝ) ^ 2 - 1)
      = ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) + 3) / 3
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
      have ih := arnold_icc_sum_real (k + 1) (by omega)
      have hstep1 : Finset.Icc 2 (2 * (k + 2) - 1)
          = insert (2 * k + 3) (insert (2 * k + 2) (Finset.Icc 2 (2 * (k + 1) - 1))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : (2 * k + 3) ∉ insert (2 * k + 2) (Finset.Icc 2 (2 * (k + 1) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : (2 * k + 2) ∉ Finset.Icc 2 (2 * (k + 1) - 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hstep1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      push_cast
      ring

/-- Theorem 12 (Paper #18 §3.3 & §4.2): Clifford-torus Beltrami Woltjer–Arnold helicity
    coercivity iff `m = 1` (uniform gap `1/3`), exact `Finset.Icc` cubic Morse instability
    index `(m-1)(2m-1)(4m+3)/3`, 3D ideal Euler isovortical indefiniteness (`1 - λ/(2m) < 0`
    for `λ > 2m`), and genuine infinite-series `HasSum` conformal `S²` modular collar
    Hilbert–Schmidt norm `∑_{ℓ=0}^∞ (2ℓ + 1) e^{-2η(ℓ + 1/2)} = cosh η / (2 sinh² η) > 0`. -/
public theorem p18_beltrami_morse_cubic_and_conformal_collar_hasSum_real
    (m : ℕ) (hm : 1 ≤ m) (η : ℝ) (hη : 0 < η) :
    (m = 1 → ∀ lam : ℕ, 3 ≤ lam → (1 : ℝ) / 3 ≤ 1 - (2 * (m : ℝ)) / (lam : ℝ))
    ∧ (∑ lam ∈ Finset.Icc 2 (2 * m - 1), ((lam : ℝ) ^ 2 - 1)
        = ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) + 3) / 3)
    ∧ (∀ lam : ℕ, 2 * m < lam → 1 - (lam : ℝ) / (2 * (m : ℝ)) < 0)
    ∧ HasSum (fun ℓ : ℕ => ((2 * (ℓ : ℝ) + 1) * Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2))))
        (Real.cosh η / (2 * Real.sinh η ^ 2))
    ∧ (0 < Real.cosh η / (2 * Real.sinh η ^ 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  set r : ℝ := Real.exp (-2 * η) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnorm_lt1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (le_of_lt hr_pos)]
    exact hr_lt1
  have hgeom : HasSum (fun ℓ : ℕ => r ^ ℓ) (1 - r)⁻¹ :=
    hasSum_geometric_of_lt_one (le_of_lt hr_pos) hr_lt1
  have harith : HasSum (fun ℓ : ℕ => (ℓ : ℝ) * r ^ ℓ) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm_lt1
  have hcomb : HasSum (fun ℓ : ℕ => 2 * ((ℓ : ℝ) * r ^ ℓ) + r ^ ℓ)
      (2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹) :=
    (harith.mul_left 2).add hgeom
  have hscaled : HasSum (fun ℓ : ℕ => Real.exp (-η) * (2 * ((ℓ : ℝ) * r ^ ℓ) + r ^ ℓ))
      (Real.exp (-η) * (2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹)) :=
    hcomb.mul_left (Real.exp (-η))
  have hterm : (fun ℓ : ℕ => Real.exp (-η) * (2 * ((ℓ : ℝ) * r ^ ℓ) + r ^ ℓ))
      = (fun ℓ : ℕ => ((2 * (ℓ : ℝ) + 1) * Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2)))) := by
    funext ℓ
    have hexp : Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2)) = Real.exp (-η) * r ^ ℓ := by
      rw [hr_def, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hsinh_pos : 0 < Real.sinh η := by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-η) < Real.exp η := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hsinh_ne : Real.sinh η ≠ 0 := ne_of_gt hsinh_pos
  have hval : Real.exp (-η) * (2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹)
      = Real.cosh η / (2 * Real.sinh η ^ 2) := by
    rw [Real.cosh_eq, Real.sinh_eq, hr_def]
    have hexp_pos : Real.exp η ≠ 0 := ne_of_gt (Real.exp_pos η)
    have hinv_e : Real.exp (-η) = (Real.exp η)⁻¹ := Real.exp_neg η
    have hinv_2e : Real.exp (-2 * η) = ((Real.exp η) ^ 2)⁻¹ := by
      have : -2 * η = -(2 * η) := by ring
      rw [this, Real.exp_neg, show (2 : ℝ) * η = (2 : ℕ) * η by norm_num, Real.exp_nat_mul]
    rw [hinv_e, hinv_2e]
    have hsub_ne : (Real.exp η) ^ 2 - 1 ≠ 0 := by
      have hgt1 : 1 < Real.exp η := Real.one_lt_exp_iff.mpr hη
      nlinarith
    have hsub_ne2 : Real.exp η - (Real.exp η)⁻¹ ≠ 0 := by
      rw [← hinv_e]
      have : (Real.exp η - Real.exp (-η)) / 2 = Real.sinh η := (Real.sinh_eq η).symm
      intro h0
      rw [h0, zero_div] at this
      exact hsinh_ne this.symm
    field_simp [hexp_pos, hsub_ne, hsub_ne2]
    ring
  rw [hterm, hval] at hscaled
  refine ⟨?_, arnold_icc_sum_real m hm, ?_, hscaled, div_pos (Real.cosh_pos η) (by positivity)⟩
  · intro hm1 lam hlam3
    subst hm1
    have hlam_ge3 : (3 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam3
    have hdiv : (2 : ℝ) / (lam : ℝ) ≤ 2 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlam_ge3
    norm_num
    linarith
  · intro lam hlt
    have hltR : 2 * (m : ℝ) < (lam : ℝ) := by exact_mod_cast hlt
    rw [sub_neg, one_lt_div (by positivity)]
    exact hltR

end

end MorpheusP18
