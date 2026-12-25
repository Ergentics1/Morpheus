-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import MorpheusP18

namespace MorpheusP18Challenge

@[expose] public section

public noncomputable def hopfMapS3ToS2 (z1 z2 : ℂ) : ℝ × ℝ × ℝ :=
  (Complex.normSq z1 - Complex.normSq z2,
   2 * (z1 * star z2).re,
   2 * (z1 * star z2).im)

public def dissipationCriticalCubic (e : ℝ) : ℝ :=
  2 * e ^ 3 - 3 * e ^ 2 + 6 * e - 1

public noncomputable def dissipationSquaredEnvelope (e : ℝ) : ℝ :=
  (1 + e) ^ 9 / ((3 * e + e ^ 3) ^ 2 * (1 - e) ^ 3)

public def multipoleAxisymmetricHessian (c2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * c2, 0, 0; 0, -c2, 0; 0, 0, -c2]

public noncomputable def l4Biquadratic (mu ks s : ℝ) : ℝ :=
  s ^ 4 + (1 + 2 * ks) * s ^ 2 + (ks ^ 2 - 3 * ks + (27 / 4 : ℝ) * mu * (1 - mu))

public noncomputable def weightedMean {ι : Type} (s : Finset ι) (w y : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i * y i) / (∑ i ∈ s, w i)

public noncomputable def cochranQ {ι : Type} (s : Finset ι) (w y : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (y i - weightedMean s w y) ^ 2

public noncomputable def dlScalingC {ι : Type} (s : Finset ι) (w : ι → ℝ) : ℝ :=
  (∑ i ∈ s, w i) - (∑ i ∈ s, (w i) ^ 2) / (∑ i ∈ s, w i)

theorem p18_hopf_clifford_fibration_norm_and_kinetic_wall_real
    (z1 z2 : ℂ) (q1 q2 : ℝ)
    (hq1 : 0 < q1) (hq12 : q1 < q2) (hq2 : q2 < 1) :
    (let p := hopfMapS3ToS2 z1 z2
     p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (Complex.normSq z1 + Complex.normSq z2) ^ 2)
    ∧ (Complex.normSq z1 + Complex.normSq z2 = 1 →
        let p := hopfMapS3ToS2 z1 z2
        p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1)
    ∧ (0 < q1 ^ 2 / (1 - q1 ^ 2)
        ∧ q1 ^ 2 / (1 - q1 ^ 2) < q2 ^ 2 / (1 - q2 ^ 2)) :=
  MorpheusP18.p18_hopf_clifford_fibration_norm_and_kinetic_wall_real
    z1 z2 q1 q2 hq1 hq12 hq2

theorem p18_dissipation_envelope_cubic_hasDerivAt_and_floor_real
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
              * (1 - (18108 : ℝ) / 100000) ^ 3))) :=
  MorpheusP18.p18_dissipation_envelope_cubic_hasDerivAt_and_floor_real e he0 he1

theorem p18_multipole_equilibrium_shift_hasDerivAt_and_laplace_real
    (c2 k x0 df eps : ℝ) (hk : k ≠ 0) :
    (((3 * (1 : ℝ) ^ 2 - 1) / 2) = (-2 : ℝ) * ((3 * (0 : ℝ) ^ 2 - 1) / 2))
    ∧ (Matrix.trace (multipoleAxisymmetricHessian c2) = 0)
    ∧ (k * ((x0 - (df / k) * eps) - x0) + eps * df = 0)
    ∧ HasDerivAt (fun s : ℝ => x0 - (df / k) * s) (-(df / k)) eps :=
  MorpheusP18.p18_multipole_equilibrium_shift_hasDerivAt_and_laplace_real c2 k x0 df eps hk

theorem p18_biquadratic_l4_two_window_eigenvalue_characterization_real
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
       kDelta < kMinus ∧ kMinus < 3 / 2 ∧ (3 / 2 : ℝ) < kPlus ∧ kPlus < 3) :=
  MorpheusP18.p18_biquadratic_l4_two_window_eigenvalue_characterization_real mu hmu0 hmuHalf

theorem p18_subtractive_error_upper_bound_vs_ulp_quantization_floor_real
    (a b u uMin delta : ℝ) (m : ℤ)
    (hab : a ≠ b) (hu : 0 ≤ u) (huMin : 0 < uMin)
    (hdelta0 : delta ≠ 0) (hdeltaHalf : |delta| ≤ uMin / 2) :
    (∀ da db : ℝ, |da| ≤ |a| * u → |db| ≤ |b| * u →
      |((a + da) - (b + db)) - (a - b)| / |a - b| ≤ ((|a| + |b|) / |a - b|) * u)
    ∧ (∃ da db : ℝ, |da| ≤ |a| * u ∧ |db| ≤ |b| * u
        ∧ ((a + da) - (b + db)) - (a - b) = 0)
    ∧ (1 ≤ |(m : ℝ) * uMin - delta| / |delta|) :=
  MorpheusP18.p18_subtractive_error_upper_bound_vs_ulp_quantization_floor_real
    a b u uMin delta m hab hu huMin hdelta0 hdeltaHalf

theorem p18_cochran_gauss_markov_and_lagrange_pairwise_real
    (ι : Type) (s : Finset ι) (w y : ι → ℝ) (m : ℝ)
    (hW : 0 < ∑ i ∈ s, w i) :
    (∑ i ∈ s, w i * (y i - m) ^ 2
      = cochranQ s w y + (∑ i ∈ s, w i) * (m - weightedMean s w y) ^ 2)
    ∧ (cochranQ s w y
      = (1 / (2 * ∑ i ∈ s, w i))
        * ∑ i ∈ s, ∑ j ∈ s, w i * w j * (y i - y j) ^ 2)
    ∧ ((∀ i ∈ s, 0 ≤ w i) → 0 ≤ cochranQ s w y) :=
  MorpheusP18.p18_cochran_gauss_markov_and_lagrange_pairwise_real ι s w y m hW

theorem p18_cochran_shift_invariance_and_quantization_law_real
    (ι : Type) (s : Finset ι) (w y eta : ι → ℝ) (c : ℝ)
    (hW : 0 < ∑ i ∈ s, w i) :
    (cochranQ s w (fun i => y i + c) = cochranQ s w y)
    ∧ (cochranQ s w (fun i => y i + c + eta i) - cochranQ s w y
        = (1 / (2 * ∑ i ∈ s, w i))
          * ∑ i ∈ s, ∑ j ∈ s,
              w i * w j * (2 * (y i - y j) * (eta i - eta j) + (eta i - eta j) ^ 2)) :=
  MorpheusP18.p18_cochran_shift_invariance_and_quantization_law_real ι s w y eta c hW

theorem p18_cauchy_lagrange_scaling_factor_positivity_real
    (ι : Type) [DecidableEq ι] (s : Finset ι) (w : ι → ℝ) (a b : ι)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hpos : ∀ i ∈ s, 0 ≤ w i) (hwa : 0 < w a) (hwb : 0 < w b) :
    ((∑ i ∈ s, w i) ^ 2 - ∑ i ∈ s, (w i) ^ 2
      = ∑ i ∈ s, ∑ j ∈ s.erase i, w i * w j)
    ∧ (2 * w a * w b / (∑ i ∈ s, w i) ≤ dlScalingC s w
      ∧ 0 < dlScalingC s w) :=
  MorpheusP18.p18_cauchy_lagrange_scaling_factor_positivity_real
    ι s w a b ha hb hab hpos hwa hwb

theorem p18_dersimonian_laird_higgins_bijection_and_shrinkage_real
    (qStat df cScale wa wb tauSq : ℝ)
    (hdf : 0 < df) (hgt : df < qStat) (hc : 0 < cScale)
    (hwa : 0 < wa) (hwab : wa < wb) (htau : 0 < tauSq) :
    let iSq := (qStat - df) / qStat
    let tauDL := (qStat - df) / cScale
    (0 < iSq ∧ iSq < 1)
    ∧ (tauDL = (df / cScale) * (iSq / (1 - iSq)))
    ∧ (1 < ((wb⁻¹ + tauSq)⁻¹) / ((wa⁻¹ + tauSq)⁻¹)
      ∧ ((wb⁻¹ + tauSq)⁻¹) / ((wa⁻¹ + tauSq)⁻¹) < wb / wa) :=
  MorpheusP18.p18_dersimonian_laird_higgins_bijection_and_shrinkage_real
    qStat df cScale wa wb tauSq hdf hgt hc hwa hwab htau

theorem p18_stratified_anova_heterogeneity_decomposition_real
    (κ ι : Type) (groups : Finset κ) (members : κ → Finset ι)
    (w y : κ → ι → ℝ)
    (hWg : ∀ g ∈ groups, 0 < ∑ i ∈ members g, w g i)
    (hWtot : 0 < ∑ g ∈ groups, ∑ i ∈ members g, w g i) :
    let Wg := fun g => ∑ i ∈ members g, w g i
    let mug := fun g => weightedMean (members g) (w g) (y g)
    let muGrand :=
      (∑ g ∈ groups, ∑ i ∈ members g, w g i * y g i) / (∑ g ∈ groups, Wg g)
    let qTotal := ∑ g ∈ groups, ∑ i ∈ members g, w g i * (y g i - muGrand) ^ 2
    let qWithin := ∑ g ∈ groups, cochranQ (members g) (w g) (y g)
    let qBetween := cochranQ groups Wg mug
    (qTotal = qWithin + qBetween)
    ∧ ((∀ g ∈ groups, ∀ i ∈ members g, 0 ≤ w g i) →
        0 ≤ qWithin ∧ 0 ≤ qBetween ∧ qBetween ≤ qTotal)
    ∧ ((∀ g ∈ groups, ∀ i ∈ members g, y g i = mug g) → qWithin = 0) :=
  MorpheusP18.p18_stratified_anova_heterogeneity_decomposition_real
    κ ι groups members w y hWg hWtot

theorem p18_pairwise_reml_score_frobenius_fisher_and_pm_deriv_real
    (ι : Type) [DecidableEq ι] (s : Finset ι) (u y : ι → ℝ) (a b : ι) (c w0 tauSq : ℝ)
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hu_nn : ∀ i ∈ s, 0 ≤ u i) (hua : 0 < u a) (hub : 0 < u b)
    (hw0 : 0 < w0) (htau : 0 ≤ tauSq) :
    let W := ∑ i ∈ s, u i
    (W ^ 2 * (∑ i ∈ s, (u i) ^ 2 * (y i - weightedMean s u y) ^ 2)
      = ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * (y i - y j)) ^ 2)
    ∧ (∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * ((y i + c) - (y j + c))) ^ 2
        = ∑ i ∈ s, (u i) ^ 2 * (∑ j ∈ s, u j * (y i - y j)) ^ 2)
    ∧ (W ^ 2 * (∑ i ∈ s, (u i) ^ 2) - 2 * W * (∑ i ∈ s, (u i) ^ 3) + (∑ i ∈ s, (u i) ^ 2) ^ 2
        = (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
          + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2))
    ∧ (2 * (u a) ^ 2 * (u b) ^ 2
        ≤ (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
          + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2)
      ∧ 0 < (∑ i ∈ s, (u i) ^ 2 * (W - u i) ^ 2)
          + (∑ i ∈ s, ∑ j ∈ s.erase i, (u i) ^ 2 * (u j) ^ 2))
    ∧ HasDerivAt (fun t : ℝ => w0 / (1 + w0 * t)) (-(w0 / (1 + w0 * tauSq)) ^ 2) tauSq
    ∧ (-(w0 / (1 + w0 * tauSq)) ^ 2 < 0) :=
  MorpheusP18.p18_pairwise_reml_score_frobenius_fisher_and_pm_deriv_real
    ι s u y a b c w0 tauSq ha hb hab hu_nn hua hub hw0 htau

theorem p18_beltrami_morse_cubic_and_conformal_collar_hasSum_real
    (m : ℕ) (hm : 1 ≤ m) (η : ℝ) (hη : 0 < η) :
    (m = 1 → ∀ lam : ℕ, 3 ≤ lam → (1 : ℝ) / 3 ≤ 1 - (2 * (m : ℝ)) / (lam : ℝ))
    ∧ (∑ lam ∈ Finset.Icc 2 (2 * m - 1), ((lam : ℝ) ^ 2 - 1)
        = ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) + 3) / 3)
    ∧ (∀ lam : ℕ, 2 * m < lam → 1 - (lam : ℝ) / (2 * (m : ℝ)) < 0)
    ∧ HasSum (fun ℓ : ℕ => ((2 * (ℓ : ℝ) + 1) * Real.exp (-2 * η * ((ℓ : ℝ) + 1 / 2))))
        (Real.cosh η / (2 * Real.sinh η ^ 2))
    ∧ (0 < Real.cosh η / (2 * Real.sinh η ^ 2)) :=
  MorpheusP18.p18_beltrami_morse_cubic_and_conformal_collar_hasSum_real m hm η hη

end

end MorpheusP18Challenge
