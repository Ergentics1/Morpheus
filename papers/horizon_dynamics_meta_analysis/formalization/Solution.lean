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
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

public def logCholeskyL3 (a b c d e f : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, 0, 0; d, b, 0; e, f, c]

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

theorem p18_coupled_bryuno_diophantine_and_melnikov_overlap_real
    (k1 k2 : ℤ) (hnz : k1 ≠ 0 ∨ k2 ≠ 0) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    (1 / (2 * phi * ((|k1| + |k2| : ℤ) : ℝ) ^ 3) ≤ |(k1 : ℝ) * phi + (k2 : ℝ) * Real.sqrt 2|)
    ∧ HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2)
    ∧ HasSum (fun n : ℕ => (n : ℝ) ^ 4 * r ^ n)
        (r * (1 + 11 * r + 11 * r ^ 2 + r ^ 3) / (1 - r) ^ 5) :=
  MorpheusP18.p18_coupled_bryuno_diophantine_and_melnikov_overlap_real k1 k2 hnz r hr0 hr1

theorem p18_near_helical_s3_sobolev_cone_and_riccati_blowup_real
    (nu w0 sigma y0 t : ℝ)
    (hnu : 0 < nu) (hw0 : 0 < w0)
    (hcone : sigma < nu / (Real.sqrt ((15 - Real.pi ^ 2) / 270) * w0))
    (hy0 : 2 * nu < y0)
    (ht_lt : t < (1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu))) :
    HasSum (fun k : ℕ => (((k + 2 : ℝ) ^ 2 - 1) / ((3 * Real.pi ^ 2) * (k + 2 : ℝ) ^ 4)))
        ((15 - Real.pi ^ 2) / 270)
    ∧ (0 < (15 - Real.pi ^ 2) / 270)
    ∧ (0 < 8 * (nu - Real.sqrt ((15 - Real.pi ^ 2) / 270) * sigma * w0))
    ∧ (let ySol : ℝ → ℝ := fun s => 2 * nu * y0 / (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * s))
       let tStar : ℝ := (1 / (2 * nu)) * Real.log (y0 / (y0 - 2 * nu))
       0 < tStar
       ∧ ySol 0 = y0
       ∧ (y0 - (y0 - 2 * nu) * Real.exp (2 * nu * tStar) = 0)
       ∧ HasDerivAt ySol ((ySol t) ^ 2 - 2 * nu * ySol t) t) :=
  MorpheusP18.p18_near_helical_s3_sobolev_cone_and_riccati_blowup_real nu w0 sigma y0 t hnu hw0 hcone hy0 ht_lt

theorem p18_schur_partial_corr_escoufier_and_resurgent_gluing_real
    (a b c A cLog sInst gS r delta : ℝ)
    (ha : |a| < 1) (hb : |b| < 1)
    (hdet : 0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c)
    (hA : 0 < A) (hSen : 0 < A + 4 * cLog)
    (hsInst : 0 < sInst) (hgS : 0 < gS)
    (hr : r ≠ 0) (hdelta : delta ≠ 0) :
    (|(c - a * b) / Real.sqrt ((1 - a ^ 2) * (1 - b ^ 2))| < 1)
    ∧ (0 < Real.exp (-2 * sInst / gS ^ 2)
      ∧ Real.exp (-2 * sInst / gS ^ 2) < Real.exp (-sInst / gS ^ 2)
      ∧ Real.exp (-sInst / gS ^ 2) < 1)
    ∧ (HasDerivAt (fun x : ℝ => x / 4 + cLog * Real.log x) ((A + 4 * cLog) / (4 * A)) A
      ∧ 0 < (A + 4 * cLog) / (4 * A))
    ∧ (0 < Complex.normSq (1 - (r : ℂ) * (1 + (delta : ℂ) * Complex.I))) :=
  MorpheusP18.p18_schur_partial_corr_escoufier_and_resurgent_gluing_real
    a b c A cLog sInst gS r delta ha hb hdet hA hSen hsInst hgS hr hdelta

theorem p18_bethe_percolation_threshold_and_volterra_ode_real
    (zc : ℕ) (hzc : 3 ≤ zc) (p k alpha gamma aEff c1 c2 z : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hk : 0 < k) (halpha : 0 < alpha) (hgamma : 0 < gamma)
    (hwave : (2 * k - alpha) ^ 2 < 8 * gamma) :
    let m := zc - 1
    let pc : ℝ := 1 / ((zc : ℝ) - 1)
    (p ≤ pc → ∀ q : ℝ, 0 ≤ q → q < 1 → (1 - p) + p * q ^ m ≠ q)
    ∧ (pc < p → ∃ q ∈ Set.Ioo (0 : ℝ) 1, (1 - p) + p * q ^ m = q ∧ 0 < 1 - q ^ zc)
    ∧ (let sigma : ℝ := (2 * k + alpha) / 2
       let omega : ℝ := Real.sqrt (8 * gamma - (2 * k - alpha) ^ 2) / 2
       let qEq : ℝ := -alpha * aEff / (k * alpha + gamma)
       let qSol : ℝ → ℝ := fun s =>
         qEq + Real.exp (-sigma * s) * (c1 * Real.cos (omega * s) + c2 * Real.sin (omega * s))
       let dqSol : ℝ → ℝ := fun s =>
         Real.exp (-sigma * s) *
           ((-sigma * c1 + omega * c2) * Real.cos (omega * s)
            + (-sigma * c2 - omega * c1) * Real.sin (omega * s))
       HasDerivAt qSol (dqSol z) z
       ∧ HasDerivAt dqSol
           (-(2 * k + alpha) * dqSol z - 2 * (k * alpha + gamma) * qSol z - 2 * alpha * aEff) z) :=
  MorpheusP18.p18_bethe_percolation_threshold_and_volterra_ode_real
    zc hzc p k alpha gamma aEff c1 c2 z hp0 hp1 hk halpha hgamma hwave

theorem p18_log_cholesky_det_cancellation_free_and_certified_bnb_real
    (a b c d e f v0 v1 vs0 vs1 vt0 vt1 r0 r1 : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hv0 : 0 < v0) (hv1 : 0 < v1) (hvs0 : 0 < vs0) (hvs1 : 0 < vs1) (hvt0 : 0 < vt0) (hvt1 : 0 < vt1) :
    (Matrix.det (logCholeskyL3 a b c d e f * (logCholeskyL3 a b c d e f).transpose) = (a * b * c) ^ 2
      ∧ 0 < (a * b * c) ^ 2
      ∧ (d ^ 2 + b ^ 2) * (e ^ 2 + f ^ 2 + c ^ 2) - (d * e + b * f) ^ 2
          = (d * f - b * e) ^ 2 + (d * c) ^ 2 + (b * c) ^ 2)
    ∧ ((v0 + a ^ 2) * (v1 + b ^ 2 + d ^ 2) - (a * d) ^ 2
          = v0 * v1 + v0 * (b ^ 2 + d ^ 2) + v1 * a ^ 2 + a ^ 2 * b ^ 2
      ∧ 0 < (v0 + a ^ 2) * (v1 + b ^ 2 + d ^ 2) - (a * d) ^ 2
      ∧ 0 ≤ (v1 + b ^ 2 + d ^ 2) * r0 ^ 2 - 2 * a * d * r0 * r1 + (v0 + a ^ 2) * r1 ^ 2
      ∧ (vs1 + b ^ 2 + d ^ 2) * (vt0 + a ^ 2) + (vt1 + b ^ 2 + d ^ 2) * (vs0 + a ^ 2) - 2 * (a * d) ^ 2
          = vs1 * vt0 + vt1 * vs0 + (vs1 + vt1) * a ^ 2 + (vs0 + vt0) * (b ^ 2 + d ^ 2) + 2 * a ^ 2 * b ^ 2
      ∧ 0 < (vs1 + b ^ 2 + d ^ 2) * (vt0 + a ^ 2) + (vt1 + b ^ 2 + d ^ 2) * (vs0 + a ^ 2) - 2 * (a * d) ^ 2)
    ∧ (∀ n S D : ℝ, 0 < n → 0 < S → 0 < D →
        n * (Real.log (S / n) + 1) ≤ n * Real.log D + S / D)
    ∧ (∀ (α β : Type) (obj : α → ℝ) (dom : α → Prop)
        (boxMem : β → α → Prop) (boxUb : β → ℝ)
        (pruned active : Finset β) (bestLB globalUB : ℝ),
        bestLB ≤ globalUB →
        (∀ x, dom x → ∃ box, (box ∈ pruned ∨ box ∈ active) ∧ boxMem box x) →
        (∀ box ∈ pruned, (∀ x, boxMem box x → obj x ≤ boxUb box) ∧ boxUb box < bestLB) →
        (∀ box ∈ active, (∀ x, boxMem box x → obj x ≤ boxUb box) ∧ boxUb box ≤ globalUB) →
        (∀ x, dom x → obj x ≤ globalUB)
          ∧ (∀ box ∈ pruned, ∀ x, boxMem box x → obj x < bestLB))
    ∧ (∀ lo hi ctr x g glo ghi : ℝ,
        lo ≤ ctr → ctr ≤ hi → lo ≤ x → x ≤ hi → glo ≤ g → g ≤ ghi →
        g * (x - ctr) ≤ max (max 0 (ghi * (hi - ctr))) (glo * (lo - ctr))) :=
  MorpheusP18.p18_log_cholesky_det_cancellation_free_and_certified_bnb_real
    a b c d e f v0 v1 vs0 vs1 vt0 vt1 r0 r1 ha hb hc hv0 hv1 hvs0 hvs1 hvt0 hvt1

end

end MorpheusP18Challenge
