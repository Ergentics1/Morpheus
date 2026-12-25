-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
public import MorpheusHS2

namespace MorpheusHS2Challenge

@[expose] public section

public noncomputable def degreeTwoPotentialBracket (j2 c22 rhoSq phi lam : ℝ) : ℝ :=
  1 - j2 * rhoSq * ((3 * (Real.sin phi) ^ 2 - 1) / 2)
    + c22 * rhoSq * (3 * (1 - (Real.sin phi) ^ 2)) * Real.cos (2 * lam)

public noncomputable def l4AxisQuadrupoleHessian (jxx jyy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(-111 * jxx + 123 * jyy) / 32, 0, 0;
     0, (123 * jxx + 9 * jyy) / 32, 0;
     0, 0, (-12 * jxx - 132 * jyy) / 32]

public noncomputable def l2ShiftedHessian (jxx jyy jzz c3 c4 dx : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(24 * jxx - 12 * jyy - 12 * jzz) * c4 - 6 * c3 * dx, 0, 0;
     0, (-12 * jxx + 9 * jyy + 3 * jzz) * c4 + 3 * c3 * dx, 0;
     0, 0, (-12 * jxx + 3 * jyy + 9 * jzz) * c4 + 3 * c3 * dx]

public def coriolisSkew3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -2, 0; 2, 0, 0; 0, 0, 0]

public def crtbpSymplecticOmega : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks coriolisSkew3 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) 0

public def crtbpVariationalMatrix (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) H (-coriolisSkew3)

public noncomputable def ponceletSpeedSq (aEff k vTdSq z : ℝ) : ℝ :=
  ((aEff + k * vTdSq) * Real.exp (-2 * k * z) - aEff) / k

public noncomputable def coriolisVerticalDrop (v0 g t : ℝ) : ℝ :=
  v0 * t + (1 / 2 : ℝ) * g * t ^ 2

public noncomputable def coriolisLateralDrift (omega v0 g t : ℝ) : ℝ :=
  omega * ((1 / 2 : ℝ) * v0 * t ^ 2 + (1 / 6 : ℝ) * g * t ^ 3)

theorem hs2_triaxial_equatorial_reinforcement_and_kaula_real
    (j2 c22 rhoSq : ℝ) :
    (degreeTwoPotentialBracket j2 c22 rhoSq 0 0 = 1 + (3 * c22 + j2 / 2) * rhoSq)
    ∧ (0 < j2 → 3 * c22 < 3 * c22 + j2 / 2)
    ∧ ((30846 : ℝ) / 1000000
        < 3 * (Real.sqrt (5 / 12) * ((5819 : ℝ) / 1000000))
            + (Real.sqrt 5 * ((17511 : ℝ) / 1000000)) / 2
      ∧ 3 * (Real.sqrt (5 / 12) * ((5819 : ℝ) / 1000000))
            + (Real.sqrt 5 * ((17511 : ℝ) / 1000000)) / 2
        < (30847 : ℝ) / 1000000) :=
  MorpheusHS2.hs2_triaxial_equatorial_reinforcement_and_kaula_real j2 c22 rhoSq

theorem hs2_collinear_triad_tidal_contrast_real
    (mu r L : ℝ) (hmu : 0 < mu) (hL : 0 < L) (hltr : L < r) :
    ((mu / (r - L) ^ 2 + mu / r ^ 2 + mu / (r + L) ^ 2) / 3 - mu / r ^ 2
      = (mu / r ^ 2) * (2 * (L / r) ^ 2 * (3 - (L / r) ^ 2) / (3 * (1 - (L / r) ^ 2) ^ 2)))
    ∧ (0 < (mu / (r - L) ^ 2 + mu / r ^ 2 + mu / (r + L) ^ 2) / 3 - mu / r ^ 2) :=
  MorpheusHS2.hs2_collinear_triad_tidal_contrast_real mu r L hmu hL hltr

theorem hs2_four_body_barycentric_inertia_and_tension_inversion_real (d : ℝ) :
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
        ∧ (1 - (7 / 8 : ℝ) * d) / (1 - (4 / 3 : ℝ) * d + (7 / 12 : ℝ) * d ^ 2) ^ 2 < 1) :=
  MorpheusHS2.hs2_four_body_barycentric_inertia_and_tension_inversion_real d

theorem hs2_crtbp_l4_stiffness_discriminant_and_routh_real (mu ks : ℝ) :
    ((1 + 2 * ks) ^ 2 - 4 * ((3 / 4 - ks) * (9 / 4 - ks) - (27 / 16 : ℝ) * (1 - 2 * mu) ^ 2)
      = 1 + 16 * ks - 27 * mu * (1 - mu))
    ∧ (mu < 1 / 2 →
        (0 < 1 - 27 * mu * (1 - mu) ↔ mu < (1 - Real.sqrt (23 / 27)) / 2))
    ∧ (0 < (1 - Real.sqrt (23 / 27)) / 2 ∧ (1 - Real.sqrt (23 / 27)) / 2 < 1 / 2) :=
  MorpheusHS2.hs2_crtbp_l4_stiffness_discriminant_and_routh_real mu ks

theorem hs2_crtbp_l4_quadrupole_hessian_trace_and_anisotropy_real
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
        = (15 * Real.sqrt 3 / 8) * (1 - 2 * mu) * jxx) :=
  MorpheusHS2.hs2_crtbp_l4_quadrupole_hessian_trace_and_anisotropy_real jxx jyy mu

theorem hs2_extended_l2_equilibrium_shift_and_laplace_trace_real
    (jxx jyy jzz c2 c3 c4 : ℝ) (hstiff : 1 + 2 * c2 ≠ 0) :
    let dfx := ((-6 * jxx + 3 * jyy + 3 * jzz) / 2) * c3
    let dx := -dfx / (1 + 2 * c2)
    ((1 + 2 * c2) * dx + dfx = 0)
    ∧ (Matrix.trace (l2ShiftedHessian jxx jyy jzz c3 c4 dx) = 0)
    ∧ (l2ShiftedHessian 0 (2 / 3) 0 c3 c4 (-c3 / (1 + 2 * c2)) 1 1
        - l2ShiftedHessian 0 (2 / 3) 0 c3 c4 (-c3 / (1 + 2 * c2)) 2 2
        = 4 * c4) :=
  MorpheusHS2.hs2_extended_l2_equilibrium_shift_and_laplace_trace_real jxx jyy jzz c2 c3 c4 hstiff

theorem hs2_rotating_crtbp_hamiltonian_symplecticity_hasDerivAt_real
    (H : Matrix (Fin 3) (Fin 3) ℝ) (hH : H.transpose = H) :
    (crtbpSymplecticOmega.transpose = -crtbpSymplecticOmega)
    ∧ ((crtbpVariationalMatrix H).transpose * crtbpSymplecticOmega
        + crtbpSymplecticOmega * crtbpVariationalMatrix H = 0)
    ∧ (∀ (u w : ℝ → (Fin 3 ⊕ Fin 3) → ℝ) (t0 : ℝ),
        (∀ p, HasDerivAt (fun t => u t p)
          (∑ r, crtbpVariationalMatrix H p r * u t0 r) t0) →
        (∀ q, HasDerivAt (fun t => w t q)
          (∑ s, crtbpVariationalMatrix H q s * w t0 s) t0) →
        HasDerivAt
          (fun t => ∑ p, ∑ q, u t p * (crtbpSymplecticOmega p q * w t q)) 0 t0) :=
  MorpheusHS2.hs2_rotating_crtbp_hamiltonian_symplecticity_hasDerivAt_real H hH

theorem hs2_broucke_monodromy_trace_and_floquet_projection_real
    (lamU theta : ℝ) (wv dv : Fin 3 → ℝ) (alpha : ℝ)
    (hlam : 1 < lamU) (hwv : 0 < ∑ i : Fin 3, (wv i) ^ 2) :
    (2 < lamU + lamU⁻¹)
    ∧ (((lamU + lamU⁻¹ + 2 + 2 * Real.cos theta) - 2 - (lamU + lamU⁻¹)) / 2
        = Real.cos theta)
    ∧ (∑ i : Fin 3, wv i * dv i = -alpha →
        alpha ^ 2 / (∑ i : Fin 3, (wv i) ^ 2) ≤ ∑ i : Fin 3, (dv i) ^ 2) :=
  MorpheusHS2.hs2_broucke_monodromy_trace_and_floquet_projection_real
    lamU theta wv dv alpha hlam hwv

theorem hs2_poncelet_regolith_braking_ode_hasDerivAt_real
    (aEff k vTdSq z zStop : ℝ)
    (hk : 0 < k) (hzStop : 0 < zStop) :
    (ponceletSpeedSq aEff k vTdSq 0 = vTdSq)
    ∧ HasDerivAt (ponceletSpeedSq aEff k vTdSq)
        (-2 * aEff - 2 * k * ponceletSpeedSq aEff k vTdSq z) z
    ∧ (let chi := k * zStop
       let zSink := zStop * Real.log (1 + 2 * chi) / (2 * chi)
       ponceletSpeedSq (vTdSq / (2 * zStop)) k vTdSq zSink = 0
       ∧ 0 < zSink ∧ zSink < zStop) :=
  MorpheusHS2.hs2_poncelet_regolith_braking_ode_hasDerivAt_real
    aEff k vTdSq z zStop hk hzStop

theorem hs2_rotating_asteroid_centrifugal_relief_and_coriolis_hasDerivAt_real
    (muB r r0 omega phi v0 g t : ℝ)
    (hmu : 0 < muB) (hr0 : 0 < r0) (hltr : r0 < r) :
    (0 ≤ omega ^ 2 * r * (Real.cos phi) ^ 2 →
      muB / r ^ 2 - omega ^ 2 * r * (Real.cos phi) ^ 2 < muB / r0 ^ 2)
    ∧ HasDerivAt (coriolisVerticalDrop v0 g) (v0 + g * t) t
    ∧ HasDerivAt (coriolisLateralDrift omega v0 g) (omega * coriolisVerticalDrop v0 g t) t
    ∧ (∀ (h g1 g2 t1 t2 : ℝ),
        0 < omega → 0 < h → 0 ≤ v0 → 0 < g1 → g1 < g2 → 0 < t1 → 0 < t2 →
        coriolisVerticalDrop v0 g1 t1 = h →
        coriolisVerticalDrop v0 g2 t2 = h →
        t2 < t1 ∧ coriolisLateralDrift omega v0 g2 t2 < coriolisLateralDrift omega v0 g1 t1) :=
  MorpheusHS2.hs2_rotating_asteroid_centrifugal_relief_and_coriolis_hasDerivAt_real
    muB r r0 omega phi v0 g t hmu hr0 hltr

end

end MorpheusHS2Challenge
