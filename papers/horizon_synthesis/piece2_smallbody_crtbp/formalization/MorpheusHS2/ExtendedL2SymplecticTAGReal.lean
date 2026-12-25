-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Morpheus HS-II Real Analysis Core — Part 2 (Theorems 6–10)

Universal Lean `4.36.0` + Mathlib4 (`v4.36.0`) extended-body `L₂` equilibrium-shifted
Hessian trace (`Matrix.trace`), `6×6` rotating CRTBP Hamiltonian symplecticity
(`Matrix.transpose`) and `HasDerivAt` Liouville symplectic conservation, Broucke–Floquet
minimum-norm projection, exact `HasDerivAt` Poncelet–Clark–Behringer regolith braking
ODE (`Real.exp`, `Real.log`), and `HasDerivAt` rotating-asteroid Coriolis descent relief
theorems over `ℝ` backing Sections 3.2–5.2 of `hexagon:2612.02569v1`.
-/

namespace MorpheusHS2

@[expose] public section

/-- Equilibrium-shifted `3×3` multipole Hessian perturbation at collinear `L₂` over `ℝ`. -/
public noncomputable def l2ShiftedHessian (jxx jyy jzz c3 c4 dx : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![(24 * jxx - 12 * jyy - 12 * jzz) * c4 - 6 * c3 * dx, 0, 0;
     0, (-12 * jxx + 9 * jyy + 3 * jzz) * c4 + 3 * c3 * dx, 0;
     0, 0, (-12 * jxx + 3 * jyy + 9 * jzz) * c4 + 3 * c3 * dx]

/-- Skew-symmetric `3×3` rotating-frame Coriolis coupling matrix `K`. -/
public def coriolisSkew3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -2, 0; 2, 0, 0; 0, 0, 0]

/-- Rotating CRTBP `6×6` symplectic form `Ω` on `(Fin 3 ⊕ Fin 3)`. -/
public def crtbpSymplecticOmega : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks coriolisSkew3 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (-(1 : Matrix (Fin 3) (Fin 3) ℝ)) 0

/-- Linearized `6×6` rotating CRTBP variational generator `A(H)` for `3×3` Hessian `H`. -/
public def crtbpVariationalMatrix (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) H (-coriolisSkew3)

/-- Closed-form squared vertical speed `q(z) = v(z)²` solving the Poncelet quadratic-drag
    regolith braking ODE `dq/dz = -2 a_eff - 2 k q` with `q(0) = v_td²`. -/
public noncomputable def ponceletSpeedSq (aEff k vTdSq z : ℝ) : ℝ :=
  ((aEff + k * vTdSq) * Real.exp (-2 * k * z) - aEff) / k

/-- Constant-acceleration vertical descent drop `z(t) = v₀ t + (1/2) g t²`. -/
public noncomputable def coriolisVerticalDrop (v0 g t : ℝ) : ℝ :=
  v0 * t + (1 / 2 : ℝ) * g * t ^ 2

/-- Constant-acceleration eastward lateral Coriolis drift
    `Δy(t) = ω ((1/2) v₀ t² + (1/6) g t³)`. -/
public noncomputable def coriolisLateralDrift (omega v0 g t : ℝ) : ℝ :=
  omega * ((1 / 2 : ℝ) * v0 * t ^ 2 + (1 / 6 : ℝ) * g * t ^ 3)

/-- Theorem 6 (HS-II §3.2, Thm 3.3): Extended-body collinear `L₂` linear radial
    equilibrium shift `Δx = -δF_x / (1 + 2 c₂)` zeroes the linearized radial force,
    preserves `3×3` `Matrix.trace` 3D Laplace tracelessness at the shifted equilibrium,
    and leaves transverse-minus-vertical quadrupole asymmetry `4 c₄` shift-invariant. -/
public theorem hs2_extended_l2_equilibrium_shift_and_laplace_trace_real
    (jxx jyy jzz c2 c3 c4 : ℝ) (hstiff : 1 + 2 * c2 ≠ 0) :
    let dfx := ((-6 * jxx + 3 * jyy + 3 * jzz) / 2) * c3
    let dx := -dfx / (1 + 2 * c2)
    ((1 + 2 * c2) * dx + dfx = 0)
    ∧ (Matrix.trace (l2ShiftedHessian jxx jyy jzz c3 c4 dx) = 0)
    ∧ (l2ShiftedHessian 0 (2 / 3) 0 c3 c4 (-c3 / (1 + 2 * c2)) 1 1
        - l2ShiftedHessian 0 (2 / 3) 0 c3 c4 (-c3 / (1 + 2 * c2)) 2 2
        = 4 * c4) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · simp [l2ShiftedHessian, Matrix.trace, Fin.sum_univ_three]
    ring
  · simp [l2ShiftedHessian]
    ring

private lemma coriolisSkew3_transpose : coriolisSkew3.transpose = -coriolisSkew3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coriolisSkew3]

/-- Theorem 7 (HS-II §4.1, Prop. 4.1): Skew-symmetry `Ωᵀ = -Ω`, universal infinitesimal
    Hamiltonian identity `A(H)ᵀ Ω + Ω A(H) = 0` for every symmetric `3×3` effective
    potential Hessian `Hᵀ = H`, and continuous-time `HasDerivAt` Liouville–Poincaré
    conservation `d/dt (u(t)ᵀ Ω w(t)) = 0` for all `C¹` variational trajectories. -/
public theorem hs2_rotating_crtbp_hamiltonian_symplecticity_hasDerivAt_real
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
          (fun t => ∑ p, ∑ q, u t p * (crtbpSymplecticOmega p q * w t q)) 0 t0) := by
  have hOmega : crtbpSymplecticOmega.transpose = -crtbpSymplecticOmega := by
    unfold crtbpSymplecticOmega
    rw [Matrix.fromBlocks_transpose, coriolisSkew3_transpose, Matrix.transpose_one,
        Matrix.transpose_neg, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_neg]
    simp
  have hSymp :
      (crtbpVariationalMatrix H).transpose * crtbpSymplecticOmega
        + crtbpSymplecticOmega * crtbpVariationalMatrix H = 0 := by
    unfold crtbpVariationalMatrix crtbpSymplecticOmega
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one, hH,
        Matrix.transpose_neg, coriolisSkew3_transpose, neg_neg,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp
  refine ⟨hOmega, hSymp, ?_⟩
  intro u w t0 hu hw
  let A := crtbpVariationalMatrix H
  let Ω := crtbpSymplecticOmega
  have hterm : ∀ p q : Fin 3 ⊕ Fin 3,
      HasDerivAt (fun t => u t p * (Ω p q * w t q))
        ((∑ r, A p r * u t0 r) * (Ω p q * w t0 q)
          + u t0 p * (Ω p q * ∑ s, A q s * w t0 s)) t0 := by
    intro p q
    exact (hu p).mul ((hw q).const_mul (Ω p q))
  have hsum_inner : ∀ p : Fin 3 ⊕ Fin 3,
      HasDerivAt (fun t => ∑ q : Fin 3 ⊕ Fin 3, u t p * (Ω p q * w t q))
        (∑ q : Fin 3 ⊕ Fin 3,
          ((∑ r, A p r * u t0 r) * (Ω p q * w t0 q)
            + u t0 p * (Ω p q * ∑ s, A q s * w t0 s))) t0 := by
    intro p
    have hfn :
        (fun t => ∑ q : Fin 3 ⊕ Fin 3, u t p * (Ω p q * w t q))
        = (∑ q : Fin 3 ⊕ Fin 3, fun t => u t p * (Ω p q * w t q)) := by
      ext t
      simp
    rw [hfn]
    exact HasDerivAt.sum fun q _ => hterm p q
  have hsum_outer :
      HasDerivAt (fun t => ∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, u t p * (Ω p q * w t q))
        (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3,
          ((∑ r, A p r * u t0 r) * (Ω p q * w t0 q)
            + u t0 p * (Ω p q * ∑ s, A q s * w t0 s))) t0 := by
    have hfn :
        (fun t => ∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, u t p * (Ω p q * w t q))
        = (∑ p : Fin 3 ⊕ Fin 3, fun t => ∑ q : Fin 3 ⊕ Fin 3, u t p * (Ω p q * w t q)) := by
      ext t
      simp
    rw [hfn]
    exact HasDerivAt.sum fun p _ => hsum_inner p
  have hentry : ∀ r s : Fin 3 ⊕ Fin 3,
      (∑ p : Fin 3 ⊕ Fin 3, A p r * Ω p s) + (∑ q : Fin 3 ⊕ Fin 3, Ω r q * A q s) = 0 := by
    intro r s
    have h0 := congr_fun (congr_fun hSymp r) s
    change (A.transpose * Ω + Ω * A) r s = (0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) r s at h0
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply] at h0
    exact h0
  have hzero :
      (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3,
        ((∑ r, A p r * u t0 r) * (Ω p q * w t0 q)
          + u t0 p * (Ω p q * ∑ s, A q s * w t0 s))) = 0 := by
    have hsplit :
        (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3,
          ((∑ r, A p r * u t0 r) * (Ω p q * w t0 q)
            + u t0 p * (Ω p q * ∑ s, A q s * w t0 s)))
        = (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, ∑ r : Fin 3 ⊕ Fin 3,
            u t0 r * w t0 q * (A p r * Ω p q))
          + (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
            u t0 p * w t0 s * (Ω p q * A q s)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => by ring
      · refine Finset.sum_congr rfl fun s _ => by ring
    have hleft :
        (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, ∑ r : Fin 3 ⊕ Fin 3,
          u t0 r * w t0 q * (A p r * Ω p q))
        = ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
          u t0 r * w t0 s * (∑ p : Fin 3 ⊕ Fin 3, A p r * Ω p s) := by
      rw [Finset.sum_comm]
      calc ∑ q : Fin 3 ⊕ Fin 3, ∑ p : Fin 3 ⊕ Fin 3, ∑ r : Fin 3 ⊕ Fin 3,
              u t0 r * w t0 q * (A p r * Ω p q)
          = ∑ q : Fin 3 ⊕ Fin 3, ∑ r : Fin 3 ⊕ Fin 3, ∑ p : Fin 3 ⊕ Fin 3,
              u t0 r * w t0 q * (A p r * Ω p q) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ r : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, ∑ p : Fin 3 ⊕ Fin 3,
              u t0 r * w t0 q * (A p r * Ω p q) := Finset.sum_comm
        _ = ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
              u t0 r * w t0 s * (∑ p : Fin 3 ⊕ Fin 3, A p r * Ω p s) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
    have hright :
        (∑ p : Fin 3 ⊕ Fin 3, ∑ q : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
          u t0 p * w t0 s * (Ω p q * A q s))
        = ∑ r : Fin 3 ⊕ Fin 3, ∑ s : Fin 3 ⊕ Fin 3,
          u t0 r * w t0 s * (∑ q : Fin 3 ⊕ Fin 3, Ω r q * A q s) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
    rw [hsplit, hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← mul_add, hentry r s, mul_zero]
  rw [← hzero]
  exact hsum_outer

/-- Theorem 8 (HS-II §4.2, Prop. 4.2): Broucke reciprocal-pair monodromy trace recovery
    (`1 < λ_u ⟹ 2 < λ_u + λ_u⁻¹` and `cos θ` extraction) and Euclidean minimum-norm
    optimality of single-burn oblique Floquet unstable-mode cancellation over `ℝ³`. -/
public theorem hs2_broucke_monodromy_trace_and_floquet_projection_real
    (lamU theta : ℝ) (wv dv : Fin 3 → ℝ) (alpha : ℝ)
    (hlam : 1 < lamU) (hwv : 0 < ∑ i : Fin 3, (wv i) ^ 2) :
    (2 < lamU + lamU⁻¹)
    ∧ (((lamU + lamU⁻¹ + 2 + 2 * Real.cos theta) - 2 - (lamU + lamU⁻¹)) / 2
        = Real.cos theta)
    ∧ (∑ i : Fin 3, wv i * dv i = -alpha →
        alpha ^ 2 / (∑ i : Fin 3, (wv i) ^ 2) ≤ ∑ i : Fin 3, (dv i) ^ 2) := by
  have hlam_pos : 0 < lamU := by linarith
  have hlam_ne : lamU ≠ 0 := ne_of_gt hlam_pos
  refine ⟨?_, by ring, ?_⟩
  · have hdiff : lamU + lamU⁻¹ - 2 = (lamU - 1) ^ 2 / lamU := by
      field_simp
      ring
    have hpos : 0 < (lamU - 1) ^ 2 / lamU := by
      have h1 : 0 < lamU - 1 := by linarith
      positivity
    linarith
  · intro hcancel
    rw [div_le_iff₀ hwv]
    simp only [Fin.sum_univ_three] at hwv hcancel ⊢
    have hpyth :
        (dv 0 ^ 2 + dv 1 ^ 2 + dv 2 ^ 2) * (wv 0 ^ 2 + wv 1 ^ 2 + wv 2 ^ 2)
          - (wv 0 * dv 0 + wv 1 * dv 1 + wv 2 * dv 2) ^ 2
        = (wv 0 * dv 1 - wv 1 * dv 0) ^ 2
          + (wv 0 * dv 2 - wv 2 * dv 0) ^ 2
          + (wv 1 * dv 2 - wv 2 * dv 1) ^ 2 := by
      ring
    have hnn :
        0 ≤ (wv 0 * dv 1 - wv 1 * dv 0) ^ 2
          + (wv 0 * dv 2 - wv 2 * dv 0) ^ 2
          + (wv 1 * dv 2 - wv 2 * dv 1) ^ 2 := by
      positivity
    have hcancel_sq : (wv 0 * dv 0 + wv 1 * dv 1 + wv 2 * dv 2) ^ 2 = alpha ^ 2 := by
      rw [hcancel]
      ring
    rw [hcancel_sq] at hpyth
    linarith

/-- Theorem 9 (HS-II §5.1, Prop. 5.1): Actual `HasDerivAt` solution of the quadratic-drag
    Poncelet–Clark–Behringer regolith braking ODE `dq/dz = -2 a_eff - 2 k q` over `ℝ`
    (`q(0) = v_td²`), exact stopping depth `z_sink = z_stop ln(1 + 2χ)/(2χ)` where
    `q(z_sink) = 0`, and strict aerodynamic shallowing `0 < z_sink < z_stop`. -/
public theorem hs2_poncelet_regolith_braking_ode_hasDerivAt_real
    (aEff k vTdSq z zStop : ℝ)
    (hk : 0 < k) (hzStop : 0 < zStop) :
    (ponceletSpeedSq aEff k vTdSq 0 = vTdSq)
    ∧ HasDerivAt (ponceletSpeedSq aEff k vTdSq)
        (-2 * aEff - 2 * k * ponceletSpeedSq aEff k vTdSq z) z
    ∧ (let chi := k * zStop
       let zSink := zStop * Real.log (1 + 2 * chi) / (2 * chi)
       ponceletSpeedSq (vTdSq / (2 * zStop)) k vTdSq zSink = 0
       ∧ 0 < zSink ∧ zSink < zStop) := by
  have hk_ne : k ≠ 0 := ne_of_gt hk
  have h0 : ponceletSpeedSq aEff k vTdSq 0 = vTdSq := by
    unfold ponceletSpeedSq
    simp [hk_ne]
  have hd_lin : HasDerivAt (fun x : ℝ => -2 * k * x) (-2 * k) z := by
    simpa using (hasDerivAt_id z).const_mul (-2 * k)
  have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-2 * k * x))
      (Real.exp (-2 * k * z) * (-2 * k)) z :=
    hd_lin.exp
  have hd_num :
      HasDerivAt (fun x : ℝ => (aEff + k * vTdSq) * Real.exp (-2 * k * x) - aEff)
        ((aEff + k * vTdSq) * (Real.exp (-2 * k * z) * (-2 * k))) z := by
    simpa using (hd_exp.const_mul (aEff + k * vTdSq)).sub_const aEff
  have hd_q :
      HasDerivAt (ponceletSpeedSq aEff k vTdSq)
        (-2 * aEff - 2 * k * ponceletSpeedSq aEff k vTdSq z) z := by
    unfold ponceletSpeedSq
    have hdiv := hd_num.div_const k
    convert hdiv using 1
    field_simp
    ring
  refine ⟨h0, hd_q, ?_⟩
  dsimp only
  let chi := k * zStop
  have hchi_pos : 0 < chi := mul_pos hk hzStop
  have h2chi_pos : 0 < 2 * chi := by linarith
  have h1p_pos : 0 < 1 + 2 * chi := by linarith
  have h1p_gt1 : 1 < 1 + 2 * chi := by linarith
  have hzStop_ne : zStop ≠ 0 := ne_of_gt hzStop
  have h2chi_ne : 2 * chi ≠ 0 := ne_of_gt h2chi_pos
  have hexp_arg :
      -2 * k * (zStop * Real.log (1 + 2 * chi) / (2 * chi))
      = -Real.log (1 + 2 * chi) := by
    dsimp [chi]
    field_simp
  have hstop :
      ponceletSpeedSq (vTdSq / (2 * zStop)) k vTdSq
        (zStop * Real.log (1 + 2 * chi) / (2 * chi)) = 0 := by
    unfold ponceletSpeedSq
    rw [hexp_arg, Real.exp_neg, Real.exp_log h1p_pos]
    have h1p_ne : 1 + 2 * chi ≠ 0 := ne_of_gt h1p_pos
    dsimp [chi] at h1p_ne ⊢
    field_simp
    ring
  have hlog_pos : 0 < Real.log (1 + 2 * chi) := Real.log_pos h1p_gt1
  have hzSink_pos : 0 < zStop * Real.log (1 + 2 * chi) / (2 * chi) := by
    positivity
  have hlog_lt : Real.log (1 + 2 * chi) < 2 * chi := by
    have hexp_gt : 1 + 2 * chi < Real.exp (2 * chi) := by
      have h := Real.add_one_lt_exp h2chi_ne
      linarith
    have hlt := Real.log_lt_log h1p_pos hexp_gt
    simpa [Real.log_exp] using hlt
  have hzSink_lt : zStop * Real.log (1 + 2 * chi) / (2 * chi) < zStop := by
    rw [div_lt_iff₀ h2chi_pos]
    nlinarith
  exact ⟨hstop, hzSink_pos, hzSink_lt⟩

/-- Theorem 10 (HS-II §5.2, Prop. 5.2): Rotating-asteroid `1/r²` + equatorial centrifugal
    relief law over `ℝ`, exact `HasDerivAt` verification of vertical drop and lateral
    Coriolis drift (`d(Δy)/dt = ω z(t)`), and strict lateral drift increase under weaker
    effective gravity `0 < g₁ < g₂` across any fixed positive descent drop `h`. -/
public theorem hs2_rotating_asteroid_centrifugal_relief_and_coriolis_hasDerivAt_real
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
        t2 < t1 ∧ coriolisLateralDrift omega v0 g2 t2 < coriolisLateralDrift omega v0 g1 t1) := by
  have hrelief :
      0 ≤ omega ^ 2 * r * (Real.cos phi) ^ 2 →
      muB / r ^ 2 - omega ^ 2 * r * (Real.cos phi) ^ 2 < muB / r0 ^ 2 := by
    intro hcent
    have hsq_lt : r0 ^ 2 < r ^ 2 := by nlinarith
    have hdiv_lt : muB / r ^ 2 < muB / r0 ^ 2 :=
      div_lt_div_of_pos_left hmu (by positivity) hsq_lt
    linarith
  have hd_drop : HasDerivAt (coriolisVerticalDrop v0 g) (v0 + g * t) t := by
    unfold coriolisVerticalDrop
    have h1 : HasDerivAt (fun x : ℝ => v0 * x) v0 t := by
      simpa using (hasDerivAt_id t).const_mul v0
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * g * x ^ 2)
        ((1 / 2 : ℝ) * g * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * g)
    convert h1.add h2 using 1
    ring
  have hd_drift :
      HasDerivAt (coriolisLateralDrift omega v0 g)
        (omega * coriolisVerticalDrop v0 g t) t := by
    unfold coriolisLateralDrift coriolisVerticalDrop
    have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * v0 * x ^ 2)
        ((1 / 2 : ℝ) * v0 * (2 * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * v0)
    have h2 : HasDerivAt (fun x : ℝ => (1 / 6 : ℝ) * g * x ^ 3)
        ((1 / 6 : ℝ) * g * (3 * t ^ (3 - 1))) t :=
      (hasDerivAt_pow 3 t).const_mul ((1 / 6 : ℝ) * g)
    convert (h1.add h2).const_mul omega using 1
    ring
  refine ⟨hrelief, hd_drop, hd_drift, ?_⟩
  intro h g1 g2 t1 t2 homega hh hv0 hg1 hg12 ht1 ht2 hdrop1 hdrop2
  unfold coriolisVerticalDrop at hdrop1 hdrop2
  have ht2_lt_t1 : t2 < t1 := by
    by_contra hnot
    have hle : t1 ≤ t2 := le_of_not_gt hnot
    have hsq_le : t1 ^ 2 ≤ t2 ^ 2 := by nlinarith
    have hg_lt : g1 * t2 ^ 2 < g2 * t2 ^ 2 := by
      have ht2_sq : 0 < t2 ^ 2 := by positivity
      nlinarith
    nlinarith
  refine ⟨ht2_lt_t1, ?_⟩
  unfold coriolisLateralDrift
  have hid1 : (1 / 2 : ℝ) * v0 * t1 ^ 2 + (1 / 6 : ℝ) * g1 * t1 ^ 3
      = (1 / 3 : ℝ) * h * t1 + (1 / 6 : ℝ) * v0 * t1 ^ 2 := by
    nlinarith [hdrop1]
  have hid2 : (1 / 2 : ℝ) * v0 * t2 ^ 2 + (1 / 6 : ℝ) * g2 * t2 ^ 3
      = (1 / 3 : ℝ) * h * t2 + (1 / 6 : ℝ) * v0 * t2 ^ 2 := by
    nlinarith [hdrop2]
  rw [hid1, hid2]
  have hsq_lt : t2 ^ 2 < t1 ^ 2 := by nlinarith
  have hinner :
      (1 / 3 : ℝ) * h * t2 + (1 / 6 : ℝ) * v0 * t2 ^ 2
      < (1 / 3 : ℝ) * h * t1 + (1 / 6 : ℝ) * v0 * t1 ^ 2 := by
    nlinarith
  exact mul_lt_mul_of_pos_left hinner homega

end

end MorpheusHS2
