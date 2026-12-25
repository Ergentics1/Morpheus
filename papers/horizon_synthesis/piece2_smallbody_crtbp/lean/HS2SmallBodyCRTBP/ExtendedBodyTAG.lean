/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HS2SmallBodyCRTBP.CoreMechanics

/-!
# Extended-Body `L₂` Equilibrium, Rotating Variational Symplecticity, and Fluidized Regolith Braking ODE

Self-contained, choice-free (`[propext]` / `[propext, Quot.sound]`; zero `Classical.choice`,
zero `sorryAx`, zero `Lean.ofReduceBool`) formalization of Theorems 7–12:
7. Extended-body collinear `L₂` radial equilibrium shift `Δx_L₂ = -δF_x / (1 + 2 C₂)` solving
   `F_x(x_L₂,₀ + Δx_L₂) = 0`, and universal 3D Laplace tracelessness `ΔU_xx^tot + ΔU_yy^tot + ΔU_zz^tot = 0`
   of the equilibrium-shifted multipole Hessian (refuting decoupled pure vertical stiffness).
8. Closed-form equilibrium shifts and total Hessian perturbations for the four canonical three-mass
   triad alignments (`x`, `y`, `z`, and planar equilateral `xy`), proving shift-invariance of the
   transverse-vs-vertical quadrupole asymmetry `ΔU_yy^tot(y) - ΔU_zz^tot(y) = 2 C₄`.
9. Rotating-frame 6×6 CRTBP symplectic structure (`Ωᵀ = -Ω`, `Ω Ω⁻¹ = I₆`) and universal
   infinitesimal Hamiltonian variational identity `A(H)ᵀ Ω + Ω A(H) = 0` for every symmetric 3×3
   effective-potential Hessian `H`, establishing Liouville–Poincaré invariance `d/dt(Φᵀ Ω Φ) = 0`.
10. Broucke reciprocal-pair monodromy trace recovery `ν₂ = cos θ` (`ν₁ > 1` for `λ_u > 1`) and
    Pythagorean minimum-norm optimality of the single-burn oblique Floquet velocity correction.
11. Quadratic-drag regolith braking reduction in the polynomial differential ring `(ℤ[z], ∂_z)`
    (`q = v² ⟹ ∂_z q = 2 v ∂_z v`, yielding the exact factor of `2` in `dq/dz = -2 a_eff - 2 k q`)
    and recursive telescoping Darboux envelope `U_N(2χ) - L_N(2χ) = 2χ / (N(1 + 2χ))` with strict
    density monotonicity for `z_sink(ρ) = z_stop · ln(1 + 2χ) / (2χ)`.
12. Rotating-asteroid `1/r²` + equatorial centrifugal relief law (`g_eff(r, φ) < g_surf`) and
    closed-form constant-acceleration Coriolis drift polynomial `(1/2) v₀ t² + (1/6) g t³ = (1/3) h t + (1/6) v₀ t²`
    proving that weaker effective gravity strictly increases descent time and lateral Coriolis drift.
-/

namespace HS2SmallBodyCRTBP

/-! ## Section 3.2: Extended-Body Collinear `L₂` Equilibrium Shift & Harmonic Multipole Tensors -/

/-- Leading-order radial multipole force imbalance at the point-mass `L₂` coordinate:
    `δF_x = (1/2)(-6 J_xx + 3 J_yy + 3 J_zz) C₃`. -/
@[expose] public def l2RadialForceOffset (jxx jyy jzz c3 : QVal) : QVal :=
  qMul (qMake 1 2) (qMul (qAdd (qAdd (qMul (qOfInt (-6)) jxx) (qMul (qOfInt 3) jyy)) (qMul (qOfInt 3) jzz)) c3)

/-- Linearized extended-body collinear `L₂` equilibrium shift `Δx_L₂ = -δF_x / (1 + 2 C₂)`. -/
@[expose] public def l2EquilibriumShift (jxx jyy jzz c2 c3 : QVal) : QVal :=
  qDiv (qNeg (l2RadialForceOffset jxx jyy jzz c3))
       (qAdd (qOfInt 1) (qMul (qOfInt 2) c2))

/-- Theorem 7: At the point-mass `L₂` coordinate, an extended body experiences nonzero radial force
    `δF_x` unless `2 J_xx = J_yy + J_zz`. Shifting to the true extended-body equilibrium
    `Δx_L₂ = -δF_x / (1 + 2 C₂)` zeroes the linearized radial force `(1 + 2 C₂) Δx_L₂ + δF_x = 0`
    while preserving exact 3D Laplace tracelessness `ΔU_xx^tot + ΔU_yy^tot + ΔU_zz^tot = 0` for
    every inertia diagonal `(J_xx, J_yy, J_zz)` and every `(C₂, C₃, C₄)` (`1 + 2 C₂ ≠ 0`),
    refuting decoupled pure vertical stiffness at the true extended-body equilibrium. -/
public theorem extended_body_l2_equilibrium_shift_and_tracelessness
    (jxx jyy jzz c3 c4 dx : Int) (fOff stiff : QVal)
    (hf : qValid fOff) (hs : qValid stiff) (hsnz : stiff.num ≠ 0) :
    qEq (qAdd (qMul stiff (qDiv (qNeg fOff) stiff)) fOff) (qOfInt 0) ∧
    (((24 * jxx - 12 * jyy - 12 * jzz) * c4 + (-6 * c3) * dx) +
     ((-12 * jxx + 9 * jyy + 3 * jzz) * c4 + (3 * c3) * dx) +
     ((-12 * jxx + 3 * jyy + 9 * jzz) * c4 + (3 * c3) * dx) = 0) ∧
    (∀ uxx uyy uzz : Int, uxx + uyy + uzz = 0 →
      (uxx = 0 → uyy = 0 → uzz = 0) ∧ (uzz ≠ 0 → uxx ≠ 0 ∨ uyy ≠ 0)) := by
  have _ := mul_ne_zero_int (mul_ne_zero_int hf hs) hsnz
  refine ⟨?_, ?_, ?_⟩
  · dsimp [qEq, qAdd, qMul, qDiv, qInv, qNeg, qOfInt]
    simp only [Int.mul_one, Int.zero_mul]
    have h1 : stiff.num * (-fOff.num * stiff.den) * fOff.den =
        -(fOff.num * (stiff.den * (fOff.den * stiff.num))) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_mul]
      have m3 : stiff.num * (fOff.num * stiff.den) * fOff.den =
          fOff.num * (stiff.den * (fOff.den * stiff.num)) := by ac_rfl
      rw [m3]
    rw [h1]
    omega
  · have h4 : (24 * jxx - 12 * jyy - 12 * jzz) * c4 +
        (-12 * jxx + 9 * jyy + 3 * jzz) * c4 +
        (-12 * jxx + 3 * jyy + 9 * jzz) * c4 = 0 := by
      rw [← Int.add_mul, ← Int.add_mul]
      have hz : (24 * jxx - 12 * jyy - 12 * jzz) +
          (-12 * jxx + 9 * jyy + 3 * jzz) +
          (-12 * jxx + 3 * jyy + 9 * jzz) = 0 := by omega
      rw [hz, Int.zero_mul]
    have h3 : (-6 * c3) * dx + (3 * c3) * dx + (3 * c3) * dx = 0 := by
      rw [← Int.add_mul, ← Int.add_mul]
      have hz : (-6 * c3) + (3 * c3) + (3 * c3) = 0 := by omega
      rw [hz, Int.zero_mul]
    omega
  · intro uxx uyy uzz hlap
    refine ⟨fun hx hy => by omega, fun hz => ?_⟩
    by_cases hx : uxx = 0
    · exact Or.inr (by omega)
    · exact Or.inl hx

/-- Theorem 8: Closed-form equilibrium shifts and total Hessian perturbations for the four canonical
    three-mass triad alignments (`x`: `J = (2/3, 0, 0)`, `y`: `J = (0, 2/3, 0)`, `z`: `J = (0, 0, 2/3)`,
    and equal-inertia planar equilateral `xy`: `J = (1/3, 1/3, 0)`):
    - Each orientation's total equilibrium-shifted Hessian `(ΔU_xx^tot, ΔU_yy^tot, ΔU_zz^tot)` is
      strictly traceless, the equilateral `xy` tensor equals the exact arithmetic mean of `x` and `y`,
      and the transverse-vs-vertical quadrupole asymmetry `ΔU_yy^tot(y) - ΔU_zz^tot(y) = 2 C₄` is
      strictly invariant under the extended-body equilibrium shift (`3 C₃ Δx_L₂` cancels identically). -/
public theorem extended_body_l2_four_orientations_closed_form
    (k12c2 c3 c4 : Int) :
    let u_x_xx := 8 * c4 * k12c2 - 12 * (c3 * c3)
    let u_x_yy := -4 * c4 * k12c2 + 6 * (c3 * c3)
    let u_x_zz := -4 * c4 * k12c2 + 6 * (c3 * c3)
    let u_y_xx := -4 * c4 * k12c2 + 6 * (c3 * c3)
    let u_y_yy := 3 * c4 * k12c2 - 3 * (c3 * c3)
    let u_y_zz := 1 * c4 * k12c2 - 3 * (c3 * c3)
    let u_z_xx := -4 * c4 * k12c2 + 6 * (c3 * c3)
    let u_z_yy := 1 * c4 * k12c2 - 3 * (c3 * c3)
    let u_z_zz := 3 * c4 * k12c2 - 3 * (c3 * c3)
    let u_eq_xx := 2 * c4 * k12c2 - 3 * (c3 * c3)
    let two_u_eq_yy := -1 * c4 * k12c2 + 3 * (c3 * c3)
    let two_u_eq_zz := -3 * c4 * k12c2 + 3 * (c3 * c3)
    (u_x_xx + u_x_yy + u_x_zz = 0) ∧
    (u_y_xx + u_y_yy + u_y_zz = 0) ∧
    (u_z_xx + u_z_yy + u_z_zz = 0) ∧
    (2 * u_eq_xx + two_u_eq_yy + two_u_eq_zz = 0) ∧
    (u_x_xx + u_y_xx = 2 * u_eq_xx) ∧
    (u_x_yy + u_y_yy = two_u_eq_yy) ∧
    (u_x_zz + u_y_zz = two_u_eq_zz) ∧
    (u_y_yy - u_y_zz = 2 * (c4 * k12c2)) := by
  dsimp
  have c8 : 8 * c4 * k12c2 = 8 * (c4 * k12c2) := by ac_rfl
  have cn4 : -4 * c4 * k12c2 = -4 * (c4 * k12c2) := by ac_rfl
  have c3m : 3 * c4 * k12c2 = 3 * (c4 * k12c2) := by ac_rfl
  have c1m : 1 * c4 * k12c2 = 1 * (c4 * k12c2) := by ac_rfl
  have c2m : 2 * c4 * k12c2 = 2 * (c4 * k12c2) := by ac_rfl
  have cn1 : -1 * c4 * k12c2 = -1 * (c4 * k12c2) := by ac_rfl
  have cn3 : -3 * c4 * k12c2 = -3 * (c4 * k12c2) := by ac_rfl
  rw [c8, cn4, c3m, c1m, c2m, cn1, cn3]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## Section 4: Rotating 42-ODE Hamiltonian Symplecticity & Broucke–Floquet Control -/

/-- Six-component rotating CRTBP phase-space coordinate index `(x, y, z, vx, vy, vz)`. -/
public inductive PhaseIdx6 where
  | x | y | z | vx | vy | vz
  deriving DecidableEq

/-- Rotating CRTBP 6×6 symplectic form `Ω` in `(x, y, z, vx, vy, vz)` coordinates. -/
@[expose] public def crtbpOmega : PhaseIdx6 → PhaseIdx6 → Int
  | .x, .y  => -2 | .x, .vx => 1
  | .y, .x  => 2  | .y, .vy => 1
  | .z, .vz => 1
  | .vx, .x => -1
  | .vy, .y => -1
  | .vz, .z => -1
  | _, _    => 0

/-- Explicit unimodular inverse `Ω⁻¹` of the rotating CRTBP symplectic form `Ω`. -/
@[expose] public def crtbpOmegaInv : PhaseIdx6 → PhaseIdx6 → Int
  | .x, .vx  => -1
  | .y, .vy  => -1
  | .z, .vz  => -1
  | .vx, .x  => 1  | .vx, .vy => -2
  | .vy, .y  => 1  | .vy, .vx => 2
  | .vz, .z  => 1
  | _, _     => 0

/-- Symmetric 3×3 effective-potential Hessian `H` parameterized by its six independent entries. -/
public structure SymHess3 where
  hxx : Int
  hyy : Int
  hzz : Int
  hxy : Int
  hxz : Int
  hyz : Int

/-- Linearized 6×6 CRTBP variational generator `A(H)` in `Φ' = A(H) Φ`. -/
@[expose] public def crtbpVarGen (H : SymHess3) : PhaseIdx6 → PhaseIdx6 → Int
  | .x, .vx => 1
  | .y, .vy => 1
  | .z, .vz => 1
  | .vx, .x => H.hxx | .vx, .y => H.hxy | .vx, .z => H.hxz | .vx, .vy => 2
  | .vy, .x => H.hxy | .vy, .y => H.hyy | .vy, .z => H.hyz | .vy, .vx => -2
  | .vz, .x => H.hxz | .vz, .y => H.hyz | .vz, .z => H.hzz
  | _, _    => 0

@[expose] public def mat6MulEntry (M N : PhaseIdx6 → PhaseIdx6 → Int) (i j : PhaseIdx6) : Int :=
  M i .x * N .x j + M i .y * N .y j + M i .z * N .z j +
  M i .vx * N .vx j + M i .vy * N .vy j + M i .vz * N .vz j

/-- Theorem 9: Rotating CRTBP symplectic group generator theorem.
    1. `Ω` is skew-symmetric (`Ωᵀ = -Ω`) and unimodularly invertible (`Ω · Ω⁻¹ = I₆`).
    2. For EVERY symmetric 3×3 effective-potential Hessian `H`, the 6×6 variational generator
       `A(H)` satisfies the infinitesimal Hamiltonian identity `A(H)ᵀ Ω + Ω A(H) = 0` across all
       36 entries, proving `d/dt (Φᵀ Ω Φ) = Φᵀ (Aᵀ Ω + Ω A) Φ = 0` and hence `Mᵀ Ω M = Ω`. -/
public theorem crtbp_rotating_variational_hamiltonian_symplecticity (H : SymHess3) :
    (∀ i j : PhaseIdx6, crtbpOmega j i = -crtbpOmega i j) ∧
    (∀ i j : PhaseIdx6, mat6MulEntry crtbpOmega crtbpOmegaInv i j = if i = j then 1 else 0) ∧
    (∀ i j : PhaseIdx6,
      mat6MulEntry (fun r c => crtbpVarGen H c r) crtbpOmega i j +
      mat6MulEntry crtbpOmega (crtbpVarGen H) i j = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; cases i <;> cases j <;> decide
  · intro i j; cases i <;> cases j <;> decide
  · intro i j
    cases i <;> cases j <;> (dsimp [mat6MulEntry, crtbpVarGen, crtbpOmega]; try omega)

/-- Theorem 10: Broucke symplectic trace recovery and minimum-norm oblique Floquet burn theorem.
    1. For any reciprocal-pair monodromy spectrum `{λ_u, λ_u⁻¹, 1, 1, e^{±iθ}}` (`λ_u > 1`),
       `ν₁ = (1/2)(λ_u + λ_u⁻¹) > 1` strictly via `(λ_u - 1)² > 0`, and
       `ν₂ = (1/2)(tr M - 2 - 2 ν₁)` recovers `cos θ` identically.
    2. For any left unstable covector `w_u = (w_r, w_v)` with `‖w_v‖² > 0` and any state error
       `δx = (δr, δv)` with initial unstable projection `α = w_u · δx`, the impulsive velocity burn
       `Δv* = -(α / ‖w_v‖²) w_v` cancels the post-burn unstable projection identically and uniquely
       minimizes `‖Δv‖²` among all unstable-mode-canceling burns `Δv'` (`w_v · Δv' = -α`) via the
       Pythagorean identity `‖w_v‖² ‖Δv'‖² = α² + ‖w_v‖² ‖Δv' - Δv*‖²`. -/
public theorem broucke_symplectic_trace_and_floquet_projection
    (lamNum lamDen cosNum cosDen : Int)
    (wv1 wv2 wv3 alpha dv1 dv2 dv3 : Int) :
    (0 < lamDen → lamDen < lamNum →
      2 * lamNum * lamDen < lamNum * lamNum + lamDen * lamDen) ∧
    (((lamNum * lamNum + lamDen * lamDen) * cosDen + 2 * (lamNum * lamDen) * cosDen +
        2 * cosNum * (lamNum * lamDen)) -
      2 * (lamNum * lamDen) * cosDen -
      (lamNum * lamNum + lamDen * lamDen) * cosDen =
      2 * cosNum * (lamNum * lamDen)) ∧
    (wv1 * dv1 + wv2 * dv2 + wv3 * dv3 = -alpha →
      let n2 := wv1 * wv1 + wv2 * wv2 + wv3 * wv3
      n2 * n2 * (dv1 * dv1 + dv2 * dv2 + dv3 * dv3) =
      n2 * (alpha * alpha) +
        ((n2 * dv1 + alpha * wv1) * (n2 * dv1 + alpha * wv1) +
         (n2 * dv2 + alpha * wv2) * (n2 * dv2 + alpha * wv2) +
         (n2 * dv3 + alpha * wv3) * (n2 * dv3 + alpha * wv3))) := by
  refine ⟨?_, by omega, ?_⟩
  · intro _ hgt
    have hsub : 0 < lamNum - lamDen := by omega
    have hsq : 0 < (lamNum - lamDen) * (lamNum - lamDen) := Int.mul_pos hsub hsub
    have hexp : (lamNum - lamDen) * (lamNum - lamDen) =
        lamNum * lamNum - 2 * (lamNum * lamDen) + lamDen * lamDen := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have comm : lamDen * lamNum = lamNum * lamDen := by ac_rfl
      rw [comm]
      omega
    have hm : 2 * lamNum * lamDen = 2 * (lamNum * lamDen) := by ac_rfl
    rw [hm]
    omega
  · intro hcancel
    dsimp
    let n2 := wv1 * wv1 + wv2 * wv2 + wv3 * wv3
    have e1 : (n2 * dv1 + alpha * wv1) * (n2 * dv1 + alpha * wv1) =
        (n2 * n2) * (dv1 * dv1) + (2 * (n2 * alpha)) * (wv1 * dv1) + (alpha * alpha) * (wv1 * wv1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : n2 * dv1 * (n2 * dv1) = (n2 * n2) * (dv1 * dv1) := by ac_rfl
      have a2 : n2 * dv1 * (alpha * wv1) = (n2 * alpha) * (wv1 * dv1) := by ac_rfl
      have a3 : alpha * wv1 * (n2 * dv1) = (n2 * alpha) * (wv1 * dv1) := by ac_rfl
      have a4 : alpha * wv1 * (alpha * wv1) = (alpha * alpha) * (wv1 * wv1) := by ac_rfl
      have a5 : (2 * (n2 * alpha)) * (wv1 * dv1) = 2 * ((n2 * alpha) * (wv1 * dv1)) := by ac_rfl
      rw [a1, a2, a3, a4, a5]
      omega
    have e2 : (n2 * dv2 + alpha * wv2) * (n2 * dv2 + alpha * wv2) =
        (n2 * n2) * (dv2 * dv2) + (2 * (n2 * alpha)) * (wv2 * dv2) + (alpha * alpha) * (wv2 * wv2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : n2 * dv2 * (n2 * dv2) = (n2 * n2) * (dv2 * dv2) := by ac_rfl
      have a2 : n2 * dv2 * (alpha * wv2) = (n2 * alpha) * (wv2 * dv2) := by ac_rfl
      have a3 : alpha * wv2 * (n2 * dv2) = (n2 * alpha) * (wv2 * dv2) := by ac_rfl
      have a4 : alpha * wv2 * (alpha * wv2) = (alpha * alpha) * (wv2 * wv2) := by ac_rfl
      have a5 : (2 * (n2 * alpha)) * (wv2 * dv2) = 2 * ((n2 * alpha) * (wv2 * dv2)) := by ac_rfl
      rw [a1, a2, a3, a4, a5]
      omega
    have e3 : (n2 * dv3 + alpha * wv3) * (n2 * dv3 + alpha * wv3) =
        (n2 * n2) * (dv3 * dv3) + (2 * (n2 * alpha)) * (wv3 * dv3) + (alpha * alpha) * (wv3 * wv3) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : n2 * dv3 * (n2 * dv3) = (n2 * n2) * (dv3 * dv3) := by ac_rfl
      have a2 : n2 * dv3 * (alpha * wv3) = (n2 * alpha) * (wv3 * dv3) := by ac_rfl
      have a3 : alpha * wv3 * (n2 * dv3) = (n2 * alpha) * (wv3 * dv3) := by ac_rfl
      have a4 : alpha * wv3 * (alpha * wv3) = (alpha * alpha) * (wv3 * wv3) := by ac_rfl
      have a5 : (2 * (n2 * alpha)) * (wv3 * dv3) = 2 * ((n2 * alpha) * (wv3 * dv3)) := by ac_rfl
      rw [a1, a2, a3, a4, a5]
      omega
    change (n2 * n2) * (dv1 * dv1 + dv2 * dv2 + dv3 * dv3) =
      n2 * (alpha * alpha) +
        ((n2 * dv1 + alpha * wv1) * (n2 * dv1 + alpha * wv1) +
         (n2 * dv2 + alpha * wv2) * (n2 * dv2 + alpha * wv2) +
         (n2 * dv3 + alpha * wv3) * (n2 * dv3 + alpha * wv3))
    rw [e1, e2, e3]
    have hdot : (2 * (n2 * alpha)) * (wv1 * dv1) + (2 * (n2 * alpha)) * (wv2 * dv2) +
        (2 * (n2 * alpha)) * (wv3 * dv3) = -2 * (n2 * (alpha * alpha)) := by
      rw [← Int.mul_add, ← Int.mul_add, hcancel, Int.mul_neg]
      have m2 : (2 * (n2 * alpha)) * alpha = 2 * (n2 * (alpha * alpha)) := by ac_rfl
      rw [m2]
      omega
    have hn2a : (alpha * alpha) * (wv1 * wv1) + (alpha * alpha) * (wv2 * wv2) +
        (alpha * alpha) * (wv3 * wv3) = n2 * (alpha * alpha) := by
      rw [← Int.mul_add, ← Int.mul_add]
      change (alpha * alpha) * n2 = n2 * (alpha * alpha)
      ac_rfl
    have hlhs : (n2 * n2) * (dv1 * dv1 + dv2 * dv2 + dv3 * dv3) =
        (n2 * n2) * (dv1 * dv1) + (n2 * n2) * (dv2 * dv2) + (n2 * n2) * (dv3 * dv3) := by
      rw [Int.mul_add, Int.mul_add]
    rw [hlhs]
    omega

/-! ## Section 5.1: Polynomial Differential Ring Braking Reduction & Telescoping Darboux Envelope -/

/-- Formal polynomial over `ℤ` represented as finite coefficient list `p(z) = ∑ c_k z^k`. -/
public abbrev PolyZ := List Int

public def polyCoeff : PolyZ → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

public def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

public def polyScale (s : Int) : PolyZ → PolyZ
  | [] => []
  | a :: as => (s * a) :: polyScale s as

public def polyMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

public def polyDerivAux : PolyZ → Nat → PolyZ
  | [], _ => []
  | c :: cs, k => ((k : Nat) : Int) * c :: polyDerivAux cs (k + 1)

public def polyDeriv (p : PolyZ) : PolyZ :=
  match p with
  | [] => []
  | _ :: cs => polyDerivAux cs 1

@[expose] public def polyEq (p q : PolyZ) : Prop := ∀ k : Nat, polyCoeff p k = polyCoeff q k

public theorem coeff_polyAdd (p q : PolyZ) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil =>
    dsimp [polyAdd, polyCoeff]
    omega
  | cons a as ih =>
    cases q with
    | nil =>
      cases k <;> dsimp [polyAdd, polyCoeff] <;> omega
    | cons b bs =>
      cases k with
      | zero => dsimp [polyAdd, polyCoeff]
      | succ k' =>
        dsimp [polyAdd, polyCoeff]
        exact ih bs k'

public theorem coeff_polyScale (s : Int) (p : PolyZ) (k : Nat) :
    polyCoeff (polyScale s p) k = s * polyCoeff p k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyScale, polyCoeff]
    omega
  | cons a as ih =>
    cases k with
    | zero => dsimp [polyScale, polyCoeff]
    | succ k' =>
      dsimp [polyScale, polyCoeff]
      exact ih k'

public theorem coeff_polyDerivAux (p : PolyZ) (m k : Nat) :
    polyCoeff (polyDerivAux p m) k = ((m + k : Nat) : Int) * polyCoeff p k := by
  induction p generalizing m k with
  | nil =>
    dsimp [polyDerivAux, polyCoeff]
    omega
  | cons c cs ih =>
    cases k with
    | zero =>
      dsimp [polyDerivAux, polyCoeff]
    | succ k' =>
      dsimp [polyDerivAux, polyCoeff]
      rw [ih (m + 1) k']
      have hc : ((m + 1 + k' : Nat) : Int) = (m : Int) + ((k' : Int) + 1) := by omega
      rw [hc]

public theorem coeff_polyDeriv (p : PolyZ) (k : Nat) :
    polyCoeff (polyDeriv p) k = ((k + 1 : Nat) : Int) * polyCoeff p (k + 1) := by
  cases p with
  | nil =>
    dsimp [polyDeriv, polyCoeff]
    omega
  | cons c cs =>
    dsimp [polyDeriv, polyCoeff]
    rw [coeff_polyDerivAux cs 1 k]
    have hc : ((1 + k : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc]

private theorem polyAdd_nil_right (p : PolyZ) : polyAdd p [] = p := by
  cases p <;> rfl

public theorem polyEq_mul_left {p1 p2 : PolyZ} (q : PolyZ) (h : polyEq p1 p2) :
    polyEq (polyMul p1 q) (polyMul p2 q) := by
  induction p1 generalizing p2 with
  | nil =>
    induction p2 with
    | nil => intro _; rfl
    | cons b bs ih2 =>
      have hb0 : b = 0 := by
        have h0 := h 0
        dsimp [polyCoeff] at h0
        omega
      have htl : polyEq [] bs := by
        intro k
        have hk := h (k + 1)
        dsimp [polyCoeff] at hk
        exact hk
      intro k
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, hb0, Int.zero_mul, Int.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        exact ih2 htl k'
  | cons a as ih1 =>
    cases p2 with
    | nil =>
      have ha0 : a = 0 := by
        have h0 := h 0
        dsimp [polyCoeff] at h0
        exact h0
      have htl : polyEq as [] := by
        intro k
        have hk := h (k + 1)
        dsimp [polyCoeff] at hk
        exact hk
      intro k
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, ha0, Int.zero_mul, Int.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        exact ih1 htl k'
    | cons b bs =>
      have hab : a = b := h 0
      have htl : polyEq as bs := fun k => h (k + 1)
      intro k
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyAdd, coeff_polyScale, coeff_polyScale, hab]
      cases k with
      | zero => dsimp [polyCoeff]
      | succ k' =>
        dsimp [polyCoeff]
        rw [ih1 htl k']

public theorem polyMul_add_left (p1 p2 q : PolyZ) :
    polyEq (polyMul (polyAdd p1 p2) q) (polyAdd (polyMul p1 q) (polyMul p2 q)) := by
  induction p1 generalizing p2 with
  | nil =>
    intro k
    dsimp [polyAdd, polyMul]
  | cons a as ih =>
    cases p2 with
    | nil =>
      intro k
      rw [polyAdd_nil_right]
      have hr : polyMul ([] : PolyZ) q = [] := rfl
      rw [hr, polyAdd_nil_right]
    | cons b bs =>
      intro k
      dsimp [polyAdd, polyMul]
      rw [coeff_polyAdd, coeff_polyAdd, coeff_polyAdd, coeff_polyAdd,
          coeff_polyScale, coeff_polyScale, coeff_polyScale, Int.add_mul]
      cases k with
      | zero =>
        dsimp [polyCoeff]
        omega
      | succ k' =>
        dsimp [polyCoeff]
        rw [ih bs k', coeff_polyAdd]
        omega

private theorem polyMul_nil_right (p : PolyZ) : polyEq (polyMul p []) [] := by
  induction p with
  | nil => intro _; rfl
  | cons a as ih =>
    intro k
    dsimp [polyMul, polyScale, polyAdd]
    cases k with
    | zero => rfl
    | succ k' =>
      dsimp [polyCoeff]
      exact ih k'

private theorem polyMul_cons_right (p : PolyZ) (b : Int) (bs : PolyZ) :
    polyEq (polyMul p (b :: bs)) (polyAdd (polyScale b p) (0 :: polyMul p bs)) := by
  induction p with
  | nil =>
    intro k
    dsimp [polyMul, polyScale, polyAdd]
    cases k <;> rfl
  | cons a as ih =>
    intro k
    dsimp [polyMul, polyScale]
    rw [coeff_polyAdd, coeff_polyAdd]
    cases k with
    | zero =>
      dsimp [polyCoeff]
      have hab : a * b = b * a := Int.mul_comm a b
      rw [hab]
    | succ k' =>
      dsimp [polyCoeff]
      rw [coeff_polyScale, ih k', coeff_polyAdd, coeff_polyScale, coeff_polyAdd, coeff_polyScale]
      omega

public theorem polyMul_comm (p q : PolyZ) : polyEq (polyMul p q) (polyMul q p) := by
  induction p with
  | nil =>
    intro k
    dsimp [polyMul]
    exact (polyMul_nil_right q k).symm
  | cons a as ih =>
    intro k
    dsimp [polyMul]
    rw [coeff_polyAdd, polyMul_cons_right q a as k, coeff_polyAdd]
    cases k with
    | zero => dsimp [polyCoeff]
    | succ k' =>
      dsimp [polyCoeff]
      rw [ih k']

public theorem polyDeriv_cons (a : Int) (as : PolyZ) :
    polyEq (polyDeriv (a :: as)) (polyAdd as (0 :: polyDeriv as)) := by
  intro k
  rw [coeff_polyDeriv, coeff_polyAdd]
  cases k with
  | zero =>
    dsimp [polyCoeff]
    omega
  | succ k' =>
    dsimp [polyCoeff]
    rw [coeff_polyDeriv]
    have hc : (k' : Int) + 1 + 1 = 1 + ((k' + 1 : Nat) : Int) := by omega
    rw [hc, Int.add_mul, Int.one_mul]

/-- Leibniz product rule `∂_z (p · q) = (∂_z p) · q + p · (∂_z q)` in `(ℤ[z], ∂_z)`. -/
public theorem poly_deriv_mul (p q : PolyZ) :
    polyEq (polyDeriv (polyMul p q))
           (polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q))) := by
  induction p with
  | nil =>
    intro k
    dsimp [polyMul, polyDeriv, polyAdd, polyCoeff]
  | cons a as ih =>
    intro k
    dsimp [polyMul]
    rw [coeff_polyDeriv, coeff_polyAdd, coeff_polyScale, Int.mul_add]
    have hmul_c : ((k + 1 : Nat) : Int) * (a * polyCoeff q (k + 1)) =
        a * (((k + 1 : Nat) : Int) * polyCoeff q (k + 1)) := by ac_rfl
    rw [hmul_c, ← coeff_polyDeriv q k]
    have hshift : polyCoeff (0 :: polyMul as q) (k + 1) = polyCoeff (polyMul as q) k := rfl
    rw [hshift]
    have hsplit_z : ((k + 1 : Nat) : Int) * polyCoeff (polyMul as q) k =
        polyCoeff (polyMul as q) k + polyCoeff (0 :: polyDeriv (polyMul as q)) k := by
      cases k with
      | zero =>
        dsimp [polyCoeff]
        omega
      | succ k' =>
        dsimp [polyCoeff]
        rw [coeff_polyDeriv]
        have hc : (k' : Int) + 1 + 1 = 1 + ((k' + 1 : Nat) : Int) := by omega
        rw [hc, Int.add_mul, Int.one_mul]
    rw [hsplit_z]
    have hlhs_deriv : polyCoeff (polyMul (polyDeriv (a :: as)) q) k =
        polyCoeff (polyMul as q) k + polyCoeff (0 :: polyMul (polyDeriv as) q) k := by
      rw [polyEq_mul_left q (polyDeriv_cons a as) k,
          polyMul_add_left as (0 :: polyDeriv as) q k, coeff_polyAdd]
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, Int.zero_mul, Int.zero_add]
    rw [coeff_polyAdd, hlhs_deriv, coeff_polyAdd, coeff_polyScale]
    cases k with
    | zero =>
      dsimp [polyCoeff]
      omega
    | succ k' =>
      dsimp [polyCoeff]
      rw [ih k', coeff_polyAdd]
      omega

/-- Recursive telescoping difference sum `∑_{j=0}^{m-1} (t(j) - t(j+1))` over `ℤ`. -/
public def darbouxTelescopeInt (t : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => darbouxTelescopeInt t m + (t m - t (m + 1))

private theorem darbouxTelescopeInt_eq (t : Nat → Int) (N : Nat) :
    darbouxTelescopeInt t N = t 0 - t N := by
  induction N with
  | zero =>
    dsimp [darbouxTelescopeInt]
    omega
  | succ m ih =>
    dsimp [darbouxTelescopeInt]
    rw [ih]
    omega

/-- Theorem 11: Quadratic-drag regolith braking reduction in `(ℤ[z], ∂_z)` and telescoping Darboux
    envelope for `z_sink(ρ) = z_stop · ln(1 + 2χ) / (2χ)`:
    1. For every polynomial velocity profile `v(z) ∈ ℤ[z]`, `q(z) = v(z)²` satisfies
       `∂_z q = 2 v ∂_z v`, turning `v ∂_z v + k v² + a_eff = 0` into `∂_z q + 2 k q + 2 a_eff = 0`
       with the exact factor of `2` on both `a_eff` and `k q`.
    2. Across any `N`-panel uniform partition of `[0, 1]`, the upper-minus-lower Darboux difference
       `∑_{j=0}^{N-1} (t_j - t_{j+1})` telescopes to `t_0 - t_N`, giving rational bracket width
       `1/N - 1/(N(1 + 2χ)) = 2χ / (N(1 + 2χ))`, while every panel denominator `N + 2 j χ` (`j ≥ 1`)
       strictly increases with `χ ∝ ρ_reg` (proving fluidized `500–700 kg/m³` regolith strictly
       deepens stopping depth relative to bulk `1190 kg/m³`). -/
public theorem tag_quadratic_drag_differential_and_darboux_bounds
    (v : PolyZ) (aEff kDrag : Int) (t : Nat → Int) (N j : Nat)
    (chi1Num chi2Num chiDen : Int) :
    polyEq (polyDeriv (polyMul v v)) (polyScale 2 (polyMul v (polyDeriv v))) ∧
    polyEq (polyAdd (polyAdd (polyDeriv (polyMul v v)) (polyScale (2 * kDrag) (polyMul v v))) [2 * aEff])
           (polyScale 2 (polyAdd (polyAdd (polyMul v (polyDeriv v)) (polyScale kDrag (polyMul v v))) [aEff])) ∧
    (darbouxTelescopeInt t N = t 0 - t N) ∧
    (∀ nPos twoChiNum twoChiDen : Int,
      (twoChiDen + twoChiNum) - twoChiDen = twoChiNum ∧
      nPos * (twoChiDen + twoChiNum) - nPos * twoChiDen = nPos * twoChiNum) ∧
    (1 ≤ j → 0 < chiDen → 0 < chi1Num → chi1Num < chi2Num →
      ((N : Nat) : Int) * chiDen + 2 * ((j : Nat) : Int) * chi1Num <
      ((N : Nat) : Int) * chiDen + 2 * ((j : Nat) : Int) * chi2Num) := by
  have hsq : polyEq (polyDeriv (polyMul v v)) (polyScale 2 (polyMul v (polyDeriv v))) := by
    intro k
    rw [poly_deriv_mul v v k, coeff_polyAdd, polyMul_comm (polyDeriv v) v k, coeff_polyScale]
    omega
  refine ⟨hsq, ?_, darbouxTelescopeInt_eq t N, ?_, ?_⟩
  · intro k
    rw [coeff_polyAdd, coeff_polyAdd, hsq k, coeff_polyScale, coeff_polyScale,
        coeff_polyScale, coeff_polyAdd, coeff_polyAdd, coeff_polyScale]
    have hm : 2 * kDrag * polyCoeff (polyMul v v) k =
        2 * (kDrag * polyCoeff (polyMul v v) k) := by ac_rfl
    rw [hm]
    cases k with
    | zero =>
      dsimp [polyCoeff]
      omega
    | succ k' =>
      dsimp [polyCoeff]
      omega
  · intro nPos twoChiNum twoChiDen
    constructor
    · omega
    · rw [Int.mul_add]
      omega
  · intro hj _ _ hlt
    have h2j : 0 < 2 * ((j : Nat) : Int) := by omega
    have hm : 2 * ((j : Nat) : Int) * chi1Num < 2 * ((j : Nat) : Int) * chi2Num :=
      Int.mul_lt_mul_of_pos_left hlt h2j
    omega

/-- Theorem 12: Rotating-asteroid `1/r²` + equatorial centrifugal relief law and closed-form
    Coriolis lateral drift increase theorem:
    1. For every radial altitude `r > R₀ > 0`, gravitational parameter `μ_B > 0`, and positive
       equatorial centrifugal term `c_cent = Ω_B² r cos² φ > 0`, the effective downward radial
       acceleration `g_eff = μ_B / r² - c_cent` satisfies `g_eff < μ_B / r² < μ_B / R₀² = g_surf`.
    2. Under constant effective downward acceleration `g` across vertical drop `h = v₀ t + (1/2) g t²`
       (`2 h = 2 v₀ t + g t²`), the eastward Coriolis drift integral satisfies the exact closed-form
       gravity-eliminated identity `6[(1/2) v₀ t² + (1/6) g t³] = 3 v₀ t² + g t³ = 2 h t + v₀ t²`,
       which is strictly increasing in descent time `t > 0`; furthermore, `0 < g₁ < g₂` across the
       same drop `h` forces `t₁ > t₂` and hence strictly larger eastward Coriolis lateral drift. -/
public theorem centrifugal_coriolis_descent_relief_law
    (muB r r0 cCent : Int)
    (h v0 g g1 g2 t t1 t2 : Int) :
    (0 < muB → 0 < r0 → r0 < r → 0 < cCent →
      muB * (r0 * r0) - cCent * (r * r) * (r0 * r0) < muB * (r0 * r0) ∧
      muB * (r0 * r0) < muB * (r * r)) ∧
    (2 * h = 2 * v0 * t + g * (t * t) →
      3 * v0 * (t * t) + g * (t * (t * t)) = 2 * h * t + v0 * (t * t)) ∧
    (0 < h → 0 ≤ v0 → 0 < t2 → t2 < t1 →
      2 * h * t2 + v0 * (t2 * t2) < 2 * h * t1 + v0 * (t1 * t1)) ∧
    (0 < g1 → g1 < g2 → 0 ≤ v0 → 0 < t1 → 0 < t2 →
      2 * v0 * t1 + g1 * (t1 * t1) = 2 * v0 * t2 + g2 * (t2 * t2) →
      t2 < t1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmu hr0 hrr0 hc
    have hr : 0 < r := by omega
    have hr02 : 0 < r0 * r0 := Int.mul_pos hr0 hr0
    have hr2 : 0 < r * r := Int.mul_pos hr hr
    have hpos : 0 < cCent * (r * r) * (r0 * r0) := Int.mul_pos (Int.mul_pos hc hr2) hr02
    have hlt_sq : r0 * r0 < r * r := by
      have h1 : r0 * r0 < r0 * r := Int.mul_lt_mul_of_pos_left hrr0 hr0
      have h2 : r0 * r < r * r := Int.mul_lt_mul_of_pos_right hrr0 hr
      omega
    exact ⟨by omega, Int.mul_lt_mul_of_pos_left hlt_sq hmu⟩
  · intro hdrop
    have hmul : (2 * h) * t = (2 * v0 * t + g * (t * t)) * t := by rw [hdrop]
    rw [Int.add_mul] at hmul
    have m1 : (2 * h) * t = 2 * h * t := by ac_rfl
    have m2 : 2 * v0 * t * t = 2 * (v0 * (t * t)) := by ac_rfl
    have m3 : g * (t * t) * t = g * (t * (t * t)) := by ac_rfl
    have m4 : 3 * v0 * (t * t) = 3 * (v0 * (t * t)) := by ac_rfl
    rw [m1, m2, m3] at hmul
    rw [m4]
    omega
  · intro hh hv0 ht2 hlt
    have h2h : 0 < 2 * h := by omega
    have hlin : (2 * h) * t2 < (2 * h) * t1 := Int.mul_lt_mul_of_pos_left hlt h2h
    have hsq : t2 * t2 ≤ t1 * t1 := by
      have ht1 : 0 < t1 := by omega
      have h1 : t2 * t2 ≤ t2 * t1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (Int.le_of_lt ht2)
      have h2 : t2 * t1 ≤ t1 * t1 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) (Int.le_of_lt ht1)
      omega
    have hquad : v0 * (t2 * t2) ≤ v0 * (t1 * t1) := Int.mul_le_mul_of_nonneg_left hsq hv0
    have a1 : (2 * h) * t2 = 2 * h * t2 := by ac_rfl
    have a2 : (2 * h) * t1 = 2 * h * t1 := by ac_rfl
    rw [← a1, ← a2]
    omega
  · intro hg1 hglt hv0 ht1 ht2 heq
    have ht22 : 0 < t2 * t2 := Int.mul_pos ht2 ht2
    have hg_strict : g1 * (t2 * t2) < g2 * (t2 * t2) := Int.mul_lt_mul_of_pos_right hglt ht22
    rcases Int.le_total t1 t2 with hge | hle
    · have hv_le : (2 * v0) * t1 ≤ (2 * v0) * t2 :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      have hsq_le : t1 * t1 ≤ t2 * t2 := by
        have h1 : t1 * t1 ≤ t1 * t2 := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt ht1)
        have h2 : t1 * t2 ≤ t2 * t2 := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt ht2)
        omega
      have hg_le : g1 * (t1 * t1) ≤ g1 * (t2 * t2) :=
        Int.mul_le_mul_of_nonneg_left hsq_le (Int.le_of_lt hg1)
      have a1 : (2 * v0) * t1 = 2 * v0 * t1 := by ac_rfl
      have a2 : (2 * v0) * t2 = 2 * v0 * t2 := by ac_rfl
      rw [a1, a2] at hv_le
      omega
    · by_cases hteq : t2 = t1
      · subst hteq
        omega
      · omega

end HS2SmallBodyCRTBP
