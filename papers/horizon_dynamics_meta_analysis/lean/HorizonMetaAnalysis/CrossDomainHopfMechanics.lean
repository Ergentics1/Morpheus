/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.ConstructiveQVal
public import HorizonMetaAnalysis.StabilityAndQuantization

/-!
# Cross-Domain Hopf Gauge Bridge and Multipole Sign & Equilibrium Calculus

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) formalization of Theorems 1–5 for the unified
meta-analysis and governing-equation retrospective across orbital Hopf gauge dynamics,
triaxial small-body & extended-body CRTBP manifolds, and compact Hopf/horizon geometry.
-/

namespace HorizonMetaAnalysis

/-! ## Theorem 1: Cross-Domain Hopf `S³ → S²` Clifford-Torus Bridge -/

@[expose] public def hopfBaseX (y : QVal) : QVal :=
  qSub (qOfInt 1) (qMul (qOfInt 2) y)

@[expose] public def hopfQuadSq (y : QVal) : QVal :=
  qMul (qOfInt 4) (qMul y (qSub (qOfInt 1) y))

@[expose] public def hopfKineticWall (qSq : QVal) : QVal :=
  qDiv qSq (qSub (qOfInt 1) qSq)

@[expose] public def beltramiFundamentalNormSq (y : QVal) : QVal :=
  qAdd y (qSub (qOfInt 1) y)

/-- Theorem 1: The macroscopic shape-sphere Hopf coordinate `(x(y), q(y))` and microscopic `S³`
    Beltrami–Jacobi coordinate `y = sin² η` obey `x(y)² + q²(y) = 1` universally over `ℚ`,
    identifying the zero-spin kinetic wall `q²(y)/(1 - q²(y)) = 4y(1 - y)/(1 - 2y)²` (singular
    precisely on the Clifford torus `y = 1/2`, evaluating to `1/3`, `289/111`, and `361/39` at
    `q = 1/2, 17/20, 19/20`), while the fundamental `m = 1` (`λ = 2`) Beltrami 1-form has exact
    unit `S³` norm `‖A₁‖² = 1` everywhere. -/
public theorem hopf_clifford_bridge_and_beltrami_unit_norm (y : QVal) (hy : qValid y) :
    qEq (qAdd (qMul (hopfBaseX y) (hopfBaseX y)) (hopfQuadSq y)) (qOfInt 1) ∧
    qEq (qSub (qOfInt 1) (hopfQuadSq y)) (qMul (hopfBaseX y) (hopfBaseX y)) ∧
    (¬ qEq y (qMake 1 2) →
      qEq (hopfKineticWall (hopfQuadSq y))
          (qDiv (hopfQuadSq y) (qMul (hopfBaseX y) (hopfBaseX y)))) ∧
    qEq (beltramiFundamentalNormSq y) (qOfInt 1) ∧
    qEq (hopfKineticWall (qMake 1 4)) (qMake 1 3) ∧
    qEq (hopfKineticWall (qMake 289 400)) (qMake 289 111) ∧
    qEq (hopfKineticWall (qMake 361 400)) (qMake 361 39) := by
  have _ : y.den ≠ 0 := hy
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · dsimp [hopfBaseX, hopfQuadSq, qEq, qAdd, qSub, qMul, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have expand :
        (y.den - 2 * y.num) * (y.den - 2 * y.num) + 4 * (y.num * (y.den - y.num)) =
        y.den * y.den := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : y.den * (2 * y.num) = 2 * (y.num * y.den) := by ac_rfl
      have a2 : 2 * y.num * y.den = 2 * (y.num * y.den) := by ac_rfl
      have a3 : 2 * y.num * (2 * y.num) = 4 * (y.num * y.num) := by ac_rfl
      have a4 : 4 * (y.num * y.den - y.num * y.num) =
          4 * (y.num * y.den) - 4 * (y.num * y.num) := by rw [Int.mul_sub]
      rw [a1, a2, a3, a4]
      omega
    calc ((y.den - 2 * y.num) * (y.den - 2 * y.num) * (y.den * y.den) +
            4 * (y.num * (y.den - y.num)) * (y.den * y.den))
        = ((y.den - 2 * y.num) * (y.den - 2 * y.num) + 4 * (y.num * (y.den - y.num))) *
            (y.den * y.den) := (Int.add_mul _ _ _).symm
      _ = (y.den * y.den) * (y.den * y.den) := by rw [expand]
  · dsimp [hopfBaseX, hopfQuadSq, qEq, qSub, qMul, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have expand :
        y.den * y.den - 4 * (y.num * (y.den - y.num)) =
        (y.den - 2 * y.num) * (y.den - 2 * y.num) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : y.den * (2 * y.num) = 2 * (y.num * y.den) := by ac_rfl
      have a2 : 2 * y.num * y.den = 2 * (y.num * y.den) := by ac_rfl
      have a3 : 2 * y.num * (2 * y.num) = 4 * (y.num * y.num) := by ac_rfl
      rw [a1, a2, a3]
      omega
    exact congrArg (· * (y.den * y.den)) expand
  · intro _hne
    dsimp [hopfKineticWall, hopfBaseX, hopfQuadSq, qEq, qDiv, qInv, qSub, qMul, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    have expand :
        y.den * y.den - 4 * (y.num * (y.den - y.num)) =
        (y.den - 2 * y.num) * (y.den - 2 * y.num) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : y.den * (2 * y.num) = 2 * (y.num * y.den) := by ac_rfl
      have a2 : 2 * y.num * y.den = 2 * (y.num * y.den) := by ac_rfl
      have a3 : 2 * y.num * (2 * y.num) = 4 * (y.num * y.num) := by ac_rfl
      rw [a1, a2, a3]
      omega
    rw [← expand]
  · dsimp [beltramiFundamentalNormSq, qEq, qAdd, qSub, qOfInt]
    simp only [Int.one_mul, Int.mul_one]
    rw [Int.sub_mul]
    omega

/-! ## Theorem 2: Scale-Invariant All-Orbit Dissipation Barrier & Mechanical Bypass -/

@[expose] public def allOrbitCubic (e : QVal) : QVal :=
  qSub
    (qAdd (qMul (qOfInt 2) (qMul e (qMul e e)))
          (qMul (qOfInt 6) e))
    (qAdd (qMul (qOfInt 3) (qMul e e)) (qOfInt 1))

/-- Theorem 2: Dimensional cancellation `(I₀ α P) / (I₀ α Q) = P / Q` holds for all nonzero scale
    factors `(I₀, α)`; the critical cubic `q_crit(e) = 2e³ - 3e² + 6e - 1` satisfies the exact
    rational sum-of-squares derivative `2 q'_crit(e) = 3(2e - 1)² + 9 ≥ 9 > 0` for all `e ∈ ℚ`,
    matches the exact log-derivative numerator of `H(e) = (1+e)⁹ / ((3e+e³)² (1-e)³)`, changes sign
    inside `(1810828736 / 10¹⁰, 1810828737 / 10¹⁰)`, satisfies the monotonic-factor global-minimum
    lower bound `R_diss(e)² > (932/100)²` on `[18108/10⁵, 18109/10⁵]` (and `> (9846/1000)²` at `e = 1/4`),
    and mechanical-differential coupling cuts prescribed round-trip loss by `f_elec / f_mech = 740 / 33`. -/
public theorem all_orbit_dissipation_barrier_and_mechanical_bypass
    (i0 alpha pWork qWork : QVal) (eNum eDen : Int) (heDen : eDen ≠ 0) :
    (qValid i0 → qValid alpha → i0.num ≠ 0 → alpha.num ≠ 0 → qValid qWork → qWork.num ≠ 0 →
      qEq (qDiv (qMul (qMul i0 alpha) pWork) (qMul (qMul i0 alpha) qWork))
          (qDiv pWork qWork)) ∧
    (2 * (6 * (eNum * eNum) - 6 * (eNum * eDen) + 6 * (eDen * eDen)) =
        3 * ((2 * eNum - eDen) * (2 * eNum - eDen)) + 9 * (eDen * eDen) ∧
      9 * (eDen * eDen) ≤
        3 * ((2 * eNum - eDen) * (2 * eNum - eDen)) + 9 * (eDen * eDen) ∧
      0 < 9 * (eDen * eDen)) ∧
    (9 * eNum * (3 * (eDen * eDen) + eNum * eNum) * (eDen - eNum) -
      6 * (eDen * eDen + eNum * eNum) * (eDen * eDen - eNum * eNum) +
      3 * eNum * (3 * (eDen * eDen) + eNum * eNum) * (eDen + eNum) =
      6 * eDen * (2 * (eNum * (eNum * eNum)) - 3 * (eNum * eNum * eDen) +
        6 * (eNum * (eDen * eDen)) - eDen * (eDen * eDen))) ∧
    qLt (allOrbitCubic (qMake 1810828736 10000000000)) (qOfInt 0) ∧
    qLt (qOfInt 0) (allOrbitCubic (qMake 1810828737 10000000000)) ∧
    ((932 * 165 : Int) ^ 2 * (3 * 18109 * (100000 : Int) ^ 2 + 18109 ^ 3) ^ 2 *
        (100000 - 18108 : Int) ^ 3 <
      (296 * 100 : Int) ^ 2 * (100000 + 18108 : Int) ^ 9) ∧
    qLt (qMul (qMake 9846 1000) (qMake 9846 1000))
        (qMul (qMul (qMake 37000 14553) (qMake 37000 14553)) (qOfInt 15)) ∧
    qEq (qDiv (qMake 37 110) (qMake 3 200)) (qMake 740 33) := by
  refine ⟨?_, allOrbitCubic_deriv_sos_rat eNum eDen heDen,
          dissipation_log_deriv_numerator eNum eDen,
          by decide, by decide, dissipation_envelope_global_min_lb.2.2, by decide, by decide⟩
  intro _ _ _ _ _ _
  dsimp [qEq, qDiv, qInv, qMul]
  ac_rfl

/-! ## Theorem 3: Multipole Legendre Pole–Equator Sign Duality & 3D Laplace Tracelessness -/

@[expose] public def legendreP2 (s : QVal) : QVal :=
  qMul (qMake 1 2) (qSub (qMul (qOfInt 3) (qMul s s)) (qOfInt 1))

@[expose] public def legendreP22 (s : QVal) : QVal :=
  qMul (qOfInt 3) (qSub (qOfInt 1) (qMul s s))

@[expose] public def legendreP2Antideriv (s : QVal) : QVal :=
  qMul (qMake 1 2) (qSub (qMul s (qMul s s)) s)

@[expose] public def equatorialHarmonicCoeff (j2 c22 : QVal) : QVal :=
  qAdd (qMul (qOfInt 3) c22) (qMul (qMake 1 2) j2)

/-- Theorem 3: Second-degree Legendre pole-to-equator sign duality (`P₂(1) = +1`, `P₂(0) = -1/2`),
    zero-mean spherical integral `∫_{-1}^1 P₂(s) ds = 0`, equatorial triaxial reinforcement
    `-J₂ P₂(0) + C₂₂ P₂₂(0) = 3 C₂₂ + J₂/2` (giving `+30846/1000000` for Kaula-unnormalized Bennu
    harmonics from Scheeres et al. 2016 Table 3, plus `+523/20000` for the earlier unnormalized
    `(0.0175, 0.0058)` sign audit), and 3D Cartesian MacCullagh quadrupole Hessian tracelessness. -/
public theorem multipole_legendre_pole_equator_duality_and_tracelessness
    (j2 c22 : QVal) (ixx iyy izz : Int) :
    qEq (legendreP2 (qOfInt 1)) (qOfInt 1) ∧
    qEq (legendreP2 (qOfInt (-1))) (qOfInt 1) ∧
    qEq (legendreP2 (qOfInt 0)) (qMake (-1) 2) ∧
    qEq (qSub (legendreP2Antideriv (qOfInt 1)) (legendreP2Antideriv (qOfInt (-1)))) (qOfInt 0) ∧
    qEq (qAdd (qNeg (qMul j2 (legendreP2 (qOfInt 0))))
              (qMul c22 (legendreP22 (qOfInt 0))))
        (equatorialHarmonicCoeff j2 c22) ∧
    qEq (equatorialHarmonicCoeff (qMake 39156 1000000) (qMake 3756 1000000)) (qMake 30846 1000000) ∧
    qEq (equatorialHarmonicCoeff (qMake 175 10000) (qMake 58 10000)) (qMake 523 20000) ∧
    ((39155 : Int) ^ 2 < 5 * (17511 : Int) ^ 2 ∧ 5 * (17511 : Int) ^ 2 < (39157 : Int) ^ 2 ∧
     12 * (3755 : Int) ^ 2 < 5 * (5819 : Int) ^ 2 ∧ 5 * (5819 : Int) ^ 2 < 12 * (3757 : Int) ^ 2) ∧
    ((2 * ixx - iyy - izz) + (2 * iyy - izz - ixx) + (2 * izz - ixx - iyy) = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide, by decide,
          bennu_kaula_unnormalization_brackets, by omega⟩
  dsimp [equatorialHarmonicCoeff, legendreP2, legendreP22, qEq, qAdd, qSub, qMul, qNeg, qOfInt, qMake]
  simp only [Int.mul_one, Int.one_mul]
  have hL :
      (-(j2.num * -1) * c22.den + c22.num * 3 * (j2.den * 2)) *
        (c22.den * (2 * j2.den)) =
      (3 * c22.num * (2 * j2.den) + j2.num * c22.den) *
        (j2.den * 2 * c22.den) := by
    have s1 : -(j2.num * -1) = j2.num := by omega
    rw [s1, Int.add_mul, Int.add_mul]
    have p1 : j2.num * c22.den * (c22.den * (2 * j2.den)) =
        j2.num * c22.den * (j2.den * 2 * c22.den) := by ac_rfl
    have p2 : c22.num * 3 * (j2.den * 2) * (c22.den * (2 * j2.den)) =
        3 * c22.num * (2 * j2.den) * (j2.den * 2 * c22.den) := by ac_rfl
    rw [p1, p2]
    ac_rfl
  exact hL

/-! ## Theorem 4: Universal Implicit-Function Equilibrium-Shift & Jacobian Coupling -/

@[expose] public def perturbedForceLinear (k0 f20 epsSq dx : QVal) : QVal :=
  qAdd (qNeg (qMul k0 dx)) (qMul epsSq f20)

@[expose] public def equilibriumShiftDx (k0 f20 epsSq : QVal) : QVal :=
  qMul (qDiv f20 k0) epsSq

@[expose] public def shiftedJacobian (k0 c0 f20 f21 epsSq : QVal) : QVal :=
  qAdd (qAdd (qNeg k0) (qMul c0 (equilibriumShiftDx k0 f20 epsSq))) (qMul epsSq f21)

@[expose] public def unshiftedJacobian (k0 f21 epsSq : QVal) : QVal :=
  qAdd (qNeg k0) (qMul epsSq f21)

/-- Theorem 4: Whenever `K₀ = -F₀'(x₀)` is nonzero, shifting to `Δx_eq = (F₂₀ / K₀) ε²`
    annihilates the first-order perturbed force `F_lin(Δx_eq) = 0` identically and introduces
    the exact curvature-shift Jacobian correction `F'_eff - F'_unshifted = (C₀ F₂₀ / K₀) ε²`;
    at collinear CRTBP `L₂` (`C₀ = -6 c₃`, `ΔU_xx + ΔU_yy + ΔU_zz` shift proportions `(+2, -1, -1)`),
    the equilibrium shift preserves 3D Laplace tracelessness identically. -/
public theorem implicit_equilibrium_shift_jacobian_coupling
    (k0 c0 f20 f21 epsSq : QVal) (hk : qValid k0) (hknz : k0.num ≠ 0)
    (dfx : Int) :
    qEq (perturbedForceLinear k0 f20 epsSq (equilibriumShiftDx k0 f20 epsSq)) (qOfInt 0) ∧
    qEq (qSub (shiftedJacobian k0 c0 f20 f21 epsSq) (unshiftedJacobian k0 f21 epsSq))
        (qMul (qDiv (qMul c0 f20) k0) epsSq) ∧
    ((2 * dfx) + (-dfx) + (-dfx) = 0) := by
  have _ := hk
  have _ := hknz
  refine ⟨?_, ?_, by omega⟩
  · dsimp [perturbedForceLinear, equilibriumShiftDx, qEq, qAdd, qDiv, qInv, qMul, qNeg, qOfInt]
    simp only [Int.mul_one, Int.zero_mul]
    have p :
        k0.num * (f20.num * k0.den * epsSq.num) * (epsSq.den * f20.den) =
        epsSq.num * f20.num * (k0.den * (f20.den * k0.num * epsSq.den)) := by ac_rfl
    rw [Int.neg_mul, p]
    omega
  · dsimp [shiftedJacobian, unshiftedJacobian, equilibriumShiftDx,
           qEq, qAdd, qSub, qDiv, qInv, qMul, qNeg]
    let A := k0.den * (epsSq.den * f21.den)
    let B := c0.den * (f20.den * k0.num * epsSq.den)
    let T1 := -k0.num * B * (epsSq.den * f21.den)
    let T2 := c0.num * (f20.num * k0.den * epsSq.num) * k0.den * (epsSq.den * f21.den)
    let T3 := epsSq.num * f21.num * (k0.den * B)
    have hdiff :
        ((-k0.num * B + c0.num * (f20.num * k0.den * epsSq.num) * k0.den) *
            (epsSq.den * f21.den) + T3) * A -
        (-k0.num * (epsSq.den * f21.den) + epsSq.num * f21.num * k0.den) *
          (k0.den * B * (epsSq.den * f21.den)) =
        T2 * A := by
      have lhs1 :
          ((-k0.num * B + c0.num * (f20.num * k0.den * epsSq.num) * k0.den) *
              (epsSq.den * f21.den) + T3) * A =
          (T1 + T2 + T3) * A := by
        dsimp [T1, T2]
        rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have rhs1 :
          (-k0.num * (epsSq.den * f21.den) + epsSq.num * f21.num * k0.den) *
            (k0.den * B * (epsSq.den * f21.den)) =
          (T1 + T3) * A := by
        rw [Int.add_mul, Int.add_mul]
        have e1 :
            -k0.num * (epsSq.den * f21.den) * (k0.den * B * (epsSq.den * f21.den)) =
            T1 * A := by dsimp [T1, A]; ac_rfl
        have e2 :
            epsSq.num * f21.num * k0.den * (k0.den * B * (epsSq.den * f21.den)) =
            T3 * A := by dsimp [T3, A]; ac_rfl
        rw [e1, e2]
      rw [lhs1, rhs1, Int.add_mul, Int.add_mul, Int.add_mul]
      omega
    change (((-k0.num * B + c0.num * (f20.num * k0.den * epsSq.num) * k0.den) *
              (epsSq.den * f21.den) + T3) * A -
            (-k0.num * (epsSq.den * f21.den) + epsSq.num * f21.num * k0.den) *
              (k0.den * B * (epsSq.den * f21.den))) *
            (c0.den * f20.den * k0.num * epsSq.den) =
           c0.num * f20.num * k0.den * epsSq.num * (k0.den * B * (epsSq.den * f21.den) * A)
    rw [hdiff]
    dsimp [T2, A, B]
    ac_rfl

/-! ## Theorem 5: Barycentric Tether Recoil, `L₄` `4k_s²` Cancellation, & Symplectic Form -/

@[expose] public def jammedTensionRatio (d : QVal) : QVal :=
  let poly := qAdd (qSub (qOfInt 12) (qMul (qOfInt 16) d)) (qMul (qOfInt 7) (qMul d d))
  qDiv (qMul (qOfInt 36) (qSub (qOfInt 4) d)) (qMul poly poly)

public inductive PhaseIdx6 where
  | x | y | z | vx | vy | vz
  deriving DecidableEq

public def rotOmega6 : PhaseIdx6 → PhaseIdx6 → Int
  | .x, .vx => 1
  | .y, .vy => 1
  | .z, .vz => 1
  | .vx, .x => -1
  | .vy, .y => -1
  | .vz, .z => -1
  | .x, .y => -2
  | .y, .x => 2
  | _, _ => 0

public def rotGenA (hxx hyy hzz hxy hxz hyz : Int) : PhaseIdx6 → PhaseIdx6 → Int
  | .x, .vx => 1
  | .y, .vy => 1
  | .z, .vz => 1
  | .vx, .x => hxx
  | .vx, .y => hxy
  | .vx, .z => hxz
  | .vx, .vy => 2
  | .vy, .x => hxy
  | .vy, .y => hyy
  | .vy, .z => hyz
  | .vy, .vx => -2
  | .vz, .x => hxz
  | .vz, .y => hyz
  | .vz, .z => hzz
  | _, _ => 0

public def sympTerm6 (a : PhaseIdx6 → PhaseIdx6 → Int) (i j k : PhaseIdx6) : Int :=
  a k i * rotOmega6 k j + rotOmega6 i k * a k j

public def sympResidual6 (hxx hyy hzz hxy hxz hyz : Int) (i j : PhaseIdx6) : Int :=
  let a := rotGenA hxx hyy hzz hxy hxz hyz
  sympTerm6 a i j .x + sympTerm6 a i j .y + sympTerm6 a i j .z +
  sympTerm6 a i j .vx + sympTerm6 a i j .vy + sympTerm6 a i j .vz

/-- Theorem 5: Four-body barycentric tether inertia sum-of-squares positivity
    `3(12 n² - 16 d n + 7 d²) = (6 n - 4 d)² + 5 d²` with jammed-tether overload (`> 1`) at
    `+1/10` retraction versus relief (`< 1`) at `-1/10` extension (`= 1` at `d = 0`), exact `4 k_s²`
    cancellation in `Δ(μ, k_s) = 1 + 16 k_s - 27 μ(1 - μ)`, complete Vieta root-sign and
    two-window `L₄` stability ordering (`0 < k_Δ(μ) < k₋(μ) < 3/2 < k₊(μ) < 3` with `μ = 1/20`
    stable witnesses at `k_s = 1/20, 3` and saddle instability `Δ > 0, b₀ < 0` at `k_s = 1`),
    and universal `6×6` rotating Hamiltonian symplecticity `A(H)ᵀ Ω + Ω A(H) = 0`. -/
public theorem barycentric_recoil_l4_cancellation_and_symplectic_form
    (d n muNum muDen ksNum ksDen a b c r r1 r2 hxx hyy hzz hxy hxz hyz : Int)
    (ha : 0 < a) (hmuPos : 0 < muNum) (hmuHalf : 2 * muNum ≤ muDen) (i j : PhaseIdx6) :
    (3 * (12 * (n * n) - 16 * (d * n) + 7 * (d * d)) =
      (6 * n - 4 * d) * (6 * n - 4 * d) + 5 * (d * d)) ∧
    qEq (jammedTensionRatio (qOfInt 0)) (qOfInt 1) ∧
    qLt (qOfInt 1) (jammedTensionRatio (qMake 1 10)) ∧
    qLt (jammedTensionRatio (qMake (-1) 10)) (qOfInt 1) ∧
    ((ksDen + 2 * ksNum) * (ksDen + 2 * ksNum) * (muDen * muDen) -
      ((27 * muNum * (muDen - muNum)) * (ksDen * ksDen) -
        12 * ksNum * ksDen * (muDen * muDen) +
        4 * (ksNum * ksNum) * (muDen * muDen)) =
      (ksDen * ksDen + 16 * ksNum * ksDen) * (muDen * muDen) -
        27 * muNum * (muDen - muNum) * (ksDen * ksDen)) ∧
    ((0 < b → 0 < c → a * (r * r) + b * r + c = 0 → r < 0) ∧
     (c < 0 → b * b < b * b - 4 * a * c) ∧
     (c < 0 → a * (r1 * r2) = c → (0 < r1 ∧ r2 < 0) ∨ (r1 < 0 ∧ 0 < r2))) ∧
    (let s := muNum * (muDen - muNum)
     let d2 := muDen * muDen
     let kNum := 27 * s - d2
     let kDen := 16 * d2
     (0 < s ∧ 4 * s ≤ d2) ∧
     (4 * (kNum * kNum) * d2 - 12 * kNum * kDen * d2 + 27 * s * (kDen * kDen) =
       (kDen + 2 * kNum) * (kDen + 2 * kNum) * d2) ∧
     (64 * kNum ≤ 23 * kDen ∧ 2 * kNum < 3 * kDen) ∧
     (4 * (27 * s - 9 * d2) ≤ -9 * d2 ∧ 9 * d2 ≤ 4 * (9 * d2 - 27 * s)) ∧
     ((0 : Int) < 20 + 2 * 1 ∧ (0 : Int) < 4 * 1 - 12 * 20 + 27 * 19 ∧
       (0 : Int) < 400 - 27 * 19 + 16 * 20) ∧
     ((0 : Int) < 1 + 2 * 1 ∧ (0 : Int) < 400 - 27 * 19 + 16 * 400 ∧
       (1600 * (1 - 3) + 27 * 19 : Int) < 0) ∧
     ((0 : Int) < 1 + 2 * 3 ∧ (0 : Int) < 400 - 27 * 19 + 16 * 3 * 400 ∧
       (0 : Int) < 1600 * (9 - 9) + 27 * 19)) ∧
    sympResidual6 hxx hyy hzz hxy hxz hyz i j = 0 := by
  refine ⟨?_, by decide, by decide, by decide, ?_,
          vieta_quadratic_root_signs a b c r r1 r2 ha,
          l4_two_window_ordering_and_witnesses muNum muDen hmuPos hmuHalf, ?_⟩
  · rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 6 * n * (6 * n) = 36 * (n * n) := by ac_rfl
    have a2 : 6 * n * (4 * d) = 24 * (d * n) := by ac_rfl
    have a3 : 4 * d * (6 * n) = 24 * (d * n) := by ac_rfl
    have a4 : 4 * d * (4 * d) = 16 * (d * d) := by ac_rfl
    rw [a1, a2, a3, a4, Int.mul_add, Int.mul_sub]
    omega
  · have hks : (ksDen + 2 * ksNum) * (ksDen + 2 * ksNum) =
        ksDen * ksDen + 4 * (ksNum * ksDen) + 4 * (ksNum * ksNum) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : ksDen * (2 * ksNum) = 2 * (ksNum * ksDen) := by ac_rfl
      have b2 : 2 * ksNum * ksDen = 2 * (ksNum * ksDen) := by ac_rfl
      have b3 : 2 * ksNum * (2 * ksNum) = 4 * (ksNum * ksNum) := by ac_rfl
      rw [b1, b2, b3]
      omega
    rw [hks, Int.add_mul, Int.add_mul, Int.add_mul]
    have c1 : 4 * (ksNum * ksDen) * (muDen * muDen) = 4 * (ksNum * ksDen * (muDen * muDen)) := by ac_rfl
    have c2 : 12 * ksNum * ksDen * (muDen * muDen) = 12 * (ksNum * ksDen * (muDen * muDen)) := by ac_rfl
    have c3 : 16 * ksNum * ksDen * (muDen * muDen) = 16 * (ksNum * ksDen * (muDen * muDen)) := by ac_rfl
    have c4 : 27 * muNum * (muDen - muNum) * (ksDen * ksDen) =
        (27 * muNum * (muDen - muNum)) * (ksDen * ksDen) := by ac_rfl
    rw [c1, c2, c3, c4]
    omega
  · cases i <;> cases j <;>
      simp only [sympResidual6, sympTerm6, rotGenA, rotOmega6,
                 Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.mul_neg] <;>
      omega

end HorizonMetaAnalysis
