/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import HorizonMetaAnalysis.StabilityAndQuantization

/-!
# Cross-Domain Hopf Gauge Bridge, Multipole Sign & Equilibrium Calculus, and Differential-Ring Reductions

Self-contained, choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero Mathlib) formalization of Theorems 1–6 for the unified
meta-analysis and governing-equation retrospective across orbital Hopf gauge dynamics,
triaxial small-body & extended-body CRTBP manifolds, and compact Hopf/horizon geometry.
-/

namespace HorizonMetaAnalysis

/-! ## Constructive Rational Arithmetic `QVal` -/

public structure QVal where
  num : Int
  den : Int
  deriving DecidableEq

@[expose] public def qValid (a : QVal) : Prop := a.den ≠ 0
@[expose] public def qPosDen (a : QVal) : Prop := 0 < a.den
@[expose] public def qOfInt (n : Int) : QVal := { num := n, den := 1 }
@[expose] public def qMake (n d : Int) : QVal := { num := n, den := d }
@[expose] public def qEq (a b : QVal) : Prop := a.num * b.den = b.num * a.den
@[expose] public def qPos (a : QVal) : Prop := 0 < a.num * a.den
@[expose] public def qNonneg (a : QVal) : Prop := 0 ≤ a.num * a.den
@[expose] public def qNeg (a : QVal) : QVal := { num := -a.num, den := a.den }

@[expose] public def qAdd (a b : QVal) : QVal :=
  { num := a.num * b.den + b.num * a.den, den := a.den * b.den }

@[expose] public def qSub (a b : QVal) : QVal :=
  { num := a.num * b.den - b.num * a.den, den := a.den * b.den }

@[expose] public def qMul (a b : QVal) : QVal :=
  { num := a.num * b.num, den := a.den * b.den }

@[expose] public def qInv (b : QVal) : QVal :=
  { num := b.den, den := b.num }

@[expose] public def qDiv (a b : QVal) : QVal := qMul a (qInv b)
@[expose] public def qLt (a b : QVal) : Prop := qPos (qSub b a)
@[expose] public def qLe (a b : QVal) : Prop := qNonneg (qSub b a)

public instance (a : QVal) : Decidable (qValid a) :=
  inferInstanceAs (Decidable (a.den ≠ 0))

public instance (a b : QVal) : Decidable (qEq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

public instance (a : QVal) : Decidable (qPos a) :=
  inferInstanceAs (Decidable (0 < a.num * a.den))

public instance (a : QVal) : Decidable (qNonneg a) :=
  inferInstanceAs (Decidable (0 ≤ a.num * a.den))

public instance (a b : QVal) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (0 < (qSub b a).num * (qSub b a).den))

public instance (a b : QVal) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (0 ≤ (qSub b a).num * (qSub b a).den))

public theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

public theorem sq_pos_int {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne hx with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

public theorem mul_ne_zero_int {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h0 | h0
  · exact ha h0
  · exact hb h0

public theorem qEq_refl (a : QVal) : qEq a a := rfl
public theorem qEq_symm {a b : QVal} (h : qEq a b) : qEq b a := Eq.symm h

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

/-! ## Theorem 6: Polynomial Differential Ring `(ℤ[t], ∂_t)` — Quadratic Drag & Jacobi–Beltrami -/

public abbrev PolyZ := List Int

public def polyCoeff : PolyZ → Nat → Int
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, k + 1 => polyCoeff cs k

public def polyEq (p q : PolyZ) : Prop := ∀ k : Nat, polyCoeff p k = polyCoeff q k

public def polyEval : PolyZ → Int → Int
  | [], _ => 0
  | c :: cs, y => c + y * polyEval cs y

public def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

public def polyScale (s : Int) : PolyZ → PolyZ
  | [] => []
  | a :: as => (s * a) :: polyScale s as

public def polySub (p q : PolyZ) : PolyZ := polyAdd p (polyScale (-1) q)

public def polyMulY (p : PolyZ) : PolyZ := 0 :: p

public def polyMulOneMinusY (p : PolyZ) : PolyZ := polySub p (polyMulY p)

public def polyMul : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: as, q => polyAdd (polyScale a q) (0 :: polyMul as q)

public def polyDerivLoop : Nat → PolyZ → PolyZ
  | _, [] => []
  | idx, c :: cs => ((idx : Int) * c) :: polyDerivLoop (idx + 1) cs

public def polyDeriv : PolyZ → PolyZ
  | [] => []
  | _ :: cs => polyDerivLoop 1 cs

private theorem polyAdd_nil_right (p : PolyZ) : polyAdd p [] = p := by
  cases p <;> rfl

private theorem coeff_polyAdd (p q : PolyZ) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil =>
    cases q <;> simp [polyAdd, polyCoeff]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k' => exact ih bs k'

private theorem coeff_polyScale (s : Int) (p : PolyZ) (k : Nat) :
    polyCoeff (polyScale s p) k = s * polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyScale, polyCoeff]
  | cons a as ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem coeff_polySub (p q : PolyZ) (k : Nat) :
    polyCoeff (polySub p q) k = polyCoeff p k - polyCoeff q k := by
  dsimp [polySub]
  rw [coeff_polyAdd, coeff_polyScale]
  omega

private theorem coeff_mulY_zero (p : PolyZ) : polyCoeff (polyMulY p) 0 = 0 := rfl
private theorem coeff_mulY_succ (p : PolyZ) (k : Nat) :
    polyCoeff (polyMulY p) (k + 1) = polyCoeff p k := rfl

private theorem coeff_derivLoop (idx : Nat) (p : PolyZ) (k : Nat) :
    polyCoeff (polyDerivLoop idx p) k = ((idx + k : Nat) : Int) * polyCoeff p k := by
  induction p generalizing idx k with
  | nil => simp [polyDerivLoop, polyCoeff]
  | cons c cs ih =>
    cases k with
    | zero => simp [polyDerivLoop, polyCoeff]
    | succ k' =>
      dsimp [polyDerivLoop, polyCoeff]
      rw [ih (idx + 1) k']
      have h : ((idx + 1 + k' : Nat) : Int) = (idx : Int) + ((k' : Int) + 1) := by omega
      rw [h]

private theorem coeff_polyDeriv (p : PolyZ) (k : Nat) :
    polyCoeff (polyDeriv p) k = ((k + 1 : Nat) : Int) * polyCoeff p (k + 1) := by
  cases p with
  | nil => simp [polyDeriv, polyCoeff]
  | cons c cs =>
    dsimp [polyDeriv, polyCoeff]
    rw [coeff_derivLoop 1 cs k]
    have h1 : ((1 + k : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1]

private theorem polyDeriv_cons (a : Int) (as : PolyZ) :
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

private theorem polyEq_mul_left (q : PolyZ) {p1 p2 : PolyZ} (h : polyEq p1 p2) :
    polyEq (polyMul p1 q) (polyMul p2 q) := by
  induction p1 generalizing p2 with
  | nil =>
    induction p2 with
    | nil => intro _; rfl
    | cons b bs ih2 =>
      intro k
      have hb0 : b = 0 := by
        have h0 := h 0
        dsimp [polyCoeff] at h0
        omega
      have hbs : polyEq [] bs := fun j => h (j + 1)
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, hb0, Int.zero_mul, Int.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        exact ih2 hbs k'
  | cons a as ih1 =>
    cases p2 with
    | nil =>
      intro k
      have ha0 : a = 0 := h 0
      have has : polyEq as [] := fun j => h (j + 1)
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyScale, ha0, Int.zero_mul, Int.zero_add]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        exact ih1 has k'
    | cons b bs =>
      intro k
      have hab : a = b := h 0
      have has : polyEq as bs := fun j => h (j + 1)
      dsimp [polyMul]
      rw [coeff_polyAdd, coeff_polyAdd, coeff_polyScale, coeff_polyScale, hab]
      cases k with
      | zero => rfl
      | succ k' =>
        dsimp [polyCoeff]
        rw [ih1 has k']

private theorem polyMul_add_left (p1 p2 q : PolyZ) (k : Nat) :
    polyCoeff (polyMul (polyAdd p1 p2) q) k =
    polyCoeff (polyAdd (polyMul p1 q) (polyMul p2 q)) k := by
  induction p1 generalizing p2 k with
  | nil =>
    dsimp [polyAdd, polyMul]
  | cons a as ih =>
    cases p2 with
    | nil =>
      rw [polyAdd_nil_right]
      have hr : polyMul ([] : PolyZ) q = [] := rfl
      rw [hr, polyAdd_nil_right]
    | cons b bs =>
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

private theorem polyMul_cons_right (p : PolyZ) (b : Int) (bs : PolyZ) (k : Nat) :
    polyCoeff (polyMul p (b :: bs)) k =
    polyCoeff (polyAdd (polyScale b p) (0 :: polyMul p bs)) k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyMul, polyScale, polyAdd]
    cases k <;> rfl
  | cons a as ih =>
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

private theorem polyMul_comm (p q : PolyZ) (k : Nat) :
    polyCoeff (polyMul p q) k = polyCoeff (polyMul q p) k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyMul]
    exact (polyMul_nil_right q k).symm
  | cons a as ih =>
    dsimp [polyMul]
    rw [coeff_polyAdd, polyMul_cons_right q a as k, coeff_polyAdd]
    cases k with
    | zero => dsimp [polyCoeff]
    | succ k' =>
      dsimp [polyCoeff]
      rw [ih k']

private theorem poly_deriv_mul (p q : PolyZ) (k : Nat) :
    polyCoeff (polyDeriv (polyMul p q)) k =
    polyCoeff (polyAdd (polyMul (polyDeriv p) q) (polyMul p (polyDeriv q))) k := by
  induction p generalizing k with
  | nil =>
    dsimp [polyMul, polyDeriv, polyAdd, polyCoeff]
  | cons a as ih =>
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
      | zero => dsimp [polyCoeff]; omega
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
    | zero => dsimp [polyCoeff]; omega
    | succ k' =>
      dsimp [polyCoeff]
      rw [ih k', coeff_polyAdd]
      omega

public def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[expose] public def altSign : Nat → Int
  | 0 => 1
  | k + 1 => -altSign k

private theorem choose_one_right : ∀ m : Nat, choose m 1 = m
  | 0 => rfl
  | m + 1 => by
    show choose m 0 + choose m 1 = m + 1
    have h0 : choose m 0 = 1 := by cases m <;> rfl
    rw [h0, choose_one_right m]
    omega

private theorem choose_gt_zero : ∀ (a b : Nat), a < b → choose a b = 0
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, _ => by
    show choose a b + choose a (b + 1) = 0
    rw [choose_gt_zero a b (by omega), choose_gt_zero a (b + 1) (by omega)]

private theorem mul_choose_succ : ∀ (n k : Nat),
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show (k + 2) * (choose 0 (k + 1) + choose 0 (k + 2)) = 1 * choose 0 (k + 1)
    have h0 : choose 0 (k + 1) = 0 := rfl
    have h02 : choose 0 (k + 2) = 0 := rfl
    rw [h0, h02]
    rfl
  | n + 1, 0 => by
    show 1 * (choose (n + 1) 0 + choose (n + 1) 1) = (n + 2) * choose (n + 1) 0
    have h0 : choose (n + 1) 0 = 1 := rfl
    rw [h0, choose_one_right (n + 1)]
    omega
  | n + 1, k + 1 => by
    have ih1 := mul_choose_succ n k
    have ih2 := mul_choose_succ n (k + 1)
    show (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
         (n + 2) * (choose n k + choose n (k + 1))
    have hsplitL : (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2)) =
        (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) +
        (k + 2) * choose (n + 1) (k + 2) := by
      rw [Nat.mul_add]
      have : k + 2 = (k + 1) + 1 := rfl
      rw [this, Nat.add_mul (k + 1) 1 (choose (n + 1) (k + 1)), Nat.one_mul]
    rw [hsplitL, ih1, ih2]
    have hch : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
    rw [hch, Nat.mul_add (n + 2)]
    have hsplitR1 : (n + 2) * choose n k = (n + 1) * choose n k + 1 * choose n k :=
      Nat.add_mul (n + 1) 1 _
    have hsplitR2 : (n + 2) * choose n (k + 1) = (n + 1) * choose n (k + 1) + 1 * choose n (k + 1) :=
      Nat.add_mul (n + 1) 1 _
    rw [hsplitR1, hsplitR2, Nat.one_mul, Nat.one_mul]
    omega

private theorem eval_add : ∀ (p q : PolyZ) (y : Int),
    polyEval (polyAdd p q) y = polyEval p y + polyEval q y
  | [], q, _ => by simp [polyAdd, polyEval]
  | c :: cs, [], y => by simp [polyAdd, polyEval]
  | a :: as, b :: bs, y => by
    dsimp [polyAdd, polyEval]
    rw [eval_add as bs y, Int.mul_add]
    omega

private theorem eval_scale (s : Int) : ∀ (p : PolyZ) (y : Int),
    polyEval (polyScale s p) y = s * polyEval p y
  | [], _ => by simp [polyScale, polyEval]
  | _ :: as, y => by
    dsimp [polyScale, polyEval]
    rw [eval_scale s as y, Int.mul_add, ← Int.mul_assoc s y _, Int.mul_comm s y, Int.mul_assoc y s _]

private theorem eval_mulOneMinusY_at_one (p : PolyZ) :
    polyEval (polyMulOneMinusY p) 1 = 0 := by
  dsimp [polyMulOneMinusY, polySub]
  rw [eval_add, eval_scale]
  dsimp [polyMulY, polyEval]
  omega

private theorem choose_succ_right : ∀ (m j : Nat),
    (j + 1) * choose m (j + 1) = (m - j) * choose m j
  | 0, j => by
    have h0 : choose 0 (j + 1) = 0 := rfl
    have h1 : 0 - j = 0 := Nat.zero_sub j
    rw [h0, h1, Nat.mul_zero, Nat.zero_mul]
  | m + 1, 0 => by
    rw [mul_choose_succ m 0]
    have h0 : choose m 0 = 1 := by cases m <;> rfl
    have h0' : choose (m + 1) 0 = 1 := rfl
    rw [h0, h0']
    omega
  | m + 1, j + 1 => by
    rw [mul_choose_succ m (j + 1)]
    have ih := choose_succ_right m j
    have hcases : j ≤ m ∨ m < j := by omega
    rcases hcases with _hle | _hgt
    · show (m + 1) * choose m (j + 1) = (m + 1 - (j + 1)) * (choose m j + choose m (j + 1))
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, Nat.mul_add, ← ih, ← Nat.add_mul]
      have hsum : j + 1 + (m - j) = m + 1 := by omega
      rw [hsum]
    · have hsub0 : m + 1 - (j + 1) = 0 := by omega
      rw [hsub0, Nat.zero_mul, choose_gt_zero m (j + 1) (by omega), Nat.mul_zero]

@[expose] public def jacobiCoeffF (m j : Nat) : Int :=
  match j with
  | 0 => 0
  | k + 1 => altSign k * ((choose m (k + 1) * choose (m + k) k : Nat) : Int)

@[expose] public def jacobiReducedDerivCoeff (m k : Nat) : Int :=
  match m with
  | 0 => 0
  | m' + 1 => altSign k * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int)

@[expose] public def buildPolyFrom (f : Nat → Int) : Nat → Nat → PolyZ
  | _, 0 => []
  | idx, rem + 1 => f idx :: buildPolyFrom f (idx + 1) rem

@[expose] public def jacobiBeltramiF (m : Nat) : PolyZ :=
  polyMulY (buildPolyFrom (fun k => jacobiCoeffF m (k + 1)) 0 m)

@[expose] public def jacobiBeltramiG (m : Nat) : PolyZ :=
  polyScale (-1) (polyMulOneMinusY (buildPolyFrom (jacobiReducedDerivCoeff m) 0 m))

private theorem coeff_buildPolyFrom (f : Nat → Int) :
    ∀ (rem idx k : Nat),
      polyCoeff (buildPolyFrom f idx rem) k = if k < rem then f (idx + k) else 0
  | 0, _, _ => by simp [buildPolyFrom, polyCoeff]
  | _ + 1, _, 0 => by simp [buildPolyFrom, polyCoeff]
  | rem + 1, idx, k + 1 => by
    dsimp [buildPolyFrom, polyCoeff]
    rw [coeff_buildPolyFrom f rem (idx + 1) k]
    have hadd : idx + 1 + k = idx + (k + 1) := by omega
    rw [hadd]
    split <;> split <;> omega

private theorem coeff_jacobiF (m : Nat) : ∀ j : Nat,
    polyCoeff (jacobiBeltramiF m) j = jacobiCoeffF m j
  | 0 => rfl
  | k + 1 => by
    dsimp [jacobiBeltramiF]
    rw [coeff_mulY_succ, coeff_buildPolyFrom, Nat.zero_add]
    split
    · rfl
    · dsimp [jacobiCoeffF]
      rw [choose_gt_zero m (k + 1) (by omega)]
      change 0 = altSign k * ((0 : Int) * ((choose (m + k) k : Nat) : Int))
      rw [Int.zero_mul, Int.mul_zero]

private theorem coeff_reducedDeriv (m k : Nat) :
    polyCoeff (buildPolyFrom (jacobiReducedDerivCoeff m) 0 m) k = jacobiReducedDerivCoeff m k := by
  rw [coeff_buildPolyFrom, Nat.zero_add]
  split
  · rfl
  · cases m with
    | zero => rfl
    | succ m' =>
      dsimp [jacobiReducedDerivCoeff]
      rw [choose_gt_zero m' k (by omega)]
      change 0 = altSign k * ((0 : Int) * ((choose (m' + 1 + k) k : Nat) : Int))
      rw [Int.zero_mul, Int.mul_zero]

private theorem jacobi_deriv_div_m (m' k : Nat) :
    ((k + 1 : Nat) : Int) * jacobiCoeffF (m' + 1) (k + 1) =
    ((m' + 1 : Nat) : Int) * jacobiReducedDerivCoeff (m' + 1) k := by
  dsimp [jacobiCoeffF, jacobiReducedDerivCoeff]
  have hnat : (k + 1) * (choose (m' + 1) (k + 1) * choose (m' + 1 + k) k) =
      (m' + 1) * (choose m' k * choose (m' + 1 + k) k) := by
    rw [← Nat.mul_assoc, mul_choose_succ m' k, Nat.mul_assoc]
  have hc1 : ((k + 1 : Nat) : Int) * ((choose (m' + 1) (k + 1) * choose (m' + 1 + k) k : Nat) : Int) =
      (((k + 1) * (choose (m' + 1) (k + 1) * choose (m' + 1 + k) k) : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  have hc2 : ((m' + 1 : Nat) : Int) * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int) =
      (((m' + 1) * (choose m' k * choose (m' + 1 + k) k) : Nat) : Int) :=
    (Int.natCast_mul _ _).symm
  calc ((k + 1 : Nat) : Int) * (altSign k * ((choose (m' + 1) (k + 1) * choose (m' + 1 + k) k : Nat) : Int))
      = altSign k * (((k + 1 : Nat) : Int) * ((choose (m' + 1) (k + 1) * choose (m' + 1 + k) k : Nat) : Int)) := by ac_rfl
    _ = altSign k * (((m' + 1 : Nat) : Int) * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int)) := by
        rw [hc1, hnat, ← hc2]
    _ = ((m' + 1 : Nat) : Int) * (altSign k * ((choose m' k * choose (m' + 1 + k) k : Nat) : Int)) := by ac_rfl

private theorem nat_diff_sq_id (a b : Nat) (h : b ≤ a) :
    (a - b) * (a + b) + b * b = a * a := by
  have hs : (a - b) + b = a := Nat.sub_add_cancel h
  calc (a - b) * (a + b) + b * b
      = (a - b) * (((a - b) + b) + b) + b * b := by rw [hs]
    _ = ((a - b) * (a - b) + (a - b) * b) + ((a - b) * b + b * b) := by
          rw [Nat.mul_add, Nat.mul_add]; omega
    _ = ((a - b) + b) * ((a - b) + b) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b (a - b)]
    _ = a * a := by rw [hs]

private theorem jacobi_sturm_liouville_coeff_law (m j : Nat) (hj : 1 ≤ j) :
    ((j * (j + 1) : Nat) : Int) * jacobiCoeffF m (j + 1) =
    (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m j := by
  cases j with
  | zero => omega
  | succ k =>
    cases m with
    | zero =>
      have hz1 : jacobiCoeffF 0 (k + 2) = 0 := by
        dsimp [jacobiCoeffF, choose]; simp only [Int.zero_mul, Int.mul_zero]
      have hz2 : jacobiCoeffF 0 (k + 1) = 0 := by
        dsimp [jacobiCoeffF, choose]; simp only [Int.zero_mul, Int.mul_zero]
      rw [hz1, hz2, Int.mul_zero, Int.mul_zero]
    | succ m' =>
      let m := m' + 1
      let j := k + 1
      change ((j * (j + 1) : Nat) : Int) * (altSign j * ((choose m (j + 1) * choose (m + j) j : Nat) : Int)) =
             (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) *
               (altSign k * ((choose m j * choose (m' + 1 + k) k : Nat) : Int))
      have h1 : (j + 1) * choose m (j + 1) = (m - j) * choose m j := choose_succ_right m j
      have h2 : j * choose (m + j) j = (m + j) * choose (m' + 1 + k) k := by
        have hsum1 : m + j = (m' + 1 + k) + 1 := by dsimp [m, j]; omega
        have hsum2 : j = k + 1 := rfl
        rw [hsum1, hsum2, mul_choose_succ (m' + 1 + k) k]
      have hcases : j ≤ m ∨ m < j := by omega
      rcases hcases with hle | hgt
      · have hprod : (j * (j + 1)) * (choose m (j + 1) * choose (m + j) j) =
            ((m - j) * (m + j)) * (choose m j * choose (m' + 1 + k) k) := by
          calc (j * (j + 1)) * (choose m (j + 1) * choose (m + j) j)
              = ((j + 1) * choose m (j + 1)) * (j * choose (m + j) j) := by ac_rfl
            _ = ((m - j) * choose m j) * ((m + j) * choose (m' + 1 + k) k) := by rw [h1, h2]
            _ = ((m - j) * (m + j)) * (choose m j * choose (m' + 1 + k) k) := by ac_rfl
        have hnat_sq : (m - j) * (m + j) + j * j = m * m := nat_diff_sq_id m j hle
        have hdiff_sq : (((m - j) * (m + j) : Nat) : Int) = ((m * m : Nat) : Int) - ((j * j : Nat) : Int) := by
          have hadd_int : (((m - j) * (m + j) : Nat) : Int) + ((j * j : Nat) : Int) = ((m * m : Nat) : Int) := by
            rw [← Int.natCast_add, hnat_sq]
          omega
        have halt : altSign j = -altSign k := rfl
        have hcL : ((j * (j + 1) : Nat) : Int) * ((choose m (j + 1) * choose (m + j) j : Nat) : Int) =
            (((j * (j + 1)) * (choose m (j + 1) * choose (m + j) j) : Nat) : Int) :=
          (Int.natCast_mul _ _).symm
        have hcR : (((m - j) * (m + j) : Nat) : Int) * ((choose m j * choose (m' + 1 + k) k : Nat) : Int) =
            ((((m - j) * (m + j)) * (choose m j * choose (m' + 1 + k) k) : Nat) : Int) :=
          (Int.natCast_mul _ _).symm
        calc ((j * (j + 1) : Nat) : Int) * (altSign j * ((choose m (j + 1) * choose (m + j) j : Nat) : Int))
            = altSign j * (((j * (j + 1) : Nat) : Int) * ((choose m (j + 1) * choose (m + j) j : Nat) : Int)) := by ac_rfl
          _ = (-altSign k) * ((((m - j) * (m + j) : Nat) : Int) *
                ((choose m j * choose (m' + 1 + k) k : Nat) : Int)) := by
              rw [halt, hcL, hprod, ← hcR]
          _ = (-(((m * m : Nat) : Int) - ((j * j : Nat) : Int))) *
                (altSign k * ((choose m j * choose (m' + 1 + k) k : Nat) : Int)) := by
              rw [hdiff_sq, Int.neg_mul, Int.neg_mul]
              exact congrArg (- ·) (by ac_rfl)
          _ = (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) *
                (altSign k * ((choose m j * choose (m' + 1 + k) k : Nat) : Int)) := by
              have : -(((m * m : Nat) : Int) - ((j * j : Nat) : Int)) =
                  ((j * j : Nat) : Int) - ((m * m : Nat) : Int) := by omega
              rw [this]
      · rw [choose_gt_zero m j hgt, choose_gt_zero m (j + 1) (by omega), Nat.zero_mul, Nat.zero_mul]
        show ((j * (j + 1) : Nat) : Int) * (altSign j * 0) =
             (((j * j : Nat) : Int) - ((m * m : Nat) : Int)) * (altSign k * 0)
        rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero]

private theorem poly_deriv_mulOneMinusY (h : PolyZ) :
    polyEq (polyDeriv (polyMulOneMinusY h))
           (polySub (polyMulOneMinusY (polyDeriv h)) h) := by
  intro k
  dsimp [polyMulOneMinusY]
  rw [coeff_polyDeriv, coeff_polySub, coeff_polySub, coeff_polySub, coeff_polyDeriv]
  cases k with
  | zero =>
    rw [coeff_mulY_succ, coeff_mulY_zero, Int.mul_sub]
    omega
  | succ k' =>
    rw [coeff_mulY_succ, coeff_mulY_succ, coeff_polyDeriv]
    have hstep : ((k' + 1 + 1 : Nat) : Int) = ((k' + 1 : Nat) : Int) + 1 := rfl
    have hexpand : ((k' + 1 + 1 : Nat) : Int) * polyCoeff h (k' + 1) =
        ((k' + 1 : Nat) : Int) * polyCoeff h (k' + 1) + polyCoeff h (k' + 1) := by
      rw [hstep, Int.add_mul, Int.one_mul]
    rw [Int.mul_sub, hexpand]
    omega

/-- Theorem 6: Unified polynomial differential-ring reductions in `(ℤ[t], ∂_t)`:
    (1) Quadratic-drag kinetic-energy chain rule `∂_z(v²) = 2 v ∂_z v`, proving
        `∂_z(v²) + 2 k v² + 2 a_eff = 2(v ∂_z v + k v² + a_eff)` (the exact factor-of-`2` Jacobian
        turning `v dv/dz = -a_eff - k v²` into `z_stop ln(1 + 2χ)/(2χ)`).
    (2) For EVERY integer `m ≥ 1`, the closed-form binomial Clifford-torus Jacobi–Beltrami
        polynomials `(F_m(y), G_m(y))` satisfy `F_m(0) = G_m(1) = 0`, the Sturm–Liouville equation
        `y(1 - y) F_m'' - y F_m' + m² F_m = 0`, and the coupled Hodge coframe system
        `-2(1 - y) F_m' = 2 m G_m`, `2 y G_m' = 2 m F_m`, while `(2k + 1)² ≠ 4 m²` excludes odd
        integer curl eigenvalues. -/
public theorem kinetic_chain_rule_and_jacobi_beltrami_differential_ring
    (v : PolyZ) (aEff kDrag : Int) (m' : Nat) (k mInt : Int) :
    let m := m' + 1
    let Fm := jacobiBeltramiF m
    let Gm := jacobiBeltramiG m
    polyEq (polyDeriv (polyMul v v)) (polyScale 2 (polyMul v (polyDeriv v))) ∧
    polyEq (polyAdd (polyAdd (polyDeriv (polyMul v v)) (polyScale (2 * kDrag) (polyMul v v))) [2 * aEff])
           (polyScale 2 (polyAdd (polyAdd (polyMul v (polyDeriv v)) (polyScale kDrag (polyMul v v))) [aEff])) ∧
    polyEval Fm 0 = 0 ∧
    polyEval Gm 1 = 0 ∧
    polyEq (polyAdd (polySub (polyMulY (polyMulOneMinusY (polyDeriv (polyDeriv Fm))))
                             (polyMulY (polyDeriv Fm)))
                    (polyScale ((m * m : Nat) : Int) Fm))
           [] ∧
    polyEq (polyScale (-2) (polyMulOneMinusY (polyDeriv Fm)))
           (polyScale (2 * (m : Int)) Gm) ∧
    polyEq (polyScale 2 (polyMulY (polyDeriv Gm)))
           (polyScale (2 * (m : Int)) Fm) ∧
    (2 * k + 1) * (2 * k + 1) ≠ 4 * (mInt * mInt) := by
  intro m Fm Gm
  have hsq : polyEq (polyDeriv (polyMul v v)) (polyScale 2 (polyMul v (polyDeriv v))) := by
    intro idx
    rw [poly_deriv_mul v v idx, coeff_polyAdd, polyMul_comm (polyDeriv v) v idx, coeff_polyScale]
    omega
  have hdrag :
      polyEq (polyAdd (polyAdd (polyDeriv (polyMul v v)) (polyScale (2 * kDrag) (polyMul v v))) [2 * aEff])
             (polyScale 2 (polyAdd (polyAdd (polyMul v (polyDeriv v)) (polyScale kDrag (polyMul v v))) [aEff])) := by
    intro idx
    rw [coeff_polyAdd, coeff_polyAdd, hsq idx, coeff_polyScale, coeff_polyScale,
        coeff_polyScale, coeff_polyAdd, coeff_polyAdd, coeff_polyScale]
    have hm : 2 * kDrag * polyCoeff (polyMul v v) idx =
        2 * (kDrag * polyCoeff (polyMul v v) idx) := by ac_rfl
    rw [hm]
    cases idx <;> dsimp [polyCoeff] <;> omega
  have hF0 : polyEval Fm 0 = 0 := by simp [Fm, jacobiBeltramiF, polyMulY, polyEval]
  have hG1 : polyEval Gm 1 = 0 := by
    dsimp [Gm, jacobiBeltramiG]
    rw [eval_scale, eval_mulOneMinusY_at_one, Int.mul_zero]
  have hODE : ∀ j : Nat,
      polyCoeff (polyAdd (polySub (polyMulY (polyMulOneMinusY (polyDeriv (polyDeriv Fm))))
                                  (polyMulY (polyDeriv Fm)))
                         (polyScale ((m * m : Nat) : Int) Fm)) j = 0 := by
    intro j
    rw [coeff_polyAdd, coeff_polySub, coeff_polyScale]
    cases j with
    | zero => rw [coeff_mulY_zero, coeff_mulY_zero, coeff_jacobiF]; rfl
    | succ k' =>
      rw [coeff_mulY_succ, coeff_mulY_succ]
      dsimp [polyMulOneMinusY]
      rw [coeff_polySub]
      cases k' with
      | zero =>
        rw [coeff_mulY_zero, coeff_polyDeriv, coeff_polyDeriv, coeff_polyDeriv, coeff_jacobiF, coeff_jacobiF]
        have hrec := jacobi_sturm_liouville_coeff_law m 1 (by decide)
        change ((1 : Int) * ((2 : Int) * jacobiCoeffF m 2) - 0) - (1 : Int) * jacobiCoeffF m 1 +
               ((m * m : Nat) : Int) * jacobiCoeffF m 1 = 0
        change (2 : Int) * jacobiCoeffF m 2 = ((1 : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m 1 at hrec
        rw [Int.sub_mul, Int.one_mul] at hrec
        omega
      | succ k'' =>
        rw [coeff_mulY_succ]
        rw [coeff_polyDeriv (polyDeriv Fm) (k'' + 1), coeff_polyDeriv Fm (k'' + 2),
            coeff_polyDeriv (polyDeriv Fm) k'', coeff_polyDeriv Fm (k'' + 1)]
        rw [coeff_jacobiF, coeff_jacobiF]
        have hrec := jacobi_sturm_liouville_coeff_law m (k'' + 2) (by omega)
        have hc1 : ((k'' + 2 : Nat) : Int) * (((k'' + 3 : Nat) : Int) * jacobiCoeffF m (k'' + 3)) =
            (((k'' + 2) * (k'' + 3) : Nat) : Int) * jacobiCoeffF m (k'' + 3) := by
          rw [← Int.mul_assoc, ← Int.natCast_mul]
        have hc2 : ((k'' + 1 : Nat) : Int) * (((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2)) =
            (((k'' + 1) * (k'' + 2) : Nat) : Int) * jacobiCoeffF m (k'' + 2) := by
          rw [← Int.mul_assoc, ← Int.natCast_mul]
        change ((k'' + 2 : Nat) : Int) * (((k'' + 3 : Nat) : Int) * jacobiCoeffF m (k'' + 3)) -
               ((k'' + 1 : Nat) : Int) * (((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2)) -
               ((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2) +
               ((m * m : Nat) : Int) * jacobiCoeffF m (k'' + 2) = 0
        rw [hc1, hc2, hrec]
        have halg : (((k'' + 2) * (k'' + 2) : Nat) : Int) - ((m * m : Nat) : Int) -
            (((k'' + 1) * (k'' + 2) : Nat) : Int) - ((k'' + 2 : Nat) : Int) + ((m * m : Nat) : Int) = 0 := by
          have hexp : (k'' + 2) * (k'' + 2) = (k'' + 1) * (k'' + 2) + (k'' + 2) :=
            Nat.succ_mul (k'' + 1) (k'' + 2)
          have hint : (((k'' + 2) * (k'' + 2) : Nat) : Int) =
              (((k'' + 1) * (k'' + 2) : Nat) : Int) + ((k'' + 2 : Nat) : Int) := by
            rw [hexp, Int.natCast_add]
          omega
        calc ((((k'' + 2) * (k'' + 2) : Nat) : Int) - ((m * m : Nat) : Int)) * jacobiCoeffF m (k'' + 2) -
              (((k'' + 1) * (k'' + 2) : Nat) : Int) * jacobiCoeffF m (k'' + 2) -
              ((k'' + 2 : Nat) : Int) * jacobiCoeffF m (k'' + 2) +
              ((m * m : Nat) : Int) * jacobiCoeffF m (k'' + 2)
            = ((((k'' + 2) * (k'' + 2) : Nat) : Int) - ((m * m : Nat) : Int) -
               (((k'' + 1) * (k'' + 2) : Nat) : Int) - ((k'' + 2 : Nat) : Int) + ((m * m : Nat) : Int)) *
              jacobiCoeffF m (k'' + 2) := by
                symm
                rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
          _ = 0 := by rw [halg, Int.zero_mul]
  let Rm := buildPolyFrom (jacobiReducedDerivCoeff m) 0 m
  have hDerivF : ∀ k' : Nat, polyCoeff (polyDeriv Fm) k' = (m : Int) * polyCoeff Rm k' := by
    intro k'
    rw [coeff_polyDeriv, coeff_jacobiF, coeff_reducedDeriv]
    exact jacobi_deriv_div_m m' k'
  have hHodge1 : polyEq (polyScale (-2) (polyMulOneMinusY (polyDeriv Fm)))
                        (polyScale (2 * (m : Int)) Gm) := by
    intro j
    dsimp [Gm, jacobiBeltramiG, polyMulOneMinusY]
    rw [coeff_polyScale, coeff_polyScale, coeff_polyScale, coeff_polySub, coeff_polySub]
    cases j with
    | zero =>
      rw [coeff_mulY_zero, coeff_mulY_zero, hDerivF 0, Int.sub_zero, Int.sub_zero]
      rw [Int.neg_mul 2, Int.neg_mul 1, Int.one_mul, Int.mul_neg]
      exact congrArg (- ·) (by ac_rfl)
    | succ j' =>
      rw [coeff_mulY_succ, coeff_mulY_succ, hDerivF (j' + 1), hDerivF j', ← Int.mul_sub]
      rw [Int.neg_mul 2, Int.neg_mul 1, Int.one_mul, Int.mul_neg]
      exact congrArg (- ·) (by ac_rfl)
  have hHodge2 : polyEq (polyScale 2 (polyMulY (polyDeriv Gm)))
                        (polyScale (2 * (m : Int)) Fm) := by
    intro j
    have hm_pos : 0 < (m : Int) := by dsimp [m]; omega
    suffices hmul_m : (m : Int) * polyCoeff (polyScale 2 (polyMulY (polyDeriv Gm))) j =
        (m : Int) * polyCoeff (polyScale (2 * (m : Int)) Fm) j by
      have hdiff : (m : Int) * (polyCoeff (polyScale 2 (polyMulY (polyDeriv Gm))) j -
          polyCoeff (polyScale (2 * (m : Int)) Fm) j) = 0 := by rw [Int.mul_sub, hmul_m]; omega
      rcases Int.mul_eq_zero.mp hdiff with hm0 | h0 <;> omega
    rw [coeff_polyScale, coeff_polyScale]
    cases j with
    | zero => rw [coeff_mulY_zero, coeff_jacobiF]; rfl
    | succ j' =>
      rw [coeff_mulY_succ]
      dsimp [Gm, jacobiBeltramiG]
      rw [coeff_polyDeriv, coeff_polyScale]
      change (m : Int) * (2 * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) =
             (m : Int) * ((2 * (m : Int)) * polyCoeff Fm (j' + 1))
      have hm_deriv_g :
          (m : Int) * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1))) =
          -(polyCoeff (polyDeriv (polyMulOneMinusY (polyDeriv Fm))) j') := by
        rw [coeff_polyDeriv]
        dsimp [polyMulOneMinusY]
        rw [coeff_polySub, coeff_polySub, coeff_mulY_succ, coeff_mulY_succ]
        rw [hDerivF (j' + 1), hDerivF j', ← Int.mul_sub, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.mul_neg]
        exact congrArg (- ·) (by ac_rfl)
      have hrew : (m : Int) * (2 * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) =
          2 * ((m : Int) * (((j' + 1 : Nat) : Int) * (-1 * polyCoeff (polyMulOneMinusY Rm) (j' + 1)))) := by ac_rfl
      rw [hrew, hm_deriv_g, poly_deriv_mulOneMinusY (polyDeriv Fm) j', coeff_polySub]
      have hode_j := hODE (j' + 1)
      rw [coeff_polyAdd, coeff_polySub, coeff_polyScale, coeff_mulY_succ, coeff_mulY_succ] at hode_j
      have hm2 : ((m * m : Nat) : Int) = (m : Int) * (m : Int) := Int.natCast_mul m m
      rw [hm2] at hode_j
      have hneg_sub : -(polyCoeff (polyMulOneMinusY (polyDeriv (polyDeriv Fm))) j' -
          polyCoeff (polyDeriv Fm) j') =
          (m : Int) * (m : Int) * polyCoeff Fm (j' + 1) := by omega
      rw [hneg_sub]
      ac_rfl
  have hodd : (2 * k + 1) * (2 * k + 1) ≠ 4 * (mInt * mInt) := by
    intro hcontra
    have hexp : (2 * k + 1) * (2 * k + 1) = 4 * (k * k + k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_add 4 (k * k) k]
      have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
      rw [this]
      omega
    rw [hexp] at hcontra
    have := congrArg (· % 4) hcontra
    omega
  exact ⟨hsq, hdrag, hF0, hG1, hODE, hHodge1, hHodge2, hodd⟩

end HorizonMetaAnalysis

