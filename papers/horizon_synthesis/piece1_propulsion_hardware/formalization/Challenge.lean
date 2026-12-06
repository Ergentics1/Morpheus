module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic

/-!
# Palomar Challenge Surface — Horizon Synthesis Piece I (`HS-I`)

Trusted standalone statement surface for `28` Mathlib4 (`v4.36.0`) theorems backing
Morpheus Horizon Synthesis Piece I (*Shape-Controlled Gravitational Propulsion:
Hopf Holonomy, $J_2$ Symmetry Breaking, and Mechanical-Hub Sizing*, GitHub Release
`v1.7.4`), including the end-to-end dynamical orbital-work and power-ratio bridge
(`NEG-E21`) linking Proposition 2.1's 3D MacCullagh quadrupole acceleration and
perturbed Newtonian orbital EOM directly to secular orbital change, `Eq. (4.1)`,
`Eq. (4.2)` / `K9`, and Theorem 6.1 / Corollary 6.2's power ratio.

## Qualified Statement Scope (`3/6` Completely Proved, `3/6` Partial)
- **Completely proved in Lean (`3/6`):** `Proposition 2.1` (`prop:cancelfree`),
  `Theorem 3.3` (`thm:G1`), and `Corollary 6.2` (`cor:G4_universal`).
- **Partially formalized in Lean (`3/6`, analytic/symbolic core proved in Lean,
  classical literature & numerical compute tables explicitly separated):**
  - `Proposition 3.1` (`prop:hopf`): unitary chiral Hopf chart, `S²` projection,
    equilateral poles, collinear equator + `120°` pairwise collisions, constructive
    `C¹` horizontal lift via `intervalIntegral`, uniqueness, FTC holonomy, exact
    `-π(1 - cos ϑ₀)` and `-π/2` phase changes on the constructed latitude lift,
    sharp `√(2 - √3) L` minimum separation, and `NEG-W2`/`NEG-W25` counterexample
    are proved in Lean; classical Stokes' theorem on `S²` equating
    `∮ (1 - cos ϑ) dφ = Ω_solid` for arbitrary non-latitude smooth closed loops is
    cited as classical literature.
  - `Proposition 4.1` (`prop:K9`) + Section 5: exact `K9` derivative & unique global
    maximizer `e_opt*`, unique `K8` root `e_50*`, `F35`/subsurface/Bennu bounds,
    `SO(3)` `R_x(+90°) R_z(-90°)` factorization, 3-cycle, universal `+2π/3` Rodrigues
    formula, dynamical König decomposition, Newton-EOM Noether conservation `J(t) = J(0)`,
    zero-spin orbital plane-lock, and global 3-mass zero-momentum Grönwall plane-lock
    are proved in Lean; dimensional WGS84 `m/s/yr` mission tables, tidal tensions,
    and 5-orbit planar (`R1`) / 3D oblate `J_2` (`R2`) RK4 runs live in the Python,
    `#![forbid(unsafe_code)]` Pure Rust, and hardware-`FENV` C++20 UBSan compute suite.
  - `Theorem 6.1` (`thm:G4`): universal dimensional cancellation, exact `I_0`-invariant
    algebraic irrationals `37000√15/14553` (`9.85×`) & `296000√5/43659` (`15.16×`),
    certified `q = 0.80`/`0.90` brackets, exact `740/33` mechanical-hub reduction,
    and centrifugal energy invariance are proved in Lean; dimensional Watt dissipation
    (`13.92 W`), Zylon tether mass (`3.93 kg`), and 5-year Hall thruster mass tables
    live in Python, Rust, and C++20.

## Trust Boundary (`NEG-W29`, `NEG-W31`, `NEG-W32`, `NEG-E17`, `NEG-E19`, `NEG-E20`)
- **Imports:** Lean core + pinned Mathlib4 (`v4.36.0`) only; zero custom library imports.
- **Canonical Mathlib4 types only** (zero custom `structure` or `inductive` encodings):
  - **Pillar 1 (`6` theorems):** repaired Eq. (2.1) (`NEG-W31`) over `Fin 3 → ℝ`, exact
    3D MacCullagh second-order Taylor expansion Eq. (2.2) (`NEG-W32`, `NEG-E20`) with
    local derivative link `HasDerivAt (da i) (da' i t) t` on `(-δ, δ)`, Peano remainder
    `(da i t - t² Δa_quad_i) =o[nhds 0] t²`, and `Tendsto` limit `(da i t - t² Δa_quad_i)/t² → 0`,
    exact 1D radial dumbbell identity with smooth `O(ε⁴)` correspondence bound `≤ 16 ε⁴`
    on `|ε| ≤ 1/2`, and planar quadrupole-inertia duality (`NEG-W4`).
  - **Pillar 2 (`7` theorems):** unitary chiral map + `rhoToJacobi` round-trip, `S²`
    projection, equilateral poles / collinear equator / `120°` collisions, chiral
    angular-momentum invariance, explicit `intervalIntegral` `C¹` horizontal lift
    construction + uniqueness + FTC phase change + `-π(1 - cos ϑ₀)` / `-π/2` evaluation
    on the constructed lift, sharp `√(2 - √3) L` separation, and `WP 030` counterexample.
  - **Pillar 3 (`4` theorems):** pure meridian `HasDerivAt` ODE (where `q²/(1 - q²)` is
    conditional on `|q'| = 2|Ω q|`), general zero-angular-momentum Hopf kinetic-energy law
    `K_int = (1/2) I₀ (q'²/(4(1 - q²)) + θ'² q²/(1 - q²))` with exact complex quadrupole
    `χ`-invariance (`∑ m ρ_a² = I₀ q exp(2 i θ)`), zero-spin fixed-shape rigidity
    (`β' = 0 → χ' = 0 → θ' = 0`), forced constant-latitude longitude circulation
    (`β' = 0, θ' = Ω ≠ 0 → χ' = -2 Ω / cos β ≠ 0` and `K_int / ((1/2) I₀ Ω²) = q²/(1 - q²)`),
    and universal lower bound `≥ q²/(1 - q²)` for `|θ'| ≥ |Ω|` (`NEG-E19`, `NEG-E20`),
    plus Correspondence Kernel `K4` bound `≤ (4/3) q⁴` + `Filter.Tendsto` blowup as
    `q → 1⁻`, and sharp arm-radius envelope `L √((2/3)(1 + q))` / cap `q ≤ 1/2`.
  - **Pillar 4 (`5` theorems):** `K9` derivative & unique 16-digit maximizer `e_opt*`,
    unique `K8` root `e_50*`, `SO(3)` `R_tot` factorization / 3-cycle / Rodrigues formula /
    static 3-mass coplanarity lemma, plus full dynamical König decomposition, Newton-EOM
    Noether conservation `J(t) = J(0)`, zero-spin orbital plane-lock, and global Grönwall
    3-mass zero-momentum plane-lock (`r_a(t)_2 = v_a(t)_2 = acc_a(t)_2 = 0` for all `t ∈ ℝ`).
  - **Pillar 5 (`3` theorems):** universal dimensional cancellation of `(I₀, μ, r_p, π)`,
    exact algebraic floors & `740/33` mechanical-hub bypass, and Corollary 6.2 unique
    all-orbit cubic minimizer `e_G4* ∈ [0.1810828736, 0.1810828737]` certifying `> 9.3215×`.
-/

@[expose] public section

namespace MorpheusHS1Challenge

open scoped BigOperators Matrix

/-! ### Standalone Canonical Definitions (Mathlib4 Types Only, Zero `sorry` in Definitions) -/

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Inverse Jacobi transformation mapping `(z_1, z_2) ∈ ℂ²` to barycentric positions `ρ : Fin 3 → ℂ`. -/
noncomputable def jacobiToRho (z1 z2 : ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)
  | ⟨1, _⟩ => -z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)
  | ⟨2, _⟩ => -(2 : ℂ) * z2 / (Real.sqrt 6 : ℂ)

/-- Forward complex Jacobi map `ρ ↦ (z_1, z_2)` matching Eq. (3.1). -/
noncomputable def rhoToJacobi (ρ : Fin 3 → ℂ) : ℂ × ℂ :=
  ((ρ 0 - ρ 1) / (Real.sqrt 2 : ℂ), (ρ 0 + ρ 1 - 2 * ρ 2) / (Real.sqrt 6 : ℂ))

/-- Unitary equilateral-pole basis `w_± = (z_1 ± i z_2) / √2`. -/
noncomputable def jacobiToChiral (z1 z2 : ℂ) : ℂ × ℂ :=
  ((z1 + Complex.I * z2) / (Real.sqrt 2 : ℂ), (z1 - Complex.I * z2) / (Real.sqrt 2 : ℂ))

/-- Inverse unitary map `(w_+, w_-) ↦ (z_1, z_2) = ((w_+ + w_-)/√2, -i (w_+ - w_-)/√2)`. -/
noncomputable def chiralToJacobi (wp wm : ℂ) : ℂ × ℂ :=
  ((wp + wm) / (Real.sqrt 2 : ℂ), -Complex.I * (wp - wm) / (Real.sqrt 2 : ℂ))

/-- Equilateral-pole Hopf chart `g4nChart L θ β χ : Fin 3 → ℂ`. -/
noncomputable def g4nChart (L θ β χ : ℝ) : Fin 3 → ℂ :=
  let wp : ℂ := ((Real.sqrt 2 * L * Real.cos (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))
  let wm : ℂ := ((Real.sqrt 2 * L * Real.sin (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))
  let z := chiralToJacobi wp wm
  jacobiToRho z.1 z.2

/-- Unrotated `WP 030` chart `wp030Chart L θ Θ Φ : Fin 3 → ℂ`. -/
noncomputable def wp030Chart (L θ Θ Φ : ℝ) : Fin 3 → ℂ :=
  let z1 : ℂ := ((Real.sqrt 2 * L * Real.cos (Θ / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ + Φ / 2 : ℝ) : ℂ))
  let z2 : ℂ := ((Real.sqrt 2 * L * Real.sin (Θ / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - Φ / 2 : ℝ) : ℂ))
  jacobiToRho z1 z2

/-- Hopf projection `π(w_+, w_-) ∈ ℝ³`. -/
noncomputable def hopfProj (L : ℝ) (wp wm : ℂ) : Fin 3 → ℝ :=
  ![ (2 * (wp * starRingEnd ℂ wm).re) / (2 * L ^ 2),
     (2 * (wp * starRingEnd ℂ wm).im) / (2 * L ^ 2),
     (Complex.normSq wp - Complex.normSq wm) / (2 * L ^ 2) ]

/-- Safe-perigee annual eccentricity objective `g_K9(e) = (3 e + e^3) (1 - e) / (1 + e)^3`. -/
noncomputable def gK9 (e : ℝ) : ℝ :=
  (3 * e + e ^ 3) * (1 - e) / (1 + e) ^ 3

/-- Quartic derivative numerator `P_K9(e) = 3 - 12 e + 6 e^2 - 4 e^3 - e^4`. -/
noncomputable def pK9 (e : ℝ) : ℝ :=
  3 - 12 * e + 6 * e ^ 2 - 4 * e ^ 3 - e ^ 4

/-- Explicit 3D holonomy rotation `R_tot = R_x(+90°) R_z(-90°)` over `ℝ`. -/
def rTotMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 0, 1,  0;
      0, 0, -1;
     -1, 0,  0 ]

/-- Universal Theorem G4 eccentricity factor `h_G4(e) = (1 + e)^(9/2) / ((3 e + e³) (1 - e)^(3/2))`. -/
noncomputable def hG4 (e : ℝ) : ℝ :=
  (Real.sqrt (1 + e)) ^ 9 / ((3 * e + e ^ 3) * (Real.sqrt (1 - e)) ^ 3)

/-- Monotone cubic derivative factor `q_G4(e) = 2 e³ - 3 e² + 6 e - 1`. -/
noncomputable def qG4 (e : ℝ) : ℝ :=
  2 * e ^ 3 - 3 * e ^ 2 + 6 * e - 1

/-! ### Pillar 1: Exact 3D Cancellation-Free Tidal Acceleration, 3D MacCullagh & Quadrupole Duality -/

theorem alpha_cube_sub_one_cancellation (s : ℝ) (hs : 0 < 1 + s) :
    let α := (Real.sqrt (1 + s))⁻¹
    (α - 1 = -s / ((1 + s) * (1 + α))) ∧
    (α ^ 3 - 1 = -(s * (1 + α + α ^ 2)) / ((1 + s) * (1 + α))) := by
  sorry

theorem normSq3_add_factor (R ρ : Fin 3 → ℝ) (hR : 0 < normSq3 R) :
    let s := (2 * dot3 R ρ + normSq3 ρ) / normSq3 R
    normSq3 (fun i => R i + ρ i) = normSq3 R * (1 + s) := by
  sorry

theorem tidal_acceleration_exact_cancellation_free
    (μ : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ)
    (hR : 0 < normSq3 R)
    (hs : ∀ a : Fin 3, 0 < 1 + (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R) :
    let rMag := Real.sqrt (normSq3 R)
    let r3 := rMag ^ 3
    let s : Fin 3 → ℝ := fun a => (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
    let α : Fin 3 → ℝ := fun a => (Real.sqrt (1 + s a))⁻¹
    ∀ i : Fin 3,
      (-(μ / 3) * ∑ a : Fin 3,
          (R i + ρ a i) / (Real.sqrt (normSq3 (fun j => R j + ρ a j)) ^ 3))
        - (-μ * R i / r3) =
      -(μ / (3 * r3)) * ∑ a : Fin 3,
        (-(s a * (1 + α a + (α a) ^ 2)) / ((1 + s a) * (1 + α a)) * R i +
          ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i) := by
  sorry

theorem radial_dumbbell_cancellation_free_and_correspondence (ε : ℝ) (hε : |ε| < 1) :
    let exact := 2 * ε ^ 2 * (3 - ε ^ 2) / (1 - ε ^ 2) ^ 2
    (((1 + ε) ^ 2)⁻¹ + ((1 - ε) ^ 2)⁻¹ - 2 = exact) ∧
    (exact - 6 * ε ^ 2 = 2 * ε ^ 4 * (5 - 3 * ε ^ 2) / (1 - ε ^ 2) ^ 2) ∧
    (0 ≤ exact - 6 * ε ^ 2) ∧
    (|ε| ≤ 1 / 2 → exact - 6 * ε ^ 2 ≤ 16 * ε ^ 4) := by
  sorry

theorem planar_quadrupole_inertia_duality (m : ℝ) (ρ : Fin 3 → ℂ) :
    let Qxx : ℝ := ∑ a : Fin 3, m * (ρ a).re ^ 2
    let Qyy : ℝ := ∑ a : Fin 3, m * (ρ a).im ^ 2
    let Qxy : ℝ := ∑ a : Fin 3, m * (ρ a).re * (ρ a).im
    let Ixx : ℝ := Qyy
    let Iyy : ℝ := Qxx
    let Ixy : ℝ := -Qxy
    (Ixx + Iyy = Qxx + Qyy) ∧
    (Ixx - Iyy = -(Qxx - Qyy)) ∧
    (2 * Ixy = -(2 * Qxy)) ∧
    (((Ixx - Iyy : ℝ) : ℂ) + 2 * Complex.I * (Ixy : ℂ) =
      -∑ a : Fin 3, (m : ℂ) * (ρ a) ^ 2) := by
  sorry

/-- Exact 3D MacCullagh quadrupole second-order Taylor expansion (Proposition 2.1, Eq. 2.2,
    `NEG-W32`, `NEG-E20`): proves the local derivative link `HasDerivAt (da i) (da' i t) t`
    on `(-δ, δ)`, exact 0th/1st/2nd derivatives at `t = 0`, and the literal second-order
    Taylor expansion `(da i t - t² Δa_quad_i) =o[nhds 0] t²` and
    `(da i t - t² Δa_quad_i) / t² → 0` as `t → 0` (`t ≠ 0`). -/
theorem maccullagh_quadrupole_second_order_expansion
    (μ M : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ)
    (hM : M ≠ 0) (hR : 0 < normSq3 R) (hcom : ∀ i : Fin 3, ∑ a : Fin 3, ρ a i = 0) :
    let rMag := Real.sqrt (normSq3 R)
    let m := M / 3
    let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ a : Fin 3, m * ρ a j * ρ a k
    let trQ : ℝ := ∑ j : Fin 3, Q j j
    let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
    let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
    let mac : Fin 3 → ℝ := fun i =>
      (3 * μ) / (2 * M * rMag ^ 5) *
        ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i)
    let da : Fin 3 → ℝ → ℝ := fun i t =>
      (-(μ / 3) * ∑ a : Fin 3,
          (R i + t * ρ a i) / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3))
        - (-μ * R i / rMag ^ 3)
    let da' : Fin 3 → ℝ → ℝ := fun i t =>
      -(μ / 3) * ∑ a : Fin 3,
        (ρ a i / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3) -
          3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)) /
            (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 5))
    ∀ i : Fin 3,
      (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
        (∀ a : Fin 3, 0 < normSq3 (fun j => R j + t * ρ a j)) ∧
        HasDerivAt (da i) (da' i t) t) ∧
      da i 0 = 0 ∧
      HasDerivAt (da i) (da' i 0) 0 ∧
      da' i 0 = 0 ∧
      HasDerivAt (da' i) (2 * mac i) 0 ∧
      (fun t : ℝ => da i t - t ^ 2 * mac i) =o[nhds 0] (fun t : ℝ => t ^ 2) ∧
      Filter.Tendsto (fun t : ℝ => (da i t - t ^ 2 * mac i) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  sorry

/-! ### Pillar 2: Equilateral-Pole Hopf Fibration, General Horizontal Lift & `-90°` Holonomy -/

theorem chiral_hopf_unitary_and_sphere (wp wm : ℂ) :
    let z := chiralToJacobi wp wm
    let ρ := jacobiToRho z.1 z.2
    (jacobiToChiral z.1 z.2 = (wp, wm)) ∧
    (∑ a : Fin 3, ρ a = 0) ∧
    (Complex.normSq z.1 + Complex.normSq z.2 = Complex.normSq wp + Complex.normSq wm) ∧
    (∑ a : Fin 3, Complex.normSq (ρ a) = Complex.normSq wp + Complex.normSq wm) ∧
    (∑ a : Fin 3, (ρ a) ^ 2 = 2 * wp * wm) ∧
    (∀ L : ℝ, L ≠ 0 → Complex.normSq wp + Complex.normSq wm = 2 * L ^ 2 →
      ∑ i : Fin 3, (hopfProj L wp wm i) ^ 2 = 1) ∧
    (rhoToJacobi ρ = z) := by
  sorry

theorem hopf_poles_equilateral_and_equator_collinear (wp wm : ℂ) :
    let z := chiralToJacobi wp wm
    let ρ := jacobiToRho z.1 z.2
    (wm = 0 →
      Complex.normSq (ρ 0 - ρ 1) = Complex.normSq wp ∧
      Complex.normSq (ρ 1 - ρ 2) = Complex.normSq wp ∧
      Complex.normSq (ρ 2 - ρ 0) = Complex.normSq wp) ∧
    (wp = 0 →
      Complex.normSq (ρ 0 - ρ 1) = Complex.normSq wm ∧
      Complex.normSq (ρ 1 - ρ 2) = Complex.normSq wm ∧
      Complex.normSq (ρ 2 - ρ 0) = Complex.normSq wm) ∧
    (Complex.normSq wp = Complex.normSq wm →
      ((ρ 1 - ρ 0) * starRingEnd ℂ (ρ 2 - ρ 0)).im = 0) ∧
    (∀ L θ : ℝ,
      g4nChart L θ (Real.pi / 2) Real.pi 0 = g4nChart L θ (Real.pi / 2) Real.pi 1 ∧
      g4nChart L θ (Real.pi / 2) (Real.pi / 3) 1 = g4nChart L θ (Real.pi / 2) (Real.pi / 3) 2 ∧
      g4nChart L θ (Real.pi / 2) (-(Real.pi / 3)) 2 = g4nChart L θ (Real.pi / 2) (-(Real.pi / 3)) 0) := by
  sorry

theorem angular_momentum_chiral_invariant (wp wm wp' wm' : ℂ) :
    let z := chiralToJacobi wp wm
    let z' := chiralToJacobi wp' wm'
    (starRingEnd ℂ z.1 * z'.1 + starRingEnd ℂ z.2 * z'.2).im =
    (starRingEnd ℂ wp * wp' + starRingEnd ℂ wm * wm').im := by
  sorry

/-- Exact `HasDerivAt` zero-angular-momentum horizontal lift construction, uniqueness, and
    FTC phase-holonomy identity for EVERY `C¹` shape-sphere curve `t ↦ (ϑ(t), φ(t))` on `S²`,
    exact phase-gauge equivalence to `g4nChart`, and direct evaluation of the constructed
    constant-latitude horizontal lift holonomy (`-π(1 - cos ϑ₀)` and `-π/2` at `ϑ₀ = π/3`). -/
theorem hopf_horizontal_lift_and_holonomy (L ϑ0 : ℝ) :
    (∀ (ϑ φ θ : ℝ → ℝ) (t ϑ' φ' : ℝ),
      HasDerivAt ϑ ϑ' t →
      HasDerivAt φ φ' t →
      HasDerivAt θ (-(Real.sin (ϑ t / 2)) ^ 2 * φ') t →
      let wp : ℝ → ℂ := fun u =>
        ((Real.sqrt 2 * L * Real.cos (ϑ u / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ u : ℂ))
      let wm : ℝ → ℂ := fun u =>
        ((Real.sqrt 2 * L * Real.sin (ϑ u / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ u + φ u : ℝ) : ℂ))
      let θ' : ℝ := -(Real.sin (ϑ t / 2)) ^ 2 * φ'
      let wp' : ℂ :=
        ((Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ t : ℂ)) + wp t * (Complex.I * (θ' : ℂ))
      let wm' : ℂ :=
        ((Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ)) + wm t * (Complex.I * ((θ' + φ' : ℝ) : ℂ))
      HasDerivAt wp wp' t ∧ HasDerivAt wm wm' t ∧
      (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 ∧
      θ' = -(1 - Real.cos (ϑ t)) / 2 * φ') ∧
    (∀ (ϑ ϑ' φ φ' : ℝ → ℝ) (a θ0 : ℝ),
      (∀ t, HasDerivAt ϑ (ϑ' t) t) →
      (∀ t, HasDerivAt φ (φ' t) t) →
      Continuous φ' →
      let θLift : ℝ → ℝ := fun t => θ0 + ∫ s in a..t, -(1 - Real.cos (ϑ s)) / 2 * φ' s
      let wp : ℝ → ℂ := fun u =>
        ((Real.sqrt 2 * L * Real.cos (ϑ u / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θLift u : ℂ))
      let wm : ℝ → ℂ := fun u =>
        ((Real.sqrt 2 * L * Real.sin (ϑ u / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θLift u + φ u : ℝ) : ℂ))
      θLift a = θ0 ∧
      (∀ t : ℝ, HasDerivAt θLift (-(Real.sin (ϑ t / 2)) ^ 2 * φ' t) t) ∧
      (∀ t : ℝ, ∃ wp' wm' : ℂ,
        HasDerivAt wp wp' t ∧ HasDerivAt wm wm' t ∧
        (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0) ∧
      (∀ θAlt : ℝ → ℝ, θAlt a = θ0 →
        (∀ t : ℝ, HasDerivAt θAlt (-(Real.sin (ϑ t / 2)) ^ 2 * φ' t) t) →
        ∀ t : ℝ, θAlt t = θLift t) ∧
      (∀ b : ℝ, θLift b - θLift a = ∫ s in a..b, -(1 - Real.cos (ϑ s)) / 2 * φ' s)) ∧
    (∀ (θ φ : ℝ),
      let wp : ℂ := ((Real.sqrt 2 * L * Real.cos (ϑ0 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let wm : ℂ := ((Real.sqrt 2 * L * Real.sin (ϑ0 / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))
      jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2 =
        g4nChart L (θ + φ / 2) ϑ0 (-φ)) ∧
    (∀ θinit : ℝ,
      let θLat : ℝ → ℝ := fun t => θinit + ∫ _s in (0 : ℝ)..t, -(1 - Real.cos ϑ0) / 2 * (1 : ℝ)
      θLat (2 * Real.pi) - θLat 0 = -Real.pi * (1 - Real.cos ϑ0)) ∧
    (∀ θinit : ℝ,
      let θLat3 : ℝ → ℝ := fun t => θinit + ∫ _s in (0 : ℝ)..t, -(1 - Real.cos (Real.pi / 3)) / 2 * (1 : ℝ)
      θLat3 (2 * Real.pi) - θLat3 0 = -(Real.pi / 2)) := by
  sorry

theorem g4nChart_pairwise_sq_separations (L θ β χ : ℝ) :
    let ρ := g4nChart L θ β χ
    (Complex.normSq (ρ 0 - ρ 1) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos χ)) ∧
    (Complex.normSq (ρ 1 - ρ 2) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos (χ + 2 * Real.pi / 3))) ∧
    (Complex.normSq (ρ 2 - ρ 0) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos (χ - 2 * Real.pi / 3))) := by
  sorry

theorem hopf_equilateral_pole_collision_free_minsep (L : ℝ) (hL : 0 < L) :
    (0 < Real.sqrt (2 - Real.sqrt 3) * L) ∧
    (∀ (θ χ : ℝ) (i j : Fin 3), i ≠ j →
      Real.sqrt (2 - Real.sqrt 3) * L ≤ ‖g4nChart L θ (Real.pi / 3) χ i - g4nChart L θ (Real.pi / 3) χ j‖) ∧
    (∀ θ : ℝ,
      ‖g4nChart L θ (Real.pi / 3) Real.pi 0 - g4nChart L θ (Real.pi / 3) Real.pi 1‖ =
        Real.sqrt (2 - Real.sqrt 3) * L) := by
  sorry

theorem wp030_chart_binary_collision_and_sign_reversal (L θ : ℝ) :
    (wp030Chart L θ (Real.pi / 3) 0 1 = wp030Chart L θ (Real.pi / 3) 0 2) ∧
    (wp030Chart L θ (Real.pi / 3) Real.pi 0 = wp030Chart L θ (Real.pi / 3) Real.pi 2) ∧
    (∀ a : Fin 3,
      wp030Chart L (θ - Real.pi / 2) (Real.pi / 3) (2 * Real.pi) a =
        Complex.I * wp030Chart L θ (Real.pi / 3) 0 a) := by
  sorry

/-! ### Pillar 3: Theorem G1 Kinetic-Energy Wall & Correspondence `K4` -/

/-- Pure meridian pumping stroke (`θ' = 0, φ' = 0`): exact `HasDerivAt` kinetic-energy ODE
    `K_int / ((1/2) I₀ Ω²) = q'² / (4 Ω² (1 - q²))`, which specializes to `q² / (1 - q²)`
    when driven at meridian speed `|q'| = 2 |Ω q|` (contrasted with the unconditional
    zero-spin rotational derivation in `theorem_g1_zero_spin_rotational_wall`). -/
theorem theorem_g1_meridian_kinetic_energy_ode
    (M L θ φ Ω : ℝ) (ϑ : ℝ → ℝ) (t ϑ' : ℝ)
    (hϑ : HasDerivAt ϑ ϑ' t) (hM : M ≠ 0) (hL : L ≠ 0) (hΩ : Ω ≠ 0)
    (hcos : Real.cos (ϑ t) ≠ 0) :
    let m := M / 3
    let I0 := (2 / 3 : ℝ) * M * L ^ 2
    let wp : ℝ → ℂ := fun u =>
      ((Real.sqrt 2 * L * Real.cos (ϑ u / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ + φ / 2 : ℝ) : ℂ))
    let wm : ℝ → ℂ := fun u =>
      ((Real.sqrt 2 * L * Real.sin (ϑ u / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ - φ / 2 : ℝ) : ℂ))
    let wp' : ℂ :=
      ((Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ + φ / 2 : ℝ) : ℂ))
    let wm' : ℂ :=
      ((Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ - φ / 2 : ℝ) : ℂ))
    let q : ℝ → ℝ := fun u => Real.sin (ϑ u)
    let q' : ℝ := Real.cos (ϑ t) * ϑ'
    let z' := chiralToJacobi wp' wm'
    let ρ' := jacobiToRho z'.1 z'.2
    let K_int : ℝ := (1 / 2 : ℝ) * m * (Complex.normSq wp' + Complex.normSq wm')
    HasDerivAt wp wp' t ∧
    HasDerivAt wm wm' t ∧
    HasDerivAt q q' t ∧
    Complex.normSq z'.1 + Complex.normSq z'.2 = Complex.normSq wp' + Complex.normSq wm' ∧
    (∑ a : Fin 3, Complex.normSq (ρ' a)) = Complex.normSq wp' + Complex.normSq wm' ∧
    K_int = (1 / 2 : ℝ) * I0 * (ϑ' / 2) ^ 2 ∧
    K_int / ((1 / 2 : ℝ) * I0 * Ω ^ 2) = q' ^ 2 / (4 * Ω ^ 2 * (1 - (q t) ^ 2)) := by
  sorry

/-- Analytic properties of the Theorem G1 wall `q² / (1 - q²)` (exact meridian specialization
    under `|q'| = 2 |Ω q|`, exact anchors, small-`q` Correspondence Kernel `K4` bound
    `≤ (4/3) q⁴` on `[0, 1/2]`, and `Filter.Tendsto ... atTop` divergence as `q → 1⁻`). -/
theorem theorem_g1_peak_ratio_correspondence_and_divergence :
    (∀ q Ω : ℝ, Ω ≠ 0 → 1 - q ^ 2 ≠ 0 →
      (2 * Ω * q) ^ 2 / (4 * Ω ^ 2 * (1 - q ^ 2)) = q ^ 2 / (1 - q ^ 2)) ∧
    (((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) = 1 / 3) ∧
     ((1 / Real.sqrt 2) ^ 2 / (1 - (1 / Real.sqrt 2) ^ 2) = 1) ∧
     ((17 / 20 : ℝ) ^ 2 / (1 - (17 / 20 : ℝ) ^ 2) = 289 / 111) ∧
     ((19 / 20 : ℝ) ^ 2 / (1 - (19 / 20 : ℝ) ^ 2) = 361 / 39)) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
      0 ≤ q ^ 2 / (1 - q ^ 2) - q ^ 2 ∧ q ^ 2 / (1 - q ^ 2) - q ^ 2 ≤ (4 / 3 : ℝ) * q ^ 4) ∧
    Filter.Tendsto (fun q : ℝ => q ^ 2 / (1 - q ^ 2)) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  sorry

theorem theorem_g1_arm_radius_envelope_and_span_cap (L : ℝ) (hL : 0 < L) :
    (∀ θ β χ : ℝ,
      let ρ := g4nChart L θ β χ
      Complex.normSq (ρ 0) = (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos (χ + 2 * Real.pi / 3)) ∧
      Complex.normSq (ρ 1) = (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos (χ - 2 * Real.pi / 3)) ∧
      Complex.normSq (ρ 2) = (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos χ)) ∧
    (∀ θ β χ : ℝ, 0 ≤ Real.sin β → ∀ a : Fin 3,
      ‖g4nChart L θ β χ a‖ ≤ L * Real.sqrt ((2 / 3 : ℝ) * (1 + Real.sin β))) ∧
    (∀ θ β : ℝ, 0 ≤ Real.sin β →
      ‖g4nChart L θ β Real.pi 2‖ = L * Real.sqrt ((2 / 3 : ℝ) * (1 + Real.sin β))) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (L * Real.sqrt ((2 / 3 : ℝ) * (1 + q)) ≤ L ↔ q ≤ 1 / 2)) ∧
    ((11401 / 10000 : ℝ) < Real.sqrt ((2 / 3 : ℝ) * (1 + 19 / 20)) ∧
      Real.sqrt ((2 / 3 : ℝ) * (1 + 19 / 20)) < (11402 / 10000 : ℝ)) := by
  sorry

/-- Dynamical Theorem G1 (general zero-angular-momentum Hopf kinetic-energy law,
    `NEG-E19`, `NEG-E20`): for ANY differentiable shape-sphere trajectory
    `t ↦ (θ(t), β(t), χ(t))` in `g4nChart`:
      1. The planar complex mass-quadrupole moment `∑_a m ρ_a² = I₀ q exp(2 i θ)` depends
         solely on quadrupole amplitude `q = sin β` and principal-axis orientation `θ`
         (independent of shape-sphere longitude `χ`).
      2. Zero internal angular momentum `Im(w_+^* w_+' + w_-^* w_-') = 0` is equivalent to
         `χ' = -2 θ' / cos β`. In particular, a truly fixed shape-sphere position
         (`β' = 0, χ' = 0`) forces `θ' = 0` (zero-spin rigidity).
      3. Under zero spin, `K_int = (1/2) I₀ (q'² / (4(1 - q²)) + θ'² q² / (1 - q²))`.
      4. Rotating the quadrupole principal axis at rate `θ' = Ω ≠ 0` at **constant
         shape-sphere latitude / fixed quadrupole amplitude** (`β' = 0`, `q' = 0`) under
         zero spin necessarily drives internal longitude circulation
         `χ' = -2 Ω / cos β ≠ 0` (moving along the latitude circle `β = const`, not a
         fixed shape) and incurs exact kinetic energy `K_int / ((1/2) I₀ Ω²) = q² / (1 - q²)`,
         while any zero-spin trajectory with `|θ'| ≥ |Ω|` obeys `≥ q² / (1 - q²)`. -/
theorem theorem_g1_zero_spin_rotational_wall
    (M L : ℝ) (θ β χ : ℝ → ℝ) (t θ' β' χ' : ℝ)
    (hθ : HasDerivAt θ θ' t) (hβ : HasDerivAt β β' t) (hχ : HasDerivAt χ χ' t)
    (hM : 0 < M) (hL : L ≠ 0) (hcos : Real.cos (β t) ≠ 0) :
    let m := M / 3
    let I0 := (2 / 3 : ℝ) * M * L ^ 2
    let wp : ℝ → ℂ := fun u =>
      ((Real.sqrt 2 * L * Real.cos (β u / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ u + χ u / 2 : ℝ) : ℂ))
    let wm : ℝ → ℂ := fun u =>
      ((Real.sqrt 2 * L * Real.sin (β u / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ u - χ u / 2 : ℝ) : ℂ))
    let wp' : ℂ :=
      ((Real.sqrt 2 * L * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) +
        wp t * (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ))
    let wm' : ℂ :=
      ((Real.sqrt 2 * L * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) +
        wm t * (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ))
    let q : ℝ → ℝ := fun u => Real.sin (β u)
    let q' : ℝ := Real.cos (β t) * β'
    let z := chiralToJacobi (wp t) (wm t)
    let ρ := jacobiToRho z.1 z.2
    let z' := chiralToJacobi wp' wm'
    let ρ' := jacobiToRho z'.1 z'.2
    let K_int : ℝ := (1 / 2 : ℝ) * m * (Complex.normSq wp' + Complex.normSq wm')
    HasDerivAt wp wp' t ∧
    HasDerivAt wm wm' t ∧
    HasDerivAt q q' t ∧
    (∑ a : Fin 3, (m : ℂ) * (ρ a) ^ 2) =
      ((I0 * q t : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ t : ℝ) : ℂ)) ∧
    Complex.normSq z'.1 + Complex.normSq z'.2 = Complex.normSq wp' + Complex.normSq wm' ∧
    (∑ a : Fin 3, Complex.normSq (ρ' a)) = Complex.normSq wp' + Complex.normSq wm' ∧
    ((starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 ↔
      θ' + (1 / 2 : ℝ) * Real.cos (β t) * χ' = 0) ∧
    ((starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 ↔
      χ' = -(2 * θ') / Real.cos (β t)) ∧
    ((starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 →
      β' = 0 → χ' = 0 → θ' = 0) ∧
    ((starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 →
      K_int = (1 / 2 : ℝ) * I0 *
        (q' ^ 2 / (4 * (1 - (q t) ^ 2)) + θ' ^ 2 * ((q t) ^ 2 / (1 - (q t) ^ 2)))) ∧
    ((starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 →
      β' = 0 → ∀ Ω : ℝ, Ω ≠ 0 → θ' = Ω →
      χ' = -(2 * Ω) / Real.cos (β t) ∧ χ' ≠ 0 ∧
      K_int / ((1 / 2 : ℝ) * I0 * Ω ^ 2) = (q t) ^ 2 / (1 - (q t) ^ 2)) ∧
    ((starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 →
      ∀ Ω : ℝ, Ω ≠ 0 → |Ω| ≤ |θ'| →
      (q t) ^ 2 / (1 - (q t) ^ 2) ≤ K_int / ((1 / 2 : ℝ) * I0 * Ω ^ 2)) := by
  sorry

/-! ### Pillar 4: Safe-Perigee `K9`/`K8` Calculus, 3D `SO(3)` & Dynamical Noether Plane-Lock -/

theorem k9_objective_deriv_and_strict_anti_quartic :
    (∀ e : ℝ, -1 < e → HasDerivAt gK9 (pK9 e / (1 + e) ^ 4) e) ∧
    (∀ e : ℝ, HasDerivAt pK9 (-12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3) e) ∧
    (∀ e : ℝ, 0 ≤ e → -12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3 < 0) ∧
    StrictAntiOn pK9 (Set.Ici 0) := by
  sorry

theorem k9_unique_global_maximizer_and_bracket :
    ∃! e_opt : ℝ,
      e_opt ∈ Set.Ioo (0 : ℝ) 1 ∧
      pK9 e_opt = 0 ∧
      (28170155790877390 / 10 ^ 17 : ℝ) ≤ e_opt ∧
      e_opt ≤ (28170155790877416 / 10 ^ 17 : ℝ) ∧
      (∀ e ∈ Set.Ioo (0 : ℝ) 1, e ≠ e_opt → gK9 e < gK9 e_opt) := by
  sorry

theorem k8_retention_scale_unique_root_and_f35_bounds :
    (∃! e50 : ℝ,
      e50 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((1 - e50) / (1 + e50)) ^ 3 = 1 / 2 ∧
      (11501333195111552 / 10 ^ 17 : ℝ) ≤ e50 ∧
      e50 ≤ (11501333195111600 / 10 ^ 17 : ℝ)) ∧
    ((8478 / 10000 : ℝ) < ((1 - 11 / 400 : ℝ) / (1 + 11 / 400 : ℝ)) ^ 3 ∧
      ((1 - 11 / 400 : ℝ) / (1 + 11 / 400 : ℝ)) ^ 3 < (8479 / 10000 : ℝ)) ∧
    ((7000 : ℝ) * (9 / 10) < 6378.137 ∧ (7000 : ℝ) * (3 / 4) < 6378.137) ∧
    (((7000000 / 2500 : ℝ) ^ 2) = 7840000) := by
  sorry

/-- Algebraic `SO(3)` Rodrigues axis (`R_x(+90°) R_z(-90°)` factorization, 3-cycle, universal
    `+2π/3` Rodrigues formula), central-force cross-product cancellation, and the static
    3-mass coplanarity lemma (upgraded to full Newton-EOM Noether conservation and global
    Grönwall plane-lock in `dynamical_noether_and_plane_lock`). -/
theorem so3_rodrigues_axis_and_noether_plane_lock :
    (!![(1 : ℝ), 0, 0; 0, 0, -1; 0, 1, 0] * !![0, 1, 0; -1, 0, 0; 0, 0, 1] = rTotMat) ∧
    (rTotMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (Matrix.trace rTotMat = 0) ∧
    (rTotMat ^ 3 = 1) ∧
    (rTotMat.mulVec ![1, 0, 0] = ![0, 0, -1] ∧
     rTotMat.mulVec ![0, 0, -1] = ![0, 1, 0] ∧
     rTotMat.mulVec ![0, 1, 0] = ![1, 0, 0]) ∧
    (rTotMat.mulVec ![1, 1, -1] = ![1, 1, -1]) ∧
    (rTotMat.mulVec ![-1, 1, -1] ≠ ![-1, 1, -1]) ∧
    (rTotMat.mulVec ![1, 1, 1] ≠ ![1, 1, 1]) ∧
    (∀ v : Fin 3 → ℝ,
      rTotMat.mulVec v =
        (-(1 / 2 : ℝ)) • v + (1 / 2 : ℝ) • crossProduct ![1, 1, -1] v +
          (1 / 2 : ℝ) • (dotProduct ![1, 1, -1] v) • ![1, 1, -1]) ∧
    (∀ (R ρ : Fin 3 → ℝ) (lam : ℝ),
      crossProduct ρ (lam • (R + ρ)) + crossProduct R (lam • (R + ρ)) = 0) ∧
    (∀ (x y z : Fin 3 → ℝ),
      z 0 + z 1 + z 2 = 0 →
      x 0 * z 0 + x 1 * z 1 + x 2 * z 2 = 0 →
      y 0 * z 0 + y 1 * z 1 + y 2 * z 2 = 0 →
      (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) ≠ 0 →
      z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) := by
  sorry

/-- Dynamical Section 5 Noether Conservation & Plane-Lock Theorem:
    proves König decomposition `J = L_orb + S_int`, Newton-EOM angular-momentum conservation
    `dJ/dt = 0` and `J(t) = J(0)` under any central spherical field plus Newton-3rd-law
    collinear pairwise internal forces (`c_ab = c_ba`), zero-spin orbital plane-lock
    (`R(t) · J(0) = 0 ∧ V(t) · J(0) = 0`), and global 3-mass zero-momentum plane-lock
    (`r_a(t)_2 = 0 ∧ v_a(t)_2 = 0 ∧ acc_a(t)_2 = 0` for ALL `t ∈ ℝ`) via Grönwall
    out-of-plane energy uniqueness. -/
theorem dynamical_noether_and_plane_lock :
    (∀ (m : ℝ) (r v : Fin 3 → Fin 3 → ℝ),
      let M := 3 * m
      let R : Fin 3 → ℝ := (1 / 3 : ℝ) • (r 0 + r 1 + r 2)
      let V : Fin 3 → ℝ := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
      ∑ a : Fin 3, m • crossProduct (r a) (v a) =
        M • crossProduct R V + ∑ a : Fin 3, m • crossProduct (r a - R) (v a - V)) ∧
    (∀ (m : ℝ) (r v acc : Fin 3 → ℝ → Fin 3 → ℝ)
      (lam : Fin 3 → ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ → ℝ),
      0 < m →
      (∀ a b t, c a b t = c b a t) →
      (∀ a t i, HasDerivAt (fun u => r a u i) (v a t i) t) →
      (∀ a t i, HasDerivAt (fun u => v a u i) (acc a t i) t) →
      (∀ a t, m • acc a t = lam a t • r a t + ∑ b : Fin 3, c a b t • (r a t - r b t)) →
      let J : ℝ → Fin 3 → ℝ := fun t => ∑ a : Fin 3, m • crossProduct (r a t) (v a t)
      let R : ℝ → Fin 3 → ℝ := fun t => (1 / 3 : ℝ) • (r 0 t + r 1 t + r 2 t)
      let V : ℝ → Fin 3 → ℝ := fun t => (1 / 3 : ℝ) • (v 0 t + v 1 t + v 2 t)
      let Lorb : ℝ → Fin 3 → ℝ := fun t => (3 * m) • crossProduct (R t) (V t)
      let Sint : ℝ → Fin 3 → ℝ := fun t => ∑ a : Fin 3, m • crossProduct (r a t - R t) (v a t - V t)
      (∀ t i, HasDerivAt (fun u => J u i) 0 t) ∧
      (∀ t : ℝ, J t = J 0) ∧
      (∀ t : ℝ, Sint t = 0 →
        Lorb t = J 0 ∧ dotProduct (R t) (J 0) = 0 ∧ dotProduct (V t) (J 0) = 0) ∧
      (J 0 = 0 →
        r 0 0 + r 1 0 + r 2 0 = 0 →
        v 0 0 + v 1 0 + v 2 0 = 0 →
        (r 0 0 2 = 0 ∧ r 1 0 2 = 0 ∧ r 2 0 2 = 0) →
        (r 0 0 0 - r 2 0 0) * (r 1 0 1 - r 2 0 1) - (r 1 0 0 - r 2 0 0) * (r 0 0 1 - r 2 0 1) ≠ 0 →
        (v 0 0 2 = 0 ∧ v 1 0 2 = 0 ∧ v 2 0 2 = 0) ∧
        ((∃ B : ℝ, 0 ≤ B ∧ (∀ a t, |lam a t| ≤ B) ∧ (∀ a b t, |c a b t| ≤ B)) →
          ∀ t : ℝ, ∀ a : Fin 3, r a t 2 = 0 ∧ v a t 2 = 0 ∧ acc a t 2 = 0))) := by
  sorry

/-! ### Pillar 5: Theorem G4 Universal Dimensional Cancellation & All-Orbit Cubic Minimum -/

theorem theorem_g4_universal_dimensional_cancellation
    (I0 μ r_p k f e q : ℝ)
    (hI0 : 0 < I0) (hμ : 0 < μ) (hrp : 0 < r_p) (hk : 0 < k) (hf : 0 < f)
    (he0 : 0 < e) (he1 : e < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let Ω_max := Real.sqrt (μ * p) / r_p ^ 2
    let ω_spin := k * Ω_max
    let P_circ := (q / (Real.pi * (Real.sqrt (1 - q ^ 2)) ^ 3)) * I0 * ω_spin ^ 3
    let P_heat := f * P_circ
    let P_orb := q * (3 * μ * I0 * (3 * e + e ^ 3) / (p ^ 3 * T_orb))
    P_heat / P_orb = (2 * k ^ 3 * f / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3 := by
  sorry

theorem theorem_g4_exact_floor_and_mechanical_bypass :
    ((88 / 100 : ℝ)⁻¹ - 80 / 100 = 37 / 110) ∧
    ((37 / 110 : ℝ) / (15 / 1000 : ℝ) = 740 / 33) ∧
    ((2242 / 100 : ℝ) < 740 / 33 ∧ (740 / 33 : ℝ) < 2243 / 100) ∧
    ((2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 (1 / 4) = 37000 * Real.sqrt 15 / 14553) ∧
    ((98467 / 10000 : ℝ) < 37000 * Real.sqrt 15 / 14553 ∧
      37000 * Real.sqrt 15 / 14553 < 98468 / 10000) ∧
    ((37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 3 =
      296000 * Real.sqrt 5 / 43659) ∧
    ((151601 / 10000 : ℝ) < 296000 * Real.sqrt 5 / 43659 ∧
      296000 * Real.sqrt 5 / 43659 < 151602 / 10000) ∧
    ((4558 / 100 : ℝ) < (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) ^ 3 ∧
      (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) ^ 3 < (4559 / 100 : ℝ)) ∧
    ((11889 / 100 : ℝ) < (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (9 / 10 : ℝ) ^ 2)) ^ 3 ∧
      (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (9 / 10 : ℝ) ^ 2)) ^ 3 < (11890 / 100 : ℝ)) ∧
    (∀ (m ω I0 : ℝ) (r : Fin 3 → ℝ),
      m * (∑ a : Fin 3, (r a) ^ 2) = I0 →
      ∑ a : Fin 3, (1 / 2 : ℝ) * m * ω ^ 2 * (r a) ^ 2 = (1 / 2 : ℝ) * I0 * ω ^ 2) := by
  sorry

theorem theorem_g4_universal_all_orbit_minimum :
    (∀ e : ℝ, HasDerivAt qG4 (6 * (e - 1 / 2) ^ 2 + 9 / 2) e) ∧
    (StrictMono qG4) ∧
    (∃! e_min : ℝ,
      e_min ∈ Set.Ioo (0 : ℝ) 1 ∧
      qG4 e_min = 0 ∧
      (1810828736 / 10 ^ 10 : ℝ) ≤ e_min ∧
      e_min ≤ (1810828737 / 10 ^ 10 : ℝ) ∧
      (∀ e ∈ Set.Ioo (0 : ℝ) 1, hG4 e_min ≤ hG4 e)) ∧
    (∀ e ∈ Set.Ioo (0 : ℝ) 1, ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      (93215 / 10000 : ℝ) < (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3) := by
  sorry

/-! ### Pillar 6: End-to-End Dynamical Orbital-Work Bridge & Power-Model Derivation (`NEG-E21`) -/

theorem orbital_work_energy_and_angmom_rates
    (μ T : ℝ) (R V a_pert : ℝ → Fin 3 → ℝ)
    (hR_pos : ∀ t ∈ Set.uIcc (0 : ℝ) T, 0 < normSq3 (R t))
    (hR_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3, HasDerivAt (fun s => R s i) (V t i) t)
    (hV_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3,
      HasDerivAt (fun s => V s i)
        (-μ * R t i / (Real.sqrt (normSq3 (R t))) ^ 3 + a_pert t i) t)
    (hP_int : IntervalIntegrable (fun t => dot3 (a_pert t) (V t)) MeasureTheory.volume 0 T)
    (hτ_int : IntervalIntegrable
      (fun t => R t 0 * a_pert t 1 - R t 1 * a_pert t 0) MeasureTheory.volume 0 T) :
    let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * normSq3 (V t) - μ / Real.sqrt (normSq3 (R t))
    let hz : ℝ → ℝ := fun t => R t 0 * V t 1 - R t 1 * V t 0
    (∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt E (dot3 (a_pert t) (V t)) t) ∧
    (E T - E 0 = ∫ t in (0 : ℝ)..T, dot3 (a_pert t) (V t)) ∧
    (∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt hz (R t 0 * a_pert t 1 - R t 1 * a_pert t 0) t) ∧
    (hz T - hz 0 = ∫ t in (0 : ℝ)..T, (R t 0 * a_pert t 1 - R t 1 * a_pert t 0)) := by
  sorry

theorem maccullagh_planar_components_and_stroke_orbital_change
    (μ M I0 r_p e q0 : ℝ)
    (hμ : 0 < μ) (hM : 0 < M) (hI0 : 0 < I0)
    (hrp : 0 < r_p) (he0 : 0 < e) (he1 : e < 1) (hq0 : 0 < q0) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let r_a := a * (1 + e)
    let h := Real.sqrt (μ * p)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let W_rate : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun qf ψf ν =>
      (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * qf ν * Real.cos (2 * ψf ν)) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν) +
          2 * qf ν * Real.sin (2 * ψf ν) * (1 + e * Real.cos ν) ^ 3)
    (∀ (r ν θ q : ℝ) (ρ : Fin 3 → Fin 3 → ℝ),
      0 < r →
      (∀ k : Fin 3, ρ k 2 = 0) →
      (let m := M / 3
       (∑ k : Fin 3, m * (ρ k 0) ^ 2) + (∑ k : Fin 3, m * (ρ k 1) ^ 2) = I0 ∧
       (∑ k : Fin 3, m * (ρ k 0) ^ 2) - (∑ k : Fin 3, m * (ρ k 1) ^ 2) = I0 * q * Real.cos (2 * θ) ∧
       2 * (∑ k : Fin 3, m * ρ k 0 * ρ k 1) = I0 * q * Real.sin (2 * θ)) →
      let R : Fin 3 → ℝ := ![r * Real.cos ν, r * Real.sin ν, 0]
      let rhat : Fin 3 → ℝ := ![Real.cos ν, Real.sin ν, 0]
      let νhat : Fin 3 → ℝ := ![-Real.sin ν, Real.cos ν, 0]
      let rMag := Real.sqrt (normSq3 R)
      let m := M / 3
      let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ k0 : Fin 3, m * ρ k0 j * ρ k0 k
      let trQ : ℝ := ∑ j : Fin 3, Q j j
      let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
      let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
      let mac : Fin 3 → ℝ := fun i =>
        (3 * μ) / (2 * M * rMag ^ 5) *
          ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i)
      dot3 mac rhat = -(3 * μ * I0) / (4 * M * r ^ 4) * (1 + 3 * q * Real.cos (2 * (θ - ν))) ∧
      dot3 mac νhat = (3 * μ * I0) / (2 * M * r ^ 4) * (q * Real.sin (2 * (θ - ν))) ∧
      mac 2 = 0) ∧
    ((∫ ν in (0 : ℝ)..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => 0) ν) = 0 ∧
     (∫ ν in (0 : ℝ)..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) = 0) ∧
    (let ΔE_smooth := ∫ ν in (0 : ℝ)..(2 * Real.pi),
        W_rate (fun ν => -q0 * Real.sin ν) (fun _ => 0) ν
     ΔE_smooth = 9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3) ∧
     0 < ΔE_smooth ∧
     0 < (2 * a ^ 2 / μ) * ΔE_smooth) ∧
    (let ΔE_sw :=
        (∫ ν in (0 : ℝ)..Real.pi, W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) +
        (∫ ν in Real.pi..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => 0) ν)
     ΔE_sw = 3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3) ∧
     0 < ΔE_sw ∧
     M * ΔE_sw = (3 * μ / 2) * q0 * I0 * (r_p ^ 3)⁻¹ * (1 - ((1 - e) / (1 + e)) ^ 3) ∧
     M * ΔE_sw = (3 * μ / 2) * q0 * I0 * ((r_p ^ 3)⁻¹ - (r_a ^ 3)⁻¹) ∧
     M * ΔE_sw / T_orb = q0 * (3 * μ * I0 * (3 * e + e ^ 3) / (p ^ 3 * T_orb)) ∧
     ΔE_sw / (T_orb * Real.sqrt (μ / a)) =
       (3 * μ * q0 * I0) / (2 * Real.pi * M * r_p ^ 4) * ((3 * e + e ^ 3) * (1 - e) / (1 + e) ^ 3)) ∧
    (let ΔE_tan := ∫ ν in (0 : ℝ)..(2 * Real.pi),
        W_rate (fun _ => q0) (fun _ => Real.pi / 4) ν
     let Δh_tan := ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (3 * μ * q0 * I0) / (2 * M * h * p) * (1 + e * Real.cos ν)
     ΔE_tan = 3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3) ∧
     0 < ΔE_tan ∧
     Δh_tan = 3 * Real.pi * μ * q0 * I0 / (M * h * p) ∧
     0 < Δh_tan) := by
  sorry

theorem dynamical_power_ratio_from_work_integrals
    (M I0 μ r_p k f e q : ℝ)
    (hM : 0 < M) (hI0 : 0 < I0) (hμ : 0 < μ) (hrp : 0 < r_p)
    (hk : 0 < k) (hf : 0 < f) (he0 : 0 < e) (he1 : e < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    let m := M / 3
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let Ω_max := Real.sqrt (μ * p) / r_p ^ 2
    let ω_spin := k * Ω_max
    let ω_eff := ω_spin / Real.sqrt (1 - q ^ 2)
    let T_w := 2 * Real.pi / (2 * ω_eff)
    let rSq : Fin 3 → ℝ → ℝ := fun j φ =>
      (I0 / (3 * m)) * (1 + q * Real.cos (φ + (j : ℝ) * (2 * Real.pi / 3)))
    let W_arm : ℝ :=
      ∫ φ in Real.pi..(2 * Real.pi), ((1 / 2 : ℝ) * m * ω_eff ^ 2) * (-(I0 / (3 * m)) * q * Real.sin φ)
    let P_circ_dyn : ℝ := (3 * W_arm) / T_w
    let W_rate : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun qf ψf ν =>
      (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * qf ν * Real.cos (2 * ψf ν)) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν) +
          2 * qf ν * Real.sin (2 * ψf ν) * (1 + e * Real.cos ν) ^ 3)
    let P_orb_dyn : ℝ :=
      M * ((∫ ν in (0 : ℝ)..Real.pi, W_rate (fun _ => q) (fun _ => Real.pi / 2) ν) +
           (∫ ν in Real.pi..(2 * Real.pi), W_rate (fun _ => q) (fun _ => 0) ν)) / T_orb
    (∀ φ : ℝ, ∑ j : Fin 3, (1 / 2 : ℝ) * m * ω_eff ^ 2 * rSq j φ = (1 / 2 : ℝ) * I0 * ω_eff ^ 2) ∧
    (W_arm = (1 / 3 : ℝ) * q * I0 * ω_eff ^ 2) ∧
    (P_circ_dyn = (q / (Real.pi * (Real.sqrt (1 - q ^ 2)) ^ 3)) * I0 * ω_spin ^ 3) ∧
    ((f * P_circ_dyn) / P_orb_dyn = (2 * k ^ 3 * f / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3) ∧
    (k = 2 → f = 37 / 110 → (93215 / 10000 : ℝ) < (f * P_circ_dyn) / P_orb_dyn) := by
  sorry

end MorpheusHS1Challenge

end
