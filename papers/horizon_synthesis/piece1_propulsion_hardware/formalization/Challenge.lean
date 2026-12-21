module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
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

Trusted standalone statement surface for `30` Mathlib4 (`v4.36.0`) theorems backing
Morpheus Horizon Synthesis Piece I (*Shape-Controlled Gravitational Propulsion:
Hopf Holonomy, $J_2$ Symmetry Breaking, and Mechanical-Hub Sizing*, GitHub Release
`v1.7.8`, `hexagon:2612.00613v1`, `10.5281/zenodo.24955001`), including the end-to-end
dynamical orbital-work bridge (`NEG-E21`) and Theorem 4.2's rigorous actual perturbed-orbit
(`NEG-E22`).

## Qualified Statement Scope (`4/7` Completely Proved, `3/7` Partial)
- **Completely proved in Lean (`4/7`):** `Proposition 2.1` (`prop:cancelfree`),
  `Theorem 3.3` (`thm:G1`), **`Theorem 4.2` (`thm:perturbed_orbit_gain`, `NEG-E22`)**,
  and `Corollary 6.2` (`cor:G4_universal`).
- **Partially formalized in Lean (`3/7`, analytic/dynamical core proved in Lean;
  classical literature & numerical tables explicitly separated):**
  - `Proposition 3.1` (`prop:hopf`): unitary chiral Hopf chart, `S²` projection,
    equilateral poles, collinear equator + `120°` collisions, constructive `C¹`
    horizontal lift via `intervalIntegral`, uniqueness, FTC holonomy, `-π/2` latitude
    phase change, sharp `√(2 - √3) L` min-sep, and `WP 030` counterexample proved in
    Lean; Stokes' theorem on `S²` for arbitrary non-latitude loops cited externally.
  - `Proposition 4.1` (`prop:K9`) + Section 5: dynamical orbital-work bridge (`NEG-E21`),
    `K9`/`K8` unique extrema, `SO(3)` `R_tot` Rodrigues formula, and dynamical König /
    Noether / Grönwall plane-lock proved in Lean; WGS84 `m/s/yr` tables & 5-orbit RK4
    runs (`R1`/`R2`) live in Python, Pure Rust, and C++20 `FENV`.
  - `Theorem 6.1` (`thm:G4`): dynamical 3-arm centrifugal-work derivation of `P_circ` &
    `P_heat/P_orb`, exact algebraic floors, and `740/33` bypass proved in Lean; Watt,
    Zylon tether, and Hall thruster mass tables live in Python, Rust, and C++20.

## Trust Boundary (`NEG-W29`, `NEG-W31`, `NEG-W32`, `NEG-E17`, `NEG-E19`–`NEG-E22`)
- **Imports:** Lean core + pinned Mathlib4 (`v4.36.0`) only; zero custom library imports.
- **Canonical Mathlib4 types only** (zero custom `structure` or `inductive` encodings)
  across `7` pillars: (1) Eq. (2.1)/(2.2) tidal & Peano Taylor expansion (`6`),
  (2) chiral Hopf horizontal lift, holonomy & min-sep (`7`), (3) dynamical Theorem G1
  constant-latitude wall & boom-span cap (`4`), (4) `K9`/`K8` & `SO(3)`/Noether/Grönwall
  plane-lock (`5`), (5) Theorem G4 universal cancellation & all-orbit floor (`3`),
  (6) dynamical orbital-work & power-ratio bridge (`3`), and (7) exact 3D gravitational
  Lipschitz/octupole bounds & actual perturbed 3-body Picard–Lindelöf / Grönwall
  trajectory-and-gain theorem (`2`).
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

/-- Euclidean 2-norm `‖v‖₂ = √(v₀² + v₁² + v₂²)` on `Fin 3 → ℝ`. -/
noncomputable def eucNorm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (normSq3 v)

/-- Newtonian point-mass central gravitational acceleration `-μ R / ‖R‖³`. -/
noncomputable def centralGrav (μ : ℝ) (R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => -μ * R i / (eucNorm R) ^ 3

/-- Exact unapproximated 3-body barycentric tidal acceleration `a_body - a_0`. -/
noncomputable def tidalAccel (μ : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    (-(μ / 3) * ∑ a : Fin 3,
      (R i + ρ a i) / (eucNorm (fun j => R j + ρ a j)) ^ 3) - (-μ * R i / (eucNorm R) ^ 3)

/-- Exact 3D MacCullagh quadrupole tidal acceleration (`Eq. 2.2`, `NEG-W32`). -/
noncomputable def maccullaghAccel (μ M : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  let rMag := eucNorm R
  let m := M / 3
  let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ a : Fin 3, m * ρ a j * ρ a k
  let trQ : ℝ := ∑ j : Fin 3, Q j j
  let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
  let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
  fun i => (3 * μ) / (2 * M * rMag ^ 5) * ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i)

/-- Embed `z ∈ ℂ` into `ℝ³` (`z ↦ (Re z, Im z, 0)`). -/
noncomputable def embed3 (z : ℂ) : Fin 3 → ℝ := ![z.re, z.im, 0]

/-- Kepler's time-of-flight equation `t(E) = √(a³ / μ) (E - e sin E)`. -/
noncomputable def keplerTime (a μ e E : ℝ) : ℝ := Real.sqrt (a ^ 3 / μ) * (E - e * Real.sin E)

/-- Exact eccentric anomaly `E₀(t) = (keplerTime a μ e)⁻¹(t)`. -/
noncomputable def keplerE (a μ e : ℝ) : ℝ → ℝ := Function.invFun (keplerTime a μ e)

/-- Exact smooth true anomaly `ν(E) = ∫₀ᴱ √(1 - e²) / (1 - e cos u) du`. -/
noncomputable def keplerNu (e E : ℝ) : ℝ := ∫ u in (0 : ℝ)..E, Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos u)

/-- Exact reference Keplerian ellipse position `R₀(E)` in `z = 0`. -/
noncomputable def keplerR (a e E : ℝ) : Fin 3 → ℝ :=
  ![a * (Real.cos E - e), a * Real.sqrt (1 - e ^ 2) * Real.sin E, 0]

/-- Exact reference Keplerian ellipse velocity `V₀(E) = dR₀/dt`. -/
noncomputable def keplerV (a μ e E : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sqrt (μ / a) * Real.sin E) / (1 - e * Real.cos E),
    (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos E) / (1 - e * Real.cos E), 0]

/-- Smooth zero-torque meridian pumping Hopf stroke in `ℝ³` (`q = -q₀ sin ν₀, θ = ν₀`). -/
noncomputable def hopfStrokeSmooth (a μ e q0 L : ℝ) : Fin 3 → ℝ → Fin 3 → ℝ :=
  let ν : ℝ → ℝ := fun t => keplerNu e (keplerE a μ e t)
  let ν' : ℝ → ℝ := fun t =>
    Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) / (1 - e * Real.cos (keplerE a μ e t)) ^ 2
  let β : ℝ → ℝ := fun t => Real.arcsin (-q0 * Real.sin (ν t))
  let χ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, -(2 * ν' s) / Real.cos (β s)
  fun k t => embed3 (g4nChart L (ν t) (β t) (χ t) k)

/-- Smooth constant-latitude tangential-torque Hopf stroke in `ℝ³` (`q = q₀, θ = ν₀ + π/4`). -/
noncomputable def hopfStrokeTan (a μ e q0 L : ℝ) : Fin 3 → ℝ → Fin 3 → ℝ :=
  let ν : ℝ → ℝ := fun t => keplerNu e (keplerE a μ e t)
  let β0 : ℝ := Real.arcsin q0
  let χ : ℝ → ℝ := fun t => -(2 / Real.sqrt (1 - q0 ^ 2)) * ν t
  fun k t => embed3 (g4nChart L (ν t + Real.pi / 4) β0 (χ t) k)

/-- Exact unapproximated 3-body Newtonian solution realizing barycentric stroke `ρ` with `F_ab = -F_ba`. -/
def IsActual3BodySolution (μ M T : ℝ) (ρ : Fin 3 → ℝ → Fin 3 → ℝ) (R0 V0 : ℝ → Fin 3 → ℝ)
    (r v acc : Fin 3 → ℝ → Fin 3 → ℝ) (F_int : Fin 3 → Fin 3 → ℝ → Fin 3 → ℝ) : Prop :=
  let R : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ a : Fin 3, r a t i
  let V : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ a : Fin 3, v a t i
  (∀ a b t i, F_int a b t i = -F_int b a t i) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T → r a t i - R t i = ρ a t i) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt (fun s => r a s i) (v a t i) t) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt (fun s => v a s i) (acc a t i) t) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T →
    (M / 3) * acc a t i = -(μ * (M / 3)) * r a t i / (eucNorm (r a t)) ^ 3 + ∑ b : Fin 3, F_int a b t i) ∧
  (∀ i, R 0 i = R0 0 i) ∧
  (∀ i, V 0 i = V0 0 i)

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

/-! ### Pillar 7: Perturbed 3-Body Trajectory Error Bound & Guaranteed Actual-Orbit Gain (Theorem 4.2, `NEG-E22`) -/

theorem exact_tidal_and_octupole_remainder_bounds
    (μ M r_min ρ_max : ℝ) (hμ : 0 < μ) (hM : 0 < M) (hrmin : 0 < r_min) (hρ_nn : 0 ≤ ρ_max) :
    (∀ R1 R2 : Fin 3 → ℝ, r_min ≤ eucNorm R1 → r_min ≤ eucNorm R2 →
      eucNorm (fun i => centralGrav μ R1 i - centralGrav μ R2 i) ≤
        (4 * μ / r_min ^ 3) * eucNorm (fun i => R1 i - R2 i)) ∧
    (∀ (R1 R2 : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ),
      r_min ≤ eucNorm R1 → r_min ≤ eucNorm R2 → (∀ a : Fin 3, eucNorm (ρ a) ≤ ρ_max) →
      eucNorm (maccullaghAccel μ M R1 ρ) ≤ 12 * μ * ρ_max ^ 2 / r_min ^ 4 ∧
      eucNorm (fun i => maccullaghAccel μ M R1 ρ i - maccullaghAccel μ M R2 ρ i) ≤
        (102 * μ * ρ_max ^ 2 / r_min ^ 5) * eucNorm (fun i => R1 i - R2 i)) ∧
    (∀ (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ),
      0 < eucNorm R →
      (∀ i : Fin 3, ∑ a : Fin 3, ρ a i = 0) →
      (∀ a : Fin 3, eucNorm (ρ a) ≤ ρ_max) →
      ρ_max ≤ eucNorm R / 4 →
      (∀ a : Fin 3, 0 < normSq3 (fun i => R i + ρ a i)) ∧
      eucNorm (tidalAccel μ R ρ) ≤ 300 * μ * ρ_max ^ 2 / (eucNorm R) ^ 4 ∧
      eucNorm (fun i => tidalAccel μ R ρ i - maccullaghAccel μ M R ρ i) ≤
        3500 * μ * ρ_max ^ 3 / (eucNorm R) ^ 5) := by
  sorry

theorem actual_perturbed_orbit_trajectory_and_gain_bound
    (μ M r_p e q0 : ℝ)
    (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hq0 : 0 < q0) (hq1 : q0 < 1) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let h_ang := Real.sqrt (μ * p)
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (keplerE a μ e t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (keplerE a μ e t)
    let E_gron := Real.exp (12 * Real.pi / Real.sqrt ((1 - e) ^ 3))
    let C_E := (45000 + 1302000 * E_gron) * (2 * Real.pi / Real.sqrt ((1 - e) ^ 3))
    let C_h := C_E / (1 - e)
    let κ_sm := 3 * Real.pi * q0 * e * (4 + e ^ 2) / (16 * (1 + e) ^ 3)
    let κ_tan_E := Real.pi * q0 * (2 + 3 * e ^ 2) / (2 * (1 + e) ^ 3)
    let κ_tan_h := Real.pi * q0 / ((1 + e) * Real.sqrt (1 + e))
    let L_sm := (r_p / Real.sqrt 2) *
      min (min (1 / 8) (1 / (80 * Real.sqrt E_gron)))
          (min (κ_sm / (2 * C_E)) (Real.sqrt ((1 - e) / (6 * κ_sm))))
    let L_tan := (r_p / Real.sqrt 2) *
      min (min (1 / 8) (1 / (80 * Real.sqrt E_gron)))
          (min (min (κ_tan_E / (2 * C_E)) (κ_tan_h / (2 * C_h)))
               (Real.sqrt ((1 - e) / (6 * κ_tan_E))))
    (0 < a ∧ 0 < T_orb ∧
     (∀ t i, HasDerivAt (fun s => R0 s i) (V0 t i) t) ∧
     (∀ t i, HasDerivAt (fun s => V0 s i) (centralGrav μ (R0 t) i) t) ∧
     (∀ t, r_p ≤ eucNorm (R0 t) ∧ eucNorm (R0 t) ≤ r_p * (1 + e) / (1 - e)) ∧
     (1 / 2 : ℝ) * normSq3 (V0 0) - μ / eucNorm (R0 0) = -μ / (2 * a)) ∧
    (0 < L_sm ∧ ∀ L : ℝ, 0 < L → L ≤ L_sm →
      let ρ := hopfStrokeSmooth a μ e q0 L
      let I0 := (2 / 3 : ℝ) * M * L ^ 2
      let δ_p := Real.sqrt 2 * L / r_p
      let ΔE_sm := 9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3)
      (∃ ρ' : Fin 3 → ℝ → Fin 3 → ℝ,
        (∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t) ∧
        (∀ t i, ∑ k : Fin 3, ρ k t i = 0) ∧
        (∀ t, (M / 3) * ∑ k : Fin 3, normSq3 (ρ k t) = I0) ∧
        (∀ t, ∑ k : Fin 3, (M / 3) * (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) = 0) ∧
        (∀ t, ∀ k j : Fin 3, k ≠ j → 2 * L ^ 2 * (1 - q0) ≤ normSq3 (fun i => ρ k t i - ρ j t i))) ∧
      (∃ r v acc F_int, IsActual3BodySolution μ M T_orb ρ R0 V0 r v acc F_int) ∧
      (∀ r v acc F_int, IsActual3BodySolution μ M T_orb ρ R0 V0 r v acc F_int →
        let R : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ k : Fin 3, r k t i
        let V : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ k : Fin 3, v k t i
        let E_act : ℝ → ℝ := fun t => (1 / 2 : ℝ) * normSq3 (V t) - μ / eucNorm (R t)
        let hz_act : ℝ → ℝ := fun t => R t 0 * V t 1 - R t 1 * V t 0
        (∀ t ∈ Set.Icc (0 : ℝ) T_orb,
          eucNorm (fun i => R t i - R0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * r_p ∧
          eucNorm (fun i => V t i - V0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) ∧
          0 < normSq3 (R t) ∧
          ∀ k : Fin 3, 0 < normSq3 (r k t)) ∧
        |(E_act T_orb - E_act 0) - ΔE_sm| ≤ C_E * δ_p ^ 3 * (μ / r_p) ∧
        |hz_act T_orb - hz_act 0| ≤ C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) ∧
        (1 / 2 : ℝ) * ΔE_sm ≤ E_act T_orb - E_act 0 ∧
        0 < ΔE_sm ∧
        E_act T_orb < 0 ∧
        a < -μ / (2 * E_act T_orb))) ∧
    (0 < L_tan ∧ ∀ L : ℝ, 0 < L → L ≤ L_tan →
      let ρ := hopfStrokeTan a μ e q0 L
      let I0 := (2 / 3 : ℝ) * M * L ^ 2
      let δ_p := Real.sqrt 2 * L / r_p
      let ΔE_tan := 3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3)
      let Δh_tan := 3 * Real.pi * μ * q0 * I0 / (M * h_ang * p)
      (∃ ρ' : Fin 3 → ℝ → Fin 3 → ℝ,
        (∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t) ∧
        (∀ t i, ∑ k : Fin 3, ρ k t i = 0) ∧
        (∀ t, (M / 3) * ∑ k : Fin 3, normSq3 (ρ k t) = I0) ∧
        (∀ t, ∑ k : Fin 3, (M / 3) * (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) = 0) ∧
        (∀ t, ∀ k j : Fin 3, k ≠ j → 2 * L ^ 2 * (1 - q0) ≤ normSq3 (fun i => ρ k t i - ρ j t i))) ∧
      (∃ r v acc F_int, IsActual3BodySolution μ M T_orb ρ R0 V0 r v acc F_int) ∧
      (∀ r v acc F_int, IsActual3BodySolution μ M T_orb ρ R0 V0 r v acc F_int →
        let R : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ k : Fin 3, r k t i
        let V : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ k : Fin 3, v k t i
        let E_act : ℝ → ℝ := fun t => (1 / 2 : ℝ) * normSq3 (V t) - μ / eucNorm (R t)
        let hz_act : ℝ → ℝ := fun t => R t 0 * V t 1 - R t 1 * V t 0
        (∀ t ∈ Set.Icc (0 : ℝ) T_orb,
          eucNorm (fun i => R t i - R0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * r_p ∧
          eucNorm (fun i => V t i - V0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) ∧
          0 < normSq3 (R t) ∧
          ∀ k : Fin 3, 0 < normSq3 (r k t)) ∧
        |(E_act T_orb - E_act 0) - ΔE_tan| ≤ C_E * δ_p ^ 3 * (μ / r_p) ∧
        |(hz_act T_orb - hz_act 0) - Δh_tan| ≤ C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) ∧
        (1 / 2 : ℝ) * ΔE_tan ≤ E_act T_orb - E_act 0 ∧
        0 < ΔE_tan ∧
        (1 / 2 : ℝ) * Δh_tan ≤ hz_act T_orb - hz_act 0 ∧
        0 < Δh_tan ∧
        E_act T_orb < 0 ∧
        a < -μ / (2 * E_act T_orb))) := by
  sorry

end MorpheusHS1Challenge

end
