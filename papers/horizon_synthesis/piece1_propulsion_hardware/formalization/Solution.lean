module

public import MorpheusHS1

/-!
# Palomar Proved Solution — Horizon Synthesis Piece I (`HS-I`)

Discharges all `23/23` theorems advertised in `Challenge.lean` by delegating to
`MorpheusHS1.TidalCancellation`, `MorpheusHS1.HopfHolonomy`,
`MorpheusHS1.KineticWallG1`, `MorpheusHS1.SafePerigeeK9AndSO3`, and
`MorpheusHS1.MechanicalHubG4`, using only `[propext, Quot.sound, Classical.choice]`
with zero `sorry`, zero `sorryAx`, and zero `Lean.ofReduceBool`.

License: MIT.
-/

@[expose] public section

namespace MorpheusHS1Challenge

open scoped BigOperators Matrix

/-! ### Standalone Canonical Definitions (Byte-Identical to `Challenge.lean`) -/

noncomputable def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

noncomputable def jacobiToRho (z1 z2 : ℂ) : Fin 3 → ℂ
  | ⟨0, _⟩ => z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)
  | ⟨1, _⟩ => -z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)
  | ⟨2, _⟩ => -(2 : ℂ) * z2 / (Real.sqrt 6 : ℂ)

noncomputable def rhoToJacobi (ρ : Fin 3 → ℂ) : ℂ × ℂ :=
  ((ρ 0 - ρ 1) / (Real.sqrt 2 : ℂ), (ρ 0 + ρ 1 - 2 * ρ 2) / (Real.sqrt 6 : ℂ))

noncomputable def jacobiToChiral (z1 z2 : ℂ) : ℂ × ℂ :=
  ((z1 + Complex.I * z2) / (Real.sqrt 2 : ℂ), (z1 - Complex.I * z2) / (Real.sqrt 2 : ℂ))

noncomputable def chiralToJacobi (wp wm : ℂ) : ℂ × ℂ :=
  ((wp + wm) / (Real.sqrt 2 : ℂ), -Complex.I * (wp - wm) / (Real.sqrt 2 : ℂ))

noncomputable def g4nChart (L θ β χ : ℝ) : Fin 3 → ℂ :=
  let wp : ℂ := ((Real.sqrt 2 * L * Real.cos (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))
  let wm : ℂ := ((Real.sqrt 2 * L * Real.sin (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))
  let z := chiralToJacobi wp wm
  jacobiToRho z.1 z.2

noncomputable def wp030Chart (L θ Θ Φ : ℝ) : Fin 3 → ℂ :=
  let z1 : ℂ := ((Real.sqrt 2 * L * Real.cos (Θ / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ + Φ / 2 : ℝ) : ℂ))
  let z2 : ℂ := ((Real.sqrt 2 * L * Real.sin (Θ / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - Φ / 2 : ℝ) : ℂ))
  jacobiToRho z1 z2

noncomputable def hopfProj (L : ℝ) (wp wm : ℂ) : Fin 3 → ℝ :=
  ![ (2 * (wp * starRingEnd ℂ wm).re) / (2 * L ^ 2),
     (2 * (wp * starRingEnd ℂ wm).im) / (2 * L ^ 2),
     (Complex.normSq wp - Complex.normSq wm) / (2 * L ^ 2) ]

noncomputable def gK9 (e : ℝ) : ℝ :=
  (3 * e + e ^ 3) * (1 - e) / (1 + e) ^ 3

noncomputable def pK9 (e : ℝ) : ℝ :=
  3 - 12 * e + 6 * e ^ 2 - 4 * e ^ 3 - e ^ 4

def rTotMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 0, 1,  0;
      0, 0, -1;
     -1, 0,  0 ]

noncomputable def hG4 (e : ℝ) : ℝ :=
  (Real.sqrt (1 + e)) ^ 9 / ((3 * e + e ^ 3) * (Real.sqrt (1 - e)) ^ 3)

noncomputable def qG4 (e : ℝ) : ℝ :=
  2 * e ^ 3 - 3 * e ^ 2 + 6 * e - 1

/-! ### Pillar 1: Exact 3D Cancellation-Free Tidal Acceleration, 3D MacCullagh & Quadrupole Duality -/

theorem alpha_cube_sub_one_cancellation (s : ℝ) (hs : 0 < 1 + s) :
    let α := (Real.sqrt (1 + s))⁻¹
    (α - 1 = -s / ((1 + s) * (1 + α))) ∧
    (α ^ 3 - 1 = -(s * (1 + α + α ^ 2)) / ((1 + s) * (1 + α))) :=
  MorpheusHS1.TidalCancellation.alpha_cube_sub_one_cancellation s hs

theorem normSq3_add_factor (R ρ : Fin 3 → ℝ) (hR : 0 < normSq3 R) :
    let s := (2 * dot3 R ρ + normSq3 ρ) / normSq3 R
    normSq3 (fun i => R i + ρ i) = normSq3 R * (1 + s) :=
  MorpheusHS1.TidalCancellation.normSq3_add_factor R ρ hR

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
          ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i) :=
  MorpheusHS1.TidalCancellation.tidal_acceleration_exact_cancellation_free μ R ρ hR hs

theorem radial_dumbbell_cancellation_free_and_correspondence (ε : ℝ) (hε : |ε| < 1) :
    let exact := 2 * ε ^ 2 * (3 - ε ^ 2) / (1 - ε ^ 2) ^ 2
    (((1 + ε) ^ 2)⁻¹ + ((1 - ε) ^ 2)⁻¹ - 2 = exact) ∧
    (exact - 6 * ε ^ 2 = 2 * ε ^ 4 * (5 - 3 * ε ^ 2) / (1 - ε ^ 2) ^ 2) ∧
    (0 ≤ exact - 6 * ε ^ 2) ∧
    (|ε| ≤ 1 / 2 → exact - 6 * ε ^ 2 ≤ 16 * ε ^ 4) :=
  MorpheusHS1.TidalCancellation.radial_dumbbell_cancellation_free_and_correspondence ε hε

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
      -∑ a : Fin 3, (m : ℂ) * (ρ a) ^ 2) :=
  MorpheusHS1.TidalCancellation.planar_quadrupole_inertia_duality m ρ

theorem maccullagh_quadrupole_second_order_expansion
    (μ M : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ)
    (hM : M ≠ 0) (hR : 0 < normSq3 R) (hcom : ∀ i : Fin 3, ∑ a : Fin 3, ρ a i = 0) :
    let rMag := Real.sqrt (normSq3 R)
    let m := M / 3
    let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ a : Fin 3, m * ρ a j * ρ a k
    let trQ : ℝ := ∑ j : Fin 3, Q j j
    let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
    let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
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
      da i 0 = 0 ∧
      HasDerivAt (da i) (da' i 0) 0 ∧
      da' i 0 = 0 ∧
      HasDerivAt (da' i)
        (2 * ((3 * μ) / (2 * M * rMag ^ 5) *
          ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i))) 0 :=
  MorpheusHS1.TidalCancellation.maccullagh_quadrupole_second_order_expansion μ M R ρ hM hR hcom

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
    (rhoToJacobi ρ = z) :=
  MorpheusHS1.HopfHolonomy.chiral_hopf_unitary_and_sphere wp wm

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
      g4nChart L θ (Real.pi / 2) (-(Real.pi / 3)) 2 = g4nChart L θ (Real.pi / 2) (-(Real.pi / 3)) 0) :=
  MorpheusHS1.HopfHolonomy.hopf_poles_equilateral_and_equator_collinear wp wm

theorem angular_momentum_chiral_invariant (wp wm wp' wm' : ℂ) :
    let z := chiralToJacobi wp wm
    let z' := chiralToJacobi wp' wm'
    (starRingEnd ℂ z.1 * z'.1 + starRingEnd ℂ z.2 * z'.2).im =
    (starRingEnd ℂ wp * wp' + starRingEnd ℂ wm * wm').im :=
  MorpheusHS1.HopfHolonomy.angular_momentum_chiral_invariant wp wm wp' wm'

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
    (∀ (θ φ : ℝ),
      let wp : ℂ := ((Real.sqrt 2 * L * Real.cos (ϑ0 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      let wm : ℂ := ((Real.sqrt 2 * L * Real.sin (ϑ0 / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((θ + φ : ℝ) : ℂ))
      jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2 =
        g4nChart L (θ + φ / 2) ϑ0 (-φ)) ∧
    (∫ _φ in (0 : ℝ)..(2 * Real.pi), -(1 - Real.cos ϑ0) / 2 = -Real.pi * (1 - Real.cos ϑ0)) ∧
    (-Real.pi * (1 - Real.cos (Real.pi / 3)) = -(Real.pi / 2)) :=
  MorpheusHS1.HopfHolonomy.hopf_horizontal_lift_and_holonomy L ϑ0

theorem g4nChart_pairwise_sq_separations (L θ β χ : ℝ) :
    let ρ := g4nChart L θ β χ
    (Complex.normSq (ρ 0 - ρ 1) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos χ)) ∧
    (Complex.normSq (ρ 1 - ρ 2) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos (χ + 2 * Real.pi / 3))) ∧
    (Complex.normSq (ρ 2 - ρ 0) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos (χ - 2 * Real.pi / 3))) :=
  MorpheusHS1.HopfHolonomy.g4nChart_pairwise_sq_separations L θ β χ

theorem hopf_equilateral_pole_collision_free_minsep (L : ℝ) (hL : 0 < L) :
    (0 < Real.sqrt (2 - Real.sqrt 3) * L) ∧
    (∀ (θ χ : ℝ) (i j : Fin 3), i ≠ j →
      Real.sqrt (2 - Real.sqrt 3) * L ≤ ‖g4nChart L θ (Real.pi / 3) χ i - g4nChart L θ (Real.pi / 3) χ j‖) ∧
    (∀ θ : ℝ,
      ‖g4nChart L θ (Real.pi / 3) Real.pi 0 - g4nChart L θ (Real.pi / 3) Real.pi 1‖ =
        Real.sqrt (2 - Real.sqrt 3) * L) :=
  MorpheusHS1.HopfHolonomy.hopf_equilateral_pole_collision_free_minsep L hL

theorem wp030_chart_binary_collision_and_sign_reversal (L θ : ℝ) :
    (wp030Chart L θ (Real.pi / 3) 0 1 = wp030Chart L θ (Real.pi / 3) 0 2) ∧
    (wp030Chart L θ (Real.pi / 3) Real.pi 0 = wp030Chart L θ (Real.pi / 3) Real.pi 2) ∧
    (∀ a : Fin 3,
      wp030Chart L (θ - Real.pi / 2) (Real.pi / 3) (2 * Real.pi) a =
        Complex.I * wp030Chart L θ (Real.pi / 3) 0 a) :=
  MorpheusHS1.HopfHolonomy.wp030_chart_binary_collision_and_sign_reversal L θ

/-! ### Pillar 3: Theorem G1 Kinetic-Energy Wall & Correspondence `K4` -/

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
    K_int / ((1 / 2 : ℝ) * I0 * Ω ^ 2) = q' ^ 2 / (4 * Ω ^ 2 * (1 - (q t) ^ 2)) :=
  MorpheusHS1.KineticWallG1.theorem_g1_meridian_kinetic_energy_ode M L θ φ Ω ϑ t ϑ' hϑ hM hL hΩ hcos

theorem theorem_g1_peak_ratio_correspondence_and_divergence :
    (∀ q Ω : ℝ, Ω ≠ 0 → 1 - q ^ 2 ≠ 0 →
      (2 * Ω * q) ^ 2 / (4 * Ω ^ 2 * (1 - q ^ 2)) = q ^ 2 / (1 - q ^ 2)) ∧
    (((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) = 1 / 3) ∧
     ((1 / Real.sqrt 2) ^ 2 / (1 - (1 / Real.sqrt 2) ^ 2) = 1) ∧
     ((17 / 20 : ℝ) ^ 2 / (1 - (17 / 20 : ℝ) ^ 2) = 289 / 111) ∧
     ((19 / 20 : ℝ) ^ 2 / (1 - (19 / 20 : ℝ) ^ 2) = 361 / 39)) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 / 2 →
      0 ≤ q ^ 2 / (1 - q ^ 2) - q ^ 2 ∧ q ^ 2 / (1 - q ^ 2) - q ^ 2 ≤ (4 / 3 : ℝ) * q ^ 4) ∧
    Filter.Tendsto (fun q : ℝ => q ^ 2 / (1 - q ^ 2)) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
  MorpheusHS1.KineticWallG1.theorem_g1_peak_ratio_correspondence_and_divergence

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
      Real.sqrt ((2 / 3 : ℝ) * (1 + 19 / 20)) < (11402 / 10000 : ℝ)) :=
  MorpheusHS1.KineticWallG1.theorem_g1_arm_radius_envelope_and_span_cap L hL

/-! ### Pillar 4: Safe-Perigee `K9`/`K8` Calculus & 3D `SO(3)` / Noether Plane-Lock -/

theorem k9_objective_deriv_and_strict_anti_quartic :
    (∀ e : ℝ, -1 < e → HasDerivAt gK9 (pK9 e / (1 + e) ^ 4) e) ∧
    (∀ e : ℝ, HasDerivAt pK9 (-12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3) e) ∧
    (∀ e : ℝ, 0 ≤ e → -12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3 < 0) ∧
    StrictAntiOn pK9 (Set.Ici 0) :=
  MorpheusHS1.SafePerigeeK9AndSO3.k9_objective_deriv_and_strict_anti_quartic

theorem k9_unique_global_maximizer_and_bracket :
    ∃! e_opt : ℝ,
      e_opt ∈ Set.Ioo (0 : ℝ) 1 ∧
      pK9 e_opt = 0 ∧
      (28170155790877390 / 10 ^ 17 : ℝ) ≤ e_opt ∧
      e_opt ≤ (28170155790877416 / 10 ^ 17 : ℝ) ∧
      (∀ e ∈ Set.Ioo (0 : ℝ) 1, e ≠ e_opt → gK9 e < gK9 e_opt) :=
  MorpheusHS1.SafePerigeeK9AndSO3.k9_unique_global_maximizer_and_bracket

theorem k8_retention_scale_unique_root_and_f35_bounds :
    (∃! e50 : ℝ,
      e50 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((1 - e50) / (1 + e50)) ^ 3 = 1 / 2 ∧
      (11501333195111552 / 10 ^ 17 : ℝ) ≤ e50 ∧
      e50 ≤ (11501333195111600 / 10 ^ 17 : ℝ)) ∧
    ((8478 / 10000 : ℝ) < ((1 - 11 / 400 : ℝ) / (1 + 11 / 400 : ℝ)) ^ 3 ∧
      ((1 - 11 / 400 : ℝ) / (1 + 11 / 400 : ℝ)) ^ 3 < (8479 / 10000 : ℝ)) ∧
    ((7000 : ℝ) * (9 / 10) < 6378.137 ∧ (7000 : ℝ) * (3 / 4) < 6378.137) ∧
    (((7000000 / 2500 : ℝ) ^ 2) = 7840000) :=
  MorpheusHS1.SafePerigeeK9AndSO3.k8_retention_scale_unique_root_and_f35_bounds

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
      z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) :=
  MorpheusHS1.SafePerigeeK9AndSO3.so3_rodrigues_axis_and_noether_plane_lock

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
    P_heat / P_orb = (2 * k ^ 3 * f / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3 :=
  MorpheusHS1.MechanicalHubG4.theorem_g4_universal_dimensional_cancellation
    I0 μ r_p k f e q hI0 hμ hrp hk hf he0 he1 hq0 hq1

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
      ∑ a : Fin 3, (1 / 2 : ℝ) * m * ω ^ 2 * (r a) ^ 2 = (1 / 2 : ℝ) * I0 * ω ^ 2) :=
  MorpheusHS1.MechanicalHubG4.theorem_g4_exact_floor_and_mechanical_bypass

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
      (93215 / 10000 : ℝ) < (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3) :=
  MorpheusHS1.MechanicalHubG4.theorem_g4_universal_all_orbit_minimum

end MorpheusHS1Challenge

end
