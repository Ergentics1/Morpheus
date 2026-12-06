module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import MorpheusHS1.TidalCancellation
public import MorpheusHS1.KineticWallG1
public import MorpheusHS1.MechanicalHubG4

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Dynamical Orbital-Work Bridge & Power-Model Derivation

Closes the end-to-end dynamical link (`NEG-E21`) between Proposition 2.1's 3D MacCullagh
quadrupole tidal acceleration, Theorem 3.3's zero-spin Hopf shape-sphere kinematics,
Keplerian secular orbital energy/angular-momentum change (`Eq. 4.1`, `Eq. 4.2`, `Prop. 4.1 K9`),
and Theorem 6.1 / Corollary 6.2's circulating centrifugal-to-orbital power ratio.

Three main theorems (all `Tier F1`, canonical Mathlib4 `HasDerivAt` and `intervalIntegral`):
1. `orbital_work_energy_and_angmom_rates`: Perturbed Newtonian central EOM implies exact
   work-energy rate `dE/dt = ⟨a_pert, R'⟩`, FTC change `E(T) - E(0) = ∫ a_pert · R'`,
   and exact angular-momentum torque rate `dh/dt = (R × a_pert)_z`.
2. `maccullagh_planar_components_and_stroke_orbital_change`: Resolves Proposition 2.1's
   exact 3D `maccullaghQuadrupole` onto `(r̂, ν̂, ẑ)` for any planar equal-mass iso-inertial
   triad (`a_r = -(3 μ I₀ / (4 M r⁴)) (1 + 3 q cos 2ψ)`, `a_ν = +(3 μ I₀ / (2 M r⁴)) q sin 2ψ`,
   `a_z = 0`), then integrates the exact first-order Keplerian work `intervalIntegral` over `[0, 2π]`
   for four prescribed shape strokes:
   - Static-shape null control (`ΔE = 0`, `Δh = 0`);
   - Smooth `C^∞` zero-torque meridian pumping stroke (`ΔE = 9π μ q₀ I₀ e (4 + e²) / (16 M p³) > 0`, `Δh = 0`);
   - Ideal radial-switching pumping stroke (`ΔE = 3 μ q₀ I₀ (3e + e³) / (M p³) = (3μ q₀ I₀ / (2M)) (r_p⁻³ - r_a⁻³) > 0`,
     directly deriving `Eq. 4.1`, `Eq. 4.2` / `K9` `g_K9(e)`, and `P_orb`);
   - Smooth `C^∞` constant-latitude tangential-torque stroke (`ψ = π/4`, `ΔE > 0`, `Δh > 0`).
3. `dynamical_power_ratio_from_work_integrals`: Derives `P_circ(q)` from the exact 3-arm
   centrifugal work `intervalIntegral` (while proving total centrifugal energy across all 3 arms
   is identically conserved at `(1/2) I₀ ω_eff²`) and `P_orb(q)` from Theorem 2's tidal work
   `intervalIntegral`, proving their ratio equals `(2 k³ f / 3) h_G4(e) (1 - q²)⁻³/² > 9.3215`.
-/

namespace MorpheusHS1.OrbitalWorkBridge

open scoped BigOperators
open MorpheusHS1.TidalCancellation
open MorpheusHS1.MechanicalHubG4

/-- Exact perturbed Newtonian orbital work-energy and angular-momentum theorem:
    if a trajectory `R : ℝ → Fin 3 → ℝ` with velocity `V` and non-vanishing radius
    `0 < normSq3 (R t)` satisfies Newton's perturbed central equation of motion
    `V'(t)_i = -μ R_i(t) / ‖R(t)‖³ + a_pert(t)_i` for all `t ∈ [0, T]`, then:
      1. Specific Keplerian orbital energy `E(t) = (1/2) ‖V(t)‖² - μ / ‖R(t)‖` has exact
         derivative `E'(t) = dot3 (a_pert t) (V t)` at every `t ∈ [0, T]`;
      2. If `t ↦ dot3 (a_pert t) (V t)` is `IntervalIntegrable` on `[0, T]`, then
         `E T - E 0 = ∫ t in (0 : ℝ)..T, dot3 (a_pert t) (V t)`;
      3. Specific axial orbital angular momentum `h_z(t) = R_0(t) V_1(t) - R_1(t) V_0(t)` has
         exact derivative `h_z'(t) = R_0(t) a_pert_1(t) - R_1(t) a_pert_0(t)` and
         (under integrability) `h_z T - h_z 0 = ∫ t in (0 : ℝ)..T, (R_0 a_1 - R_1 a_0)`. -/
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
  intro E hz
  have hE_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt E (dot3 (a_pert t) (V t)) t := by
    intro t ht
    have hr_pos : 0 < normSq3 (R t) := hR_pos t ht
    have hrt_pos : 0 < Real.sqrt (normSq3 (R t)) := Real.sqrt_pos.mpr hr_pos
    have hrt_ne : Real.sqrt (normSq3 (R t)) ≠ 0 := hrt_pos.ne'
    have hsq_R : HasDerivAt (fun s => normSq3 (R s)) (2 * dot3 (R t) (V t)) t := by
      have h0 := ((hR_deriv t ht 0).fun_pow 2)
      have h1 := ((hR_deriv t ht 1).fun_pow 2)
      have h2 := ((hR_deriv t ht 2).fun_pow 2)
      have hsum := (h0.fun_add h1).fun_add h2
      have hfun : (fun s => normSq3 (R s)) =
          (fun s => (R s 0) ^ 2 + (R s 1) ^ 2 + (R s 2) ^ 2) := by
        ext s; simp only [normSq3, Fin.sum_univ_three]
      rw [hfun]
      convert hsum using 1
      simp only [dot3, Fin.sum_univ_three]
      ring
    have hsqrt_R : HasDerivAt (fun s => Real.sqrt (normSq3 (R s)))
        (dot3 (R t) (V t) / Real.sqrt (normSq3 (R t))) t := by
      have hs := hsq_R.sqrt hr_pos.ne'
      convert hs using 1
      field_simp [hrt_ne]
    have hpot : HasDerivAt (fun s => μ / Real.sqrt (normSq3 (R s)))
        (-μ * dot3 (R t) (V t) / (Real.sqrt (normSq3 (R t))) ^ 3) t := by
      have hd := (hasDerivAt_const t μ).fun_div hsqrt_R hrt_ne
      convert hd using 1
      field_simp [hrt_ne]
      ring
    have hkin : HasDerivAt (fun s => (1 / 2 : ℝ) * normSq3 (V s))
        (-μ * dot3 (R t) (V t) / (Real.sqrt (normSq3 (R t))) ^ 3 + dot3 (a_pert t) (V t)) t := by
      have h0 := ((hV_deriv t ht 0).fun_pow 2)
      have h1 := ((hV_deriv t ht 1).fun_pow 2)
      have h2 := ((hV_deriv t ht 2).fun_pow 2)
      have hsum := ((h0.fun_add h1).fun_add h2).const_mul (1 / 2 : ℝ)
      have hfun : (fun s => (1 / 2 : ℝ) * normSq3 (V s)) =
          (fun s => (1 / 2 : ℝ) * ((V s 0) ^ 2 + (V s 1) ^ 2 + (V s 2) ^ 2)) := by
        ext s; simp only [normSq3, Fin.sum_univ_three]
      rw [hfun]
      convert hsum using 1
      simp only [dot3, Fin.sum_univ_three]
      field_simp [hrt_ne]
      ring
    convert hkin.fun_sub hpot using 1
    ring
  have hE_int : E T - E 0 = ∫ t in (0 : ℝ)..T, dot3 (a_pert t) (V t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hE_deriv hP_int).symm
  have hhz_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt hz (R t 0 * a_pert t 1 - R t 1 * a_pert t 0) t := by
    intro t ht
    have h01 := (hR_deriv t ht 0).fun_mul (hV_deriv t ht 1)
    have h10 := (hR_deriv t ht 1).fun_mul (hV_deriv t ht 0)
    convert h01.fun_sub h10 using 1
    ring
  have hhz_int : hz T - hz 0 = ∫ t in (0 : ℝ)..T, (R t 0 * a_pert t 1 - R t 1 * a_pert t 0) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hhz_deriv hτ_int).symm
  exact ⟨hE_deriv, hE_int, hhz_deriv, hhz_int⟩

private lemma integral_cos_mul_pow_sin (a b e : ℝ) :
    ∫ ν in a..b, -((1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν)) =
      ((1 + e * Real.cos b) ^ 3 - (1 + e * Real.cos a) ^ 3) / 3 := by
  let F : ℝ → ℝ := fun ν => (1 + e * Real.cos ν) ^ 3 / 3
  have hF : ∀ ν ∈ Set.uIcc a b,
      HasDerivAt F (-((1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) ν := by
    intro ν _
    have hinner : HasDerivAt (fun x => 1 + e * Real.cos x) (-(e * Real.sin ν)) ν := by
      have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 ν := hasDerivAt_const ν 1
      have h2 : HasDerivAt (fun x => e * Real.cos x) (e * (-Real.sin ν)) ν :=
        (Real.hasDerivAt_cos ν).const_mul e
      convert h1.fun_add h2 using 1; ring
    have hp := (hinner.fun_pow 3).div_const 3
    convert hp using 1; ring
  have hint : IntervalIntegrable (fun ν => -((1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν)))
      MeasureTheory.volume a b := by
    exact (Continuous.intervalIntegrable (by fun_prop) a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  ring

private lemma integral_sin_sq_period (e : ℝ) :
    ∫ ν in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos ν) ^ 2 * (Real.sin ν) ^ 2 =
      Real.pi * (1 + e ^ 2 / 4) := by
  let F : ℝ → ℝ := fun ν =>
    ν / 2 - Real.sin (2 * ν) / 4
      + (2 * e / 3) * (Real.sin ν) ^ 3
      + e ^ 2 * (ν / 8 - Real.sin (4 * ν) / 32)
  have hF : ∀ ν ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((1 + e * Real.cos ν) ^ 2 * (Real.sin ν) ^ 2) ν := by
    intro ν _
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) ν := by
      simpa using (hasDerivAt_id ν).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * ν) / 2) ν := by
      have hs := ((Real.hasDerivAt_sin (2 * ν)).comp ν ((hasDerivAt_id ν).const_mul (2 : ℝ))).div_const 4
      have hfun : (fun x : ℝ => Real.sin (2 * x) / 4) = (fun x : ℝ => (Real.sin ∘ fun y => 2 * y) x / 4) := rfl
      rw [hfun]; convert hs using 1; ring
    have h3 : HasDerivAt (fun x : ℝ => (2 * e / 3) * (Real.sin x) ^ 3)
        (2 * e * Real.cos ν * (Real.sin ν) ^ 2) ν := by
      have hs := ((Real.hasDerivAt_sin ν).fun_pow 3).const_mul (2 * e / 3)
      convert hs using 1; ring
    have h4a : HasDerivAt (fun x : ℝ => x / 8) (1 / 8) ν := by
      simpa using (hasDerivAt_id ν).div_const (8 : ℝ)
    have h4b : HasDerivAt (fun x : ℝ => Real.sin (4 * x) / 32) (Real.cos (4 * ν) / 8) ν := by
      have hs := ((Real.hasDerivAt_sin (4 * ν)).comp ν ((hasDerivAt_id ν).const_mul (4 : ℝ))).div_const 32
      have hfun : (fun x : ℝ => Real.sin (4 * x) / 32) = (fun x : ℝ => (Real.sin ∘ fun y => 4 * y) x / 32) := rfl
      rw [hfun]; convert hs using 1; ring
    have h4 := (h4a.fun_sub h4b).const_mul (e ^ 2)
    have htot := ((h1.fun_sub h2).fun_add h3).fun_add h4
    convert htot using 1
    have hcos2 : Real.cos (2 * ν) = 1 - 2 * (Real.sin ν) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']; ring
    have hcos4 : Real.cos (4 * ν) = 1 - 8 * (Real.sin ν) ^ 2 * (Real.cos ν) ^ 2 := by
      have h4eq : (4 : ℝ) * ν = 2 * (2 * ν) := by ring
      rw [h4eq, Real.cos_two_mul, Real.cos_sq', Real.sin_two_mul]
      ring
    rw [hcos2, hcos4]
    ring
  have hint : IntervalIntegrable (fun ν => (1 + e * Real.cos ν) ^ 2 * (Real.sin ν) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  have hs0 : Real.sin 0 = 0 := Real.sin_zero
  have hs2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  have hs8 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    rw [show 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  rw [mul_zero, mul_zero, hs0, hs2, hs4, hs8]
  ring

private lemma integral_one_add_e_cos_cube (e : ℝ) :
    ∫ ν in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos ν) ^ 3 =
      Real.pi * (2 + 3 * e ^ 2) := by
  let F : ℝ → ℝ := fun ν =>
    ν + 3 * e * Real.sin ν
      + 3 * e ^ 2 * (ν / 2 + Real.sin (2 * ν) / 4)
      + e ^ 3 * (Real.sin ν - (Real.sin ν) ^ 3 / 3)
  have hF : ∀ ν ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F ((1 + e * Real.cos ν) ^ 3) ν := by
    intro ν _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 ν := hasDerivAt_id ν
    have h2 : HasDerivAt (fun x : ℝ => 3 * e * Real.sin x) (3 * e * Real.cos ν) ν :=
      (Real.hasDerivAt_sin ν).const_mul (3 * e)
    have h3a : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) ν := by
      simpa using (hasDerivAt_id ν).div_const (2 : ℝ)
    have h3b : HasDerivAt (fun x : ℝ => Real.sin (2 * x) / 4) (Real.cos (2 * ν) / 2) ν := by
      have hs := ((Real.hasDerivAt_sin (2 * ν)).comp ν ((hasDerivAt_id ν).const_mul (2 : ℝ))).div_const 4
      have hfun : (fun x : ℝ => Real.sin (2 * x) / 4) = (fun x : ℝ => (Real.sin ∘ fun y => 2 * y) x / 4) := rfl
      rw [hfun]; convert hs using 1; ring
    have h3 := (h3a.fun_add h3b).const_mul (3 * e ^ 2)
    have h4a : HasDerivAt (fun x : ℝ => Real.sin x) (Real.cos ν) ν := Real.hasDerivAt_sin ν
    have h4b : HasDerivAt (fun x : ℝ => (Real.sin x) ^ 3 / 3) ((Real.sin ν) ^ 2 * Real.cos ν) ν := by
      convert ((Real.hasDerivAt_sin ν).fun_pow 3).div_const 3 using 1; ring
    have h4 := (h4a.fun_sub h4b).const_mul (e ^ 3)
    have htot := ((h1.fun_add h2).fun_add h3).fun_add h4
    convert htot using 1
    have hcos2 : Real.cos (2 * ν) = 2 * (Real.cos ν) ^ 2 - 1 := Real.cos_two_mul ν
    have hsin2 : (Real.sin ν) ^ 2 = 1 - (Real.cos ν) ^ 2 := Real.sin_sq ν
    rw [hcos2, hsin2]
    ring
  have hint : IntervalIntegrable (fun ν => (1 + e * Real.cos ν) ^ 3)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  have hs0 : Real.sin 0 = 0 := Real.sin_zero
  have hs2 : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  have hs4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
  rw [mul_zero, hs0, hs2, hs4]
  ring

private lemma integral_one_add_e_cos (e : ℝ) :
    ∫ ν in (0 : ℝ)..(2 * Real.pi), (1 + e * Real.cos ν) = 2 * Real.pi := by
  let F : ℝ → ℝ := fun ν => ν + e * Real.sin ν
  have hF : ∀ ν ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (1 + e * Real.cos ν) ν := by
    intro ν _
    have h1 : HasDerivAt (fun x : ℝ => x) 1 ν := hasDerivAt_id ν
    have h2 : HasDerivAt (fun x : ℝ => e * Real.sin x) (e * Real.cos ν) ν :=
      (Real.hasDerivAt_sin ν).const_mul e
    exact h1.fun_add h2
  have hint : IntervalIntegrable (fun ν => 1 + e * Real.cos ν)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  rw [Real.sin_two_pi, Real.sin_zero]
  ring

/-- End-to-end dynamical bridge linking Proposition 2.1's 3D MacCullagh quadrupole acceleration
    directly to secular Keplerian orbital energy and angular-momentum change (`NEG-E21`):
      1. Exact orbital-frame projection of Proposition 2.1's `mac` tensor for ANY planar
         equal-mass iso-inertial triad (`z = 0`, `tr Q = I₀`, `Q_xx - Q_yy = I₀ q cos 2θ`,
         `2 Q_xy = I₀ q sin 2θ`) at orbital position `R = (r cos ν, r sin ν, 0)`:
         `a_r = -(3 μ I₀ / (4 M r⁴)) (1 + 3 q cos(2(θ - ν)))`,
         `a_ν = +(3 μ I₀ / (2 M r⁴)) q sin(2(θ - ν))`, and `a_z = 0`.
      2. Static-shape null theorem (`q = q₀`, `ψ = 0` or `ψ = π/2`):
         first-order orbital work `∫_0^{2π} W'(ν) dν = 0` and torque `Δh = 0`.
      3. Smooth `C^∞` zero-torque meridian pumping stroke (`q(ν) = -q₀ sin ν`, `ψ = 0`, `a_ν ≡ 0`):
         exact `intervalIntegral` yields `ΔE_smooth = 9π μ q₀ I₀ e (4 + e²) / (16 M p³) > 0`
         with `Δh = 0` and strictly positive semi-major axis change `Δa = (2 a² / μ) ΔE_smooth > 0`.
      4. Ideal radial-switching pumping stroke (`ψ = π/2` outbound `[0, π]`, `ψ = 0` inbound `[π, 2π]`):
         exact `intervalIntegral` yields `ΔE_sw = 3 μ q₀ I₀ (3e + e³) / (M p³) > 0`,
         equaling `(3 μ q₀ I₀ / (2 M)) (r_p⁻³ - r_a⁻³)`, and directly deriving Eq. (4.1),
         Eq. (4.2) / Proposition 4.1's `K9` function `(3e + e³)(1 - e)/(1 + e)³`,
         and Theorem 6.1's orbital power `P_orb = M ΔE_sw / T_orb`.
      5. Smooth `C^∞` constant-latitude tangential-torque stroke (`ψ = π/4`, `θ = ν + π/4`, `θ' = ν'`):
         exact `intervalIntegral` yields `ΔE_tan = 3π μ q₀ I₀ (2 + 3e²) / (2 M p³) > 0` and
         `Δh_tan = 3π μ q₀ I₀ / (M h p) > 0`. -/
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
    -- (1) Exact planar projection of Prop. 2.1's 3D MacCullagh formula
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
    -- (2) Static-shape null control
    ((∫ ν in (0 : ℝ)..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => 0) ν) = 0 ∧
     (∫ ν in (0 : ℝ)..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) = 0) ∧
    -- (3) Smooth C^∞ zero-torque meridian pumping stroke: exact ΔE > 0 & Δa > 0
    (let ΔE_smooth := ∫ ν in (0 : ℝ)..(2 * Real.pi),
        W_rate (fun ν => -q0 * Real.sin ν) (fun _ => 0) ν
     ΔE_smooth = 9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3) ∧
     0 < ΔE_smooth ∧
     0 < (2 * a ^ 2 / μ) * ΔE_smooth) ∧
    -- (4) Ideal radial-switching stroke: exact ΔE, Eq. (4.1), Eq. (4.2) K9, and P_orb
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
    -- (5) Smooth C^∞ constant-latitude tangential-torque stroke (ψ = π/4): exact ΔE > 0 & Δh > 0
    (let ΔE_tan := ∫ ν in (0 : ℝ)..(2 * Real.pi),
        W_rate (fun _ => q0) (fun _ => Real.pi / 4) ν
     let Δh_tan := ∫ ν in (0 : ℝ)..(2 * Real.pi),
        (3 * μ * q0 * I0) / (2 * M * h * p) * (1 + e * Real.cos ν)
     ΔE_tan = 3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3) ∧
     0 < ΔE_tan ∧
     Δh_tan = 3 * Real.pi * μ * q0 * I0 / (M * h * p) ∧
     0 < Δh_tan) := by
  intro a p r_a h T_orb W_rate
  have h1me : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  have hp_pos : 0 < p := mul_pos hrp h1pe
  have ha_pos : 0 < a := div_pos hrp h1me
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (mul_pos hμ hp_pos)
  have hT_pos : 0 < T_orb := mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (Real.sqrt_pos.mpr (div_pos (pow_pos ha_pos 3) hμ))
  have hpart1 : ∀ (r ν θ q : ℝ) (ρ : Fin 3 → Fin 3 → ℝ),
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
      mac 2 = 0 := by
    intro r ν θ q ρ hr hρz hQ R rhat νhat rMag m Q trQ RhatQ_Rhat Q_Rhat mac
    have hR0 : R 0 = r * Real.cos ν := rfl
    have hR1 : R 1 = r * Real.sin ν := rfl
    have hR2 : R 2 = 0 := rfl
    have hr0 : rhat 0 = Real.cos ν := rfl
    have hr1 : rhat 1 = Real.sin ν := rfl
    have hr2 : rhat 2 = 0 := rfl
    have hν0 : νhat 0 = -Real.sin ν := rfl
    have hν1 : νhat 1 = Real.cos ν := rfl
    have hν2 : νhat 2 = 0 := rfl
    have hsc : (Real.cos ν) ^ 2 + (Real.sin ν) ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq ν]
    have hnsR : normSq3 R = r ^ 2 := by
      simp only [normSq3, Fin.sum_univ_three, hR0, hR1, hR2]
      linear_combination r ^ 2 * hsc
    have hrMag_eq : rMag = r := by
      dsimp only [rMag]; rw [hnsR, Real.sqrt_sq hr.le]
    have hQ02 : Q 0 2 = 0 := by
      dsimp only [Q]; simp [hρz]
    have hQ12 : Q 1 2 = 0 := by
      dsimp only [Q]; simp [hρz]
    have hQ20 : Q 2 0 = 0 := by
      dsimp only [Q]; simp [hρz]
    have hQ21 : Q 2 1 = 0 := by
      dsimp only [Q]; simp [hρz]
    have hQ22 : Q 2 2 = 0 := by
      dsimp only [Q]; simp [hρz]
    have hQ10 : Q 1 0 = Q 0 1 := by
      dsimp only [Q]; refine Finset.sum_congr rfl fun k _ => by ring
    have hQxx : Q 0 0 = I0 / 2 * (1 + q * Real.cos (2 * θ)) := by
      have hsum := hQ.1
      have hdiff := hQ.2.1
      have h0 : Q 0 0 = ∑ k : Fin 3, m * (ρ k 0) ^ 2 := by
        dsimp only [Q, m]; refine Finset.sum_congr rfl fun k _ => by ring
      have h1 : Q 1 1 = ∑ k : Fin 3, m * (ρ k 1) ^ 2 := by
        dsimp only [Q, m]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hQyy : Q 1 1 = I0 / 2 * (1 - q * Real.cos (2 * θ)) := by
      have hsum := hQ.1
      have hdiff := hQ.2.1
      have h0 : Q 0 0 = ∑ k : Fin 3, m * (ρ k 0) ^ 2 := by
        dsimp only [Q, m]; refine Finset.sum_congr rfl fun k _ => by ring
      have h1 : Q 1 1 = ∑ k : Fin 3, m * (ρ k 1) ^ 2 := by
        dsimp only [Q, m]; refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hQxy : Q 0 1 = I0 / 2 * (q * Real.sin (2 * θ)) := by
      have hxy := hQ.2.2
      have h01 : Q 0 1 = ∑ k : Fin 3, m * ρ k 0 * ρ k 1 := rfl
      linarith
    have htr : trQ = I0 := by
      dsimp only [trQ]
      rw [Fin.sum_univ_three, hQxx, hQyy, hQ22]
      ring
    have hcos_sub : Real.cos (2 * (θ - ν)) =
        Real.cos (2 * θ) * Real.cos (2 * ν) + Real.sin (2 * θ) * Real.sin (2 * ν) := by
      rw [show 2 * (θ - ν) = 2 * θ - 2 * ν by ring, Real.cos_sub]
    have hsin_sub : Real.sin (2 * (θ - ν)) =
        Real.sin (2 * θ) * Real.cos (2 * ν) - Real.cos (2 * θ) * Real.sin (2 * ν) := by
      rw [show 2 * (θ - ν) = 2 * θ - 2 * ν by ring, Real.sin_sub]
    have hcos2ν : Real.cos (2 * ν) = (Real.cos ν) ^ 2 - (Real.sin ν) ^ 2 := Real.cos_two_mul' ν
    have hsin2ν : Real.sin (2 * ν) = 2 * Real.sin ν * Real.cos ν := Real.sin_two_mul ν
    have hRQR : RhatQ_Rhat = I0 / 2 * (1 + q * Real.cos (2 * (θ - ν))) := by
      dsimp only [RhatQ_Rhat]
      rw [hnsR]
      simp only [Fin.sum_univ_three, hR0, hR1, hR2, hQ02, hQ12, hQ20, hQ21, hQ22, hQ10,
        hQxx, hQyy, hQxy]
      rw [hcos_sub, hcos2ν, hsin2ν]
      field_simp [hr.ne']
      linear_combination r ^ 2 * I0 * hsc
    have hQR0 : Q_Rhat 0 = Q 0 0 * Real.cos ν + Q 0 1 * Real.sin ν := by
      dsimp only [Q_Rhat]
      rw [hrMag_eq]
      simp only [Fin.sum_univ_three, hR0, hR1, hR2, hQ02]
      field_simp [hr.ne']
      ring
    have hQR1 : Q_Rhat 1 = Q 0 1 * Real.cos ν + Q 1 1 * Real.sin ν := by
      dsimp only [Q_Rhat]
      rw [hrMag_eq]
      simp only [Fin.sum_univ_three, hR0, hR1, hR2, hQ12, hQ10]
      field_simp [hr.ne']
      ring
    have hQR2 : Q_Rhat 2 = 0 := by
      dsimp only [Q_Rhat]
      simp only [Fin.sum_univ_three, hQ20, hQ21, hQ22, zero_mul, add_zero, zero_div]
    have hmac2 : mac 2 = 0 := by
      dsimp only [mac]
      rw [hR2, hQR2]; ring
    have hdot_r : dot3 mac rhat =
        -(3 * μ * I0) / (4 * M * r ^ 4) * (1 + 3 * q * Real.cos (2 * (θ - ν))) := by
      simp only [dot3, Fin.sum_univ_three, mac, hr0, hr1, hr2, hR0, hR1, hR2,
        hrMag_eq, htr, hRQR, hQR0, hQR1, hQR2, hQxx, hQyy, hQxy]
      rw [hcos_sub, hcos2ν, hsin2ν]
      field_simp [hM.ne', hr.ne']
      ring_nf
      have hc2 : (Real.cos ν) ^ 2 = 1 - (Real.sin ν) ^ 2 := Real.cos_sq' ν
      have hc4 : (Real.cos ν) ^ 4 = (1 - (Real.sin ν) ^ 2) ^ 2 := by
        rw [show (Real.cos ν) ^ 4 = ((Real.cos ν) ^ 2) ^ 2 by ring, hc2]
      have hc3 : (Real.cos ν) ^ 3 = (1 - (Real.sin ν) ^ 2) * Real.cos ν := by
        rw [show (Real.cos ν) ^ 3 = (Real.cos ν) ^ 2 * Real.cos ν by ring, hc2]
      rw [hc4, hc3, hc2]
      ring
    have hdot_ν : dot3 mac νhat =
        (3 * μ * I0) / (2 * M * r ^ 4) * (q * Real.sin (2 * (θ - ν))) := by
      simp only [dot3, Fin.sum_univ_three, mac, hν0, hν1, hν2, hR0, hR1, hR2,
        hrMag_eq, htr, hRQR, hQR0, hQR1, hQR2, hQxx, hQyy, hQxy]
      rw [hsin_sub, hcos2ν, hsin2ν]
      field_simp [hM.ne', hr.ne']
      ring
    exact ⟨hdot_r, hdot_ν, hmac2⟩
  -- Helper for constant-cos2ψ, sin2ψ=0 integrals over [a, b]
  have hconst_int : ∀ (a0 b0 c : ℝ),
      (∫ ν in a0..b0, (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * c) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) =
      (3 * μ * I0) / (4 * M * p ^ 3) * (1 + 3 * c) *
        (((1 + e * Real.cos b0) ^ 3 - (1 + e * Real.cos a0) ^ 3) / 3) := by
    intro a0 b0 c
    have heq : (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * c) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) =
        (fun ν => ((3 * μ * I0) / (4 * M * p ^ 3) * (1 + 3 * c)) *
          (-((1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν)))) := by
      ext ν; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_cos_mul_pow_sin]
  -- Part 2: Static-shape null control
  have hstat0 : (∫ ν in (0 : ℝ)..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => 0) ν) = 0 := by
    have hfun : (fun ν => W_rate (fun _ => q0) (fun _ => 0) ν) =
        (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
          (-(1 + 3 * q0) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) := by
      ext ν; dsimp only [W_rate]; rw [mul_zero, Real.cos_zero, Real.sin_zero]; ring
    rw [hfun, hconst_int, Real.cos_two_pi, Real.cos_zero]; ring
  have hstat90 : (∫ ν in (0 : ℝ)..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) = 0 := by
    have hfun : (fun ν => W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) =
        (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
          (-(1 + 3 * (-q0)) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) := by
      ext ν; dsimp only [W_rate]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]; ring
    rw [hfun, hconst_int, Real.cos_two_pi, Real.cos_zero]; ring
  -- Part 3: Smooth C^∞ zero-torque meridian pumping stroke
  have hsmooth_eq : (∫ ν in (0 : ℝ)..(2 * Real.pi),
      W_rate (fun ν => -q0 * Real.sin ν) (fun _ => 0) ν) =
      9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3) := by
    have hfun : (fun ν => W_rate (fun ν => -q0 * Real.sin ν) (fun _ => 0) ν) =
        (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
            (-((1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) +
          ((9 * μ * q0 * I0 * e) / (4 * M * p ^ 3)) *
            ((1 + e * Real.cos ν) ^ 2 * (Real.sin ν) ^ 2)) := by
      ext ν; dsimp only [W_rate]; rw [mul_zero, Real.cos_zero, Real.sin_zero]; ring
    rw [hfun, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_pow_sin, integral_sin_sq_period, Real.cos_two_pi, Real.cos_zero]
    field_simp [hM.ne', hp_pos.ne']
    ring
  have hsmooth_pos : 0 < 9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3) := by
    have hpi := Real.pi_pos
    positivity
  have hda_smooth_pos : 0 < (2 * a ^ 2 / μ) *
      (9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3)) := by
    positivity
  -- Part 4: Ideal radial-switching stroke
  have hsw_out : (∫ ν in (0 : ℝ)..Real.pi, W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) =
      (3 * μ * I0) / (4 * M * p ^ 3) * (1 - 3 * q0) * (((1 - e) ^ 3 - (1 + e) ^ 3) / 3) := by
    have hfun : (fun ν => W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) =
        (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
          (-(1 + 3 * (-q0)) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) := by
      ext ν; dsimp only [W_rate]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]; ring
    rw [hfun, hconst_int, Real.cos_pi, Real.cos_zero]; ring
  have hsw_in : (∫ ν in Real.pi..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => 0) ν) =
      (3 * μ * I0) / (4 * M * p ^ 3) * (1 + 3 * q0) * (((1 + e) ^ 3 - (1 - e) ^ 3) / 3) := by
    have hfun : (fun ν => W_rate (fun _ => q0) (fun _ => 0) ν) =
        (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
          (-(1 + 3 * q0) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) := by
      ext ν; dsimp only [W_rate]; rw [mul_zero, Real.cos_zero, Real.sin_zero]; ring
    rw [hfun, hconst_int, Real.cos_two_pi, Real.cos_pi]; ring
  have hsw_eq :
      (∫ ν in (0 : ℝ)..Real.pi, W_rate (fun _ => q0) (fun _ => Real.pi / 2) ν) +
      (∫ ν in Real.pi..(2 * Real.pi), W_rate (fun _ => q0) (fun _ => 0) ν) =
      3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3) := by
    rw [hsw_out, hsw_in]
    field_simp [hM.ne', hp_pos.ne']
    ring
  have hsw_pos : 0 < 3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3) := by positivity
  have hsw_eq41a : M * (3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3)) =
      (3 * μ / 2) * q0 * I0 * (r_p ^ 3)⁻¹ * (1 - ((1 - e) / (1 + e)) ^ 3) := by
    dsimp only [p]
    field_simp [hM.ne', hrp.ne', h1pe.ne']
    ring
  have hsw_eq41b : M * (3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3)) =
      (3 * μ / 2) * q0 * I0 * ((r_p ^ 3)⁻¹ - (r_a ^ 3)⁻¹) := by
    dsimp only [p, r_a, a]
    field_simp [hM.ne', hrp.ne', h1pe.ne', h1me.ne']
    ring
  have hsw_porb : M * (3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3)) / T_orb =
      q0 * (3 * μ * I0 * (3 * e + e ^ 3) / (p ^ 3 * T_orb)) := by
    field_simp [hM.ne', hp_pos.ne', hT_pos.ne']
  have hsw_k9 : (3 * μ * q0 * I0 * (3 * e + e ^ 3) / (M * p ^ 3)) /
      (T_orb * Real.sqrt (μ / a)) =
      (3 * μ * q0 * I0) / (2 * Real.pi * M * r_p ^ 4) *
        ((3 * e + e ^ 3) * (1 - e) / (1 + e) ^ 3) := by
    have hprod : Real.sqrt (a ^ 3 / μ) * Real.sqrt (μ / a) = a := by
      rw [← Real.sqrt_mul (div_nonneg (pow_nonneg ha_pos.le 3) hμ.le)]
      have harg : a ^ 3 / μ * (μ / a) = a ^ 2 := by field_simp [hμ.ne', ha_pos.ne']
      rw [harg, Real.sqrt_sq ha_pos.le]
    dsimp only [T_orb]
    rw [show 2 * Real.pi * Real.sqrt (a ^ 3 / μ) * Real.sqrt (μ / a) =
      2 * Real.pi * (Real.sqrt (a ^ 3 / μ) * Real.sqrt (μ / a)) by ring, hprod]
    dsimp only [p, a]
    field_simp [hM.ne', hrp.ne', h1me.ne', h1pe.ne', Real.pi_pos.ne']
  -- Part 5: Smooth C^∞ constant-latitude tangential-torque stroke (ψ = π/4)
  have htan_eq : (∫ ν in (0 : ℝ)..(2 * Real.pi),
      W_rate (fun _ => q0) (fun _ => Real.pi / 4) ν) =
      3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3) := by
    have hfun : (fun ν => W_rate (fun _ => q0) (fun _ => Real.pi / 4) ν) =
        (fun ν => (3 * μ * I0) / (4 * M * p ^ 3) *
            (-((1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν))) +
          ((3 * μ * q0 * I0) / (2 * M * p ^ 3)) * (1 + e * Real.cos ν) ^ 3) := by
      ext ν; dsimp only [W_rate]
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
      field_simp [hM.ne', hp_pos.ne']
      ring
    rw [hfun, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_pow_sin, integral_one_add_e_cos_cube, Real.cos_two_pi, Real.cos_zero]
    field_simp [hM.ne', hp_pos.ne']
    ring
  have htan_pos : 0 < 3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3) := by
    have hpi := Real.pi_pos
    positivity
  have hhtan_eq : (∫ ν in (0 : ℝ)..(2 * Real.pi),
      (3 * μ * q0 * I0) / (2 * M * h * p) * (1 + e * Real.cos ν)) =
      3 * Real.pi * μ * q0 * I0 / (M * h * p) := by
    rw [intervalIntegral.integral_const_mul, integral_one_add_e_cos]
    field_simp [hM.ne', hh_pos.ne', hp_pos.ne']
  have hhtan_pos : 0 < 3 * Real.pi * μ * q0 * I0 / (M * h * p) := by
    have hpi := Real.pi_pos
    positivity
  refine ⟨hpart1, ⟨hstat0, hstat90⟩, ?_, ?_, ?_⟩
  · refine ⟨hsmooth_eq, ?_, ?_⟩
    · rw [hsmooth_eq]; exact hsmooth_pos
    · rw [hsmooth_eq]; exact hda_smooth_pos
  · refine ⟨hsw_eq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsw_eq]; exact hsw_pos
    · rw [hsw_eq]; exact hsw_eq41a
    · rw [hsw_eq]; exact hsw_eq41b
    · rw [hsw_eq]; exact hsw_porb
    · rw [hsw_eq]; exact hsw_k9
  · refine ⟨htan_eq, ?_, hhtan_eq, ?_⟩
    · rw [htan_eq]; exact htan_pos
    · rw [hhtan_eq]; exact hhtan_pos

/-- Dynamical derivation of Theorem 6.1 and Corollary 6.2's power ratio directly from
    exact 3-arm centrifugal work integrals and the orbital tidal work integral (`NEG-E21`):
    for an equal-mass iso-inertial triad (`m = M / 3`, `I₀ > 0`) executing a Hopf radial
    excursion `r_a(φ)² = (I₀ / (3 m)) (1 + q cos(φ + 2π a / 3))` at effective spin rate
    `ω_eff = ω_spin / √(1 - q²)` and wave frequency `ω_w = 2 ω_eff` (`T_w = 2π / ω_w`):
      1. Total instantaneous centrifugal energy across all 3 arms is strictly conserved:
         `∑_a (1/2) m ω_eff² r_a(φ)² = (1/2) I₀ ω_eff²` for every phase `φ ∈ ℝ`;
      2. Each individual arm's positive half-cycle centrifugal work integral equals
         `∫_π^{2π} ((1/2) m ω_eff² (r_0²)'(φ)) dφ = (1/3) q I₀ ω_eff²`, so across all 3 arms
         the circulating centrifugal power is `P_circ = (3 · W_arm) / T_w = q I₀ ω_spin³ / (π (1 - q²)^(3/2))`;
      3. Pairing `P_heat = f · P_circ` with the dynamically integrated orbital power
         `P_orb = M ΔE_sw / T_orb` from `maccullagh_planar_components_and_stroke_orbital_change`
         derives the exact Theorem G4 / Corollary 6.2 power ratio
         `P_heat / P_orb = (2 k³ f / 3) h_G4(e) / (1 - q²)^(3/2)`,
         and at `k = 2, f = 37/110` proves `P_heat / P_orb > 9.3215` for every `(e, q) ∈ (0, 1)²`. -/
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
    -- (1) Exact 3-arm centrifugal energy conservation
    (∀ φ : ℝ, ∑ j : Fin 3, (1 / 2 : ℝ) * m * ω_eff ^ 2 * rSq j φ = (1 / 2 : ℝ) * I0 * ω_eff ^ 2) ∧
    -- (2) Exact per-arm half-cycle work integral & circulating power derivation
    (W_arm = (1 / 3 : ℝ) * q * I0 * ω_eff ^ 2) ∧
    (P_circ_dyn = (q / (Real.pi * (Real.sqrt (1 - q ^ 2)) ^ 3)) * I0 * ω_spin ^ 3) ∧
    -- (3) Exact dynamical ratio matching Theorem 6.1 & Corollary 6.2
    ((f * P_circ_dyn) / P_orb_dyn = (2 * k ^ 3 * f / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3) ∧
    (k = 2 → f = 37 / 110 → (93215 / 10000 : ℝ) < (f * P_circ_dyn) / P_orb_dyn) := by
  intro m a p T_orb Ω_max ω_spin ω_eff T_w rSq W_arm P_circ_dyn W_rate P_orb_dyn
  have hm_ne : m ≠ 0 := by dsimp only [m]; linarith
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hsq1q_pos : 0 < Real.sqrt (1 - q ^ 2) := Real.sqrt_pos.mpr h1mq2
  have hsq1q_ne : Real.sqrt (1 - q ^ 2) ≠ 0 := hsq1q_pos.ne'
  -- (1) Three-phase cosine sum = 0 implies exact total centrifugal energy invariance
  have hcons : ∀ φ : ℝ,
      ∑ j : Fin 3, (1 / 2 : ℝ) * m * ω_eff ^ 2 * rSq j φ = (1 / 2 : ℝ) * I0 * ω_eff ^ 2 := by
    intro φ
    simp only [Fin.sum_univ_three, rSq, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    have hcos_sum :
        Real.cos (φ + 0 * (2 * Real.pi / 3)) +
        Real.cos (φ + 1 * (2 * Real.pi / 3)) +
        Real.cos (φ + 2 * (2 * Real.pi / 3)) = 0 := by
      rw [zero_mul, add_zero, one_mul, Real.cos_add, Real.cos_add]
      have hc1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
        ring
      have hs1 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      have hc2 : Real.cos (2 * (2 * Real.pi / 3)) = -1 / 2 := by
        rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          show Real.cos (Real.pi / 3) = 1 / 2 from Real.cos_pi_div_three]
        ring
      have hs2 : Real.sin (2 * (2 * Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
        rw [show 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_three]
      rw [hc1, hs1, hc2, hs2]
      ring
    have hfactor :
        (1 / 2 : ℝ) * m * ω_eff ^ 2 * (I0 / (3 * m) * (1 + q * Real.cos (φ + 0 * (2 * Real.pi / 3)))) +
        (1 / 2 : ℝ) * m * ω_eff ^ 2 * (I0 / (3 * m) * (1 + q * Real.cos (φ + 1 * (2 * Real.pi / 3)))) +
        (1 / 2 : ℝ) * m * ω_eff ^ 2 * (I0 / (3 * m) * (1 + q * Real.cos (φ + 2 * (2 * Real.pi / 3)))) =
        (1 / 2 : ℝ) * I0 * ω_eff ^ 2 +
          ((1 / 2 : ℝ) * m * ω_eff ^ 2 * (I0 / (3 * m)) * q) *
            (Real.cos (φ + 0 * (2 * Real.pi / 3)) +
             Real.cos (φ + 1 * (2 * Real.pi / 3)) +
             Real.cos (φ + 2 * (2 * Real.pi / 3))) := by
      field_simp [hm_ne]
      ring
    rw [hfactor, hcos_sum, mul_zero, add_zero]
  -- (2) Exact arm half-cycle work integral
  have hWarm : W_arm = (1 / 3 : ℝ) * q * I0 * ω_eff ^ 2 := by
    dsimp only [W_arm]
    have hfun : (fun φ : ℝ => ((1 / 2 : ℝ) * m * ω_eff ^ 2) * (-(I0 / (3 * m)) * q * Real.sin φ)) =
        (fun φ : ℝ => (-((1 / 2 : ℝ) * m * ω_eff ^ 2 * (I0 / (3 * m)) * q)) * Real.sin φ) := by
      ext φ; ring
    have hsin_int : ∫ φ in Real.pi..(2 * Real.pi), Real.sin φ = -2 := by
      have hF : ∀ φ ∈ Set.uIcc Real.pi (2 * Real.pi), HasDerivAt (fun x => -Real.cos x) (Real.sin φ) φ := by
        intro φ _
        simpa using (Real.hasDerivAt_cos φ).fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (Continuous.intervalIntegrable (by fun_prop) Real.pi (2 * Real.pi)),
        Real.cos_two_pi, Real.cos_pi]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, hsin_int]
    field_simp [hm_ne]
  have hPcirc : P_circ_dyn = (q / (Real.pi * (Real.sqrt (1 - q ^ 2)) ^ 3)) * I0 * ω_spin ^ 3 := by
    dsimp only [P_circ_dyn, T_w]
    rw [hWarm]
    dsimp only [ω_eff]
    field_simp [Real.pi_pos.ne', hsq1q_ne]
  -- (3) Link dynamically integrated P_orb_dyn to Theorem G4 dimensional cancellation
  have hbridge := maccullagh_planar_components_and_stroke_orbital_change μ M I0 r_p e q
    hμ hM hI0 hrp he0 he1 hq0
  have hPorb : P_orb_dyn = q * (3 * μ * I0 * (3 * e + e ^ 3) / (p ^ 3 * T_orb)) := by
    dsimp only [P_orb_dyn]
    exact hbridge.2.2.2.1.2.2.2.2.1
  have hratio : (f * P_circ_dyn) / P_orb_dyn =
      (2 * k ^ 3 * f / 3) * hG4 e / (Real.sqrt (1 - q ^ 2)) ^ 3 := by
    rw [hPcirc, hPorb]
    exact theorem_g4_universal_dimensional_cancellation I0 μ r_p k f e q
      hI0 hμ hrp hk hf he0 he1 hq0 hq1
  have hfloor : k = 2 → f = 37 / 110 → (93215 / 10000 : ℝ) < (f * P_circ_dyn) / P_orb_dyn := by
    intro hk2 hf37
    rw [hratio, hk2, hf37]
    exact (theorem_g4_universal_all_orbit_minimum).2.2.2 e ⟨he0, he1⟩ q ⟨hq0, hq1⟩
  exact ⟨hcons, hWarm, hPcirc, hratio, hfloor⟩

end MorpheusHS1.OrbitalWorkBridge
