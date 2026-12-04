module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Equilateral-Pole Hopf Chart & Exact `-90°` Holonomy
-/

namespace MorpheusHS1.HopfHolonomy

open scoped BigOperators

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

/-- Equilateral-pole Hopf chart `g4nChart L θ β χ : Fin 3 → ℂ` matching Eq. (3.2) and `piece1_sim.py`. -/
noncomputable def g4nChart (L θ β χ : ℝ) : Fin 3 → ℂ :=
  let wp : ℂ := ((Real.sqrt 2 * L * Real.cos (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))
  let wm : ℂ := ((Real.sqrt 2 * L * Real.sin (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))
  let z := chiralToJacobi wp wm
  jacobiToRho z.1 z.2

/-- Unrotated `WP 030` chart `wp030Chart L θ Θ Φ : Fin 3 → ℂ` (used for `NEG-W2`/`NEG-W25`). -/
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

private lemma sqrt2_c_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private lemma sqrt6_c_ne : (Real.sqrt 6 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

private lemma sqrt2_c_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma sqrt6_c_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

private lemma sqrt2_r_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
private lemma sqrt3_r_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
private lemma sqrt6_r_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'

private lemma sqrt2_mul_sqrt6 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num), show (2 * 6 : ℝ) = 2 ^ 2 * 3 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- Explicit algebraic formula for the three pairwise differences in terms of `(w_+, w_-)`. -/
private lemma pairwise_diff_normSq_chiral (wp wm : ℂ) :
    let z := chiralToJacobi wp wm
    let ρ := jacobiToRho z.1 z.2
    (Complex.normSq (ρ 0 - ρ 1) =
      Complex.normSq wp + Complex.normSq wm + 2 * (wp * starRingEnd ℂ wm).re) ∧
    (Complex.normSq (ρ 1 - ρ 2) =
      Complex.normSq wp + Complex.normSq wm - (wp * starRingEnd ℂ wm).re -
        Real.sqrt 3 * (wp * starRingEnd ℂ wm).im) ∧
    (Complex.normSq (ρ 2 - ρ 0) =
      Complex.normSq wp + Complex.normSq wm - (wp * starRingEnd ℂ wm).re +
        Real.sqrt 3 * (wp * starRingEnd ℂ wm).im) := by
  intro z ρ
  have h2m : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h6m : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h12 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := sqrt2_mul_sqrt6
  have h3m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd01 : ρ 0 - ρ 1 = wp + wm := by
    dsimp only [ρ, z, jacobiToRho, chiralToJacobi]
    field_simp [sqrt2_c_ne]
    rw [sqrt2_c_sq]; ring
  have hd12 : ρ 1 - ρ 2 = (((-(1 / 2 : ℝ) : ℝ) : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * wp +
      (((-(1 / 2 : ℝ) : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * wm := by
    dsimp only [ρ, z, jacobiToRho, chiralToJacobi]
    have hrt6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
      exact_mod_cast (by rw [← Real.sqrt_mul (by norm_num)]; norm_num : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3)
    have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast sqrt3_r_ne
    have h3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [hrt6]
    push_cast
    field_simp [sqrt2_c_ne, h3ne]
    ring_nf
    rw [sqrt2_c_sq, h3sq]
    ring
  have hd20 : ρ 2 - ρ 0 = (((-(1 / 2 : ℝ) : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * wp +
      (((-(1 / 2 : ℝ) : ℝ) : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * wm := by
    dsimp only [ρ, z, jacobiToRho, chiralToJacobi]
    have hrt6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
      exact_mod_cast (by rw [← Real.sqrt_mul (by norm_num)]; norm_num : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3)
    have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast sqrt3_r_ne
    have h3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    rw [hrt6]
    push_cast
    field_simp [sqrt2_c_ne, h3ne]
    ring_nf
    rw [sqrt2_c_sq, h3sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hd01]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  · rw [hd12]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · rw [hd20]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring

/-- Unitary round-trip, center-of-mass zero, norm/inertia preservation, complex quadrupole
    factorization `∑ ρ_a^2 = 2 w_+ w_-`, exact Hopf sphere `π(w_+, w_-) ∈ S^2`, and
    exact forward-inverse Jacobi round-trip `rhoToJacobi ρ = z`. -/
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
  intro z ρ
  have hrt : jacobiToChiral z.1 z.2 = (wp, wm) := by
    dsimp only [jacobiToChiral, chiralToJacobi, z]
    ext <;> field_simp [sqrt2_c_ne] <;> ring_nf <;> rw [Complex.I_sq, sqrt2_c_sq] <;> ring
  have hcom : ∑ a : Fin 3, ρ a = 0 := by
    simp only [ρ, jacobiToRho, Fin.sum_univ_three]
    ring
  have hnormZ : Complex.normSq z.1 + Complex.normSq z.2 = Complex.normSq wp + Complex.normSq wm := by
    dsimp only [z, chiralToJacobi]
    simp only [Complex.normSq_apply, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im]
    field_simp [sqrt2_r_ne]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hnormRho : ∑ a : Fin 3, Complex.normSq (ρ a) = Complex.normSq wp + Complex.normSq wm := by
    rw [← hnormZ]
    simp only [ρ, jacobiToRho, Fin.sum_univ_three]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat]
    field_simp [sqrt2_r_ne, sqrt6_r_ne]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    ring
  have hquad : ∑ a : Fin 3, (ρ a) ^ 2 = 2 * wp * wm := by
    have h1 : ∑ a : Fin 3, (ρ a) ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
      simp only [ρ, jacobiToRho, Fin.sum_univ_three]
      field_simp [sqrt2_c_ne, sqrt6_c_ne]
      ring_nf
      rw [sqrt2_c_sq, sqrt6_c_sq]
      ring
    rw [h1]
    dsimp only [z, chiralToJacobi]
    field_simp [sqrt2_c_ne]
    ring_nf
    rw [Complex.I_sq, sqrt2_c_sq]
    ring
  have hsphere : ∀ L : ℝ, L ≠ 0 → Complex.normSq wp + Complex.normSq wm = 2 * L ^ 2 →
      ∑ i : Fin 3, (hopfProj L wp wm i) ^ 2 = 1 := by
    intro L hL hsum
    have h2L2 : 2 * L ^ 2 ≠ 0 := by positivity
    simp only [hopfProj, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hmul : (2 * (wp * starRingEnd ℂ wm).re) ^ 2 + (2 * (wp * starRingEnd ℂ wm).im) ^ 2 =
        4 * Complex.normSq wp * Complex.normSq wm := by
      have hn : Complex.normSq (wp * starRingEnd ℂ wm) = Complex.normSq wp * Complex.normSq wm := by
        rw [map_mul, Complex.normSq_conj]
      rw [Complex.normSq_apply] at hn
      nlinarith
    have hnum : (2 * (wp * starRingEnd ℂ wm).re) ^ 2 + (2 * (wp * starRingEnd ℂ wm).im) ^ 2 +
        (Complex.normSq wp - Complex.normSq wm) ^ 2 = (2 * L ^ 2) ^ 2 := by
      linear_combination hmul + (Complex.normSq wp + Complex.normSq wm + 2 * L ^ 2) * hsum
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hnum, div_self (pow_ne_zero 2 h2L2)]
  have hjac_inv : rhoToJacobi ρ = z := by
    dsimp only [rhoToJacobi, ρ, jacobiToRho]
    ext
    · field_simp [sqrt2_c_ne]; rw [sqrt2_c_sq]; ring
    · field_simp [sqrt6_c_ne]; rw [sqrt6_c_sq]; ring
  exact ⟨hrt, hcom, hnormZ, hnormRho, hquad, hsphere, hjac_inv⟩

/-- At the poles (`wm = 0` or `wp = 0`), all three pairwise squared distances equal `‖w‖²`
    (`= 2 L²` on `S³(√2 L)`, i.e. a rigid equilateral triangle); on the equator (`‖wp‖ = ‖wm‖`),
    the signed triangle area vanishes (collinear configuration) and the three pairwise collisions
    occur on the equator `β = π/2` at equispaced `120°`-separated longitudes `χ ∈ {π, π/3, -π/3}`. -/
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
  intro z ρ
  have hsep := pairwise_diff_normSq_chiral wp wm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    subst h0
    simpa only [map_zero, mul_zero, Complex.zero_re, Complex.zero_im, add_zero, sub_zero,
      Complex.normSq_zero] using hsep
  · intro h0
    subst h0
    simpa only [zero_mul, Complex.zero_re, Complex.zero_im, zero_add, sub_zero, add_zero,
      Complex.normSq_zero, mul_zero] using hsep
  · intro hnorm
    have hd10 : ρ 1 - ρ 0 = -(wp + wm) := by
      dsimp only [ρ, z, jacobiToRho, chiralToJacobi]
      field_simp [sqrt2_c_ne]
      rw [sqrt2_c_sq]; ring
    have hd20 : ρ 2 - ρ 0 = (((-(1 / 2 : ℝ) : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * wp +
        (((-(1 / 2 : ℝ) : ℝ) : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * wm := by
      dsimp only [ρ, z, jacobiToRho, chiralToJacobi]
      have hrt6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
        exact_mod_cast (by rw [← Real.sqrt_mul (by norm_num)]; norm_num : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3)
      have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast sqrt3_r_ne
      have h3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      rw [hrt6]
      push_cast
      field_simp [sqrt2_c_ne, h3ne]
      ring_nf
      rw [sqrt2_c_sq, h3sq]
      ring
    rw [hd10, hd20]
    simp only [Complex.normSq_apply] at hnorm
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (Real.sqrt 3 / 2) * hnorm
  · intro L θ
    have hcos_pi4 : Real.cos (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    have hsin_pi4 : Real.sin (Real.pi / 2 / 2) = Real.sqrt 2 / 2 := by
      rw [show (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have hcol : ∀ (χ : ℝ),
        let wpE : ℂ := ((Real.sqrt 2 * L * Real.cos (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))
        let wmE : ℂ := ((Real.sqrt 2 * L * Real.sin (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))
        Complex.normSq wpE = L ^ 2 ∧ Complex.normSq wmE = L ^ 2 ∧
        wpE * starRingEnd ℂ wmE = ((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (χ : ℂ)) := by
      intro χ wpE wmE
      have he1 : Complex.normSq (Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))) = 1 := by
        rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      have he2 : Complex.normSq (Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) = 1 := by
        rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      have hamp : Real.sqrt 2 * L * (Real.sqrt 2 / 2) = L := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        linear_combination (L / 2) * h2
      have hwpE : wpE = (L : ℂ) * Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)) := by
        dsimp only [wpE]; rw [hcos_pi4, hamp]
      have hwmE : wmE = (L : ℂ) * Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ)) := by
        dsimp only [wmE]; rw [hsin_pi4, hamp]
      refine ⟨?_, ?_, ?_⟩
      · rw [hwpE, map_mul, Complex.normSq_ofReal, he1, mul_one, sq]
      · rw [hwmE, map_mul, Complex.normSq_ofReal, he2, mul_one, sq]
      · rw [hwpE, hwmE, map_mul, Complex.conj_ofReal]
        have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) =
            Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring_nf
        rw [hconj]
        have hexp : Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) =
            Complex.exp (Complex.I * (χ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          (L : ℂ) * Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)) *
              ((L : ℂ) * Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ))))
            = ((L : ℂ) * (L : ℂ)) * (Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)) *
                Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ)))) := by ring
          _ = ((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (χ : ℂ)) := by
                rw [hexp]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · apply sub_eq_zero.mp
      apply Complex.normSq_eq_zero.mp
      have hp := (pairwise_diff_normSq_chiral
        (((Real.sqrt 2 * L * Real.cos (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)))
        (((Real.sqrt 2 * L * Real.sin (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ)))).1
      have hc := hcol Real.pi
      change Complex.normSq (g4nChart L θ (Real.pi / 2) Real.pi 0 -
          g4nChart L θ (Real.pi / 2) Real.pi 1) = 0
      dsimp only [g4nChart]
      rw [hp, hc.1, hc.2.1, hc.2.2]
      have hre : (((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ))).re = -L ^ 2 := by
        rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Real.cos_pi]; ring
      rw [hre]; ring
    · apply sub_eq_zero.mp
      apply Complex.normSq_eq_zero.mp
      have hp := (pairwise_diff_normSq_chiral
        (((Real.sqrt 2 * L * Real.cos (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ + (Real.pi / 3) / 2 : ℝ) : ℂ)))
        (((Real.sqrt 2 * L * Real.sin (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ - (Real.pi / 3) / 2 : ℝ) : ℂ)))).2.1
      have hc := hcol (Real.pi / 3)
      change Complex.normSq (g4nChart L θ (Real.pi / 2) (Real.pi / 3) 1 -
          g4nChart L θ (Real.pi / 2) (Real.pi / 3) 2) = 0
      dsimp only [g4nChart]
      rw [hp, hc.1, hc.2.1, hc.2.2]
      have hre : (((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))).re =
          L ^ 2 * (1 / 2) := by
        rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; ring
      have him : (((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))).im =
          L ^ 2 * (Real.sqrt 3 / 2) := by
        rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; ring
      rw [hre, him]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination -(L ^ 2 / 2) * h3
    · apply sub_eq_zero.mp
      apply Complex.normSq_eq_zero.mp
      have hp := (pairwise_diff_normSq_chiral
        (((Real.sqrt 2 * L * Real.cos (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ + (-(Real.pi / 3)) / 2 : ℝ) : ℂ)))
        (((Real.sqrt 2 * L * Real.sin (Real.pi / 2 / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ - (-(Real.pi / 3)) / 2 : ℝ) : ℂ)))).2.2
      have hc := hcol (-(Real.pi / 3))
      change Complex.normSq (g4nChart L θ (Real.pi / 2) (-(Real.pi / 3)) 2 -
          g4nChart L θ (Real.pi / 2) (-(Real.pi / 3)) 0) = 0
      dsimp only [g4nChart]
      rw [hp, hc.1, hc.2.1, hc.2.2]
      have hre : (((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(Real.pi / 3) : ℝ) : ℂ))).re =
          L ^ 2 * (1 / 2) := by
        rw [mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_three]; ring
      have him : (((L ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(Real.pi / 3) : ℝ) : ℂ))).im =
          -L ^ 2 * (Real.sqrt 3 / 2) := by
        rw [mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]; ring
      rw [hre, him]
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination -(L ^ 2 / 2) * h3

/-- Exact angular-momentum invariance under the unitary chiral map `(w_+, w_-) ↦ (z_1, z_2)`. -/
theorem angular_momentum_chiral_invariant (wp wm wp' wm' : ℂ) :
    let z := chiralToJacobi wp wm
    let z' := chiralToJacobi wp' wm'
    (starRingEnd ℂ z.1 * z'.1 + starRingEnd ℂ z.2 * z'.2).im =
    (starRingEnd ℂ wp * wp' + starRingEnd ℂ wm * wm').im := by
  intro z z'
  dsimp only [z, z', chiralToJacobi]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  field_simp [sqrt2_r_ne]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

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
  have hpointwise :
      ∀ (ϑ φ θ : ℝ → ℝ) (t ϑ' φ' : ℝ),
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
        θ' = -(1 - Real.cos (ϑ t)) / 2 * φ' := by
    intro ϑ φ θ t ϑ' φ' hϑ hφ hθ wp wm θ' wp' wm'
    have hhalf : HasDerivAt (fun u => ϑ u / 2) (ϑ' / 2) t := hϑ.div_const 2
    have hθc : HasDerivAt (fun u => (θ u : ℂ)) (θ' : ℂ) t := hθ.ofReal_comp
    have hsum : HasDerivAt (fun u => ((θ u + φ u : ℝ) : ℂ)) ((θ' + φ' : ℝ) : ℂ) t :=
      (hθ.fun_add hφ).ofReal_comp
    have hwp : HasDerivAt wp wp' t := by
      have ha : HasDerivAt (fun u => ((Real.sqrt 2 * L * Real.cos (ϑ u / 2) : ℝ) : ℂ))
          ((Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) t :=
        ((hhalf.cos).const_mul (Real.sqrt 2 * L)).ofReal_comp
      have hb : HasDerivAt (fun u => Complex.exp (Complex.I * (θ u : ℂ)))
          (Complex.exp (Complex.I * (θ t : ℂ)) * (Complex.I * (θ' : ℂ))) t := by
        simpa [mul_comm] using (hθc.const_mul Complex.I).cexp
      convert ha.fun_mul hb using 1
      dsimp only [wp', wp]; ring
    have hwm : HasDerivAt wm wm' t := by
      have ha : HasDerivAt (fun u => ((Real.sqrt 2 * L * Real.sin (ϑ u / 2) : ℝ) : ℂ))
          ((Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) t :=
        ((hhalf.sin).const_mul (Real.sqrt 2 * L)).ofReal_comp
      have hb : HasDerivAt (fun u => Complex.exp (Complex.I * ((θ u + φ u : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ)) * (Complex.I * ((θ' + φ' : ℝ) : ℂ))) t := by
        simpa [mul_comm] using (hsum.const_mul Complex.I).cexp
      convert ha.fun_mul hb using 1
      dsimp only [wm', wm]; ring
    have hzero : (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 := by
      have he1 : starRingEnd ℂ (Complex.exp (Complex.I * (θ t : ℂ))) *
          Complex.exp (Complex.I * (θ t : ℂ)) = 1 := by
        rw [mul_comm, Complex.mul_conj, mul_comm Complex.I, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]; norm_num
      have he2 : starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ))) *
          Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ)) = 1 := by
        rw [mul_comm, Complex.mul_conj, mul_comm Complex.I, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]; norm_num
      have hc1 : starRingEnd ℂ (wp t) * wp t = ((Complex.normSq (wp t) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      have hc2 : starRingEnd ℂ (wm t) * wm t = ((Complex.normSq (wm t) : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      have hreal1 : starRingEnd ℂ (wp t) *
          (((Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (θ t : ℂ))) =
          ((Real.sqrt 2 * L * Real.cos (ϑ t / 2) *
            (Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2))) : ℝ) : ℂ) := by
        dsimp only [wp]
        rw [map_mul, Complex.conj_ofReal]
        calc
          ((Real.sqrt 2 * L * Real.cos (ϑ t / 2) : ℝ) : ℂ) *
              starRingEnd ℂ (Complex.exp (Complex.I * (θ t : ℂ))) *
              (((Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (θ t : ℂ)))
            = ((Real.sqrt 2 * L * Real.cos (ϑ t / 2) : ℝ) : ℂ) *
                ((Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
                (starRingEnd ℂ (Complex.exp (Complex.I * (θ t : ℂ))) *
                  Complex.exp (Complex.I * (θ t : ℂ))) := by ring
          _ = ((Real.sqrt 2 * L * Real.cos (ϑ t / 2) *
                (Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2))) : ℝ) : ℂ) := by
                rw [he1, mul_one]; push_cast; ring
      have hreal2 : starRingEnd ℂ (wm t) *
          (((Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ))) =
          ((Real.sqrt 2 * L * Real.sin (ϑ t / 2) *
            (Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2))) : ℝ) : ℂ) := by
        dsimp only [wm]
        rw [map_mul, Complex.conj_ofReal]
        calc
          ((Real.sqrt 2 * L * Real.sin (ϑ t / 2) : ℝ) : ℂ) *
              starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ))) *
              (((Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ)))
            = ((Real.sqrt 2 * L * Real.sin (ϑ t / 2) : ℝ) : ℂ) *
                ((Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2)) : ℝ) : ℂ) *
                (starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ))) *
                  Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ))) := by ring
          _ = ((Real.sqrt 2 * L * Real.sin (ϑ t / 2) *
                (Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2))) : ℝ) : ℂ) := by
                rw [he2, mul_one]; push_cast; ring
      have hrew : starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm' =
          ((Complex.normSq (wp t) : ℝ) : ℂ) * (Complex.I * (θ' : ℂ)) +
          ((Complex.normSq (wm t) : ℝ) : ℂ) * (Complex.I * ((θ' + φ' : ℝ) : ℂ)) := by
        dsimp only [wp', wm']
        rw [mul_add, mul_add, hreal1, hreal2,
          show starRingEnd ℂ (wp t) * (wp t * (Complex.I * (θ' : ℂ))) =
            (starRingEnd ℂ (wp t) * wp t) * (Complex.I * (θ' : ℂ)) by ring,
          show starRingEnd ℂ (wm t) * (wm t * (Complex.I * ((θ' + φ' : ℝ) : ℂ))) =
            (starRingEnd ℂ (wm t) * wm t) * (Complex.I * ((θ' + φ' : ℝ) : ℂ)) by ring,
          hc1, hc2]
        have hcancel :
            ((Real.sqrt 2 * L * Real.cos (ϑ t / 2) *
              (Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2))) : ℝ) : ℂ) +
            ((Real.sqrt 2 * L * Real.sin (ϑ t / 2) *
              (Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2))) : ℝ) : ℂ) = 0 := by
          norm_cast; ring
        linear_combination hcancel
      rw [hrew]
      have hn_wp : Complex.normSq (wp t) = 2 * L ^ 2 * (Real.cos (ϑ t / 2)) ^ 2 := by
        dsimp only [wp]
        rw [map_mul, Complex.normSq_ofReal]
        have hexp1 : Complex.normSq (Complex.exp (Complex.I * (θ t : ℂ))) = 1 := by
          rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
        rw [hexp1, mul_one]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hn_wm : Complex.normSq (wm t) = 2 * L ^ 2 * (Real.sin (ϑ t / 2)) ^ 2 := by
        dsimp only [wm]
        rw [map_mul, Complex.normSq_ofReal]
        have hexp1 : Complex.normSq (Complex.exp (Complex.I * ((θ t + φ t : ℝ) : ℂ))) = 1 := by
          rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
        rw [hexp1, mul_one]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [hn_wp, hn_wm]
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, one_mul,
        mul_zero]
      dsimp only [θ']
      have hsc : (Real.cos (ϑ t / 2)) ^ 2 + (Real.sin (ϑ t / 2)) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (ϑ t / 2)
      linear_combination -2 * L ^ 2 * (Real.sin (ϑ t / 2)) ^ 2 * φ' * hsc
    have hhalf_id : θ' = -(1 - Real.cos (ϑ t)) / 2 * φ' := by
      dsimp only [θ']
      have hcos2 : Real.cos (ϑ t) = 1 - 2 * (Real.sin (ϑ t / 2)) ^ 2 := by
        have := Real.cos_two_mul' (ϑ t / 2)
        have hsc := Real.cos_sq_add_sin_sq (ϑ t / 2)
        rw [show 2 * (ϑ t / 2) = ϑ t by ring] at this
        linarith
      rw [hcos2]; ring
    exact ⟨hwp, hwm, hzero, hhalf_id⟩
  refine ⟨hpointwise, ?_, ?_, ?_, ?_⟩
  · intro ϑ ϑ' φ φ' a θ0 hϑ hφ hcontφ' θLift wp wm
    have hcontϑ : Continuous ϑ := continuous_iff_continuousAt.mpr (fun t => (hϑ t).continuousAt)
    have hcont_g : Continuous (fun s : ℝ => -(1 - Real.cos (ϑ s)) / 2 * φ' s) :=
      (((continuous_const.sub (Real.continuous_cos.comp hcontϑ)).neg).div_const 2).mul hcontφ'
    have hinit : θLift a = θ0 := by
      dsimp only [θLift]
      rw [intervalIntegral.integral_same, add_zero]
    have hsin_eq : ∀ t : ℝ, -(1 - Real.cos (ϑ t)) / 2 * φ' t = -(Real.sin (ϑ t / 2)) ^ 2 * φ' t := by
      intro t
      have hcos2 : Real.cos (ϑ t) = 1 - 2 * (Real.sin (ϑ t / 2)) ^ 2 := by
        have := Real.cos_two_mul' (ϑ t / 2)
        have hsc := Real.cos_sq_add_sin_sq (ϑ t / 2)
        rw [show 2 * (ϑ t / 2) = ϑ t by ring] at this
        linarith
      rw [hcos2]; ring
    have hdLift : ∀ t : ℝ, HasDerivAt θLift (-(Real.sin (ϑ t / 2)) ^ 2 * φ' t) t := by
      intro t
      have hint : HasDerivAt (fun u : ℝ => ∫ s in a..u, -(1 - Real.cos (ϑ s)) / 2 * φ' s)
          (-(1 - Real.cos (ϑ t)) / 2 * φ' t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont_g.intervalIntegrable a t)
          (hcont_g.stronglyMeasurableAtFilter _ _)
          hcont_g.continuousAt
      have hadd := (hasDerivAt_const t θ0).fun_add hint
      rw [zero_add, hsin_eq t] at hadd
      exact hadd
    refine ⟨hinit, hdLift, ?_, ?_, ?_⟩
    · intro t
      have hp := hpointwise ϑ φ θLift t (ϑ' t) (φ' t) (hϑ t) (hφ t) (hdLift t)
      exact ⟨_, _, hp.1, hp.2.1, hp.2.2.1⟩
    · intro θAlt hAlt_a hAlt_d t
      have hdiff_d : ∀ u : ℝ, HasDerivAt (fun x => θAlt x - θLift x) 0 u := by
        intro u
        simpa using (hAlt_d u).fun_sub (hdLift u)
      have hconst := is_const_of_deriv_eq_zero
        (fun u => (hdiff_d u).differentiableAt) (fun u => (hdiff_d u).deriv) t a
      linarith [hAlt_a, hinit]
    · intro b
      dsimp only [θLift]
      rw [intervalIntegral.integral_same]
      ring
  · intro θ φ wp wm
    dsimp only [g4nChart, wp, wm]
    have h1 : θ + φ / 2 + -φ / 2 = θ := by ring
    have h2 : θ + φ / 2 - -φ / 2 = θ + φ := by ring
    rw [h1, h2]
  · intro θinit θLat
    dsimp only [θLat]
    rw [intervalIntegral.integral_same, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · intro θinit θLat3
    dsimp only [θLat3]
    rw [intervalIntegral.integral_same, intervalIntegral.integral_const, smul_eq_mul,
      Real.cos_pi_div_three]
    ring

/-- Exact pairwise squared separations for `g4nChart`. -/
theorem g4nChart_pairwise_sq_separations (L θ β χ : ℝ) :
    let ρ := g4nChart L θ β χ
    (Complex.normSq (ρ 0 - ρ 1) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos χ)) ∧
    (Complex.normSq (ρ 1 - ρ 2) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos (χ + 2 * Real.pi / 3))) ∧
    (Complex.normSq (ρ 2 - ρ 0) = 2 * L ^ 2 * (1 + Real.sin β * Real.cos (χ - 2 * Real.pi / 3))) := by
  intro ρ
  set wp : ℂ := ((Real.sqrt 2 * L * Real.cos (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))
  set wm : ℂ := ((Real.sqrt 2 * L * Real.sin (β / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))
  have hsum_norm : Complex.normSq wp + Complex.normSq wm = 2 * L ^ 2 := by
    have hn1 : Complex.normSq wp = 2 * L ^ 2 * (Real.cos (β / 2)) ^ 2 := by
      dsimp only [wp]
      rw [map_mul, Complex.normSq_ofReal]
      have he : Complex.normSq (Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))) = 1 := by
        rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [he, mul_one]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hn2 : Complex.normSq wm = 2 * L ^ 2 * (Real.sin (β / 2)) ^ 2 := by
      dsimp only [wm]
      rw [map_mul, Complex.normSq_ofReal]
      have he : Complex.normSq (Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) = 1 := by
        rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [he, mul_one]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hsc := Real.cos_sq_add_sin_sq (β / 2)
    linear_combination hn1 + hn2 + 2 * L ^ 2 * hsc
  have hcross : wp * starRingEnd ℂ wm =
      ((L ^ 2 * Real.sin β : ℝ) : ℂ) * Complex.exp (Complex.I * (χ : ℂ)) := by
    dsimp only [wp, wm]
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring_nf
    rw [map_mul, Complex.conj_ofReal, hconj]
    have hexp_mul :
        Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * (χ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hsin : 2 * Real.cos (β / 2) * Real.sin (β / 2) = Real.sin β := by
      have := Real.sin_two_mul (β / 2)
      rw [show 2 * (β / 2) = β by ring] at this
      linarith
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hcoeff : (Real.sqrt 2 * L * Real.cos (β / 2)) * (Real.sqrt 2 * L * Real.sin (β / 2)) =
        L ^ 2 * Real.sin β := by
      calc
        (Real.sqrt 2 * L * Real.cos (β / 2)) * (Real.sqrt 2 * L * Real.sin (β / 2))
          = (Real.sqrt 2 * Real.sqrt 2) * L ^ 2 * (Real.cos (β / 2) * Real.sin (β / 2)) := by ring
        _ = L ^ 2 * (2 * Real.cos (β / 2) * Real.sin (β / 2)) := by rw [h2]; ring
        _ = L ^ 2 * Real.sin β := by rw [hsin]
    calc
      (((Real.sqrt 2 * L * Real.cos (β / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ))) *
        (((Real.sqrt 2 * L * Real.sin (β / 2) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ))))
        = (((Real.sqrt 2 * L * Real.cos (β / 2)) * (Real.sqrt 2 * L * Real.sin (β / 2)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((θ - χ / 2 : ℝ) : ℂ)))) := by
            push_cast; ring
      _ = ((L ^ 2 * Real.sin β : ℝ) : ℂ) * Complex.exp (Complex.I * (χ : ℂ)) := by
            rw [hexp_mul, hcoeff]
  have hre_cross : (wp * starRingEnd ℂ wm).re = L ^ 2 * Real.sin β * Real.cos χ := by
    rw [hcross, mul_comm Complex.I (χ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him_cross : (wp * starRingEnd ℂ wm).im = L ^ 2 * Real.sin β * Real.sin χ := by
    rw [hcross, mul_comm Complex.I (χ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hcos_p : Real.cos (χ + 2 * Real.pi / 3) =
      -(1 / 2) * Real.cos χ - (Real.sqrt 3 / 2) * Real.sin χ := by
    rw [Real.cos_add]
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hc, hs]; ring
  have hcos_m : Real.cos (χ - 2 * Real.pi / 3) =
      -(1 / 2) * Real.cos χ + (Real.sqrt 3 / 2) * Real.sin χ := by
    rw [Real.cos_sub]
    have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hc, hs]; ring
  have hraw := pairwise_diff_normSq_chiral wp wm
  refine ⟨?_, ?_, ?_⟩
  · change Complex.normSq ((jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2) 0 -
      (jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2) 1) = _
    rw [hraw.1, hsum_norm, hre_cross]; ring
  · change Complex.normSq ((jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2) 1 -
      (jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2) 2) = _
    rw [hraw.2.1, hsum_norm, hre_cross, him_cross, hcos_p]; ring
  · change Complex.normSq ((jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2) 2 -
      (jacobiToRho (chiralToJacobi wp wm).1 (chiralToJacobi wp wm).2) 0) = _
    rw [hraw.2.2, hsum_norm, hre_cross, him_cross, hcos_m]; ring

/-- Collision-free minimum separation along the `ϑ = π/3` holonomy loop (`Eq. 3.4`). -/
theorem hopf_equilateral_pole_collision_free_minsep (L : ℝ) (hL : 0 < L) :
    (0 < Real.sqrt (2 - Real.sqrt 3) * L) ∧
    (∀ (θ χ : ℝ) (i j : Fin 3), i ≠ j →
      Real.sqrt (2 - Real.sqrt 3) * L ≤ ‖g4nChart L θ (Real.pi / 3) χ i - g4nChart L θ (Real.pi / 3) χ j‖) ∧
    (∀ θ : ℝ,
      ‖g4nChart L θ (Real.pi / 3) Real.pi 0 - g4nChart L θ (Real.pi / 3) Real.pi 1‖ =
        Real.sqrt (2 - Real.sqrt 3) * L) := by
  have h2m3_pos : 0 < 2 - Real.sqrt 3 := by
    have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hsin_pi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hlb_sq : ∀ (θ χ : ℝ) (i j : Fin 3), i ≠ j →
      (2 - Real.sqrt 3) * L ^ 2 ≤ Complex.normSq (g4nChart L θ (Real.pi / 3) χ i - g4nChart L θ (Real.pi / 3) χ j) := by
    intro θ χ i j hij
    have hsep := g4nChart_pairwise_sq_separations L θ (Real.pi / 3) χ
    have hns_sym : ∀ u v : ℂ, Complex.normSq (u - v) = Complex.normSq (v - u) := by
      intro u v; rw [← Complex.normSq_neg, neg_sub]
    have hge : ∀ ψ : ℝ, (2 - Real.sqrt 3) * L ^ 2 ≤ 2 * L ^ 2 * (1 + Real.sin (Real.pi / 3) * Real.cos ψ) := by
      intro ψ
      rw [hsin_pi3]
      have h1 : 0 ≤ L ^ 2 * (Real.sqrt 3 * (Real.cos ψ + 1)) :=
        mul_nonneg (sq_nonneg L) (mul_nonneg (Real.sqrt_nonneg 3) (by linarith [Real.neg_one_le_cos ψ]))
      linarith
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsep.1.symm ▸ hge χ
    · exact (hns_sym _ _).symm ▸ hsep.2.2.symm ▸ hge (χ - 2 * Real.pi / 3)
    · exact (hns_sym _ _).symm ▸ hsep.1.symm ▸ hge χ
    · exact absurd rfl hij
    · exact hsep.2.1.symm ▸ hge (χ + 2 * Real.pi / 3)
    · exact hsep.2.2.symm ▸ hge (χ - 2 * Real.pi / 3)
    · exact (hns_sym _ _).symm ▸ hsep.2.1.symm ▸ hge (χ + 2 * Real.pi / 3)
    · exact absurd rfl hij
  refine ⟨mul_pos (Real.sqrt_pos.mpr h2m3_pos) hL, ?_, ?_⟩
  · intro θ χ i j hij
    have h1 := hlb_sq θ χ i j hij
    rw [Complex.norm_def]
    calc
      Real.sqrt (2 - Real.sqrt 3) * L = Real.sqrt ((2 - Real.sqrt 3) * L ^ 2) := by
        rw [Real.sqrt_mul h2m3_pos.le, Real.sqrt_sq hL.le]
      _ ≤ Real.sqrt (Complex.normSq (g4nChart L θ (Real.pi / 3) χ i - g4nChart L θ (Real.pi / 3) χ j)) :=
        Real.sqrt_le_sqrt h1
  · intro θ
    have hsep := (g4nChart_pairwise_sq_separations L θ (Real.pi / 3) Real.pi).1
    rw [hsin_pi3, Real.cos_pi] at hsep
    rw [Complex.norm_def, hsep]
    have halg : 2 * L ^ 2 * (1 + Real.sqrt 3 / 2 * -1) = (2 - Real.sqrt 3) * L ^ 2 := by ring
    rw [halg, Real.sqrt_mul h2m3_pos.le, Real.sqrt_sq hL.le]

/-- Exact `NEG-W2` & `NEG-W25` counterexample on the unrotated `WP 030` chart. -/
theorem wp030_chart_binary_collision_and_sign_reversal (L θ : ℝ) :
    (wp030Chart L θ (Real.pi / 3) 0 1 = wp030Chart L θ (Real.pi / 3) 0 2) ∧
    (wp030Chart L θ (Real.pi / 3) Real.pi 0 = wp030Chart L θ (Real.pi / 3) Real.pi 2) ∧
    (∀ a : Fin 3,
      wp030Chart L (θ - Real.pi / 2) (Real.pi / 3) (2 * Real.pi) a =
        Complex.I * wp030Chart L θ (Real.pi / 3) 0 a) := by
  have hcos6 : Real.cos (Real.pi / 3 / 2) = Real.sqrt 3 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.cos_pi_div_six]
  have hsin6 : Real.sin (Real.pi / 3 / 2) = 1 / 2 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hrt6 : (Real.sqrt 6 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) := by
    exact_mod_cast (by rw [← Real.sqrt_mul (by norm_num)]; norm_num : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3)
  have h3ne : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast sqrt3_r_ne
  have h3sq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [wp030Chart, jacobiToRho]
    rw [hcos6, hsin6, hrt6]
    have hz : (0 : ℝ) / 2 = 0 := by norm_num
    rw [hz, add_zero, sub_zero]
    field_simp [sqrt2_c_ne, h3ne]
    push_cast
    ring_nf
    rw [h3sq]
    ring
  · dsimp only [wp030Chart, jacobiToRho]
    rw [hcos6, hsin6, hrt6]
    have he_p : Complex.exp (Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I * Complex.exp (Complex.I * (θ : ℂ)) := by
      have : Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      ring
    have he_m : Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ)) =
        -Complex.I * Complex.exp (Complex.I * (θ : ℂ)) := by
      have : Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + (-(Real.pi / 2) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      ring
    rw [he_p, he_m]
    field_simp [sqrt2_c_ne, h3ne]
    push_cast
    ring_nf
    rw [h3sq]
    ring
  · intro a
    have he_p : Complex.exp (Complex.I * (((θ - Real.pi / 2) + (2 * Real.pi) / 2 : ℝ) : ℂ)) =
        Complex.I * Complex.exp (Complex.I * ((θ + 0 / 2 : ℝ) : ℂ)) := by
      have : Complex.I * (((θ - Real.pi / 2) + (2 * Real.pi) / 2 : ℝ) : ℂ) =
          Complex.I * ((θ + 0 / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      ring
    have he_m : Complex.exp (Complex.I * (((θ - Real.pi / 2) - (2 * Real.pi) / 2 : ℝ) : ℂ)) =
        Complex.I * Complex.exp (Complex.I * ((θ - 0 / 2 : ℝ) : ℂ)) := by
      have : Complex.I * (((θ - Real.pi / 2) - (2 * Real.pi) / 2 : ℝ) : ℂ) =
          Complex.I * ((θ - 0 / 2 : ℝ) : ℂ) + (Real.pi / 2 : ℂ) * Complex.I - (2 * Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one,
        mul_one, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      ring
    match a with
    | ⟨0, _⟩ => dsimp only [wp030Chart, jacobiToRho]; rw [he_p, he_m]; ring
    | ⟨1, _⟩ => dsimp only [wp030Chart, jacobiToRho]; rw [he_p, he_m]; ring
    | ⟨2, _⟩ => dsimp only [wp030Chart, jacobiToRho]; rw [he_m]; ring

end MorpheusHS1.HopfHolonomy

end
