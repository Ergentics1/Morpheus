module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic
public import MorpheusHS1.HopfHolonomy

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Theorem G1 Iso-Inertial Kinetic-Energy Wall & Correspondence K4

Formalizes Theorem 3.3 (`thm:G1`) and Morpheus Correspondence Kernel `K4` (`C-6`) over canonical
`ℝ` and `ℂ` types:
  1. Exact `HasDerivAt` meridian kinetic energy `K_int(t) = (1/2) I_0 (ϑ'(t)/2)²` and chain-rule
     quotient `K_int / ((1/2) I_0 Ω²) = q'(t)² / (4 Ω² (1 - q(t)²))`.
  2. Peak kinetic-energy wall `q² / (1 - q²)`, exact anchor values at `q = 1/2, 1/√2, 17/20, 19/20`,
     Core Thesis Correspondence Principle bound `0 ≤ q²/(1 - q²) - q² ≤ (4/3) q⁴` on `[0, 1/2]`,
     and exact blowup `Tendsto (fun q => q² / (1 - q²)) (nhdsWithin 1 (Iio 1)) atTop`.
  3. Exact per-mass arm-radius identity `‖ρ_a‖² = (2/3) L² (1 - sin β cos(χ + ψ_a))`, sharp
     envelope `‖ρ_a‖ ≤ L √((2/3)(1 + q))` with attainment, and boom-span cap `r_max(q) ≤ L ↔ q ≤ 1/2`.
-/

namespace MorpheusHS1.KineticWallG1

open scoped BigOperators
open MorpheusHS1.HopfHolonomy

/-- Exact `HasDerivAt` meridian internal kinetic energy `K_int(t) = (1/2) I_0 (ϑ'/2)²` and
    chain-rule ratio `K_int(t) / ((1/2) I_0 Ω²) = q'² / (4 Ω² (1 - q²))` where `q = sin ϑ`. -/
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
  intro m I0 wp wm wp' wm' q q' z' ρ' K_int
  have hhalf : HasDerivAt (fun u => ϑ u / 2) (ϑ' / 2) t := hϑ.div_const 2
  have hwp : HasDerivAt wp wp' t := by
    have hr : HasDerivAt (fun u => Real.sqrt 2 * L * Real.cos (ϑ u / 2))
        (Real.sqrt 2 * L * (-Real.sin (ϑ t / 2) * (ϑ' / 2))) t :=
      (hhalf.cos).const_mul (Real.sqrt 2 * L)
    exact (hr.ofReal_comp).mul_const _
  have hwm : HasDerivAt wm wm' t := by
    have hr : HasDerivAt (fun u => Real.sqrt 2 * L * Real.sin (ϑ u / 2))
        (Real.sqrt 2 * L * (Real.cos (ϑ t / 2) * (ϑ' / 2))) t :=
      (hhalf.sin).const_mul (Real.sqrt 2 * L)
    exact (hr.ofReal_comp).mul_const _
  have hq : HasDerivAt q q' t := hϑ.sin
  have hunit := chiral_hopf_unitary_and_sphere wp' wm'
  have hK : K_int = (1 / 2 : ℝ) * I0 * (ϑ' / 2) ^ 2 := by
    have hn1 : Complex.normSq wp' = 2 * L ^ 2 * (Real.sin (ϑ t / 2)) ^ 2 * (ϑ' / 2) ^ 2 := by
      dsimp only [wp']
      rw [map_mul, Complex.normSq_ofReal]
      have he : Complex.normSq (Complex.exp (Complex.I * ((θ + φ / 2 : ℝ) : ℂ))) = 1 := by
        rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [he, mul_one]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hn2 : Complex.normSq wm' = 2 * L ^ 2 * (Real.cos (ϑ t / 2)) ^ 2 * (ϑ' / 2) ^ 2 := by
      dsimp only [wm']
      rw [map_mul, Complex.normSq_ofReal]
      have he : Complex.normSq (Complex.exp (Complex.I * ((θ - φ / 2 : ℝ) : ℂ))) = 1 := by
        rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
      rw [he, mul_one]
      ring_nf
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have hsc := Real.sin_sq_add_cos_sq (ϑ t / 2)
    dsimp only [K_int, m, I0]
    rw [hn1, hn2]
    linear_combination (1 / 3 : ℝ) * M * L ^ 2 * (ϑ' / 2) ^ 2 * hsc
  have hrat : K_int / ((1 / 2 : ℝ) * I0 * Ω ^ 2) = q' ^ 2 / (4 * Ω ^ 2 * (1 - (q t) ^ 2)) := by
    rw [hK]
    have hI0_ne : I0 ≠ 0 := by
      dsimp only [I0]
      positivity
    have h1q : 1 - (q t) ^ 2 = (Real.cos (ϑ t)) ^ 2 := by
      dsimp only [q]
      linarith [Real.sin_sq_add_cos_sq (ϑ t)]
    rw [h1q]
    dsimp only [q']
    field_simp [hI0_ne, hΩ, hcos]
    ring
  exact ⟨hwp, hwm, hq, hunit.2.2.1, hunit.2.2.2.1, hK, hrat⟩

/-- Peak Theorem G1 ratio `q² / (1 - q²)`, exact anchors (`q = 1/2, 1/√2, 17/20, 19/20`),
    Core Thesis Correspondence Principle bound (`K4` / `C-6`) `0 ≤ q²/(1 - q²) - q² ≤ (4/3) q⁴`
    for `q ∈ [0, 1/2]`, and exact divergence as `q → 1⁻`. -/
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q Ω hΩ h1q
    field_simp [hΩ, h1q]
    ring
  · refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h2]; norm_num
  · intro q hq0 hqhalf
    have hq2_le : q ^ 2 ≤ 1 / 4 := by nlinarith
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - q ^ 2 := by linarith
    have hden_pos : 0 < 1 - q ^ 2 := by linarith
    have hdiff : q ^ 2 / (1 - q ^ 2) - q ^ 2 = q ^ 4 / (1 - q ^ 2) := by
      field_simp [hden_pos.ne']
      ring
    rw [hdiff]
    refine ⟨div_nonneg (by positivity) hden_pos.le, ?_⟩
    rw [div_le_iff₀ hden_pos]
    have hq4_nn : 0 ≤ q ^ 4 := by positivity
    nlinarith
  · rw [Filter.tendsto_atTop]
    intro B
    set M : ℝ := max B 1
    set δ : ℝ := min (1 / 2) (1 / (8 * M))
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with q hq
    have hq_gt_half : 1 / 2 < q := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hq.1]
    have h1mq_pos : 0 < 1 - q := by linarith [hq.2]
    have h1mq_lt : 1 - q < 1 / (8 * M) := by
      have : δ ≤ 1 / (8 * M) := min_le_right _ _
      linarith [hq.1]
    have h1pq_lt : 1 + q < 2 := by linarith [hq.2]
    have hden_pos : 0 < 1 - q ^ 2 := by nlinarith [hq.2, hq_gt_half]
    have hden_lt : 1 - q ^ 2 < 1 / (4 * M) := by
      have hfac : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
      rw [hfac]
      calc
        (1 - q) * (1 + q) < (1 / (8 * M)) * 2 := by nlinarith
        _ = 1 / (4 * M) := by field_simp [hM_pos.ne']; ring
    have hq2_gt : 1 / 4 < q ^ 2 := by nlinarith
    have hBM : B ≤ M := le_max_left B 1
    rw [le_div_iff₀ hden_pos]
    calc
      B * (1 - q ^ 2) ≤ M * (1 - q ^ 2) := mul_le_mul_of_nonneg_right hBM hden_pos.le
      _ ≤ M * (1 / (4 * M)) := mul_le_mul_of_nonneg_left hden_lt.le hM_pos.le
      _ = 1 / 4 := by field_simp [hM_pos.ne']
      _ ≤ q ^ 2 := hq2_gt.le

/-- Exact per-mass squared radius identities, sharp arm-radius envelope
    `r_max(q) = L √((2/3)(1 + q))` with attainment, and boom-span cap `r_max(q) ≤ L ↔ q ≤ 1/2`. -/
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
  have hrad : ∀ θ β χ : ℝ,
      let ρ := g4nChart L θ β χ
      Complex.normSq (ρ 0) = (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos (χ + 2 * Real.pi / 3)) ∧
      Complex.normSq (ρ 1) = (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos (χ - 2 * Real.pi / 3)) ∧
      Complex.normSq (ρ 2) = (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos χ) := by
    intro θ β χ ρ
    have hsep := g4nChart_pairwise_sq_separations L θ β χ
    have hcom : ρ 0 + ρ 1 + ρ 2 = 0 := by
      have := (chiral_hopf_unitary_and_sphere
        (((Real.sqrt 2 * L * Real.cos (β / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ + χ / 2 : ℝ) : ℂ)))
        (((Real.sqrt 2 * L * Real.sin (β / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ - χ / 2 : ℝ) : ℂ)))).2.1
      simpa [Fin.sum_univ_three, ρ, g4nChart] using this
    have hpara : ∀ u v w : ℂ, u + v + w = 0 →
        9 * Complex.normSq u =
          2 * Complex.normSq (u - v) + 2 * Complex.normSq (u - w) - Complex.normSq (v - w) := by
      intro u v w h0
      have hre : u.re + v.re + w.re = 0 := by
        simpa [Complex.add_re] using congrArg Complex.re h0
      have him : u.im + v.im + w.im = 0 := by
        simpa [Complex.add_im] using congrArg Complex.im h0
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      linear_combination (5 * u.re - v.re - w.re) * hre + (5 * u.im - v.im - w.im) * him
    have hcos_sum : Real.cos χ + Real.cos (χ + 2 * Real.pi / 3) + Real.cos (χ - 2 * Real.pi / 3) = 0 := by
      rw [Real.cos_add, Real.cos_sub]
      have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      rw [hc]; ring
    have hns_sym : ∀ u v : ℂ, Complex.normSq (u - v) = Complex.normSq (v - u) := by
      intro u v; rw [← Complex.normSq_neg, neg_sub]
    have h0 := hpara (ρ 0) (ρ 1) (ρ 2) hcom
    have h1 := hpara (ρ 1) (ρ 2) (ρ 0) (by linear_combination hcom)
    have h2 := hpara (ρ 2) (ρ 0) (ρ 1) (by linear_combination hcom)
    rw [hsep.1, hns_sym (ρ 0) (ρ 2), hsep.2.2, hsep.2.1] at h0
    rw [hsep.2.1, hns_sym (ρ 1) (ρ 0), hsep.1, hsep.2.2] at h1
    rw [hsep.2.2, hns_sym (ρ 2) (ρ 1), hsep.2.1, hsep.1] at h2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (1 / 9 : ℝ) * h0 + (4 / 9 : ℝ) * L ^ 2 * Real.sin β * hcos_sum
    · linear_combination (1 / 9 : ℝ) * h1 + (4 / 9 : ℝ) * L ^ 2 * Real.sin β * hcos_sum
    · linear_combination (1 / 9 : ℝ) * h2 + (4 / 9 : ℝ) * L ^ 2 * Real.sin β * hcos_sum
  refine ⟨hrad, ?_, ?_, ?_, ?_⟩
  · intro θ β χ hsb a
    have hr := hrad θ β χ
    have hge : ∀ ψ : ℝ, (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * Real.cos ψ) ≤
        (2 / 3 : ℝ) * L ^ 2 * (1 + Real.sin β) := by
      intro ψ
      have h1 : 0 ≤ (2 / 3 : ℝ) * L ^ 2 * (Real.sin β * (1 + Real.cos ψ)) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L))
          (mul_nonneg hsb (by linarith [Real.neg_one_le_cos ψ]))
      linarith
    have hsq : Complex.normSq (g4nChart L θ β χ a) ≤ (2 / 3 : ℝ) * L ^ 2 * (1 + Real.sin β) := by
      fin_cases a
      · exact hr.1.symm ▸ hge (χ + 2 * Real.pi / 3)
      · exact hr.2.1.symm ▸ hge (χ - 2 * Real.pi / 3)
      · exact hr.2.2.symm ▸ hge χ
    rw [Complex.norm_def]
    calc
      Real.sqrt (Complex.normSq (g4nChart L θ β χ a))
        ≤ Real.sqrt ((2 / 3 : ℝ) * L ^ 2 * (1 + Real.sin β)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (L ^ 2 * ((2 / 3 : ℝ) * (1 + Real.sin β))) := by ring_nf
      _ = L * Real.sqrt ((2 / 3 : ℝ) * (1 + Real.sin β)) := by
            rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  · intro θ β _hsb
    have hr := (hrad θ β Real.pi).2.2
    rw [Real.cos_pi] at hr
    rw [Complex.norm_def, hr]
    have halg : (2 / 3 : ℝ) * L ^ 2 * (1 - Real.sin β * -1) =
        L ^ 2 * ((2 / 3 : ℝ) * (1 + Real.sin β)) := by ring
    rw [halg, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  · intro q hq0 _hq1
    have hnn : 0 ≤ (2 / 3 : ℝ) * (1 + q) := by linarith
    constructor
    · intro hle
      have h1 : Real.sqrt ((2 / 3 : ℝ) * (1 + q)) ≤ 1 := by
        have : L * Real.sqrt ((2 / 3 : ℝ) * (1 + q)) ≤ L * 1 := by linarith
        exact le_of_mul_le_mul_left this hL
      have hsq : (2 / 3 : ℝ) * (1 + q) ≤ 1 := by
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
        rw [Real.mul_self_sqrt hnn] at this
        linarith
      linarith
    · intro hqhalf
      have hsq : (2 / 3 : ℝ) * (1 + q) ≤ 1 := by linarith
      have h1 : Real.sqrt ((2 / 3 : ℝ) * (1 + q)) ≤ 1 := by
        calc
          Real.sqrt ((2 / 3 : ℝ) * (1 + q)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
          _ = 1 := Real.sqrt_one
      nlinarith
  · constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end MorpheusHS1.KineticWallG1

end
