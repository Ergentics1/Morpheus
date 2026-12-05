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

/-- Dynamical Theorem G1 (general zero-angular-momentum Hopf kinetic-energy law, `NEG-E19`/`NEG-E20`):
    for ANY differentiable shape-sphere trajectory `t ↦ (θ(t), β(t), χ(t))` in `g4nChart`:
      1. The planar complex mass-quadrupole moment `∑_a m ρ_a² = I₀ q exp(2 i θ)` depends ONLY
         on quadrupole amplitude `q = sin β` and principal-axis angle `θ` (completely independent
         of shape-sphere longitude `χ`).
      2. Zero internal angular momentum `Im(w_+^* w_+' + w_-^* w_-') = 0` is equivalent to
         `χ' = -2 θ' / cos β`. In particular, a truly fixed shape-sphere position (`β' = 0` and
         `χ' = 0`) forces `θ' = 0` (zero-spin rigidity: a rigid triangle cannot rotate).
      3. Unconditionally under zero internal angular momentum,
         `K_int = (1/2) I₀ (q'² / (4(1 - q²)) + θ'² q² / (1 - q²))`.
      4. Rotating the quadrupole principal axis at rate `θ' = Ω ≠ 0` at fixed quadrupole amplitude
         / constant shape-sphere latitude (`β' = 0`, `q' = 0`) under zero spin NECESSARILY drives
         internal constant-latitude circulation `χ' = -2 Ω / cos β ≠ 0` and incurs exact kinetic
         energy `K_int / ((1/2) I₀ Ω²) = q² / (1 - q²)`, while every zero-spin trajectory with
         `|θ'| ≥ |Ω| > 0` obeys `K_int / ((1/2) I₀ Ω²) ≥ q² / (1 - q²)`. -/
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
  intro m I0 wp wm wp' wm' q q' z ρ z' ρ' K_int
  have hhalf : HasDerivAt (fun u => β u / 2) (β' / 2) t := hβ.div_const 2
  have hph1 : HasDerivAt (fun u => ((θ u + χ u / 2 : ℝ) : ℂ)) ((θ' + χ' / 2 : ℝ) : ℂ) t :=
    (hθ.fun_add (hχ.div_const 2)).ofReal_comp
  have hph2 : HasDerivAt (fun u => ((θ u - χ u / 2 : ℝ) : ℂ)) ((θ' - χ' / 2 : ℝ) : ℂ) t :=
    (hθ.fun_sub (hχ.div_const 2)).ofReal_comp
  have hwp : HasDerivAt wp wp' t := by
    have ha : HasDerivAt (fun u => ((Real.sqrt 2 * L * Real.cos (β u / 2) : ℝ) : ℂ))
        ((Real.sqrt 2 * L * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) t :=
      ((hhalf.cos).const_mul (Real.sqrt 2 * L)).ofReal_comp
    have hb : HasDerivAt (fun u => Complex.exp (Complex.I * ((θ u + χ u / 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) * (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ))) t := by
      simpa [mul_comm] using (hph1.const_mul Complex.I).cexp
    convert ha.fun_mul hb using 1
    dsimp only [wp', wp]; ring
  have hwm : HasDerivAt wm wm' t := by
    have ha : HasDerivAt (fun u => ((Real.sqrt 2 * L * Real.sin (β u / 2) : ℝ) : ℂ))
        ((Real.sqrt 2 * L * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) t :=
      ((hhalf.sin).const_mul (Real.sqrt 2 * L)).ofReal_comp
    have hb : HasDerivAt (fun u => Complex.exp (Complex.I * ((θ u - χ u / 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) * (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ))) t := by
      simpa [mul_comm] using (hph2.const_mul Complex.I).cexp
    convert ha.fun_mul hb using 1
    dsimp only [wm', wm]; ring
  have hq : HasDerivAt q q' t := hβ.sin
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hquad : (∑ a : Fin 3, (m : ℂ) * (ρ a) ^ 2) =
      ((I0 * q t : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ t : ℝ) : ℂ)) := by
    have hsum_rho : (∑ a : Fin 3, (ρ a) ^ 2) = 2 * wp t * wm t :=
      (chiral_hopf_unitary_and_sphere (wp t) (wm t)).2.2.2.2.1
    have hsum_m : (∑ a : Fin 3, (m : ℂ) * (ρ a) ^ 2) = (m : ℂ) * (2 * wp t * wm t) := by
      rw [← Finset.mul_sum, hsum_rho]
    rw [hsum_m]
    have hexp_mul :
        Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * θ t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsin_double : 2 * Real.sin (β t / 2) * Real.cos (β t / 2) = Real.sin (β t) := by
      have := Real.sin_two_mul (β t / 2)
      rw [show 2 * (β t / 2) = β t by ring] at this
      linarith
    dsimp only [wp, wm, m, I0, q]
    calc
      (((M / 3 : ℝ) : ℂ) *
        (2 * (((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
          (((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)))))
        = (((M / 3 : ℝ) * (Real.sqrt 2) ^ 2 * L ^ 2 *
            (2 * Real.sin (β t / 2) * Real.cos (β t / 2)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) := by
            push_cast; ring
      _ = (((2 / 3 : ℝ) * M * L ^ 2 * Real.sin (β t) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * θ t : ℝ) : ℂ)) := by
            rw [hsqrt2_sq, hsin_double, hexp_mul]; push_cast; ring
  have hunit := chiral_hopf_unitary_and_sphere wp' wm'
  have he1 : Complex.normSq (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) = 1 := by
    rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have he2 : Complex.normSq (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) = 1 := by
    rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have he1c : starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, he1]; norm_num
  have he2c : starRingEnd ℂ (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) = 1 := by
    rw [mul_comm, Complex.mul_conj, he2]; norm_num
  have hcos_half : (Real.cos (β t / 2)) ^ 2 - (Real.sin (β t / 2)) ^ 2 = Real.cos (β t) := by
    have := Real.cos_two_mul (β t / 2)
    have hsc := Real.cos_sq_add_sin_sq (β t / 2)
    rw [show 2 * (β t / 2) = β t by ring] at this
    linarith
  have hsc_half : (Real.cos (β t / 2)) ^ 2 + (Real.sin (β t / 2)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (β t / 2)
  have hL_im : (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im =
      2 * L ^ 2 * (θ' + (1 / 2 : ℝ) * Real.cos (β t) * χ') := by
    have h1 : starRingEnd ℂ (wp t) * wp' =
        ((2 * L ^ 2 * Real.cos (β t / 2) * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) +
        ((2 * L ^ 2 * (Real.cos (β t / 2)) ^ 2 : ℝ) : ℂ) * (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ)) := by
      dsimp only [wp', wp]
      rw [mul_add, map_mul, Complex.conj_ofReal]
      have ha :
          ((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
            (((Real.sqrt 2 * L * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) =
          ((2 * L ^ 2 * Real.cos (β t / 2) * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) := by
        calc
          _ = ((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
                ((Real.sqrt 2 * L * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) *
                (starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
                  Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) := by ring
          _ = (((Real.sqrt 2) ^ 2 * L ^ 2 * Real.cos (β t / 2) * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) := by
                rw [he1c, mul_one]; push_cast; ring
          _ = _ := by rw [hsqrt2_sq]
      have hb :
          ((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
            (((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) *
              (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ))) =
          ((2 * L ^ 2 * (Real.cos (β t / 2)) ^ 2 : ℝ) : ℂ) * (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ)) := by
        calc
          _ = ((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
                ((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) *
                (starRingEnd ℂ (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
                  Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) *
                (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ)) := by ring
          _ = (((Real.sqrt 2) ^ 2 * L ^ 2 * (Real.cos (β t / 2)) ^ 2 : ℝ) : ℂ) *
                (Complex.I * ((θ' + χ' / 2 : ℝ) : ℂ)) := by
                rw [he1c, mul_one]; push_cast; ring
          _ = _ := by rw [hsqrt2_sq]
      rw [ha, hb]
    have h2 : starRingEnd ℂ (wm t) * wm' =
        ((2 * L ^ 2 * Real.sin (β t / 2) * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) +
        ((2 * L ^ 2 * (Real.sin (β t / 2)) ^ 2 : ℝ) : ℂ) * (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ)) := by
      dsimp only [wm', wm]
      rw [mul_add, map_mul, Complex.conj_ofReal]
      have ha :
          ((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) *
            (((Real.sqrt 2 * L * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) =
          ((2 * L ^ 2 * Real.sin (β t / 2) * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) := by
        calc
          _ = ((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
                ((Real.sqrt 2 * L * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) *
                (starRingEnd ℂ (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) *
                  Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) := by ring
          _ = (((Real.sqrt 2) ^ 2 * L ^ 2 * Real.sin (β t / 2) * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) := by
                rw [he2c, mul_one]; push_cast; ring
          _ = _ := by rw [hsqrt2_sq]
      have hb :
          ((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
            starRingEnd ℂ (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) *
            (((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) *
              (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ))) =
          ((2 * L ^ 2 * (Real.sin (β t / 2)) ^ 2 : ℝ) : ℂ) * (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ)) := by
        calc
          _ = ((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
                ((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) *
                (starRingEnd ℂ (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) *
                  Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) *
                (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ)) := by ring
          _ = (((Real.sqrt 2) ^ 2 * L ^ 2 * (Real.sin (β t / 2)) ^ 2 : ℝ) : ℂ) *
                (Complex.I * ((θ' - χ' / 2 : ℝ) : ℂ)) := by
                rw [he2c, mul_one]; push_cast; ring
          _ = _ := by rw [hsqrt2_sq]
      rw [ha, hb]
    rw [h1, h2]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero, one_mul,
      mul_zero]
    linear_combination 2 * L ^ 2 * θ' * hsc_half + L ^ 2 * χ' * hcos_half
  have h2L2_ne : 2 * L ^ 2 ≠ 0 := by positivity
  have hiff1 : (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 ↔
      θ' + (1 / 2 : ℝ) * Real.cos (β t) * χ' = 0 := by
    rw [hL_im, mul_eq_zero]
    exact ⟨fun h => h.resolve_left h2L2_ne, fun h => Or.inr h⟩
  have hiff2 : (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 ↔
      χ' = -(2 * θ') / Real.cos (β t) := by
    rw [hiff1, eq_div_iff hcos]
    constructor <;> intro h <;> linarith
  have hrigidity : (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 →
      β' = 0 → χ' = 0 → θ' = 0 := by
    intro hzero _ hχ0
    have h1 := hiff1.mp hzero
    rw [hχ0] at h1
    linarith
  have hnorm_sum : Complex.normSq wp' + Complex.normSq wm' =
      2 * L ^ 2 * (β' ^ 2 / 4 + θ' ^ 2 + χ' ^ 2 / 4 + Real.cos (β t) * θ' * χ') := by
    have hwp_fac : wp' =
        (((Real.sqrt 2 * L * (-Real.sin (β t / 2) * (β' / 2)) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt 2 * L * Real.cos (β t / 2) * (θ' + χ' / 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) := by
      dsimp only [wp', wp]; push_cast; ring
    have hwm_fac : wm' =
        (((Real.sqrt 2 * L * (Real.cos (β t / 2) * (β' / 2)) : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt 2 * L * Real.sin (β t / 2) * (θ' - χ' / 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) := by
      dsimp only [wm', wm]; push_cast; ring
    have hn1 : Complex.normSq wp' =
        2 * L ^ 2 * ((Real.sin (β t / 2)) ^ 2 * (β' / 2) ^ 2 +
          (Real.cos (β t / 2)) ^ 2 * (θ' + χ' / 2) ^ 2) := by
      rw [hwp_fac, map_mul, he1, mul_one, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, add_zero, one_mul, mul_zero]
      ring_nf; rw [hsqrt2_sq]; ring
    have hn2 : Complex.normSq wm' =
        2 * L ^ 2 * ((Real.cos (β t / 2)) ^ 2 * (β' / 2) ^ 2 +
          (Real.sin (β t / 2)) ^ 2 * (θ' - χ' / 2) ^ 2) := by
      rw [hwm_fac, map_mul, he2, mul_one, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        zero_mul, sub_zero, add_zero, one_mul, mul_zero]
      ring_nf; rw [hsqrt2_sq]; ring
    rw [hn1, hn2]
    linear_combination
      2 * L ^ 2 * ((β' / 2) ^ 2 + θ' ^ 2 + (χ' / 2) ^ 2) * hsc_half +
      2 * L ^ 2 * θ' * χ' * hcos_half
  have h1q : 1 - (q t) ^ 2 = (Real.cos (β t)) ^ 2 := by
    dsimp only [q]
    linarith [Real.sin_sq_add_cos_sq (β t)]
  have hK_general : (starRingEnd ℂ (wp t) * wp' + starRingEnd ℂ (wm t) * wm').im = 0 →
      K_int = (1 / 2 : ℝ) * I0 *
        (q' ^ 2 / (4 * (1 - (q t) ^ 2)) + θ' ^ 2 * ((q t) ^ 2 / (1 - (q t) ^ 2))) := by
    intro hzero
    have hχ' : χ' = -(2 * θ') / Real.cos (β t) := hiff2.mp hzero
    dsimp only [K_int, m, I0]
    rw [hnorm_sum, hχ', h1q]
    dsimp only [q, q']
    have hsin_sq : (Real.sin (β t)) ^ 2 = 1 - (Real.cos (β t)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (β t)]
    rw [hsin_sq]
    field_simp [hcos]
    ring
  have hI0_pos : 0 < I0 := by dsimp only [I0]; positivity
  refine ⟨hwp, hwm, hq, hquad, hunit.2.2.1, hunit.2.2.2.1, hiff1, hiff2, hrigidity, hK_general, ?_, ?_⟩
  · intro hzero hβ0 Ω hΩ hθΩ
    have hχ_eq : χ' = -(2 * Ω) / Real.cos (β t) := by
      have h := hiff2.mp hzero
      rwa [hθΩ] at h
    have hχ_ne : χ' ≠ 0 := by
      rw [hχ_eq]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hΩ)) hcos
    refine ⟨hχ_eq, hχ_ne, ?_⟩
    rw [hK_general hzero]
    dsimp only [q']
    rw [hβ0, hθΩ]
    field_simp [hI0_pos.ne', hΩ]
    ring
  · intro hzero Ω hΩ hle
    rw [hK_general hzero]
    have h1q_pos : 0 < 1 - (q t) ^ 2 := by rw [h1q]; positivity
    have hterm1_nn : 0 ≤ q' ^ 2 / (4 * (1 - (q t) ^ 2)) := by positivity
    have hsq_le : Ω ^ 2 ≤ θ' ^ 2 := sq_le_sq.mpr hle
    have hfac_pos : 0 < (1 / 2 : ℝ) * I0 * Ω ^ 2 := by positivity
    rw [le_div_iff₀ hfac_pos]
    have hq_wall_nn : 0 ≤ (q t) ^ 2 / (1 - (q t) ^ 2) := by positivity
    calc
      (q t) ^ 2 / (1 - (q t) ^ 2) * ((1 / 2 : ℝ) * I0 * Ω ^ 2)
        = (1 / 2 : ℝ) * I0 * (Ω ^ 2 * ((q t) ^ 2 / (1 - (q t) ^ 2))) := by ring
      _ ≤ (1 / 2 : ℝ) * I0 *
            (q' ^ 2 / (4 * (1 - (q t) ^ 2)) + θ' ^ 2 * ((q t) ^ 2 / (1 - (q t) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hmul : Ω ^ 2 * ((q t) ^ 2 / (1 - (q t) ^ 2)) ≤
              θ' ^ 2 * ((q t) ^ 2 / (1 - (q t) ^ 2)) :=
            mul_le_mul_of_nonneg_right hsq_le hq_wall_nn
          linarith

end MorpheusHS1.KineticWallG1

end
