module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Theorem G4 Universal Electrical Heat Wall & Mechanical-Hub Bypass
-/

namespace MorpheusHS1.MechanicalHubG4

open scoped BigOperators

/-- Universal eccentricity factor `h_G4(e) = (1 + e)^(9/2) / ((3 e + e³) (1 - e)^(3/2))`. -/
noncomputable def hG4 (e : ℝ) : ℝ :=
  (Real.sqrt (1 + e)) ^ 9 / ((3 * e + e ^ 3) * (Real.sqrt (1 - e)) ^ 3)

/-- Monotone cubic derivative factor `q_G4(e) = 2 e³ - 3 e² + 6 e - 1`. -/
noncomputable def qG4 (e : ℝ) : ℝ :=
  2 * e ^ 3 - 3 * e ^ 2 + 6 * e - 1

private lemma sqrt_cube (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ 3) = (Real.sqrt x) ^ 3 := by
  rw [show x ^ 3 = x ^ 2 * x by ring, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx,
    show (Real.sqrt x) ^ 3 = (Real.sqrt x) ^ 2 * Real.sqrt x by ring, Real.sq_sqrt hx]

/-- Universal Theorem G4 dimensional cancellation: for ANY `I0, μ, r_p, k, f > 0` and
    `e, q ∈ (0, 1)`, ALL dimensional parameters (`I0, μ, r_p`) AND `π` cancel identically. -/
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
  intro a p T_orb Ω_max ω_spin P_circ P_heat P_orb
  have h1me : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have h3e : 0 < 3 * e + e ^ 3 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq1q : 0 < (Real.sqrt (1 - q ^ 2)) ^ 3 := pow_pos (Real.sqrt_pos.mpr h1mq2) 3
  have hsqrt_a3 : Real.sqrt (a ^ 3 / μ) = (Real.sqrt r_p) ^ 3 / ((Real.sqrt (1 - e)) ^ 3 * Real.sqrt μ) := by
    dsimp only [a]
    rw [div_pow, div_div, Real.sqrt_div (pow_nonneg hrp.le 3), Real.sqrt_mul (pow_nonneg h1me.le 3),
      sqrt_cube r_p hrp.le, sqrt_cube (1 - e) h1me.le]
  have hsqrt_mup : (Real.sqrt (μ * p)) ^ 3 = (Real.sqrt μ) ^ 3 * (Real.sqrt r_p) ^ 3 * (Real.sqrt (1 + e)) ^ 3 := by
    dsimp only [p]
    rw [Real.sqrt_mul hμ.le, Real.sqrt_mul hrp.le, mul_pow, mul_pow]
    ring
  set srp := Real.sqrt r_p
  set sμ := Real.sqrt μ
  set s1pe := Real.sqrt (1 + e)
  set s1me := Real.sqrt (1 - e)
  have hsrp_ne : srp ≠ 0 := (Real.sqrt_pos.mpr hrp).ne'
  have hsμ_ne : sμ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hs1me_ne : s1me ≠ 0 := (Real.sqrt_pos.mpr h1me).ne'
  have hs1pe_ne : s1pe ≠ 0 := (Real.sqrt_pos.mpr h1pe).ne'
  have hrp_eq : r_p = srp ^ 2 := (Real.sq_sqrt hrp.le).symm
  have hμ_eq : μ = sμ ^ 2 := (Real.sq_sqrt hμ.le).symm
  have h1pe_eq : 1 + e = s1pe ^ 2 := (Real.sq_sqrt h1pe.le).symm
  dsimp only [P_heat, P_circ, P_orb, ω_spin, Ω_max, T_orb, hG4]
  rw [mul_pow, div_pow, hsqrt_mup, hsqrt_a3]
  have hp3 : p ^ 3 = srp ^ 6 * s1pe ^ 6 := by
    dsimp only [p]
    rw [hrp_eq, h1pe_eq]; ring
  rw [hp3]
  change f * (q / (Real.pi * Real.sqrt (1 - q ^ 2) ^ 3) * I0 *
      (k ^ 3 * (sμ ^ 3 * srp ^ 3 * s1pe ^ 3 / (r_p ^ 2) ^ 3))) /
    (q * (3 * μ * I0 * (3 * e + e ^ 3) / (srp ^ 6 * s1pe ^ 6 *
      (2 * Real.pi * (srp ^ 3 / (s1me ^ 3 * sμ)))))) =
    2 * k ^ 3 * f / 3 * (s1pe ^ 9 / ((3 * e + e ^ 3) * s1me ^ 3)) / Real.sqrt (1 - q ^ 2) ^ 3
  rw [hrp_eq, hμ_eq]
  field_simp [hI0.ne', hq0.ne', hpi.ne', hsq1q.ne', h3e.ne', hsrp_ne, hsμ_ne, hs1me_ne, hs1pe_ne]

/-- Exact closed-form Theorem G4 algebraic irrationals at `k = 2, f_elec = 37/110, e = 1/4`,
    certified numerical intervals, exact `740/33` mechanical-hub reduction factor,
    and exact centrifugal energy invariance. -/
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
  have hsq5 : Real.sqrt (1 + (1 / 4 : ℝ)) = Real.sqrt 5 / 2 := by
    rw [show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3 : Real.sqrt (1 - (1 / 4 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h15 : Real.sqrt 5 * Real.sqrt 3 = Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hc0 : (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 (1 / 4) = 37000 * Real.sqrt 15 / 14553 := by
    dsimp only [hG4]
    rw [hsq5, hsq3]
    have h59 : (Real.sqrt 5 / 2) ^ 9 = 625 * Real.sqrt 5 / 512 := by
      rw [div_pow, show (Real.sqrt 5) ^ 9 = ((Real.sqrt 5) ^ 2) ^ 4 * Real.sqrt 5 by ring, h5_sq]
      ring
    have h33 : (Real.sqrt 3 / 2) ^ 3 = 3 * Real.sqrt 3 / 8 := by
      rw [div_pow, show (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring, h3_sq]
      ring
    rw [h59, h33, ← h15]
    field_simp [h3ne]
    nlinarith [h3_sq]
  have hq50 : (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) ^ 3 =
      296000 * Real.sqrt 5 / 43659 := by
    have hsq34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h33 : (Real.sqrt 3 / 2) ^ 3 = 3 * Real.sqrt 3 / 8 := by
      rw [div_pow, show (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring, h3_sq]
      ring
    rw [hsq34, h33, ← h15]
    field_simp [h3ne]
    ring
  have h15_lo : (98467 / 10000 : ℝ) < 37000 * Real.sqrt 15 / 14553 := by
    have hs : (98467 * 14553 / (10000 * 37000) : ℝ) < Real.sqrt 15 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h15_hi : 37000 * Real.sqrt 15 / 14553 < (98468 / 10000 : ℝ) := by
    have hs : Real.sqrt 15 < (98468 * 14553 / (10000 * 37000) : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have h5_lo : (151601 / 10000 : ℝ) < 296000 * Real.sqrt 5 / 43659 := by
    have hs : (151601 * 43659 / (10000 * 296000) : ℝ) < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h5_hi : 296000 * Real.sqrt 5 / 43659 < (151602 / 10000 : ℝ) := by
    have hs : Real.sqrt 5 < (151602 * 43659 / (10000 * 296000) : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hq80 : (4558 / 100 : ℝ) < (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) ^ 3 ∧
      (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (4 / 5 : ℝ) ^ 2)) ^ 3 < (4559 / 100 : ℝ) := by
    have hsq : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      rw [show (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq, show (3 / 5 : ℝ) ^ 3 = 27 / 125 by norm_num]
    constructor <;> linarith [h15_lo, h15_hi]
  have hq90 : (11889 / 100 : ℝ) < (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (9 / 10 : ℝ) ^ 2)) ^ 3 ∧
      (37000 * Real.sqrt 15 / 14553) / (Real.sqrt (1 - (9 / 10 : ℝ) ^ 2)) ^ 3 < (11890 / 100 : ℝ) := by
    have hsq19 : Real.sqrt (1 - (9 / 10 : ℝ) ^ 2) = Real.sqrt 19 / 10 := by
      rw [show (1 - (9 / 10 : ℝ) ^ 2) = 19 / 100 by norm_num, Real.sqrt_div (by norm_num),
        show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h19_sq : (Real.sqrt 19) ^ 2 = 19 := Real.sq_sqrt (by norm_num)
    have h19_pos : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
    have hden_pos : 0 < (Real.sqrt 19 / 10) ^ 3 := by positivity
    rw [hsq19, lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos]
    have h19_3 : (Real.sqrt 19 / 10) ^ 3 = 19 * Real.sqrt 19 / 1000 := by
      rw [div_pow, show (Real.sqrt 19) ^ 3 = (Real.sqrt 19) ^ 2 * Real.sqrt 19 by ring, h19_sq]
      ring
    rw [h19_3]
    have hlhs_pos : (0 : ℝ) ≤ (11889 / 100) * (19 * Real.sqrt 19 / 1000) := by positivity
    have hmid_pos : (0 : ℝ) ≤ 37000 * Real.sqrt 15 / 14553 := by positivity
    have hrhs_pos : (0 : ℝ) ≤ (11890 / 100) * (19 * Real.sqrt 19 / 1000) := by positivity
    have h15_sq : (Real.sqrt 15) ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    constructor
    · nlinarith [h19_sq, h15_sq, hlhs_pos, hmid_pos]
    · nlinarith [h19_sq, h15_sq, hmid_pos, hrhs_pos]
  refine ⟨by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hc0, ⟨h15_lo, h15_hi⟩,
    hq50, ⟨h5_lo, h5_hi⟩, hq80, hq90, ?_⟩
  intro m ω I0 r hsum
  calc
    ∑ a : Fin 3, (1 / 2 : ℝ) * m * ω ^ 2 * (r a) ^ 2
      = (1 / 2 : ℝ) * ω ^ 2 * (m * ∑ a : Fin 3, (r a) ^ 2) := by
          simp only [Fin.sum_univ_three]; ring
    _ = (1 / 2 : ℝ) * I0 * ω ^ 2 := by rw [hsum]; ring

/-- Universal all-orbit Theorem G4 global minimum (Corollary 6.2):
    over ALL Keplerian eccentricities `e ∈ (0, 1)`, `h_G4(e)` attains a UNIQUE global minimum
    at the unique real root `e_G4* ∈ [0.1810828736, 0.1810828737]` of the strictly increasing
    cubic `2 e³ - 3 e² + 6 e - 1 = 0`, proving `P_heat / P_orb > 9.32` for EVERY `(e, q) ∈ (0, 1)²`! -/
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
  have hdq : ∀ e : ℝ, HasDerivAt qG4 (6 * (e - 1 / 2) ^ 2 + 9 / 2) e := by
    intro e
    have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * e ^ 2)) e := by
      simpa using (hasDerivAt_pow 3 e).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * e)) e := by
      simpa using (hasDerivAt_pow 2 e).const_mul (3 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ => 6 * x) (6 * 1) e := (hasDerivAt_id e).const_mul 6
    have h4 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 e := hasDerivAt_const e 1
    unfold qG4
    convert ((h1.fun_sub h2).fun_add h3).fun_sub h4 using 1
    ring
  have hmono_q : StrictMono qG4 := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hdq x).deriv]
    nlinarith [sq_nonneg (x - 1 / 2)]
  set H : ℝ → ℝ := fun e => (1 + e) ^ 9 / ((3 * e + e ^ 3) ^ 2 * (1 - e) ^ 3)
  have hH_eq : ∀ e ∈ Set.Ioo (0 : ℝ) 1, H e = (hG4 e) ^ 2 := by
    intro e he
    dsimp only [H, hG4]
    have h1pe : 0 ≤ 1 + e := by linarith [he.1]
    have h1me : 0 ≤ 1 - e := by linarith [he.2]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have h9 : (Real.sqrt (1 + e)) ^ (9 * 2) = (1 + e) ^ 9 := by
      rw [show 9 * 2 = 2 * 9 by norm_num, pow_mul, Real.sq_sqrt h1pe]
    have h3 : (Real.sqrt (1 - e)) ^ (3 * 2) = (1 - e) ^ 3 := by
      rw [show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt h1me]
    rw [h9, h3]
  have hdH : ∀ e ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt H (6 * (1 + e) ^ 8 * qG4 e / ((3 * e + e ^ 3) ^ 3 * (1 - e) ^ 4)) e := by
    intro e he
    have h3e : 3 * e + e ^ 3 ≠ 0 := by
      have : 0 < 3 * e + e ^ 3 := by have := he.1; positivity
      exact this.ne'
    have h1me : 1 - e ≠ 0 := by linarith [he.2]
    have h1pe_d : HasDerivAt (fun x : ℝ => 1 + x) 1 e := by
      simpa using (hasDerivAt_const e (1 : ℝ)).fun_add (hasDerivAt_id e)
    have hnum : HasDerivAt (fun x : ℝ => (1 + x) ^ 9) (9 * (1 + e) ^ 8 * 1) e := h1pe_d.fun_pow 9
    have ha : HasDerivAt (fun x : ℝ => 3 * x + x ^ 3) (3 + 3 * e ^ 2) e := by
      have h1 : HasDerivAt (fun x : ℝ => 3 * x) (3 * 1) e := (hasDerivAt_id e).const_mul 3
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * e ^ 2) e := by
        simpa using hasDerivAt_pow 3 e
      convert h1.fun_add h2 using 1
      ring
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) e := by
      simpa using (hasDerivAt_const e (1 : ℝ)).fun_sub (hasDerivAt_id e)
    have ha2 : HasDerivAt (fun x : ℝ => (3 * x + x ^ 3) ^ 2)
        (2 * (3 * e + e ^ 3) ^ 1 * (3 + 3 * e ^ 2)) e := ha.fun_pow 2
    have hb3 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (3 * (1 - e) ^ 2 * (-1)) e := hb.fun_pow 3
    have hden := ha2.fun_mul hb3
    have hq := hnum.fun_div hden (mul_ne_zero (pow_ne_zero 2 h3e) (pow_ne_zero 3 h1me))
    convert hq using 1
    dsimp only [qG4]
    field_simp [h3e, h1me]
    ring
  set lo : ℝ := 1810828736 / 10 ^ 10
  set hi : ℝ := 1810828737 / 10 ^ 10
  have hlo_hi : lo ≤ hi := by dsimp only [lo, hi]; norm_num
  have hqlo : qG4 lo < 0 := by dsimp only [qG4, lo]; norm_num
  have hqhi : 0 < qG4 hi := by dsimp only [qG4, hi]; norm_num
  have hcont_q : ContinuousOn qG4 (Set.Icc lo hi) := by
    intro x _; exact (hdq x).continuousAt.continuousWithinAt
  obtain ⟨e_min, he_mem, he_zero⟩ := intermediate_value_Icc hlo_hi hcont_q ⟨hqlo.le, hqhi.le⟩
  have he_ioo : e_min ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [lo] at he_mem; linarith [he_mem.1],
    by dsimp only [hi] at he_mem; linarith [he_mem.2]⟩
  have hanti_H : AntitoneOn H (Set.Ioc 0 e_min) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 e_min)
    · intro x hx
      exact (hdH x ⟨hx.1, lt_of_le_of_lt hx.2 he_ioo.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hdH x ⟨hx.1, lt_trans hx.2 he_ioo.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hdH x ⟨hx.1, lt_trans hx.2 he_ioo.2⟩).deriv]
      have hqx : qG4 x ≤ 0 := by rw [← he_zero]; exact (hmono_q hx.2).le
      have hnum : 6 * (1 + x) ^ 8 * qG4 x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by have := hx.1; positivity) hqx
      have hden : 0 ≤ (3 * x + x ^ 3) ^ 3 * (1 - x) ^ 4 := by
        have h1 : 0 < x := hx.1
        have h2 : 0 < 1 - x := by linarith [lt_trans hx.2 he_ioo.2]
        positivity
      exact div_nonpos_of_nonpos_of_nonneg hnum hden
  have hmono_H : MonotoneOn H (Set.Ico e_min 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico e_min 1)
    · intro x hx
      exact (hdH x ⟨lt_of_lt_of_le he_ioo.1 hx.1, hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hdH x ⟨lt_trans he_ioo.1 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hdH x ⟨lt_trans he_ioo.1 hx.1, hx.2⟩).deriv]
      have hqx : 0 ≤ qG4 x := by rw [← he_zero]; exact (hmono_q hx.1).le
      have hnum : 0 ≤ 6 * (1 + x) ^ 8 * qG4 x :=
        mul_nonneg (by have := lt_trans he_ioo.1 hx.1; positivity) hqx
      have hden : 0 ≤ (3 * x + x ^ 3) ^ 3 * (1 - x) ^ 4 := by
        have h1 : 0 < x := lt_trans he_ioo.1 hx.1
        have h2 : 0 < 1 - x := by linarith [hx.2]
        positivity
      exact div_nonneg hnum hden
  have hmin_H : ∀ e ∈ Set.Ioo (0 : ℝ) 1, H e_min ≤ H e := by
    intro e he
    rcases le_total e e_min with hle | hge
    · exact hanti_H ⟨he.1, hle⟩ ⟨he_ioo.1, le_rfl⟩ hle
    · exact hmono_H ⟨le_rfl, he_ioo.2⟩ ⟨hge, he.2⟩ hge
  have hhG4_pos : ∀ e ∈ Set.Ioo (0 : ℝ) 1, 0 < hG4 e := by
    intro e he
    dsimp only [hG4]
    have h1 : 0 < 1 + e := by linarith [he.1]
    have h2 : 0 < 1 - e := by linarith [he.2]
    have h3 : 0 < 3 * e + e ^ 3 := by have := he.1; positivity
    positivity
  have hmin_h : ∀ e ∈ Set.Ioo (0 : ℝ) 1, hG4 e_min ≤ hG4 e := by
    intro e he
    have h1 := hmin_H e he
    rw [hH_eq e_min he_ioo, hH_eq e he] at h1
    nlinarith [hhG4_pos e_min he_ioo, hhG4_pos e he]
  have hH_emin_sharp : (93215 / 10000 : ℝ) ^ 2 < (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) ^ 2 * H e_min := by
    have hnum_ge : (1 + lo) ^ 9 ≤ (1 + e_min) ^ 9 :=
      pow_le_pow_left₀ (by dsimp only [lo]; norm_num) (by linarith [he_mem.1]) 9
    have hden_le : (3 * e_min + e_min ^ 3) ^ 2 * (1 - e_min) ^ 3 ≤
        (3 * hi + hi ^ 3) ^ 2 * (1 - lo) ^ 3 := by
      have ha : 3 * e_min + e_min ^ 3 ≤ 3 * hi + hi ^ 3 := by
        have h1 : e_min ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ he_ioo.1.le he_mem.2 3
        linarith [he_mem.2]
      have ha2 : (3 * e_min + e_min ^ 3) ^ 2 ≤ (3 * hi + hi ^ 3) ^ 2 :=
        pow_le_pow_left₀ (by have := he_ioo.1; positivity) ha 2
      have hb : (1 - e_min) ^ 3 ≤ (1 - lo) ^ 3 :=
        pow_le_pow_left₀ (by linarith [he_ioo.2]) (by linarith [he_mem.1]) 3
      exact mul_le_mul ha2 hb (by have := he_ioo.2; positivity) (by dsimp only [hi]; positivity)
    have hden_pos : 0 < (3 * e_min + e_min ^ 3) ^ 2 * (1 - e_min) ^ 3 := by
      have h1 : 0 < e_min := he_ioo.1
      have h2 : 0 < 1 - e_min := by linarith [he_ioo.2]
      positivity
    have hge : (1 + lo) ^ 9 / ((3 * hi + hi ^ 3) ^ 2 * (1 - lo) ^ 3) ≤ H e_min := by
      dsimp only [H]
      calc
        (1 + lo) ^ 9 / ((3 * hi + hi ^ 3) ^ 2 * (1 - lo) ^ 3)
          ≤ (1 + lo) ^ 9 / ((3 * e_min + e_min ^ 3) ^ 2 * (1 - e_min) ^ 3) :=
            div_le_div_of_nonneg_left (by dsimp only [lo]; positivity) hden_pos hden_le
        _ ≤ (1 + e_min) ^ 9 / ((3 * e_min + e_min ^ 3) ^ 2 * (1 - e_min) ^ 3) :=
            div_le_div_of_nonneg_right hnum_ge hden_pos.le
    have hnum_check : (93215 / 10000 : ℝ) ^ 2 <
        (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) ^ 2 *
          ((1 + lo) ^ 9 / ((3 * hi + hi ^ 3) ^ 2 * (1 - lo) ^ 3)) := by
      dsimp only [lo, hi]; norm_num
    have hc2 : (0 : ℝ) < (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) ^ 2 := by norm_num
    nlinarith
  refine ⟨hdq, hmono_q, ?_, ?_⟩
  · refine ⟨e_min, ⟨he_ioo, he_zero, he_mem.1, he_mem.2, hmin_h⟩, ?_⟩
    intro y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono_q hlt, hy.2.1, he_zero]
    · linarith [hmono_q hgt, hy.2.1, he_zero]
  · intro e he q hq
    have hsq_lt1 : (Real.sqrt (1 - q ^ 2)) ^ 3 < 1 := by
      have h1q : 1 - q ^ 2 < 1 := by nlinarith [hq.1]
      have hrt : Real.sqrt (1 - q ^ 2) < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      have hnn : 0 ≤ Real.sqrt (1 - q ^ 2) := Real.sqrt_nonneg _
      have : (Real.sqrt (1 - q ^ 2)) ^ 3 < 1 ^ 3 := pow_lt_pow_left₀ hrt hnn (by norm_num)
      simpa using this
    have hsq_pos : 0 < (Real.sqrt (1 - q ^ 2)) ^ 3 :=
      pow_pos (Real.sqrt_pos.mpr (by nlinarith [hq.1, hq.2])) 3
    have hc_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ 3 * (37 / 110) / 3 := by norm_num
    have hbase : (93215 / 10000 : ℝ) < (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 e_min := by
      rw [hH_eq e_min he_ioo] at hH_emin_sharp
      have hpos : 0 < (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 e_min :=
        mul_pos hc_pos (hhG4_pos e_min he_ioo)
      nlinarith
    have hge_e : (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 e_min ≤
        (2 * (2 : ℝ) ^ 3 * (37 / 110) / 3) * hG4 e :=
      mul_le_mul_of_nonneg_left (hmin_h e he) hc_pos.le
    rw [lt_div_iff₀ hsq_pos]
    nlinarith

end MorpheusHS1.MechanicalHubG4

end
