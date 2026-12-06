module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic
public import MorpheusHS1.TidalCancellation
public import MorpheusHS1.HopfHolonomy
public import MorpheusHS1.KineticWallG1
public import MorpheusHS1.OrbitalWorkBridge
public import MorpheusHS1.TrajectoryErrorBound
public import MorpheusHS1.KeplerAndHopfStrokes
public import MorpheusHS1.PerturbedOrbitExistence

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Actual Perturbed 3-Body Orbit Trajectory & Gain Theorem

Submodule 3 of 3 for Theorem 4.2 (`NEG-E22`, modularized for TauCeti `<= 1,250L` compliance):
combines `KeplerAndHopfStrokes` and `PerturbedOrbitExistence` with the quantitative `O(δ_p³)`
work/angular-momentum gain error bounds to prove `actual_perturbed_orbit_trajectory_and_gain_bound`.
-/

namespace MorpheusHS1.PerturbedOrbitGain

open scoped BigOperators NNReal
open MorpheusHS1.TidalCancellation
open MorpheusHS1.HopfHolonomy
open MorpheusHS1.KineticWallG1
open MorpheusHS1.OrbitalWorkBridge
open MorpheusHS1.TrajectoryErrorBound

/-! ### Section F: Work & Angular-Momentum Gain Error Bounds for Any Actual 3-Body Solution -/

private lemma actual_solution_trajectory_and_gain_error
    {μ M r_p e L : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (ρ ρ' : Fin 3 → ℝ → Fin 3 → ℝ)
    (hρ1 : ∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t)
    (hρ_bary : ∀ t i, ∑ k : Fin 3, ρ k t i = 0)
    (hρ_arm : ∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L)
    (hδ_8 : Real.sqrt 2 * L / r_p ≤ 1 / 8)
    (hδ_gron : 4000 * Real.exp (12 * Real.pi / Real.sqrt ((1 - e) ^ 3)) *
      (Real.sqrt 2 * L / r_p) ^ 2 < 1)
    (r v acc : Fin 3 → ℝ → Fin 3 → ℝ) (F_int : Fin 3 → Fin 3 → ℝ → Fin 3 → ℝ)
    (hsol : IsActual3BodySolution μ M (2 * Real.pi * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ)) ρ
      (fun t => keplerR (r_p / (1 - e)) e (keplerE (r_p / (1 - e)) μ e t))
      (fun t => keplerV (r_p / (1 - e)) μ e (keplerE (r_p / (1 - e)) μ e t)) r v acc F_int) :
    let a := r_p / (1 - e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (keplerE a μ e t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (keplerE a μ e t)
    let R : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ k : Fin 3, r k t i
    let V : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ k : Fin 3, v k t i
    let E_act : ℝ → ℝ := fun t => (1 / 2 : ℝ) * normSq3 (V t) - μ / eucNorm (R t)
    let hz_act : ℝ → ℝ := fun t => R t 0 * V t 1 - R t 1 * V t 0
    let δ_p := Real.sqrt 2 * L / r_p
    let E_gron := Real.exp (12 * Real.pi / Real.sqrt ((1 - e) ^ 3))
    let C_E := (45000 + 1302000 * E_gron) * (2 * Real.pi / Real.sqrt ((1 - e) ^ 3))
    let C_h := C_E / (1 - e)
    (∀ t ∈ Set.Icc (0 : ℝ) T_orb,
      eucNorm (fun i => R t i - R0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * r_p ∧
      eucNorm (fun i => V t i - V0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) ∧
      0 < normSq3 (R t) ∧
      ∀ k : Fin 3, 0 < normSq3 (r k t)) ∧
    E_act 0 = -μ / (2 * a) ∧
    |(E_act T_orb - E_act 0) -
      (∫ t in (0 : ℝ)..T_orb, dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t))| ≤
      C_E * δ_p ^ 3 * (μ / r_p) ∧
    |(hz_act T_orb - hz_act 0) -
      (∫ t in (0 : ℝ)..T_orb,
        (R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
         R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0))| ≤
      C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) := by
  intro a T_orb R0 V0 R V E_act hz_act δ_p E_gron C_E C_h
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, _, hT⟩, hbounds, hR0_d, hV0_d, hE_init, _⟩
  rcases hsol with ⟨hrecip, hrel, hrd, hvd, hnewton, hR0_eq, hV0_eq⟩
  have h1e : 0 < 1 - e := by linarith
  have hδ_pos : 0 < δ_p := by dsimp only [δ_p]; positivity
  -- CoM ODE from pairwise reciprocity F_ab = -F_ba
  have hF_cancel : ∀ t i, ∑ k : Fin 3, ∑ b : Fin 3, F_int k b t i = 0 := by
    intro t i
    simp only [Fin.sum_univ_three]
    have h00 : F_int 0 0 t i = 0 := by linarith [hrecip 0 0 t i]
    have h11 : F_int 1 1 t i = 0 := by linarith [hrecip 1 1 t i]
    have h22 : F_int 2 2 t i = 0 := by linarith [hrecip 2 2 t i]
    have h01 := hrecip 0 1 t i
    have h02 := hrecip 0 2 t i
    have h12 := hrecip 1 2 t i
    linarith
  have hr_eq_Rρ : ∀ k t, t ∈ Set.Icc (0 : ℝ) T_orb → r k t = fun i => R t i + ρ k t i := by
    intro k t ht; ext i
    have h := hrel k t i ht
    change r k t i - R t i = ρ k t i at h
    linarith
  have hCoM_Rd : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, ∀ i, HasDerivAt (fun s => R s i) (V t i) t := by
    intro t ht i
    have h0 := hrd 0 t i ht; have h1 := hrd 1 t i ht; have h2 := hrd 2 t i ht
    have hfun : (fun s => R s i) = fun s => (1 / 3 : ℝ) * ((r 0 s i + r 1 s i) + r 2 s i) := by
      ext s; dsimp only [R]; simp only [Fin.sum_univ_three]
    rw [hfun]
    convert ((h0.fun_add h1).fun_add h2).const_mul (1 / 3 : ℝ) using 1
    dsimp only [V]; simp only [Fin.sum_univ_three]
  have hCoM_Vd : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, ∀ i, HasDerivAt (fun s => V s i)
      (centralGrav μ (R t) i + tidalAccel μ (R t) (fun k => ρ k t) i) t := by
    intro t ht i
    have h0 := hvd 0 t i ht; have h1 := hvd 1 t i ht; have h2 := hvd 2 t i ht
    have hfun : (fun s => V s i) = fun s => (1 / 3 : ℝ) * ((v 0 s i + v 1 s i) + v 2 s i) := by
      ext s; dsimp only [V]; simp only [Fin.sum_univ_three]
    rw [hfun]
    have hsum_acc : (1 / 3 : ℝ) * ∑ k : Fin 3, acc k t i =
        centralGrav μ (R t) i + tidalAccel μ (R t) (fun k => ρ k t) i := by
      have hM_sum : M * ((1 / 3 : ℝ) * ∑ k : Fin 3, acc k t i) =
          ∑ k : Fin 3, (M / 3) * acc k t i := by
        rw [← Finset.mul_sum]; ring
      have hN_sum : ∑ k : Fin 3, (M / 3) * acc k t i =
          M * (centralGrav μ (R t) i + tidalAccel μ (R t) (fun k => ρ k t) i) := by
        have heq1 : ∑ k : Fin 3, (M / 3) * acc k t i =
            ∑ k : Fin 3, (-(μ * (M / 3)) * r k t i / (eucNorm (r k t)) ^ 3 + ∑ b : Fin 3, F_int k b t i) :=
          Finset.sum_congr rfl (fun k _ => hnewton k t i ht)
        rw [heq1, Finset.sum_add_distrib, hF_cancel t i, add_zero]
        dsimp only [centralGrav, tidalAccel]
        have hr0 := hr_eq_Rρ 0 t ht; have hr1 := hr_eq_Rρ 1 t ht; have hr2 := hr_eq_Rρ 2 t ht
        simp only [Fin.sum_univ_three, hr0, hr1, hr2]
        ring
      have hboth : M * ((1 / 3 : ℝ) * ∑ k : Fin 3, acc k t i) =
          M * (centralGrav μ (R t) i + tidalAccel μ (R t) (fun k => ρ k t) i) := hM_sum.trans hN_sum
      exact mul_left_cancel₀ hM.ne' hboth
    convert ((h0.fun_add h1).fun_add h2).const_mul (1 / 3 : ℝ) using 1
    rw [← hsum_acc]; simp only [Fin.sum_univ_three]
  -- Invoke Section D bootstrap Grönwall bound
  have hR_cont : ∀ i, ContinuousOn (fun t => R t i) (Set.Icc 0 T_orb) := fun i t ht =>
    (hCoM_Rd t ht i).continuousAt.continuousWithinAt
  have hV_cont : ∀ i, ContinuousOn (fun t => V t i) (Set.Icc 0 T_orb) := fun i t ht =>
    (hCoM_Vd t ht i).continuousAt.continuousWithinAt
  have hboot := PerturbedOrbitGain.bootstrap_gronwall_trajectory_bound hμ hM hrp he0 he1 hL ρ
    hρ_bary hρ_arm hδ_8 hδ_gron R V hR_cont hV_cont hR0_eq hV0_eq
    (fun t ht _ _ => ⟨hCoM_Rd t ht, hCoM_Vd t ht⟩)
  -- Initial energy equals -μ / (2 a)
  have hE0_eq : E_act 0 = -μ / (2 * a) := by
    have hReq : R 0 = R0 0 := funext hR0_eq
    have hVeq : V 0 = V0 0 := funext hV0_eq
    dsimp only [E_act]; rw [hReq, hVeq]; exact hE_init
  -- Apply OrbitalWorkBridge work-energy & angular-momentum FTC theorem
  have huIcc : Set.uIcc (0 : ℝ) T_orb = Set.Icc (0 : ℝ) T_orb := Set.uIcc_of_le hT.le
  let aTid : ℝ → Fin 3 → ℝ := fun t => tidalAccel μ (R t) (fun k => ρ k t)
  let mac : ℝ → Fin 3 → ℝ := fun t => maccullaghAccel μ M (R t) (fun k => ρ k t)
  let mac0 : ℝ → Fin 3 → ℝ := fun t => maccullaghAccel μ M (R0 t) (fun k => ρ k t)
  -- Continuity of aTid, mac0, V, V0, R, R0 on [0, T_orb] for IntervalIntegrable
  have hsum3_on : ∀ (g : Fin 3 → ℝ → ℝ),
      (∀ j : Fin 3, ContinuousOn (g j) (Set.Icc 0 T_orb)) →
      ContinuousOn (fun t => ∑ j : Fin 3, g j t) (Set.Icc 0 T_orb) := by
    intro g hg
    have hfun : (fun t => ∑ j : Fin 3, g j t) = fun t => (g 0 t + g 1 t) + g 2 t := by
      ext t; simp only [Fin.sum_univ_three]
    rw [hfun]; exact ((hg 0).add (hg 1)).add (hg 2)
  have hR0_c : ∀ i, ContinuousOn (fun t => R0 t i) (Set.Icc 0 T_orb) := fun i =>
    (continuous_iff_continuousAt.mpr (fun t => (hR0_d t i).continuousAt)).continuousOn
  have hV0_c : ∀ i, ContinuousOn (fun t => V0 t i) (Set.Icc 0 T_orb) := fun i =>
    (continuous_iff_continuousAt.mpr (fun t => (hV0_d t i).continuousAt)).continuousOn
  have hρ_c : ∀ k i, ContinuousOn (fun t => ρ k t i) (Set.Icc 0 T_orb) := fun k i =>
    (continuous_iff_continuousAt.mpr (fun t => (hρ1 k t i).continuousAt)).continuousOn
  have hcg_on : ∀ (v : ℝ → Fin 3 → ℝ), (∀ j, ContinuousOn (fun t => v t j) (Set.Icc 0 T_orb)) →
      (∀ t ∈ Set.Icc (0 : ℝ) T_orb, 0 < eucNorm (v t)) →
      ∀ i, ContinuousOn (fun t => centralGrav μ (v t) i) (Set.Icc 0 T_orb) := by
    intro v hv hpos i
    dsimp only [centralGrav, eucNorm, normSq3]
    have hns : ContinuousOn (fun t => ∑ j : Fin 3, (v t j) ^ 2) (Set.Icc 0 T_orb) :=
      hsum3_on (fun j t => (v t j) ^ 2) (fun j => (hv j).pow 2)
    exact (continuousOn_const.mul (hv i)).div ((hns.sqrt).pow 3)
      (fun t ht => (pow_pos (hpos t ht) 3).ne')
  have haTid_c : ∀ i, ContinuousOn (fun t => aTid t i) (Set.Icc 0 T_orb) := by
    intro i
    have hrew : (fun t => aTid t i) = fun t =>
        ((1 / 3 : ℝ) * ∑ k : Fin 3, centralGrav μ (fun j => R t j + ρ k t j) i) - centralGrav μ (R t) i := by
      ext t; dsimp only [aTid, tidalAccel, centralGrav]; rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
    rw [hrew]
    refine (continuousOn_const.mul (hsum3_on (fun k t => centralGrav μ (fun j => R t j + ρ k t j) i) (fun k => ?_))).sub ?_
    · exact hcg_on (fun t j => R t j + ρ k t j) (fun j => (hR_cont j).add (hρ_c k j))
        (fun t ht => (PerturbedOrbitGain.p_eucNorm_pos_iff _).mpr ((hboot t ht).2.2.2.2.2.2 k)) i
    · exact hcg_on R hR_cont (fun t ht => (PerturbedOrbitGain.p_eucNorm_pos_iff _).mpr (hboot t ht).2.2.2.2.2.1) i
  have hmac0_c : ∀ i, ContinuousOn (fun t => mac0 t i) (Set.Icc 0 T_orb) := by
    intro i
    dsimp only [mac0, maccullaghAccel, eucNorm, normSq3]
    have hns : ContinuousOn (fun t => ∑ j : Fin 3, (R0 t j) ^ 2) (Set.Icc 0 T_orb) :=
      hsum3_on (fun j t => (R0 t j) ^ 2) (fun j => (hR0_c j).pow 2)
    have hns_pos : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, 0 < ∑ j : Fin 3, (R0 t j) ^ 2 := fun t _ =>
      (PerturbedOrbitGain.p_eucNorm_pos_iff (R0 t)).mp (lt_of_lt_of_le hrp (hbounds t).2.1)
    have hr_pos : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, 0 < Real.sqrt (∑ j : Fin 3, (R0 t j) ^ 2) :=
      fun t ht => Real.sqrt_pos.mpr (hns_pos t ht)
    have hQ : ∀ j k, ContinuousOn (fun t => ∑ a0 : Fin 3, (M / 3) * ρ a0 t j * ρ a0 t k) (Set.Icc 0 T_orb) :=
      fun j k => hsum3_on (fun a0 t => (M / 3) * ρ a0 t j * ρ a0 t k)
        (fun a0 => (continuousOn_const.mul (hρ_c a0 j)).mul (hρ_c a0 k))
    have htrQ := hsum3_on (fun j t => ∑ a0 : Fin 3, (M / 3) * ρ a0 t j * ρ a0 t j) (fun j => hQ j j)
    have hRQR := (hsum3_on (fun j t => ∑ k : Fin 3, R0 t j * (∑ a0 : Fin 3, (M / 3) * ρ a0 t j * ρ a0 t k) * R0 t k)
      (fun j => hsum3_on (fun k t => R0 t j * (∑ a0 : Fin 3, (M / 3) * ρ a0 t j * ρ a0 t k) * R0 t k)
        (fun k => ((hR0_c j).mul (hQ j k)).mul (hR0_c k)))).div hns (fun t ht => (hns_pos t ht).ne')
    have hQR := (hsum3_on (fun k t => (∑ a0 : Fin 3, (M / 3) * ρ a0 t i * ρ a0 t k) * R0 t k)
      (fun k => (hQ i k).mul (hR0_c k))).div hns.sqrt (fun t ht => (hr_pos t ht).ne')
    exact (continuousOn_const.div (continuousOn_const.mul ((hns.sqrt).pow 5))
      (fun t ht => (mul_pos (by positivity : 0 < 2 * M) (pow_pos (hr_pos t ht) 5)).ne')).mul
      (((htrQ.sub (continuousOn_const.mul hRQR)).mul (hR0_c i)).add
        ((continuousOn_const.mul hns.sqrt).mul hQR))
  have hP_int : IntervalIntegrable (fun t => dot3 (aTid t) (V t)) MeasureTheory.volume 0 T_orb := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    have hfun : (fun t => dot3 (aTid t) (V t)) = fun t => ∑ i : Fin 3, aTid t i * V t i := rfl
    rw [hfun]; exact hsum3_on (fun i t => aTid t i * V t i) (fun i => (haTid_c i).mul (hV_cont i))
  have hP0_int : IntervalIntegrable (fun t => dot3 (mac0 t) (V0 t)) MeasureTheory.volume 0 T_orb := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    have hfun : (fun t => dot3 (mac0 t) (V0 t)) = fun t => ∑ i : Fin 3, mac0 t i * V0 t i := rfl
    rw [hfun]; exact hsum3_on (fun i t => mac0 t i * V0 t i) (fun i => (hmac0_c i).mul (hV0_c i))
  have hτ_int : IntervalIntegrable (fun t => R t 0 * aTid t 1 - R t 1 * aTid t 0)
      MeasureTheory.volume 0 T_orb := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact ((hR_cont 0).mul (haTid_c 1)).sub ((hR_cont 1).mul (haTid_c 0))
  have hτ0_int : IntervalIntegrable (fun t => R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0)
      MeasureTheory.volume 0 T_orb := by
    apply ContinuousOn.intervalIntegrable
    rw [huIcc]
    exact ((hR0_c 0).mul (hmac0_c 1)).sub ((hR0_c 1).mul (hmac0_c 0))
  have howb := orbital_work_energy_and_angmom_rates μ T_orb R V aTid
    (fun t ht => by rw [huIcc] at ht; exact (hboot t ht).2.2.2.2.2.1)
    (fun t ht i => by rw [huIcc] at ht; exact hCoM_Rd t ht i)
    (fun t ht i => by
      rw [huIcc] at ht
      simpa [centralGrav, eucNorm, aTid] using hCoM_Vd t ht i)
    hP_int hτ_int
  -- Pointwise bounds on energy & torque integrand differences via Theorem 29
  let ω0 := Real.sqrt (μ / r_p ^ 3)
  have hω0_T : ω0 * T_orb = 2 * Real.pi / Real.sqrt ((1 - e) ^ 3) := by
    dsimp only [ω0, T_orb, a]
    have hrt : Real.sqrt (μ / r_p ^ 3) * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ) =
        1 / Real.sqrt ((1 - e) ^ 3) := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (μ / r_p ^ 3) * ((r_p / (1 - e)) ^ 3 / μ) = 1 / (1 - e) ^ 3 := by
        field_simp [hμ.ne', hrp.ne', h1e.ne']
      rw [heq, Real.sqrt_div zero_le_one, Real.sqrt_one]
    calc Real.sqrt (μ / r_p ^ 3) * (2 * Real.pi * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ))
        = 2 * Real.pi * (Real.sqrt (μ / r_p ^ 3) * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ)) := by ring
      _ = 2 * Real.pi * (1 / Real.sqrt ((1 - e) ^ 3)) := by rw [hrt]
      _ = 2 * Real.pi / Real.sqrt ((1 - e) ^ 3) := by ring
  have hω0_rp : ω0 * r_p = Real.sqrt (μ / r_p) := by
    have hsq : (ω0 * r_p) ^ 2 = (Real.sqrt (μ / r_p)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hrp.ne']
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at h
  have hω0_mrp : μ / r_p = ω0 * Real.sqrt (μ * r_p) := by
    have hsq : (μ / r_p) ^ 2 = (ω0 * Real.sqrt (μ * r_p)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hrp.ne']
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
  have hμrp2_v : (μ / r_p ^ 2) * Real.sqrt (μ / r_p) = ω0 * (μ / r_p) := by
    rw [← hω0_rp]; field_simp [hrp.ne']
  have ht29_34 := exact_tidal_and_octupole_remainder_bounds μ M ((3 / 4) * r_p) (Real.sqrt 2 * L)
    hμ hM (by positivity) (by positivity)
  have ht29_rp := exact_tidal_and_octupole_remainder_bounds μ M r_p (Real.sqrt 2 * L)
    hμ hM hrp (by positivity)
  have hρ_le_8 : Real.sqrt 2 * L ≤ (1 / 8 : ℝ) * r_p := by
    have := mul_le_mul_of_nonneg_right hδ_8 hrp.le
    rwa [div_mul_cancel₀ _ hrp.ne'] at this
  have hδ_le1 : δ_p ≤ 1 := hδ_8.trans (by norm_num)
  have hδ4_le3 : δ_p ^ 4 ≤ δ_p ^ 3 := by
    calc δ_p ^ 4 = δ_p ^ 3 * δ_p := by ring
      _ ≤ δ_p ^ 3 * 1 := mul_le_mul_of_nonneg_left hδ_le1 (by positivity)
      _ = δ_p ^ 3 := mul_one _
  have hpt_bounds : ∀ t ∈ Set.Icc (0 : ℝ) T_orb,
      |dot3 (aTid t) (V t) - dot3 (mac0 t) (V0 t)| ≤
        (45000 + 1302000 * E_gron) * δ_p ^ 3 * ω0 * (μ / r_p) ∧
      |(R t 0 * aTid t 1 - R t 1 * aTid t 0) - (R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0)| ≤
        ((45000 + 1302000 * E_gron) / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by
    intro t ht
    obtain ⟨hdR, hdV, hdR_lt, hdV_lt, hR_ge, _, _⟩ := hboot t ht
    change eucNorm (fun i => R t i - R0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * r_p at hdR
    change eucNorm (fun i => V t i - V0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) at hdV
    change eucNorm (fun i => R t i - R0 t i) < r_p / 4 at hdR_lt
    change eucNorm (fun i => V t i - V0 t i) < (1 / 4) * Real.sqrt (μ / r_p) at hdV_lt
    have hR0_ge : r_p ≤ eucNorm (R0 t) := (hbounds t).2.1
    have hR0_le : eucNorm (R0 t) ≤ r_p * (1 + e) / (1 - e) := (hbounds t).2.2.1
    have hV0_le : eucNorm (V0 t) ≤ 2 * Real.sqrt (μ / r_p) := (hbounds t).2.2.2
    have hV_le : eucNorm (V t) ≤ 3 * Real.sqrt (μ / r_p) := by
      have htri : eucNorm (V t) ≤ eucNorm (V0 t) + eucNorm (fun i => V t i - V0 t i) := by
        have heq : V t = fun i => V0 t i + (V t i - V0 t i) := by ext i; ring
        conv_lhs => rw [heq]
        exact PerturbedOrbitGain.p_eucNorm_add_le _ _
      have hrt_nn : 0 ≤ Real.sqrt (μ / r_p) := Real.sqrt_nonneg _
      linarith only [htri, hV0_le, hdV_lt, hrt_nn]
    have hR_le : eucNorm (R t) ≤ 3 * r_p / (1 - e) := by
      have htri : eucNorm (R t) ≤ eucNorm (R0 t) + eucNorm (fun i => R t i - R0 t i) := by
        have heq : R t = fun i => R0 t i + (R t i - R0 t i) := by ext i; ring
        conv_lhs => rw [heq]
        exact PerturbedOrbitGain.p_eucNorm_add_le _ _
      have h1 : r_p * (1 + e) / (1 - e) + r_p / 4 ≤ 3 * r_p / (1 - e) := by
        have hrew : 3 * r_p / (1 - e) - (r_p * (1 + e) / (1 - e) + r_p / 4) =
            r_p * (7 - 3 * e) / (4 * (1 - e)) := by field_simp [h1e.ne']; ring
        have hpos : 0 ≤ r_p * (7 - 3 * e) / (4 * (1 - e)) := by
          have : 0 < 7 - 3 * e := by linarith
          positivity
        linarith
      linarith only [htri, hR0_le, hdR_lt, h1]
    -- Three core acceleration bounds
    have hoct : eucNorm (fun i => aTid t i - mac t i) ≤ 15000 * δ_p ^ 3 * (μ / r_p ^ 2) := by
      have h1 := (ht29_34.2.2 (R t) (fun k => ρ k t) (by linarith) (hρ_bary t)
        (fun k => hρ_arm k t) (by linarith)).2.2
      have h2 : 3500 * μ * (Real.sqrt 2 * L) ^ 3 / (eucNorm (R t)) ^ 5 ≤
          3500 * μ * (Real.sqrt 2 * L) ^ 3 / ((3 / 4) * r_p) ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hR_ge 5)
      have h3 : 3500 * μ * (Real.sqrt 2 * L) ^ 3 / ((3 / 4 : ℝ) * r_p) ^ 5 =
          (3584000 / 243 : ℝ) * (δ_p ^ 3 * (μ / r_p ^ 2)) := by
        dsimp only [δ_p]; field_simp [hrp.ne']; ring
      have h4 : (3584000 / 243 : ℝ) * (δ_p ^ 3 * (μ / r_p ^ 2)) ≤ 15000 * δ_p ^ 3 * (μ / r_p ^ 2) := by
        calc (3584000 / 243 : ℝ) * (δ_p ^ 3 * (μ / r_p ^ 2))
            ≤ 15000 * (δ_p ^ 3 * (μ / r_p ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 15000 * δ_p ^ 3 * (μ / r_p ^ 2) := by ring
      exact h1.trans (h2.trans (h3.le.trans h4))
    have hmac_lip : eucNorm (fun i => mac t i - mac0 t i) ≤
        430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2) := by
      have h1 := (ht29_34.2.1 (R t) (R0 t) (fun k => ρ k t) hR_ge (by linarith) (fun k => hρ_arm k t)).2
      have h2 : (102 * μ * (Real.sqrt 2 * L) ^ 2 / ((3 / 4) * r_p) ^ 5) * eucNorm (fun i => R t i - R0 t i) ≤
          (102 * μ * (Real.sqrt 2 * L) ^ 2 / ((3 / 4) * r_p) ^ 5) * (1000 * E_gron * δ_p ^ 2 * r_p) :=
        mul_le_mul_of_nonneg_left hdR (by positivity)
      have h3 : (102 * μ * (Real.sqrt 2 * L) ^ 2 / ((3 / 4 : ℝ) * r_p) ^ 5) * (1000 * E_gron * δ_p ^ 2 * r_p) =
          (104448000 / 243 : ℝ) * (E_gron * δ_p ^ 4 * (μ / r_p ^ 2)) := by
        dsimp only [δ_p]; field_simp [hrp.ne']; ring
      have h4 : (104448000 / 243 : ℝ) * (E_gron * δ_p ^ 4 * (μ / r_p ^ 2)) ≤
          430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2) := by
        have hstep : E_gron * δ_p ^ 4 * (μ / r_p ^ 2) ≤ E_gron * δ_p ^ 3 * (μ / r_p ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ4_le3 (Real.exp_pos _).le) (by positivity)
        calc (104448000 / 243 : ℝ) * (E_gron * δ_p ^ 4 * (μ / r_p ^ 2))
            ≤ 430000 * (E_gron * δ_p ^ 4 * (μ / r_p ^ 2)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ 430000 * (E_gron * δ_p ^ 3 * (μ / r_p ^ 2)) :=
              mul_le_mul_of_nonneg_left hstep (by norm_num)
          _ = 430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2) := by ring
      exact h1.trans (h2.trans (h3.le.trans h4))
    have hmac0_bnd : eucNorm (mac0 t) ≤ 12 * δ_p ^ 2 * (μ / r_p ^ 2) := by
      have h1 := (ht29_rp.2.1 (R0 t) (R0 t) (fun k => ρ k t) hR0_ge hR0_ge (fun k => hρ_arm k t)).1
      have h2 : 12 * μ * (Real.sqrt 2 * L) ^ 2 / r_p ^ 4 = 12 * δ_p ^ 2 * (μ / r_p ^ 2) := by
        dsimp only [δ_p]; field_simp [hrp.ne']
      rwa [h2] at h1
    constructor
    · -- Energy integrand 3-way telescope
      set t1 : ℝ := dot3 (fun i => aTid t i - mac t i) (V t)
      set t2 : ℝ := dot3 (fun i => mac t i - mac0 t i) (V t)
      set t3 : ℝ := dot3 (mac0 t) (fun i => V t i - V0 t i)
      have htele : dot3 (aTid t) (V t) - dot3 (mac0 t) (V0 t) = (t1 + t2) + t3 := by
        dsimp only [t1, t2, t3]; simp only [dot3, Fin.sum_univ_three]; ring
      rw [htele]
      have htri : |(t1 + t2) + t3| ≤ |t1| + |t2| + |t3| :=
        (abs_add_le (t1 + t2) t3).trans (add_le_add (abs_add_le t1 t2) le_rfl)
      have h1 : |t1| ≤ 45000 * δ_p ^ 3 * ω0 * (μ / r_p) := by
        calc |t1| ≤ eucNorm (fun i => aTid t i - mac t i) * eucNorm (V t) := PerturbedOrbitGain.p_abs_dot3_le _ _
          _ ≤ (15000 * δ_p ^ 3 * (μ / r_p ^ 2)) * (3 * Real.sqrt (μ / r_p)) :=
            mul_le_mul hoct hV_le (PerturbedOrbitGain.p_eucNorm_nonneg _) (by positivity)
          _ = 45000 * δ_p ^ 3 * ((μ / r_p ^ 2) * Real.sqrt (μ / r_p)) := by ring
          _ = 45000 * δ_p ^ 3 * ω0 * (μ / r_p) := by rw [hμrp2_v]; ring
      have h2 : |t2| ≤ 1290000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by
        calc |t2| ≤ eucNorm (fun i => mac t i - mac0 t i) * eucNorm (V t) := PerturbedOrbitGain.p_abs_dot3_le _ _
          _ ≤ (430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2)) * (3 * Real.sqrt (μ / r_p)) :=
            mul_le_mul hmac_lip hV_le (PerturbedOrbitGain.p_eucNorm_nonneg _) (by positivity)
          _ = 1290000 * E_gron * δ_p ^ 3 * ((μ / r_p ^ 2) * Real.sqrt (μ / r_p)) := by ring
          _ = 1290000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by rw [hμrp2_v]; ring
      have h3 : |t3| ≤ 12000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by
        calc |t3| ≤ eucNorm (mac0 t) * eucNorm (fun i => V t i - V0 t i) := PerturbedOrbitGain.p_abs_dot3_le _ _
          _ ≤ (12 * δ_p ^ 2 * (μ / r_p ^ 2)) * (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) :=
            mul_le_mul hmac0_bnd hdV (PerturbedOrbitGain.p_eucNorm_nonneg _) (by positivity)
          _ = 12000 * E_gron * δ_p ^ 4 * ((μ / r_p ^ 2) * Real.sqrt (μ / r_p)) := by ring
          _ = 12000 * E_gron * δ_p ^ 4 * (ω0 * (μ / r_p)) := by rw [hμrp2_v]
          _ ≤ 12000 * E_gron * δ_p ^ 3 * (ω0 * (μ / r_p)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ4_le3 (by positivity)) (by positivity)
          _ = 12000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by ring
      linarith only [htri, h1, h2, h3]
    · -- Torque integrand 3-way telescope
      set s1 : ℝ := R t 0 * (aTid t 1 - mac t 1) - R t 1 * (aTid t 0 - mac t 0)
      set s2 : ℝ := R t 0 * (mac t 1 - mac0 t 1) - R t 1 * (mac t 0 - mac0 t 0)
      set s3 : ℝ := (R t 0 - R0 t 0) * mac0 t 1 - (R t 1 - R0 t 1) * mac0 t 0
      have htele : (R t 0 * aTid t 1 - R t 1 * aTid t 0) - (R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0) =
          (s1 + s2) + s3 := by dsimp only [s1, s2, s3]; ring
      rw [htele]
      have htri : |(s1 + s2) + s3| ≤ |s1| + |s2| + |s3| :=
        (abs_add_le (s1 + s2) s3).trans (add_le_add (abs_add_le s1 s2) le_rfl)
      have h1 : |s1| ≤ (45000 / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by
        calc |s1| ≤ eucNorm (R t) * eucNorm (fun i => aTid t i - mac t i) :=
              PerturbedOrbitGain.p_abs_crossZ_le (R t) (fun i => aTid t i - mac t i)
          _ ≤ (3 * r_p / (1 - e)) * (15000 * δ_p ^ 3 * (μ / r_p ^ 2)) :=
            mul_le_mul hR_le hoct (PerturbedOrbitGain.p_eucNorm_nonneg _) (by positivity)
          _ = (45000 / (1 - e)) * δ_p ^ 3 * (μ / r_p) := by field_simp [hrp.ne', h1e.ne']; ring
          _ = (45000 / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by rw [hω0_mrp]; ring
      have h2 : |s2| ≤ (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by
        calc |s2| ≤ eucNorm (R t) * eucNorm (fun i => mac t i - mac0 t i) :=
              PerturbedOrbitGain.p_abs_crossZ_le (R t) (fun i => mac t i - mac0 t i)
          _ ≤ (3 * r_p / (1 - e)) * (430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2)) :=
            mul_le_mul hR_le hmac_lip (PerturbedOrbitGain.p_eucNorm_nonneg _) (by positivity)
          _ = (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * (μ / r_p) := by field_simp [hrp.ne', h1e.ne']; ring
          _ = (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by rw [hω0_mrp]; ring
      have h3 : |s3| ≤ (12000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by
        have h1_div : (1 : ℝ) ≤ 1 / (1 - e) := by rw [le_div_iff₀ h1e]; linarith only [he0]
        calc |s3| ≤ eucNorm (fun i => R t i - R0 t i) * eucNorm (mac0 t) :=
              PerturbedOrbitGain.p_abs_crossZ_le (fun i => R t i - R0 t i) (mac0 t)
          _ ≤ (1000 * E_gron * δ_p ^ 2 * r_p) * (12 * δ_p ^ 2 * (μ / r_p ^ 2)) :=
            mul_le_mul hdR hmac0_bnd (PerturbedOrbitGain.p_eucNorm_nonneg _) (by positivity)
          _ = 12000 * E_gron * δ_p ^ 4 * (μ / r_p) := by field_simp [hrp.ne']; ring
          _ ≤ 12000 * E_gron * δ_p ^ 3 * (μ / r_p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ4_le3 (by positivity)) (by positivity)
          _ = 1 * (12000 * E_gron * δ_p ^ 3 * (μ / r_p)) := (one_mul _).symm
          _ ≤ (1 / (1 - e)) * (12000 * E_gron * δ_p ^ 3 * (μ / r_p)) :=
            mul_le_mul_of_nonneg_right h1_div (by positivity)
          _ = (12000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by rw [hω0_mrp]; ring
      have hsum_eq : (45000 / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) +
          (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) +
          (12000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) =
          ((45000 + 1302000 * E_gron) / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by ring
      linarith only [htri, h1, h2, h3, hsum_eq]
  -- Integrate the pointwise bounds over [0, T_orb]
  have hE_err : |(E_act T_orb - E_act 0) -
      (∫ t in (0 : ℝ)..T_orb, dot3 (mac0 t) (V0 t))| ≤ C_E * δ_p ^ 3 * (μ / r_p) := by
    have hsub : (E_act T_orb - E_act 0) - (∫ t in (0 : ℝ)..T_orb, dot3 (mac0 t) (V0 t)) =
        ∫ t in (0 : ℝ)..T_orb, (dot3 (aTid t) (V t) - dot3 (mac0 t) (V0 t)) := by
      have h1 : E_act T_orb - E_act 0 = ∫ t in (0 : ℝ)..T_orb, dot3 (aTid t) (V t) := howb.2.1
      rw [h1, ← intervalIntegral.integral_sub hP_int hP0_int]
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T_orb)
      (f := fun t => dot3 (aTid t) (V t) - dot3 (mac0 t) (V0 t))
      (C := (45000 + 1302000 * E_gron) * δ_p ^ 3 * ω0 * (μ / r_p))
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have ht' : t ∈ Set.Icc (0 : ℝ) T_orb := by
          rw [Set.uIoc_of_le hT.le] at ht; exact ⟨ht.1.le, ht.2⟩
        exact (hpt_bounds t ht').1)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnorm
    calc |∫ t in (0 : ℝ)..T_orb, (dot3 (aTid t) (V t) - dot3 (mac0 t) (V0 t))|
        ≤ (45000 + 1302000 * E_gron) * δ_p ^ 3 * ω0 * (μ / r_p) * T_orb := hnorm
      _ = (45000 + 1302000 * E_gron) * (ω0 * T_orb) * δ_p ^ 3 * (μ / r_p) := by ring
      _ = C_E * δ_p ^ 3 * (μ / r_p) := by rw [hω0_T]
  have hh_err : |(hz_act T_orb - hz_act 0) -
      (∫ t in (0 : ℝ)..T_orb, (R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0))| ≤
      C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) := by
    have hsub : (hz_act T_orb - hz_act 0) -
        (∫ t in (0 : ℝ)..T_orb, (R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0)) =
        ∫ t in (0 : ℝ)..T_orb, ((R t 0 * aTid t 1 - R t 1 * aTid t 0) -
          (R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0)) := by
      have h1 : hz_act T_orb - hz_act 0 =
          ∫ t in (0 : ℝ)..T_orb, (R t 0 * aTid t 1 - R t 1 * aTid t 0) := howb.2.2.2
      rw [h1, ← intervalIntegral.integral_sub hτ_int hτ0_int]
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := T_orb)
      (f := fun t => (R t 0 * aTid t 1 - R t 1 * aTid t 0) - (R0 t 0 * mac0 t 1 - R0 t 1 * mac0 t 0))
      (C := ((45000 + 1302000 * E_gron) / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p))
      (fun t ht => by
        rw [Real.norm_eq_abs]
        have ht' : t ∈ Set.Icc (0 : ℝ) T_orb := by
          rw [Set.uIoc_of_le hT.le] at ht; exact ⟨ht.1.le, ht.2⟩
        exact (hpt_bounds t ht').2)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hnorm
    calc |∫ t in (0 : ℝ)..T_orb, _|
        ≤ ((45000 + 1302000 * E_gron) / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) * T_orb := hnorm
      _ = ((45000 + 1302000 * E_gron) * (ω0 * T_orb) / (1 - e)) * δ_p ^ 3 * Real.sqrt (μ * r_p) := by ring
      _ = C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) := by rw [hω0_T]
  refine ⟨fun t ht => ?_, hE0_eq, hE_err, hh_err⟩
  obtain ⟨h1, h2, _, _, _, hnsR, hnsk⟩ := hboot t ht
  exact ⟨h1, h2, hnsR, fun k => by rw [hr_eq_Rρ k t ht]; exact hnsk k⟩

/-! ### Section G: Headline Theorem #30 (`actual_perturbed_orbit_trajectory_and_gain_bound`) -/

/-- **Main Trajectory Error Bound & Actual Perturbed-Orbit Gain Theorem (`NEG-E22`):**
    Closes Palomar Round-4's mathematical gap by proving, for any eccentric elliptic orbit
    (`0 < e < 1`, `r_p > 0`, `μ > 0`) and triad parameters (`M > 0`, `0 < q₀ < 1`):
      1. The constructive `C²` Keplerian reference ellipse `(R₀, V₀)` solves the exact unperturbed
         2-body ODE with `r_p ≤ ‖R₀(t)‖ ≤ r_p (1 + e)/(1 - e)` and energy `-μ / (2a)`.
      2. For the smooth zero-torque meridian pumping stroke `hopfStrokeSmooth` (`q = -q₀ sin ν₀`,
         `θ = ν₀`) below the explicit closed-form positive threshold `L_sm > 0`, every triad size
         `0 < L ≤ L_sm` simultaneously admits:
         (a) `C²` zero-spin collision-free iso-inertial Hopf realizations (`S_int = 0`,
             pairwise squared separation `≥ 2 L² (1 - q₀) > 0`),
         (b) global existence via Mathlib4 Picard–Lindelöf (`IsPicardLindelof`) of an exact
             unapproximated 3-body Newtonian solution (`F_ab = -F_ba`), and
         (c) for **every** actual 3-body solution (with zero stay-in-tube hypothesis),
             universal continuity-bootstrap Grönwall trajectory bounds
             `‖R(t) - R₀(t)‖ ≤ 1000 E_gron δ_p² r_p` and `‖V(t) - V₀(t)‖ ≤ 1000 E_gron δ_p² √(μ/r_p)`,
             quantitative gain error bounds `|ΔE_actual - ΔE_sm| ≤ C_E δ_p³ (μ/r_p)` and
             `|Δh_actual| ≤ C_h δ_p³ √(μ r_p)`, guaranteed positive energy gain
             `ΔE_actual ≥ (1/2) ΔE_sm > 0`, and strict semi-major axis growth
             `a_actual(T_orb) = -μ / (2 E_actual(T_orb)) > a`.
      3. For the smooth constant-latitude tangential-torque stroke `hopfStrokeTan` (`q = q₀`,
         `θ = ν₀ + π/4`) below the explicit closed-form positive threshold `L_tan > 0`, every
         `0 < L ≤ L_tan` admits the same `C²` zero-spin collision-free realization, global exact
         3-body existence, universal `O(δ_p²)` trajectory error bounds, `O(δ_p³)` energy &
         angular-momentum error bounds, and simultaneous guaranteed positive gains
         `ΔE_actual ≥ (1/2) ΔE_tan > 0`, `Δh_actual ≥ (1/2) Δh_tan > 0`, and `a_actual(T_orb) > a`. -/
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
    -- (1) Exact C² reference Keplerian orbit
    (0 < a ∧ 0 < T_orb ∧
     (∀ t i, HasDerivAt (fun s => R0 s i) (V0 t i) t) ∧
     (∀ t i, HasDerivAt (fun s => V0 s i) (centralGrav μ (R0 t) i) t) ∧
     (∀ t, r_p ≤ eucNorm (R0 t) ∧ eucNorm (R0 t) ≤ r_p * (1 + e) / (1 - e)) ∧
     (1 / 2 : ℝ) * normSq3 (V0 0) - μ / eucNorm (R0 0) = -μ / (2 * a)) ∧
    -- (2) Explicit threshold & full perturbed-orbit guarantee for hopfStrokeSmooth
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
    -- (3) Explicit threshold & full perturbed-orbit guarantee for hopfStrokeTan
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
  intro a p T_orb h_ang R0 V0 E_gron C_E C_h κ_sm κ_tan_E κ_tan_h L_sm L_tan
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, hp, hT⟩, hbounds, hR0_d, hV0_d, hE_init, _⟩
  have h1e : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  have hE_pos : 0 < E_gron := Real.exp_pos _
  have hCE_pos : 0 < C_E := by dsimp only [C_E]; positivity
  have hCh_pos : 0 < C_h := div_pos hCE_pos h1e
  have hκsm_pos : 0 < κ_sm := by dsimp only [κ_sm]; positivity
  have hκtanE_pos : 0 < κ_tan_E := by dsimp only [κ_tan_E]; positivity
  have hκtanh_pos : 0 < κ_tan_h := by dsimp only [κ_tan_h]; positivity
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hLsm_pos : 0 < L_sm := by
    dsimp only [L_sm]
    refine mul_pos (div_pos hrp hsqrt2_pos) (lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  have hLtan_pos : 0 < L_tan := by
    dsimp only [L_tan]
    refine mul_pos (div_pos hrp hsqrt2_pos) (lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (Real.sqrt_pos.mpr (by positivity))))
  -- Helper: δ_p ≤ 1 / (80 * √E_gron) implies 4000 * E_gron * δ_p² < 1
  have hgron_of_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / (80 * Real.sqrt E_gron) →
      4000 * E_gron * δ ^ 2 < 1 := by
    intro δ hδ hle
    have hsq : δ ^ 2 ≤ (1 / (80 * Real.sqrt E_gron)) ^ 2 :=
      pow_le_pow_left₀ hδ.le hle 2
    have hrhs : (1 / (80 * Real.sqrt E_gron)) ^ 2 = 1 / (6400 * E_gron) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hE_pos.le]; ring
    rw [hrhs] at hsq
    calc 4000 * E_gron * δ ^ 2 ≤ 4000 * E_gron * (1 / (6400 * E_gron)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 5 / 8 := by field_simp [hE_pos.ne']; ring
      _ < 1 := by norm_num
  -- Helper: E_act 0 = -μ / (2 a) and E_act T_orb < 0 and E_act 0 < E_act T_orb ⇒ a < -μ / (2 E_act T_orb)
  have ha_growth : ∀ {E0_v ET : ℝ}, E0_v = -μ / (2 * a) → E0_v < ET → ET < 0 → a < -μ / (2 * ET) := by
    intro E0_v ET hE0 hlt hneg
    have hpos : 0 < -ET := by linarith
    have hrew : -μ / (2 * ET) = μ / (2 * (-ET)) := by ring
    rw [hrew, lt_div_iff₀ (by positivity : 0 < 2 * (-ET))]
    have h1 : 2 * (-ET) < μ / a := by
      have hsub : -ET < -E0_v := by linarith
      rw [hE0] at hsub
      have h2eq : 2 * -(-μ / (2 * a)) = μ / a := by ring
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 ha
    rwa [mul_div_cancel₀ _ ha.ne'] at h2
  refine ⟨⟨ha, hT, hR0_d, hV0_d, fun t => ⟨(hbounds t).2.1, (hbounds t).2.2.1⟩, hE_init⟩, ?_, ?_⟩
  · -- Part (2): hopfStrokeSmooth
    refine ⟨hLsm_pos, fun L hL hLle => ?_⟩
    intro ρ I0 δ_p ΔE_sm
    have hδ_pos : 0 < δ_p := by dsimp only [δ_p]; positivity
    have hδ_le_min : δ_p ≤ min (min (1 / 8) (1 / (80 * Real.sqrt E_gron)))
        (min (κ_sm / (2 * C_E)) (Real.sqrt ((1 - e) / (6 * κ_sm)))) := by
      dsimp only [δ_p, L_sm] at hLle ⊢
      have h1 := mul_le_mul_of_nonneg_left hLle hsqrt2_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hsqrt2_pos.ne'] at h1
      rwa [div_le_iff₀ hrp, mul_comm _ r_p]
    have hδ_8 : δ_p ≤ 1 / 8 := hδ_le_min.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_gr : 4000 * E_gron * δ_p ^ 2 < 1 :=
      hgron_of_le hδ_pos (hδ_le_min.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hδ_gain : δ_p ≤ κ_sm / (2 * C_E) :=
      hδ_le_min.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδ_bnd_E : δ_p ≤ Real.sqrt ((1 - e) / (6 * κ_sm)) :=
      hδ_le_min.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨ρ', ρ'', hρ1, hρ2, hb0, hb1, hb2, hiso, harm, hspin, hsep, hint_E, hint_h⟩ :=
      PerturbedOrbitGain.hopfStrokeSmooth_props hμ hM hrp he0 he1 hq0 hq1 hL
    have hΔE_eq : ΔE_sm = κ_sm * δ_p ^ 2 * (μ / r_p) := by
      dsimp only [ΔE_sm, I0, p, κ_sm, δ_p]
      rw [div_pow, mul_pow (Real.sqrt 2) L, hrt2_sq]
      field_simp [hM.ne', hrp.ne', h1pe.ne']; ring
    have hΔE_pos : 0 < ΔE_sm := by rw [hΔE_eq]; positivity
    refine ⟨⟨ρ', hρ1, hb0, hiso, hspin, hsep⟩, ?_, ?_⟩
    · exact PerturbedOrbitGain.picard_lindelof_actual_3body_existence hμ hM hrp he0 he1 hL
        ρ ρ' ρ'' hρ1 hρ2 hb0 hb1 hb2 harm hδ_8 hδ_gr
    · intro r v acc F_int hsol R V E_act hz_act
      obtain ⟨htraj, hE0, hE_err, hh_err⟩ :=
        actual_solution_trajectory_and_gain_error hμ hM hrp he0 he1 hL ρ ρ'
          hρ1 hb0 harm hδ_8 hδ_gr r v acc F_int hsol
      rw [hint_E] at hE_err
      rw [hint_h, sub_zero] at hh_err
      change E_act 0 = -μ / (2 * a) at hE0
      change |(E_act T_orb - E_act 0) - ΔE_sm| ≤ C_E * δ_p ^ 3 * (μ / r_p) at hE_err
      change |hz_act T_orb - hz_act 0| ≤ C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) at hh_err
      have herr_half : C_E * δ_p ^ 3 * (μ / r_p) ≤ (1 / 2 : ℝ) * ΔE_sm := by
        rw [hΔE_eq]
        have h1 : C_E * δ_p ≤ (1 / 2 : ℝ) * κ_sm := by
          have := mul_le_mul_of_nonneg_left hδ_gain hCE_pos.le
          have hrew : C_E * (κ_sm / (2 * C_E)) = (1 / 2 : ℝ) * κ_sm := by
            field_simp [hCE_pos.ne']
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ_p ^ 2 * (μ / r_p))
        linarith
      have hgain : (1 / 2 : ℝ) * ΔE_sm ≤ E_act T_orb - E_act 0 := by
        linarith [(abs_le.mp hE_err).1]
      have hET_neg : E_act T_orb < 0 := by
        have hup : E_act T_orb - E_act 0 ≤ (3 / 2 : ℝ) * ΔE_sm := by
          linarith [(abs_le.mp hE_err).2]
        have hδsq : δ_p ^ 2 ≤ (1 - e) / (6 * κ_sm) := by
          calc δ_p ^ 2 ≤ (Real.sqrt ((1 - e) / (6 * κ_sm))) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_bnd_E 2
            _ = (1 - e) / (6 * κ_sm) := Real.sq_sqrt (by positivity)
        have h32 : (3 / 2 : ℝ) * ΔE_sm ≤ ((1 - e) / 4) * (μ / r_p) := by
          rw [hΔE_eq]
          have h1 := mul_le_mul_of_nonneg_left hδsq (by positivity : 0 ≤ (3 / 2 : ℝ) * κ_sm)
          have hrew : (3 / 2 : ℝ) * κ_sm * ((1 - e) / (6 * κ_sm)) = (1 - e) / 4 := by
            field_simp [hκsm_pos.ne']; ring
          rw [hrew] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (div_pos hμ hrp).le
          linarith
        have hE0_val : E_act 0 = -((1 - e) / 2) * (μ / r_p) := by
          rw [hE0]; dsimp only [a]; field_simp [h1e.ne', hrp.ne']
        have hpos_gap : 0 < ((1 - e) / 4) * (μ / r_p) := by positivity
        linarith
      exact ⟨htraj, hE_err, hh_err, hgain, hΔE_pos, hET_neg,
        ha_growth hE0 (by linarith) hET_neg⟩
  · -- Part (3): hopfStrokeTan
    refine ⟨hLtan_pos, fun L hL hLle => ?_⟩
    intro ρ I0 δ_p ΔE_tan Δh_tan
    have hδ_pos : 0 < δ_p := by dsimp only [δ_p]; positivity
    have hδ_le_min : δ_p ≤ min (min (1 / 8) (1 / (80 * Real.sqrt E_gron)))
        (min (min (κ_tan_E / (2 * C_E)) (κ_tan_h / (2 * C_h)))
             (Real.sqrt ((1 - e) / (6 * κ_tan_E)))) := by
      dsimp only [δ_p, L_tan] at hLle ⊢
      have h1 := mul_le_mul_of_nonneg_left hLle hsqrt2_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hsqrt2_pos.ne'] at h1
      rwa [div_le_iff₀ hrp, mul_comm _ r_p]
    have hδ_8 : δ_p ≤ 1 / 8 := hδ_le_min.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_gr : 4000 * E_gron * δ_p ^ 2 < 1 :=
      hgron_of_le hδ_pos (hδ_le_min.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hδ_gainE : δ_p ≤ κ_tan_E / (2 * C_E) :=
      hδ_le_min.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hδ_gainh : δ_p ≤ κ_tan_h / (2 * C_h) :=
      hδ_le_min.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hδ_bnd_E : δ_p ≤ Real.sqrt ((1 - e) / (6 * κ_tan_E)) :=
      hδ_le_min.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨ρ', ρ'', hρ1, hρ2, hb0, hb1, hb2, hiso, harm, hspin, hsep, hint_E, hint_h⟩ :=
      PerturbedOrbitGain.hopfStrokeTan_props hμ hM hrp he0 he1 hq0 hq1 hL
    have hΔE_eq : ΔE_tan = κ_tan_E * δ_p ^ 2 * (μ / r_p) := by
      dsimp only [ΔE_tan, I0, p, κ_tan_E, δ_p]
      rw [div_pow, mul_pow (Real.sqrt 2) L, hrt2_sq]
      field_simp [hM.ne', hrp.ne', h1pe.ne']
    have hΔh_eq : Δh_tan = κ_tan_h * δ_p ^ 2 * Real.sqrt (μ * r_p) := by
      dsimp only [Δh_tan, I0, h_ang, p, κ_tan_h, δ_p]
      have hrt_mul : Real.sqrt (μ * (r_p * (1 + e))) = Real.sqrt (μ * r_p) * Real.sqrt (1 + e) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      rw [hrt_mul, div_pow, mul_pow (Real.sqrt 2) L, hrt2_sq]
      have hne_mrp : Real.sqrt (μ * r_p) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ hrp)).ne'
      have hne_1pe : Real.sqrt (1 + e) ≠ 0 := (Real.sqrt_pos.mpr h1pe).ne'
      field_simp [hM.ne', hrp.ne', h1pe.ne', hne_mrp, hne_1pe]
      exact (Real.sq_sqrt (by positivity)).symm
    have hΔE_pos : 0 < ΔE_tan := by rw [hΔE_eq]; positivity
    have hΔh_pos : 0 < Δh_tan := by rw [hΔh_eq]; positivity
    refine ⟨⟨ρ', hρ1, hb0, hiso, hspin, hsep⟩, ?_, ?_⟩
    · exact PerturbedOrbitGain.picard_lindelof_actual_3body_existence hμ hM hrp he0 he1 hL
        ρ ρ' ρ'' hρ1 hρ2 hb0 hb1 hb2 harm hδ_8 hδ_gr
    · intro r v acc F_int hsol R V E_act hz_act
      obtain ⟨htraj, hE0, hE_err, hh_err⟩ :=
        actual_solution_trajectory_and_gain_error hμ hM hrp he0 he1 hL ρ ρ'
          hρ1 hb0 harm hδ_8 hδ_gr r v acc F_int hsol
      rw [hint_E] at hE_err
      rw [hint_h] at hh_err
      change E_act 0 = -μ / (2 * a) at hE0
      change |(E_act T_orb - E_act 0) - ΔE_tan| ≤ C_E * δ_p ^ 3 * (μ / r_p) at hE_err
      change |(hz_act T_orb - hz_act 0) - Δh_tan| ≤ C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) at hh_err
      have herrE_half : C_E * δ_p ^ 3 * (μ / r_p) ≤ (1 / 2 : ℝ) * ΔE_tan := by
        rw [hΔE_eq]
        have h1 : C_E * δ_p ≤ (1 / 2 : ℝ) * κ_tan_E := by
          have := mul_le_mul_of_nonneg_left hδ_gainE hCE_pos.le
          have hrew : C_E * (κ_tan_E / (2 * C_E)) = (1 / 2 : ℝ) * κ_tan_E := by
            field_simp [hCE_pos.ne']
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ_p ^ 2 * (μ / r_p))
        linarith
      have herrh_half : C_h * δ_p ^ 3 * Real.sqrt (μ * r_p) ≤ (1 / 2 : ℝ) * Δh_tan := by
        rw [hΔh_eq]
        have h1 : C_h * δ_p ≤ (1 / 2 : ℝ) * κ_tan_h := by
          have := mul_le_mul_of_nonneg_left hδ_gainh hCh_pos.le
          have hrew : C_h * (κ_tan_h / (2 * C_h)) = (1 / 2 : ℝ) * κ_tan_h := by
            field_simp [hCh_pos.ne']
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ δ_p ^ 2 * Real.sqrt (μ * r_p))
        linarith
      have hgainE : (1 / 2 : ℝ) * ΔE_tan ≤ E_act T_orb - E_act 0 := by
        linarith [(abs_le.mp hE_err).1]
      have hgainh : (1 / 2 : ℝ) * Δh_tan ≤ hz_act T_orb - hz_act 0 := by
        linarith [(abs_le.mp hh_err).1]
      have hET_neg : E_act T_orb < 0 := by
        have hup : E_act T_orb - E_act 0 ≤ (3 / 2 : ℝ) * ΔE_tan := by
          linarith [(abs_le.mp hE_err).2]
        have hδsq : δ_p ^ 2 ≤ (1 - e) / (6 * κ_tan_E) := by
          calc δ_p ^ 2 ≤ (Real.sqrt ((1 - e) / (6 * κ_tan_E))) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_bnd_E 2
            _ = (1 - e) / (6 * κ_tan_E) := Real.sq_sqrt (by positivity)
        have h32 : (3 / 2 : ℝ) * ΔE_tan ≤ ((1 - e) / 4) * (μ / r_p) := by
          rw [hΔE_eq]
          have h1 := mul_le_mul_of_nonneg_left hδsq (by positivity : 0 ≤ (3 / 2 : ℝ) * κ_tan_E)
          have hrew : (3 / 2 : ℝ) * κ_tan_E * ((1 - e) / (6 * κ_tan_E)) = (1 - e) / 4 := by
            field_simp [hκtanE_pos.ne']; ring
          rw [hrew] at h1
          have h2 := mul_le_mul_of_nonneg_right h1 (div_pos hμ hrp).le
          linarith
        have hE0_val : E_act 0 = -((1 - e) / 2) * (μ / r_p) := by
          rw [hE0]; dsimp only [a]; field_simp [h1e.ne', hrp.ne']
        have hpos_gap : 0 < ((1 - e) / 4) * (μ / r_p) := by positivity
        linarith
      exact ⟨htraj, hE_err, hh_err, hgainE, hΔE_pos, hgainh, hΔh_pos, hET_neg,
        ha_growth hE0 (by linarith) hET_neg⟩


end MorpheusHS1.PerturbedOrbitGain

end
