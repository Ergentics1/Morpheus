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

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Grönwall Bootstrap & Picard–Lindelöf 3-Body Existence

Submodule 2 of 3 for Theorem 4.2 (`NEG-E22`, modularized for TauCeti `<= 1,250L` compliance):
MacCullagh work/torque reference integrals for both Hopf strokes, continuity-bootstrap Grönwall
`O(δ_p²)` trajectory error bound, and global Picard–Lindelöf existence of actual 3-body solutions.
-/

namespace MorpheusHS1.PerturbedOrbitGain

open scoped BigOperators NNReal
open MorpheusHS1.TidalCancellation
open MorpheusHS1.HopfHolonomy
open MorpheusHS1.KineticWallG1
open MorpheusHS1.OrbitalWorkBridge
open MorpheusHS1.TrajectoryErrorBound

/-! ### Section C: Realizability & Reference Work/Torque Integrals for the Two Hopf Strokes -/

private lemma maccullagh_on_kepler_ref_work_and_torque
    {μ M r_p e L : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (ρ : Fin 3 → ℝ → Fin 3 → ℝ) (qf ψf : ℝ → ℝ)
    (hρz : ∀ k t, ρ k t 2 = 0)
    (hquad : ∀ t,
      let m := M / 3
      let I0 := (2 / 3 : ℝ) * M * L ^ 2
      let ν0 := keplerNu e (keplerE (r_p / (1 - e)) μ e t)
      let θt := ν0 + ψf ν0
      (∑ k : Fin 3, m * (ρ k t 0) ^ 2) + (∑ k : Fin 3, m * (ρ k t 1) ^ 2) = I0 ∧
      (∑ k : Fin 3, m * (ρ k t 0) ^ 2) - (∑ k : Fin 3, m * (ρ k t 1) ^ 2) =
        I0 * qf ν0 * Real.cos (2 * θt) ∧
      2 * (∑ k : Fin 3, m * ρ k t 0 * ρ k t 1) =
        I0 * qf ν0 * Real.sin (2 * θt)) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let h_ang := Real.sqrt (μ * p)
    let I0 := (2 / 3 : ℝ) * M * L ^ 2
    let E0 := keplerE a μ e
    let ν0 : ℝ → ℝ := fun t => keplerNu e (E0 t)
    let ν0' : ℝ → ℝ := fun t =>
      Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) / (1 - e * Real.cos (E0 t)) ^ 2
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (E0 t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (E0 t)
    let W_rate : ℝ → ℝ := fun ν =>
      (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * qf ν * Real.cos (2 * ψf ν)) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν) +
          2 * qf ν * Real.sin (2 * ψf ν) * (1 + e * Real.cos ν) ^ 3)
    ∀ t : ℝ,
      dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t) = W_rate (ν0 t) * ν0' t ∧
      (R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
        R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0) =
        ((3 * μ * I0) / (2 * M * h_ang * p) * (qf (ν0 t) * Real.sin (2 * ψf (ν0 t))) *
          (1 + e * Real.cos (ν0 t))) * ν0' t := by
  intro a p h_ang I0 E0 ν0 ν0' R0 V0 W_rate t
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, hp, _⟩, hbounds, hR_d, _, _, ⟨_, _, hν0_d1_raw, _, hν0_geom⟩⟩
  have hν0_d1 : ∀ s : ℝ, HasDerivAt ν0 (ν0' s) s := hν0_d1_raw
  have hI0 : 0 < I0 := by dsimp only [I0]; positivity
  have hh_pos : 0 < h_ang := Real.sqrt_pos.mpr (mul_pos hμ hp)
  have h1ec_pos : ∀ s : ℝ, 0 < 1 + e * Real.cos (ν0 s) := by
    intro s
    have hge : 1 - e ≤ 1 + e * Real.cos (ν0 s) := by nlinarith [Real.neg_one_le_cos (ν0 s)]
    linarith
  have hr_pos : 0 < eucNorm (R0 t) := lt_of_lt_of_le hrp (hbounds t).2.1
  have hgeom_t := hν0_geom t
  -- Express V0 t in polar (rhat, νhat) basis via uniqueness of HasDerivAt
  have hr_fun_eq : ∀ s : ℝ, eucNorm (R0 s) = p / (1 + e * Real.cos (ν0 s)) :=
    fun s => (hν0_geom s).2.1
  have hR_pol_fun : ∀ s : ℝ, R0 s =
      ![p / (1 + e * Real.cos (ν0 s)) * Real.cos (ν0 s),
        p / (1 + e * Real.cos (ν0 s)) * Real.sin (ν0 s), 0] := by
    intro s; rw [← hr_fun_eq s]; exact (hν0_geom s).1
  have hden_d : HasDerivAt (fun s => 1 + e * Real.cos (ν0 s))
      (-e * Real.sin (ν0 t) * ν0' t) t := by
    have hc : HasDerivAt (fun s => e * Real.cos (ν0 s)) (e * (-Real.sin (ν0 t) * ν0' t)) t :=
      ((Real.hasDerivAt_cos (ν0 t)).comp t (hν0_d1 t)).const_mul e
    convert (hasDerivAt_const t (1 : ℝ)).fun_add hc using 1; ring
  have hr_d : HasDerivAt (fun s => p / (1 + e * Real.cos (ν0 s)))
      (p * e * Real.sin (ν0 t) / (1 + e * Real.cos (ν0 t)) ^ 2 * ν0' t) t := by
    have hd := (hasDerivAt_const t p).fun_div hden_d (h1ec_pos t).ne'
    convert hd using 1; field_simp [(h1ec_pos t).ne']; ring
  have hV0_pol : V0 t 0 =
      ((eucNorm (R0 t) * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) * Real.cos (ν0 t) -
        eucNorm (R0 t) * Real.sin (ν0 t)) * ν0' t ∧
      V0 t 1 =
      ((eucNorm (R0 t) * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) * Real.sin (ν0 t) +
        eucNorm (R0 t) * Real.cos (ν0 t)) * ν0' t ∧
      V0 t 2 = 0 := by
    have h0_eq : (fun s => R0 s 0) = (fun s => p / (1 + e * Real.cos (ν0 s)) * Real.cos (ν0 s)) := by
      ext s; rw [hR_pol_fun s]; rfl
    have h1_eq : (fun s => R0 s 1) = (fun s => p / (1 + e * Real.cos (ν0 s)) * Real.sin (ν0 s)) := by
      ext s; rw [hR_pol_fun s]; rfl
    have hd0_a : HasDerivAt (fun s => R0 s 0) (V0 t 0) t := hR_d t 0
    rw [h0_eq] at hd0_a
    have hd0_b := hr_d.fun_mul ((Real.hasDerivAt_cos (ν0 t)).comp t (hν0_d1 t))
    have hv0 : V0 t 0 =
        ((eucNorm (R0 t) * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) * Real.cos (ν0 t) -
          eucNorm (R0 t) * Real.sin (ν0 t)) * ν0' t := by
      have hu := hd0_a.unique hd0_b
      rw [hu, hr_fun_eq t]
      dsimp only [Function.comp_def]
      field_simp [(h1ec_pos t).ne']; ring
    have hd1_a : HasDerivAt (fun s => R0 s 1) (V0 t 1) t := hR_d t 1
    rw [h1_eq] at hd1_a
    have hd1_b := hr_d.fun_mul ((Real.hasDerivAt_sin (ν0 t)).comp t (hν0_d1 t))
    have hv1 : V0 t 1 =
        ((eucNorm (R0 t) * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) * Real.sin (ν0 t) +
          eucNorm (R0 t) * Real.cos (ν0 t)) * ν0' t := by
      have hu := hd1_a.unique hd1_b
      rw [hu, hr_fun_eq t]
      dsimp only [Function.comp_def]
      field_simp [(h1ec_pos t).ne']
    exact ⟨hv0, hv1, rfl⟩
  -- Project MacCullagh onto (rhat, νhat) via OrbitalWorkBridge
  have hproj := (maccullagh_planar_components_and_stroke_orbital_change μ M I0 r_p e 1
    hμ hM hI0 hrp he0 he1 zero_lt_one).1 (eucNorm (R0 t)) (ν0 t) (ν0 t + ψf (ν0 t)) (qf (ν0 t))
    (fun k => ρ k t) hr_pos (fun k => hρz k t) (hquad t)
  set r := eucNorm (R0 t)
  set mac := maccullaghAccel μ M (R0 t) (fun k => ρ k t)
  have hR0_eq_pol : R0 t = ![r * Real.cos (ν0 t), r * Real.sin (ν0 t), 0] := hgeom_t.1
  have hmac_eq : mac = maccullaghAccel μ M ![r * Real.cos (ν0 t), r * Real.sin (ν0 t), 0] (fun k => ρ k t) := by
    dsimp only [mac]; rw [hR0_eq_pol]
  change dot3 (maccullaghAccel μ M ![r * Real.cos (ν0 t), r * Real.sin (ν0 t), 0] (fun k => ρ k t))
      ![Real.cos (ν0 t), Real.sin (ν0 t), 0] =
      -(3 * μ * I0) / (4 * M * r ^ 4) * (1 + 3 * qf (ν0 t) * Real.cos (2 * (ν0 t + ψf (ν0 t) - ν0 t))) ∧
    dot3 (maccullaghAccel μ M ![r * Real.cos (ν0 t), r * Real.sin (ν0 t), 0] (fun k => ρ k t))
      ![-Real.sin (ν0 t), Real.cos (ν0 t), 0] =
      (3 * μ * I0) / (2 * M * r ^ 4) * (qf (ν0 t) * Real.sin (2 * (ν0 t + ψf (ν0 t) - ν0 t))) ∧
    maccullaghAccel μ M ![r * Real.cos (ν0 t), r * Real.sin (ν0 t), 0] (fun k => ρ k t) 2 = 0 at hproj
  rw [← hmac_eq] at hproj
  have hsub_ang : ν0 t + ψf (ν0 t) - ν0 t = ψf (ν0 t) := by ring
  rw [hsub_ang] at hproj
  have hdot_r : mac 0 * Real.cos (ν0 t) + mac 1 * Real.sin (ν0 t) =
      -(3 * μ * I0) / (4 * M * r ^ 4) * (1 + 3 * qf (ν0 t) * Real.cos (2 * ψf (ν0 t))) := by
    simpa [dot3, Fin.sum_univ_three] using hproj.1
  have hdot_ν : -(mac 0 * Real.sin (ν0 t)) + mac 1 * Real.cos (ν0 t) =
      (3 * μ * I0) / (2 * M * r ^ 4) * (qf (ν0 t) * Real.sin (2 * ψf (ν0 t))) := by
    have h2 := hproj.2.1
    simp [dot3, Fin.sum_univ_three] at h2
    linarith [h2]
  have hwork : dot3 mac (V0 t) = W_rate (ν0 t) * ν0' t := by
    simp only [dot3, Fin.sum_univ_three, hV0_pol.2.2, mul_zero, add_zero]
    rw [hV0_pol.1, hV0_pol.2.1]
    have hlin : mac 0 * (((r * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) * Real.cos (ν0 t) -
          r * Real.sin (ν0 t)) * ν0' t) +
        mac 1 * (((r * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) * Real.sin (ν0 t) +
          r * Real.cos (ν0 t)) * ν0' t) =
        ((r * (e * Real.sin (ν0 t)) / (1 + e * Real.cos (ν0 t))) *
            (mac 0 * Real.cos (ν0 t) + mac 1 * Real.sin (ν0 t)) +
          r * (-(mac 0 * Real.sin (ν0 t)) + mac 1 * Real.cos (ν0 t))) * ν0' t := by ring
    rw [hlin, hdot_r, hdot_ν]
    dsimp only [W_rate]
    congr 1
    have hr_val : r = p / (1 + e * Real.cos (ν0 t)) := hgeom_t.2.1
    rw [hr_val]
    field_simp [hM.ne', hp.ne', (h1ec_pos t).ne']
    ring
  have htorq : R0 t 0 * mac 1 - R0 t 1 * mac 0 =
      ((3 * μ * I0) / (2 * M * h_ang * p) * (qf (ν0 t) * Real.sin (2 * ψf (ν0 t))) *
        (1 + e * Real.cos (ν0 t))) * ν0' t := by
    have hR0_0 : R0 t 0 = r * Real.cos (ν0 t) := by rw [hR0_eq_pol]; rfl
    have hR0_1 : R0 t 1 = r * Real.sin (ν0 t) := by rw [hR0_eq_pol]; rfl
    have hν'_val : ν0' t = h_ang / r ^ 2 := hgeom_t.2.2
    have hr_val : r = p / (1 + e * Real.cos (ν0 t)) := hgeom_t.2.1
    rw [hR0_0, hR0_1]
    have hrew : r * Real.cos (ν0 t) * mac 1 - r * Real.sin (ν0 t) * mac 0 =
        r * (-(mac 0 * Real.sin (ν0 t)) + mac 1 * Real.cos (ν0 t)) := by ring
    rw [hrew, hdot_ν, hν'_val, hr_val]
    field_simp [hM.ne', hp.ne', hh_pos.ne', (h1ec_pos t).ne']
  exact ⟨hwork, htorq⟩

protected lemma hopfStrokeSmooth_props
    {μ M r_p e q0 L : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hq0 : 0 < q0) (hq1 : q0 < 1) (hL : 0 < L) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let I0 := (2 / 3 : ℝ) * M * L ^ 2
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (keplerE a μ e t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (keplerE a μ e t)
    let ρ := hopfStrokeSmooth a μ e q0 L
    ∃ (ρ' ρ'' : Fin 3 → ℝ → Fin 3 → ℝ),
      (∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t) ∧
      (∀ k t i, HasDerivAt (fun s => ρ' k s i) (ρ'' k t i) t) ∧
      (∀ t i, ∑ k : Fin 3, ρ k t i = 0) ∧
      (∀ t i, ∑ k : Fin 3, ρ' k t i = 0) ∧
      (∀ t i, ∑ k : Fin 3, ρ'' k t i = 0) ∧
      (∀ t, (M / 3) * (∑ k : Fin 3, normSq3 (ρ k t)) = I0) ∧
      (∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L) ∧
      (∀ t, ∑ k : Fin 3, (M / 3) * (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) = 0) ∧
      (∀ t, ∀ k j : Fin 3, k ≠ j → 2 * L ^ 2 * (1 - q0) ≤ normSq3 (fun i => ρ k t i - ρ j t i)) ∧
      ((∫ t in (0 : ℝ)..T_orb, dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t)) =
        9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3)) ∧
      ((∫ t in (0 : ℝ)..T_orb,
        (R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
         R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0)) = 0) := by
  intro a p T_orb I0 R0 V0 ρ
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, hp, hT⟩, _, _, _, _, ⟨hν0_0, hν0_per, hν0_d1_raw, hν0_d2, _⟩⟩
  let E0 := keplerE a μ e
  let ν0 : ℝ → ℝ := fun t => keplerNu e (E0 t)
  let ν0' : ℝ → ℝ := fun t =>
    Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) / (1 - e * Real.cos (E0 t)) ^ 2
  let ν0'' : ℝ → ℝ := fun t =>
    -(2 * Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) * (e * Real.sin (E0 t)) *
      (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))) / (1 - e * Real.cos (E0 t)) ^ 3
  have hν0_d1 : ∀ t, HasDerivAt ν0 (ν0' t) t := hν0_d1_raw
  let u : ℝ → ℝ := fun t => -q0 * Real.sin (ν0 t)
  let β : ℝ → ℝ := fun t => Real.arcsin (u t)
  have hu_abs : ∀ t, |u t| ≤ q0 := by
    intro t; dsimp only [u]; rw [abs_mul, abs_neg, abs_of_pos hq0]
    calc q0 * |Real.sin (ν0 t)| ≤ q0 * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hq0.le
      _ = q0 := mul_one q0
  have hu_lt1 : ∀ t, |u t| < 1 := fun t => lt_of_le_of_lt (hu_abs t) hq1
  have hu_sq_pos : ∀ t, 0 < 1 - (u t) ^ 2 := by
    intro t
    have h1 : (u t) ^ 2 < 1 ^ 2 := by
      rw [← sq_abs (u t)]; exact sq_lt_sq' (by linarith [abs_nonneg (u t), hu_lt1 t]) (hu_lt1 t)
    linarith
  have hsin_β : ∀ t, Real.sin (β t) = u t := fun t =>
    Real.sin_arcsin (by linarith [(abs_le.mp (hu_lt1 t).le).1]) (by linarith [(abs_le.mp (hu_lt1 t).le).2])
  have hcos_β : ∀ t, Real.cos (β t) = Real.sqrt (1 - (u t) ^ 2) := fun t => Real.cos_arcsin (u t)
  have hcos_pos : ∀ t, 0 < Real.cos (β t) := fun t => by
    rw [hcos_β t]; exact Real.sqrt_pos.mpr (hu_sq_pos t)
  let u' : ℝ → ℝ := fun t => -q0 * Real.cos (ν0 t) * ν0' t
  have hu1 : ∀ t, HasDerivAt u (u' t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_sin (ν0 t)).comp t (hν0_d1 t)).const_mul (-q0)
    have hder : -q0 * (Real.cos (ν0 t) * ν0' t) = u' t := by dsimp only [u']; ring
    exact hder ▸ h1
  have hu2 : ∀ t, ∃ w, HasDerivAt u' w t := by
    intro t
    have hc := ((Real.hasDerivAt_cos (ν0 t)).comp t (hν0_d1 t)).const_mul (-q0)
    exact ⟨_, hc.fun_mul (hν0_d2 t)⟩
  choose u'' hu'' using hu2
  let β' : ℝ → ℝ := fun t => u' t / Real.sqrt (1 - (u t) ^ 2)
  have hβ1 : ∀ t, HasDerivAt β (β' t) t := by
    intro t
    have hne1 : u t ≠ -1 := by linarith [(abs_lt.mp (hu_lt1 t)).1]
    have hne2 : u t ≠ 1 := by linarith [(abs_lt.mp (hu_lt1 t)).2]
    have ha1 := (Real.hasDerivAt_arcsin hne1 hne2).comp t (hu1 t)
    have hder : 1 / Real.sqrt (1 - (u t) ^ 2) * u' t = β' t := by
      dsimp only [β']; ring
    exact hder ▸ ha1
  have hβ2 : ∀ t, ∃ w, HasDerivAt β' w t := by
    intro t
    have hden_in : HasDerivAt (fun s => 1 - (u s) ^ 2) (-(2 * u t * u' t)) t := by
      have hsq := (hu1 t).fun_pow 2
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hsq using 1; ring
    have hden := hden_in.sqrt (hu_sq_pos t).ne'
    exact ⟨_, (hu'' t).fun_div hden (Real.sqrt_pos.mpr (hu_sq_pos t)).ne'⟩
  choose β'' hβ'' using hβ2
  let χ' : ℝ → ℝ := fun t => -(2 * ν0' t) / Real.cos (β t)
  let χ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, χ' s
  have hχ'_cont : Continuous χ' := by
    have hν'_c : Continuous ν0' := continuous_iff_continuousAt.mpr (fun t => (hν0_d2 t).continuousAt)
    have hβ_c : Continuous β := continuous_iff_continuousAt.mpr (fun t => (hβ1 t).continuousAt)
    exact (hν'_c.const_mul 2).neg.div (Real.continuous_cos.comp hβ_c) (fun t => (hcos_pos t).ne')
  have hχ1 : ∀ t, HasDerivAt χ (χ' t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right (hχ'_cont.intervalIntegrable 0 t)
      (hχ'_cont.stronglyMeasurableAtFilter _ _) hχ'_cont.continuousAt
  have hχ2 : ∀ t, ∃ w, HasDerivAt χ' w t := by
    intro t
    have hnum := ((hν0_d2 t).const_mul 2).neg
    have hden := (Real.hasDerivAt_cos (β t)).comp t (hβ1 t)
    exact ⟨_, hnum.fun_div hden (hcos_pos t).ne'⟩
  choose χ'' hχ'' using hχ2
  have hg := PerturbedOrbitGain.g4nChart_c2_and_zero_spin M L q0 ν0 ν0' ν0'' β β' β'' χ χ' χ''
    hM hL hν0_d1 hν0_d2 hβ1 hβ'' hχ1 hχ''
    (fun t => by rw [hsin_β t]; exact hu_abs t)
    (fun t => (hcos_pos t).ne')
    (fun _ => rfl)
  rcases hg with ⟨ρ', ρ'', hρ1, hρ2, hb0, hb1, hb2, hρz, hiso, harm, hquad, hspin, hsep⟩
  have hwork_pt := maccullagh_on_kepler_ref_work_and_torque hμ hM hrp he0 he1 hL ρ
    (fun ν => -q0 * Real.sin ν) (fun _ => 0) hρz (fun t => by
      have hqt := hquad t
      rw [hsin_β t] at hqt
      dsimp only
      rw [add_zero]
      exact hqt)
  have hI0 : 0 < I0 := by dsimp only [I0]; positivity
  have hob := (maccullagh_planar_components_and_stroke_orbital_change μ M I0 r_p e q0
    hμ hM hI0 hrp he0 he1 hq0).2.2.1
  have hν'_cont : ContinuousOn ν0' (Set.uIcc 0 T_orb) :=
    (continuous_iff_continuousAt.mpr (fun t => (hν0_d2 t).continuousAt)).continuousOn
  have h0_eval : ν0 0 = 0 := hν0_0
  have hT_eval : ν0 T_orb = 2 * Real.pi := hν0_per
  have hint_E : (∫ t in (0 : ℝ)..T_orb, dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t)) =
      9 * Real.pi * μ * q0 * I0 * e * (4 + e ^ 2) / (16 * M * p ^ 3) := by
    let g : ℝ → ℝ := fun ν =>
      (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * (-q0 * Real.sin ν) * Real.cos (2 * 0)) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν) +
          2 * (-q0 * Real.sin ν) * Real.sin (2 * 0) * (1 + e * Real.cos ν) ^ 3)
    have hfun : (fun t => dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t)) =
        (fun t => (g ∘ ν0) t * ν0' t) := funext (fun t => (hwork_pt t).1)
    rw [hfun, intervalIntegral.integral_comp_mul_deriv (fun t _ => hν0_d1 t) hν'_cont (by dsimp only [g]; fun_prop)]
    rw [h0_eval, hT_eval]
    exact hob.1
  have hint_h : (∫ t in (0 : ℝ)..T_orb,
      (R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
       R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0)) = 0 := by
    have hzero : (fun t => R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
        R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0) = fun _ => 0 := by
      ext t; rw [(hwork_pt t).2, mul_zero, Real.sin_zero, mul_zero, mul_zero, zero_mul, zero_mul]
    rw [hzero, intervalIntegral.integral_zero]
  exact ⟨ρ', ρ'', hρ1, hρ2, hb0, hb1, hb2, hiso, harm, hspin, hsep, hint_E, hint_h⟩

protected lemma hopfStrokeTan_props
    {μ M r_p e q0 L : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hq0 : 0 < q0) (hq1 : q0 < 1) (hL : 0 < L) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let h_ang := Real.sqrt (μ * p)
    let I0 := (2 / 3 : ℝ) * M * L ^ 2
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (keplerE a μ e t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (keplerE a μ e t)
    let ρ := hopfStrokeTan a μ e q0 L
    ∃ (ρ' ρ'' : Fin 3 → ℝ → Fin 3 → ℝ),
      (∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t) ∧
      (∀ k t i, HasDerivAt (fun s => ρ' k s i) (ρ'' k t i) t) ∧
      (∀ t i, ∑ k : Fin 3, ρ k t i = 0) ∧
      (∀ t i, ∑ k : Fin 3, ρ' k t i = 0) ∧
      (∀ t i, ∑ k : Fin 3, ρ'' k t i = 0) ∧
      (∀ t, (M / 3) * (∑ k : Fin 3, normSq3 (ρ k t)) = I0) ∧
      (∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L) ∧
      (∀ t, ∑ k : Fin 3, (M / 3) * (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) = 0) ∧
      (∀ t, ∀ k j : Fin 3, k ≠ j → 2 * L ^ 2 * (1 - q0) ≤ normSq3 (fun i => ρ k t i - ρ j t i)) ∧
      ((∫ t in (0 : ℝ)..T_orb, dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t)) =
        3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3)) ∧
      ((∫ t in (0 : ℝ)..T_orb,
        (R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
         R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0)) =
        3 * Real.pi * μ * q0 * I0 / (M * h_ang * p)) := by
  intro a p T_orb h_ang I0 R0 V0 ρ
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, hp, hT⟩, _, _, _, _, ⟨hν0_0, hν0_per, hν0_d1, hν0_d2, _⟩⟩
  let E0 := keplerE a μ e
  let ν0 : ℝ → ℝ := fun t => keplerNu e (E0 t)
  let ν0' : ℝ → ℝ := fun t =>
    Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) / (1 - e * Real.cos (E0 t)) ^ 2
  let ν0'' : ℝ → ℝ := fun t =>
    -(2 * Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) * (e * Real.sin (E0 t)) *
      (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))) / (1 - e * Real.cos (E0 t)) ^ 3
  let θ : ℝ → ℝ := fun t => ν0 t + Real.pi / 4
  let β0 : ℝ := Real.arcsin q0
  let β : ℝ → ℝ := fun _ => β0
  let χ : ℝ → ℝ := fun t => -(2 / Real.sqrt (1 - q0 ^ 2)) * ν0 t
  let χ' : ℝ → ℝ := fun t => -(2 / Real.sqrt (1 - q0 ^ 2)) * ν0' t
  let χ'' : ℝ → ℝ := fun t => -(2 / Real.sqrt (1 - q0 ^ 2)) * ν0'' t
  have h1q2 : 0 < 1 - q0 ^ 2 := by nlinarith
  have hsin_β0 : Real.sin β0 = q0 := Real.sin_arcsin (by linarith) hq1.le
  have hcos_β0 : Real.cos β0 = Real.sqrt (1 - q0 ^ 2) := Real.cos_arcsin q0
  have hcos_pos : 0 < Real.cos β0 := by rw [hcos_β0]; exact Real.sqrt_pos.mpr h1q2
  have hθ1 : ∀ t, HasDerivAt θ (ν0' t) t := fun t => (hν0_d1 t).add_const (Real.pi / 4)
  have hχ1 : ∀ t, HasDerivAt χ (χ' t) t := fun t => (hν0_d1 t).const_mul _
  have hχ2 : ∀ t, HasDerivAt χ' (χ'' t) t := fun t => (hν0_d2 t).const_mul _
  have hg := PerturbedOrbitGain.g4nChart_c2_and_zero_spin M L q0 θ ν0' ν0'' β (fun _ => 0) (fun _ => 0) χ χ' χ''
    hM hL hθ1 hν0_d2 (fun t => hasDerivAt_const t β0) (fun t => hasDerivAt_const t 0) hχ1 hχ2
    (fun _ => by dsimp only [β]; rw [hsin_β0, abs_of_pos hq0])
    (fun _ => hcos_pos.ne')
    (fun t => by dsimp only [χ', β]; rw [hcos_β0]; ring)
  rcases hg with ⟨ρ', ρ'', hρ1, hρ2, hb0, hb1, hb2, hρz, hiso, harm, hquad, hspin, hsep⟩
  have hwork_pt := maccullagh_on_kepler_ref_work_and_torque hμ hM hrp he0 he1 hL ρ
    (fun _ => q0) (fun _ => Real.pi / 4) hρz (fun t => by
      have hqt := hquad t
      dsimp only [β] at hqt
      rw [hsin_β0] at hqt
      exact hqt)
  have hI0 : 0 < I0 := by dsimp only [I0]; positivity
  have hob := (maccullagh_planar_components_and_stroke_orbital_change μ M I0 r_p e q0
    hμ hM hI0 hrp he0 he1 hq0).2.2.2.2
  have hν'_cont : ContinuousOn ν0' (Set.uIcc 0 T_orb) :=
    (continuous_iff_continuousAt.mpr (fun t => (hν0_d2 t).continuousAt)).continuousOn
  have h0_eval : keplerNu e (keplerE (r_p / (1 - e)) μ e 0) = 0 := hν0_0
  have hT_eval : keplerNu e (keplerE (r_p / (1 - e)) μ e T_orb) = 2 * Real.pi := hν0_per
  have hint_E : (∫ t in (0 : ℝ)..T_orb, dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t)) =
      3 * Real.pi * μ * q0 * I0 * (2 + 3 * e ^ 2) / (2 * M * p ^ 3) := by
    let g : ℝ → ℝ := fun ν =>
      (3 * μ * I0) / (4 * M * p ^ 3) *
        (-(1 + 3 * q0 * Real.cos (2 * (Real.pi / 4))) * (1 + e * Real.cos ν) ^ 2 * (e * Real.sin ν) +
          2 * q0 * Real.sin (2 * (Real.pi / 4)) * (1 + e * Real.cos ν) ^ 3)
    have hfun : (fun t => dot3 (maccullaghAccel μ M (R0 t) (fun k => ρ k t)) (V0 t)) =
        (fun t => (g ∘ ν0) t * ν0' t) := funext (fun t => (hwork_pt t).1)
    rw [hfun, intervalIntegral.integral_comp_mul_deriv (fun t _ => hν0_d1 t) hν'_cont (by dsimp only [g]; fun_prop)]
    rw [h0_eval, hT_eval]
    exact hob.1
  have hint_h : (∫ t in (0 : ℝ)..T_orb,
      (R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
       R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0)) =
      3 * Real.pi * μ * q0 * I0 / (M * h_ang * p) := by
    let g : ℝ → ℝ := fun ν => (3 * μ * q0 * I0) / (2 * M * h_ang * p) * (1 + e * Real.cos ν)
    have hsin_pi2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hfun : (fun t => R0 t 0 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 1 -
        R0 t 1 * maccullaghAccel μ M (R0 t) (fun k => ρ k t) 0) =
        (fun t => (g ∘ ν0) t * ν0' t) := by
      ext t
      rw [(hwork_pt t).2, hsin_pi2, mul_one]
      dsimp only [Function.comp_def, g]; ring
    rw [hfun, intervalIntegral.integral_comp_mul_deriv (fun t _ => hν0_d1 t) hν'_cont (by dsimp only [g]; fun_prop)]
    rw [h0_eval, hT_eval]
    exact hob.2.2.1
  exact ⟨ρ', ρ'', hρ1, hρ2, hb0, hb1, hb2, hiso, harm, hspin, hsep, hint_E, hint_h⟩

/-! ### Section D: Continuity-Bootstrap Grönwall Trajectory Error Bound -/

protected lemma bootstrap_gronwall_trajectory_bound
    {μ M r_p e L : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (ρ : Fin 3 → ℝ → Fin 3 → ℝ)
    (hρ_bary : ∀ t i, ∑ k : Fin 3, ρ k t i = 0)
    (hρ_arm : ∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L)
    (hδ_8 : Real.sqrt 2 * L / r_p ≤ 1 / 8)
    (hδ_gron : 4000 * Real.exp (12 * Real.pi / Real.sqrt ((1 - e) ^ 3)) *
      (Real.sqrt 2 * L / r_p) ^ 2 < 1)
    (R V : ℝ → Fin 3 → ℝ)
    (hR_cont : ∀ i, ContinuousOn (fun t => R t i) (Set.Icc 0 (2 * Real.pi * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ))))
    (hV_cont : ∀ i, ContinuousOn (fun t => V t i) (Set.Icc 0 (2 * Real.pi * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ))))
    (hR_init : ∀ i, R 0 i = keplerR (r_p / (1 - e)) e (keplerE (r_p / (1 - e)) μ e 0) i)
    (hV_init : ∀ i, V 0 i = keplerV (r_p / (1 - e)) μ e (keplerE (r_p / (1 - e)) μ e 0) i)
    (hODE : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi * Real.sqrt ((r_p / (1 - e)) ^ 3 / μ)),
      eucNorm (fun i => R t i - keplerR (r_p / (1 - e)) e (keplerE (r_p / (1 - e)) μ e t) i) ≤ r_p / 4 →
      eucNorm (fun i => V t i - keplerV (r_p / (1 - e)) μ e (keplerE (r_p / (1 - e)) μ e t) i) ≤
        (1 / 4) * Real.sqrt (μ / r_p) →
      (∀ i, HasDerivAt (fun s => R s i) (V t i) t) ∧
      (∀ i, HasDerivAt (fun s => V s i)
        (centralGrav μ (R t) i + tidalAccel μ (R t) (fun a => ρ a t) i) t)) :
    let a := r_p / (1 - e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (keplerE a μ e t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (keplerE a μ e t)
    let δ_p := Real.sqrt 2 * L / r_p
    let E_gron := Real.exp (12 * Real.pi / Real.sqrt ((1 - e) ^ 3))
    ∀ t ∈ Set.Icc (0 : ℝ) T_orb,
      eucNorm (fun i => R t i - R0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * r_p ∧
      eucNorm (fun i => V t i - V0 t i) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) ∧
      eucNorm (fun i => R t i - R0 t i) < r_p / 4 ∧
      eucNorm (fun i => V t i - V0 t i) < (1 / 4) * Real.sqrt (μ / r_p) ∧
      (3 / 4 : ℝ) * r_p ≤ eucNorm (R t) ∧
      0 < normSq3 (R t) ∧
      (∀ k : Fin 3, 0 < normSq3 (fun i => R t i + ρ k t i)) := by
  intro a T_orb R0 V0 δ_p E_gron
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, _, hT⟩, hbounds, hR0_d, hV0_d, _, _⟩
  have h1e : 0 < 1 - e := by linarith
  have hδ_pos : 0 < δ_p := by dsimp only [δ_p]; positivity
  have hE_pos : 0 < E_gron := Real.exp_pos _
  let ω0 := Real.sqrt (μ / r_p ^ 3)
  have hω0_pos : 0 < ω0 := Real.sqrt_pos.mpr (by positivity)
  have hω0_sq : ω0 ^ 2 = μ / r_p ^ 3 := Real.sq_sqrt (by positivity)
  have hω0_rp : ω0 * r_p = Real.sqrt (μ / r_p) := by
    have hsq : (ω0 * r_p) ^ 2 = (Real.sqrt (μ / r_p)) ^ 2 := by
      rw [mul_pow, hω0_sq, Real.sq_sqrt (by positivity)]; field_simp [hrp.ne']
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at h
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
  let u : ℝ → Fin 3 → ℝ := fun t i => R t i - R0 t i
  let w : ℝ → Fin 3 → ℝ := fun t i => V t i - V0 t i
  let W : ℝ → ℝ := fun t => ω0 ^ 2 * normSq3 (u t) + normSq3 (w t)
  let B : ℝ := 1000 * δ_p ^ 2 * (μ / r_p ^ 2)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hB_div_ω0 : B / ω0 = 1000 * δ_p ^ 2 * Real.sqrt (μ / r_p) := by
    dsimp only [B]; rw [← hω0_rp]
    have hμrp2 : μ / r_p ^ 2 = ω0 ^ 2 * r_p := by rw [hω0_sq]; field_simp [hrp.ne']
    rw [hμrp2]; field_simp [hω0_pos.ne']
  let F : ℝ → ℝ := fun t => (W t + B ^ 2 / (12 * ω0 ^ 2)) * Real.exp (-(12 * ω0) * t)
  have hW_nn : ∀ t, 0 ≤ W t := fun t => add_nonneg (mul_nonneg (sq_nonneg _) (PerturbedOrbitGain.p_normSq3_nonneg _)) (PerturbedOrbitGain.p_normSq3_nonneg _)
  have hW0 : W 0 = 0 := by
    have hu0 : ∀ i, u 0 i = 0 := fun i => sub_eq_zero.mpr (hR_init i)
    have hw0 : ∀ i, w 0 i = 0 := fun i => sub_eq_zero.mpr (hV_init i)
    simp only [W, normSq3, Fin.sum_univ_three, hu0, hw0]; ring
  have hW_cont : ContinuousOn W (Set.Icc 0 T_orb) := by
    have hu_c : ∀ i, ContinuousOn (fun t => u t i) (Set.Icc 0 T_orb) := fun i =>
      (hR_cont i).sub (continuous_iff_continuousAt.mpr (fun t => (hR0_d t i).continuousAt)).continuousOn
    have hw_c : ∀ i, ContinuousOn (fun t => w t i) (Set.Icc 0 T_orb) := fun i =>
      (hV_cont i).sub (continuous_iff_continuousAt.mpr (fun t => (hV0_d t i).continuousAt)).continuousOn
    have hns_u : ContinuousOn (fun t => normSq3 (u t)) (Set.Icc 0 T_orb) := by
      have h : (fun t => normSq3 (u t)) = (fun t => (u t 0) ^ 2 + (u t 1) ^ 2 + (u t 2) ^ 2) := by
        ext t; simp only [normSq3, Fin.sum_univ_three]
      rw [h]; exact (((hu_c 0).pow 2).add ((hu_c 1).pow 2)).add ((hu_c 2).pow 2)
    have hns_w : ContinuousOn (fun t => normSq3 (w t)) (Set.Icc 0 T_orb) := by
      have h : (fun t => normSq3 (w t)) = (fun t => (w t 0) ^ 2 + (w t 1) ^ 2 + (w t 2) ^ 2) := by
        ext t; simp only [normSq3, Fin.sum_univ_three]
      rw [h]; exact (((hw_c 0).pow 2).add ((hw_c 1).pow 2)).add ((hw_c 2).pow 2)
    exact (continuousOn_const.mul hns_u).add hns_w
  have hF_cont : ContinuousOn F (Set.Icc 0 T_orb) :=
    (hW_cont.add continuousOn_const).mul ((continuous_const.mul continuous_id).rexp).continuousOn
  let c_thr : ℝ := ((1 / 4 : ℝ) * Real.sqrt (μ / r_p)) ^ 2
  have hc_pos : 0 < c_thr := by dsimp only [c_thr]; positivity
  -- Extracting component bounds from W t ≤ c_thr
  have hW_implies_tube : ∀ t, W t ≤ c_thr →
      eucNorm (u t) ≤ r_p / 4 ∧ eucNorm (w t) ≤ (1 / 4) * Real.sqrt (μ / r_p) := by
    intro t hWle
    have hWle' : ω0 ^ 2 * normSq3 (u t) + normSq3 (w t) ≤ ((1 / 4 : ℝ) * Real.sqrt (μ / r_p)) ^ 2 := hWle
    have hw_sq : (eucNorm (w t)) ^ 2 ≤ ((1 / 4) * Real.sqrt (μ / r_p)) ^ 2 := by
      rw [PerturbedOrbitGain.p_eucNorm_sq]
      linarith [mul_nonneg (sq_nonneg ω0) (PerturbedOrbitGain.p_normSq3_nonneg (u t))]
    have hu_sq : (eucNorm (u t)) ^ 2 ≤ (r_p / 4) ^ 2 := by
      have h1 : ω0 ^ 2 * normSq3 (u t) ≤ c_thr := by
        dsimp only [c_thr]; linarith [PerturbedOrbitGain.p_normSq3_nonneg (w t)]
      have h2 : c_thr = ω0 ^ 2 * (r_p / 4) ^ 2 := by
        dsimp only [c_thr]; rw [← hω0_rp]; ring
      rw [h2] at h1
      rw [PerturbedOrbitGain.p_eucNorm_sq]
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hω0_pos)
    exact ⟨le_of_sq_le_sq hu_sq (by positivity), le_of_sq_le_sq hw_sq (by positivity)⟩
  -- Key differential inequality: whenever t ∈ [0, T_orb] and W t ≤ c_thr, HasDerivAt F F' t with F' ≤ 0
  have hF_deriv_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, W t ≤ c_thr →
      ∃ F' : ℝ, HasDerivAt F F' t ∧ F' ≤ 0 := by
    intro t ht hWle
    obtain ⟨hu_le, hw_le⟩ := hW_implies_tube t hWle
    obtain ⟨hRd, hVd⟩ := hODE t ht hu_le hw_le
    have hu_d : ∀ i, HasDerivAt (fun s => u s i) (w t i) t :=
      fun i => (hRd i).fun_sub (hR0_d t i)
    have hw_d : ∀ i, HasDerivAt (fun s => w s i)
        ((centralGrav μ (R t) i - centralGrav μ (R0 t) i) + tidalAccel μ (R t) (fun k => ρ k t) i) t := by
      intro i
      convert (hVd i).fun_sub (hV0_d t i) using 1; ring
    have hns_u_d : HasDerivAt (fun s => normSq3 (u s)) (2 * dot3 (u t) (w t)) t := by
      have hfun : (fun s => normSq3 (u s)) = (fun s => (u s 0) ^ 2 + (u s 1) ^ 2 + (u s 2) ^ 2) := by
        ext s; simp only [normSq3, Fin.sum_univ_three]
      rw [hfun]
      convert (((hu_d 0).fun_pow 2).fun_add ((hu_d 1).fun_pow 2)).fun_add ((hu_d 2).fun_pow 2) using 1
      simp only [dot3, Fin.sum_univ_three]; ring
    let dG : Fin 3 → ℝ := fun i => centralGrav μ (R t) i - centralGrav μ (R0 t) i
    let aTid : Fin 3 → ℝ := tidalAccel μ (R t) (fun k => ρ k t)
    have hns_w_d : HasDerivAt (fun s => normSq3 (w s)) (2 * dot3 (w t) dG + 2 * dot3 (w t) aTid) t := by
      have hfun : (fun s => normSq3 (w s)) = (fun s => (w s 0) ^ 2 + (w s 1) ^ 2 + (w s 2) ^ 2) := by
        ext s; simp only [normSq3, Fin.sum_univ_three]
      rw [hfun]
      convert (((hw_d 0).fun_pow 2).fun_add ((hw_d 1).fun_pow 2)).fun_add ((hw_d 2).fun_pow 2) using 1
      simp only [dot3, dG, aTid, Fin.sum_univ_three]; ring
    have hW_d : HasDerivAt W (2 * ω0 ^ 2 * dot3 (u t) (w t) + 2 * dot3 (w t) dG + 2 * dot3 (w t) aTid) t := by
      convert (hns_u_d.const_mul (ω0 ^ 2)).fun_add hns_w_d using 1; ring
    have hexp_d : HasDerivAt (fun s => Real.exp (-(12 * ω0) * s))
        (Real.exp (-(12 * ω0) * t) * -(12 * ω0)) t := by
      have hlin : HasDerivAt (fun s => -(12 * ω0) * s) (-(12 * ω0)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(12 * ω0))
      exact hlin.exp
    let W' := 2 * ω0 ^ 2 * dot3 (u t) (w t) + 2 * dot3 (w t) dG + 2 * dot3 (w t) aTid
    have hF_d : HasDerivAt F ((W' - 12 * ω0 * (W t + B ^ 2 / (12 * ω0 ^ 2))) *
        Real.exp (-(12 * ω0) * t)) t := by
      convert (hW_d.add_const (B ^ 2 / (12 * ω0 ^ 2))).fun_mul hexp_d using 1; ring
    -- Bound each term in W'
    have hR0_ge : r_p ≤ eucNorm (R0 t) := (hbounds t).2.1
    have hR_ge : (3 / 4 : ℝ) * r_p ≤ eucNorm (R t) := by
      have hsub := (abs_le.mp (PerturbedOrbitGain.p_abs_eucNorm_sub_le (R t) (R0 t))).1
      change -eucNorm (u t) ≤ eucNorm (R t) - eucNorm (R0 t) at hsub
      linarith
    have hr34_pos : 0 < (3 / 4 : ℝ) * r_p := by positivity
    have ht29 := exact_tidal_and_octupole_remainder_bounds μ M ((3 / 4) * r_p) (Real.sqrt 2 * L)
      hμ hM hr34_pos (by positivity)
    have hdG_bnd : eucNorm dG ≤ 10 * ω0 ^ 2 * eucNorm (u t) := by
      have hlip := ht29.1 (R t) (R0 t) hR_ge (by linarith)
      have hconst : 4 * μ / ((3 / 4 : ℝ) * r_p) ^ 3 ≤ 10 * ω0 ^ 2 := by
        rw [hω0_sq]
        have h1 : 4 * μ / ((3 / 4 : ℝ) * r_p) ^ 3 = (256 / 27 : ℝ) * (μ / r_p ^ 3) := by
          field_simp [hrp.ne']; ring
        rw [h1]; exact mul_le_mul_of_nonneg_right (by norm_num) (div_pos hμ (pow_pos hrp 3)).le
      exact hlip.trans (mul_le_mul_of_nonneg_right hconst (PerturbedOrbitGain.p_eucNorm_nonneg _))
    have haTid_bnd : eucNorm aTid ≤ B := by
      have hρ_le_R4 : Real.sqrt 2 * L ≤ eucNorm (R t) / 4 := by
        have h1 : Real.sqrt 2 * L ≤ (1 / 8) * r_p := by
          have := mul_le_mul_of_nonneg_right hδ_8 hrp.le
          rwa [div_mul_cancel₀ _ hrp.ne'] at this
        linarith
      have htid := (ht29.2.2 (R t) (fun k => ρ k t) (lt_of_lt_of_le hr34_pos hR_ge)
        (hρ_bary t) (fun k => hρ_arm k t) hρ_le_R4).2.1
      have hstep : 300 * μ * (Real.sqrt 2 * L) ^ 2 / (eucNorm (R t)) ^ 4 ≤
          300 * μ * (Real.sqrt 2 * L) ^ 2 / ((3 / 4) * r_p) ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hr34_pos 4)
          (pow_le_pow_left₀ hr34_pos.le hR_ge 4)
      have hconst : 300 * μ * (Real.sqrt 2 * L) ^ 2 / ((3 / 4) * r_p) ^ 4 ≤ B := by
        dsimp only [B, δ_p]
        have h1 : 300 * μ * (Real.sqrt 2 * L) ^ 2 / ((3 / 4 : ℝ) * r_p) ^ 4 =
            (25600 / 27 : ℝ) * ((Real.sqrt 2 * L / r_p) ^ 2 * (μ / r_p ^ 2)) := by
          field_simp [hrp.ne']; ring
        rw [h1]
        have hnn : 0 ≤ (Real.sqrt 2 * L / r_p) ^ 2 * (μ / r_p ^ 2) := by positivity
        exact (mul_le_mul_of_nonneg_right (by norm_num : (25600 / 27 : ℝ) ≤ 1000) hnn).trans (by ring_nf; exact le_rfl)
      exact htid.trans (hstep.trans hconst)
    -- Combine 3 AM-GM terms cleanly without unfolding let-bindings
    set au := eucNorm (u t)
    set aw := eucNorm (w t)
    have hW_eq : W t = (ω0 * au) ^ 2 + aw ^ 2 := by
      dsimp only [W, au, aw]; rw [mul_pow, PerturbedOrbitGain.p_eucNorm_sq, PerturbedOrbitGain.p_eucNorm_sq]
    have hamgm : 2 * (ω0 * au) * aw ≤ W t := by
      rw [hW_eq]
      have hsq : 0 ≤ (ω0 * au - aw) ^ 2 := sq_nonneg _
      have hexp : (ω0 * au) ^ 2 + aw ^ 2 - 2 * (ω0 * au) * aw = (ω0 * au - aw) ^ 2 := by ring
      linarith
    have ht1 : 2 * ω0 ^ 2 * dot3 (u t) (w t) ≤ ω0 * W t := by
      have hd : dot3 (u t) (w t) ≤ au * aw := (le_abs_self _).trans (PerturbedOrbitGain.p_abs_dot3_le _ _)
      calc 2 * ω0 ^ 2 * dot3 (u t) (w t) ≤ 2 * ω0 ^ 2 * (au * aw) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = ω0 * (2 * (ω0 * au) * aw) := by ring
        _ ≤ ω0 * W t := mul_le_mul_of_nonneg_left hamgm hω0_pos.le
    have ht2 : 2 * dot3 (w t) dG ≤ 10 * ω0 * W t := by
      have hd : dot3 (w t) dG ≤ aw * eucNorm dG := (le_abs_self _).trans (PerturbedOrbitGain.p_abs_dot3_le _ _)
      have h1 : dot3 (w t) dG ≤ aw * (10 * ω0 ^ 2 * au) :=
        hd.trans (mul_le_mul_of_nonneg_left hdG_bnd (PerturbedOrbitGain.p_eucNorm_nonneg _))
      calc 2 * dot3 (w t) dG ≤ 2 * (aw * (10 * ω0 ^ 2 * au)) := by linarith
        _ = 10 * ω0 * (2 * (ω0 * au) * aw) := by ring
        _ ≤ 10 * ω0 * W t := mul_le_mul_of_nonneg_left hamgm (by positivity)
    have ht3 : 2 * dot3 (w t) aTid ≤ ω0 * W t + B ^ 2 / ω0 := by
      have hd : dot3 (w t) aTid ≤ aw * eucNorm aTid := (le_abs_self _).trans (PerturbedOrbitGain.p_abs_dot3_le _ _)
      have h1 : dot3 (w t) aTid ≤ aw * B :=
        hd.trans (mul_le_mul_of_nonneg_left haTid_bnd (PerturbedOrbitGain.p_eucNorm_nonneg _))
      have hsq : 2 * ω0 * aw * B ≤ ω0 ^ 2 * aw ^ 2 + B ^ 2 := by
        have h0 : 0 ≤ (ω0 * aw - B) ^ 2 := sq_nonneg _
        have hexp : ω0 ^ 2 * aw ^ 2 + B ^ 2 - 2 * ω0 * aw * B = (ω0 * aw - B) ^ 2 := by ring
        linarith
      have hdiv : 2 * aw * B ≤ ω0 * aw ^ 2 + B ^ 2 / ω0 := by
        have hrew : ω0 * (2 * aw * B) ≤ ω0 * (ω0 * aw ^ 2 + B ^ 2 / ω0) := by
          have : ω0 * (ω0 * aw ^ 2 + B ^ 2 / ω0) = ω0 ^ 2 * aw ^ 2 + B ^ 2 := by
            field_simp [hω0_pos.ne']
          rw [this]; linarith
        exact le_of_mul_le_mul_left hrew hω0_pos
      have hwW : aw ^ 2 ≤ W t := by
        rw [hW_eq]; linarith [sq_nonneg (ω0 * au)]
      have hωwW : ω0 * aw ^ 2 ≤ ω0 * W t := mul_le_mul_of_nonneg_left hwW hω0_pos.le
      linarith
    have hW'_le : W' ≤ 12 * ω0 * (W t + B ^ 2 / (12 * ω0 ^ 2)) := by
      have hrew : 12 * ω0 * (W t + B ^ 2 / (12 * ω0 ^ 2)) = 12 * ω0 * W t + B ^ 2 / ω0 := by
        field_simp [hω0_pos.ne']
      rw [hrew]; dsimp only [W']; linarith only [ht1, ht2, ht3]
    refine ⟨_, hF_d, mul_nonpos_of_nonpos_of_nonneg (by linarith only [hW'_le]) (Real.exp_pos _).le⟩
  -- Deduce F t ≤ F 0 implies W t ≤ (1000 * E_gron * δ_p^2 * √(μ/r_p))^2 < c_thr
  have hF_le_implies_W : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, F t ≤ F 0 →
      W t ≤ (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 ∧ W t < c_thr := by
    intro t ht hFle
    have hF0 : F 0 = B ^ 2 / (12 * ω0 ^ 2) := by
      dsimp only [F]; rw [hW0, zero_add, mul_zero, Real.exp_zero, mul_one]
    rw [hF0] at hFle
    have hW_exp : W t ≤ (B / ω0) ^ 2 * Real.exp (12 * ω0 * t) := by
      have hm := mul_le_mul_of_nonneg_right hFle (Real.exp_pos (12 * ω0 * t)).le
      have hexp_mul : Real.exp (-(12 * ω0) * t) * Real.exp (12 * ω0 * t) = 1 := by
        rw [← Real.exp_add]; simp
      dsimp only [F] at hm
      rw [mul_assoc, hexp_mul, mul_one] at hm
      have h12 : B ^ 2 / (12 * ω0 ^ 2) ≤ (B / ω0) ^ 2 := by
        rw [div_pow]
        have hrew : B ^ 2 / (12 * ω0 ^ 2) = (1 / 12 : ℝ) * (B ^ 2 / ω0 ^ 2) := by ring
        rw [hrew]
        have := mul_le_mul_of_nonneg_right (by norm_num : (1 / 12 : ℝ) ≤ 1)
          (div_nonneg (sq_nonneg B) (sq_nonneg ω0))
        rwa [one_mul] at this
      have hnn1 : 0 ≤ B ^ 2 / (12 * ω0 ^ 2) := by positivity
      calc W t ≤ W t + B ^ 2 / (12 * ω0 ^ 2) := by linarith only [hnn1]
        _ ≤ (B ^ 2 / (12 * ω0 ^ 2)) * Real.exp (12 * ω0 * t) := hm
        _ ≤ (B / ω0) ^ 2 * Real.exp (12 * ω0 * t) :=
          mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    have hexp_le : Real.exp (12 * ω0 * t) ≤ E_gron ^ 2 := by
      have h1 : 12 * ω0 * t ≤ 12 * ω0 * T_orb :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      have h2 : 12 * ω0 * T_orb = 2 * (12 * Real.pi / Real.sqrt ((1 - e) ^ 3)) := by
        rw [mul_assoc, hω0_T]; ring
      calc Real.exp (12 * ω0 * t) ≤ Real.exp (12 * ω0 * T_orb) := Real.exp_le_exp.mpr h1
        _ = Real.exp (2 * (12 * Real.pi / Real.sqrt ((1 - e) ^ 3))) := by rw [h2]
        _ = E_gron ^ 2 := by dsimp only [E_gron]; rw [sq, ← Real.exp_add]; ring_nf
    have hW_bnd : W t ≤ (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 := by
      calc W t ≤ (B / ω0) ^ 2 * Real.exp (12 * ω0 * t) := hW_exp
        _ ≤ (B / ω0) ^ 2 * E_gron ^ 2 := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
        _ = (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 := by rw [hB_div_ω0]; ring
    have hstrict : (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 < c_thr := by
      dsimp only [c_thr]
      have hlt : 1000 * E_gron * δ_p ^ 2 < 1 / 4 := by linarith only [hδ_gron]
      have hlt2 : 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) < (1 / 4) * Real.sqrt (μ / r_p) :=
        mul_lt_mul_of_pos_right hlt (Real.sqrt_pos.mpr (div_pos hμ hrp))
      have hpos_lhs : 0 < 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) := by positivity
      exact sq_lt_sq' (by linarith only [hpos_lhs, hlt2]) hlt2
    exact ⟨hW_bnd, lt_of_le_of_lt hW_bnd hstrict⟩
  -- Continuity bootstrap: prove W t < c_thr for all t ∈ [0, T_orb]
  have hW_all_lt : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, W t < c_thr := by
    let S : Set ℝ := Set.Icc (0 : ℝ) T_orb ∩ W ⁻¹' Set.Ici c_thr
    by_contra hnot
    push Not at hnot
    obtain ⟨t_bad, ht_bad_mem, ht_bad_ge⟩ := hnot
    have hS_ne : S.Nonempty := ⟨t_bad, ht_bad_mem, ht_bad_ge⟩
    have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
    have hS_closed : IsClosed S :=
      hW_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t_star := sInf S
    have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_star_Icc : t_star ∈ Set.Icc (0 : ℝ) T_orb := ht_star_mem.1
    have ht_star_ge : c_thr ≤ W t_star := ht_star_mem.2
    have hF_anti : AntitoneOn F (Set.Icc (0 : ℝ) t_star) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t_star)
      · exact hF_cont.mono (Set.Icc_subset_Icc_right ht_star_Icc.2)
      · intro x hx
        rw [interior_Icc] at hx
        have hx_Icc : x ∈ Set.Icc (0 : ℝ) T_orb := ⟨hx.1.le, hx.2.le.trans ht_star_Icc.2⟩
        have hx_lt : W x < c_thr := by
          by_contra hge; push Not at hge
          have hle : t_star ≤ x := csInf_le hS_bdd ⟨hx_Icc, hge⟩
          linarith only [hle, hx.2]
        obtain ⟨_, hd, _⟩ := hF_deriv_nonpos x hx_Icc hx_lt.le
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_Icc : x ∈ Set.Icc (0 : ℝ) T_orb := ⟨hx.1.le, hx.2.le.trans ht_star_Icc.2⟩
        have hx_lt : W x < c_thr := by
          by_contra hge; push Not at hge
          have hle : t_star ≤ x := csInf_le hS_bdd ⟨hx_Icc, hge⟩
          linarith only [hle, hx.2]
        obtain ⟨_, hd, hle⟩ := hF_deriv_nonpos x hx_Icc hx_lt.le
        rwa [hd.deriv]
    have hF_star_le : F t_star ≤ F 0 :=
      hF_anti ⟨le_rfl, ht_star_Icc.1⟩ ⟨ht_star_Icc.1, le_rfl⟩ ht_star_Icc.1
    have hlt := (hF_le_implies_W t_star ht_star_Icc hF_star_le).2
    linarith only [ht_star_ge, hlt]
  -- Now F is antitone on the entire interval [0, T_orb]
  have hF_anti_all : AntitoneOn F (Set.Icc (0 : ℝ) T_orb) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T_orb) hF_cont
    · intro x hx
      rw [interior_Icc] at hx
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) T_orb := ⟨hx.1.le, hx.2.le⟩
      obtain ⟨_, hd, _⟩ := hF_deriv_nonpos x hx_Icc (hW_all_lt x hx_Icc).le
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_Icc : x ∈ Set.Icc (0 : ℝ) T_orb := ⟨hx.1.le, hx.2.le⟩
      obtain ⟨_, hd, hle⟩ := hF_deriv_nonpos x hx_Icc (hW_all_lt x hx_Icc).le
      rwa [hd.deriv]
  intro t ht
  have hF_t_le : F t ≤ F 0 := hF_anti_all ⟨le_rfl, hT.le⟩ ht ht.1
  have hW_t := (hF_le_implies_W t ht hF_t_le).1
  have hW_t' : ω0 ^ 2 * normSq3 (u t) + normSq3 (w t) ≤
      (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 := hW_t
  have hu_bnd : eucNorm (u t) ≤ 1000 * E_gron * δ_p ^ 2 * r_p := by
    have hsq : (eucNorm (u t)) ^ 2 ≤ (1000 * E_gron * δ_p ^ 2 * r_p) ^ 2 := by
      have h1 : ω0 ^ 2 * normSq3 (u t) ≤ (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 := by
        linarith only [hW_t', PerturbedOrbitGain.p_normSq3_nonneg (w t)]
      rw [← hω0_rp] at h1
      have h2 : (1000 * E_gron * δ_p ^ 2 * (ω0 * r_p)) ^ 2 =
          ω0 ^ 2 * (1000 * E_gron * δ_p ^ 2 * r_p) ^ 2 := by ring
      rw [h2] at h1
      rw [PerturbedOrbitGain.p_eucNorm_sq]
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hω0_pos)
    exact le_of_sq_le_sq hsq (by positivity)
  have hw_bnd : eucNorm (w t) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) := by
    have hsq : (eucNorm (w t)) ^ 2 ≤ (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 := by
      rw [PerturbedOrbitGain.p_eucNorm_sq]
      have hnn := mul_nonneg (sq_nonneg ω0) (PerturbedOrbitGain.p_normSq3_nonneg (u t))
      linarith only [hW_t', hnn]
    exact le_of_sq_le_sq hsq (by positivity)
  have hfac_lt : 1000 * E_gron * δ_p ^ 2 < 1 / 4 := by linarith only [hδ_gron]
  have hu_lt : eucNorm (u t) < r_p / 4 := by
    have h1 := mul_lt_mul_of_pos_right hfac_lt hrp
    have h2 : (1 / 4 : ℝ) * r_p = r_p / 4 := by ring
    exact lt_of_le_of_lt hu_bnd (h2 ▸ h1)
  have hw_lt : eucNorm (w t) < (1 / 4) * Real.sqrt (μ / r_p) :=
    lt_of_le_of_lt hw_bnd (mul_lt_mul_of_pos_right hfac_lt (Real.sqrt_pos.mpr (div_pos hμ hrp)))
  have hR_ge : (3 / 4 : ℝ) * r_p ≤ eucNorm (R t) := by
    have hsub := (abs_le.mp (PerturbedOrbitGain.p_abs_eucNorm_sub_le (R t) (R0 t))).1
    change -eucNorm (u t) ≤ eucNorm (R t) - eucNorm (R0 t) at hsub
    have hR0_t := (hbounds t).2.1
    linarith only [hsub, hu_lt, hR0_t]
  have hR_ns : 0 < normSq3 (R t) := (PerturbedOrbitGain.p_eucNorm_pos_iff (R t)).mp (by linarith only [hrp, hR_ge])
  have hrk_ns : ∀ k : Fin 3, 0 < normSq3 (fun i => R t i + ρ k t i) := by
    have hρ_le_R4 : Real.sqrt 2 * L ≤ eucNorm (R t) / 4 := by
      have h1 : Real.sqrt 2 * L ≤ (1 / 8) * r_p := by
        have := mul_le_mul_of_nonneg_right hδ_8 hrp.le
        rwa [div_mul_cancel₀ _ hrp.ne'] at this
      linarith only [h1, hR_ge, hrp]
    exact ((exact_tidal_and_octupole_remainder_bounds μ M ((3 / 4) * r_p) (Real.sqrt 2 * L)
      hμ hM (by positivity) (by positivity)).2.2 (R t) (fun k => ρ k t)
      (by linarith only [hrp, hR_ge]) (hρ_bary t) (fun k => hρ_arm k t) hρ_le_R4).1
  exact ⟨hu_bnd, hw_bnd, hu_lt, hw_lt, hR_ge, hR_ns, hrk_ns⟩

/-! ### Section E: Global Picard–Lindelöf Existence of Actual 3-Body Solutions -/

protected lemma picard_lindelof_actual_3body_existence
    {μ M r_p e L : ℝ} (hμ : 0 < μ) (hM : 0 < M) (hrp : 0 < r_p)
    (he0 : 0 < e) (he1 : e < 1) (hL : 0 < L)
    (ρ ρ' ρ'' : Fin 3 → ℝ → Fin 3 → ℝ)
    (hρ1 : ∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t)
    (hρ2 : ∀ k t i, HasDerivAt (fun s => ρ' k s i) (ρ'' k t i) t)
    (hρ_bary : ∀ t i, ∑ k : Fin 3, ρ k t i = 0)
    (hρ'_bary : ∀ t i, ∑ k : Fin 3, ρ' k t i = 0)
    (hρ''_bary : ∀ t i, ∑ k : Fin 3, ρ'' k t i = 0)
    (hρ_arm : ∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L)
    (hδ_8 : Real.sqrt 2 * L / r_p ≤ 1 / 8)
    (hδ_gron : 4000 * Real.exp (12 * Real.pi / Real.sqrt ((1 - e) ^ 3)) *
      (Real.sqrt 2 * L / r_p) ^ 2 < 1) :
    let a := r_p / (1 - e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (keplerE a μ e t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (keplerE a μ e t)
    ∃ r v acc F_int, IsActual3BodySolution μ M T_orb ρ R0 V0 r v acc F_int := by
  intro a T_orb R0 V0
  have hk := PerturbedOrbitGain.kepler_reference_ode_and_bounds hμ hrp he0 he1
  rcases hk with ⟨⟨ha, _, hT⟩, hbounds, hR0_d, hV0_d, _, _⟩
  let E := (Fin 3 → ℝ) × (Fin 3 → ℝ)
  let c_u : ℝ := r_p / 4
  let c_w : ℝ := (1 / 4 : ℝ) * Real.sqrt (μ / r_p)
  let r_safe : ℝ := (3 / 8 : ℝ) * r_p
  have hcu_pos : 0 < c_u := by dsimp only [c_u]; positivity
  have hcw_pos : 0 < c_w := by dsimp only [c_w]; positivity
  have hrs_pos : 0 < r_safe := by dsimp only [r_safe]; positivity
  have hρ_le_8 : Real.sqrt 2 * L ≤ (1 / 8 : ℝ) * r_p := by
    have := mul_le_mul_of_nonneg_right hδ_8 hrp.le
    rwa [div_mul_cancel₀ _ hrp.ne'] at this
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  -- Lower bound on clamped mass radius for ALL t ∈ ℝ, ALL u : Fin 3 → ℝ
  have hr_clamped_ge : ∀ (t : ℝ) (u : Fin 3 → ℝ) (k : Fin 3),
      r_safe ≤ eucNorm (fun j => R0 t j + clampVec c_u u j + ρ k t j) := by
    intro t u k
    have htri1 : eucNorm (R0 t) ≤ eucNorm (fun j => R0 t j + clampVec c_u u j + ρ k t j) +
        eucNorm (fun j => -(clampVec c_u u j + ρ k t j)) := by
      have heq : R0 t = fun j => (R0 t j + clampVec c_u u j + ρ k t j) + (-(clampVec c_u u j + ρ k t j)) := by
        ext j; ring
      conv_lhs => rw [heq]
      exact PerturbedOrbitGain.p_eucNorm_add_le _ _
    have hneg : eucNorm (fun j => -(clampVec c_u u j + ρ k t j)) =
        eucNorm (fun j => clampVec c_u u j + ρ k t j) := by
      dsimp only [eucNorm]; congr 1; simp only [normSq3, Fin.sum_univ_three]; ring
    have htri2 := PerturbedOrbitGain.p_eucNorm_add_le (clampVec c_u u) (ρ k t)
    have hcu_bnd : eucNorm (clampVec c_u u) ≤ Real.sqrt 3 * c_u := PerturbedOrbitGain.clampVec_eucNorm_le hcu_pos.le u
    have hcu_half : Real.sqrt 3 * c_u ≤ (1 / 2 : ℝ) * r_p := by
      dsimp only [c_u]; nlinarith
    have hR0_ge : r_p ≤ eucNorm (R0 t) := (hbounds t).2.1
    have hρk : eucNorm (ρ k t) ≤ (1 / 8 : ℝ) * r_p := (hρ_arm k t).trans hρ_le_8
    dsimp only [r_safe]
    linarith
  -- Globally bounded, globally Lipschitz clamped deviation vector field
  let f : ℝ → E → E := fun t x =>
    (clampVec c_w x.2,
     fun i => ((1 / 3 : ℝ) * ∑ k : Fin 3,
       centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) - centralGrav μ (R0 t) i)
  let K_real : ℝ := max 1 (8 * μ / r_safe ^ 3)
  let L_real : ℝ := max c_w (2 * μ / r_safe ^ 2)
  have hK_nn : 0 ≤ K_real := le_trans zero_le_one (le_max_left _ _)
  have hL_nn : 0 ≤ L_real := le_trans hcw_pos.le (le_max_left _ _)
  let K_pic : ℝ≥0 := ⟨K_real, hK_nn⟩
  let L_pic : ℝ≥0 := ⟨L_real, hL_nn⟩
  let tmin : ℝ := -1
  let tmax : ℝ := T_orb + 1
  let t0 : Set.Icc tmin tmax := ⟨0, by dsimp only [tmin, tmax]; linarith, by dsimp only [tmin, tmax]; linarith⟩
  let M_dt : ℝ≥0 := ⟨max (tmax - t0) (t0 - tmin),
    le_trans (by dsimp only [t0, tmin]; norm_num : (0 : ℝ) ≤ t0 - tmin) (le_max_right _ _)⟩
  let a_pic : ℝ≥0 := L_pic * M_dt
  have hcg_norm : ∀ v : Fin 3 → ℝ, r_safe ≤ eucNorm v → eucNorm (centralGrav μ v) ≤ μ / r_safe ^ 2 := by
    intro v hv
    have hv_pos : 0 < eucNorm v := lt_of_lt_of_le hrs_pos hv
    set cv := -μ / (eucNorm v) ^ 3
    have hrew : centralGrav μ v = fun i => cv * v i := by
      ext i; dsimp only [centralGrav, cv]; ring
    have heuc : eucNorm (centralGrav μ v) = μ / (eucNorm v) ^ 2 := by
      rw [hrew]
      have hsm : eucNorm (fun i => cv * v i) = |cv| * eucNorm v := by
        dsimp only [eucNorm]
        have hns : normSq3 (fun i => cv * v i) = cv ^ 2 * normSq3 v := by
          simp only [normSq3, Fin.sum_univ_three]; ring
        rw [hns, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
      rw [hsm]; dsimp only [cv]
      rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < μ / (eucNorm v) ^ 3)]
      field_simp [hv_pos.ne']
    rw [heuc]
    exact div_le_div_of_nonneg_left hμ.le (sq_pos_of_pos hrs_pos) (pow_le_pow_left₀ hrs_pos.le hv 2)
  have hpl : IsPicardLindelof f t0 (0 : E) a_pic 0 L_pic K_pic := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- lipschitzOnWith
      intro t _
      apply LipschitzWith.lipschitzOnWith
      rw [lipschitzWith_iff_norm_sub_le]
      intro x y
      rw [Prod.norm_def]
      apply max_le
      · -- First component: clampVec c_w is 1-Lipschitz
        have h1 : ‖(f t x - f t y).1‖ ≤ ‖x.2 - y.2‖ := by
          rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
          intro i
          change |clampR c_w (x.2 i) - clampR c_w (y.2 i)| ≤ ‖x.2 - y.2‖
          exact (PerturbedOrbitGain.clampR_lipschitz c_w (x.2 i) (y.2 i)).trans
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x.2 - y.2) i)
        have h2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := le_max_right _ _
        have h3 : (1 : ℝ) ≤ K_pic := le_max_left _ _
        calc ‖(f t x - f t y).1‖ ≤ 1 * ‖x - y‖ := by linarith
          _ ≤ ↑K_pic * ‖x - y‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      · -- Second component: average of centralGrav Lipschitz via Theorem 29
        have hlip_cg := (exact_tidal_and_octupole_remainder_bounds μ M r_safe 0 hμ hM hrs_pos le_rfl).1
        have hdiff_eq : (f t x - f t y).2 = fun i =>
            (1 / 3 : ℝ) * ∑ k : Fin 3,
              (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
               centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i) := by
          ext i
          change (f t x).2 i - (f t y).2 i = _
          dsimp only [f]; simp only [Fin.sum_univ_three]; ring
        rw [hdiff_eq]
        have hterm : ∀ k : Fin 3,
            eucNorm (fun i => centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
              centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i) ≤
            (8 * μ / r_safe ^ 3) * ‖x - y‖ := by
          intro k
          have h1 := hlip_cg _ _ (hr_clamped_ge t x.1 k) (hr_clamped_ge t y.1 k)
          have hsub_eq : (fun j => (R0 t j + clampVec c_u x.1 j + ρ k t j) -
              (R0 t j + clampVec c_u y.1 j + ρ k t j)) =
              (fun j => clampVec c_u x.1 j - clampVec c_u y.1 j) := by ext j; ring
          rw [hsub_eq] at h1
          have h2 : eucNorm (fun j => clampVec c_u x.1 j - clampVec c_u y.1 j) ≤
              2 * ‖x - y‖ := by
            calc eucNorm (fun j => clampVec c_u x.1 j - clampVec c_u y.1 j)
                ≤ eucNorm (fun j => x.1 j - y.1 j) := PerturbedOrbitGain.clampVec_eucNorm_lipschitz c_u x.1 y.1
              _ ≤ Real.sqrt 3 * ‖x.1 - y.1‖ := PerturbedOrbitGain.p_eucNorm_le_sqrt3_norm (x.1 - y.1)
              _ ≤ 2 * ‖x.1 - y.1‖ := mul_le_mul_of_nonneg_right hsqrt3_lt2.le (norm_nonneg _)
              _ ≤ 2 * ‖x - y‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
          calc eucNorm _ ≤ (4 * μ / r_safe ^ 3) * (2 * ‖x - y‖) :=
                h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ = (8 * μ / r_safe ^ 3) * ‖x - y‖ := by ring
        have hsum_euc : eucNorm (fun i => (1 / 3 : ℝ) * ∑ k : Fin 3,
            (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
             centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i)) ≤
            (8 * μ / r_safe ^ 3) * ‖x - y‖ := by
          have hsm : ∀ (c : ℝ) (v : Fin 3 → ℝ), 0 ≤ c → eucNorm (fun i => c * v i) = c * eucNorm v := by
            intro c v hc; dsimp only [eucNorm]
            have hns : normSq3 (fun i => c * v i) = c ^ 2 * normSq3 v := by
              simp only [normSq3, Fin.sum_univ_three]; ring
            rw [hns, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
          rw [hsm (1 / 3) _ (by norm_num)]
          have htri : eucNorm (fun i => ∑ k : Fin 3,
              (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
               centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i)) ≤
              ∑ k : Fin 3, eucNorm (fun i =>
                centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
                centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i) := by
            have hrew : (fun i => ∑ k : Fin 3,
                (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
                 centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i)) =
                fun i => ((centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 0 t j) i -
                  centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ 0 t j) i) +
                  (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 1 t j) i -
                  centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ 1 t j) i)) +
                  (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 2 t j) i -
                  centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ 2 t j) i) := by
              ext i; simp only [Fin.sum_univ_three]
            rw [hrew, Fin.sum_univ_three]
            exact (PerturbedOrbitGain.p_eucNorm_add_le _ _).trans (add_le_add (PerturbedOrbitGain.p_eucNorm_add_le _ _) le_rfl)
          have htot : ∑ k : Fin 3, eucNorm (fun i =>
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
              centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i) ≤
              3 * ((8 * μ / r_safe ^ 3) * ‖x - y‖) := by
            rw [Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2]
          linarith [htri.trans htot]
        have hK2 : 8 * μ / r_safe ^ 3 ≤ K_pic := le_max_right _ _
        calc ‖_‖ ≤ eucNorm _ := PerturbedOrbitGain.p_norm_le_eucNorm _
          _ ≤ (8 * μ / r_safe ^ 3) * ‖x - y‖ := hsum_euc
          _ ≤ ↑K_pic * ‖x - y‖ := mul_le_mul_of_nonneg_right hK2 (norm_nonneg _)
    · -- continuousOn in time
      intro x _
      apply Continuous.continuousOn
      apply Continuous.prodMk continuous_const
      apply continuous_pi
      intro i
      have hR0_c : ∀ j, Continuous (fun t => R0 t j) :=
        fun j => continuous_iff_continuousAt.mpr (fun t => (hR0_d t j).continuousAt)
      have hρ_c : ∀ k j, Continuous (fun t => ρ k t j) :=
        fun k j => continuous_iff_continuousAt.mpr (fun t => (hρ1 k t j).continuousAt)
      have hcg_c : ∀ (v : ℝ → Fin 3 → ℝ), (∀ j, Continuous (fun t => v t j)) →
          (∀ t, 0 < eucNorm (v t)) → Continuous (fun t => centralGrav μ (v t) i) := by
        intro v hv hpos
        dsimp only [centralGrav, eucNorm, normSq3]
        have hns_c : Continuous (fun t => ∑ j : Fin 3, (v t j) ^ 2) := by
          have hfun : (fun t => ∑ j : Fin 3, (v t j) ^ 2) =
              fun t => ((v t 0) ^ 2 + (v t 1) ^ 2) + (v t 2) ^ 2 := by
            ext t; simp only [Fin.sum_univ_three]
          rw [hfun]; exact (((hv 0).pow 2).add ((hv 1).pow 2)).add ((hv 2).pow 2)
        exact (continuous_const.mul (hv i)).div ((hns_c.sqrt).pow 3)
          (fun t => (pow_pos (hpos t) 3).ne')
      have hterm_c : ∀ k : Fin 3,
          Continuous (fun t => centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) :=
        fun k => hcg_c _ (fun j => ((hR0_c j).add continuous_const).add (hρ_c k j))
          (fun t => lt_of_lt_of_le hrs_pos (hr_clamped_ge t x.1 k))
      have hR0_cg_c : Continuous (fun t => centralGrav μ (R0 t) i) :=
        hcg_c R0 hR0_c (fun t => lt_of_lt_of_le hrp (hbounds t).2.1)
      have hsum_c : Continuous (fun t => ∑ k : Fin 3,
          centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) := by
        have hfun : (fun t => ∑ k : Fin 3,
            centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) =
            fun t => (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 0 t j) i +
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 1 t j) i) +
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 2 t j) i := by
          ext t; simp only [Fin.sum_univ_three]
        rw [hfun]; exact ((hterm_c 0).add (hterm_c 1)).add (hterm_c 2)
      exact (continuous_const.mul hsum_c).sub hR0_cg_c
    · -- norm_le
      intro t _ x _
      rw [Prod.norm_def]
      apply max_le
      · have h1 : ‖clampVec c_w x.2‖ ≤ c_w := by
          rw [pi_norm_le_iff_of_nonneg hcw_pos.le]
          intro i; exact PerturbedOrbitGain.clampR_abs_le hcw_pos.le (x.2 i)
        exact h1.trans (le_max_left _ _)
      · have heuc2 : eucNorm (f t x).2 ≤ 2 * μ / r_safe ^ 2 := by
          have hrew : (f t x).2 = fun i =>
              ((1 / 3 : ℝ) * ∑ k : Fin 3,
                centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) +
              (-centralGrav μ (R0 t) i) := by ext i; dsimp only [f]; ring
          rw [hrew]
          have htri1 := PerturbedOrbitGain.p_eucNorm_add_le
            (fun i => (1 / 3 : ℝ) * ∑ k : Fin 3,
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i)
            (fun i => -centralGrav μ (R0 t) i)
          have hneg : eucNorm (fun i => -centralGrav μ (R0 t) i) = eucNorm (centralGrav μ (R0 t)) := by
            dsimp only [eucNorm]; congr 1; simp only [normSq3, Fin.sum_univ_three]; ring
          have h1 : eucNorm (centralGrav μ (R0 t)) ≤ μ / r_safe ^ 2 :=
            hcg_norm (R0 t) (by dsimp only [r_safe]; linarith [(hbounds t).2.1])
          have hsm : eucNorm (fun i => (1 / 3 : ℝ) * ∑ k : Fin 3,
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) =
              (1 / 3 : ℝ) * eucNorm (fun i => ∑ k : Fin 3,
                centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) := by
            dsimp only [eucNorm]
            have hns : normSq3 (fun i => (1 / 3 : ℝ) * ∑ k : Fin 3,
                centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) =
                (1 / 3 : ℝ) ^ 2 * normSq3 (fun i => ∑ k : Fin 3,
                  centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) := by
              simp only [normSq3, Fin.sum_univ_three]; ring
            rw [hns, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          have hsum3 : eucNorm (fun i => ∑ k : Fin 3,
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) ≤
              3 * (μ / r_safe ^ 2) := by
            have hrew2 : (fun i => ∑ k : Fin 3,
                centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) =
                fun i => (centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 0 t j) i +
                  centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 1 t j) i) +
                  centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 2 t j) i := by
              ext i; simp only [Fin.sum_univ_three]
            rw [hrew2]
            have hb0 := hcg_norm _ (hr_clamped_ge t x.1 0)
            have hb1 := hcg_norm _ (hr_clamped_ge t x.1 1)
            have hb2 := hcg_norm _ (hr_clamped_ge t x.1 2)
            set v0 : Fin 3 → ℝ := centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 0 t j)
            set v1 : Fin 3 → ℝ := centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 1 t j)
            set v2 : Fin 3 → ℝ := centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ 2 t j)
            have ht1 := PerturbedOrbitGain.p_eucNorm_add_le (fun i => v0 i + v1 i) v2
            have ht2 := PerturbedOrbitGain.p_eucNorm_add_le v0 v1
            linarith only [ht1, ht2, hb0, hb1, hb2]
          rw [hneg, hsm] at htri1
          have h2 : 2 * μ / r_safe ^ 2 = 2 * (μ / r_safe ^ 2) := by ring
          linarith only [htri1, h1, hsum3, h2]
        exact (PerturbedOrbitGain.p_norm_le_eucNorm (f t x).2).trans (heuc2.trans (le_max_right _ _))
    · -- mul_max_le
      change (L_pic : ℝ) * (M_dt : ℝ) ≤ ((L_pic * M_dt : ℝ≥0) : ℝ) - (0 : ℝ)
      rw [sub_zero, NNReal.coe_mul]
  -- Invoke Mathlib4 Picard-Lindelöf global existence on [-1, T_orb + 1]
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let u : ℝ → Fin 3 → ℝ := fun t => (α t).1
  let w : ℝ → Fin 3 → ℝ := fun t => (α t).2
  let R : ℝ → Fin 3 → ℝ := fun t i => R0 t i + u t i
  let V : ℝ → Fin 3 → ℝ := fun t i => V0 t i + w t i
  -- Upgrade HasDerivWithinAt on [-1, T_orb + 1] to two-sided HasDerivAt on [0, T_orb]
  have hα_two : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, HasDerivAt α (f t (α t)) t := by
    intro t ht
    have hmem_nhds : Set.Icc tmin tmax ∈ nhds t :=
      Icc_mem_nhds (by dsimp only [tmin]; linarith [ht.1]) (by dsimp only [tmax]; linarith [ht.2])
    exact (hα_deriv t ⟨by dsimp only [tmin]; linarith [ht.1], by dsimp only [tmax]; linarith [ht.2]⟩).hasDerivAt hmem_nhds
  have hu_d : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, ∀ i, HasDerivAt (fun s => u s i) ((f t (α t)).1 i) t := by
    intro t ht i
    have h1 : HasDerivAt u (f t (α t)).1 t :=
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t (hα_two t ht)
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t h1
  have hw_d : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, ∀ i, HasDerivAt (fun s => w s i) ((f t (α t)).2 i) t := by
    intro t ht i
    have h1 : HasDerivAt w (f t (α t)).2 t :=
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt.comp_hasDerivAt t (hα_two t ht)
    exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t h1
  -- Conditional unclamping: inside tube, (R, V) satisfies exact CoM ODE
  have hODE_cond : ∀ t ∈ Set.Icc (0 : ℝ) T_orb,
      eucNorm (fun i => R t i - R0 t i) ≤ r_p / 4 →
      eucNorm (fun i => V t i - V0 t i) ≤ (1 / 4) * Real.sqrt (μ / r_p) →
      (∀ i, HasDerivAt (fun s => R s i) (V t i) t) ∧
      (∀ i, HasDerivAt (fun s => V s i)
        (centralGrav μ (R t) i + tidalAccel μ (R t) (fun k => ρ k t) i) t) := by
    intro t ht hu_le hw_le
    have hu_eq : (fun i => R t i - R0 t i) = u t := by ext i; dsimp only [R]; ring
    have hw_eq : (fun i => V t i - V0 t i) = w t := by ext i; dsimp only [V]; ring
    rw [hu_eq] at hu_le; rw [hw_eq] at hw_le
    have hcu_id : clampVec c_u (u t) = u t := PerturbedOrbitGain.clampVec_eq_self hu_le
    have hcw_id : clampVec c_w (w t) = w t := PerturbedOrbitGain.clampVec_eq_self hw_le
    constructor
    · intro i
      have h1 := (hR0_d t i).fun_add (hu_d t ht i)
      dsimp only [f] at h1
      change HasDerivAt (fun s => R s i) (V0 t i + clampVec c_w (w t) i) t at h1
      rwa [hcw_id] at h1
    · intro i
      have h1 := (hV0_d t i).fun_add (hw_d t ht i)
      dsimp only [f] at h1
      change HasDerivAt (fun s => V s i)
        (centralGrav μ (R0 t) i + (((1 / 3 : ℝ) * ∑ k : Fin 3,
          centralGrav μ (fun j => R0 t j + clampVec c_u (u t) j + ρ k t j) i) - centralGrav μ (R0 t) i)) t at h1
      rw [hcu_id] at h1
      convert h1 using 1
      dsimp only [centralGrav, tidalAccel, R]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      ring
  -- Continuity of R and V on [0, T_orb]
  have hR_cont : ∀ i, ContinuousOn (fun t => R t i) (Set.Icc 0 T_orb) := fun i t ht =>
    ((hR0_d t i).fun_add (hu_d t ht i)).continuousAt.continuousWithinAt
  have hV_cont : ∀ i, ContinuousOn (fun t => V t i) (Set.Icc 0 T_orb) := fun i t ht =>
    ((hV0_d t i).fun_add (hw_d t ht i)).continuousAt.continuousWithinAt
  have hR_init : ∀ i, R 0 i = R0 0 i := by
    intro i; dsimp only [R, u]; rw [hα0]; simp
  have hV_init : ∀ i, V 0 i = V0 0 i := by
    intro i; dsimp only [V, w]; rw [hα0]; simp
  -- Bootstrap unclamps (R, V) EVERYWHERE on [0, T_orb]!
  have hboot := PerturbedOrbitGain.bootstrap_gronwall_trajectory_bound hμ hM hrp he0 he1 hL ρ
    hρ_bary hρ_arm hδ_8 hδ_gron R V hR_cont hV_cont hR_init hV_init hODE_cond
  have hODE_unclamped : ∀ t ∈ Set.Icc (0 : ℝ) T_orb,
      (∀ i, HasDerivAt (fun s => R s i) (V t i) t) ∧
      (∀ i, HasDerivAt (fun s => V s i)
        ((1 / 3 : ℝ) * ∑ k : Fin 3, centralGrav μ (fun j => R t j + ρ k t j) i) t) := by
    intro t ht
    obtain ⟨_, _, hu_lt, hw_lt, _, _, _⟩ := hboot t ht
    obtain ⟨hRd, hVd⟩ := hODE_cond t ht hu_lt.le hw_lt.le
    refine ⟨hRd, fun i => ?_⟩
    convert hVd i using 1
    dsimp only [centralGrav, tidalAccel]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
  -- Construct the 3 individual mass trajectories and pairwise reciprocal internal forces F_ab = -F_ba
  let r : Fin 3 → ℝ → Fin 3 → ℝ := fun k t i => R t i + ρ k t i
  let v : Fin 3 → ℝ → Fin 3 → ℝ := fun k t i => V t i + ρ' k t i
  let acc : Fin 3 → ℝ → Fin 3 → ℝ := fun k t i =>
    ((1 / 3 : ℝ) * ∑ b : Fin 3, centralGrav μ (r b t) i) + ρ'' k t i
  let f_req : Fin 3 → ℝ → Fin 3 → ℝ := fun k t i =>
    (M / 3) * acc k t i - (M / 3) * centralGrav μ (r k t) i
  let F_int : Fin 3 → Fin 3 → ℝ → Fin 3 → ℝ := fun k b t i =>
    (1 / 3 : ℝ) * (f_req k t i - f_req b t i)
  refine ⟨r, v, acc, F_int, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Pairwise reciprocity F_ab = -F_ba
    intro k b t i; dsimp only [F_int]; ring
  · -- Relative coordinates equal ρ
    intro k t i _
    have hR_avg : (1 / 3 : ℝ) * ∑ b : Fin 3, r b t i = R t i := by
      dsimp only [r]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hρ_bary t i, add_zero]
      ring
    dsimp only; rw [hR_avg]; dsimp only [r]; ring
  · -- dr_k/dt = v_k
    intro k t i ht
    exact ((hODE_unclamped t ht).1 i).fun_add (hρ1 k t i)
  · -- dv_k/dt = acc_k
    intro k t i ht
    exact ((hODE_unclamped t ht).2 i).fun_add (hρ2 k t i)
  · -- Exact Newton 2nd Law for each mass
    intro k t i _
    have hsum_f : ∑ b : Fin 3, f_req b t i = 0 := by
      dsimp only [f_req, acc]
      have h0 := hρ''_bary t i
      simp only [Fin.sum_univ_three] at h0 ⊢
      linear_combination (M / 3) * h0
    have hsum_F : ∑ b : Fin 3, F_int k b t i = f_req k t i := by
      dsimp only [F_int]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hsum_f, sub_zero]
      ring
    rw [hsum_F]
    dsimp only [f_req, centralGrav]
    ring
  · -- Initial CoM position R 0 = R0 0
    intro i
    have hR_avg : (1 / 3 : ℝ) * ∑ b : Fin 3, r b 0 i = R 0 i := by
      dsimp only [r]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hρ_bary 0 i, add_zero]
      ring
    dsimp only; rw [hR_avg, hR_init i]
  · -- Initial CoM velocity V 0 = V0 0
    intro i
    have hV_avg : (1 / 3 : ℝ) * ∑ b : Fin 3, v b 0 i = V 0 i := by
      dsimp only [v]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hρ'_bary 0 i, add_zero]
      ring
    dsimp only; rw [hV_avg, hV_init i]

end MorpheusHS1.PerturbedOrbitGain

end
