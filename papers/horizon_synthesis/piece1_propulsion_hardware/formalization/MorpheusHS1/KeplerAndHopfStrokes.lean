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

@[expose] public section


/-!
# Morpheus Horizon Synthesis Piece I: Kepler Reference Ellipse & Realizable Hopf Strokes

Submodule 1 of 3 for Theorem 4.2 (`NEG-E22`, modularized for TauCeti `<= 1,250L` compliance):
norm/clamp helpers, constructive exact `C²` reference Keplerian ellipse `(R₀, V₀)`, and
realizable zero-spin collision-free `C²` equilateral-pole Hopf charts.
-/

namespace MorpheusHS1.PerturbedOrbitGain

open scoped BigOperators NNReal
open MorpheusHS1.TidalCancellation
open MorpheusHS1.HopfHolonomy
open MorpheusHS1.KineticWallG1
open MorpheusHS1.OrbitalWorkBridge
open MorpheusHS1.TrajectoryErrorBound

/-! ### Helper Norm & Clamp Lemmas -/

protected lemma p_normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  simp only [normSq3, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

protected lemma p_eucNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

protected lemma p_eucNorm_sq (v : Fin 3 → ℝ) : (eucNorm v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (PerturbedOrbitGain.p_normSq3_nonneg v)

protected lemma p_eucNorm_pos_iff (v : Fin 3 → ℝ) : 0 < eucNorm v ↔ 0 < normSq3 v :=
  ⟨Real.sqrt_pos.mp, Real.sqrt_pos.mpr⟩

protected lemma p_abs_dot3_le (u v : Fin 3 → ℝ) : |dot3 u v| ≤ eucNorm u * eucNorm v := by
  have hsq : |dot3 u v| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, PerturbedOrbitGain.p_eucNorm_sq, PerturbedOrbitGain.p_eucNorm_sq]
    simp only [dot3, normSq3, Fin.sum_univ_three]
    have hid : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
        (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
      ring
    have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
        (u 1 * v 2 - u 2 * v 1) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (PerturbedOrbitGain.p_eucNorm_nonneg u) (PerturbedOrbitGain.p_eucNorm_nonneg v))

protected lemma p_eucNorm_add_le (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i + v i) ≤ eucNorm u + eucNorm v := by
  have hsq : (eucNorm (fun i => u i + v i)) ^ 2 ≤ (eucNorm u + eucNorm v) ^ 2 := by
    rw [PerturbedOrbitGain.p_eucNorm_sq]
    have hexp : normSq3 (fun i => u i + v i) = normSq3 u + 2 * dot3 u v + normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]; ring
    rw [hexp]
    have hcs : dot3 u v ≤ eucNorm u * eucNorm v := (le_abs_self _).trans (PerturbedOrbitGain.p_abs_dot3_le u v)
    nlinarith [PerturbedOrbitGain.p_eucNorm_sq u, PerturbedOrbitGain.p_eucNorm_sq v]
  exact le_of_sq_le_sq hsq (add_nonneg (PerturbedOrbitGain.p_eucNorm_nonneg u) (PerturbedOrbitGain.p_eucNorm_nonneg v))

private lemma p_eucNorm_sub_comm (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i - v i) = eucNorm (fun i => v i - u i) := by
  dsimp only [eucNorm]; congr 1; simp only [normSq3, Fin.sum_univ_three]; ring

protected lemma p_abs_eucNorm_sub_le (u v : Fin 3 → ℝ) :
    |eucNorm u - eucNorm v| ≤ eucNorm (fun i => u i - v i) := by
  rw [abs_le]
  constructor
  · have h1 : eucNorm v ≤ eucNorm u + eucNorm (fun i => v i - u i) := by
      have heq : v = (fun i => u i + (v i - u i)) := by ext i; ring
      conv_lhs => rw [heq]
      exact PerturbedOrbitGain.p_eucNorm_add_le _ _
    rw [p_eucNorm_sub_comm] at h1; linarith
  · have h2 : eucNorm u ≤ eucNorm v + eucNorm (fun i => u i - v i) := by
      have heq : u = (fun i => v i + (u i - v i)) := by ext i; ring
      conv_lhs => rw [heq]
      exact PerturbedOrbitGain.p_eucNorm_add_le _ _
    linarith

protected lemma p_abs_crossZ_le (u v : Fin 3 → ℝ) :
    |u 0 * v 1 - u 1 * v 0| ≤ eucNorm u * eucNorm v := by
  have hsq : |u 0 * v 1 - u 1 * v 0| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, PerturbedOrbitGain.p_eucNorm_sq, PerturbedOrbitGain.p_eucNorm_sq]
    simp only [normSq3, Fin.sum_univ_three]
    have hid : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (u 0 * v 1 - u 1 * v 0) ^ 2 =
        (u 0 * v 0 + u 1 * v 1) ^ 2 + u 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          (u 0 ^ 2 + u 1 ^ 2) * v 2 ^ 2 := by ring
    have hnn : 0 ≤ (u 0 * v 0 + u 1 * v 1) ^ 2 + u 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        (u 0 ^ 2 + u 1 ^ 2) * v 2 ^ 2 :=
      add_nonneg
        (add_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))))
        (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (PerturbedOrbitGain.p_eucNorm_nonneg u) (PerturbedOrbitGain.p_eucNorm_nonneg v))

protected lemma p_norm_le_eucNorm (v : Fin 3 → ℝ) : ‖v‖ ≤ eucNorm v := by
  rw [pi_norm_le_iff_of_nonneg (PerturbedOrbitGain.p_eucNorm_nonneg v)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : |v i| ^ 2 ≤ (eucNorm v) ^ 2 := by
    rw [sq_abs, PerturbedOrbitGain.p_eucNorm_sq]
    simp only [normSq3, Fin.sum_univ_three]
    match i with
    | 0 => linarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    | 1 => linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    | 2 => linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact le_of_sq_le_sq hsq (PerturbedOrbitGain.p_eucNorm_nonneg v)

protected lemma p_eucNorm_le_sqrt3_norm (v : Fin 3 → ℝ) : eucNorm v ≤ Real.sqrt 3 * ‖v‖ := by
  have hsq : (eucNorm v) ^ 2 ≤ (Real.sqrt 3 * ‖v‖) ^ 2 := by
    rw [PerturbedOrbitGain.p_eucNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [normSq3, Fin.sum_univ_three]
    have h0 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0) 2
    have h1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1) 2
    have h2 : (v 2) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2) 2
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg v))

def clampR (c x : ℝ) : ℝ := max (-c) (min c x)

def clampVec (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => clampR c (v i)

protected lemma clampR_abs_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clampR c x| ≤ c := by
  dsimp only [clampR]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {c x : ℝ} (hx : |x| ≤ c) : clampR c x = x := by
  dsimp only [clampR]
  have h := abs_le.mp hx
  rw [min_eq_right h.2, max_eq_right h.1]

protected lemma clampR_lipschitz (c x y : ℝ) : |clampR c x - clampR c y| ≤ |x - y| := by
  dsimp only [clampR]
  rw [abs_le]
  have h1 : min c x - min c y ≤ |x - y| := by
    rcases le_total c x with hcx | hxc <;> rcases le_total c y with hcy | hyc
    · rw [min_eq_left hcx, min_eq_left hcy, sub_self]; exact abs_nonneg _
    · rw [min_eq_left hcx, min_eq_right hyc]; linarith [le_abs_self (x - y)]
    · rw [min_eq_right hxc, min_eq_left hcy]; linarith [abs_nonneg (x - y)]
    · rw [min_eq_right hxc, min_eq_right hyc]; exact le_abs_self _
  have h2 : min c y - min c x ≤ |x - y| := by
    rcases le_total c x with hcx | hxc <;> rcases le_total c y with hcy | hyc
    · rw [min_eq_left hcx, min_eq_left hcy, sub_self]; exact abs_nonneg _
    · rw [min_eq_left hcx, min_eq_right hyc]; linarith [abs_nonneg (x - y)]
    · rw [min_eq_right hxc, min_eq_left hcy]; linarith [neg_le_abs (x - y)]
    · rw [min_eq_right hxc, min_eq_right hyc]; linarith [neg_le_abs (x - y)]
  constructor
  · rcases le_total (-c) (min c x) with hmx | hxm <;> rcases le_total (-c) (min c y) with hmy | hym
    · rw [max_eq_right hmx, max_eq_right hmy]; linarith
    · rw [max_eq_right hmx, max_eq_left hym]; linarith [abs_nonneg (x - y)]
    · rw [max_eq_left hxm, max_eq_right hmy]; linarith
    · rw [max_eq_left hxm, max_eq_left hym, sub_self]; linarith [abs_nonneg (x - y)]
  · rcases le_total (-c) (min c x) with hmx | hxm <;> rcases le_total (-c) (min c y) with hmy | hym
    · rw [max_eq_right hmx, max_eq_right hmy]; linarith
    · rw [max_eq_right hmx, max_eq_left hym]; linarith
    · rw [max_eq_left hxm, max_eq_right hmy]; linarith [abs_nonneg (x - y)]
    · rw [max_eq_left hxm, max_eq_left hym, sub_self]; exact abs_nonneg _

protected lemma clampVec_eucNorm_le {c : ℝ} (hc : 0 ≤ c) (v : Fin 3 → ℝ) :
    eucNorm (clampVec c v) ≤ Real.sqrt 3 * c := by
  have hsq : (eucNorm (clampVec c v)) ^ 2 ≤ (Real.sqrt 3 * c) ^ 2 := by
    rw [PerturbedOrbitGain.p_eucNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [normSq3, clampVec, Fin.sum_univ_three]
    have h0 : (clampR c (v 0)) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (PerturbedOrbitGain.clampR_abs_le hc _) 2
    have h1 : (clampR c (v 1)) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (PerturbedOrbitGain.clampR_abs_le hc _) 2
    have h2 : (clampR c (v 2)) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (PerturbedOrbitGain.clampR_abs_le hc _) 2
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) hc)

protected lemma clampVec_eq_self {c : ℝ} {v : Fin 3 → ℝ} (hv : eucNorm v ≤ c) :
    clampVec c v = v := by
  ext i
  apply clampR_eq_self
  have hi : |v i| ≤ eucNorm v := by
    have h1 := PerturbedOrbitGain.p_norm_le_eucNorm v
    have h2 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    exact h2.trans h1
  exact hi.trans hv

protected lemma clampVec_eucNorm_lipschitz (c : ℝ) (u v : Fin 3 → ℝ) :
    eucNorm (fun i => clampVec c u i - clampVec c v i) ≤ eucNorm (fun i => u i - v i) := by
  apply Real.sqrt_le_sqrt
  simp only [normSq3, clampVec, Fin.sum_univ_three]
  have h : ∀ i : Fin 3, (clampR c (u i) - clampR c (v i)) ^ 2 ≤ (u i - v i) ^ 2 := by
    intro i
    rw [← sq_abs (clampR c (u i) - clampR c (v i)), ← sq_abs (u i - v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (PerturbedOrbitGain.clampR_lipschitz c (u i) (v i)) 2
  linarith [h 0, h 1, h 2]

/-! ### Section A: Constructive Exact `C²` Keplerian Reference Ellipse -/

private lemma keplerTime_hasDerivAt (a μ e E : ℝ) :
    HasDerivAt (keplerTime a μ e) (Real.sqrt (a ^ 3 / μ) * (1 - e * Real.cos E)) E := by
  have h1 : HasDerivAt (fun x : ℝ => x - e * Real.sin x) (1 - e * Real.cos E) E := by
    have hid : HasDerivAt (fun x : ℝ => x) 1 E := hasDerivAt_id E
    have hsin : HasDerivAt (fun x : ℝ => e * Real.sin x) (e * Real.cos E) E :=
      (Real.hasDerivAt_sin E).const_mul e
    exact hid.fun_sub hsin
  exact h1.const_mul (Real.sqrt (a ^ 3 / μ))

private lemma one_sub_e_cos_pos {e : ℝ} (he0 : 0 < e) (he1 : e < 1) (E : ℝ) :
    1 - e ≤ 1 - e * Real.cos E ∧ 0 < 1 - e * Real.cos E := by
  have hc : Real.cos E ≤ 1 := Real.cos_le_one E
  have h1 : 1 - e ≤ 1 - e * Real.cos E := by nlinarith
  exact ⟨h1, by linarith⟩

private lemma keplerTime_bijective {a μ e : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (he0 : 0 < e) (he1 : e < 1) :
    let c_min := Real.sqrt (a ^ 3 / μ) * (1 - e)
    (0 < c_min) ∧
    (∀ E1 E2 : ℝ, E1 ≤ E2 → c_min * (E2 - E1) ≤ keplerTime a μ e E2 - keplerTime a μ e E1) ∧
    (StrictMono (keplerTime a μ e)) ∧
    (Function.Bijective (keplerTime a μ e)) := by
  intro c_min
  have hrt : 0 < Real.sqrt (a ^ 3 / μ) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c_min := mul_pos hrt (by linarith)
  have hgrow : ∀ E1 E2 : ℝ, E1 ≤ E2 →
      c_min * (E2 - E1) ≤ keplerTime a μ e E2 - keplerTime a μ e E1 := by
    intro E1 E2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · obtain ⟨c, _, hc_eq⟩ := exists_hasDerivAt_eq_slope (keplerTime a μ e)
        (fun E => Real.sqrt (a ^ 3 / μ) * (1 - e * Real.cos E)) hlt
        (fun E _ => (keplerTime_hasDerivAt a μ e E).continuousAt.continuousWithinAt)
        (fun E _ => keplerTime_hasDerivAt a μ e E)
      have hdiff_pos : 0 < E2 - E1 := sub_pos.mpr hlt
      have hslope : keplerTime a μ e E2 - keplerTime a μ e E1 =
          Real.sqrt (a ^ 3 / μ) * (1 - e * Real.cos c) * (E2 - E1) := by
        rw [eq_div_iff hdiff_pos.ne'] at hc_eq
        linarith
      rw [hslope]
      have h1 : c_min ≤ Real.sqrt (a ^ 3 / μ) * (1 - e * Real.cos c) :=
        mul_le_mul_of_nonneg_left (one_sub_e_cos_pos he0 he1 c).1 hrt.le
      exact mul_le_mul_of_nonneg_right h1 hdiff_pos.le
  have hsm : StrictMono (keplerTime a μ e) := by
    intro E1 E2 hlt
    have h := hgrow E1 E2 hlt.le
    have hpos : 0 < c_min * (E2 - E1) := mul_pos hc_pos (sub_pos.mpr hlt)
    linarith
  have hsurj : Function.Surjective (keplerTime a μ e) := by
    intro t
    have hg0 : keplerTime a μ e 0 = 0 := by dsimp only [keplerTime]; simp
    set B : ℝ := (|t| + 1) / c_min
    have hB_pos : 0 < B := div_pos (by positivity) hc_pos
    have hhi : t ≤ keplerTime a μ e B := by
      have h := hgrow 0 B hB_pos.le
      rw [hg0, sub_zero, sub_zero] at h
      have hmul : c_min * B = |t| + 1 := by dsimp only [B]; field_simp [hc_pos.ne']
      linarith [le_abs_self t]
    have hlo : keplerTime a μ e (-B) ≤ t := by
      have h := hgrow (-B) 0 (by linarith)
      rw [hg0, zero_sub, neg_neg] at h
      have hmul : c_min * B = |t| + 1 := by dsimp only [B]; field_simp [hc_pos.ne']
      linarith [neg_le_abs t]
    have hcont : ContinuousOn (keplerTime a μ e) (Set.Icc (-B) B) :=
      fun E _ => (keplerTime_hasDerivAt a μ e E).continuousAt.continuousWithinAt
    obtain ⟨E, _, hE⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hcont ⟨hlo, hhi⟩
    exact ⟨E, hE⟩
  exact ⟨hc_pos, hgrow, hsm, hsm.injective, hsurj⟩

private lemma keplerE_props {a μ e : ℝ} (ha : 0 < a) (hμ : 0 < μ)
    (he0 : 0 < e) (he1 : e < 1) :
    let E0 := keplerE a μ e
    let E0' : ℝ → ℝ := fun t => Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))
    let E0'' : ℝ → ℝ := fun t =>
      -(Real.sqrt (μ / a ^ 3) * (e * Real.sin (E0 t)) * E0' t) / (1 - e * Real.cos (E0 t)) ^ 2
    (∀ E : ℝ, E0 (keplerTime a μ e E) = E) ∧
    (∀ t : ℝ, keplerTime a μ e (E0 t) = t) ∧
    (E0 0 = 0) ∧
    (E0 (2 * Real.pi * Real.sqrt (a ^ 3 / μ)) = 2 * Real.pi) ∧
    (Continuous E0) ∧
    (∀ t : ℝ, HasDerivAt E0 (E0' t) t) ∧
    (∀ t : ℝ, HasDerivAt E0' (E0'' t) t) := by
  intro E0 E0' E0''
  obtain ⟨hc_pos, hgrow, _, hbij⟩ := keplerTime_bijective ha hμ he0 he1
  have hleft : ∀ E : ℝ, E0 (keplerTime a μ e E) = E := fun E =>
    Function.leftInverse_invFun hbij.1 E
  have hright : ∀ t : ℝ, keplerTime a μ e (E0 t) = t := fun t =>
    Function.rightInverse_invFun hbij.2 t
  have h0 : E0 0 = 0 := by
    have h : keplerTime a μ e 0 = 0 := by dsimp only [keplerTime]; simp
    calc E0 0 = E0 (keplerTime a μ e 0) := by rw [h]
      _ = 0 := hleft 0
  have hper : E0 (2 * Real.pi * Real.sqrt (a ^ 3 / μ)) = 2 * Real.pi := by
    have h : keplerTime a μ e (2 * Real.pi) = 2 * Real.pi * Real.sqrt (a ^ 3 / μ) := by
      dsimp only [keplerTime]; rw [Real.sin_two_pi]; ring
    calc E0 (2 * Real.pi * Real.sqrt (a ^ 3 / μ)) = E0 (keplerTime a μ e (2 * Real.pi)) := by rw [h]
      _ = 2 * Real.pi := hleft (2 * Real.pi)
  have hlip : ∀ t1 t2 : ℝ, |E0 t2 - E0 t1| ≤ (1 / (Real.sqrt (a ^ 3 / μ) * (1 - e))) * |t2 - t1| := by
    intro t1 t2
    rcases le_total (E0 t1) (E0 t2) with hle | hle
    · have hg := hgrow (E0 t1) (E0 t2) hle
      rw [hright t1, hright t2] at hg
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have ht_nn : 0 ≤ t2 - t1 := by
        have h1 : 0 ≤ Real.sqrt (a ^ 3 / μ) * (1 - e) * (E0 t2 - E0 t1) :=
          mul_nonneg hc_pos.le (sub_nonneg.mpr hle)
        linarith
      rw [abs_of_nonneg ht_nn, one_div, ← div_eq_inv_mul, le_div_iff₀' hc_pos]
      exact hg
    · have hg := hgrow (E0 t2) (E0 t1) hle
      rw [hright t1, hright t2] at hg
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have ht_nn : 0 ≤ t1 - t2 := by
        have h1 : 0 ≤ Real.sqrt (a ^ 3 / μ) * (1 - e) * (E0 t1 - E0 t2) :=
          mul_nonneg hc_pos.le (sub_nonneg.mpr hle)
        linarith
      rw [abs_sub_comm t2 t1, abs_of_nonneg ht_nn, one_div, ← div_eq_inv_mul, le_div_iff₀' hc_pos]
      exact hg
  have hcont : Continuous E0 := by
    rw [Metric.continuous_iff]
    intro t ε hε
    set K := 1 / (Real.sqrt (a ^ 3 / μ) * (1 - e))
    have hK_pos : 0 < K := one_div_pos.mpr hc_pos
    refine ⟨ε / K, div_pos hε hK_pos, ?_⟩
    intro s hs
    rw [Real.dist_eq] at hs ⊢
    calc
      |E0 s - E0 t| ≤ K * |s - t| := hlip t s
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hs hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hrt_inv : (Real.sqrt (a ^ 3 / μ))⁻¹ = Real.sqrt (μ / a ^ 3) := by
    rw [← Real.sqrt_inv, inv_div]
  have hd1 : ∀ t : ℝ, HasDerivAt E0 (E0' t) t := by
    intro t
    have hfg : ∀ᶠ y in nhds t, keplerTime a μ e (E0 y) = y := Filter.Eventually.of_forall hright
    have hd_pos : 0 < Real.sqrt (a ^ 3 / μ) * (1 - e * Real.cos (E0 t)) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (one_sub_e_cos_pos he0 he1 (E0 t)).2
    have hinv := HasDerivAt.of_local_left_inverse hcont.continuousAt
      (keplerTime_hasDerivAt a μ e (E0 t)) hd_pos.ne' hfg
    convert hinv using 1
    dsimp only [E0']
    rw [mul_inv, hrt_inv, div_eq_mul_inv]
  have hd2 : ∀ t : ℝ, HasDerivAt E0' (E0'' t) t := by
    intro t
    have hden_pos := (one_sub_e_cos_pos he0 he1 (E0 t)).2
    have hden : HasDerivAt (fun s => 1 - e * Real.cos (E0 s)) (e * Real.sin (E0 t) * E0' t) t := by
      have hcos : HasDerivAt (fun s => Real.cos (E0 s)) (-Real.sin (E0 t) * E0' t) t :=
        (Real.hasDerivAt_cos (E0 t)).comp t (hd1 t)
      have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hcos.const_mul e)
      convert h1 using 1; ring
    have hq := (hasDerivAt_const t (Real.sqrt (μ / a ^ 3))).fun_div hden hden_pos.ne'
    convert hq using 1
    dsimp only [E0'']; ring
  exact ⟨hleft, hright, h0, hper, hcont, hd1, hd2⟩

private lemma keplerNu_props {e : ℝ} (he0 : 0 < e) (he1 : e < 1) :
    (∀ E : ℝ, HasDerivAt (keplerNu e) (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos E)) E) ∧
    (keplerNu e 0 = 0) ∧
    (∀ E : ℝ, Real.cos (keplerNu e E) = (Real.cos E - e) / (1 - e * Real.cos E) ∧
              Real.sin (keplerNu e E) = Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)) ∧
    (keplerNu e Real.pi = Real.pi) ∧
    (keplerNu e (2 * Real.pi) = 2 * Real.pi) := by
  have h1e2 : 0 < 1 - e ^ 2 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.mpr h1e2
  have hrt_sq : (Real.sqrt (1 - e ^ 2)) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1e2.le
  have hcont_int : Continuous (fun u => Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos u)) := by
    apply Continuous.div continuous_const
    · exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
    · intro u; exact (one_sub_e_cos_pos he0 he1 u).2.ne'
  have hd : ∀ E : ℝ, HasDerivAt (keplerNu e) (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos E)) E := by
    intro E
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont_int.intervalIntegrable 0 E)
      (hcont_int.stronglyMeasurableAtFilter _ _)
      hcont_int.continuousAt
  have h0 : keplerNu e 0 = 0 := intervalIntegral.integral_same
  have hcs : ∀ E : ℝ,
      Real.cos (keplerNu e E) = (Real.cos E - e) / (1 - e * Real.cos E) ∧
      Real.sin (keplerNu e E) = Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E) := by
    let c : ℝ → ℝ := fun E => (Real.cos E - e) / (1 - e * Real.cos E)
    let s : ℝ → ℝ := fun E => Real.sqrt (1 - e ^ 2) * Real.sin E / (1 - e * Real.cos E)
    let D : ℝ → ℝ := fun E => (Real.cos (keplerNu e E) - c E) ^ 2 + (Real.sin (keplerNu e E) - s E) ^ 2
    have hD_deriv : ∀ E : ℝ, HasDerivAt D 0 E := by
      intro E
      have hden_ne : 1 - e * Real.cos E ≠ 0 := (one_sub_e_cos_pos he0 he1 E).2.ne'
      have hden : HasDerivAt (fun x => 1 - e * Real.cos x) (e * Real.sin E) E := by
        convert (hasDerivAt_const E (1 : ℝ)).fun_sub ((Real.hasDerivAt_cos E).const_mul e) using 1
        ring
      have hc : HasDerivAt c (-s E * (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos E))) E := by
        have hnum : HasDerivAt (fun x => Real.cos x - e) (-Real.sin E) E := by
          simpa using (Real.hasDerivAt_cos E).sub_const e
        convert hnum.fun_div hden hden_ne using 1
        dsimp only [s]
        field_simp [hden_ne]
        rw [hrt_sq]; ring
      have hs : HasDerivAt s (c E * (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos E))) E := by
        have hnum : HasDerivAt (fun x => Real.sqrt (1 - e ^ 2) * Real.sin x)
            (Real.sqrt (1 - e ^ 2) * Real.cos E) E :=
          (Real.hasDerivAt_sin E).const_mul (Real.sqrt (1 - e ^ 2))
        convert hnum.fun_div hden hden_ne using 1
        dsimp only [c]
        have hsc := Real.sin_sq_add_cos_sq E
        rw [div_mul_div_comm, ← sq]
        congr 1
        linear_combination Real.sqrt (1 - e ^ 2) * e * hsc
      have hcosν : HasDerivAt (fun x => Real.cos (keplerNu e x))
          (-Real.sin (keplerNu e E) * (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos E))) E :=
        (Real.hasDerivAt_cos (keplerNu e E)).comp E (hd E)
      have hsinν : HasDerivAt (fun x => Real.sin (keplerNu e x))
          (Real.cos (keplerNu e E) * (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos E))) E :=
        (Real.hasDerivAt_sin (keplerNu e E)).comp E (hd E)
      have ht1 := ((hcosν.fun_sub hc).fun_pow 2)
      have ht2 := ((hsinν.fun_sub hs).fun_pow 2)
      convert ht1.fun_add ht2 using 1
      ring
    have hD_const : ∀ E : ℝ, D E = D 0 := fun E =>
      is_const_of_deriv_eq_zero (fun x => (hD_deriv x).differentiableAt)
        (fun x => (hD_deriv x).deriv) E 0
    have hD0 : D 0 = 0 := by
      dsimp only [D, c, s]
      rw [h0, Real.cos_zero, Real.sin_zero]
      have hne : 1 - e ≠ 0 := by linarith
      field_simp [hne]; ring
    intro E
    have hDE : (Real.cos (keplerNu e E) - c E) ^ 2 + (Real.sin (keplerNu e E) - s E) ^ 2 = 0 := by
      simpa [D] using (hD_const E).trans hD0
    have h1 : Real.cos (keplerNu e E) - c E = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.sin (keplerNu e E) - s E)]) (sq_nonneg _))
    have h2 : Real.sin (keplerNu e E) - s E = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.cos (keplerNu e E) - c E)]) (sq_nonneg _))
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  have hmono : StrictMono (keplerNu e) := by
    apply strictMono_of_deriv_pos
    intro E
    rw [(hd E).deriv]
    exact div_pos hrt_pos (one_sub_e_cos_pos he0 he1 E).2
  have hpi : keplerNu e Real.pi = Real.pi := by
    have hle : keplerNu e Real.pi ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have hcont : ContinuousOn (keplerNu e) (Set.Icc 0 Real.pi) :=
        fun E _ => (hd E).continuousAt.continuousWithinAt
      obtain ⟨E1, hE1_mem, hE1_eq⟩ := intermediate_value_Icc Real.pi_pos.le hcont
        ⟨by rw [h0]; exact Real.pi_pos.le, hgt.le⟩
      have hE1_pos : 0 < E1 := by
        rcases eq_or_lt_of_le hE1_mem.1 with rfl | hlt
        · rw [h0] at hE1_eq; linarith [Real.pi_pos]
        · exact hlt
      have hE1_lt : E1 < Real.pi := by
        rcases eq_or_lt_of_le hE1_mem.2 with rfl | hlt
        · linarith
        · exact hlt
      have hsin0 : Real.sin (keplerNu e E1) = 0 := by rw [hE1_eq, Real.sin_pi]
      have hsin_pos : 0 < Real.sin (keplerNu e E1) := by
        rw [(hcs E1).2]
        exact div_pos (mul_pos hrt_pos (Real.sin_pos_of_pos_of_lt_pi hE1_pos hE1_lt))
          (one_sub_e_cos_pos he0 he1 E1).2
      linarith
    have hpos : 0 ≤ keplerNu e Real.pi := by
      rw [← h0]; exact hmono.monotone Real.pi_pos.le
    have hcos_eq : Real.cos (keplerNu e Real.pi) = Real.cos Real.pi := by
      rw [(hcs Real.pi).1, Real.cos_pi]
      have hne : 1 + e ≠ 0 := by linarith
      field_simp [hne]; ring
    exact Real.injOn_cos ⟨hpos, hle⟩ ⟨Real.pi_pos.le, le_rfl⟩ hcos_eq
  have h2pi : keplerNu e (2 * Real.pi) = 2 * Real.pi := by
    let S : ℝ → ℝ := fun E => keplerNu e (2 * Real.pi - E) + keplerNu e E
    have hS_deriv : ∀ E : ℝ, HasDerivAt S 0 E := by
      intro E
      have hsub : HasDerivAt (fun x => 2 * Real.pi - x) (-1) E := by
        simpa using (hasDerivAt_const E (2 * Real.pi)).fun_sub (hasDerivAt_id E)
      have hcomp : HasDerivAt (fun x => keplerNu e (2 * Real.pi - x))
          (Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos (2 * Real.pi - E)) * -1) E :=
        (hd (2 * Real.pi - E)).comp E hsub
      have hcos_sub : Real.cos (2 * Real.pi - E) = Real.cos E := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      change HasDerivAt (fun x => keplerNu e (2 * Real.pi - x) + keplerNu e x) 0 E
      convert hcomp.fun_add (hd E) using 1
      rw [hcos_sub]; ring
    have hS_const := is_const_of_deriv_eq_zero (fun x => (hS_deriv x).differentiableAt)
      (fun x => (hS_deriv x).deriv) 0 Real.pi
    dsimp only [S] at hS_const
    rw [sub_zero, h0, add_zero, show 2 * Real.pi - Real.pi = Real.pi by ring, hpi] at hS_const
    linarith
  exact ⟨hd, h0, hcs, hpi, h2pi⟩

protected lemma kepler_reference_ode_and_bounds
    {μ r_p e : ℝ} (hμ : 0 < μ) (hrp : 0 < r_p) (he0 : 0 < e) (he1 : e < 1) :
    let a := r_p / (1 - e)
    let p := r_p * (1 + e)
    let T_orb := 2 * Real.pi * Real.sqrt (a ^ 3 / μ)
    let E0 := keplerE a μ e
    let ν0 : ℝ → ℝ := fun t => keplerNu e (E0 t)
    let ν0' : ℝ → ℝ := fun t =>
      Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) / (1 - e * Real.cos (E0 t)) ^ 2
    let ν0'' : ℝ → ℝ := fun t =>
      -(2 * Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) * (e * Real.sin (E0 t)) *
        (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))) / (1 - e * Real.cos (E0 t)) ^ 3
    let R0 : ℝ → Fin 3 → ℝ := fun t => keplerR a e (E0 t)
    let V0 : ℝ → Fin 3 → ℝ := fun t => keplerV a μ e (E0 t)
    (0 < a ∧ 0 < p ∧ 0 < T_orb) ∧
    (∀ t : ℝ, eucNorm (R0 t) = a * (1 - e * Real.cos (E0 t)) ∧
              r_p ≤ eucNorm (R0 t) ∧
              eucNorm (R0 t) ≤ r_p * (1 + e) / (1 - e) ∧
              eucNorm (V0 t) ≤ 2 * Real.sqrt (μ / r_p)) ∧
    (∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun s => R0 s i) (V0 t i) t) ∧
    (∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun s => V0 s i) (centralGrav μ (R0 t) i) t) ∧
    ((1 / 2 : ℝ) * normSq3 (V0 0) - μ / eucNorm (R0 0) = -μ / (2 * a)) ∧
    (ν0 0 = 0 ∧ ν0 T_orb = 2 * Real.pi ∧
      (∀ t : ℝ, HasDerivAt ν0 (ν0' t) t) ∧
      (∀ t : ℝ, HasDerivAt ν0' (ν0'' t) t) ∧
      (∀ t : ℝ, R0 t = ![eucNorm (R0 t) * Real.cos (ν0 t), eucNorm (R0 t) * Real.sin (ν0 t), 0] ∧
        eucNorm (R0 t) = p / (1 + e * Real.cos (ν0 t)) ∧
        ν0' t = Real.sqrt (μ * p) / (eucNorm (R0 t)) ^ 2)) := by
  intro a p T_orb E0 ν0 ν0' ν0'' R0 V0
  have h1e : 0 < 1 - e := by linarith
  have h1pe : 0 < 1 + e := by linarith
  have h1e2 : 0 < 1 - e ^ 2 := by nlinarith
  have ha : 0 < a := div_pos hrp h1e
  have hp : 0 < p := mul_pos hrp h1pe
  have hT : 0 < T_orb := mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨_, _, hE0_0, hE0_per, _, hE0_d1, _⟩ := keplerE_props ha hμ he0 he1
  change E0 0 = 0 at hE0_0
  change E0 T_orb = 2 * Real.pi at hE0_per
  change ∀ t : ℝ, HasDerivAt E0 (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))) t at hE0_d1
  obtain ⟨hν_d, hν_0, hν_cs, _, hν_2pi⟩ := keplerNu_props he0 he1
  have hrt1e2_sq : (Real.sqrt (1 - e ^ 2)) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1e2.le
  have hR_0 : ∀ s : ℝ, R0 s 0 = a * (Real.cos (E0 s) - e) := fun s => by
    simp only [R0, keplerR, Matrix.cons_val_zero]
  have hR_1 : ∀ s : ℝ, R0 s 1 = a * Real.sqrt (1 - e ^ 2) * Real.sin (E0 s) := fun s => by
    simp only [R0, keplerR, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hR_2 : ∀ s : ℝ, R0 s 2 = 0 := fun s => by
    simp only [R0, keplerR, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hV_0 : ∀ s : ℝ, V0 s 0 = -(Real.sqrt (μ / a) * Real.sin (E0 s)) / (1 - e * Real.cos (E0 s)) := fun s => by
    simp only [V0, keplerV, Matrix.cons_val_zero]
  have hV_1 : ∀ s : ℝ, V0 s 1 =
      (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos (E0 s)) / (1 - e * Real.cos (E0 s)) := fun s => by
    simp only [V0, keplerV, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hV_2 : ∀ s : ℝ, V0 s 2 = 0 := fun s => by
    simp only [V0, keplerV, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hR_norm : ∀ t : ℝ, eucNorm (R0 t) = a * (1 - e * Real.cos (E0 t)) := by
    intro t
    dsimp only [eucNorm, normSq3]
    rw [Fin.sum_univ_three, hR_0 t, hR_1 t, hR_2 t]
    have hsq : (a * (Real.cos (E0 t) - e)) ^ 2 + (a * Real.sqrt (1 - e ^ 2) * Real.sin (E0 t)) ^ 2 + 0 ^ 2 =
        (a * (1 - e * Real.cos (E0 t))) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq (E0 t)
      have h1s : (a * Real.sqrt (1 - e ^ 2) * Real.sin (E0 t)) ^ 2 =
          a ^ 2 * (1 - e ^ 2) * (Real.sin (E0 t)) ^ 2 := by
        rw [mul_pow, mul_pow, hrt1e2_sq]
      rw [h1s]
      linear_combination a ^ 2 * (1 - e ^ 2) * hsc
    rw [hsq, Real.sqrt_sq (mul_pos ha (one_sub_e_cos_pos he0 he1 (E0 t)).2).le]
  have hbounds : ∀ t : ℝ, eucNorm (R0 t) = a * (1 - e * Real.cos (E0 t)) ∧
      r_p ≤ eucNorm (R0 t) ∧
      eucNorm (R0 t) ≤ r_p * (1 + e) / (1 - e) ∧
      eucNorm (V0 t) ≤ 2 * Real.sqrt (μ / r_p) := by
    intro t
    have hr := hR_norm t
    have hlo : r_p ≤ eucNorm (R0 t) := by
      rw [hr]
      have h1 : 1 - e ≤ 1 - e * Real.cos (E0 t) := (one_sub_e_cos_pos he0 he1 (E0 t)).1
      calc
        r_p = a * (1 - e) := by dsimp only [a]; field_simp [h1e.ne']
        _ ≤ a * (1 - e * Real.cos (E0 t)) := mul_le_mul_of_nonneg_left h1 ha.le
    have hhi : eucNorm (R0 t) ≤ r_p * (1 + e) / (1 - e) := by
      rw [hr]
      have h1 : 1 - e * Real.cos (E0 t) ≤ 1 + e := by nlinarith [Real.neg_one_le_cos (E0 t)]
      calc
        a * (1 - e * Real.cos (E0 t)) ≤ a * (1 + e) := mul_le_mul_of_nonneg_left h1 ha.le
        _ = r_p * (1 + e) / (1 - e) := by dsimp only [a]; ring
    have hv_bnd : eucNorm (V0 t) ≤ 2 * Real.sqrt (μ / r_p) := by
      have hsq : (eucNorm (V0 t)) ^ 2 ≤ (2 * Real.sqrt (μ / r_p)) ^ 2 := by
        rw [PerturbedOrbitGain.p_eucNorm_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ μ / r_p)]
        dsimp only [normSq3]
        rw [Fin.sum_univ_three, hV_0 t, hV_1 t, hV_2 t]
        have hden_pos := (one_sub_e_cos_pos he0 he1 (E0 t)).2
        have hden_ge := (one_sub_e_cos_pos he0 he1 (E0 t)).1
        have hvv : (-(Real.sqrt (μ / a) * Real.sin (E0 t)) / (1 - e * Real.cos (E0 t))) ^ 2 +
            ((Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos (E0 t)) / (1 - e * Real.cos (E0 t))) ^ 2 + 0 ^ 2 =
            (μ / a) * (1 + e * Real.cos (E0 t)) / (1 - e * Real.cos (E0 t)) := by
          have hsc := Real.sin_sq_add_cos_sq (E0 t)
          have hrt_ma : (Real.sqrt (μ / a)) ^ 2 = μ / a := Real.sq_sqrt (by positivity)
          have h1 : (-(Real.sqrt (μ / a) * Real.sin (E0 t)) / (1 - e * Real.cos (E0 t))) ^ 2 =
              (μ / a) * (Real.sin (E0 t)) ^ 2 / (1 - e * Real.cos (E0 t)) ^ 2 := by
            rw [div_pow, neg_sq, mul_pow, hrt_ma]
          have h2 : ((Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos (E0 t)) / (1 - e * Real.cos (E0 t))) ^ 2 =
              (μ / a) * (1 - e ^ 2) * (Real.cos (E0 t)) ^ 2 / (1 - e * Real.cos (E0 t)) ^ 2 := by
            rw [div_pow, mul_pow, mul_pow, hrt_ma, hrt1e2_sq]
          rw [h1, h2]
          field_simp [hden_pos.ne', ha.ne']
          linear_combination μ * hsc
        rw [hvv]
        have hnum_le : 1 + e * Real.cos (E0 t) ≤ 2 := by nlinarith [Real.cos_le_one (E0 t)]
        calc
          (μ / a) * (1 + e * Real.cos (E0 t)) / (1 - e * Real.cos (E0 t))
            ≤ (μ / a) * 2 / (1 - e) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (by positivity)) h1e hden_ge
          _ = 2 * (μ / r_p) := by dsimp only [a]; field_simp [h1e.ne', hrp.ne']
          _ ≤ 2 ^ 2 * (μ / r_p) := by nlinarith [div_pos hμ hrp]
      exact le_of_sq_le_sq hsq (by positivity)
    exact ⟨hr, hlo, hhi, hv_bnd⟩
  have hmul_rt : a * Real.sqrt (μ / a ^ 3) = Real.sqrt (μ / a) := by
    have hsq : (a * Real.sqrt (μ / a ^ 3)) ^ 2 = (Real.sqrt (μ / a)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [ha.ne']
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at h1
  have hR_deriv : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun s => R0 s i) (V0 t i) t := by
    intro t i
    have hE := hE0_d1 t
    fin_cases i
    · have hfn : (fun s => R0 s (0 : Fin 3)) = (fun s => a * (Real.cos (E0 s) - e)) := funext hR_0
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hfn, hV_0 t]
      have h1 : HasDerivAt (fun s => a * (Real.cos (E0 s) - e))
          (a * (-Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) t :=
        (((Real.hasDerivAt_cos (E0 t)).comp t hE).sub_const e).const_mul a
      convert h1 using 1
      rw [← hmul_rt]; ring
    · have hfn : (fun s => R0 s (1 : Fin 3)) = (fun s => a * Real.sqrt (1 - e ^ 2) * Real.sin (E0 s)) := funext hR_1
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hfn, hV_1 t]
      have h1 : HasDerivAt (fun s => a * Real.sqrt (1 - e ^ 2) * Real.sin (E0 s))
          (a * Real.sqrt (1 - e ^ 2) * (Real.cos (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) t :=
        ((Real.hasDerivAt_sin (E0 t)).comp t hE).const_mul (a * Real.sqrt (1 - e ^ 2))
      convert h1 using 1
      rw [← hmul_rt]; ring
    · have hfn : (fun s => R0 s (2 : Fin 3)) = (fun _ : ℝ => (0 : ℝ)) := funext hR_2
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hfn, hV_2 t]
      exact hasDerivAt_const t 0
  have hrt_prod : Real.sqrt (μ / a) * Real.sqrt (μ / a ^ 3) = μ / a ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (μ / a) * (μ / a ^ 3) = (μ / a ^ 2) ^ 2 := by field_simp [ha.ne']
    rw [heq, Real.sqrt_sq (by positivity)]
  have hV_deriv : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (fun s => V0 s i) (centralGrav μ (R0 t) i) t := by
    intro t i
    have hE := hE0_d1 t
    have hden_pos := (one_sub_e_cos_pos he0 he1 (E0 t)).2
    have hden : HasDerivAt (fun s => 1 - e * Real.cos (E0 s))
        (e * Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))) t := by
      have hc : HasDerivAt (fun s => e * Real.cos (E0 s))
          (e * (-Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) t :=
        ((Real.hasDerivAt_cos (E0 t)).comp t hE).const_mul e
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hc using 1; ring
    have hr := hR_norm t
    have hsc := Real.sin_sq_add_cos_sq (E0 t)
    fin_cases i
    · have hfn : (fun s => V0 s (0 : Fin 3)) =
          (fun s => -(Real.sqrt (μ / a) * Real.sin (E0 s)) / (1 - e * Real.cos (E0 s))) := funext hV_0
      rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hfn]
      dsimp only [centralGrav]
      rw [hR_0 t]
      have hnum : HasDerivAt (fun s => -(Real.sqrt (μ / a) * Real.sin (E0 s)))
          (-(Real.sqrt (μ / a) * (Real.cos (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))))) t :=
        (((Real.hasDerivAt_sin (E0 t)).comp t hE).const_mul (Real.sqrt (μ / a))).neg
      convert hnum.fun_div hden hden_pos.ne' using 1
      rw [hr]
      have hsub : (-(Real.sqrt (μ / a) * (Real.cos (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) *
            (1 - e * Real.cos (E0 t)) -
          -(Real.sqrt (μ / a) * Real.sin (E0 t)) *
            (e * Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) /
          (1 - e * Real.cos (E0 t)) ^ 2 =
          -(Real.sqrt (μ / a) * Real.sqrt (μ / a ^ 3)) *
            (Real.cos (E0 t) - e * ((Real.sin (E0 t)) ^ 2 + (Real.cos (E0 t)) ^ 2)) /
          (1 - e * Real.cos (E0 t)) ^ 3 := by
        field_simp [hden_pos.ne']; ring
      rw [hsub, hrt_prod, hsc, mul_one]
      field_simp [hden_pos.ne', ha.ne']
    · have hfn : (fun s => V0 s (1 : Fin 3)) =
          (fun s => (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos (E0 s)) / (1 - e * Real.cos (E0 s))) :=
        funext hV_1
      rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hfn]
      dsimp only [centralGrav]
      rw [hR_1 t]
      have hnum : HasDerivAt (fun s => Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos (E0 s))
          (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * (-Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) t :=
        ((Real.hasDerivAt_cos (E0 t)).comp t hE).const_mul (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2))
      convert hnum.fun_div hden hden_pos.ne' using 1
      rw [hr]
      have hsub : ((Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) *
            (-Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) *
            (1 - e * Real.cos (E0 t)) -
          (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos (E0 t)) *
            (e * Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) /
          (1 - e * Real.cos (E0 t)) ^ 2 =
          -(Real.sqrt (μ / a) * Real.sqrt (μ / a ^ 3)) * Real.sqrt (1 - e ^ 2) * Real.sin (E0 t) /
          (1 - e * Real.cos (E0 t)) ^ 3 := by
        field_simp [hden_pos.ne']; ring
      rw [hsub, hrt_prod]
      field_simp [hden_pos.ne', ha.ne']
    · have hfn : (fun s => V0 s (2 : Fin 3)) = (fun _ : ℝ => (0 : ℝ)) := funext hV_2
      rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hfn]
      dsimp only [centralGrav]
      rw [hR_2 t, mul_zero, zero_div]
      exact hasDerivAt_const t 0
  have hE_init : (1 / 2 : ℝ) * normSq3 (V0 0) - μ / eucNorm (R0 0) = -μ / (2 * a) := by
    rw [hR_norm 0, hE0_0, Real.cos_zero, mul_one]
    dsimp only [normSq3]
    rw [Fin.sum_univ_three, hV_0 0, hV_1 0, hV_2 0, hE0_0, Real.sin_zero, Real.cos_zero]
    have hrt_ma : (Real.sqrt (μ / a)) ^ 2 = μ / a := Real.sq_sqrt (by positivity)
    have hsq1 : (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * 1 / (1 - e * 1)) ^ 2 =
        (μ / a) * (1 - e ^ 2) / (1 - e) ^ 2 := by
      rw [mul_one, mul_one, div_pow, mul_pow, hrt_ma, hrt1e2_sq]
    rw [mul_zero, neg_zero, zero_div, zero_pow two_ne_zero, zero_add, add_zero, hsq1]
    field_simp [ha.ne', h1e.ne']
    ring
  have hν0_0 : ν0 0 = 0 := by dsimp only [ν0]; rw [hE0_0, hν_0]
  have hν0_per : ν0 T_orb = 2 * Real.pi := by dsimp only [ν0]; rw [hE0_per, hν_2pi]
  have hrt_nu : Real.sqrt (1 - e ^ 2) * Real.sqrt (μ / a ^ 3) = Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) := by
    rw [← Real.sqrt_mul h1e2.le]; congr 1; ring
  have hν0_d1 : ∀ t : ℝ, HasDerivAt ν0 (ν0' t) t := by
    intro t
    have hc : HasDerivAt ν0 ((Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos (E0 t))) *
        (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))) t :=
      (hν_d (E0 t)).comp t (hE0_d1 t)
    convert hc using 1
    dsimp only [ν0']
    rw [← hrt_nu, div_mul_div_comm, ← sq]
  have hν0_d2 : ∀ t : ℝ, HasDerivAt ν0' (ν0'' t) t := by
    intro t
    have hden_pos := (one_sub_e_cos_pos he0 he1 (E0 t)).2
    have hden1 : HasDerivAt (fun s => 1 - e * Real.cos (E0 s))
        (e * Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t)))) t := by
      have hc : HasDerivAt (fun s => e * Real.cos (E0 s))
          (e * (-Real.sin (E0 t) * (Real.sqrt (μ / a ^ 3) / (1 - e * Real.cos (E0 t))))) t :=
        ((Real.hasDerivAt_cos (E0 t)).comp t (hE0_d1 t)).const_mul e
      convert (hasDerivAt_const t (1 : ℝ)).fun_sub hc using 1; ring
    have hden2 := hden1.fun_pow 2
    have hq := (hasDerivAt_const t (Real.sqrt (μ * (1 - e ^ 2) / a ^ 3))).fun_div hden2 (pow_pos hden_pos 2).ne'
    convert hq using 1
    dsimp only [ν0'']
    field_simp [hden_pos.ne']
    ring
  have hν0_geom : ∀ t : ℝ,
      R0 t = ![eucNorm (R0 t) * Real.cos (ν0 t), eucNorm (R0 t) * Real.sin (ν0 t), 0] ∧
      eucNorm (R0 t) = p / (1 + e * Real.cos (ν0 t)) ∧
      ν0' t = Real.sqrt (μ * p) / (eucNorm (R0 t)) ^ 2 := by
    intro t
    have hcs := hν_cs (E0 t)
    have hr := hR_norm t
    have hden_pos := (one_sub_e_cos_pos he0 he1 (E0 t)).2
    have hR_eq : R0 t = ![eucNorm (R0 t) * Real.cos (ν0 t), eucNorm (R0 t) * Real.sin (ν0 t), 0] := by
      ext i
      fin_cases i
      · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hR_0 t, Matrix.cons_val_zero]
        rw [hr, show ν0 t = keplerNu e (E0 t) from rfl, hcs.1, mul_assoc,
          mul_div_cancel₀ _ hden_pos.ne']
      · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, hR_1 t, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [hr, show ν0 t = keplerNu e (E0 t) from rfl, hcs.2]
        field_simp [hden_pos.ne']
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hR_2 t, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
    have hp_eq : p = a * (1 - e ^ 2) := by dsimp only [p, a]; field_simp [h1e.ne']; ring
    have h1ec : 1 + e * Real.cos (ν0 t) = (1 - e ^ 2) / (1 - e * Real.cos (E0 t)) := by
      change 1 + e * Real.cos (keplerNu e (E0 t)) = _
      rw [hcs.1]; field_simp [hden_pos.ne']; ring
    have hr_polar : eucNorm (R0 t) = p / (1 + e * Real.cos (ν0 t)) := by
      rw [hr, hp_eq, h1ec]
      field_simp [h1e2.ne', hden_pos.ne']
    have hν'_eq : ν0' t = Real.sqrt (μ * p) / (eucNorm (R0 t)) ^ 2 := by
      dsimp only [ν0']
      rw [hr]
      have hrt_p : Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) = Real.sqrt (μ * p) / a ^ 2 := by
        rw [hp_eq]
        have hsq : (Real.sqrt (μ * (1 - e ^ 2) / a ^ 3)) ^ 2 =
            (Real.sqrt (μ * (a * (1 - e ^ 2))) / a ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), div_pow (Real.sqrt _), Real.sq_sqrt (by positivity)]
          field_simp [ha.ne']
        have h1 := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by positivity)] at h1
      rw [hrt_p]
      field_simp [ha.ne', hden_pos.ne']
    exact ⟨hR_eq, hr_polar, hν'_eq⟩
  exact ⟨⟨ha, hp, hT⟩, hbounds, hR_deriv, hV_deriv, hE_init,
    ⟨hν0_0, hν0_per, hν0_d1, hν0_d2, hν0_geom⟩⟩

/-! ### Section B: Realizable `C²` Zero-Spin Collision-Free Hopf Strokes -/

protected lemma g4nChart_c2_and_zero_spin
    (M L q0 : ℝ) (θ θ' θ'' β β' β'' χ χ' χ'' : ℝ → ℝ)
    (hM : 0 < M) (hL : 0 < L)
    (hθ1 : ∀ t, HasDerivAt θ (θ' t) t) (hθ2 : ∀ t, HasDerivAt θ' (θ'' t) t)
    (hβ1 : ∀ t, HasDerivAt β (β' t) t) (hβ2 : ∀ t, HasDerivAt β' (β'' t) t)
    (hχ1 : ∀ t, HasDerivAt χ (χ' t) t) (hχ2 : ∀ t, HasDerivAt χ' (χ'' t) t)
    (hq_bnd : ∀ t, |Real.sin (β t)| ≤ q0)
    (hcos_ne : ∀ t, Real.cos (β t) ≠ 0)
    (hspin_lift : ∀ t, χ' t = -(2 * θ' t) / Real.cos (β t)) :
    let m := M / 3
    let I0 := (2 / 3 : ℝ) * M * L ^ 2
    let ρ : Fin 3 → ℝ → Fin 3 → ℝ := fun k t => embed3 (g4nChart L (θ t) (β t) (χ t) k)
    ∃ (ρ' ρ'' : Fin 3 → ℝ → Fin 3 → ℝ),
      (∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t) ∧
      (∀ k t i, HasDerivAt (fun s => ρ' k s i) (ρ'' k t i) t) ∧
      (∀ t i, ∑ k : Fin 3, ρ k t i = 0) ∧
      (∀ t i, ∑ k : Fin 3, ρ' k t i = 0) ∧
      (∀ t i, ∑ k : Fin 3, ρ'' k t i = 0) ∧
      (∀ k t, ρ k t 2 = 0) ∧
      (∀ t, m * (∑ k : Fin 3, normSq3 (ρ k t)) = I0) ∧
      (∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L) ∧
      (∀ t,
        (∑ k : Fin 3, m * (ρ k t 0) ^ 2) + (∑ k : Fin 3, m * (ρ k t 1) ^ 2) = I0 ∧
        (∑ k : Fin 3, m * (ρ k t 0) ^ 2) - (∑ k : Fin 3, m * (ρ k t 1) ^ 2) =
          I0 * Real.sin (β t) * Real.cos (2 * θ t) ∧
        2 * (∑ k : Fin 3, m * ρ k t 0 * ρ k t 1) =
          I0 * Real.sin (β t) * Real.sin (2 * θ t)) ∧
      (∀ t, ∑ k : Fin 3, m * (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) = 0) ∧
      (∀ t, ∀ k j : Fin 3, k ≠ j →
        2 * L ^ 2 * (1 - q0) ≤ normSq3 (fun i => ρ k t i - ρ j t i)) := by
  intro m I0 ρ
  let wp : ℝ → ℂ := fun t =>
    ((Real.sqrt 2 * L * Real.cos (β t / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))
  let wm : ℝ → ℂ := fun t =>
    ((Real.sqrt 2 * L * Real.sin (β t / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))
  let wp' : ℝ → ℂ := fun t =>
    ((Real.sqrt 2 * L * (-Real.sin (β t / 2) * (β' t / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) +
    wp t * (Complex.I * ((θ' t + χ' t / 2 : ℝ) : ℂ))
  let wm' : ℝ → ℂ := fun t =>
    ((Real.sqrt 2 * L * (Real.cos (β t / 2) * (β' t / 2)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) +
    wm t * (Complex.I * ((θ' t - χ' t / 2 : ℝ) : ℂ))
  have hwp1 : ∀ t, HasDerivAt wp (wp' t) t := by
    intro t
    exact (theorem_g1_zero_spin_rotational_wall M L θ β χ t (θ' t) (β' t) (χ' t)
      (hθ1 t) (hβ1 t) (hχ1 t) hM hL.ne' (hcos_ne t)).1
  have hwm1 : ∀ t, HasDerivAt wm (wm' t) t := by
    intro t
    exact (theorem_g1_zero_spin_rotational_wall M L θ β χ t (θ' t) (β' t) (χ' t)
      (hθ1 t) (hβ1 t) (hχ1 t) hM hL.ne' (hcos_ne t)).2.1
  have hwp2 : ∀ t, ∃ w2 : ℂ, HasDerivAt wp' w2 t := by
    intro t
    have hβh : HasDerivAt (fun s => β s / 2) (β' t / 2) t := (hβ1 t).div_const 2
    have hph : HasDerivAt (fun s => θ s + χ s / 2) (θ' t + χ' t / 2) t :=
      (hθ1 t).fun_add ((hχ1 t).div_const 2)
    have hph' : HasDerivAt (fun s => θ' s + χ' s / 2) (θ'' t + χ'' t / 2) t :=
      (hθ2 t).fun_add ((hχ2 t).div_const 2)
    have ha : HasDerivAt (fun s => Real.sqrt 2 * L * (-Real.sin (β s / 2) * (β' s / 2)))
        (Real.sqrt 2 * L * ((-(Real.cos (β t / 2) * (β' t / 2))) * (β' t / 2) +
          (-Real.sin (β t / 2)) * (β'' t / 2))) t :=
      (((hβh.sin).neg).fun_mul ((hβ2 t).div_const 2)).const_mul (Real.sqrt 2 * L)
    have hexp : HasDerivAt (fun s => Complex.exp (Complex.I * ((θ s + χ s / 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ)) * (Complex.I * ((θ' t + χ' t / 2 : ℝ) : ℂ))) t := by
      simpa [mul_comm] using ((hph.ofReal_comp).const_mul Complex.I).cexp
    have hpart1 := (ha.ofReal_comp).fun_mul hexp
    have hpart2 := (hwp1 t).fun_mul ((hph'.ofReal_comp).const_mul Complex.I)
    exact ⟨_, hpart1.fun_add hpart2⟩
  have hwm2 : ∀ t, ∃ w2 : ℂ, HasDerivAt wm' w2 t := by
    intro t
    have hβh : HasDerivAt (fun s => β s / 2) (β' t / 2) t := (hβ1 t).div_const 2
    have hph : HasDerivAt (fun s => θ s - χ s / 2) (θ' t - χ' t / 2) t :=
      (hθ1 t).fun_sub ((hχ1 t).div_const 2)
    have hph' : HasDerivAt (fun s => θ' s - χ' s / 2) (θ'' t - χ'' t / 2) t :=
      (hθ2 t).fun_sub ((hχ2 t).div_const 2)
    have ha : HasDerivAt (fun s => Real.sqrt 2 * L * (Real.cos (β s / 2) * (β' s / 2)))
        (Real.sqrt 2 * L * ((-Real.sin (β t / 2) * (β' t / 2)) * (β' t / 2) +
          Real.cos (β t / 2) * (β'' t / 2))) t :=
      ((hβh.cos).fun_mul ((hβ2 t).div_const 2)).const_mul (Real.sqrt 2 * L)
    have hexp : HasDerivAt (fun s => Complex.exp (Complex.I * ((θ s - χ s / 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ)) * (Complex.I * ((θ' t - χ' t / 2 : ℝ) : ℂ))) t := by
      simpa [mul_comm] using ((hph.ofReal_comp).const_mul Complex.I).cexp
    have hpart1 := (ha.ofReal_comp).fun_mul hexp
    have hpart2 := (hwm1 t).fun_mul ((hph'.ofReal_comp).const_mul Complex.I)
    exact ⟨_, hpart1.fun_add hpart2⟩
  choose wp'' hwp'' using hwp2
  choose wm'' hwm'' using hwm2
  let mapRho : ℂ → ℂ → Fin 3 → ℂ := fun u v => jacobiToRho (chiralToJacobi u v).1 (chiralToJacobi u v).2
  have hlin_deriv : ∀ (u u' v v' : ℝ → ℂ) (t : ℝ),
      HasDerivAt u (u' t) t → HasDerivAt v (v' t) t →
      ∀ k : Fin 3, HasDerivAt (fun s => mapRho (u s) (v s) k) (mapRho (u' t) (v' t) k) t := by
    intro u u' v v' t hu hv k
    have hz1 : HasDerivAt (fun s => (chiralToJacobi (u s) (v s)).1) ((chiralToJacobi (u' t) (v' t)).1) t := by
      dsimp only [chiralToJacobi]; exact (hu.fun_add hv).div_const _
    have hz2 : HasDerivAt (fun s => (chiralToJacobi (u s) (v s)).2) ((chiralToJacobi (u' t) (v' t)).2) t := by
      dsimp only [chiralToJacobi]; exact ((hu.fun_sub hv).const_mul (-Complex.I)).div_const _
    fin_cases k
    · dsimp only [mapRho, jacobiToRho]; exact (hz1.div_const _).fun_add (hz2.div_const _)
    · dsimp only [mapRho, jacobiToRho]; exact ((hz1.neg).div_const _).fun_add (hz2.div_const _)
    · dsimp only [mapRho, jacobiToRho]; exact (hz2.const_mul (-(2 : ℂ))).div_const _
  let ρ' : Fin 3 → ℝ → Fin 3 → ℝ := fun k t => embed3 (mapRho (wp' t) (wm' t) k)
  let ρ'' : Fin 3 → ℝ → Fin 3 → ℝ := fun k t => embed3 (mapRho (wp'' t) (wm'' t) k)
  have hre_d : ∀ (f : ℝ → ℂ) (f' : ℂ) (t : ℝ), HasDerivAt f f' t → HasDerivAt (fun s => (f s).re) f'.re t :=
    fun _ _ _ hf => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hf
  have him_d : ∀ (f : ℝ → ℂ) (f' : ℂ) (t : ℝ), HasDerivAt f f' t → HasDerivAt (fun s => (f s).im) f'.im t :=
    fun _ _ _ hf => Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hf
  have hρ1 : ∀ k t i, HasDerivAt (fun s => ρ k s i) (ρ' k t i) t := by
    intro k t i
    have hc := hlin_deriv wp wp' wm wm' t (hwp1 t) (hwm1 t) k
    fin_cases i
    · exact hre_d _ _ t hc
    · exact him_d _ _ t hc
    · exact hasDerivAt_const t 0
  have hρ2 : ∀ k t i, HasDerivAt (fun s => ρ' k s i) (ρ'' k t i) t := by
    intro k t i
    have hc := hlin_deriv wp' wp'' wm' wm'' t (hwp'' t) (hwm'' t) k
    fin_cases i
    · exact hre_d _ _ t hc
    · exact him_d _ _ t hc
    · exact hasDerivAt_const t 0
  have hmap_bary : ∀ u v : ℂ, ∑ k : Fin 3, mapRho u v k = 0 := fun u v =>
    (chiral_hopf_unitary_and_sphere u v).2.1
  have hsum_embed : ∀ (u v : ℂ) (i : Fin 3), ∑ k : Fin 3, embed3 (mapRho u v k) i = 0 := by
    intro u v i
    have h0 := hmap_bary u v
    fin_cases i
    · have := congrArg Complex.re h0
      simpa [embed3, Fin.sum_univ_three] using this
    · have := congrArg Complex.im h0
      simpa [embed3, Fin.sum_univ_three] using this
    · simp [embed3]
  have hρ_ns : ∀ (z : ℂ), normSq3 (embed3 z) = Complex.normSq z := by
    intro z; simp only [normSq3, embed3, Fin.sum_univ_three, Complex.normSq_apply]
    change z.re ^ 2 + z.im ^ 2 + 0 ^ 2 = z.re * z.re + z.im * z.im; ring
  have hwp_wm_sq : ∀ t, Complex.normSq (wp t) + Complex.normSq (wm t) = 2 * L ^ 2 := by
    intro t
    have he1 : Complex.normSq (Complex.exp (Complex.I * ((θ t + χ t / 2 : ℝ) : ℂ))) = 1 := by
      rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    have he2 : Complex.normSq (Complex.exp (Complex.I * ((θ t - χ t / 2 : ℝ) : ℂ))) = 1 := by
      rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    dsimp only [wp, wm]
    rw [map_mul, map_mul, he1, he2, mul_one, mul_one, Complex.normSq_ofReal, Complex.normSq_ofReal]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsc := Real.cos_sq_add_sin_sq (β t / 2)
    calc
      Real.sqrt 2 * L * Real.cos (β t / 2) * (Real.sqrt 2 * L * Real.cos (β t / 2)) +
        Real.sqrt 2 * L * Real.sin (β t / 2) * (Real.sqrt 2 * L * Real.sin (β t / 2))
        = (Real.sqrt 2) ^ 2 * L ^ 2 * ((Real.cos (β t / 2)) ^ 2 + (Real.sin (β t / 2)) ^ 2) := by ring
      _ = 2 * L ^ 2 := by rw [h2, hsc, mul_one]
  have hiso : ∀ t, m * (∑ k : Fin 3, normSq3 (ρ k t)) = I0 := by
    intro t
    have hsum : ∑ k : Fin 3, normSq3 (ρ k t) = 2 * L ^ 2 := by
      have hu := (chiral_hopf_unitary_and_sphere (wp t) (wm t)).2.2.2.1
      have heq : ∑ k : Fin 3, normSq3 (ρ k t) = ∑ k : Fin 3, Complex.normSq (mapRho (wp t) (wm t) k) := by
        apply Finset.sum_congr rfl; intro k _; exact hρ_ns _
      rw [heq, hu, hwp_wm_sq t]
    rw [hsum]; dsimp only [m, I0]; ring
  have harm : ∀ k t, eucNorm (ρ k t) ≤ Real.sqrt 2 * L := by
    intro k t
    have hsum : ∑ j : Fin 3, normSq3 (ρ j t) = 2 * L ^ 2 := by
      have hi := hiso t; dsimp only [m, I0] at hi
      have hmn : M / 3 ≠ 0 := by positivity
      have : (M / 3) * (∑ j : Fin 3, normSq3 (ρ j t)) = (M / 3) * (2 * L ^ 2) := by linarith
      exact mul_left_cancel₀ hmn this
    have hsq : normSq3 (ρ k t) ≤ (Real.sqrt 2 * L) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hsum]
      simp only [Fin.sum_univ_three]
      match k with
      | 0 => linarith [PerturbedOrbitGain.p_normSq3_nonneg (ρ 1 t), PerturbedOrbitGain.p_normSq3_nonneg (ρ 2 t)]
      | 1 => linarith [PerturbedOrbitGain.p_normSq3_nonneg (ρ 0 t), PerturbedOrbitGain.p_normSq3_nonneg (ρ 2 t)]
      | 2 => linarith [PerturbedOrbitGain.p_normSq3_nonneg (ρ 0 t), PerturbedOrbitGain.p_normSq3_nonneg (ρ 1 t)]
    have he : (eucNorm (ρ k t)) ^ 2 ≤ (Real.sqrt 2 * L) ^ 2 := by rw [PerturbedOrbitGain.p_eucNorm_sq]; exact hsq
    exact le_of_sq_le_sq he (mul_nonneg (Real.sqrt_nonneg 2) hL.le)
  have hquad : ∀ t,
      (∑ k : Fin 3, m * (ρ k t 0) ^ 2) + (∑ k : Fin 3, m * (ρ k t 1) ^ 2) = I0 ∧
      (∑ k : Fin 3, m * (ρ k t 0) ^ 2) - (∑ k : Fin 3, m * (ρ k t 1) ^ 2) =
        I0 * Real.sin (β t) * Real.cos (2 * θ t) ∧
      2 * (∑ k : Fin 3, m * ρ k t 0 * ρ k t 1) =
        I0 * Real.sin (β t) * Real.sin (2 * θ t) := by
    intro t
    have h1 : (∑ k : Fin 3, m * (ρ k t 0) ^ 2) + (∑ k : Fin 3, m * (ρ k t 1) ^ 2) = I0 := by
      have hi := hiso t
      have hrew : m * (∑ k : Fin 3, normSq3 (ρ k t)) =
          (∑ k : Fin 3, m * (ρ k t 0) ^ 2) + (∑ k : Fin 3, m * (ρ k t 1) ^ 2) := by
        simp only [normSq3, ρ, embed3, Fin.sum_univ_three]
        change m * (((mapRho (wp t) (wm t) 0).re ^ 2 + (mapRho (wp t) (wm t) 0).im ^ 2 + 0 ^ 2) +
          ((mapRho (wp t) (wm t) 1).re ^ 2 + (mapRho (wp t) (wm t) 1).im ^ 2 + 0 ^ 2) +
          ((mapRho (wp t) (wm t) 2).re ^ 2 + (mapRho (wp t) (wm t) 2).im ^ 2 + 0 ^ 2)) =
          (m * (mapRho (wp t) (wm t) 0).re ^ 2 + m * (mapRho (wp t) (wm t) 1).re ^ 2 + m * (mapRho (wp t) (wm t) 2).re ^ 2) +
          (m * (mapRho (wp t) (wm t) 0).im ^ 2 + m * (mapRho (wp t) (wm t) 1).im ^ 2 + m * (mapRho (wp t) (wm t) 2).im ^ 2)
        ring
      rw [← hrew]; exact hi
    have hqc := (theorem_g1_zero_spin_rotational_wall M L θ β χ t (θ' t) (β' t) (χ' t)
      (hθ1 t) (hβ1 t) (hχ1 t) hM hL.ne' (hcos_ne t)).2.2.2.1
    have hre := congrArg Complex.re hqc
    have him := congrArg Complex.im hqc
    have hexp_re : (((I0 * Real.sin (β t) : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ t : ℝ) : ℂ))).re =
        I0 * Real.sin (β t) * Real.cos (2 * θ t) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hexp_im : (((I0 * Real.sin (β t) : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * θ t : ℝ) : ℂ))).im =
        I0 * Real.sin (β t) * Real.sin (2 * θ t) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have h2 : (∑ k : Fin 3, m * (ρ k t 0) ^ 2) - (∑ k : Fin 3, m * (ρ k t 1) ^ 2) =
        I0 * Real.sin (β t) * Real.cos (2 * θ t) := by
      rw [← hexp_re, ← hre]
      simp only [Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, sq, ρ, embed3]
      change (m * ((mapRho (wp t) (wm t) 0).re * (mapRho (wp t) (wm t) 0).re) +
          m * ((mapRho (wp t) (wm t) 1).re * (mapRho (wp t) (wm t) 1).re) +
          m * ((mapRho (wp t) (wm t) 2).re * (mapRho (wp t) (wm t) 2).re)) -
        (m * ((mapRho (wp t) (wm t) 0).im * (mapRho (wp t) (wm t) 0).im) +
          m * ((mapRho (wp t) (wm t) 1).im * (mapRho (wp t) (wm t) 1).im) +
          m * ((mapRho (wp t) (wm t) 2).im * (mapRho (wp t) (wm t) 2).im)) = _
      ring
    have h3 : 2 * (∑ k : Fin 3, m * ρ k t 0 * ρ k t 1) =
        I0 * Real.sin (β t) * Real.sin (2 * θ t) := by
      rw [← hexp_im, ← him]
      simp only [Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, sq, ρ, embed3]
      change 2 * (m * (mapRho (wp t) (wm t) 0).re * (mapRho (wp t) (wm t) 0).im +
          m * (mapRho (wp t) (wm t) 1).re * (mapRho (wp t) (wm t) 1).im +
          m * (mapRho (wp t) (wm t) 2).re * (mapRho (wp t) (wm t) 2).im) = _
      ring
    exact ⟨h1, h2, h3⟩
  have hspin : ∀ t, ∑ k : Fin 3, m * (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) = 0 := by
    intro t
    have hzero_w : (starRingEnd ℂ (wp t) * wp' t + starRingEnd ℂ (wm t) * wm' t).im = 0 := by
      have hiff := (theorem_g1_zero_spin_rotational_wall M L θ β χ t (θ' t) (β' t) (χ' t)
        (hθ1 t) (hβ1 t) (hχ1 t) hM hL.ne' (hcos_ne t)).2.2.2.2.2.2.2.1
      exact hiff.mpr (hspin_lift t)
    have hchiral := angular_momentum_chiral_invariant (wp t) (wm t) (wp' t) (wm' t)
    have hzero_z : (starRingEnd ℂ (chiralToJacobi (wp t) (wm t)).1 * (chiralToJacobi (wp' t) (wm' t)).1 +
        starRingEnd ℂ (chiralToJacobi (wp t) (wm t)).2 * (chiralToJacobi (wp' t) (wm' t)).2).im = 0 := by
      rw [hchiral, hzero_w]
    set z1 := (chiralToJacobi (wp t) (wm t)).1
    set z2 := (chiralToJacobi (wp t) (wm t)).2
    set z1' := (chiralToJacobi (wp' t) (wm' t)).1
    set z2' := (chiralToJacobi (wp' t) (wm' t)).2
    have hjac : ∑ k : Fin 3, (ρ k t 0 * ρ' k t 1 - ρ k t 1 * ρ' k t 0) =
        (starRingEnd ℂ z1 * z1' + starRingEnd ℂ z2 * z2').im := by
      have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h6s : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have h6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
      simp only [Fin.sum_univ_three, ρ, ρ', embed3, mapRho, jacobiToRho]
      change ((z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)).re *
              (z1' / (Real.sqrt 2 : ℂ) + z2' / (Real.sqrt 6 : ℂ)).im -
              (z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)).im *
              (z1' / (Real.sqrt 2 : ℂ) + z2' / (Real.sqrt 6 : ℂ)).re) +
             ((-z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)).re *
              (-z1' / (Real.sqrt 2 : ℂ) + z2' / (Real.sqrt 6 : ℂ)).im -
              (-z1 / (Real.sqrt 2 : ℂ) + z2 / (Real.sqrt 6 : ℂ)).im *
              (-z1' / (Real.sqrt 2 : ℂ) + z2' / (Real.sqrt 6 : ℂ)).re) +
             ((-(2 : ℂ) * z2 / (Real.sqrt 6 : ℂ)).re *
              (-(2 : ℂ) * z2' / (Real.sqrt 6 : ℂ)).im -
              (-(2 : ℂ) * z2 / (Real.sqrt 6 : ℂ)).im *
              (-(2 : ℂ) * z2' / (Real.sqrt 6 : ℂ)).re) =
        (starRingEnd ℂ z1 * z1' + starRingEnd ℂ z2 * z2').im
      simp only [Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
      field_simp [h2ne, h6ne]
      have h2sq : (Real.sqrt 2) ^ 2 = 2 := by rw [sq, h2s]
      have h6sq : (Real.sqrt 6) ^ 2 = 6 := by rw [sq, h6s]
      ring_nf
      rw [h2sq, h6sq]
      ring
    rw [← Finset.mul_sum, hjac, hzero_z, mul_zero]
  have hsep : ∀ t, ∀ k j : Fin 3, k ≠ j →
      2 * L ^ 2 * (1 - q0) ≤ normSq3 (fun i => ρ k t i - ρ j t i) := by
    intro t k j hkj
    have hpw := g4nChart_pairwise_sq_separations L (θ t) (β t) (χ t)
    have hdiff_ns : ∀ a b : Fin 3, normSq3 (fun i => ρ a t i - ρ b t i) =
        Complex.normSq (g4nChart L (θ t) (β t) (χ t) a - g4nChart L (θ t) (β t) (χ t) b) := by
      intro a b
      simp only [normSq3, ρ, embed3, Fin.sum_univ_three, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im]
      change ((g4nChart L (θ t) (β t) (χ t) a).re - (g4nChart L (θ t) (β t) (χ t) b).re) ^ 2 +
        ((g4nChart L (θ t) (β t) (χ t) a).im - (g4nChart L (θ t) (β t) (χ t) b).im) ^ 2 + (0 - 0) ^ 2 = _
      ring
    have hns_comm : ∀ x y : ℂ, Complex.normSq (x - y) = Complex.normSq (y - x) := by
      intro x y; rw [← Complex.normSq_neg, neg_sub]
    have hcos_bnd : ∀ φ : ℝ, 1 - q0 ≤ 1 + Real.sin (β t) * Real.cos φ := by
      intro φ
      have h1 : |Real.sin (β t) * Real.cos φ| ≤ q0 := by
        rw [abs_mul]
        calc |Real.sin (β t)| * |Real.cos φ| ≤ q0 * 1 :=
          mul_le_mul (hq_bnd t) (Real.abs_cos_le_one φ) (abs_nonneg _) (le_trans (abs_nonneg _) (hq_bnd t))
          _ = q0 := mul_one q0
      linarith [(abs_le.mp h1).1]
    rw [hdiff_ns k j]
    match k, j with
    | 0, 0 => exact absurd rfl hkj
    | 0, 1 => rw [hpw.1]; exact mul_le_mul_of_nonneg_left (hcos_bnd _) (by positivity)
    | 0, 2 => rw [hns_comm, hpw.2.2]; exact mul_le_mul_of_nonneg_left (hcos_bnd _) (by positivity)
    | 1, 0 => rw [hns_comm, hpw.1]; exact mul_le_mul_of_nonneg_left (hcos_bnd _) (by positivity)
    | 1, 1 => exact absurd rfl hkj
    | 1, 2 => rw [hpw.2.1]; exact mul_le_mul_of_nonneg_left (hcos_bnd _) (by positivity)
    | 2, 0 => rw [hpw.2.2]; exact mul_le_mul_of_nonneg_left (hcos_bnd _) (by positivity)
    | 2, 1 => rw [hns_comm, hpw.2.1]; exact mul_le_mul_of_nonneg_left (hcos_bnd _) (by positivity)
    | 2, 2 => exact absurd rfl hkj
  exact ⟨ρ', ρ'', hρ1, hρ2, fun t i => hsum_embed (wp t) (wm t) i,
    fun t i => hsum_embed (wp' t) (wm' t) i, fun t i => hsum_embed (wp'' t) (wm'' t) i,
    fun _ _ => rfl, hiso, harm, hquad, hspin, hsep⟩

end MorpheusHS1.PerturbedOrbitGain

end
