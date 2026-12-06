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
# Morpheus Horizon Synthesis Piece I: Actual Perturbed 3-Body Orbit Trajectory & Gain Theorem

Constructs the exact `C²` reference Keplerian ellipse `(R₀, V₀)` and two realizable zero-spin
collision-free `C²` Hopf shape-sphere strokes (`hopfStrokeSmooth` and `hopfStrokeTan`), proves
global existence via Mathlib4 Picard–Lindelöf (`IsPicardLindelof`) of exact unapproximated 3-body
Newton-EOM solutions (`F_ab = -F_ba`), and establishes continuity-bootstrap Grönwall trajectory
error bounds (`O(δ_p²)`) and quantitative energy/angular-momentum gain error bounds (`O(δ_p³)`)
guaranteeing positive actual-orbit gain (`ΔE_actual ≥ (1/2) ΔE_pred > 0`, `a_actual(T_orb) > a`,
and `Δh_actual ≥ (1/2) Δh_pred > 0`) below explicit positive thresholds (`NEG-E22`).
-/

namespace MorpheusHS1.PerturbedOrbitGain

open scoped BigOperators NNReal
open MorpheusHS1.TidalCancellation
open MorpheusHS1.HopfHolonomy
open MorpheusHS1.KineticWallG1
open MorpheusHS1.OrbitalWorkBridge
open MorpheusHS1.TrajectoryErrorBound

/-! ### Helper Norm & Clamp Lemmas -/

private lemma p_normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  simp only [normSq3, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private lemma p_eucNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

private lemma p_eucNorm_sq (v : Fin 3 → ℝ) : (eucNorm v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (p_normSq3_nonneg v)

private lemma p_eucNorm_pos_iff (v : Fin 3 → ℝ) : 0 < eucNorm v ↔ 0 < normSq3 v :=
  ⟨Real.sqrt_pos.mp, Real.sqrt_pos.mpr⟩

private lemma p_abs_dot3_le (u v : Fin 3 → ℝ) : |dot3 u v| ≤ eucNorm u * eucNorm v := by
  have hsq : |dot3 u v| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, p_eucNorm_sq, p_eucNorm_sq]
    simp only [dot3, normSq3, Fin.sum_univ_three]
    have hid : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
        (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
      ring
    have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
        (u 1 * v 2 - u 2 * v 1) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (p_eucNorm_nonneg u) (p_eucNorm_nonneg v))

private lemma p_eucNorm_add_le (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i + v i) ≤ eucNorm u + eucNorm v := by
  have hsq : (eucNorm (fun i => u i + v i)) ^ 2 ≤ (eucNorm u + eucNorm v) ^ 2 := by
    rw [p_eucNorm_sq]
    have hexp : normSq3 (fun i => u i + v i) = normSq3 u + 2 * dot3 u v + normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]; ring
    rw [hexp]
    have hcs : dot3 u v ≤ eucNorm u * eucNorm v := (le_abs_self _).trans (p_abs_dot3_le u v)
    nlinarith [p_eucNorm_sq u, p_eucNorm_sq v]
  exact le_of_sq_le_sq hsq (add_nonneg (p_eucNorm_nonneg u) (p_eucNorm_nonneg v))

private lemma p_eucNorm_sub_comm (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i - v i) = eucNorm (fun i => v i - u i) := by
  dsimp only [eucNorm]; congr 1; simp only [normSq3, Fin.sum_univ_three]; ring

private lemma p_abs_eucNorm_sub_le (u v : Fin 3 → ℝ) :
    |eucNorm u - eucNorm v| ≤ eucNorm (fun i => u i - v i) := by
  rw [abs_le]
  constructor
  · have h1 : eucNorm v ≤ eucNorm u + eucNorm (fun i => v i - u i) := by
      have heq : v = (fun i => u i + (v i - u i)) := by ext i; ring
      conv_lhs => rw [heq]
      exact p_eucNorm_add_le _ _
    rw [p_eucNorm_sub_comm] at h1; linarith
  · have h2 : eucNorm u ≤ eucNorm v + eucNorm (fun i => u i - v i) := by
      have heq : u = (fun i => v i + (u i - v i)) := by ext i; ring
      conv_lhs => rw [heq]
      exact p_eucNorm_add_le _ _
    linarith

private lemma p_abs_crossZ_le (u v : Fin 3 → ℝ) :
    |u 0 * v 1 - u 1 * v 0| ≤ eucNorm u * eucNorm v := by
  have hsq : |u 0 * v 1 - u 1 * v 0| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, p_eucNorm_sq, p_eucNorm_sq]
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
  exact le_of_sq_le_sq hsq (mul_nonneg (p_eucNorm_nonneg u) (p_eucNorm_nonneg v))

private lemma p_norm_le_eucNorm (v : Fin 3 → ℝ) : ‖v‖ ≤ eucNorm v := by
  rw [pi_norm_le_iff_of_nonneg (p_eucNorm_nonneg v)]
  intro i
  rw [Real.norm_eq_abs]
  have hsq : |v i| ^ 2 ≤ (eucNorm v) ^ 2 := by
    rw [sq_abs, p_eucNorm_sq]
    simp only [normSq3, Fin.sum_univ_three]
    match i with
    | 0 => linarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    | 1 => linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    | 2 => linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact le_of_sq_le_sq hsq (p_eucNorm_nonneg v)

private lemma p_eucNorm_le_sqrt3_norm (v : Fin 3 → ℝ) : eucNorm v ≤ Real.sqrt 3 * ‖v‖ := by
  have hsq : (eucNorm v) ^ 2 ≤ (Real.sqrt 3 * ‖v‖) ^ 2 := by
    rw [p_eucNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [normSq3, Fin.sum_univ_three]
    have h0 : (v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0) 2
    have h1 : (v 1) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1) 2
    have h2 : (v 2) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 2) 2
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg v))

private def clampR (c x : ℝ) : ℝ := max (-c) (min c x)

private def clampVec (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => clampR c (v i)

private lemma clampR_abs_le {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : |clampR c x| ≤ c := by
  dsimp only [clampR]
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {c x : ℝ} (hx : |x| ≤ c) : clampR c x = x := by
  dsimp only [clampR]
  have h := abs_le.mp hx
  rw [min_eq_right h.2, max_eq_right h.1]

private lemma clampR_lipschitz (c x y : ℝ) : |clampR c x - clampR c y| ≤ |x - y| := by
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

private lemma clampVec_eucNorm_le {c : ℝ} (hc : 0 ≤ c) (v : Fin 3 → ℝ) :
    eucNorm (clampVec c v) ≤ Real.sqrt 3 * c := by
  have hsq : (eucNorm (clampVec c v)) ^ 2 ≤ (Real.sqrt 3 * c) ^ 2 := by
    rw [p_eucNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp only [normSq3, clampVec, Fin.sum_univ_three]
    have h0 : (clampR c (v 0)) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (clampR_abs_le hc _) 2
    have h1 : (clampR c (v 1)) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (clampR_abs_le hc _) 2
    have h2 : (clampR c (v 2)) ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (clampR_abs_le hc _) 2
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 3) hc)

private lemma clampVec_eq_self {c : ℝ} {v : Fin 3 → ℝ} (hv : eucNorm v ≤ c) :
    clampVec c v = v := by
  ext i
  apply clampR_eq_self
  have hi : |v i| ≤ eucNorm v := by
    have h1 := p_norm_le_eucNorm v
    have h2 : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    exact h2.trans h1
  exact hi.trans hv

private lemma clampVec_eucNorm_lipschitz (c : ℝ) (u v : Fin 3 → ℝ) :
    eucNorm (fun i => clampVec c u i - clampVec c v i) ≤ eucNorm (fun i => u i - v i) := by
  apply Real.sqrt_le_sqrt
  simp only [normSq3, clampVec, Fin.sum_univ_three]
  have h : ∀ i : Fin 3, (clampR c (u i) - clampR c (v i)) ^ 2 ≤ (u i - v i) ^ 2 := by
    intro i
    rw [← sq_abs (clampR c (u i) - clampR c (v i)), ← sq_abs (u i - v i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (clampR_lipschitz c (u i) (v i)) 2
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

private lemma kepler_reference_ode_and_bounds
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
        rw [p_eucNorm_sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ μ / r_p)]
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

private lemma g4nChart_c2_and_zero_spin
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
      | 0 => linarith [p_normSq3_nonneg (ρ 1 t), p_normSq3_nonneg (ρ 2 t)]
      | 1 => linarith [p_normSq3_nonneg (ρ 0 t), p_normSq3_nonneg (ρ 2 t)]
      | 2 => linarith [p_normSq3_nonneg (ρ 0 t), p_normSq3_nonneg (ρ 1 t)]
    have he : (eucNorm (ρ k t)) ^ 2 ≤ (Real.sqrt 2 * L) ^ 2 := by rw [p_eucNorm_sq]; exact hsq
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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

private lemma hopfStrokeSmooth_props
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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
  have hg := g4nChart_c2_and_zero_spin M L q0 ν0 ν0' ν0'' β β' β'' χ χ' χ''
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

private lemma hopfStrokeTan_props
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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
  have hg := g4nChart_c2_and_zero_spin M L q0 θ ν0' ν0'' β (fun _ => 0) (fun _ => 0) χ χ' χ''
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

private lemma bootstrap_gronwall_trajectory_bound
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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
  have hW_nn : ∀ t, 0 ≤ W t := fun t => add_nonneg (mul_nonneg (sq_nonneg _) (p_normSq3_nonneg _)) (p_normSq3_nonneg _)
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
      rw [p_eucNorm_sq]
      linarith [mul_nonneg (sq_nonneg ω0) (p_normSq3_nonneg (u t))]
    have hu_sq : (eucNorm (u t)) ^ 2 ≤ (r_p / 4) ^ 2 := by
      have h1 : ω0 ^ 2 * normSq3 (u t) ≤ c_thr := by
        dsimp only [c_thr]; linarith [p_normSq3_nonneg (w t)]
      have h2 : c_thr = ω0 ^ 2 * (r_p / 4) ^ 2 := by
        dsimp only [c_thr]; rw [← hω0_rp]; ring
      rw [h2] at h1
      rw [p_eucNorm_sq]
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
      have hsub := (abs_le.mp (p_abs_eucNorm_sub_le (R t) (R0 t))).1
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
      exact hlip.trans (mul_le_mul_of_nonneg_right hconst (p_eucNorm_nonneg _))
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
      dsimp only [W, au, aw]; rw [mul_pow, p_eucNorm_sq, p_eucNorm_sq]
    have hamgm : 2 * (ω0 * au) * aw ≤ W t := by
      rw [hW_eq]
      have hsq : 0 ≤ (ω0 * au - aw) ^ 2 := sq_nonneg _
      have hexp : (ω0 * au) ^ 2 + aw ^ 2 - 2 * (ω0 * au) * aw = (ω0 * au - aw) ^ 2 := by ring
      linarith
    have ht1 : 2 * ω0 ^ 2 * dot3 (u t) (w t) ≤ ω0 * W t := by
      have hd : dot3 (u t) (w t) ≤ au * aw := (le_abs_self _).trans (p_abs_dot3_le _ _)
      calc 2 * ω0 ^ 2 * dot3 (u t) (w t) ≤ 2 * ω0 ^ 2 * (au * aw) :=
            mul_le_mul_of_nonneg_left hd (by positivity)
        _ = ω0 * (2 * (ω0 * au) * aw) := by ring
        _ ≤ ω0 * W t := mul_le_mul_of_nonneg_left hamgm hω0_pos.le
    have ht2 : 2 * dot3 (w t) dG ≤ 10 * ω0 * W t := by
      have hd : dot3 (w t) dG ≤ aw * eucNorm dG := (le_abs_self _).trans (p_abs_dot3_le _ _)
      have h1 : dot3 (w t) dG ≤ aw * (10 * ω0 ^ 2 * au) :=
        hd.trans (mul_le_mul_of_nonneg_left hdG_bnd (p_eucNorm_nonneg _))
      calc 2 * dot3 (w t) dG ≤ 2 * (aw * (10 * ω0 ^ 2 * au)) := by linarith
        _ = 10 * ω0 * (2 * (ω0 * au) * aw) := by ring
        _ ≤ 10 * ω0 * W t := mul_le_mul_of_nonneg_left hamgm (by positivity)
    have ht3 : 2 * dot3 (w t) aTid ≤ ω0 * W t + B ^ 2 / ω0 := by
      have hd : dot3 (w t) aTid ≤ aw * eucNorm aTid := (le_abs_self _).trans (p_abs_dot3_le _ _)
      have h1 : dot3 (w t) aTid ≤ aw * B :=
        hd.trans (mul_le_mul_of_nonneg_left haTid_bnd (p_eucNorm_nonneg _))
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
        linarith only [hW_t', p_normSq3_nonneg (w t)]
      rw [← hω0_rp] at h1
      have h2 : (1000 * E_gron * δ_p ^ 2 * (ω0 * r_p)) ^ 2 =
          ω0 ^ 2 * (1000 * E_gron * δ_p ^ 2 * r_p) ^ 2 := by ring
      rw [h2] at h1
      rw [p_eucNorm_sq]
      exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hω0_pos)
    exact le_of_sq_le_sq hsq (by positivity)
  have hw_bnd : eucNorm (w t) ≤ 1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p) := by
    have hsq : (eucNorm (w t)) ^ 2 ≤ (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) ^ 2 := by
      rw [p_eucNorm_sq]
      have hnn := mul_nonneg (sq_nonneg ω0) (p_normSq3_nonneg (u t))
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
    have hsub := (abs_le.mp (p_abs_eucNorm_sub_le (R t) (R0 t))).1
    change -eucNorm (u t) ≤ eucNorm (R t) - eucNorm (R0 t) at hsub
    have hR0_t := (hbounds t).2.1
    linarith only [hsub, hu_lt, hR0_t]
  have hR_ns : 0 < normSq3 (R t) := (p_eucNorm_pos_iff (R t)).mp (by linarith only [hrp, hR_ge])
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

private lemma picard_lindelof_actual_3body_existence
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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
      exact p_eucNorm_add_le _ _
    have hneg : eucNorm (fun j => -(clampVec c_u u j + ρ k t j)) =
        eucNorm (fun j => clampVec c_u u j + ρ k t j) := by
      dsimp only [eucNorm]; congr 1; simp only [normSq3, Fin.sum_univ_three]; ring
    have htri2 := p_eucNorm_add_le (clampVec c_u u) (ρ k t)
    have hcu_bnd : eucNorm (clampVec c_u u) ≤ Real.sqrt 3 * c_u := clampVec_eucNorm_le hcu_pos.le u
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
          exact (clampR_lipschitz c_w (x.2 i) (y.2 i)).trans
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
                ≤ eucNorm (fun j => x.1 j - y.1 j) := clampVec_eucNorm_lipschitz c_u x.1 y.1
              _ ≤ Real.sqrt 3 * ‖x.1 - y.1‖ := p_eucNorm_le_sqrt3_norm (x.1 - y.1)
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
            exact (p_eucNorm_add_le _ _).trans (add_le_add (p_eucNorm_add_le _ _) le_rfl)
          have htot : ∑ k : Fin 3, eucNorm (fun i =>
              centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i -
              centralGrav μ (fun j => R0 t j + clampVec c_u y.1 j + ρ k t j) i) ≤
              3 * ((8 * μ / r_safe ^ 3) * ‖x - y‖) := by
            rw [Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2]
          linarith [htri.trans htot]
        have hK2 : 8 * μ / r_safe ^ 3 ≤ K_pic := le_max_right _ _
        calc ‖_‖ ≤ eucNorm _ := p_norm_le_eucNorm _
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
          intro i; exact clampR_abs_le hcw_pos.le (x.2 i)
        exact h1.trans (le_max_left _ _)
      · have heuc2 : eucNorm (f t x).2 ≤ 2 * μ / r_safe ^ 2 := by
          have hrew : (f t x).2 = fun i =>
              ((1 / 3 : ℝ) * ∑ k : Fin 3,
                centralGrav μ (fun j => R0 t j + clampVec c_u x.1 j + ρ k t j) i) +
              (-centralGrav μ (R0 t) i) := by ext i; dsimp only [f]; ring
          rw [hrew]
          have htri1 := p_eucNorm_add_le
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
            have ht1 := p_eucNorm_add_le (fun i => v0 i + v1 i) v2
            have ht2 := p_eucNorm_add_le v0 v1
            linarith only [ht1, ht2, hb0, hb1, hb2]
          rw [hneg, hsm] at htri1
          have h2 : 2 * μ / r_safe ^ 2 = 2 * (μ / r_safe ^ 2) := by ring
          linarith only [htri1, h1, hsum3, h2]
        exact (p_norm_le_eucNorm (f t x).2).trans (heuc2.trans (le_max_right _ _))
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
    have hcu_id : clampVec c_u (u t) = u t := clampVec_eq_self hu_le
    have hcw_id : clampVec c_w (w t) = w t := clampVec_eq_self hw_le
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
  have hboot := bootstrap_gronwall_trajectory_bound hμ hM hrp he0 he1 hL ρ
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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
  have hboot := bootstrap_gronwall_trajectory_bound hμ hM hrp he0 he1 hL ρ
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
        (fun t ht => (p_eucNorm_pos_iff _).mpr ((hboot t ht).2.2.2.2.2.2 k)) i
    · exact hcg_on R hR_cont (fun t ht => (p_eucNorm_pos_iff _).mpr (hboot t ht).2.2.2.2.2.1) i
  have hmac0_c : ∀ i, ContinuousOn (fun t => mac0 t i) (Set.Icc 0 T_orb) := by
    intro i
    dsimp only [mac0, maccullaghAccel, eucNorm, normSq3]
    have hns : ContinuousOn (fun t => ∑ j : Fin 3, (R0 t j) ^ 2) (Set.Icc 0 T_orb) :=
      hsum3_on (fun j t => (R0 t j) ^ 2) (fun j => (hR0_c j).pow 2)
    have hns_pos : ∀ t ∈ Set.Icc (0 : ℝ) T_orb, 0 < ∑ j : Fin 3, (R0 t j) ^ 2 := fun t _ =>
      (p_eucNorm_pos_iff (R0 t)).mp (lt_of_lt_of_le hrp (hbounds t).2.1)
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
        exact p_eucNorm_add_le _ _
      have hrt_nn : 0 ≤ Real.sqrt (μ / r_p) := Real.sqrt_nonneg _
      linarith only [htri, hV0_le, hdV_lt, hrt_nn]
    have hR_le : eucNorm (R t) ≤ 3 * r_p / (1 - e) := by
      have htri : eucNorm (R t) ≤ eucNorm (R0 t) + eucNorm (fun i => R t i - R0 t i) := by
        have heq : R t = fun i => R0 t i + (R t i - R0 t i) := by ext i; ring
        conv_lhs => rw [heq]
        exact p_eucNorm_add_le _ _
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
        calc |t1| ≤ eucNorm (fun i => aTid t i - mac t i) * eucNorm (V t) := p_abs_dot3_le _ _
          _ ≤ (15000 * δ_p ^ 3 * (μ / r_p ^ 2)) * (3 * Real.sqrt (μ / r_p)) :=
            mul_le_mul hoct hV_le (p_eucNorm_nonneg _) (by positivity)
          _ = 45000 * δ_p ^ 3 * ((μ / r_p ^ 2) * Real.sqrt (μ / r_p)) := by ring
          _ = 45000 * δ_p ^ 3 * ω0 * (μ / r_p) := by rw [hμrp2_v]; ring
      have h2 : |t2| ≤ 1290000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by
        calc |t2| ≤ eucNorm (fun i => mac t i - mac0 t i) * eucNorm (V t) := p_abs_dot3_le _ _
          _ ≤ (430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2)) * (3 * Real.sqrt (μ / r_p)) :=
            mul_le_mul hmac_lip hV_le (p_eucNorm_nonneg _) (by positivity)
          _ = 1290000 * E_gron * δ_p ^ 3 * ((μ / r_p ^ 2) * Real.sqrt (μ / r_p)) := by ring
          _ = 1290000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by rw [hμrp2_v]; ring
      have h3 : |t3| ≤ 12000 * E_gron * δ_p ^ 3 * ω0 * (μ / r_p) := by
        calc |t3| ≤ eucNorm (mac0 t) * eucNorm (fun i => V t i - V0 t i) := p_abs_dot3_le _ _
          _ ≤ (12 * δ_p ^ 2 * (μ / r_p ^ 2)) * (1000 * E_gron * δ_p ^ 2 * Real.sqrt (μ / r_p)) :=
            mul_le_mul hmac0_bnd hdV (p_eucNorm_nonneg _) (by positivity)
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
              p_abs_crossZ_le (R t) (fun i => aTid t i - mac t i)
          _ ≤ (3 * r_p / (1 - e)) * (15000 * δ_p ^ 3 * (μ / r_p ^ 2)) :=
            mul_le_mul hR_le hoct (p_eucNorm_nonneg _) (by positivity)
          _ = (45000 / (1 - e)) * δ_p ^ 3 * (μ / r_p) := by field_simp [hrp.ne', h1e.ne']; ring
          _ = (45000 / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by rw [hω0_mrp]; ring
      have h2 : |s2| ≤ (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by
        calc |s2| ≤ eucNorm (R t) * eucNorm (fun i => mac t i - mac0 t i) :=
              p_abs_crossZ_le (R t) (fun i => mac t i - mac0 t i)
          _ ≤ (3 * r_p / (1 - e)) * (430000 * E_gron * δ_p ^ 3 * (μ / r_p ^ 2)) :=
            mul_le_mul hR_le hmac_lip (p_eucNorm_nonneg _) (by positivity)
          _ = (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * (μ / r_p) := by field_simp [hrp.ne', h1e.ne']; ring
          _ = (1290000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by rw [hω0_mrp]; ring
      have h3 : |s3| ≤ (12000 * E_gron / (1 - e)) * δ_p ^ 3 * ω0 * Real.sqrt (μ * r_p) := by
        have h1_div : (1 : ℝ) ≤ 1 / (1 - e) := by rw [le_div_iff₀ h1e]; linarith only [he0]
        calc |s3| ≤ eucNorm (fun i => R t i - R0 t i) * eucNorm (mac0 t) :=
              p_abs_crossZ_le (fun i => R t i - R0 t i) (mac0 t)
          _ ≤ (1000 * E_gron * δ_p ^ 2 * r_p) * (12 * δ_p ^ 2 * (μ / r_p ^ 2)) :=
            mul_le_mul hdR hmac0_bnd (p_eucNorm_nonneg _) (by positivity)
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
  have hk := kepler_reference_ode_and_bounds hμ hrp he0 he1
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
      hopfStrokeSmooth_props hμ hM hrp he0 he1 hq0 hq1 hL
    have hΔE_eq : ΔE_sm = κ_sm * δ_p ^ 2 * (μ / r_p) := by
      dsimp only [ΔE_sm, I0, p, κ_sm, δ_p]
      rw [div_pow, mul_pow (Real.sqrt 2) L, hrt2_sq]
      field_simp [hM.ne', hrp.ne', h1pe.ne']; ring
    have hΔE_pos : 0 < ΔE_sm := by rw [hΔE_eq]; positivity
    refine ⟨⟨ρ', hρ1, hb0, hiso, hspin, hsep⟩, ?_, ?_⟩
    · exact picard_lindelof_actual_3body_existence hμ hM hrp he0 he1 hL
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
      hopfStrokeTan_props hμ hM hrp he0 he1 hq0 hq1 hL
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
    · exact picard_lindelof_actual_3body_existence hμ hM hrp he0 he1 hL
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
