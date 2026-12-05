module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Cancellation-Free Tidal Acceleration & Quadrupole Duality

Formalizes Proposition 2.1 (`prop:cancelfree`) and Remark 2.2 (`NEG-W4`, `NEG-W26`, `NEG-W31`)
of Horizon Synthesis Piece I over canonical `ℝ` and `ℂ` types.
-/

namespace MorpheusHS1.TidalCancellation

open scoped BigOperators

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Exact algebraic cancellation identities (`NEG-W31` repaired):
    for `1 + s > 0` and `α = (√(1 + s))⁻¹`,
    `α - 1 = -s / ((1 + s) * (1 + α))` and
    `α^3 - 1 = -s * (1 + α + α^2) / ((1 + s) * (1 + α))`. -/
theorem alpha_cube_sub_one_cancellation (s : ℝ) (hs : 0 < 1 + s) :
    let α := (Real.sqrt (1 + s))⁻¹
    (α - 1 = -s / ((1 + s) * (1 + α))) ∧
    (α ^ 3 - 1 = -(s * (1 + α + α ^ 2)) / ((1 + s) * (1 + α))) := by
  intro α
  have hrt_pos : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr hs
  have hα_pos : 0 < α := inv_pos.mpr hrt_pos
  have h1s_ne : 1 + s ≠ 0 := hs.ne'
  have h1α_ne : 1 + α ≠ 0 := by linarith
  have hα_sq : α ^ 2 = (1 + s)⁻¹ := by
    change ((Real.sqrt (1 + s))⁻¹) ^ 2 = (1 + s)⁻¹
    rw [inv_pow, Real.sq_sqrt hs.le]
  have h1 : α - 1 = -s / ((1 + s) * (1 + α)) := by
    rw [eq_div_iff (mul_ne_zero h1s_ne h1α_ne)]
    calc
      (α - 1) * ((1 + s) * (1 + α)) = (1 + s) * (α ^ 2 - 1) := by ring
      _ = (1 + s) * ((1 + s)⁻¹ - 1) := by rw [hα_sq]
      _ = (1 + s) * (1 + s)⁻¹ - (1 + s) := by ring
      _ = 1 - (1 + s) := by rw [mul_inv_cancel₀ h1s_ne]
      _ = -s := by ring
  have h3 : α ^ 3 - 1 = -(s * (1 + α + α ^ 2)) / ((1 + s) * (1 + α)) := by
    have hfac : α ^ 3 - 1 = (α - 1) * (1 + α + α ^ 2) := by ring
    rw [hfac, h1]
    ring
  exact ⟨h1, h3⟩

/-- Norm expansion `‖R + ρ‖^2 = ‖R‖^2 * (1 + s)` where `s = (2 * R·ρ + ‖ρ‖^2) / ‖R‖^2`. -/
theorem normSq3_add_factor (R ρ : Fin 3 → ℝ) (hR : 0 < normSq3 R) :
    let s := (2 * dot3 R ρ + normSq3 ρ) / normSq3 R
    normSq3 (fun i => R i + ρ i) = normSq3 R * (1 + s) := by
  intro s
  have hR_ne : normSq3 R ≠ 0 := hR.ne'
  have hexp : normSq3 (fun i => R i + ρ i) = normSq3 R + 2 * dot3 R ρ + normSq3 ρ := by
    simp only [normSq3, dot3, Fin.sum_univ_three]
    ring
  rw [hexp]
  dsimp only [s]
  field_simp [hR_ne]
  ring

/-- Exact 3D finite-size barycentric tidal acceleration identity (Proposition 2.1, Eq. 2.1):
    for any `μ : ℝ`, `R : Fin 3 → ℝ` with `‖R‖^2 > 0`, and three masses at `R + ρ_a` with
    `1 + s_a > 0`, the exact difference `a_body - a_0` equals the cancellation-free sum. -/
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
          ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i) := by
  intro rMag r3 s α i
  have hrMag_pos : 0 < rMag := Real.sqrt_pos.mpr hR
  have hr3_pos : 0 < r3 := pow_pos hrMag_pos 3
  have hr3_ne : r3 ≠ 0 := hr3_pos.ne'
  have hterm : ∀ a : Fin 3,
      (R i + ρ a i) / (Real.sqrt (normSq3 (fun j => R j + ρ a j)) ^ 3) - R i / r3 =
      ((-(s a * (1 + α a + (α a) ^ 2)) / ((1 + s a) * (1 + α a))) * R i +
        ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i) / r3 := by
    intro a
    have hns : normSq3 (fun j => R j + ρ a j) = normSq3 R * (1 + s a) :=
      normSq3_add_factor R (ρ a) hR
    have hsqrt : Real.sqrt (normSq3 (fun j => R j + ρ a j)) = rMag * Real.sqrt (1 + s a) := by
      rw [hns, Real.sqrt_mul hR.le]
    have hrt_pos : 0 < Real.sqrt (1 + s a) := Real.sqrt_pos.mpr (hs a)
    have hrt3_ne : (Real.sqrt (1 + s a)) ^ 3 ≠ 0 := (pow_pos hrt_pos 3).ne'
    have hα3 : (α a) ^ 3 - 1 = -(s a * (1 + α a + (α a) ^ 2)) / ((1 + s a) * (1 + α a)) :=
      (alpha_cube_sub_one_cancellation (s a) (hs a)).2
    have hα3_eq : (α a) ^ 3 = ((Real.sqrt (1 + s a)) ^ 3)⁻¹ := by
      dsimp only [α]
      rw [inv_pow]
    rw [hsqrt, mul_pow, ← hα3, hα3_eq]
    field_simp [hr3_ne, hrt3_ne]
    dsimp only [r3]
    ring
  have hsum :
      (∑ a : Fin 3, (R i + ρ a i) / (Real.sqrt (normSq3 (fun j => R j + ρ a j)) ^ 3))
        - 3 * (R i / r3) =
      (∑ a : Fin 3,
        (-(s a * (1 + α a + (α a) ^ 2)) / ((1 + s a) * (1 + α a)) * R i +
          ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i)) / r3 := by
    have h3 : (3 : ℝ) * (R i / r3) = ∑ _a : Fin 3, (R i / r3) := by simp
    rw [h3, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro a _
    exact hterm a
  calc
    (-(μ / 3) * ∑ a : Fin 3,
        (R i + ρ a i) / (Real.sqrt (normSq3 (fun j => R j + ρ a j)) ^ 3)) - (-μ * R i / r3)
      = -(μ / 3) * ((∑ a : Fin 3,
          (R i + ρ a i) / (Real.sqrt (normSq3 (fun j => R j + ρ a j)) ^ 3)) - 3 * (R i / r3)) := by
          ring
    _ = -(μ / 3) * ((∑ a : Fin 3,
          (-(s a * (1 + α a + (α a) ^ 2)) / ((1 + s a) * (1 + α a)) * R i +
            ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i)) / r3) := by rw [hsum]
    _ = -(μ / (3 * r3)) * ∑ a : Fin 3,
          (-(s a * (1 + α a + (α a) ^ 2)) / ((1 + s a) * (1 + α a)) * R i +
            ((Real.sqrt (1 + s a)) ^ 3)⁻¹ * ρ a i) := by ring

/-- Exact 1D radial dumbbell cancellation-free closed form and MacCullagh quadrupole
    correspondence bound:
    (a) For all `|ε| < 1`, `(1 + ε)⁻² + (1 - ε)⁻² - 2 = 2 ε² (3 - ε²) / (1 - ε²)²`.
    (b) Exact MacCullagh remainder: `Δ(ε) - 6 ε² = 2 ε⁴ (5 - 3 ε²) / (1 - ε²)² ≥ 0`.
    (c) For all `|ε| ≤ 1/2`, `0 ≤ Δ(ε) - 6 ε² ≤ 16 ε⁴` (smooth quadrupole correspondence). -/
theorem radial_dumbbell_cancellation_free_and_correspondence (ε : ℝ) (hε : |ε| < 1) :
    let exact := 2 * ε ^ 2 * (3 - ε ^ 2) / (1 - ε ^ 2) ^ 2
    (((1 + ε) ^ 2)⁻¹ + ((1 - ε) ^ 2)⁻¹ - 2 = exact) ∧
    (exact - 6 * ε ^ 2 = 2 * ε ^ 4 * (5 - 3 * ε ^ 2) / (1 - ε ^ 2) ^ 2) ∧
    (0 ≤ exact - 6 * ε ^ 2) ∧
    (|ε| ≤ 1 / 2 → exact - 6 * ε ^ 2 ≤ 16 * ε ^ 4) := by
  intro exact
  have h1p : 1 + ε ≠ 0 := by linarith [(abs_lt.mp hε).1]
  have h1m : 1 - ε ≠ 0 := by linarith [(abs_lt.mp hε).2]
  have hden : 1 - ε ^ 2 ≠ 0 := by
    have : 1 - ε ^ 2 = (1 - ε) * (1 + ε) := by ring
    rw [this]
    exact mul_ne_zero h1m h1p
  have hε2_lt : ε ^ 2 < 1 := by nlinarith [abs_lt.mp hε]
  have h1 : ((1 + ε) ^ 2)⁻¹ + ((1 - ε) ^ 2)⁻¹ - 2 = exact := by
    dsimp only [exact]
    have hfac : (1 - ε ^ 2) ^ 2 = (1 + ε) ^ 2 * (1 - ε) ^ 2 := by ring
    rw [hfac]
    field_simp [h1p, h1m]
    ring
  have h2 : exact - 6 * ε ^ 2 = 2 * ε ^ 4 * (5 - 3 * ε ^ 2) / (1 - ε ^ 2) ^ 2 := by
    dsimp only [exact]
    field_simp [hden]
    ring
  have h3 : 0 ≤ exact - 6 * ε ^ 2 := by
    rw [h2]
    apply div_nonneg
    · have h4 : 0 ≤ ε ^ 4 := by positivity
      have h5 : 0 ≤ 5 - 3 * ε ^ 2 := by linarith
      exact mul_nonneg (mul_nonneg (by norm_num) h4) h5
    · positivity
  have h4 : |ε| ≤ 1 / 2 → exact - 6 * ε ^ 2 ≤ 16 * ε ^ 4 := by
    intro hhalf
    rw [h2]
    have hε2_le : ε ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hhalf]
    have h1m_ge : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by linarith
    have hden_pos : 0 < (1 - ε ^ 2) ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos]
    have hden_ge : (9 / 16 : ℝ) ≤ (1 - ε ^ 2) ^ 2 := by nlinarith
    have hε4_nn : 0 ≤ ε ^ 4 := by positivity
    have hnum_le : 2 * (5 - 3 * ε ^ 2) ≤ 16 * (1 - ε ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ε]
    have : 2 * ε ^ 4 * (5 - 3 * ε ^ 2) = ε ^ 4 * (2 * (5 - 3 * ε ^ 2)) := by ring
    rw [this]
    calc
      ε ^ 4 * (2 * (5 - 3 * ε ^ 2)) ≤ ε ^ 4 * (16 * (1 - ε ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hnum_le hε4_nn
      _ = 16 * ε ^ 4 * (1 - ε ^ 2) ^ 2 := by ring
  exact ⟨h1, h2, h3, h4⟩

/-- Exact planar mass-quadrupole vs. inertia tensor duality (`NEG-W4`). -/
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
      -∑ a : Fin 3, (m : ℂ) * (ρ a) ^ 2) := by
  intro Qxx Qyy Qxy Ixx Iyy Ixy
  refine ⟨by ring, by ring, by ring, ?_⟩
  apply Complex.ext
  · simp only [Qxx, Qyy, Qxy, Ixx, Iyy, Ixy, Fin.sum_univ_three, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, sq]
    ring
  · simp only [Qxx, Qyy, Qxy, Ixx, Iyy, Ixy, Fin.sum_univ_three, Complex.add_im, Complex.mul_im,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, sq]
    ring

private lemma taylor_second_order_isLittleO_and_tendsto
    (f f' : ℝ → ℝ) (c δ : ℝ) (hδ : 0 < δ)
    (hloc : ∀ t : ℝ, |t| < δ → HasDerivAt f (f' t) t)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (hf''0 : HasDerivAt f' (2 * c) 0) :
    (fun t : ℝ => f t - t ^ 2 * c) =o[nhds 0] (fun t : ℝ => t ^ 2) ∧
    Filter.Tendsto (fun t : ℝ => (f t - t ^ 2 * c) / t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  let g : ℝ → ℝ := fun t => f t - t ^ 2 * c
  let g' : ℝ → ℝ := fun t => f' t - 2 * t * c
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [hf0]; ring
  have hg'0 : g' 0 = 0 := by dsimp only [g']; rw [hf'0]; ring
  have hg_loc : ∀ t : ℝ, |t| < δ → HasDerivAt g (g' t) t := by
    intro t ht
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2 * c) (2 * t * c) t := by
      convert (hasDerivAt_pow 2 t).mul_const c using 1
      ring
    exact (hloc t ht).fun_sub h2
  have hg'_deriv0 : HasDerivAt g' 0 0 := by
    have hlin : HasDerivAt (fun u : ℝ => 2 * u * c) (2 * c) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => (2 * c) * u) ((2 * c) * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
      have hfun : (fun u : ℝ => (2 * c) * u) = (fun u : ℝ => 2 * u * c) := by
        ext u; ring
      rw [hfun] at h1
      simpa [mul_one] using h1
    simpa [sub_self] using hf''0.fun_sub hlin
  have ho : g =o[nhds 0] (fun t : ℝ => t ^ 2) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hg'_o := hg'_deriv0.isLittleO
    have hev' := Asymptotics.isLittleO_iff.mp hg'_o hε
    rw [Metric.eventually_nhds_iff] at hev' ⊢
    obtain ⟨η, hη, hη_bnd⟩ := hev'
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro t ht
    rw [Real.dist_eq, sub_zero] at ht
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htη : |t| < η := lt_of_lt_of_le ht (min_le_right _ _)
    have hg'_bnd : ∀ u : ℝ, |u| < η → |g' u| ≤ ε * |u| := by
      intro u hu
      have hb := hη_bnd (by rw [Real.dist_eq, sub_zero]; exact hu)
      simpa [hg'0, Real.norm_eq_abs] using hb
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · have hcont : ContinuousOn g (Set.Icc t 0) := by
        intro u hu
        have hu_abs : |u| < δ := by
          rw [abs_lt]
          have ht_lt : -δ < t := (abs_lt.mp htδ).1
          exact ⟨lt_of_lt_of_le ht_lt hu.1, lt_of_le_of_lt hu.2 hδ⟩
        exact (hg_loc u hu_abs).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo t 0, HasDerivAt g (g' u) u := by
        intro u hu
        have hu_abs : |u| < δ := by
          rw [abs_lt]
          have ht_lt : -δ < t := (abs_lt.mp htδ).1
          exact ⟨lt_trans ht_lt hu.1, lt_trans hu.2 hδ⟩
        exact hg_loc u hu_abs
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_neg hcont hdiff
      have hgt : g t = g' ξ * t := by
        rw [hg0, zero_sub, zero_sub, neg_div_neg_eq] at hslope
        have ht_ne : t ≠ 0 := ht_neg.ne
        field_simp [ht_ne] at hslope
        linarith
      have hξ_le : |ξ| ≤ |t| := by
        rw [abs_of_neg hξ.2, abs_of_neg ht_neg]; linarith [hξ.1]
      have hξ_eta : |ξ| < η := lt_of_le_of_lt hξ_le htη
      calc
        |g t| = |g' ξ| * |t| := by rw [hgt, abs_mul]
        _ ≤ (ε * |ξ|) * |t| := mul_le_mul_of_nonneg_right (hg'_bnd ξ hξ_eta) (abs_nonneg t)
        _ ≤ (ε * |t|) * |t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hε.le) (abs_nonneg t)
        _ = ε * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · simp [hg0]
    · have hcont : ContinuousOn g (Set.Icc 0 t) := by
        intro u hu
        have hu_abs : |u| < δ := by
          rw [abs_lt]
          have ht_lt : t < δ := (abs_lt.mp htδ).2
          exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr hδ) hu.1, lt_of_le_of_lt hu.2 ht_lt⟩
        exact (hg_loc u hu_abs).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo 0 t, HasDerivAt g (g' u) u := by
        intro u hu
        have hu_abs : |u| < δ := by
          rw [abs_lt]
          have ht_lt : t < δ := (abs_lt.mp htδ).2
          exact ⟨lt_trans (neg_lt_zero.mpr hδ) hu.1, lt_trans hu.2 ht_lt⟩
        exact hg_loc u hu_abs
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hcont hdiff
      have hgt : g t = g' ξ * t := by
        rw [hg0, sub_zero, sub_zero] at hslope
        have ht_ne : t ≠ 0 := ht_pos.ne'
        field_simp [ht_ne] at hslope
        linarith
      have hξ_le : |ξ| ≤ |t| := by
        rw [abs_of_pos hξ.1, abs_of_pos ht_pos]; linarith [hξ.2]
      have hξ_eta : |ξ| < η := lt_of_le_of_lt hξ_le htη
      calc
        |g t| = |g' ξ| * |t| := by rw [hgt, abs_mul]
        _ ≤ (ε * |ξ|) * |t| := mul_le_mul_of_nonneg_right (hg'_bnd ξ hξ_eta) (abs_nonneg t)
        _ ≤ (ε * |t|) * |t| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ_le hε.le) (abs_nonneg t)
        _ = ε * t ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
  refine ⟨ho, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ‖g t‖ ≤ (ε / 2) * ‖t ^ 2‖ :=
    (Asymptotics.isLittleO_iff.mp ho (half_pos hε)).filter_mono nhdsWithin_le_nhds
  exact (hev.and self_mem_nhdsWithin).mono fun t ⟨ht, hne⟩ => by
    have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp hne
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht2_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht2_pos] at ht
    have hdiv : |f t - t ^ 2 * c| / t ^ 2 ≤ ε / 2 := (div_le_iff₀ ht2_pos).mpr ht
    linarith

/-- Exact 3D MacCullagh quadrupole second-order Taylor expansion (Proposition 2.1, Eq. 2.2,
    `NEG-W32` repaired sign, `NEG-E20` local derivative link & Peano remainder):
    for any `μ : ℝ`, `M ≠ 0`, `R ∈ ℝ³ \ {0}`, and any zero-center-of-mass triad
    `ρ : Fin 3 → Fin 3 → ℝ` (`∑_a ρ_a = 0`), the scaled finite-size tidal acceleration
    `da_i(t) = -(μ/3) ∑_a (R_i + t ρ_{a,i}) / ‖R + t ρ_a‖³ - (-μ R_i / ‖R‖³)` satisfies:
      1. Local derivative link: there exists `δ > 0` such that for every `t` with `|t| < δ`,
         `‖R + t ρ_a‖² > 0` for all `a` and `HasDerivAt (da_i) (da'_i t) t`.
      2. Exact Taylor coefficients at `t = 0`: `da_i(0) = 0`, `da'_i(0) = 0`, and
         `HasDerivAt (da'_i) (2 * Δa_quad_i) 0`, where
         `Δa_quad_i = +(3 μ) / (2 M R⁵) * ((tr Q - 5 R̂ᵀ Q R̂) R_i + 2 R (Q R̂)_i)`
         with mass-quadrupole tensor `Q_{jk} = ∑_a (M/3) ρ_{a,j} ρ_{a,k}`.
      3. Literal second-order Taylor expansion:
         `(da_i(t) - t² Δa_quad_i) =o[nhds 0] t²` and
         `Filter.Tendsto ((da_i(t) - t² Δa_quad_i) / t²) (nhdsWithin 0 {0}ᶜ) (nhds 0)`. -/
theorem maccullagh_quadrupole_second_order_expansion
    (μ M : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ)
    (hM : M ≠ 0) (hR : 0 < normSq3 R) (hcom : ∀ i : Fin 3, ∑ a : Fin 3, ρ a i = 0) :
    let rMag := Real.sqrt (normSq3 R)
    let m := M / 3
    let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ a : Fin 3, m * ρ a j * ρ a k
    let trQ : ℝ := ∑ j : Fin 3, Q j j
    let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
    let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
    let mac : Fin 3 → ℝ := fun i =>
      (3 * μ) / (2 * M * rMag ^ 5) *
        ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i)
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
      (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
        (∀ a : Fin 3, 0 < normSq3 (fun j => R j + t * ρ a j)) ∧
        HasDerivAt (da i) (da' i t) t) ∧
      da i 0 = 0 ∧
      HasDerivAt (da i) (da' i 0) 0 ∧
      da' i 0 = 0 ∧
      HasDerivAt (da' i) (2 * mac i) 0 ∧
      (fun t : ℝ => da i t - t ^ 2 * mac i) =o[nhds 0] (fun t : ℝ => t ^ 2) ∧
      Filter.Tendsto (fun t : ℝ => (da i t - t ^ 2 * mac i) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  intro rMag m Q trQ RhatQ_Rhat Q_Rhat mac da da' i
  have hrMag_pos : 0 < rMag := Real.sqrt_pos.mpr hR
  have hrMag_ne : rMag ≠ 0 := hrMag_pos.ne'
  have hrSq : rMag ^ 2 = normSq3 R := Real.sq_sqrt hR.le
  have hns_eq : ∀ (a : Fin 3) (t : ℝ),
      normSq3 (fun j => R j + t * ρ a j) =
        normSq3 R + 2 * dot3 R (ρ a) * t + normSq3 (ρ a) * t ^ 2 := by
    intro a t
    simp only [normSq3, dot3, Fin.sum_univ_three]
    ring
  have hns_deriv_at : ∀ (a : Fin 3) (t : ℝ),
      HasDerivAt (fun u : ℝ => normSq3 (fun j => R j + u * ρ a j))
        (2 * (dot3 R (ρ a) + t * normSq3 (ρ a))) t := by
    intro a t
    have hfun : (fun u : ℝ => normSq3 (fun j => R j + u * ρ a j)) =
        (fun u : ℝ => normSq3 R + 2 * dot3 R (ρ a) * u + normSq3 (ρ a) * u ^ 2) := by
      ext u; exact hns_eq a u
    rw [hfun]
    have h1 : HasDerivAt (fun _ : ℝ => normSq3 R) 0 t := hasDerivAt_const t _
    have h2 : HasDerivAt (fun u : ℝ => 2 * dot3 R (ρ a) * u) (2 * dot3 R (ρ a) * 1) t :=
      (hasDerivAt_id t).const_mul (2 * dot3 R (ρ a))
    have h3 : HasDerivAt (fun u : ℝ => normSq3 (ρ a) * u ^ 2) (normSq3 (ρ a) * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (normSq3 (ρ a))
    convert (h1.fun_add h2).fun_add h3 using 1
    ring
  have hsqrt_deriv_at : ∀ (a : Fin 3) (t : ℝ),
      0 < normSq3 (fun j => R j + t * ρ a j) →
      HasDerivAt (fun u : ℝ => Real.sqrt (normSq3 (fun j => R j + u * ρ a j)))
        ((dot3 R (ρ a) + t * normSq3 (ρ a)) / Real.sqrt (normSq3 (fun j => R j + t * ρ a j))) t := by
    intro a t hpos
    have hsq := (hns_deriv_at a t).sqrt hpos.ne'
    have hrt_ne : Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    convert hsq using 1
    field_simp [hrt_ne]
  have hpow3_deriv_at : ∀ (a : Fin 3) (t : ℝ),
      0 < normSq3 (fun j => R j + t * ρ a j) →
      HasDerivAt (fun u : ℝ => (Real.sqrt (normSq3 (fun j => R j + u * ρ a j))) ^ 3)
        (3 * Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) *
          (dot3 R (ρ a) + t * normSq3 (ρ a))) t := by
    intro a t hpos
    have hp := (hsqrt_deriv_at a t hpos).fun_pow 3
    have hrt_ne : Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    convert hp using 1
    field_simp [hrt_ne]
    ring
  have hda_deriv_at : ∀ (t : ℝ),
      (∀ a : Fin 3, 0 < normSq3 (fun j => R j + t * ρ a j)) →
      HasDerivAt (da i) (da' i t) t := by
    intro t hpos
    have hterm : ∀ a : Fin 3,
        HasDerivAt
          (fun u : ℝ => (R i + u * ρ a i) / (Real.sqrt (normSq3 (fun j => R j + u * ρ a j)) ^ 3))
          (ρ a i / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3) -
            3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)) /
              (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 5)) t := by
      intro a
      have hnum : HasDerivAt (fun u : ℝ => R i + u * ρ a i) (ρ a i) t := by
        have h1 : HasDerivAt (fun _ : ℝ => R i) 0 t := hasDerivAt_const t _
        have h2 : HasDerivAt (fun u : ℝ => u * ρ a i) (1 * ρ a i) t :=
          (hasDerivAt_id t).mul_const (ρ a i)
        convert h1.fun_add h2 using 1
        ring
      have hrt_ne : Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ≠ 0 :=
        (Real.sqrt_pos.mpr (hpos a)).ne'
      have hden_ne : (Real.sqrt (normSq3 (fun j => R j + t * ρ a j))) ^ 3 ≠ 0 :=
        pow_ne_zero 3 hrt_ne
      have hq := hnum.fun_div (hpow3_deriv_at a t (hpos a)) hden_ne
      convert hq using 1
      field_simp [hrt_ne]
    have hsum_d : HasDerivAt
        (fun u : ℝ => ∑ a : Fin 3,
          (R i + u * ρ a i) / (Real.sqrt (normSq3 (fun j => R j + u * ρ a j)) ^ 3))
        (∑ a : Fin 3,
          (ρ a i / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3) -
            3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)) /
              (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 5))) t := by
      simpa only [Fin.sum_univ_three] using ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)
    have hfull := (hsum_d.const_mul (-(μ / 3))).fun_sub (hasDerivAt_const t (-μ * R i / rMag ^ 3))
    convert hfull using 1
    dsimp only [da']
    ring
  -- Explicit positive radius δ where ‖R + t ρ_a‖² ≥ ‖R‖² / 2 > 0 for all a ∈ Fin 3:
  let B : ℝ := 1 + |dot3 R (ρ 0)| + |dot3 R (ρ 1)| + |dot3 R (ρ 2)|
  have hB_pos : 0 < B := by
    dsimp only [B]
    linarith [abs_nonneg (dot3 R (ρ 0)), abs_nonneg (dot3 R (ρ 1)), abs_nonneg (dot3 R (ρ 2))]
  let δ : ℝ := normSq3 R / (4 * B)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hloc_all : ∀ t : ℝ, |t| < δ →
      (∀ a : Fin 3, 0 < normSq3 (fun j => R j + t * ρ a j)) ∧
      HasDerivAt (da i) (da' i t) t := by
    intro t ht
    have hpos : ∀ a : Fin 3, 0 < normSq3 (fun j => R j + t * ρ a j) := by
      intro a
      rw [hns_eq a t]
      have hrho_nn : 0 ≤ normSq3 (ρ a) := by
        simp only [normSq3, Fin.sum_univ_three]; positivity
      have hdot_le : |dot3 R (ρ a)| ≤ B := by
        match a with
        | 0 => dsimp only [B]; linarith [abs_nonneg (dot3 R (ρ 0)), abs_nonneg (dot3 R (ρ 1)), abs_nonneg (dot3 R (ρ 2))]
        | 1 => dsimp only [B]; linarith [abs_nonneg (dot3 R (ρ 0)), abs_nonneg (dot3 R (ρ 1)), abs_nonneg (dot3 R (ρ 2))]
        | 2 => dsimp only [B]; linarith [abs_nonneg (dot3 R (ρ 0)), abs_nonneg (dot3 R (ρ 1)), abs_nonneg (dot3 R (ρ 2))]
      have hprod_le : |dot3 R (ρ a) * t| ≤ normSq3 R / 4 := by
        rw [abs_mul]
        calc
          |dot3 R (ρ a)| * |t| ≤ B * δ := by
            have h1 : |dot3 R (ρ a)| * |t| ≤ B * |t| :=
              mul_le_mul_of_nonneg_right hdot_le (abs_nonneg t)
            have h2 : B * |t| ≤ B * δ :=
              mul_le_mul_of_nonneg_left ht.le hB_pos.le
            linarith
          _ = normSq3 R / 4 := by dsimp only [δ]; field_simp [hB_pos.ne']
      have hneg : -(normSq3 R / 4) ≤ dot3 R (ρ a) * t := (abs_le.mp hprod_le).1
      nlinarith [sq_nonneg t]
    exact ⟨hpos, hda_deriv_at t hpos⟩
  have hsqrt0 : ∀ a : Fin 3, Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j)) = rMag := by
    intro a
    simp [normSq3, rMag]
  have hpow3_deriv : ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => (Real.sqrt (normSq3 (fun j => R j + t * ρ a j))) ^ 3)
        (3 * rMag * dot3 R (ρ a)) 0 := by
    intro a
    have h0 : 0 < normSq3 (fun j => R j + (0 : ℝ) * ρ a j) := by simpa [normSq3] using hR
    convert hpow3_deriv_at a 0 h0 using 1
    rw [hsqrt0 a]
    ring
  have hpow5_deriv : ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => (Real.sqrt (normSq3 (fun j => R j + t * ρ a j))) ^ 5)
        (5 * rMag ^ 3 * dot3 R (ρ a)) 0 := by
    intro a
    have h0 : 0 < normSq3 (fun j => R j + (0 : ℝ) * ρ a j) := by simpa [normSq3] using hR
    have hp := (hsqrt_deriv_at a 0 h0).fun_pow 5
    convert hp using 1
    rw [hsqrt0 a]
    field_simp [hrMag_ne]
    ring
  have hda0 : da i 0 = 0 := by
    dsimp only [da]
    have hsum3 : (∑ a : Fin 3, (R i + (0 : ℝ) * ρ a i) /
        (Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j)) ^ 3)) = 3 * (R i / rMag ^ 3) := by
      have h1 : ∀ a : Fin 3, (R i + (0 : ℝ) * ρ a i) /
          (Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j)) ^ 3) = R i / rMag ^ 3 := by
        intro a; rw [hsqrt0 a]; simp
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hsum3]
    ring
  have hda_deriv : HasDerivAt (da i) (da' i 0) 0 :=
    (hloc_all 0 (by simpa using hδ_pos)).2
  have hda'_zero : da' i 0 = 0 := by
    dsimp only [da']
    have hdot_sum : ∑ a : Fin 3, dot3 R (ρ a) = 0 := by
      simp only [dot3, Fin.sum_univ_three]
      have h0 := hcom 0; have h1 := hcom 1; have h2 := hcom 2
      simp only [Fin.sum_univ_three] at h0 h1 h2
      linear_combination R 0 * h0 + R 1 * h1 + R 2 * h2
    have hsum_zero :
        ∑ a : Fin 3, (ρ a i / rMag ^ 3 - 3 * R i * dot3 R (ρ a) / rMag ^ 5) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, hcom i, zero_div, zero_sub]
      have hfac : ∑ a : Fin 3, 3 * R i * dot3 R (ρ a) / rMag ^ 5 =
          (3 * R i / rMag ^ 5) * ∑ a : Fin 3, dot3 R (ρ a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro a _; ring
      rw [hfac, hdot_sum, mul_zero, neg_zero]
    have hrew : (∑ a : Fin 3,
        (ρ a i / Real.sqrt (normSq3 fun j => R j + (0 : ℝ) * ρ a j) ^ 3 -
          3 * (R i + (0 : ℝ) * ρ a i) * (dot3 R (ρ a) + (0 : ℝ) * normSq3 (ρ a)) /
            Real.sqrt (normSq3 fun j => R j + (0 : ℝ) * ρ a j) ^ 5)) =
        ∑ a : Fin 3, (ρ a i / rMag ^ 3 - 3 * R i * dot3 R (ρ a) / rMag ^ 5) := by
      refine Finset.sum_congr rfl ?_
      intro a _
      rw [hsqrt0 a]
      simp
    rw [hrew, hsum_zero, mul_zero]
  have hda''_deriv : HasDerivAt (da' i) (2 * mac i) 0 := by
    have hterm2 : ∀ a : Fin 3,
        HasDerivAt
          (fun t : ℝ =>
            ρ a i / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3) -
              3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)) /
                (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 5))
          (-6 * ρ a i * dot3 R (ρ a) / rMag ^ 5 - 3 * R i * normSq3 (ρ a) / rMag ^ 5 +
            15 * R i * (dot3 R (ρ a)) ^ 2 / rMag ^ 7) 0 := by
      intro a
      have hden3_ne : (Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j))) ^ 3 ≠ 0 := by
        rw [hsqrt0 a]; exact pow_ne_zero 3 hrMag_ne
      have hden5_ne : (Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j))) ^ 5 ≠ 0 := by
        rw [hsqrt0 a]; exact pow_ne_zero 5 hrMag_ne
      have ht1 : HasDerivAt
          (fun t : ℝ => ρ a i / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3))
          (-3 * ρ a i * dot3 R (ρ a) / rMag ^ 5) 0 := by
        have hq := (hasDerivAt_const (0 : ℝ) (ρ a i)).fun_div (hpow3_deriv a) hden3_ne
        convert hq using 1
        rw [hsqrt0 a]
        field_simp [hrMag_ne]
        ring
      have hA : HasDerivAt (fun t : ℝ => R i + t * ρ a i) (ρ a i) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ => R i) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) (R i)
        have h2 : HasDerivAt (fun t : ℝ => t * ρ a i) (1 * ρ a i) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).mul_const (ρ a i)
        convert h1.fun_add h2 using 1; ring
      have hB : HasDerivAt (fun t : ℝ => dot3 R (ρ a) + t * normSq3 (ρ a)) (normSq3 (ρ a)) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ => dot3 R (ρ a)) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) (dot3 R (ρ a))
        have h2 : HasDerivAt (fun t : ℝ => t * normSq3 (ρ a)) (1 * normSq3 (ρ a)) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).mul_const (normSq3 (ρ a))
        convert h1.fun_add h2 using 1; ring
      have hnum2 : HasDerivAt
          (fun t : ℝ => 3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)))
          (3 * (ρ a i * dot3 R (ρ a) + R i * normSq3 (ρ a))) 0 := by
        have hm := (hA.const_mul (3 : ℝ)).fun_mul hB
        convert hm using 1
        ring
      have ht2 : HasDerivAt
          (fun t : ℝ => 3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)) /
            (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 5))
          (3 * ρ a i * dot3 R (ρ a) / rMag ^ 5 + 3 * R i * normSq3 (ρ a) / rMag ^ 5 -
            15 * R i * (dot3 R (ρ a)) ^ 2 / rMag ^ 7) 0 := by
        have hq := hnum2.fun_div (hpow5_deriv a) hden5_ne
        convert hq using 1
        rw [hsqrt0 a]
        field_simp [hrMag_ne]
        ring
      convert ht1.fun_sub ht2 using 1
      ring
    have hsum2 : HasDerivAt
        (fun t : ℝ => ∑ a : Fin 3,
          (ρ a i / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3) -
            3 * (R i + t * ρ a i) * (dot3 R (ρ a) + t * normSq3 (ρ a)) /
              (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 5)))
        (∑ a : Fin 3, (-6 * ρ a i * dot3 R (ρ a) / rMag ^ 5 - 3 * R i * normSq3 (ρ a) / rMag ^ 5 +
          15 * R i * (dot3 R (ρ a)) ^ 2 / rMag ^ 7)) 0 := by
      simpa only [Fin.sum_univ_three] using ((hterm2 0).fun_add (hterm2 1)).fun_add (hterm2 2)
    have hfull := hsum2.const_mul (-(μ / 3))
    convert hfull using 1
    have htrQ : trQ = m * ∑ a : Fin 3, normSq3 (ρ a) := by
      simp only [trQ, Q, normSq3, Fin.sum_univ_three]; ring
    have hRQ : ∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k = m * ∑ a : Fin 3, (dot3 R (ρ a)) ^ 2 := by
      simp only [Q, dot3, Fin.sum_univ_three]; ring
    have hQR : ∑ k : Fin 3, Q i k * R k = m * ∑ a : Fin 3, ρ a i * dot3 R (ρ a) := by
      simp only [Q, dot3, Fin.sum_univ_three]; ring
    dsimp only [mac, RhatQ_Rhat, Q_Rhat]
    rw [htrQ, hRQ, hQR, ← hrSq]
    dsimp only [m]
    simp only [Fin.sum_univ_three]
    field_simp [hM, hrMag_ne]
    ring
  have htaylor := taylor_second_order_isLittleO_and_tendsto (da i) (da' i) (mac i) δ hδ_pos
    (fun t ht => (hloc_all t ht).2) hda0 hda'_zero hda''_deriv
  exact ⟨⟨δ, hδ_pos, hloc_all⟩, hda0, hda_deriv, hda'_zero, hda''_deriv, htaylor.1, htaylor.2⟩

end MorpheusHS1.TidalCancellation

end
