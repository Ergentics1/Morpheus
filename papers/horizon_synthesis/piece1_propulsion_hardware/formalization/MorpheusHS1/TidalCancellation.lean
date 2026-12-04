module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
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

/-- Exact 3D MacCullagh quadrupole second-order Taylor expansion (Proposition 2.1, Eq. 2.2,
    `NEG-W32` repaired sign): for any `μ : ℝ`, `M ≠ 0`, `R ∈ ℝ³ \ {0}`, and any zero-center-of-mass
    triad `ρ : Fin 3 → Fin 3 → ℝ` (`∑_a ρ_a = 0`), the scaled finite-size tidal acceleration
    `da_i(t) = -(μ/3) ∑_a (R_i + t ρ_{a,i}) / ‖R + t ρ_a‖³ - (-μ R_i / ‖R‖³)` satisfies at `t = 0`:
      1. `da_i(0) = 0` (zeroth order cancels identically),
      2. `HasDerivAt (da_i) (da'_i 0) 0` and `da'_i(0) = 0` (dipole order vanishes by COM = 0),
      3. `HasDerivAt (da'_i) (2 * Δa_quad_i) 0`, where
         `Δa_quad_i = +(3 μ) / (2 M R⁵) * ((tr Q - 5 R̂ᵀ Q R̂) R_i + 2 R (Q R̂)_i)`
         with mass-quadrupole tensor `Q_{jk} = ∑_a (M/3) ρ_{a,j} ρ_{a,k}`. -/
theorem maccullagh_quadrupole_second_order_expansion
    (μ M : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ)
    (hM : M ≠ 0) (hR : 0 < normSq3 R) (hcom : ∀ i : Fin 3, ∑ a : Fin 3, ρ a i = 0) :
    let rMag := Real.sqrt (normSq3 R)
    let m := M / 3
    let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ a : Fin 3, m * ρ a j * ρ a k
    let trQ : ℝ := ∑ j : Fin 3, Q j j
    let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
    let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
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
      da i 0 = 0 ∧
      HasDerivAt (da i) (da' i 0) 0 ∧
      da' i 0 = 0 ∧
      HasDerivAt (da' i)
        (2 * ((3 * μ) / (2 * M * rMag ^ 5) *
          ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i))) 0 := by
  intro rMag m Q trQ RhatQ_Rhat Q_Rhat da da' i
  have hrMag_pos : 0 < rMag := Real.sqrt_pos.mpr hR
  have hrMag_ne : rMag ≠ 0 := hrMag_pos.ne'
  have hrSq : rMag ^ 2 = normSq3 R := Real.sq_sqrt hR.le
  have hR_ne : normSq3 R ≠ 0 := hR.ne'
  have hns_eq : ∀ (a : Fin 3) (t : ℝ),
      normSq3 (fun j => R j + t * ρ a j) =
        normSq3 R + 2 * dot3 R (ρ a) * t + normSq3 (ρ a) * t ^ 2 := by
    intro a t
    simp only [normSq3, dot3, Fin.sum_univ_three]
    ring
  have hns_deriv : ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => normSq3 (fun j => R j + t * ρ a j)) (2 * dot3 R (ρ a)) 0 := by
    intro a
    have hfun : (fun t : ℝ => normSq3 (fun j => R j + t * ρ a j)) =
        (fun t : ℝ => normSq3 R + 2 * dot3 R (ρ a) * t + normSq3 (ρ a) * t ^ 2) := by
      ext t; exact hns_eq a t
    rw [hfun]
    have h1 : HasDerivAt (fun _ : ℝ => normSq3 R) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) _
    have h2 : HasDerivAt (fun t : ℝ => 2 * dot3 R (ρ a) * t) (2 * dot3 R (ρ a) * 1) (0 : ℝ) :=
      (hasDerivAt_id (0 : ℝ)).const_mul (2 * dot3 R (ρ a))
    have h3 : HasDerivAt (fun t : ℝ => normSq3 (ρ a) * t ^ 2) (normSq3 (ρ a) * (2 * (0 : ℝ))) (0 : ℝ) := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (normSq3 (ρ a))
    convert (h1.fun_add h2).fun_add h3 using 1
    ring
  have hsqrt_deriv : ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => Real.sqrt (normSq3 (fun j => R j + t * ρ a j)))
        (dot3 R (ρ a) / rMag) 0 := by
    intro a
    have h0 : normSq3 (fun j => R j + (0 : ℝ) * ρ a j) = normSq3 R := by
      simp [normSq3]
    have hne : normSq3 (fun j => R j + (0 : ℝ) * ρ a j) ≠ 0 := by rw [h0]; exact hR_ne
    have hsq := (hns_deriv a).sqrt hne
    convert hsq using 1
    rw [h0]
    dsimp only [rMag]
    field_simp [hrMag_ne]
  have hsqrt0 : ∀ a : Fin 3, Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j)) = rMag := by
    intro a
    simp [normSq3, rMag]
  have hpow3_deriv : ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => (Real.sqrt (normSq3 (fun j => R j + t * ρ a j))) ^ 3)
        (3 * rMag * dot3 R (ρ a)) 0 := by
    intro a
    have hp := (hsqrt_deriv a).fun_pow 3
    convert hp using 1
    rw [hsqrt0 a]
    field_simp [hrMag_ne]
    ring
  have hpow5_deriv : ∀ a : Fin 3,
      HasDerivAt (fun t : ℝ => (Real.sqrt (normSq3 (fun j => R j + t * ρ a j))) ^ 5)
        (5 * rMag ^ 3 * dot3 R (ρ a)) 0 := by
    intro a
    have hp := (hsqrt_deriv a).fun_pow 5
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
  have hda_deriv : HasDerivAt (da i) (da' i 0) 0 := by
    have hterm : ∀ a : Fin 3,
        HasDerivAt
          (fun t : ℝ => (R i + t * ρ a i) / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3))
          (ρ a i / rMag ^ 3 - 3 * R i * dot3 R (ρ a) / rMag ^ 5) 0 := by
      intro a
      have hnum : HasDerivAt (fun t : ℝ => R i + t * ρ a i) (ρ a i) 0 := by
        have h1 : HasDerivAt (fun _ : ℝ => R i) 0 (0 : ℝ) := hasDerivAt_const (0 : ℝ) _
        have h2 : HasDerivAt (fun t : ℝ => t * ρ a i) (1 * ρ a i) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).mul_const (ρ a i)
        convert h1.fun_add h2 using 1
        ring
      have hden_ne : (Real.sqrt (normSq3 (fun j => R j + (0 : ℝ) * ρ a j))) ^ 3 ≠ 0 := by
        rw [hsqrt0 a]; exact pow_ne_zero 3 hrMag_ne
      have hq := hnum.fun_div (hpow3_deriv a) hden_ne
      convert hq using 1
      rw [hsqrt0 a]
      field_simp [hrMag_ne]
      ring
    have hsum_d : HasDerivAt
        (fun t : ℝ => ∑ a : Fin 3,
          (R i + t * ρ a i) / (Real.sqrt (normSq3 (fun j => R j + t * ρ a j)) ^ 3))
        (∑ a : Fin 3, (ρ a i / rMag ^ 3 - 3 * R i * dot3 R (ρ a) / rMag ^ 5)) 0 := by
      simpa only [Fin.sum_univ_three] using ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)
    have hfull := (hsum_d.const_mul (-(μ / 3))).fun_sub (hasDerivAt_const (0 : ℝ) (-μ * R i / rMag ^ 3))
    convert hfull using 1
    dsimp only [da']
    rw [sub_zero]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [hsqrt0 a]
    simp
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
  have hda''_deriv : HasDerivAt (da' i)
      (2 * ((3 * μ) / (2 * M * rMag ^ 5) *
        ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i))) 0 := by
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
    -- Algebraically identify the tensor contraction with the summed derivative:
    have htrQ : trQ = m * ∑ a : Fin 3, normSq3 (ρ a) := by
      simp only [trQ, Q, normSq3, Fin.sum_univ_three]; ring
    have hRQ : ∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k = m * ∑ a : Fin 3, (dot3 R (ρ a)) ^ 2 := by
      simp only [Q, dot3, Fin.sum_univ_three]; ring
    have hQR : ∑ k : Fin 3, Q i k * R k = m * ∑ a : Fin 3, ρ a i * dot3 R (ρ a) := by
      simp only [Q, dot3, Fin.sum_univ_three]; ring
    dsimp only [RhatQ_Rhat, Q_Rhat]
    rw [htrQ, hRQ, hQR, ← hrSq]
    dsimp only [m]
    simp only [Fin.sum_univ_three]
    field_simp [hM, hrMag_ne]
    ring
  exact ⟨hda0, hda_deriv, hda'_zero, hda''_deriv⟩

end MorpheusHS1.TidalCancellation

end
