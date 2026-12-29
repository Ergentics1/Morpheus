-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.SwitchingIBP
public import MorpheusSGI21.API.LoopHierarchy

/-!
# Ward Power-Counting Scale & Unconditional Young `L^{2p}` Recursive Moment Closure (`M-R4`)

First-principles Mathlib4 `v4.36.0` analytic closure library (`MorpheusSGI21.API.HighMomentLoop`)
discharging Milestone `M-R4` of Paper `#21` Open Problem 3 (`OF-1`):

1. **Deterministic Ward Fluctuation Scale `Ψ(N, η, y) = √(y / (N η)) + 1 / (N η)`:**
   - `ward_avg_offdiag_l2_and_l1`: exact averaged `L^2` tracial Ward identity and Cauchy–Schwarz
     `L^1` off-diagonal resolvent bound `N⁻² ∑_{i,j} ‖G_{ij}‖ ≤ √(Im m_N / (N η)) ≤ Ψ`.
   - `ward_bilinear_row_bound`: `‖(G *ᵥ v)_i‖ ≤ √(∑_j ‖v_j‖^2) * √(Im G_{ii} / η)`.
   - `ward_edge_critical_scaling_trichotomy`: exact algebraic scaling of `Ψ(N, η, √η) / √η` at
     `η = N^(-2/3 + ε)`:
     * supercritical `ε > 0` (`η ≫ N^{-2/3}`): `Ψ / √η = N^(-3ε/4) + N^(-3ε/2) → 0`;
     * critical `ε = 0` (`η = N^{-2/3}`): `Ψ / √η = 2` (exact Tracy–Widom breakdown scale);
     * subcritical `ε < 0` (`η ≪ N^{-2/3}`): `Ψ / √η = N^(3|ε|/4) + N^(3|ε|/2) > 2`.
2. **Unconditional Young / Self-Bounding `L^m` Recursive Master Closure:**
   - `mul_pow_le_pow_add_pow`: elementary pointwise bound `x^(m-r) * Λ^r ≤ x^m + Λ^m` for `0 ≤ x, Λ`
     and `1 ≤ r ≤ m`.
   - `young_recursive_moment_closure_finset`: for ANY nonempty finite probability space `Ω`,
     if `𝔼[X^m] ≤ ∑_{r=1}^m C_r Ψ^r 𝔼[X^{m-r}]` and `∑_{r=1}^m C_r Ψ^r Λ^{-r} ≤ 1/2`, then
     unconditionally `𝔼[X^m] ≤ Λ^m`.
   - `subgaussian_recursive_moment_closure_finset`: sharp geometric-coefficient specialization:
     if `C_r ≤ B^r` (`1 ≤ r ≤ m`, matching Huang–Yau `B = C_0 p`), then unconditionally
     `𝔼[X^m] ≤ (3 B Ψ)^m`.
   - `subgaussian_recursive_moment_closure_regular_lintegral`: direct `ENNReal` Lebesgue-integral
     bound on `(RegularGraph n d, uniformRegularMeasure n d)` plugging straight into
     `LoopHierarchy.probabilistic_edge_rigidity_of_loop_hierarchy`.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix MeasureTheory Filter
open scoped ENNReal Topology

section WardPowerCounting

/-- Deterministic Ward fluctuation scale `Ψ(N, η, y) = √(y / (N η)) + 1 / (N η)`. -/
public noncomputable def wardScaleReal (N η y : ℝ) : ℝ :=
  Real.sqrt (y / (N * η)) + 1 / (N * η)

/-- Natural-number specialization `Ψ(n, η, y)` of the Ward fluctuation scale. -/
public noncomputable def wardFluctuationScale (n : ℕ) (η y : ℝ) : ℝ :=
  wardScaleReal (n : ℝ) η y

public lemma wardScaleReal_nonneg {N η y : ℝ} (hN : 0 ≤ N) (hη : 0 ≤ η) :
    0 ≤ wardScaleReal N η y := by
  unfold wardScaleReal
  exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg zero_le_one (mul_nonneg hN hη))

/-- **Averaged Off-Diagonal Ward `L^2` Identity & `L^1` Bound:**
    For ANY nonempty finite index type `n`, ANY Hermitian `H : Matrix n n ℂ`, and ANY `z` with
    `0 < z.im`:
    (1) `|n|⁻² ∑_{i,j} ‖G(H, z)_{ij}‖^2 = (m_n(H, z)).im / (|n| * z.im)`;
    (2) `|n|⁻² ∑_{i,j} ‖G(H, z)_{ij}‖ ≤ √((m_n(H, z)).im / (|n| * z.im)) ≤ Ψ(|n|, z.im, Im m_n)`. -/
public theorem ward_avg_offdiag_l2_and_l1 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    ((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 =
        (normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im)
      ∧ ((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ≤
          Real.sqrt ((normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im))
      ∧ Real.sqrt ((normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im)) ≤
          wardFluctuationScale (Fintype.card n) z.im (normalizedStieltjes hH z).im := by
  have hNpos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htr := hermitianResolvent_ward_trace hH hz.ne'
  have hl2 :
      ((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 =
        (normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im) := by
    have hmul :
        (Fintype.card n : ℝ)⁻¹ *
            ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2) =
          (Fintype.card n : ℝ)⁻¹ * ((normalizedStieltjes hH z).im / z.im) := by
      rw [htr]
    calc
      ((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2
          = (Fintype.card n : ℝ)⁻¹ *
              ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2) := by
            field_simp [hNpos.ne']
      _ = (Fintype.card n : ℝ)⁻¹ * ((normalizedStieltjes hH z).im / z.im) := hmul
      _ = (normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im) := by
            field_simp [hNpos.ne', hz.ne']
  have hnn_ratio : 0 ≤ (normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im) := by
    rw [← hl2]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hl1 :
      ((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ≤
        Real.sqrt ((normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun _ => (1 : ℝ)) (fun p => ‖hermitianResolvent hH z p.1 p.2‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs
    have hsum1 : ∑ p : n × n, ‖hermitianResolvent hH z p.1 p.2‖ =
        ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ := Fintype.sum_prod_type _
    have hsum2 : ∑ p : n × n, ‖hermitianResolvent hH z p.1 p.2‖ ^ 2 =
        ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 := Fintype.sum_prod_type _
    rw [hsum1, hsum2] at hcs
    have hsq_le :
        (((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖) ^ 2 ≤
          (normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im) := by
      rw [← hl2, mul_pow]
      have hdiv := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (pow_nonneg hNpos.le 4))
      have hL : (((Fintype.card n : ℝ) ^ 2)⁻¹) ^ 2 = ((Fintype.card n : ℝ) ^ 4)⁻¹ := by
        field_simp [hNpos.ne']
      have hR : ((Fintype.card n : ℝ) ^ 4)⁻¹ *
          ((Fintype.card n : ℝ) * (Fintype.card n : ℝ) *
            ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2) =
          ((Fintype.card n : ℝ) ^ 2)⁻¹ *
            ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 := by
        field_simp [hNpos.ne']
      rw [hL, ← hR]
      exact hdiv
    have hnn_lhs : 0 ≤ ((Fintype.card n : ℝ) ^ 2)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hsq_rhs : (Real.sqrt ((normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im))) ^ 2 =
        (normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im) :=
      Real.sq_sqrt hnn_ratio
    nlinarith [Real.sqrt_nonneg ((normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im))]
  have hle_psi :
      Real.sqrt ((normalizedStieltjes hH z).im / ((Fintype.card n : ℝ) * z.im)) ≤
        wardFluctuationScale (Fintype.card n) z.im (normalizedStieltjes hH z).im := by
    unfold wardFluctuationScale wardScaleReal
    have hpos_term : 0 ≤ 1 / ((Fintype.card n : ℝ) * z.im) := by positivity
    linarith
  exact ⟨hl2, hl1, hle_psi⟩

/-- **Ward Bilinear Row Bound:** For ANY Hermitian `H`, ANY vector `v : n → ℂ`, `0 < z.im`,
    and ANY row `i : n`, `‖(G(H, z) *ᵥ v) i‖ ≤ √(∑ j, ‖v j‖^2) * √((G(H, z) i i).im / z.im)`. -/
public theorem ward_bilinear_row_bound {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) (v : n → ℂ) (i : n) :
    ‖(hermitianResolvent hH z *ᵥ v) i‖ ≤
      Real.sqrt (∑ j : n, ‖v j‖ ^ 2) * Real.sqrt ((hermitianResolvent hH z i i).im / z.im) := by
  have hward := hermitianResolvent_ward_row hH hz.ne' i
  have hnn_im : 0 ≤ (hermitianResolvent hH z i i).im / z.im := by
    rw [← hward]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_v : 0 ≤ ∑ j : n, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htri : ‖(hermitianResolvent hH z *ᵥ v) i‖ ≤
      ∑ j : n, ‖hermitianResolvent hH z i j‖ * ‖v j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun j _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
    (fun j => ‖hermitianResolvent hH z i j‖) (fun j => ‖v j‖)
  rw [hward] at hcs
  have hsq_rhs :
      (Real.sqrt (∑ j : n, ‖v j‖ ^ 2) * Real.sqrt ((hermitianResolvent hH z i i).im / z.im)) ^ 2 =
        ((hermitianResolvent hH z i i).im / z.im) * ∑ j : n, ‖v j‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hnn_v, Real.sq_sqrt hnn_im, mul_comm]
  have hsum_nn : 0 ≤ ∑ j : n, ‖hermitianResolvent hH z i j‖ * ‖v j‖ :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (∑ j : n, ‖v j‖ ^ 2)
      * Real.sqrt ((hermitianResolvent hH z i i).im / z.im) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hle : ∑ j : n, ‖hermitianResolvent hH z i j‖ * ‖v j‖ ≤
      Real.sqrt (∑ j : n, ‖v j‖ ^ 2) * Real.sqrt ((hermitianResolvent hH z i i).im / z.im) := by
    nlinarith
  exact htri.trans hle

/-- **Exact Sharp Edge-Window Scaling Trichotomy (`η = N^(-2/3 + ε)`):**
    At the spectral edge where `Im m_sc(E_+ + iη) = √η` and `η = N^(-2/3 + ε)` (`N > 0`):
    (1) Exact identity `Ψ(N, η, √η) / √η = N^(-(3/4) * ε) + N^(-(3/2) * ε)`;
    (2) Critical threshold `ε = 0` (`η = N^(-2/3)`): `Ψ / √η = 2`;
    (3) Supercritical edge regime `ε > 0`: `Ψ(N, N^(-2/3+ε), √η) / √η → 0` as `N → ∞`. -/
public theorem ward_edge_critical_scaling_trichotomy :
    (∀ (N : ℝ), 0 < N → ∀ (ε : ℝ),
      let η : ℝ := N ^ (-(2 / 3 : ℝ) + ε)
      wardScaleReal N η (Real.sqrt η) / Real.sqrt η =
        N ^ (-(3 / 4 : ℝ) * ε) + N ^ (-(3 / 2 : ℝ) * ε))
    ∧ (∀ (N : ℝ), 0 < N →
      let η : ℝ := N ^ (-(2 / 3 : ℝ))
      wardScaleReal N η (Real.sqrt η) / Real.sqrt η = 2)
    ∧ (∀ (ε : ℝ), 0 < ε →
      Tendsto (fun N : ℕ =>
        let η : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ) + ε)
        wardScaleReal (N : ℝ) η (Real.sqrt η) / Real.sqrt η) atTop (nhds 0)) := by
  have hmain : ∀ (N : ℝ), 0 < N → ∀ (ε : ℝ),
      let η : ℝ := N ^ (-(2 / 3 : ℝ) + ε)
      wardScaleReal N η (Real.sqrt η) / Real.sqrt η =
        N ^ (-(3 / 4 : ℝ) * ε) + N ^ (-(3 / 2 : ℝ) * ε) := by
    intro N hN ε η
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hN _
    have hs_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
    have hs_eq : Real.sqrt η = N ^ (-(1 / 3 : ℝ) + ε / 2) := by
      rw [Real.sqrt_eq_rpow]
      simp only [η]
      rw [← Real.rpow_mul hN.le]
      congr 1; ring
    have hNηs : N * η * Real.sqrt η = N ^ ((3 / 2 : ℝ) * ε) := by
      rw [hs_eq]
      simp only [η]
      calc
        N * N ^ (-(2 / 3 : ℝ) + ε) * N ^ (-(1 / 3 : ℝ) + ε / 2)
            = N ^ (1 : ℝ) * N ^ (-(2 / 3 : ℝ) + ε) * N ^ (-(1 / 3 : ℝ) + ε / 2) := by
              rw [Real.rpow_one]
        _ = N ^ (1 + (-(2 / 3 : ℝ) + ε) + (-(1 / 3 : ℝ) + ε / 2)) := by
              rw [← Real.rpow_add hN, ← Real.rpow_add hN]
        _ = N ^ ((3 / 2 : ℝ) * ε) := by congr 1; ring
    have hterm1 : Real.sqrt (Real.sqrt η / (N * η)) / Real.sqrt η = N ^ (-(3 / 4 : ℝ) * ε) := by
      have hsq_id : Real.sqrt η / (N * η) / η = (N * η * Real.sqrt η)⁻¹ := by
        have hsq : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη_pos.le
        field_simp [hN.ne', hη_pos.ne', hs_pos.ne']
        nlinarith [hsq]
      rw [← Real.sqrt_div (div_nonneg hs_pos.le (mul_pos hN hη_pos).le), hsq_id, hNηs,
        ← Real.rpow_neg hN.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
      congr 1; ring
    have hterm2 : (1 / (N * η)) / Real.sqrt η = N ^ (-(3 / 2 : ℝ) * ε) := by
      have hdiv : (1 / (N * η)) / Real.sqrt η = (N * η * Real.sqrt η)⁻¹ := by
        field_simp [hN.ne', hη_pos.ne', hs_pos.ne']
      rw [hdiv, hNηs, ← Real.rpow_neg hN.le]
      congr 1; ring
    unfold wardScaleReal
    rw [add_div, hterm1, hterm2]
  refine ⟨hmain, ?_, ?_⟩
  · intro N hN
    have h0 := hmain N hN 0
    norm_num at h0 ⊢
    exact h0
  · intro ε hε
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((3 / 4 : ℝ) * ε))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * ε)).comp
          tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) ^ ((3 / 2 : ℝ) * ε))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * ε)).comp
          tendsto_natCast_atTop_atTop)
    have hsum : Tendsto (fun N : ℕ =>
        ((N : ℝ) ^ ((3 / 4 : ℝ) * ε))⁻¹ + ((N : ℝ) ^ ((3 / 2 : ℝ) * ε))⁻¹) atTop (nhds 0) := by
      simpa using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have heq := hmain (N : ℝ) hN_pos ε
    rw [heq]
    have hn1 : -(3 / 4 : ℝ) * ε = -((3 / 4 : ℝ) * ε) := by ring
    have hn2 : -(3 / 2 : ℝ) * ε = -((3 / 2 : ℝ) * ε) := by ring
    rw [hn1, hn2, Real.rpow_neg hN_pos.le, Real.rpow_neg hN_pos.le]

end WardPowerCounting

section YoungRecursiveClosure

/-- **Elementary Pointwise Young Splitting Bound (`x^(m-r) * Λ^r ≤ x^m + Λ^m`):**
    Holds unconditionally for all `x ≥ 0`, `Λ ≥ 0`, and `1 ≤ r ≤ m`. -/
public lemma mul_pow_le_pow_add_pow {x Λ : ℝ} (hx : 0 ≤ x) (hΛ : 0 ≤ Λ)
    {m r : ℕ} (hr : r ≤ m) :
    x ^ (m - r) * Λ ^ r ≤ x ^ m + Λ ^ m := by
  have hsum : m - r + r = m := Nat.sub_add_cancel hr
  by_cases hle : x ≤ Λ
  · have h1 : x ^ (m - r) ≤ Λ ^ (m - r) := pow_le_pow_left₀ hx hle (m - r)
    have h2 : x ^ (m - r) * Λ ^ r ≤ Λ ^ (m - r) * Λ ^ r :=
      mul_le_mul_of_nonneg_right h1 (pow_nonneg hΛ r)
    rw [← pow_add, hsum] at h2
    linarith [pow_nonneg hx m]
  · have hlt : Λ ≤ x := le_of_not_ge hle
    have h1 : Λ ^ r ≤ x ^ r := pow_le_pow_left₀ hΛ hlt r
    have h2 : x ^ (m - r) * Λ ^ r ≤ x ^ (m - r) * x ^ r :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hx (m - r))
    rw [← pow_add, hsum] at h2
    linarith [pow_nonneg hΛ m]

/-- **Unconditional Young / Self-Bounding `L^m` Recursive Master Closure Theorem:**
    On ANY nonempty finite probability space `Ω`, for ANY nonnegative observable `X : Ω → ℝ`,
    ANY moment order `m ≥ 1`, scale `Ψ ≥ 0`, nonnegative recursion coefficients `C : ℕ → ℝ`,
    and threshold `Λ > 0` satisfying `∑_{r=1}^m C(r) * Ψ^r * Λ^(-r) ≤ 1/2`:
    if `𝔼[X^m] ≤ ∑_{r=1}^m C(r) * Ψ^r * 𝔼[X^{m-r}]`, then unconditionally `𝔼[X^m] ≤ Λ^m`. -/
public theorem young_recursive_moment_closure_finset
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (m : ℕ) (Ψ Λ : ℝ) (hΨ : 0 ≤ Ψ) (hΛ : 0 < Λ)
    (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r)
    (hbarrier : ∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * Λ⁻¹ ^ r ≤ 1 / 2)
    (hrec : ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m) ≤
      ∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r))) :
    ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m) ≤ Λ ^ m := by
  have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set E_m : ℝ := (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m
  have hterm : ∀ r ∈ Finset.Icc 1 m,
      C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r)) ≤
        (C r * Ψ ^ r * Λ⁻¹ ^ r) * (E_m + Λ ^ m) := by
    intro r hr
    have hr_le : r ≤ m := (Finset.mem_Icc.mp hr).2
    have hpt : ∀ ω : Ω, X ω ^ (m - r) * Λ ^ r ≤ X ω ^ m + Λ ^ m :=
      fun ω => mul_pow_le_pow_add_pow (hX ω) hΛ.le hr_le
    have havg : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r) * Λ ^ r ≤ E_m + Λ ^ m := by
      have hsum : ∑ ω : Ω, X ω ^ (m - r) * Λ ^ r ≤ ∑ ω : Ω, (X ω ^ m + Λ ^ m) :=
        Finset.sum_le_sum fun ω _ => hpt ω
      have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      have h2 : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, (X ω ^ m + Λ ^ m) = E_m + Λ ^ m := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
      linarith
    have hfac : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r) =
        Λ⁻¹ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r) * Λ ^ r) := by
      rw [← Finset.sum_mul]
      have hcancel : Λ⁻¹ ^ r * Λ ^ r = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hΛ.ne', one_pow]
      calc
        (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r)
            = ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r)) * (Λ⁻¹ ^ r * Λ ^ r) := by
              rw [hcancel, mul_one]
        _ = Λ⁻¹ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ((∑ ω : Ω, X ω ^ (m - r)) * Λ ^ r)) := by
              ring
    have hcoeff_nn : 0 ≤ C r * Ψ ^ r * Λ⁻¹ ^ r :=
      mul_nonneg (mul_nonneg (hC r) (pow_nonneg hΨ r)) (pow_nonneg (inv_nonneg.mpr hΛ.le) r)
    calc
      C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r))
          = (C r * Ψ ^ r * Λ⁻¹ ^ r) *
              ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r) * Λ ^ r) := by
            rw [hfac]; ring
      _ ≤ (C r * Ψ ^ r * Λ⁻¹ ^ r) * (E_m + Λ ^ m) :=
            mul_le_mul_of_nonneg_left havg hcoeff_nn
  have hsum_le :
      ∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r)) ≤
        (∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * Λ⁻¹ ^ r) * (E_m + Λ ^ m) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hEm_nn : 0 ≤ E_m :=
    mul_nonneg (inv_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun ω _ => pow_nonneg (hX ω) m)
  have hhalf : (∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * Λ⁻¹ ^ r) * (E_m + Λ ^ m) ≤
      (1 / 2 : ℝ) * (E_m + Λ ^ m) :=
    mul_le_mul_of_nonneg_right hbarrier (by positivity)
  have hfinal : E_m ≤ (1 / 2 : ℝ) * (E_m + Λ ^ m) := hrec.trans (hsum_le.trans hhalf)
  linarith

private lemma geom_sum_one_third_le_half (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, ((1 / 3 : ℝ) ^ r) ≤ 1 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    -- Prove stronger sharp identity `∑_{r=1}^m (1/3)^r = (1 - (1/3)^m) / 2`.
    have hexact : ∀ k : ℕ, ∑ r ∈ Finset.Icc 1 k, ((1 / 3 : ℝ) ^ r) = (1 - (1 / 3 : ℝ) ^ k) / 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [hI, Finset.sum_insert hn, ihk, pow_succ]
        ring
    rw [hexact (m + 1)]
    have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
    linarith

/-- **Sub-Gaussian Geometric-Coefficient Master Closure (`C_r ≤ B^r ⇒ 𝔼[X^m] ≤ (3 B Ψ)^m`):**
    Captures the exact factorial-free `O((C_0 p Ψ)^{2p})` sub-Gaussian moment bound of
    Huang–Yau (2024/2026) and Bourgade–Huang (2026) for ANY `B ≥ 0` and ANY `Ψ ≥ 0` (including
    boundary `B = 0` or `Ψ = 0`). -/
public theorem subgaussian_recursive_moment_closure_finset
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (m : ℕ) (hm : 1 ≤ m) (B Ψ : ℝ) (hB : 0 ≤ B) (hΨ : 0 ≤ Ψ)
    (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r) (hCB : ∀ r ∈ Finset.Icc 1 m, C r ≤ B ^ r)
    (hrec : ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m) ≤
      ∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r))) :
    ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m) ≤ (3 * B * Ψ) ^ m := by
  by_cases hBΨ : B * Ψ = 0
  · have hzero : ∀ r ∈ Finset.Icc 1 m, C r * Ψ ^ r = 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hle : C r * Ψ ^ r ≤ (B * Ψ) ^ r := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hCB r hr) (pow_nonneg hΨ r)
      have hpow0 : (B * Ψ) ^ r = 0 := by rw [hBΨ, zero_pow (by omega)]
      have hnn : 0 ≤ C r * Ψ ^ r := mul_nonneg (hC r) (pow_nonneg hΨ r)
      linarith
    have hrhs0 : ∑ r ∈ Finset.Icc 1 m,
        C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r)) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hzero r hr, zero_mul]
    have hgoal0 : (3 * B * Ψ) ^ m = 0 := by
      have : 3 * B * Ψ = 3 * (B * Ψ) := by ring
      rw [this, hBΨ, mul_zero, zero_pow (by omega)]
    rw [hgoal0]
    linarith
  · have hpos : 0 < B * Ψ := lt_of_le_of_ne (mul_nonneg hB hΨ) (Ne.symm hBΨ)
    have hΛ : 0 < 3 * B * Ψ := by linarith
    refine young_recursive_moment_closure_finset X hX m Ψ (3 * B * Ψ) hΨ hΛ C hC ?_ hrec
    have hterm_le : ∀ r ∈ Finset.Icc 1 m,
        C r * Ψ ^ r * (3 * B * Ψ)⁻¹ ^ r ≤ (1 / 3 : ℝ) ^ r := by
      intro r hr
      have h1 : C r * Ψ ^ r ≤ (B * Ψ) ^ r := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hCB r hr) (pow_nonneg hΨ r)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hΛ.le) r)
      have heq : (B * Ψ) ^ r * (3 * B * Ψ)⁻¹ ^ r = (1 / 3 : ℝ) ^ r := by
        rw [← mul_pow]
        congr 1
        have h3 : 3 * B * Ψ = (B * Ψ) * 3 := by ring
        rw [h3, _root_.mul_inv_rev, mul_comm (3 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hBΨ, one_mul,
          one_div]
      linarith
    exact (Finset.sum_le_sum hterm_le).trans (geom_sum_one_third_le_half m)

/-- **Direct Lebesgue-Integral `L^{2p}` Moment Closure on `(RegularGraph n d, ℙ_{n,d})`:**
    Converts the finite-sum sub-Gaussian recursive closure directly into the `ENNReal`
    `∫⁻ G, ENNReal.ofReal (‖E_masked G‖^(2p)) ∂(uniformRegularMeasure n d)` input required by
    `LoopHierarchy.probabilistic_edge_rigidity_of_loop_hierarchy`. -/
public theorem subgaussian_recursive_moment_closure_regular_lintegral
    (n d p : ℕ) [Nonempty (RegularGraph n d)] (hp : 1 ≤ p)
    (E : RegularGraph n d → ℂ) (Ω_good : Set (RegularGraph n d))
    (B Ψ : ℝ) (hB : 0 ≤ B) (hΨ : 0 ≤ Ψ)
    (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r) (hCB : ∀ r ∈ Finset.Icc 1 (2 * p), C r ≤ B ^ r)
    (hrec :
      open Classical in
      let X : RegularGraph n d → ℝ := fun G => if G ∈ Ω_good then ‖E G‖ else 0
      uniformRegularExpectReal (fun G => X G ^ (2 * p)) ≤
        ∑ r ∈ Finset.Icc 1 (2 * p),
          C r * Ψ ^ r * uniformRegularExpectReal (fun G => X G ^ (2 * p - r))) :
    open Classical in
    ∫⁻ G, ENNReal.ofReal ((if G ∈ Ω_good then ‖E G‖ else 0) ^ (2 * p))
        ∂(uniformRegularMeasure n d) ≤
      ENNReal.ofReal ((3 * B * Ψ) ^ (2 * p)) := by
  classical
  set X : RegularGraph n d → ℝ := fun G => if G ∈ Ω_good then ‖E G‖ else 0
  have hX : ∀ G, 0 ≤ X G := fun G => by
    simp only [X]; split_ifs
    · exact norm_nonneg _
    · exact le_refl 0
  have hcl : uniformRegularExpectReal (fun G => X G ^ (2 * p)) ≤ (3 * B * Ψ) ^ (2 * p) :=
    subgaussian_recursive_moment_closure_finset X hX (2 * p) (by omega) B Ψ hB hΨ C hC hCB hrec
  rw [lintegral_ofReal_eq_uniformRegularExpectReal n d (fun G => X G ^ (2 * p))
    (fun G => pow_nonneg (hX G) (2 * p))]
  exact ENNReal.ofReal_le_ofReal hcl

end YoungRecursiveClosure

end

end MorpheusSGI21.API
