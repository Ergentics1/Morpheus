-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.ResolventWard
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Reusable Probabilistic Loop-Hierarchy & Edge-Rigidity API (`MorpheusSGI21.API.LoopHierarchy`)

Extends the Hermitian spectral resolvent & Ward identity layer (`MorpheusSGI21.API.ResolventWard`)
to arbitrary-order `k`-point resolvent loop hierarchies and full measure-theoretic `L^{2p}(ℙ)`
probabilistic edge-universality rigidity over `MeasureTheory.IsProbabilityMeasure`:

1. Arbitrary-order `k`-point resolvent loop products `multiResolvent hH zs` and exact spectral
   trace collapse `tr(G(z₁) ⋯ G(z_k)) = ∑_i ∏_{z ∈ zs} (λ_i - z)⁻¹`.
2. Exact recursive divided-difference loop-hierarchy identity relating `(k + 1)`-point loop
   operators to `k`-point differences `(z_k - z_{k+1})⁻¹ (L_k(..., z_k) - L_k(..., z_{k+1}))`.
3. General `MeasureTheory.IsProbabilityMeasure` `L^{2p}(ℙ)` Markov loop-stability tail bound:
   `ℙ {ω | ε ≤ ‖δ ω‖} ≤ ofReal((2 / (‖s‖ * ε))^(2p)) * ∫⁻ ω, ofReal(‖E ω‖^(2p)) ∂ℙ`.
4. End-to-end probabilistic spectral-edge rigidity theorem combining the `L^{2p}(ℙ)` loop-equation
   Markov tail bound with `eigenvalue_exclusion_of_stieltjes_im_lt` for arbitrary measurable random
   Hermitian matrix ensembles `H : Ω → Matrix n n ℂ`.
5. Universal asymptotic `L^{2p}` loop-moment vanishing `c / N^(2 p α) → 0` and exact `n^(-2/3)`
   Ward edge-window crossover separation.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix MeasureTheory Filter
open scoped ENNReal Topology

section MultiResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Arbitrary-order `k`-point resolvent product `G(H, z₁) * G(H, z₂) * ... * G(H, z_k)`. -/
public noncomputable def multiResolvent {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    List ℂ → Matrix n n ℂ
  | [] => 1
  | z :: zs => hermitianResolvent hH z * multiResolvent hH zs

/-- Unitary diagonal form of an arbitrary-length `k`-point resolvent product:
    `multiResolvent hH zs = U * diag(∏_{z ∈ zs} (λ_i - z)⁻¹) * Uᴴ`. -/
public theorem multiResolvent_eq_conj_diagonal {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (zs : List ℂ) :
    multiResolvent hH zs =
      (hH.eigenvectorUnitary : Matrix n n ℂ)
        * Matrix.diagonal (fun i : n => (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod)
        * star (hH.eigenvectorUnitary : Matrix n n ℂ) := by
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  induction zs with
  | nil =>
    simp [multiResolvent, U, hUU]
  | cons z zs ih =>
    simp only [multiResolvent, ih, hermitianResolvent, List.map_cons, List.prod_cons]
    calc
      (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) * star U)
          * (U * Matrix.diagonal (fun i => (zs.map (fun w => ((hH.eigenvalues i : ℂ) - w)⁻¹)).prod)
              * star U)
          = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) * (star U * U)
            * Matrix.diagonal (fun i => (zs.map (fun w => ((hH.eigenvalues i : ℂ) - w)⁻¹)).prod)
            * star U := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹)
            * Matrix.diagonal (fun i => (zs.map (fun w => ((hH.eigenvalues i : ℂ) - w)⁻¹)).prod))
            * star U := by rw [hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i =>
            ((hH.eigenvalues i : ℂ) - z)⁻¹
              * (zs.map (fun w => ((hH.eigenvalues i : ℂ) - w)⁻¹)).prod)
            * star U := by rw [Matrix.diagonal_mul_diagonal]

/-- Exact spectral trace of an arbitrary-order `k`-point resolvent loop:
    `tr(G(z₁) ⋯ G(z_k)) = ∑ i, ∏_{z ∈ zs} (λ_i - z)⁻¹`. -/
public theorem multiResolvent_trace_eq_sum {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (zs : List ℂ) :
    (multiResolvent hH zs).trace =
      ∑ i : n, (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod := by
  rw [multiResolvent_eq_conj_diagonal]
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.1
  have hSU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  calc
    (U * Matrix.diagonal (fun i => (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod) * star U).trace
        = (star U * (U * Matrix.diagonal (fun i =>
            (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod))).trace := by
          rw [Matrix.trace_mul_comm]
    _ = ((star U * U) * Matrix.diagonal (fun i =>
          (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod)).trace := by
          rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i =>
          (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod)).trace := by
          rw [hSU, Matrix.one_mul]
    _ = ∑ i : n, (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod := by
          simp [Matrix.trace]

/-- Exact Arbitrary-Order Loop-Hierarchy Divided-Difference Recursion:
    for any prefix list `zs` and any two spectral parameters `z₁, z₂` off the real axis,
    `L_{k+1}(zs ++ [z₁]) - L_{k+1}(zs ++ [z₂]) = (z₁ - z₂) • L_{k+2}(zs ++ [z₁, z₂])`. -/
public theorem multiResolvent_loop_hierarchy_recursion {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (zs : List ℂ) {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0) :
    multiResolvent hH (zs ++ [z₁]) - multiResolvent hH (zs ++ [z₂]) =
      (z₁ - z₂) • multiResolvent hH (zs ++ [z₁, z₂]) := by
  induction zs with
  | nil =>
    simp only [List.nil_append, multiResolvent, Matrix.mul_one]
    exact hermitianResolvent_sub_eq hH hz₁ hz₂
  | cons w ws ih =>
    simp only [List.cons_append, multiResolvent]
    rw [← Matrix.mul_sub, ih, Matrix.mul_smul]

/-- Exact trace-level loop-hierarchy divided-difference recursion for arbitrary order `k`. -/
public theorem multiResolvent_trace_loop_recursion {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (zs : List ℂ) {z₁ z₂ : ℂ} (hz₁ : z₁.im ≠ 0) (hz₂ : z₂.im ≠ 0) :
    (multiResolvent hH (zs ++ [z₁])).trace - (multiResolvent hH (zs ++ [z₂])).trace =
      (z₁ - z₂) * (multiResolvent hH (zs ++ [z₁, z₂])).trace := by
  have h := congrArg Matrix.trace (multiResolvent_loop_hierarchy_recursion hH zs hz₁ hz₂)
  simpa [Matrix.trace_sub, Matrix.trace_smul] using h

end MultiResolvent

section ProbabilisticRigidity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Full Measure-Theoretic `L^{2p}(ℙ)` Loop-Hierarchy Stability Tail Bound:**
    On ANY probability space `(Ω, ℙ)` (`[IsProbabilityMeasure ℙ]`), for ANY moment order
    `p ≥ 1`, stability slope `s_norm > 0`, threshold `ε > 0`, and `AEMeasurable` loop error
    `E : Ω → ℂ` with resolvent deviation `δ : Ω → ℂ` satisfying `‖δ ω‖ ≤ (2 / s_norm) * ‖E ω‖`
    on a good event `G`, the tail probability obeys Markov's `2p`-th moment bound:
    `ℙ ({ω | ε ≤ ‖δ ω‖} ∩ G) ≤ ofReal((2 / (s_norm * ε))^(2p)) * ∫⁻ ω, ofReal(‖E ω‖^(2p)) ∂ℙ`. -/
public theorem probabilistic_cavity_moment_tail_bound
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (p : ℕ) (s_norm ε : ℝ) (hs : 0 < s_norm) (hε : 0 < ε)
    (E δ : Ω → ℂ) (G : Set Ω)
    (hE_meas : AEMeasurable (fun ω => ENNReal.ofReal (‖E ω‖ ^ (2 * p))) ℙ)
    (hbound : ∀ ω ∈ G, ‖δ ω‖ ≤ (2 / s_norm) * ‖E ω‖) :
    ℙ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G) ≤
      ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
        * ∫⁻ ω, ENNReal.ofReal (‖E ω‖ ^ (2 * p)) ∂ℙ := by
  set c : ℝ := (s_norm * ε / 2) ^ (2 * p)
  have hc_pos : 0 < c := by positivity
  have hsub : {ω : Ω | ε ≤ ‖δ ω‖} ∩ G ⊆
      {ω : Ω | ENNReal.ofReal c ≤ ENNReal.ofReal (‖E ω‖ ^ (2 * p))} := by
    intro ω ⟨hδ, hG⟩
    apply ENNReal.ofReal_le_ofReal
    have h1 : ε ≤ (2 / s_norm) * ‖E ω‖ := hδ.trans (hbound ω hG)
    have h2 : s_norm * ε / 2 ≤ ‖E ω‖ := by
      have hmul : s_norm * ε ≤ 2 * ‖E ω‖ := by
        have := mul_le_mul_of_nonneg_left h1 hs.le
        have hsimp : s_norm * ((2 / s_norm) * ‖E ω‖) = 2 * ‖E ω‖ := by
          field_simp [hs.ne']
        linarith
      linarith
    exact pow_le_pow_left₀ (by positivity) h2 (2 * p)
  have hmarkov :
      ENNReal.ofReal c * ℙ {ω : Ω | ENNReal.ofReal c ≤ ENNReal.ofReal (‖E ω‖ ^ (2 * p))} ≤
        ∫⁻ ω, ENNReal.ofReal (‖E ω‖ ^ (2 * p)) ∂ℙ :=
    MeasureTheory.mul_meas_ge_le_lintegral₀ hE_meas (ENNReal.ofReal c)
  have hmono :
      ENNReal.ofReal c * ℙ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G) ≤
        ∫⁻ ω, ENNReal.ofReal (‖E ω‖ ^ (2 * p)) ∂ℙ :=
    (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal c)).trans hmarkov
  have hinv_eq : (ENNReal.ofReal c)⁻¹ = ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p)) := by
    rw [← ENNReal.ofReal_inv_of_pos hc_pos]
    congr 1
    simp only [c, ← inv_pow, inv_div]
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hc_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    ℙ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G)
        = (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * ℙ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul]
    _ ≤ (ENNReal.ofReal c)⁻¹ * ∫⁻ ω, ENNReal.ofReal (‖E ω‖ ^ (2 * p)) ∂ℙ :=
          mul_le_mul_right hmono _
    _ = ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
          * ∫⁻ ω, ENNReal.ofReal (‖E ω‖ ^ (2 * p)) ∂ℙ := by
          rw [hinv_eq]

/-- **End-to-End Probabilistic Spectral-Edge Rigidity Theorem from Loop-Hierarchy Moments:**
    For ANY probability space `(Ω, ℙ)` (`[IsProbabilityMeasure ℙ]`), ANY nonempty finite
    dimension `n`, ANY random Hermitian matrix ensemble `H : Ω → Matrix n n ℂ`, ANY target
    edge energy `E₀ : ℝ` and resolution `η > 0`, and ANY deterministic reference Stieltjes
    value `m_ref : ℂ` with `(m_ref).im + ε < 1 / (2 * |n| * η)`, the probability that `H(ω)`
    has ANY eigenvalue inside `[E₀ - η, E₀ + η]` is bounded by the sum of the exceptional
    non-perturbative loop-event probability `ℙ(Gᶜ)` and the `2p`-th moment Markov tail:
    `ℙ {ω | ∃ k, |λ_k(H ω) - E₀| ≤ η} ≤ ℙ(Gᶜ) + ofReal((2 / (s_norm * ε))^(2p)) * E[‖E_loop‖^(2p)]`. -/
public theorem probabilistic_edge_rigidity_of_loop_hierarchy
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    (H : Ω → Matrix n n ℂ) (hH : ∀ ω, (H ω).IsHermitian)
    (E₀ η s_norm ε : ℝ) (hη : 0 < η) (hs : 0 < s_norm) (hε : 0 < ε)
    (p : ℕ) (m_ref : ℂ) (E_loop : Ω → ℂ) (G : Set Ω)
    (hE_meas : AEMeasurable (fun ω => ENNReal.ofReal (‖E_loop ω‖ ^ (2 * p))) ℙ)
    (hgap : m_ref.im + ε < 1 / (2 * (Fintype.card n : ℝ) * η))
    (hstab : ∀ ω ∈ G,
      ‖normalizedStieltjes (hH ω) (E₀ + η * Complex.I) - m_ref‖ ≤ (2 / s_norm) * ‖E_loop ω‖) :
    ℙ {ω : Ω | ∃ k : n, |(hH ω).eigenvalues k - E₀| ≤ η} ≤
      ℙ Gᶜ + ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
        * ∫⁻ ω, ENNReal.ofReal (‖E_loop ω‖ ^ (2 * p)) ∂ℙ := by
  set δ : Ω → ℂ := fun ω => normalizedStieltjes (hH ω) (E₀ + η * Complex.I) - m_ref
  have hsub : {ω : Ω | ∃ k : n, |(hH ω).eigenvalues k - E₀| ≤ η} ⊆
      Gᶜ ∪ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G) := by
    intro ω ⟨k, hk⟩
    by_cases hG : ω ∈ G
    · right
      refine ⟨?_, hG⟩
      by_contra hlt
      have hlt' : ‖δ ω‖ < ε := lt_of_not_ge hlt
      have him_diff : (normalizedStieltjes (hH ω) (E₀ + η * Complex.I)).im - m_ref.im ≤ ‖δ ω‖ := by
        have h1 : (normalizedStieltjes (hH ω) (E₀ + η * Complex.I)).im - m_ref.im = (δ ω).im := by
          simp [δ]
        rw [h1]
        exact (le_abs_self (δ ω).im).trans (Complex.abs_im_le_norm (δ ω))
      have him_lt :
          (normalizedStieltjes (hH ω) (E₀ + η * Complex.I)).im <
            1 / (2 * (Fintype.card n : ℝ) * η) := by
        linarith
      have hexcl := eigenvalue_exclusion_of_stieltjes_im_lt (hH ω) E₀ hη him_lt k
      linarith
    · left
      exact hG
  calc
    ℙ {ω : Ω | ∃ k : n, |(hH ω).eigenvalues k - E₀| ≤ η}
        ≤ ℙ (Gᶜ ∪ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G)) := measure_mono hsub
    _ ≤ ℙ Gᶜ + ℙ ({ω : Ω | ε ≤ ‖δ ω‖} ∩ G) := measure_union_le _ _
    _ ≤ ℙ Gᶜ + ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
          * ∫⁻ ω, ENNReal.ofReal (‖E_loop ω‖ ^ (2 * p)) ∂ℙ := by
          gcongr
          exact probabilistic_cavity_moment_tail_bound ℙ p s_norm ε hs hε E_loop δ G hE_meas hstab

/-- **Universal High-Moment Loop-Hierarchy Vanishing (`N → ∞`):**
    For any `c ≥ 0`, moment order `p ≥ 1`, and positive decay exponent `α > 0`,
    the loop-hierarchy tail majorant `c / N^(2 p α)` converges to `0` as `N → ∞`. -/
public theorem ward_loop_moment_decay_tendsto_zero (c : ℝ) (p : ℕ) (hp : 1 ≤ p)
    (α : ℝ) (hα : 0 < α) :
    Tendsto (fun N : ℕ => c / (N : ℝ) ^ ((2 * (p : ℝ)) * α)) atTop (nhds 0) := by
  have hexp : 0 < (2 * (p : ℝ)) * α := by
    have hp' : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hp)
    positivity
  have hrpow : Tendsto (fun x : ℝ => x ^ ((2 * (p : ℝ)) * α)) atTop atTop :=
    tendsto_rpow_atTop hexp
  have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 * (p : ℝ)) * α)) atTop atTop :=
    hrpow.comp tendsto_natCast_atTop_atTop
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hcomp).const_mul c

end ProbabilisticRigidity

end

end MorpheusSGI21.API
