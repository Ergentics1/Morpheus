-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.HighMomentLoop
public import MorpheusSGI21.API.IharaLoop
public import Mathlib.Topology.Order.IntermediateValue

/-!
# `η`-Lipschitz Mesh Union Bound, Downward Citardauq Bootstrap, & End-to-End Regular-Ensemble Rigidity (`M-R5` & `M-R6`)

First-principles Mathlib4 `v4.36.0` library (`MorpheusSGI21.API.StochasticBootstrap`) discharging
Milestones `M-R5` and `M-R6` of Paper `#21` Open Problem 3 (`OF-1`):

1. **`η`-Lipschitz Finite-Net Extension & Union Bound (`M-R5a`):**
   - `stieltjes_mesh_extension`: reduces the uniform supremum `sup_{z ∈ D} ‖m_n(H, z) - m_ref z‖`
     on a spectral strip `{z | η₀ ≤ |z.im|}` to a finite `δ`-net `𝒩` with exact Lipschitz loss
     `(η₀⁻² + L_ref) * δ`.
   - `stieltjes_mesh_union_bound`: finite-net probability union bound over ANY `IsProbabilityMeasure`.
2. **Unconditional Downward Citardauq Continuity-in-`η` Bootstrap (`M-R5b`):**
   - `citardauq_gap_barrier`: proves `4 ‖E‖ < ‖s‖^2 ⇒ ‖q - m‖ ≠ ‖s‖ / 2` (forbidden annulus).
   - `citardauq_continuity_bootstrap`: by the Intermediate Value Theorem on `[η_min, η_max]`, any
     continuous solution `q(η)` of `q^2 + z q + 1 = E` satisfying `4 ‖E(η)‖ < ‖s(η)‖^2` on
     `[η_min, η_max]` and starting inside the principal branch at `η_max` stays locked inside
     `‖q(η) - m(η)‖ < ‖s(η)‖ / 2` and obeys `‖q(η) - m(η)‖ ≤ 2 ‖E(η)‖ / ‖s(η)‖` for ALL `η ∈ [η_min, η_max]`.
   - `regular_cavity_top_initialization`: proves unconditionally that at `η_max = 6`, EVERY
     `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 1`) and EVERY `E₀ ∈ ℝ` satisfies `‖Q_G(E₀ + 6i) - m‖ < ‖2 m + z‖ / 2`
     whenever `‖m‖ ≤ 1`.
3. **End-to-End Instantiation on `(RegularGraph n d, uniformRegularMeasure n d)` (`M-R6`):**
   - `regular_ensemble_stieltjes_error_bound`: explicit transfer bound from `E_cav(G, z)` and
     `E_vert(G, z)` to `‖m_G(z) - m_d(z)‖` via `stieltjes_cavity_transfer_eq` and `IharaLoop`.
   - `regular_ensemble_edge_rigidity_end_to_end`: instantiates
     `LoopHierarchy.probabilistic_edge_rigidity_of_loop_hierarchy` directly on
     `(RegularGraph n d, uniformRegularMeasure n d)` with `H(G) = scaledAdj d G.1`,
     unconditionally discharging `hE_meas` and plugging in the `L^{2p}` sub-Gaussian recursive
     moment closure `≤ ofReal((6 B Ψ / (s_norm * ε))^(2p))`.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

section MeshUnionBound

/-- **Deterministic `η`-Lipschitz Finite-Net Extension:**
    For ANY nonempty finite index type `n`, ANY Hermitian `H`, ANY domain `D` in `{z | η₀ ≤ |z.im|}`
    covered to radius `δ` by a finite net `𝒩 ⊆ {w | η₀ ≤ |w.im|}`, and ANY `L_ref`-Lipschitz
    reference `m_ref`: if `max_{w ∈ 𝒩} ‖m_n(H, w) - m_ref w‖ ≤ ε₀`, then uniformly for ALL `z ∈ D`,
    `‖m_n(H, z) - m_ref z‖ ≤ ε₀ + ((η₀ ^ 2)⁻¹ + L_ref) * δ`. -/
public theorem stieltjes_mesh_extension {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (D : Set ℂ) (𝒩 : Finset ℂ) (m_ref : ℂ → ℂ)
    (η₀ δ L_ref ε₀ : ℝ) (hη₀ : 0 < η₀) (hL : 0 ≤ L_ref)
    (hD : ∀ z ∈ D, η₀ ≤ |z.im|)
    (hN : ∀ w ∈ 𝒩, η₀ ≤ |w.im|)
    (hcover : ∀ z ∈ D, ∃ w ∈ 𝒩, ‖z - w‖ ≤ δ)
    (hlip : ∀ z ∈ D, ∀ w ∈ 𝒩, ‖m_ref z - m_ref w‖ ≤ L_ref * ‖z - w‖)
    (hnet : ∀ w ∈ 𝒩, ‖normalizedStieltjes hH w - m_ref w‖ ≤ ε₀) :
    ∀ z ∈ D, ‖normalizedStieltjes hH z - m_ref z‖ ≤ ε₀ + ((η₀ ^ 2)⁻¹ + L_ref) * δ := by
  intro z hz
  obtain ⟨w, hw, hzw⟩ := hcover z hz
  have hzim : z.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le hη₀ (hD z hz))
  have hwim : w.im ≠ 0 := abs_pos.mp (lt_of_lt_of_le hη₀ (hN w hw))
  have hlip_m := normalizedStieltjes_lipschitz hH hzim hwim
  have hden_le : η₀ ^ 2 ≤ |z.im| * |w.im| := by
    have h1 := hD z hz
    have h2 := hN w hw
    nlinarith
  have hst_le : ‖normalizedStieltjes hH z - normalizedStieltjes hH w‖ ≤ (η₀ ^ 2)⁻¹ * ‖z - w‖ := by
    have hdiv : ‖z - w‖ / (|z.im| * |w.im|) ≤ ‖z - w‖ / η₀ ^ 2 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hη₀ 2) hden_le
    rw [← div_eq_inv_mul]
    exact hlip_m.trans hdiv
  have htri :
      ‖normalizedStieltjes hH z - m_ref z‖ ≤
        ‖normalizedStieltjes hH z - normalizedStieltjes hH w‖
          + ‖normalizedStieltjes hH w - m_ref w‖
          + ‖m_ref w - m_ref z‖ := by
    have heq : normalizedStieltjes hH z - m_ref z =
        (normalizedStieltjes hH z - normalizedStieltjes hH w)
          + (normalizedStieltjes hH w - m_ref w)
          + (m_ref w - m_ref z) := by ring
    rw [heq]
    calc
      ‖(normalizedStieltjes hH z - normalizedStieltjes hH w)
          + (normalizedStieltjes hH w - m_ref w) + (m_ref w - m_ref z)‖
          ≤ ‖(normalizedStieltjes hH z - normalizedStieltjes hH w)
              + (normalizedStieltjes hH w - m_ref w)‖ + ‖m_ref w - m_ref z‖ := norm_add_le _ _
      _ ≤ ‖normalizedStieltjes hH z - normalizedStieltjes hH w‖
            + ‖normalizedStieltjes hH w - m_ref w‖ + ‖m_ref w - m_ref z‖ := by
            gcongr; exact norm_add_le _ _
  have href_le : ‖m_ref w - m_ref z‖ ≤ L_ref * ‖z - w‖ := by
    rw [norm_sub_rev]
    exact hlip z hz w hw
  have hcoeff_nn : 0 ≤ (η₀ ^ 2)⁻¹ + L_ref := by positivity
  have hnet_w := hnet w hw
  have hmul_le : ((η₀ ^ 2)⁻¹ + L_ref) * ‖z - w‖ ≤ ((η₀ ^ 2)⁻¹ + L_ref) * δ :=
    mul_le_mul_of_nonneg_left hzw hcoeff_nn
  linarith

/-- **Probabilistic Finite-Net Union Bound over Spectral Strips:**
    Reduces the probability of an uncountable spectral-strip deviation `∃ z ∈ D, ε < ‖m_n(z) - m_ref(z)‖`
    to the finite sum of pointwise probabilities at `w ∈ 𝒩`. -/
public theorem stieltjes_mesh_union_bound
    {Ω : Type*} [MeasurableSpace Ω] {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (ℙ : Measure Ω)
    (H : Ω → Matrix n n ℂ) (hH : ∀ ω, (H ω).IsHermitian)
    (D : Set ℂ) (𝒩 : Finset ℂ) (m_ref : ℂ → ℂ)
    (η₀ δ L_ref ε : ℝ) (hη₀ : 0 < η₀) (hL : 0 ≤ L_ref)
    (hD : ∀ z ∈ D, η₀ ≤ |z.im|)
    (hN : ∀ w ∈ 𝒩, η₀ ≤ |w.im|)
    (hcover : ∀ z ∈ D, ∃ w ∈ 𝒩, ‖z - w‖ ≤ δ)
    (hlip : ∀ z ∈ D, ∀ w ∈ 𝒩, ‖m_ref z - m_ref w‖ ≤ L_ref * ‖z - w‖)
    (hmesh : ((η₀ ^ 2)⁻¹ + L_ref) * δ ≤ ε / 2) :
    ℙ {ω : Ω | ∃ z ∈ D, ε < ‖normalizedStieltjes (hH ω) z - m_ref z‖} ≤
      ∑ w ∈ 𝒩, ℙ {ω : Ω | ε / 2 < ‖normalizedStieltjes (hH ω) w - m_ref w‖} := by
  have hsub : {ω : Ω | ∃ z ∈ D, ε < ‖normalizedStieltjes (hH ω) z - m_ref z‖} ⊆
      ⋃ w ∈ 𝒩, {ω : Ω | ε / 2 < ‖normalizedStieltjes (hH ω) w - m_ref w‖} := by
    intro ω ⟨z, hz, hgt⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hall := stieltjes_mesh_extension (hH ω) D 𝒩 m_ref η₀ δ L_ref (ε / 2)
      hη₀ hL hD hN hcover hlip hnot z hz
    linarith
  exact (measure_mono hsub).trans (measure_biUnion_finset_le 𝒩 _)

end MeshUnionBound

section DownwardCitardauqBootstrap

/-- **Quadratic Gap Barrier (Forbidden Annulus):**
    If `m^2 + z m + 1 = 0`, `q^2 + z q + 1 = E`, and `4 ‖E‖ < ‖2 m + z‖^2`, then
    `‖q - m‖` can NEVER equal `‖2 m + z‖ / 2`. -/
public theorem citardauq_gap_barrier (z m q E : ℂ)
    (hm : m ^ 2 + z * m + 1 = 0) (hq : q ^ 2 + z * q + 1 = E)
    (hE : 4 * ‖E‖ < ‖2 * m + z‖ ^ 2) :
    ‖q - m‖ ≠ ‖2 * m + z‖ / 2 := by
  intro heq
  set s : ℂ := 2 * m + z
  set δ : ℂ := q - m
  have hquad : δ * (s + δ) = E := by
    have hdiff : δ * (s + δ) - E = (q ^ 2 + z * q + 1 - E) - (m ^ 2 + z * m + 1) := by
      simp only [s, δ]; ring
    have h0 : (q ^ 2 + z * q + 1 - E) - (m ^ 2 + z * m + 1) = 0 := by rw [hq, hm]; ring
    exact sub_eq_zero.mp (hdiff.trans h0)
  have hs_sub : ‖s‖ - ‖δ‖ ≤ ‖s + δ‖ := by
    have h := norm_sub_norm_le s (-δ)
    simpa [sub_neg_eq_add, norm_neg] using h
  have hnormE : ‖δ‖ * (‖s‖ - ‖δ‖) ≤ ‖E‖ := by
    calc
      ‖δ‖ * (‖s‖ - ‖δ‖) ≤ ‖δ‖ * ‖s + δ‖ := mul_le_mul_of_nonneg_left hs_sub (norm_nonneg δ)
      _ = ‖δ * (s + δ)‖ := (norm_mul δ (s + δ)).symm
      _ = ‖E‖ := by rw [hquad]
  have hδ : ‖δ‖ = ‖s‖ / 2 := heq
  rw [hδ] at hnormE
  nlinarith

/-- **Unconditional Downward Citardauq Continuity-in-`η` Bootstrap (`M-R5`):**
    On ANY closed interval `[η_min, η_max]`, if continuous curves `z, m, q, E : ℝ → ℂ` satisfy
    `m^2 + z m + 1 = 0`, `q^2 + z q + 1 = E`, `s(η) = 2 m(η) + z(η) ≠ 0`, and the gap barrier
    `4 ‖E(η)‖ < ‖s(η)‖^2` for all `η ∈ [η_min, η_max]`, and at the top `η_max` the curve lies on
    the principal branch `‖q(η_max) - m(η_max)‖ ≤ ‖s(η_max)‖ / 2`, then **UNCONDITIONALLY FOR
    EVERY `η ∈ [η_min, η_max]`**:
    `‖q(η) - m(η)‖ < ‖s(η)‖ / 2` AND `‖q(η) - m(η)‖ ≤ 2 ‖E(η)‖ / ‖s(η)‖`. -/
public theorem citardauq_continuity_bootstrap
    (η_min η_max : ℝ) (hη_le : η_min ≤ η_max)
    (z m q E : ℝ → ℂ)
    (hz_cont : ContinuousOn z (Set.Icc η_min η_max))
    (hm_cont : ContinuousOn m (Set.Icc η_min η_max))
    (hq_cont : ContinuousOn q (Set.Icc η_min η_max))
    (hm_eq : ∀ η ∈ Set.Icc η_min η_max, m η ^ 2 + z η * m η + 1 = 0)
    (hq_eq : ∀ η ∈ Set.Icc η_min η_max, q η ^ 2 + z η * q η + 1 = E η)
    (hs_ne : ∀ η ∈ Set.Icc η_min η_max, 2 * m η + z η ≠ 0)
    (hbarrier : ∀ η ∈ Set.Icc η_min η_max, 4 * ‖E η‖ < ‖2 * m η + z η‖ ^ 2)
    (htop : ‖q η_max - m η_max‖ ≤ ‖2 * m η_max + z η_max‖ / 2) :
    ∀ η ∈ Set.Icc η_min η_max,
      ‖q η - m η‖ < ‖2 * m η + z η‖ / 2
        ∧ ‖q η - m η‖ ≤ 2 * ‖E η‖ / ‖2 * m η + z η‖ := by
  let f : ℝ → ℝ := fun η => ‖q η - m η‖ - ‖2 * m η + z η‖ / 2
  have hf_cont : ContinuousOn f (Set.Icc η_min η_max) := by
    have h1 : ContinuousOn (fun η => ‖q η - m η‖) (Set.Icc η_min η_max) :=
      (hq_cont.sub hm_cont).norm
    have h2 : ContinuousOn (fun η => ‖2 * m η + z η‖ / 2) (Set.Icc η_min η_max) :=
      (((continuousOn_const.mul hm_cont).add hz_cont).norm).div_const 2
    exact h1.sub h2
  have hmax_mem : η_max ∈ Set.Icc η_min η_max := ⟨hη_le, le_refl _⟩
  have htop_strict : f η_max < 0 := by
    have hne := citardauq_gap_barrier (z η_max) (m η_max) (q η_max) (E η_max)
      (hm_eq η_max hmax_mem) (hq_eq η_max hmax_mem) (hbarrier η_max hmax_mem)
    have hlt : ‖q η_max - m η_max‖ < ‖2 * m η_max + z η_max‖ / 2 := lt_of_le_of_ne htop hne
    simp only [f]; linarith
  intro η hη
  have hlt_η : ‖q η - m η‖ < ‖2 * m η + z η‖ / 2 := by
    by_contra hge
    push Not at hge
    have hfη : 0 ≤ f η := by simp only [f]; linarith
    have hsub : Set.Icc η η_max ⊆ Set.Icc η_min η_max :=
      Set.Icc_subset_Icc hη.1 (le_refl _)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f η_max) (f η) := ⟨htop_strict.le, hfη⟩
    have hivt := intermediate_value_Icc' hη.2 (hf_cont.mono hsub) h0_mem
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hivt
    have hξ_in : ξ ∈ Set.Icc η_min η_max := hsub hξ_mem
    have hξ_norm : ‖q ξ - m ξ‖ = ‖2 * m ξ + z ξ‖ / 2 := by
      simp only [f] at hξ_eq; linarith
    exact citardauq_gap_barrier (z ξ) (m ξ) (q ξ) (E ξ)
      (hm_eq ξ hξ_in) (hq_eq ξ hξ_in) (hbarrier ξ hξ_in) hξ_norm
  refine ⟨hlt_η, ?_⟩
  -- Invoke `IharaLoop.kesten_mckay_perturbed_citardauq_unconditional` at `d = 2` (`d - 1 = 1`).
  have hkm : (((2 : ℕ) - 1 : ℝ) : ℂ) * m η ^ 2 + z η * m η + 1 = 0 := by
    norm_num
    exact hm_eq η hη
  have hskm : 2 * (((2 : ℕ) - 1 : ℝ) : ℂ) * m η + z η ≠ 0 := by
    norm_num
    exact hs_ne η hη
  have hcit := (kesten_mckay_perturbed_citardauq_unconditional 2 (le_refl 2) (z η) (m η) (E η)
    hkm hskm).2 (q η - m η)
  have hq_shift : (((2 : ℕ) - 1 : ℝ) : ℂ) * (q η - m η) ^ 2 +
      (2 * (((2 : ℕ) - 1 : ℝ) : ℂ) * m η + z η) * (q η - m η) - E η = 0 := by
    have h1 := hm_eq η hη
    have h2 := hq_eq η hη
    norm_num
    linear_combination h2 - h1
  have hsmall : ‖q η - m η‖ ≤ ‖2 * (((2 : ℕ) - 1 : ℝ) : ℂ) * m η + z η‖ / (2 * ((2 : ℝ) - 1)) := by
    norm_num
    exact hlt_η.le
  have hres := hcit hq_shift hsmall
  norm_num at hres
  exact hres

/-- **Unconditional Top-of-Strip Initialization (`η_max = 6`):**
    For EVERY `n ≥ 1`, EVERY `d ≥ 1`, EVERY `G ∈ 𝒢_{n,d}`, EVERY energy `E₀ : ℝ`, and EVERY
    reference `m : ℂ` with `‖m‖ ≤ 1` (satisfied unconditionally by the semicircle principal branch
    `m_sc`), the cavity average `Q_G(E₀ + 6i)` automatically starts strictly inside the principal
    branch basin `‖Q_G(E₀ + 6i) - m‖ < ‖2 m + (E₀ + 6i)‖ / 2`. -/
public theorem regular_cavity_top_initialization {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : RegularGraph n d) (E₀ : ℝ) (m : ℂ) (hm : ‖m‖ ≤ 1) :
    let z : ℂ := (E₀ : ℂ) + (6 : ℂ) * Complex.I
    ‖cavityAvg G z - m‖ < ‖2 * m + z‖ / 2 := by
  intro z
  have hzim : z.im = 6 := by simp [z]
  have hz_ne : z.im ≠ 0 := by rw [hzim]; norm_num
  have hQ : ‖cavityAvg G z‖ ≤ 1 / 6 := by
    have h := cavityAvg_norm_le hn hd G hz_ne
    rw [hzim] at h
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 6)] using h
  have hdiff : ‖cavityAvg G z - m‖ ≤ 7 / 6 := by
    calc
      ‖cavityAvg G z - m‖ ≤ ‖cavityAvg G z‖ + ‖m‖ := norm_sub_le _ _
      _ ≤ 1 / 6 + 1 := add_le_add hQ hm
      _ = 7 / 6 := by norm_num
  have hz_norm : 6 ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hzim, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at h
    exact h
  have hs_norm : 4 ≤ ‖2 * m + z‖ := by
    have h := norm_sub_norm_le z (-(2 * m))
    have h2m : ‖-(2 * m)‖ ≤ 2 := by
      rw [norm_neg, norm_mul, Complex.norm_ofNat]
      linarith
    have hcomm : z - -(2 * m) = 2 * m + z := by ring
    rw [hcomm] at h
    linarith
  linarith

end DownwardCitardauqBootstrap

section EndToEndRegularEnsembleRigidity

/-- **Exact Transfer Bound from Cavity Defect `E_cav` & Vertex Defect `E_vert` to `m_G - m_d`:**
    For EVERY `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 2`), EVERY `z` with `0 < z.im`, and EVERY reference
    pair `(m_sc, m_d)` solving `m_sc^2 + z m_sc + 1 = 0`, `(-z - (d/(d-1)) m_sc) * m_d = 1`,
    `0 ≤ m_sc.im`, `s_sc = 2 m_sc + z ≠ 0`:
    whenever `‖Q_G(z) - m_sc‖ ≤ ‖s_sc‖ / 2`, we have the explicit deterministic transfer bound
    `‖m_G(z) - m_d‖ ≤ ‖-z - (d/(d-1)) m_sc‖⁻¹ * ((d/(d-1)) * (2 ‖E_cav‖ / ‖s_sc‖) * ‖m_G‖ + ‖E_vert‖)`. -/
public theorem regular_ensemble_stieltjes_error_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (G : RegularGraph n d) {z : ℂ} (hz : 0 < z.im) (m_sc m_d : ℂ)
    (hmsc : m_sc ^ 2 + z * m_sc + 1 = 0)
    (hmd : (-z - ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * m_sc) * m_d = 1)
    (hmsc_im : 0 ≤ m_sc.im)
    (hs_ne : 2 * m_sc + z ≠ 0)
    (hsmall : ‖cavityAvg G z - m_sc‖ ≤ ‖2 * m_sc + z‖ / 2) :
    let α : ℝ := (d : ℝ) / ((d : ℝ) - 1)
    let denom : ℂ := -z - ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * m_sc
    ‖regStieltjes G z - m_d‖ ≤
      ‖denom‖⁻¹ * (α * (2 * ‖cavityLoopError G z‖ / ‖2 * m_sc + z‖) * ‖regStieltjes G z‖
        + ‖vertexLoopError G z‖) := by
  intro α denom
  have htr := stieltjes_cavity_transfer_eq hn hd G hz m_sc m_d hmd hmsc_im
  have hden_pos : 0 < ‖denom‖ := lt_of_lt_of_le hz htr.2
  -- First bound `‖Q_G - m_sc‖ ≤ 2 ‖E_cav‖ / ‖2 m_sc + z‖` using `exact_cavity_quadratic_defect_identity`.
  have hQ_eq := exact_cavity_quadratic_defect_identity hn hd G hz.ne'
  have hkm : (((2 : ℕ) - 1 : ℝ) : ℂ) * m_sc ^ 2 + z * m_sc + 1 = 0 := by
    norm_num; exact hmsc
  have hskm : 2 * (((2 : ℕ) - 1 : ℝ) : ℂ) * m_sc + z ≠ 0 := by
    norm_num; exact hs_ne
  have hq_shift : (((2 : ℕ) - 1 : ℝ) : ℂ) * (cavityAvg G z - m_sc) ^ 2 +
      (2 * (((2 : ℕ) - 1 : ℝ) : ℂ) * m_sc + z) * (cavityAvg G z - m_sc) -
      cavityLoopError G z = 0 := by
    norm_num
    linear_combination hQ_eq - hmsc
  have hsmall' : ‖cavityAvg G z - m_sc‖ ≤
      ‖2 * (((2 : ℕ) - 1 : ℝ) : ℂ) * m_sc + z‖ / (2 * ((2 : ℝ) - 1)) := by
    norm_num; exact hsmall
  have hQ_bound : ‖cavityAvg G z - m_sc‖ ≤ 2 * ‖cavityLoopError G z‖ / ‖2 * m_sc + z‖ := by
    have hcit := (kesten_mckay_perturbed_citardauq_unconditional 2 (le_refl 2) z m_sc
      (cavityLoopError G z) hkm hskm).2 (cavityAvg G z - m_sc) hq_shift hsmall'
    norm_num at hcit
    exact hcit
  -- Take norms on the transfer identity `denom * (m_G - m_d) = α * (Q_G - m_sc) * m_G + E_vert`.
  have hα_nn : 0 ≤ α := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq : 0 < (d : ℝ) - 1 := by linarith
    exact div_nonneg (by positivity) hq.le
  have hα_norm : ‖(d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)‖ = α := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq : 0 < (d : ℝ) - 1 := by linarith
    rw [norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hnorm_prod :
      ‖denom‖ * ‖regStieltjes G z - m_d‖ ≤
        α * (2 * ‖cavityLoopError G z‖ / ‖2 * m_sc + z‖) * ‖regStieltjes G z‖
          + ‖vertexLoopError G z‖ := by
    calc
      ‖denom‖ * ‖regStieltjes G z - m_d‖
          = ‖denom * (regStieltjes G z - m_d)‖ := (norm_mul _ _).symm
      _ = ‖((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * (cavityAvg G z - m_sc) * regStieltjes G z
            + vertexLoopError G z‖ := by rw [htr.1]
      _ ≤ ‖((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * (cavityAvg G z - m_sc) * regStieltjes G z‖
            + ‖vertexLoopError G z‖ := norm_add_le _ _
      _ = α * ‖cavityAvg G z - m_sc‖ * ‖regStieltjes G z‖ + ‖vertexLoopError G z‖ := by
            rw [norm_mul, norm_mul, hα_norm]
      _ ≤ α * (2 * ‖cavityLoopError G z‖ / ‖2 * m_sc + z‖) * ‖regStieltjes G z‖
            + ‖vertexLoopError G z‖ := by
            gcongr
  rw [inv_mul_eq_div, le_div_iff₀' hden_pos]
  exact hnorm_prod

/-- **End-to-End Spectral-Edge Rigidity Directly on the Uniform Random `d`-Regular Ensemble (`M-R6`):**
    Instantiates `LoopHierarchy.probabilistic_edge_rigidity_of_loop_hierarchy` directly on the
    concrete probability space `(RegularGraph n d, uniformRegularMeasure n d)` with the scaled
    adjacency ensemble `H(G) = scaledAdj d G.1`, discharging `AEMeasurable` unconditionally and
    combining the `L^{2p}` sub-Gaussian recursive moment closure (`M-R4`) with deterministic
    edge exclusion (`ResolventWard`):
    `ℙ_{n,d} {G | ∃ k, |λ_k(A(G)/√(d-1)) - E₀| ≤ η}`
    `≤ ℙ_{n,d}(Ω_goodᶜ) + ofReal((6 * B * Ψ / (s_norm * ε))^(2p))`. -/
public theorem regular_ensemble_edge_rigidity_end_to_end
    (n d p : ℕ) [NeZero n] [Nonempty (RegularGraph n d)] (hp : 1 ≤ p)
    (E₀ η s_norm ε B Ψ : ℝ)
    (hη : 0 < η) (hs : 0 < s_norm) (hε : 0 < ε) (hB : 0 ≤ B) (hΨ : 0 ≤ Ψ)
    (m_ref : ℂ) (E_loop : RegularGraph n d → ℂ) (Ω_good : Set (RegularGraph n d))
    (C : ℕ → ℝ) (hC : ∀ r, 0 ≤ C r) (hCB : ∀ r ∈ Finset.Icc 1 (2 * p), C r ≤ B ^ r)
    (hgap : m_ref.im + ε < 1 / (2 * (n : ℝ) * η))
    (hstab : ∀ G ∈ Ω_good,
      ‖regStieltjes G (E₀ + η * Complex.I) - m_ref‖ ≤ (2 / s_norm) * ‖E_loop G‖)
    (hrec :
      open Classical in
      let X : RegularGraph n d → ℝ := fun G => if G ∈ Ω_good then ‖E_loop G‖ else 0
      uniformRegularExpectReal (fun G => X G ^ (2 * p)) ≤
        ∑ r ∈ Finset.Icc 1 (2 * p),
          C r * Ψ ^ r * uniformRegularExpectReal (fun G => X G ^ (2 * p - r))) :
    uniformRegularMeasure n d
        {G : RegularGraph n d |
          ∃ k : Fin n, |(scaledAdj_isHermitian d G.1).eigenvalues k - E₀| ≤ η} ≤
      uniformRegularMeasure n d Ω_goodᶜ
        + ENNReal.ofReal ((6 * B * Ψ / (s_norm * ε)) ^ (2 * p)) := by
  classical
  let E_masked : RegularGraph n d → ℂ := fun G => if G ∈ Ω_good then E_loop G else 0
  have hE_meas :
      AEMeasurable (fun G => ENNReal.ofReal (‖E_masked G‖ ^ (2 * p))) (uniformRegularMeasure n d) :=
    aemeasurable_uniformRegularMeasure n d _
  have hgap' : m_ref.im + ε < 1 / (2 * (Fintype.card (Fin n) : ℝ) * η) := by
    simpa [Fintype.card_fin] using hgap
  have hstab' : ∀ G ∈ Ω_good,
      ‖normalizedStieltjes (scaledAdj_isHermitian d G.1) (E₀ + η * Complex.I) - m_ref‖ ≤
        (2 / s_norm) * ‖E_masked G‖ := by
    intro G hG
    have hmask : E_masked G = E_loop G := by
      simp only [E_masked]
      rw [ite_eq_left_iff]
      intro hnG; exact absurd hG hnG
    rw [hmask]
    exact hstab G hG
  have hrig := probabilistic_edge_rigidity_of_loop_hierarchy
    (ℙ := uniformRegularMeasure n d)
    (H := fun G : RegularGraph n d => scaledAdj d G.1)
    (hH := fun G => scaledAdj_isHermitian d G.1)
    E₀ η s_norm ε hη hs hε p m_ref E_masked Ω_good hE_meas hgap' hstab'
  have hnorm_mask : ∀ G : RegularGraph n d,
      ‖E_masked G‖ = if G ∈ Ω_good then ‖E_loop G‖ else 0 := by
    intro G
    simp only [E_masked]
    split_ifs <;> simp
  have hmom := subgaussian_recursive_moment_closure_regular_lintegral
    n d p hp E_loop Ω_good B Ψ hB hΨ C hC hCB hrec
  have hlint_eq :
      ∫⁻ G, ENNReal.ofReal (‖E_masked G‖ ^ (2 * p)) ∂(uniformRegularMeasure n d) =
        ∫⁻ G, ENNReal.ofReal ((if G ∈ Ω_good then ‖E_loop G‖ else 0) ^ (2 * p))
          ∂(uniformRegularMeasure n d) := by
    refine lintegral_congr fun G => ?_
    rw [hnorm_mask G]
  have hprod_eq :
      ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p)) * ENNReal.ofReal ((3 * B * Ψ) ^ (2 * p)) =
        ENNReal.ofReal ((6 * B * Ψ / (s_norm * ε)) ^ (2 * p)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_pow]
    congr 1
    ring
  calc
    uniformRegularMeasure n d
        {G : RegularGraph n d |
          ∃ k : Fin n, |(scaledAdj_isHermitian d G.1).eigenvalues k - E₀| ≤ η}
        ≤ uniformRegularMeasure n d Ω_goodᶜ
            + ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
              * ∫⁻ G, ENNReal.ofReal (‖E_masked G‖ ^ (2 * p)) ∂(uniformRegularMeasure n d) := hrig
    _ = uniformRegularMeasure n d Ω_goodᶜ
          + ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
            * ∫⁻ G, ENNReal.ofReal ((if G ∈ Ω_good then ‖E_loop G‖ else 0) ^ (2 * p))
                ∂(uniformRegularMeasure n d) := by rw [hlint_eq]
    _ ≤ uniformRegularMeasure n d Ω_goodᶜ
          + ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
            * ENNReal.ofReal ((3 * B * Ψ) ^ (2 * p)) := by gcongr
    _ = uniformRegularMeasure n d Ω_goodᶜ
          + ENNReal.ofReal ((6 * B * Ψ / (s_norm * ε)) ^ (2 * p)) := by rw [hprod_eq]

end EndToEndRegularEnsembleRigidity

end

end MorpheusSGI21.API
