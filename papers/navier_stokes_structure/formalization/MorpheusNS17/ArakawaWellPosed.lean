-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic
public import MorpheusNS17.ArakawaEvolution

/-!
# Morpheus Paper #17 — Coupled 2D Euler–Arakawa Global Well-Posedness & `θ`-Trichotomy (`MorpheusNS17.ArakawaWellPosed`)

Upgrades the discrete periodic 2D Euler–Arakawa system on `(ZMod N)²` (for every `N ≥ 1`) from
a priori invariant conservation to complete well-posedness and sharp integrator classification:
1. Exact discrete Poisson Green isomorphism `-Δ_h : V₀ ≃ₗ[ℝ] V₀` on zero-mean fields
   `V₀ = {ω : ZMod N × ZMod N → ℝ | ∑ ω = 0}` via discrete Green's first identity and rank-nullity.
2. Global-in-time existence and uniqueness on ALL of `ℝ` of the coupled `C¹` ODE trajectory
   `dω/dt = -J_A(ψ, ω)`, `-Δ_h ψ = ω`, `∑ ψ = 0`, `ω(0) = ω₀` for every zero-mean `ω₀`,
   constructed via `ContractingWith.exists_fixedPoint'` + invariant enstrophy sphere stitching
   and proved unique by Grönwall's inequality.
3. Exact universal `θ`-method energy and enstrophy defect trichotomy for every `N ≥ 1`, `Δt > 0`,
   `θ ∈ ℝ`, and every Poisson-coupled step `(ψ₀, ω₀) ↦ (ψ₁, ω₁)`:
   `Z(ω₁) - Z(ω₀) = ((1 - 2 θ) Δt² / 2) ∑ J_A(ψ_θ, ω_θ)²` and
   `E(ψ₁, ω₁) - E(ψ₀, ω₀) = (1 - 2 θ) E(ψ₁ - ψ₀, ω₁ - ω₀)`,
   paired with an explicit Poisson-coupled Forward Euler counterexample on `(ZMod 3)²` where
   `-Δ_h ψ₀ = ω₀`, `-Δ_h ψ₁ = ω₁`, `E(ψ₀, ω₀) < E(ψ₁, ω₁)`, and `Z(ω₀) < Z(ω₁)`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped BigOperators

section GlobalODEWellPosed

variable {N : ℕ} [NeZero N]

/-- Bilinear Arakawa vector field `B_A(u, v) = -J_A(G u, v)` on `Grid2D N → ℝ`. -/
noncomputable def arakawaBilin (N : ℕ) [NeZero N] :
    (Grid2D N → ℝ) →ₗ[ℝ] (Grid2D N → ℝ) →ₗ[ℝ] (Grid2D N → ℝ) where
  toFun u :=
    { toFun := fun v p => -arakawaJ (poissonInv N u) v p
      map_add' := fun v₁ v₂ => by
        funext p; unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp; simp; ring
      map_smul' := fun c v => by
        funext p; unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp; simp; ring }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v; funext p
    change -arakawaJ (poissonInv N (u₁ + u₂)) v p =
      -arakawaJ (poissonInv N u₁) v p + -arakawaJ (poissonInv N u₂) v p
    rw [map_add]
    unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp
    simp only [Pi.add_apply]; ring
  map_smul' c u := by
    apply LinearMap.ext; intro v; funext p
    change -arakawaJ (poissonInv N (c • u)) v p = c * -arakawaJ (poissonInv N u) v p
    rw [map_smul]
    unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Autonomous quadratic Euler–Arakawa ODE right-hand side `F(ω) = -J_A(G ω, ω)`. -/
noncomputable def arakawaRHS (N : ℕ) [NeZero N] (ω : Grid2D N → ℝ) : Grid2D N → ℝ :=
  arakawaBilin N ω ω

lemma arakawaRHS_apply (N : ℕ) [NeZero N] (ω : Grid2D N → ℝ) (p : Grid2D N) :
    arakawaRHS N ω p = -arakawaJ (poissonInv N ω) ω p := rfl

private lemma arakawaBilin_norm_bound (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : Grid2D N → ℝ, ‖arakawaBilin N u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  let L : (Grid2D N → ℝ) →L[ℝ] ((Grid2D N → ℝ) →L[ℝ] (Grid2D N → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap (arakawaBilin N u)
        map_add' := fun u₁ u₂ => by
          ext v p
          show arakawaBilin N (u₁ + u₂) v p = (arakawaBilin N u₁ v + arakawaBilin N u₂ v) p
          rw [map_add]; rfl
        map_smul' := fun c u => by
          ext v p
          show arakawaBilin N (c • u) v p = (c • arakawaBilin N u v) p
          rw [map_smul]; rfl }
  refine ⟨‖L‖, norm_nonneg L, fun u v => ?_⟩
  have h1 : ‖L u v‖ ≤ ‖L u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (L u) v
  have h2 : ‖L u‖ ≤ ‖L‖ * ‖u‖ := ContinuousLinearMap.le_opNorm L u
  have hmul : ‖L u‖ * ‖v‖ ≤ (‖L‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
  exact le_trans h1 hmul

private lemma arakawaRHS_lipschitz_on_ball {C R : ℝ} (hC : 0 ≤ C)
    (hB : ∀ u v : Grid2D N → ℝ, ‖arakawaBilin N u v‖ ≤ C * ‖u‖ * ‖v‖)
    {u v : Grid2D N → ℝ} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖arakawaRHS N u - arakawaRHS N v‖ ≤ (2 * C * R) * ‖u - v‖ := by
  have hdecomp : arakawaRHS N u - arakawaRHS N v =
      arakawaBilin N (u - v) u + arakawaBilin N v (u - v) := by
    unfold arakawaRHS
    rw [map_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [hdecomp]
  have h1 := norm_add_le (arakawaBilin N (u - v) u) (arakawaBilin N v (u - v))
  have h2 := hB (u - v) u
  have h3 := hB v (u - v)
  have hnn : 0 ≤ ‖u - v‖ := norm_nonneg _
  have h2' : C * ‖u - v‖ * ‖u‖ ≤ C * ‖u - v‖ * R :=
    mul_le_mul_of_nonneg_left hu (mul_nonneg hC hnn)
  have h3' : C * ‖v‖ * ‖u - v‖ ≤ C * R * ‖u - v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hC) hnn
  linarith

private lemma arakawaRHS_continuous (N : ℕ) [NeZero N] : Continuous (arakawaRHS N) := by
  obtain ⟨C, hC, hB⟩ := arakawaBilin_norm_bound N
  rw [Metric.continuous_iff]
  intro u ε hε
  let R : ℝ := ‖u‖ + 1
  have hR : 0 < R := by linarith [norm_nonneg u]
  let L : ℝ := 2 * C * R + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min one_pos (div_pos hε hL), fun v hv => ?_⟩
  rw [dist_eq_norm] at hv ⊢
  have hv_lt1 : ‖v - u‖ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
  have hv_leR : ‖v‖ ≤ R := by
    have htri : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by simpa using norm_add_le (v - u) u
    linarith
  have hu_leR : ‖u‖ ≤ R := by linarith
  have hlip := arakawaRHS_lipschitz_on_ball hC hB hv_leR hu_leR
  have hv_ltL : ‖v - u‖ < ε / L := lt_of_lt_of_le hv (min_le_right _ _)
  have h1 : (2 * C * R) * ‖v - u‖ ≤ L * ‖v - u‖ := by
    nlinarith [norm_nonneg (v - u)]
  have h2 : L * ‖v - u‖ < ε := (lt_div_iff₀' hL).mp hv_ltL
  linarith

private lemma norm_le_sqrt_two_enstrophy (ω : Grid2D N → ℝ) :
    ‖ω‖ ≤ Real.sqrt (2 * discreteEnstrophy ω) := by
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro p
  simpa [Real.norm_eq_abs] using pointwise_abs_le_sqrt_two_enstrophy ω p

/-- Local bidirectional Picard step on `[-δ, δ]` via `ContractingWith.exists_fixedPoint'`,
preserving zero-mean and exact enstrophy `Z(ω(t)) = Z(ω₀)` for all `t ∈ [-δ, δ]`. -/
private lemma local_arakawa_ode_step {C E₀ δ : ℝ} (hC : 0 ≤ C)
    (hB : ∀ u v : Grid2D N → ℝ, ‖arakawaBilin N u v‖ ≤ C * ‖u‖ * ‖v‖)
    (hE₀ : 0 ≤ E₀) (hδ_pos : 0 < δ)
    (hδ_M : δ * (C * (E₀ + 1) ^ 2 + 1) ≤ 1 / 2)
    (hδ_L : δ * (2 * C * (E₀ + 1) + 1) ≤ 1 / 2)
    (ω₀ : Grid2D N → ℝ) (hω₀_mean : ∑ p : Grid2D N, ω₀ p = 0)
    (hω₀_norm : ‖ω₀‖ ≤ E₀) :
    ∃ ω : ℝ → Grid2D N → ℝ,
      ω 0 = ω₀ ∧
      (∀ t ∈ Icc (-δ) δ, HasDerivWithinAt ω (arakawaRHS N (ω t)) (Icc (-δ) δ) t) ∧
      (∀ t ∈ Ioo (-δ) δ, HasDerivAt ω (arakawaRHS N (ω t)) t) ∧
      (∀ t ∈ Icc (-δ) δ, ∑ p : Grid2D N, ω t p = 0) ∧
      (∀ t ∈ Icc (-δ) δ, discreteEnstrophy (ω t) = discreteEnstrophy ω₀) ∧
      (∀ t ∈ Icc (-δ) δ, ‖ω t‖ ≤ Real.sqrt (2 * discreteEnstrophy ω₀)) := by
  let V := Grid2D N → ℝ
  let I := Icc (-δ) δ
  let X := BoundedContinuousFunction I V
  let R : ℝ := E₀ + 1
  have hR_pos : 0 < R := by linarith
  let M : ℝ := C * R ^ 2 + 1
  let L : ℝ := 2 * C * R + 1
  have hM_pos : 0 < M := by positivity
  have hL_pos : 0 < L := by positivity
  let clamp : ℝ → I := fun s =>
    ⟨max (-δ) (min s δ), ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  have hclamp_mem : ∀ {s : ℝ} (hs : s ∈ I), clamp s = ⟨s, hs⟩ := by
    intro s hs
    ext; simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let u₀ : X := BoundedContinuousFunction.const I ω₀
  let S : Set X := Metric.closedBall u₀ 1
  have hS_complete : IsComplete S := Metric.isClosed_closedBall.isComplete
  let rawΦ : X → ℝ → V := fun u t => ω₀ + ∫ s in (0 : ℝ)..t, arakawaRHS N (u (clamp s))
  have hF_cont : ∀ u : X, Continuous (fun s : ℝ => arakawaRHS N (u (clamp s))) := fun u =>
    (arakawaRHS_continuous N).comp (u.continuous.comp hclamp_cont)
  have hrawΦ_cont : ∀ u : X, Continuous (rawΦ u) := fun u =>
    continuous_const.add (intervalIntegral.continuous_primitive (fun a b => (hF_cont u).intervalIntegrable a b) 0)
  let Φ : X → X := fun u =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I => rawΦ u t.1, (hrawΦ_cont u).comp continuous_subtype_val⟩
  have hnorm_in_S : ∀ u ∈ S, ∀ s : ℝ, ‖u (clamp s)‖ ≤ R := by
    intro u hu s
    have hdu : ‖u - u₀‖ ≤ 1 := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hu
    have hpt : ‖u (clamp s) - ω₀‖ ≤ 1 := le_trans ((u - u₀).norm_coe_le_norm (clamp s)) hdu
    have htri : ‖u (clamp s)‖ ≤ ‖u (clamp s) - ω₀‖ + ‖ω₀‖ := by
      simpa using norm_add_le (u (clamp s) - ω₀) ω₀
    linarith
  have hMapsTo : MapsTo Φ S S := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).mpr fun t => ?_
    change ‖(ω₀ + ∫ s in (0 : ℝ)..t.1, arakawaRHS N (u (clamp s))) - ω₀‖ ≤ 1
    rw [add_sub_cancel_left]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) t.1, ‖arakawaRHS N (u (clamp s))‖ ≤ M := by
      intro s _
      have h1 : ‖arakawaRHS N (u (clamp s))‖ ≤ C * ‖u (clamp s)‖ * ‖u (clamp s)‖ :=
        hB (u (clamp s)) (u (clamp s))
      have h2 := hnorm_in_S u hu s
      have hsq : ‖u (clamp s)‖ * ‖u (clamp s)‖ ≤ R ^ 2 := by
        nlinarith [norm_nonneg (u (clamp s))]
      have h3 : C * (‖u (clamp s)‖ * ‖u (clamp s)‖) ≤ C * R ^ 2 := mul_le_mul_of_nonneg_left hsq hC
      rw [mul_assoc] at h1
      dsimp only [M]
      linarith
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have habs_t : |t.1 - 0| ≤ δ := by
      rw [sub_zero, abs_le]; exact ⟨t.2.1, t.2.2⟩
    calc ‖∫ s in (0 : ℝ)..t.1, arakawaRHS N (u (clamp s))‖
        ≤ M * |t.1 - 0| := hint
      _ ≤ M * δ := mul_le_mul_of_nonneg_left habs_t hM_pos.le
      _ ≤ 1 / 2 := by linarith
      _ ≤ 1 := by norm_num
  have hContract : ContractingWith (1 / 2 : NNReal) (hMapsTo.restrict Φ S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (Φ u.1) (Φ v.1) ≤ (1 / 2 : ℝ) * dist u.1 v.1
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
    change ‖(ω₀ + ∫ s in (0 : ℝ)..t.1, arakawaRHS N (u.1 (clamp s))) -
      (ω₀ + ∫ s in (0 : ℝ)..t.1, arakawaRHS N (v.1 (clamp s)))‖ ≤ (1 / 2 : ℝ) * ‖u.1 - v.1‖
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hF_cont u.1).intervalIntegrable 0 t.1) ((hF_cont v.1).intervalIntegrable 0 t.1)]
    have hbd : ∀ s ∈ uIoc (0 : ℝ) t.1,
        ‖arakawaRHS N (u.1 (clamp s)) - arakawaRHS N (v.1 (clamp s))‖ ≤ L * ‖u.1 - v.1‖ := by
      intro s _
      have hlip := arakawaRHS_lipschitz_on_ball hC hB (hnorm_in_S u.1 u.2 s) (hnorm_in_S v.1 v.2 s)
      have hpt : ‖u.1 (clamp s) - v.1 (clamp s)‖ ≤ ‖u.1 - v.1‖ :=
        (u.1 - v.1).norm_coe_le_norm (clamp s)
      have hCR : 0 ≤ 2 * C * R := by positivity
      calc ‖arakawaRHS N (u.1 (clamp s)) - arakawaRHS N (v.1 (clamp s))‖
          ≤ (2 * C * R) * ‖u.1 (clamp s) - v.1 (clamp s)‖ := hlip
        _ ≤ (2 * C * R) * ‖u.1 - v.1‖ := mul_le_mul_of_nonneg_left hpt hCR
        _ ≤ L * ‖u.1 - v.1‖ := by nlinarith [norm_nonneg (u.1 - v.1)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have habs_t : |t.1 - 0| ≤ δ := by
      rw [sub_zero, abs_le]; exact ⟨t.2.1, t.2.2⟩
    calc ‖∫ s in (0 : ℝ)..t.1, (arakawaRHS N (u.1 (clamp s)) - arakawaRHS N (v.1 (clamp s)))‖
        ≤ (L * ‖u.1 - v.1‖) * |t.1 - 0| := hint
      _ ≤ (L * ‖u.1 - v.1‖) * δ := mul_le_mul_of_nonneg_left habs_t (mul_nonneg hL_pos.le (norm_nonneg _))
      _ = (δ * L) * ‖u.1 - v.1‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖u.1 - v.1‖ := mul_le_mul_of_nonneg_right hδ_L (norm_nonneg _)
  have hu₀_mem : u₀ ∈ S := Metric.mem_closedBall_self (by norm_num)
  obtain ⟨uStar, huStar_mem, huStar_fix, -, -⟩ :=
    hContract.exists_fixedPoint' hS_complete hMapsTo hu₀_mem (edist_ne_top u₀ (Φ u₀))
  let ω : ℝ → V := fun t => rawΦ uStar t
  have hω_eq_uStar : ∀ (t : ℝ) (ht : t ∈ I), ω t = uStar ⟨t, ht⟩ := by
    intro t ht
    exact congrArg (fun f : X => f ⟨t, ht⟩) huStar_fix
  have hω_0 : ω 0 = ω₀ := by
    dsimp only [ω, rawΦ]; simp
  have hω_deriv_all : ∀ t : ℝ, HasDerivAt ω (arakawaRHS N (uStar (clamp t))) t := by
    intro t
    have hftc := intervalIntegral.integral_hasDerivAt_right
      ((hF_cont uStar).intervalIntegrable 0 t)
      ((hF_cont uStar).stronglyMeasurableAtFilter volume (nhds t))
      (hF_cont uStar).continuousAt
    simpa [ω, rawΦ] using hftc.const_add ω₀
  have hω_deriv_Icc : ∀ t ∈ I, HasDerivWithinAt ω (arakawaRHS N (ω t)) I t := by
    intro t ht
    have hd := (hω_deriv_all t).hasDerivWithinAt (s := I)
    rwa [hclamp_mem ht, ← hω_eq_uStar t ht] at hd
  have hω_deriv_Ioo : ∀ t ∈ Ioo (-δ) δ, HasDerivAt ω (arakawaRHS N (ω t)) t := by
    intro t ht
    have htI : t ∈ I := Ioo_subset_Icc_self ht
    have hd := hω_deriv_all t
    rwa [hclamp_mem htI, ← hω_eq_uStar t htI] at hd
  have hcoord_deriv : ∀ t ∈ I, ∀ p : Grid2D N,
      HasDerivWithinAt (fun s => ω s p) (arakawaRHS N (ω t) p) I t := by
    intro t ht p
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid2D N => ℝ) p).hasFDerivAt.comp_hasDerivWithinAt
      t (hω_deriv_Icc t ht))
  have hmean : ∀ t ∈ I, ∑ p : Grid2D N, ω t p = 0 := by
    have hconst : ∀ t ∈ I, (∑ p : Grid2D N, ω t p) = ∑ p : Grid2D N, ω 0 p := by
      have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
      intro t ht
      refine Convex.is_const_of_fderivWithin_eq_zero (f := fun r : ℝ => ∑ p : Grid2D N, ω r p)
        (convex_Icc (-δ) δ)
        (fun s hs => (HasDerivWithinAt.fun_sum (fun p (_ : p ∈ Finset.univ) => hcoord_deriv s hs p)).differentiableWithinAt)
        (fun s hs => ?_) ht h0I
      have hd := HasDerivWithinAt.fun_sum (fun p (_ : p ∈ Finset.univ) => hcoord_deriv s hs p)
      have hzero : ∑ p : Grid2D N, arakawaRHS N (ω s) p = 0 := by
        simp_rw [arakawaRHS_apply]
        rw [Finset.sum_neg_distrib, arakawa_sum_zero, neg_zero]
      rw [hzero] at hd
      have huniq : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc (by linarith) s hs
      rw [hd.hasFDerivWithinAt.fderivWithin huniq]
      ext; simp
    intro t ht
    rw [hconst t ht, hω_0, hω₀_mean]
  have hZ : ∀ t ∈ I, discreteEnstrophy (ω t) = discreteEnstrophy ω₀ := by
    have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hconst : ∀ t ∈ I, discreteEnstrophy (ω t) = discreteEnstrophy (ω 0) := by
      intro t ht
      have hdiff_s : ∀ s ∈ I, HasDerivWithinAt (fun r => discreteEnstrophy (ω r)) 0 I s := by
        intro s hs
        have hterm : ∀ p ∈ (Finset.univ : Finset (Grid2D N)),
            HasDerivWithinAt (fun r => (ω r p) ^ 2) (2 * ω s p * arakawaRHS N (ω s) p) I s :=
          fun p _ => by simpa [pow_one] using (hcoord_deriv s hs p).fun_pow 2
        have hsum_d := (HasDerivWithinAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
        have hzero : (1 / 2 : ℝ) * ∑ p : Grid2D N, 2 * ω s p * arakawaRHS N (ω s) p = 0 := by
          have horth := (arakawa_jacobian_antisymm_energy_enstrophy N (poissonInv N (ω s)) (ω s)).2.2
          have hrew : ∑ p : Grid2D N, 2 * ω s p * arakawaRHS N (ω s) p =
              -2 * ∑ p : Grid2D N, ω s p * arakawaJ (poissonInv N (ω s)) (ω s) p := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by
              rw [arakawaRHS_apply]; ring
          rw [hrew, horth]; ring
        rw [hzero] at hsum_d
        exact hsum_d
      refine Convex.is_const_of_fderivWithin_eq_zero (f := fun r : ℝ => discreteEnstrophy (ω r))
        (convex_Icc (-δ) δ)
        (fun s hs => (hdiff_s s hs).differentiableWithinAt)
        (fun s hs => ?_) ht h0I
      have huniq : UniqueDiffWithinAt ℝ I s := uniqueDiffOn_Icc (by linarith) s hs
      rw [(hdiff_s s hs).hasFDerivWithinAt.fderivWithin huniq]
      ext; simp
    intro t ht
    rw [hconst t ht, hω_0]
  refine ⟨ω, hω_0, hω_deriv_Icc, hω_deriv_Ioo, hmean, hZ, fun t ht => ?_⟩
  rw [← hZ t ht]
  exact norm_le_sqrt_two_enstrophy (ω t)

/-- Grönwall uniqueness on a compact interval `[a, b]` (both forward from `a` and backward from `b`)
for any two `C¹` solutions of `ω' = arakawaRHS N ω`. -/
private lemma arakawa_ode_unique_on_Icc {a b : ℝ} (hab : a ≤ b)
    {ω₁ ω₂ : ℝ → Grid2D N → ℝ}
    (h1 : ∀ t ∈ Icc a b, HasDerivWithinAt ω₁ (arakawaRHS N (ω₁ t)) (Icc a b) t)
    (h2 : ∀ t ∈ Icc a b, HasDerivWithinAt ω₂ (arakawaRHS N (ω₂ t)) (Icc a b) t) :
    (ω₁ a = ω₂ a → ∀ t ∈ Icc a b, ω₁ t = ω₂ t) ∧
    (ω₁ b = ω₂ b → ∀ t ∈ Icc a b, ω₁ t = ω₂ t) := by
  obtain ⟨C, hC, hB⟩ := arakawaBilin_norm_bound N
  have hc1 : ContinuousOn ω₁ (Icc a b) := fun t ht => (h1 t ht).continuousWithinAt
  have hc2 : ContinuousOn ω₂ (Icc a b) := fun t ht => (h2 t ht).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  let R : ℝ := max (max M₁ M₂) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let K : ℝ := 2 * (Fintype.card (Grid2D N) : ℝ) * (2 * C * R)
  have hK_nn : 0 ≤ K := by positivity
  let D : ℝ → ℝ := fun t => ∑ p : Grid2D N, (ω₁ t p - ω₂ t p) ^ 2
  have hD_nn : ∀ t, 0 ≤ D t := fun t => Finset.sum_nonneg fun p _ => sq_nonneg _
  have hD_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt D
        (∑ p : Grid2D N, 2 * (ω₁ t p - ω₂ t p) * (arakawaRHS N (ω₁ t) p - arakawaRHS N (ω₂ t) p))
        (Icc a b) t := by
    intro t ht
    refine HasDerivWithinAt.fun_sum fun p _ => ?_
    have hp1 : HasDerivWithinAt (fun s => ω₁ s p) (arakawaRHS N (ω₁ t) p) (Icc a b) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid2D N => ℝ) p).hasFDerivAt.comp_hasDerivWithinAt t (h1 t ht)
    have hp2 : HasDerivWithinAt (fun s => ω₂ s p) (arakawaRHS N (ω₂ t) p) (Icc a b) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid2D N => ℝ) p).hasFDerivAt.comp_hasDerivWithinAt t (h2 t ht)
    simpa [pow_one] using (hp1.sub hp2).fun_pow 2
  have hD_bound : ∀ t ∈ Icc a b,
      |∑ p : Grid2D N, 2 * (ω₁ t p - ω₂ t p) * (arakawaRHS N (ω₁ t) p - arakawaRHS N (ω₂ t) p)| ≤
        K * D t := by
    intro t ht
    have hlip := arakawaRHS_lipschitz_on_ball (R := R) hC hB
      (le_trans (hM₁ t ht) (le_trans (le_max_left M₁ M₂) (le_max_left _ 0)))
      (le_trans (hM₂ t ht) (le_trans (le_max_right M₁ M₂) (le_max_left _ 0)))
    have hnorm_sq : ‖ω₁ t - ω₂ t‖ ^ 2 ≤ D t := by
      have hle : ‖ω₁ t - ω₂ t‖ ≤ Real.sqrt (D t) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro p
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun q _ => sq_nonneg _) (Finset.mem_univ p))
      calc ‖ω₁ t - ω₂ t‖ ^ 2 ≤ (Real.sqrt (D t)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = D t := Real.sq_sqrt (hD_nn t)
    calc |∑ p : Grid2D N, 2 * (ω₁ t p - ω₂ t p) * (arakawaRHS N (ω₁ t) p - arakawaRHS N (ω₂ t) p)|
        ≤ ∑ p : Grid2D N, |2 * (ω₁ t p - ω₂ t p) * (arakawaRHS N (ω₁ t) p - arakawaRHS N (ω₂ t) p)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p : Grid2D N, 2 * (2 * C * R) * D t := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have h1p : |ω₁ t p - ω₂ t p| ≤ ‖ω₁ t - ω₂ t‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (ω₁ t - ω₂ t) p
          have h2p : |arakawaRHS N (ω₁ t) p - arakawaRHS N (ω₂ t) p| ≤
              (2 * C * R) * ‖ω₁ t - ω₂ t‖ :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (arakawaRHS N (ω₁ t) - arakawaRHS N (ω₂ t)) p) hlip
          have hprod : |ω₁ t p - ω₂ t p| * |arakawaRHS N (ω₁ t) p - arakawaRHS N (ω₂ t) p| ≤
              (2 * C * R) * ‖ω₁ t - ω₂ t‖ ^ 2 := by
            have := mul_le_mul h1p h2p (abs_nonneg _) (norm_nonneg _)
            linarith
          have hCR : 0 ≤ 2 * C * R := by positivity
          nlinarith
      _ = K * D t := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, K]; ring
  have hD_zero_eq : ∀ t, D t = 0 → ω₁ t = ω₂ t := by
    intro t h0
    funext p
    have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg _).mp h0 p (Finset.mem_univ p)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)
  constructor
  · intro ha t ht
    by_cases hlt : a < b
    · let g : ℝ → ℝ := fun s => Real.exp (-(K * s)) * D s
      have hg_deriv : ∀ s ∈ Icc a b,
          HasDerivWithinAt g
            (Real.exp (-(K * s)) *
              ((∑ p : Grid2D N, 2 * (ω₁ s p - ω₂ s p) * (arakawaRHS N (ω₁ s) p - arakawaRHS N (ω₂ s) p)) -
                K * D s)) (Icc a b) s := by
        intro s hs
        have he : HasDerivWithinAt (fun r => Real.exp (-(K * r))) (-K * Real.exp (-(K * s))) (Icc a b) s := by
          have h1 : HasDerivAt (fun r : ℝ => -(K * r)) (-K) s := by
            simpa using ((hasDerivAt_id s).const_mul K).fun_neg
          have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(K * r))) (Real.exp (-(K * s)) * (-K)) s :=
            h1.exp
          convert h2.hasDerivWithinAt (s := Icc a b) using 1; ring
        have hmul := he.mul (hD_deriv s hs)
        convert hmul using 1; ring
      have hg_anti : AntitoneOn g (Icc a b) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (fun s hs => (hg_deriv s hs).continuousWithinAt)
          (fun s hs =>
            ((hg_deriv s (interior_subset hs)).hasDerivAt
              (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        have hs' : s ∈ Icc a b := interior_subset hs
        have hd_at := (hg_deriv s hs').hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
        rw [hd_at.deriv]
        have hle := (abs_le.mp (hD_bound s hs')).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hga : g a = 0 := by simp [g, D, ha]
      have hgt_le : g t ≤ 0 := hga ▸ hg_anti ⟨le_rfl, hab⟩ ht ht.1
      have hgt_nn : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (hD_nn t)
      have hgt0 : g t = 0 := le_antisymm hgt_le hgt_nn
      exact hD_zero_eq t ((mul_eq_zero.mp hgt0).resolve_left (ne_of_gt (Real.exp_pos _)))
    · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
      have hta : t = a := le_antisymm (heq ▸ ht.2) ht.1
      rw [hta, ha]
  · intro hb t ht
    by_cases hlt : a < b
    · let g : ℝ → ℝ := fun s => Real.exp (K * s) * D s
      have hg_deriv : ∀ s ∈ Icc a b,
          HasDerivWithinAt g
            (Real.exp (K * s) *
              ((∑ p : Grid2D N, 2 * (ω₁ s p - ω₂ s p) * (arakawaRHS N (ω₁ s) p - arakawaRHS N (ω₂ s) p)) +
                K * D s)) (Icc a b) s := by
        intro s hs
        have he : HasDerivWithinAt (fun r => Real.exp (K * r)) (K * Real.exp (K * s)) (Icc a b) s := by
          have h1 : HasDerivAt (fun r : ℝ => K * r) K s := by
            simpa using (hasDerivAt_id s).const_mul K
          have h2 : HasDerivAt (fun r : ℝ => Real.exp (K * r)) (Real.exp (K * s) * K) s :=
            h1.exp
          convert h2.hasDerivWithinAt (s := Icc a b) using 1; ring
        have hmul := he.mul (hD_deriv s hs)
        convert hmul using 1; ring
      have hg_mono : MonotoneOn g (Icc a b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun s hs => (hg_deriv s hs).continuousWithinAt)
          (fun s hs =>
            ((hg_deriv s (interior_subset hs)).hasDerivAt
              (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => ?_)
        have hs' : s ∈ Icc a b := interior_subset hs
        have hd_at := (hg_deriv s hs').hasDerivAt (mem_interior_iff_mem_nhds.mp hs)
        rw [hd_at.deriv]
        have hge := (abs_le.mp (hD_bound s hs')).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hgb : g b = 0 := by simp [g, D, hb]
      have hgt_le : g t ≤ 0 := hgb ▸ hg_mono ht ⟨hab, le_rfl⟩ ht.2
      have hgt_nn : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (hD_nn t)
      have hgt0 : g t = 0 := le_antisymm hgt_le hgt_nn
      exact hD_zero_eq t ((mul_eq_zero.mp hgt0).resolve_left (ne_of_gt (Real.exp_pos _)))
    · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
      have htb : t = b := le_antisymm ht.2 (heq ▸ ht.1)
      rw [htb, hb]

/-- Global-in-time existence and uniqueness on ALL of `ℝ` of the coupled discrete 2D
Euler–Arakawa ODE `dω/dt = -J_A(ψ, ω)`, `-Δ_h ψ = ω`, `∑ ψ = 0`, `ω(0) = ω₀` for every
`N ≥ 1` and every zero-mean initial vorticity `ω₀`. -/
theorem arakawa_continuous_ode_global_wellposed {N : ℕ} [NeZero N]
    (ω₀ : Grid2D N → ℝ) (hω₀_mean : ∑ p : Grid2D N, ω₀ p = 0) :
    (∃ ψ ψ' ω : ℝ → Grid2D N → ℝ,
      ω 0 = ω₀ ∧
      (∀ t : ℝ, ∑ p : Grid2D N, ψ t p = 0) ∧
      (∀ t p, -laplacian2D (ψ t) p = ω t p) ∧
      (∀ t p, HasDerivAt (fun s => ψ s p) (ψ' t p) t) ∧
      (∀ t p, HasDerivAt (fun s => ω s p) (-arakawaJ (ψ t) (ω t) p) t)) ∧
    (∀ ψ₁ ω₁ ψ₂ ω₂ : ℝ → Grid2D N → ℝ,
      ω₁ 0 = ω₀ → ω₂ 0 = ω₀ →
      (∀ t p, -laplacian2D (ψ₁ t) p = ω₁ t p) →
      (∀ t p, -laplacian2D (ψ₂ t) p = ω₂ t p) →
      (∀ t p, HasDerivAt (fun s => ω₁ s p) (-arakawaJ (ψ₁ t) (ω₁ t) p) t) →
      (∀ t p, HasDerivAt (fun s => ω₂ s p) (-arakawaJ (ψ₂ t) (ω₂ t) p) t) →
      ∀ t p, ω₁ t p = ω₂ t p) := by
  obtain ⟨C, hC, hB⟩ := arakawaBilin_norm_bound N
  let E₀ : ℝ := Real.sqrt (2 * discreteEnstrophy ω₀)
  have hE₀ : 0 ≤ E₀ := Real.sqrt_nonneg _
  let M : ℝ := C * (E₀ + 1) ^ 2 + 1
  let L : ℝ := 2 * C * (E₀ + 1) + 1
  have hM : 0 < M := by positivity
  have hL : 0 < L := by positivity
  let δ : ℝ := min (1 / (2 * M)) (1 / (2 * L))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_M : δ * M ≤ 1 / 2 := by
    calc δ * M ≤ (1 / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM.le
      _ = 1 / 2 := by field_simp [ne_of_gt hM]
  have hδ_L : δ * L ≤ 1 / 2 := by
    calc δ * L ≤ (1 / (2 * L)) * L := mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le
      _ = 1 / 2 := by field_simp [ne_of_gt hL]
  let h : ℝ := δ / 2
  have hh_def : h = δ / 2 := rfl
  have hh_pos : 0 < h := by linarith
  -- Invariant-preserving state type on the sphere `Z = Z(ω₀)` and zero mean.
  let State := { v : Grid2D N → ℝ // (∑ p, v p = 0) ∧ discreteEnstrophy v = discreteEnstrophy ω₀ }
  let stepLocal : (s : State) →
      { f : ℝ → Grid2D N → ℝ //
        f 0 = s.1 ∧
        (∀ t ∈ Icc (-δ) δ, HasDerivWithinAt f (arakawaRHS N (f t)) (Icc (-δ) δ) t) ∧
        (∀ t ∈ Ioo (-δ) δ, HasDerivAt f (arakawaRHS N (f t)) t) ∧
        (∀ t ∈ Icc (-δ) δ, ∑ p : Grid2D N, f t p = 0) ∧
        (∀ t ∈ Icc (-δ) δ, discreteEnstrophy (f t) = discreteEnstrophy ω₀) } :=
    fun s =>
      let hs_norm : ‖s.1‖ ≤ E₀ := by
        have h1 := norm_le_sqrt_two_enstrophy s.1
        rw [s.2.2] at h1; exact h1
      let hex := local_arakawa_ode_step hC hB hE₀ hδ hδ_M hδ_L s.1 s.2.1 hs_norm
      ⟨Classical.choose hex,
        (Classical.choose_spec hex).1,
        (Classical.choose_spec hex).2.1,
        (Classical.choose_spec hex).2.2.1,
        (Classical.choose_spec hex).2.2.2.1,
        fun t ht => (Classical.choose_spec hex).2.2.2.2.1 t ht |>.trans s.2.2⟩
  let advPos : State → State := fun s =>
    let f := stepLocal s
    have hhI : h ∈ Icc (-δ) δ := ⟨by linarith [hh_def], by linarith [hh_def]⟩
    ⟨f.1 h, f.2.2.2.2.1 h hhI, f.2.2.2.2.2 h hhI⟩
  let advNeg : State → State := fun s =>
    let f := stepLocal s
    have hhI : -h ∈ Icc (-δ) δ := ⟨by linarith [hh_def], by linarith [hh_def]⟩
    ⟨f.1 (-h), f.2.2.2.2.1 (-h) hhI, f.2.2.2.2.2 (-h) hhI⟩
  let s₀ : State := ⟨ω₀, hω₀_mean, rfl⟩
  let stateAt : ℤ → State
    | Int.ofNat n => advPos^[n] s₀
    | Int.negSucc n => advNeg^[n + 1] s₀
  -- Consistency: `advPos (advNeg s) = s` by Grönwall uniqueness!
  have hstep_bwd_fwd : ∀ s : State, advPos (advNeg s) = s := by
    intro s
    let f := stepLocal s
    let g := stepLocal (advNeg s)
    let fShift : ℝ → Grid2D N → ℝ := fun t => f.1 (t - h)
    have hfShift_d : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt fShift (arakawaRHS N (fShift t)) (Icc 0 h) t := by
      intro t ht
      have hth : t - h ∈ Icc (-δ) δ := ⟨by linarith [ht.1, hh_def], by linarith [ht.2, hh_def]⟩
      have hd1 := f.2.2.1 (t - h) hth
      have hmap : MapsTo (fun r : ℝ => r - h) (Icc (0 : ℝ) h) (Icc (-δ) δ) :=
        fun r hr => ⟨by linarith [hr.1, hh_def], by linarith [hr.2, hh_def]⟩
      simpa [fShift, Function.comp_def] using hd1.scomp t ((hasDerivAt_id' t).sub_const h).hasDerivWithinAt hmap
    have hg_d : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt g.1 (arakawaRHS N (g.1 t)) (Icc 0 h) t := by
      intro t ht
      exact (g.2.2.1 t ⟨by linarith [ht.1, hh_def], by linarith [ht.2, hh_def]⟩).mono
        (fun r hr => ⟨by linarith [hr.1, hh_def], by linarith [hr.2, hh_def]⟩)
    have h0eq : fShift 0 = g.1 0 := by
      dsimp only [fShift]; rw [zero_sub, g.2.1]
    have heq := (arakawa_ode_unique_on_Icc hh_pos.le hfShift_d hg_d).1 h0eq h ⟨hh_pos.le, le_rfl⟩
    apply Subtype.ext
    change g.1 h = s.1
    rw [← heq]
    dsimp only [fShift]; rw [sub_self]; exact f.2.1
  have hstate_succ : ∀ k : ℤ, stateAt (k + 1) = advPos (stateAt k) := by
    intro k
    cases k with
    | ofNat n =>
      change advPos^[n + 1] s₀ = advPos (advPos^[n] s₀)
      exact Function.iterate_succ_apply' advPos n s₀
    | negSucc n =>
      cases n with
      | zero =>
        change s₀ = advPos (advNeg s₀)
        exact (hstep_bwd_fwd s₀).symm
      | succ m =>
        have hidx : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
        rw [hidx]
        change advNeg^[m + 1] s₀ = advPos (advNeg^[m + 2] s₀)
        rw [Function.iterate_succ_apply' advNeg (m + 1) s₀]
        exact (hstep_bwd_fwd (advNeg^[m + 1] s₀)).symm
  -- Adjacent local charts agree on their entire overlap!
  have hoverlap : ∀ (k : ℤ) (t : ℝ), (k : ℝ) * h - h ≤ t → t ≤ (k : ℝ) * h + δ →
      (stepLocal (stateAt (k + 1))).1 (t - ((k + 1 : ℤ) : ℝ) * h) =
        (stepLocal (stateAt k)).1 (t - (k : ℝ) * h) := by
    intro k t ht1 ht2
    let fk := stepLocal (stateAt k)
    let fk1 := stepLocal (stateAt (k + 1))
    let f1 : ℝ → Grid2D N → ℝ := fun r => fk1.1 (r - ((k + 1 : ℤ) : ℝ) * h)
    let f2 : ℝ → Grid2D N → ℝ := fun r => fk.1 (r - (k : ℝ) * h)
    let a : ℝ := (k : ℝ) * h - h
    let b : ℝ := (k : ℝ) * h + δ
    have hab : a ≤ b := by dsimp only [a, b]; linarith [hh_def]
    have hf1_d : ∀ r ∈ Icc a b, HasDerivWithinAt f1 (arakawaRHS N (f1 r)) (Icc a b) r := by
      intro r hr
      have hr' : r - ((k + 1 : ℤ) : ℝ) * h ∈ Icc (-δ) δ := by
        push_cast; dsimp only [a, b] at hr; constructor <;> linarith [hr.1, hr.2, hh_def]
      have hmap : MapsTo (fun s : ℝ => s - ((k + 1 : ℤ) : ℝ) * h) (Icc a b) (Icc (-δ) δ) := by
        intro s hs; push_cast; dsimp only [a, b] at hs; constructor <;> linarith [hs.1, hs.2, hh_def]
      simpa [f1, Function.comp_def] using (fk1.2.2.1 _ hr').scomp r ((hasDerivAt_id' r).sub_const _).hasDerivWithinAt hmap
    have hf2_d : ∀ r ∈ Icc a b, HasDerivWithinAt f2 (arakawaRHS N (f2 r)) (Icc a b) r := by
      intro r hr
      have hr' : r - (k : ℝ) * h ∈ Icc (-δ) δ := by
        dsimp only [a, b] at hr; constructor <;> linarith [hr.1, hr.2, hh_def]
      have hmap : MapsTo (fun s : ℝ => s - (k : ℝ) * h) (Icc a b) (Icc (-δ) δ) := by
        intro s hs; dsimp only [a, b] at hs; constructor <;> linarith [hs.1, hs.2, hh_def]
      simpa [f2, Function.comp_def] using (fk.2.2.1 _ hr').scomp r ((hasDerivAt_id' r).sub_const _).hasDerivWithinAt hmap
    let m : ℝ := ((k + 1 : ℤ) : ℝ) * h
    have hm_eq : f1 m = f2 m := by
      dsimp only [f1, f2, m]
      rw [sub_self, fk1.2.1]
      have hsub : ((k + 1 : ℤ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
      rw [hsub, hstate_succ k]
    have hmI : m ∈ Icc a b := by
      dsimp only [m, a, b]; push_cast; constructor <;> linarith [hh_def]
    by_cases htm : t ≤ m
    · have h1m := fun r (hr : r ∈ Icc a m) => (hf1_d r ⟨hr.1, le_trans hr.2 hmI.2⟩).mono (Icc_subset_Icc_right hmI.2)
      have h2m := fun r (hr : r ∈ Icc a m) => (hf2_d r ⟨hr.1, le_trans hr.2 hmI.2⟩).mono (Icc_subset_Icc_right hmI.2)
      exact (arakawa_ode_unique_on_Icc hmI.1 h1m h2m).2 hm_eq t ⟨ht1, htm⟩
    · have hmt : m ≤ t := le_of_not_ge htm
      have h1m := fun r (hr : r ∈ Icc m b) => (hf1_d r ⟨le_trans hmI.1 hr.1, hr.2⟩).mono (Icc_subset_Icc_left hmI.1)
      have h2m := fun r (hr : r ∈ Icc m b) => (hf2_d r ⟨le_trans hmI.1 hr.1, hr.2⟩).mono (Icc_subset_Icc_left hmI.1)
      exact (arakawa_ode_unique_on_Icc hmI.2 h1m h2m).1 hm_eq t ⟨hmt, ht2⟩
  -- Global stitched trajectory `ω(t)` defined on all of `ℝ`!
  let ω : ℝ → Grid2D N → ℝ := fun t =>
    let k : ℤ := ⌊t / h⌋
    (stepLocal (stateAt k)).1 (t - (k : ℝ) * h)
  have hω_local_eq : ∀ (k : ℤ) (r : ℝ), (k : ℝ) * h - h < r → r < (k : ℝ) * h + δ →
      ω r = (stepLocal (stateAt k)).1 (r - (k : ℝ) * h) := by
    intro k r hr1 hr2
    let j : ℤ := ⌊r / h⌋
    have hj_le : (j : ℝ) * h ≤ r := by
      have := Int.floor_le (r / h)
      exact (le_div_iff₀ hh_pos).mp this
    have hj_lt : r < ((j : ℝ) + 1) * h := by
      have := Int.lt_floor_add_one (r / h)
      exact (div_lt_iff₀ hh_pos).mp this
    have hkj : j = k - 1 ∨ j = k ∨ j = k + 1 := by
      have hlo : (k : ℝ) - 2 < (j : ℝ) := by nlinarith [hh_def]
      have hhi : (j : ℝ) < (k : ℝ) + 2 := by nlinarith [hh_def]
      have hloZ : k - 2 < j := by exact_mod_cast hlo
      have hhiZ : j < k + 2 := by exact_mod_cast hhi
      omega
    change (stepLocal (stateAt j)).1 (r - (j : ℝ) * h) = (stepLocal (stateAt k)).1 (r - (k : ℝ) * h)
    rcases hkj with h1 | h1 | h1
    · rw [h1]
      rw [h1] at hj_lt
      have hlo1 : ((k - 1 : ℤ) : ℝ) * h - h ≤ r := by push_cast; linarith [hh_def]
      have hhi1 : r ≤ ((k - 1 : ℤ) : ℝ) * h + δ := by push_cast at hj_lt ⊢; linarith [hh_def, hj_lt]
      have hrew := hoverlap (k - 1) r hlo1 hhi1
      have hk1 : (k - 1 : ℤ) + 1 = k := by omega
      rw [hk1] at hrew
      exact hrew.symm
    · rw [h1]
    · rw [h1]; exact hoverlap k r hr1.le hr2.le
  have hω_0 : ω 0 = ω₀ := by
    have h0 := hω_local_eq 0 0 (by simp; linarith) (by simp; linarith)
    rw [h0]; simp [stateAt, s₀, (stepLocal s₀).2.1]
  have hω_mean : ∀ t : ℝ, ∑ p : Grid2D N, ω t p = 0 := by
    intro t
    let k : ℤ := ⌊t / h⌋
    have hk1 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hk2 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    exact (stepLocal (stateAt k)).2.2.2.2.1 (t - (k : ℝ) * h) ⟨by linarith [hh_def], by linarith [hh_def]⟩
  have hω_deriv : ∀ t : ℝ, HasDerivAt ω (arakawaRHS N (ω t)) t := by
    intro t
    let k : ℤ := ⌊t / h⌋
    have hk1 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp (Int.floor_le (t / h))
    have hk2 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp (Int.lt_floor_add_one (t / h))
    have hmem : t ∈ Ioo ((k : ℝ) * h - h) ((k : ℝ) * h + δ) := ⟨by linarith [hh_def], by linarith [hh_def]⟩
    have hev : ω =ᶠ[nhds t] fun r => (stepLocal (stateAt k)).1 (r - (k : ℝ) * h) := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with r hr
      exact hω_local_eq k r hr.1 hr.2
    have hsub_d : HasDerivAt (fun r : ℝ => r - (k : ℝ) * h) 1 t :=
      (hasDerivAt_id' t).sub_const ((k : ℝ) * h)
    have hloc := HasDerivAt.scomp t
      ((stepLocal (stateAt k)).2.2.2.1 (t - (k : ℝ) * h) ⟨by linarith [hh_def], by linarith [hh_def]⟩) hsub_d
    have hloc' : HasDerivAt (fun r => (stepLocal (stateAt k)).1 (r - (k : ℝ) * h))
        (arakawaRHS N ((stepLocal (stateAt k)).1 (t - (k : ℝ) * h))) t := by
      simpa [Function.comp_def] using hloc
    have hd : HasDerivAt ω (arakawaRHS N ((stepLocal (stateAt k)).1 (t - (k : ℝ) * h))) t :=
      hloc'.congr_of_eventuallyEq hev
    rwa [← hω_local_eq k t hmem.1 hmem.2] at hd
  let ψ : ℝ → Grid2D N → ℝ := fun t => poissonInv N (ω t)
  let ψ' : ℝ → Grid2D N → ℝ := fun t => poissonInv N (arakawaRHS N (ω t))
  have hψ_deriv_vec : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t =>
    (LinearMap.toContinuousLinearMap (poissonInv N)).hasFDerivAt.comp_hasDerivAt t (hω_deriv t)
  refine ⟨⟨ψ, ψ', ω, hω_0, fun t => poissonInv_sum_zero (ω t),
    fun t p => negLap_poissonInv (hω_mean t) p, ?_, ?_⟩, ?_⟩
  · intro t p
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid2D N => ℝ) p).hasFDerivAt.comp_hasDerivAt
        t (hψ_deriv_vec t)
  · intro t p
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid2D N => ℝ) p).hasFDerivAt.comp_hasDerivAt
      t (hω_deriv t)
    have hval : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Grid2D N => ℝ) p) (arakawaRHS N (ω t)) =
        -arakawaJ (ψ t) (ω t) p := arakawaRHS_apply N (ω t) p
    rw [hval] at hd
    exact hd
  · -- Global uniqueness of ANY two coupled `C¹` trajectories on all of `ℝ`!
    have hasDerivAt_grid : ∀ {f : ℝ → Grid2D N → ℝ} {f' : Grid2D N → ℝ} {s : ℝ},
        (∀ q : Grid2D N, HasDerivAt (fun r => f r q) (f' q) s) → HasDerivAt f f' s := by
      intro f f' s hcoord
      rw [hasDerivAt_iff_hasFDerivAt]
      have hf : HasFDerivAt f (ContinuousLinearMap.pi fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (f' q)) s :=
        hasFDerivAt_pi.mpr fun q => (hcoord q).hasFDerivAt
      convert hf using 1
      ext x
      simp
    intro ψ₁ ω₁ ψ₂ ω₂ h01 h02 hp1 hp2 hd1 hd2 t p
    have hvec1 : ∀ s : ℝ, HasDerivAt ω₁ (arakawaRHS N (ω₁ s)) s := by
      intro s
      apply hasDerivAt_grid
      intro q
      have hmean1 : ∑ r : Grid2D N, ω₁ s r = 0 := by
        have : ∑ r : Grid2D N, ω₁ s r = ∑ r : Grid2D N, (-laplacian2D (ψ₁ s) r) :=
          Finset.sum_congr rfl fun r _ => (hp1 s r).symm
        rw [this, negLap_sum_zero]
      have hJeq := congrFun (arakawaJ_eq_of_negLap_eq (hp1 s) (negLap_poissonInv hmean1)) q
      have hgoal : -arakawaJ (ψ₁ s) (ω₁ s) q = arakawaRHS N (ω₁ s) q := by
        rw [arakawaRHS_apply, hJeq]
      rw [← hgoal]
      exact hd1 s q
    have hvec2 : ∀ s : ℝ, HasDerivAt ω₂ (arakawaRHS N (ω₂ s)) s := by
      intro s
      apply hasDerivAt_grid
      intro q
      have hmean2 : ∑ r : Grid2D N, ω₂ s r = 0 := by
        have : ∑ r : Grid2D N, ω₂ s r = ∑ r : Grid2D N, (-laplacian2D (ψ₂ s) r) :=
          Finset.sum_congr rfl fun r _ => (hp2 s r).symm
        rw [this, negLap_sum_zero]
      have hJeq := congrFun (arakawaJ_eq_of_negLap_eq (hp2 s) (negLap_poissonInv hmean2)) q
      have hgoal : -arakawaJ (ψ₂ s) (ω₂ s) q = arakawaRHS N (ω₂ s) q := by
        rw [arakawaRHS_apply, hJeq]
      rw [← hgoal]
      exact hd2 s q
    have heq0 : ω₁ 0 = ω₂ 0 := h01.trans h02.symm
    by_cases ht : 0 ≤ t
    · have h := (arakawa_ode_unique_on_Icc ht
        (fun s _ => (hvec1 s).hasDerivWithinAt) (fun s _ => (hvec2 s).hasDerivWithinAt)).1 heq0 t ⟨ht, le_rfl⟩
      exact congrFun h p
    · have ht' : t ≤ 0 := le_of_not_ge ht
      have h := (arakawa_ode_unique_on_Icc ht'
        (fun s _ => (hvec1 s).hasDerivWithinAt) (fun s _ => (hvec2 s).hasDerivWithinAt)).2 heq0 t ⟨le_rfl, ht'⟩
      exact congrFun h p

end GlobalODEWellPosed

end MorpheusNS17
