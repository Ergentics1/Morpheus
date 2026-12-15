-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic

/-!
# Morpheus Paper #17 — 3D Navier–Stokes Lei–Lin Wiener Algebra `𝒳⁻¹(𝕋³)` (`MorpheusNS17.LeiLinSpace`)

Constructs the genuine 3D Fourier Wiener algebra `𝒳ˢ(𝕋³)` on nonzero wavevectors
`NZ3 := { k : Fin 3 → ℤ // k ≠ 0 }` taking values in `Vec3C := EuclideanSpace ℂ (Fin 3)`,
equipped with the exact complex Leray projection `lerayProjC` and the 3D incompressible
Navier–Stokes Fourier bilinear nonlinearity `nsBilinear`:
`B(u, v)_k = -i P_k ∑'_{p + q = k} (u_p · q) v_q`.

Proves two main theorems without any scalar shadow or assumed differential inequality:
1. `lei_lin_wiener_bilinear_convolution_bound`: exact `ℓ¹(ℤ³ \ {0}, ℂ³)` Banach-algebra
   convolution estimate `‖B(u, v)‖_{𝒳⁻¹} ≤ ‖u‖_{𝒳⁰} ‖v‖_{𝒳⁰} ≤ ½(‖u‖_{𝒳⁻¹} ‖v‖_{𝒳¹} + ‖u‖_{𝒳¹} ‖v‖_{𝒳⁻¹})`,
   Cauchy–Schwarz interpolation `‖u‖_{𝒳⁰}² ≤ ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`, `‖B(u, u)‖_{𝒳⁻¹} ≤ ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`,
   and exact divergence-free preservation `k · B(u, v)_k = 0`.
2. `lei_lin_3d_ns_pde_global_dissipation_trap`: derived directly from the 3D incompressible
   Navier–Stokes Fourier ODE `u'_k(t) = -ν ‖k‖² u_k(t) + B(u(t), u(t))_k` via `ε`-regularized
   mode amplitudes `√(‖u_k(t)‖² + ε²)`, `ε → 0⁺`, Tonelli/summation, Theorem 1, and a compactness
   continuity bootstrap: `‖u(0)‖_{𝒳⁻¹} < ν` implies `‖u(t)‖_{𝒳⁻¹} ≤ ‖u(0)‖_{𝒳⁻¹}` for all
   `t ∈ [0, T]` and `‖u(T)‖_{𝒳⁻¹} + (ν - ‖u(0)‖_{𝒳⁻¹}) ∫₀ᵀ ‖u(s)‖_{𝒳¹} ds ≤ ‖u(0)‖_{𝒳⁻¹}`.
-/

@[expose] public section

namespace MorpheusNS17

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-- Nonzero integer wavevectors on the 3-torus `𝕋³ = (ℝ / 2πℤ)³`. -/
abbrev NZ3 := { k : Fin 3 → ℤ // k ≠ 0 }

/-- Complex 3-vector `ℂ³` with standard Hermitian Euclidean norm. -/
noncomputable abbrev Vec3C := EuclideanSpace ℂ (Fin 3)

/-- Squared Euclidean wavenumber `‖k‖² = k₀² + k₁² + k₂²`. -/
noncomputable def kSq (k : NZ3) : ℝ := ∑ i : Fin 3, ((k.1 i : ℝ) ^ 2)

/-- Euclidean wavenumber `‖k‖ = √(k₀² + k₁² + k₂²)`. -/
noncomputable def kNorm (k : NZ3) : ℝ := Real.sqrt (kSq k)

/-- Integer wavevector embedded in `Vec3C = EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def kVecC (k : Fin 3 → ℤ) : Vec3C :=
  WithLp.toLp 2 (fun i : Fin 3 => ((k i : ℤ) : ℂ))

/-- Complex Fourier dot product `k · w = ∑_{i=0}^2 k_i w_i`. -/
noncomputable def kDotC (k : Fin 3 → ℤ) (w : Vec3C) : ℂ :=
  ∑ i : Fin 3, ((k i : ℤ) : ℂ) * w i

/-- Exact complex Fourier Leray projection `P_k w = w - ((k · w) / ‖k‖²) k`. -/
noncomputable def lerayProjC (k : NZ3) (w : Vec3C) : Vec3C :=
  w - (kDotC k.1 w / (kSq k : ℂ)) • kVecC k.1

/-- Single convolution summand `(u_p · (k - p)) v_{k - p}` for `k - p ≠ 0`. -/
noncomputable def nsConvTerm (u v : NZ3 → Vec3C) (k p : NZ3) : Vec3C :=
  if h : k.1 - p.1 ≠ 0 then
    (kDotC (k.1 - p.1) (u p)) • v ⟨k.1 - p.1, h⟩
  else 0

/-- 3D incompressible Navier–Stokes Fourier bilinear operator
`B(u, v)_k = -i P_k ∑'_{p ∈ ℤ³ \ {0}} (u_p · (k - p)) v_{k - p}`. -/
noncomputable def nsBilinear (u v : NZ3 → Vec3C) (k : NZ3) : Vec3C :=
  (-Complex.I) • lerayProjC k (∑' p : NZ3, nsConvTerm u v k p)

/-- Critical Lei–Lin Fourier Wiener norm `‖u‖_{𝒳⁻¹} = ∑'_{k ≠ 0} ‖k‖⁻¹ ‖u_k‖`. -/
noncomputable def chiNormM1 (u : NZ3 → Vec3C) : ℝ := ∑' k : NZ3, (kNorm k)⁻¹ * ‖u k‖

/-- Wiener algebra `𝒳⁰` norm `‖u‖_{𝒳⁰} = ∑'_{k ≠ 0} ‖u_k‖`. -/
noncomputable def chiNorm0 (u : NZ3 → Vec3C) : ℝ := ∑' k : NZ3, ‖u k‖

/-- Dissipation Wiener norm `‖u‖_{𝒳¹} = ∑'_{k ≠ 0} ‖k‖ ‖u_k‖`. -/
noncomputable def chiNorm1 (u : NZ3 → Vec3C) : ℝ := ∑' k : NZ3, kNorm k * ‖u k‖

lemma one_le_kSq (k : NZ3) : 1 ≤ kSq k := by
  have hne : ∃ i : Fin 3, k.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact k.2 (funext h)
  rcases hne with ⟨i, hi⟩
  have h1 : (1 : ℝ) ≤ ((k.1 i : ℝ) ^ 2) := by
    have habs : (1 : ℤ) ≤ |k.1 i| := Int.one_le_abs hi
    have hreal : (1 : ℝ) ≤ |(k.1 i : ℝ)| := by exact_mod_cast habs
    nlinarith [sq_abs (k.1 i : ℝ)]
  have hle : ((k.1 i : ℝ) ^ 2) ≤ ∑ j : Fin 3, ((k.1 j : ℝ) ^ 2) :=
    Finset.single_le_sum (f := fun j : Fin 3 => ((k.1 j : ℝ) ^ 2))
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact le_trans h1 hle

lemma kSq_pos (k : NZ3) : 0 < kSq k := lt_of_lt_of_le zero_lt_one (one_le_kSq k)

lemma one_le_kNorm (k : NZ3) : 1 ≤ kNorm k := by
  rw [kNorm, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_kSq k)

lemma kNorm_pos (k : NZ3) : 0 < kNorm k := lt_of_lt_of_le zero_lt_one (one_le_kNorm k)

lemma kNorm_sq (k : NZ3) : kNorm k ^ 2 = kSq k := Real.sq_sqrt (kSq_pos k).le

lemma kDotC_eq_inner (k : Fin 3 → ℤ) (w : Vec3C) : kDotC k w = inner ℂ (kVecC k) w := by
  rw [PiLp.inner_apply, kDotC]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [kVecC, mul_comm]

lemma norm_kVecC (k : NZ3) : ‖kVecC k.1‖ = kNorm k := by
  rw [EuclideanSpace.norm_eq, kNorm, kSq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [kVecC]

lemma norm_kDotC_le (k : NZ3) (w : Vec3C) : ‖kDotC k.1 w‖ ≤ kNorm k * ‖w‖ := by
  rw [kDotC_eq_inner, ← norm_kVecC k]
  exact norm_inner_le_norm (kVecC k.1) w

lemma kDotC_sub (k p : Fin 3 → ℤ) (w : Vec3C) :
    kDotC (k - p) w = kDotC k w - kDotC p w := by
  simp only [kDotC, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

lemma kDotC_add (k : Fin 3 → ℤ) (u v : Vec3C) :
    kDotC k (u + v) = kDotC k u + kDotC k v := by
  simp only [kDotC, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

lemma kDotC_smul (k : Fin 3 → ℤ) (c : ℂ) (w : Vec3C) :
    kDotC k (c • w) = c * kDotC k w := by
  simp only [kDotC, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

lemma kDotC_rsmul (k : Fin 3 → ℤ) (c : ℝ) (w : Vec3C) :
    kDotC k (c • w) = (c : ℂ) * kDotC k w := by
  have h : c • w = (c : ℂ) • w := by
    ext i; simp [Complex.real_smul]
  rw [h, kDotC_smul]

lemma kDotC_zero (k : Fin 3 → ℤ) : kDotC k 0 = 0 := by
  simp [kDotC]

lemma kDotC_kVecC (k : NZ3) : kDotC k.1 (kVecC k.1) = (kSq k : ℂ) := by
  simp only [kDotC, kVecC, WithLp.ofLp_toLp, kSq, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma kDotC_lerayProjC (k : NZ3) (w : Vec3C) : kDotC k.1 (lerayProjC k w) = 0 := by
  have hk_ne : (kSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (kSq_pos k))
  have hsub : kDotC k.1 (lerayProjC k w) =
      kDotC k.1 w - (kDotC k.1 w / (kSq k : ℂ)) * kDotC k.1 (kVecC k.1) := by
    simp only [lerayProjC, kDotC, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [hsub, kDotC_kVecC k, div_mul_cancel₀ _ hk_ne, sub_self]

lemma norm_lerayProjC_le (k : NZ3) (w : Vec3C) : ‖lerayProjC k w‖ ≤ ‖w‖ := by
  set c : ℂ := kDotC k.1 w / (kSq k : ℂ)
  have hdecomp : lerayProjC k w + c • kVecC k.1 = w := by
    simp [lerayProjC, c]
  have horth : inner ℂ (lerayProjC k w) (c • kVecC k.1) = 0 := by
    rw [inner_smul_right, ← inner_conj_symm, ← kDotC_eq_inner, kDotC_lerayProjC k w]
    simp
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (lerayProjC k w) (c • kVecC k.1) horth
  rw [hdecomp] at hpyth
  have hsq : ‖lerayProjC k w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg ‖c • kVecC k.1‖]
  nlinarith [norm_nonneg (lerayProjC k w), norm_nonneg w]

lemma lerayProjC_add (k : NZ3) (u v : Vec3C) :
    lerayProjC k (u + v) = lerayProjC k u + lerayProjC k v := by
  ext i
  simp only [lerayProjC, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    kDotC_add, add_div]
  ring

lemma lerayProjC_sub (k : NZ3) (u v : Vec3C) :
    lerayProjC k (u - v) = lerayProjC k u - lerayProjC k v := by
  ext i
  have hdot : kDotC k.1 (u - v) = kDotC k.1 u - kDotC k.1 v := by
    simp only [kDotC, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  simp only [lerayProjC, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hdot, sub_div]
  ring

lemma lerayProjC_smul (k : NZ3) (c : ℂ) (w : Vec3C) :
    lerayProjC k (c • w) = c • lerayProjC k w := by
  ext i
  simp only [lerayProjC, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, kDotC_smul]
  ring

lemma lerayProjC_zero (k : NZ3) : lerayProjC k 0 = 0 := by
  simp [lerayProjC, kDotC_zero]

/-- Nonnegative 3D Fourier convolution Fubini/Young bound on `NZ3 = ℤ³ \ {0}`:
for any nonnegative summable `a, b : NZ3 → ℝ`, the discrete convolution
`c(k) = ∑'_{p : NZ3, k - p ≠ 0} a(p) b(k - p)` is summable in `p` for every `k`,
summable in `k`, and satisfies `∑'_k c(k) ≤ (∑'_p a(p)) (∑'_q b(q))`. -/
lemma tsum_conv_nonneg_le {a b : NZ3 → ℝ} (ha0 : ∀ p, 0 ≤ a p) (hb0 : ∀ q, 0 ≤ b q)
    (ha : Summable a) (hb : Summable b) :
    (∀ k : NZ3, Summable (fun p : NZ3 => if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0)) ∧
    Summable (fun k : NZ3 => ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) ∧
    (∑' k : NZ3, ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) ≤
      (∑' p : NZ3, a p) * (∑' q : NZ3, b q) := by
  set B : ℝ := ∑' q : NZ3, b q
  have hB0 : 0 ≤ B := tsum_nonneg hb0
  have hb_le : ∀ q : NZ3, b q ≤ B := fun q => hb.le_tsum q (fun r _ => hb0 r)
  have hsum_p : ∀ k : NZ3, Summable (fun p : NZ3 =>
      if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) := by
    intro k
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (ha.mul_right B)
    · split_ifs
      · exact mul_nonneg (ha0 p) (hb0 _)
      · exact le_rfl
    · split_ifs
      · exact mul_le_mul_of_nonneg_left (hb_le _) (ha0 p)
      · exact mul_nonneg (ha0 p) hB0
  -- Finite double sum bound for arbitrary `K, P : Finset NZ3`.
  have hfin_KP : ∀ K P : Finset NZ3,
      ∑ k ∈ K, ∑ p ∈ P, (if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) ≤
        (∑' p : NZ3, a p) * (∑' q : NZ3, b q) := by
    intro K P
    -- Swap sums so inner sum over `k ∈ K` injects `k ↦ k - p` into `NZ3`.
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ P,
        ∑ k ∈ K, (if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) ≤ a p * B := by
      intro p _
      let Kf : Finset NZ3 := K.filter (fun k : NZ3 => k.1 - p.1 ≠ 0)
      let fMap : { x : NZ3 // x ∈ Kf } → NZ3 := fun x =>
        ⟨x.1.1 - p.1, (Finset.mem_filter.mp (show x.1 ∈ K.filter (fun k : NZ3 => k.1 - p.1 ≠ 0) from x.2)).2⟩
      let Q : Finset NZ3 := Kf.attach.image fMap
      have hinj : ∀ x ∈ Kf.attach, ∀ y ∈ Kf.attach, fMap x = fMap y → x = y := by
        intro x _ y _ hxy
        have h1 : x.1.1 - p.1 = y.1.1 - p.1 := congrArg Subtype.val hxy
        have h2 : x.1.1 = y.1.1 := sub_left_inj.mp h1
        exact Subtype.ext (Subtype.ext h2)
      have hrew : ∑ k ∈ K, (if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) =
          a p * ∑ q ∈ Q, b q := by
        rw [Finset.sum_image (fun x hx y hy hxy => hinj x hx y hy hxy), Finset.mul_sum]
        have h1 : ∑ k ∈ K, (if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) =
            ∑ k ∈ Kf, (if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> rfl
        rw [h1, ← Finset.sum_attach Kf]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : x.1.1 - p.1 ≠ 0 :=
          (Finset.mem_filter.mp (show x.1 ∈ K.filter (fun k : NZ3 => k.1 - p.1 ≠ 0) from x.2)).2
        exact dite_eq_left hx
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hb.sum_le_tsum Q (fun q _ => hb0 q)) (ha0 p)
    calc ∑ p ∈ P, ∑ k ∈ K, (if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0)
        ≤ ∑ p ∈ P, a p * B := Finset.sum_le_sum hinner
      _ = (∑ p ∈ P, a p) * B := (Finset.sum_mul P a B).symm
      _ ≤ (∑' p : NZ3, a p) * B :=
          mul_le_mul_of_nonneg_right (ha.sum_le_tsum P (fun p _ => ha0 p)) hB0
  -- Pass from finite `P` to `∑' p`, then from finite `K` to `∑' k`.
  have hfin_K : ∀ K : Finset NZ3,
      ∑ k ∈ K, (∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0) ≤
        (∑' p : NZ3, a p) * (∑' q : NZ3, b q) := by
    intro K
    rw [← Summable.tsum_finsetSum (fun k _ => hsum_p k)]
    refine Real.tsum_le_of_sum_le (fun p => Finset.sum_nonneg fun k _ => ?_) (fun P => ?_)
    · split_ifs
      · exact mul_nonneg (ha0 p) (hb0 _)
      · exact le_rfl
    · rw [Finset.sum_comm]
      exact hfin_KP K P
  have hnn_k : ∀ k : NZ3, 0 ≤ ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then a p * b ⟨k.1 - p.1, h⟩ else 0 :=
    fun k => tsum_nonneg fun p => by split_ifs; exacts [mul_nonneg (ha0 p) (hb0 _), le_rfl]
  exact ⟨hsum_p, summable_of_sum_le hnn_k hfin_K, Real.tsum_le_of_sum_le hnn_k hfin_K⟩

/-- Pointwise norm estimate on `nsBilinear u v k` when `u` is divergence-free:
`(kNorm k)⁻¹ * ‖B(u, v)_k‖ ≤ ∑'_{p : NZ3, k - p ≠ 0} ‖u p‖ * ‖v (k - p)‖`. -/
lemma kNorm_inv_mul_norm_nsBilinear_le {u v : NZ3 → Vec3C}
    (hdiv : ∀ p : NZ3, kDotC p.1 (u p) = 0)
    (hu0 : Summable (fun p : NZ3 => ‖u p‖))
    (hv0 : Summable (fun q : NZ3 => ‖v q‖)) (k : NZ3) :
    (kNorm k)⁻¹ * ‖nsBilinear u v k‖ ≤
      ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 := by
  have hkpos : 0 < kNorm k := kNorm_pos k
  have hterm : ∀ p : NZ3, ‖nsConvTerm u v k p‖ ≤
      kNorm k * (if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0) := by
    intro p
    unfold nsConvTerm
    split_ifs with h
    · rw [norm_smul, kDotC_sub, hdiv p, sub_zero]
      have hcs := norm_kDotC_le k (u p)
      have hmul := mul_le_mul_of_nonneg_right hcs (norm_nonneg (v ⟨k.1 - p.1, h⟩))
      linarith [mul_assoc (kNorm k) ‖u p‖ ‖v ⟨k.1 - p.1, h⟩‖]
    · simp
  have hconv_sum := (tsum_conv_nonneg_le (fun p => norm_nonneg (u p)) (fun q => norm_nonneg (v q)) hu0 hv0).1 k
  have hnorm_sum : Summable (fun p : NZ3 => ‖nsConvTerm u v k p‖) :=
    Summable.of_nonneg_of_le (fun p => norm_nonneg _) hterm (hconv_sum.mul_left (kNorm k))
  have hB : ‖nsBilinear u v k‖ ≤ ∑' p : NZ3, ‖nsConvTerm u v k p‖ := by
    unfold nsBilinear
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact le_trans (norm_lerayProjC_le k _) (norm_tsum_le_tsum_norm hnorm_sum)
  have htsum_le : ∑' p : NZ3, ‖nsConvTerm u v k p‖ ≤
      kNorm k * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 := by
    rw [← tsum_mul_left]
    exact hnorm_sum.tsum_le_tsum hterm (hconv_sum.mul_left (kNorm k))
  have hcomb : ‖nsBilinear u v k‖ ≤
      kNorm k * ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 :=
    le_trans hB htsum_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hkpos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hkpos), one_mul] at hmul

/-- Cauchy–Schwarz / AM–GM Wiener interpolation `‖u‖_{𝒳⁰}² ≤ ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`. -/
lemma chiNorm0_sq_le_chiNormM1_mul_chiNorm1 {u : NZ3 → Vec3C}
    (hu1 : Summable (fun k : NZ3 => kNorm k * ‖u k‖)) :
    Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u k‖) ∧
    Summable (fun k : NZ3 => ‖u k‖) ∧
    chiNorm0 u ^ 2 ≤ chiNormM1 u * chiNorm1 u := by
  have hu0 : Summable (fun k : NZ3 => ‖u k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => by
      have h1 := one_le_kNorm k
      nlinarith [norm_nonneg (u k)]) hu1
  have hum1 : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u k‖) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _))
      (fun k => by
        have hinv : (kNorm k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_kNorm k)
        nlinarith [norm_nonneg (u k)]) hu0
  -- For every `λ > 0`: `2 ‖u_k‖ ≤ λ⁻¹ |k|⁻¹ ‖u_k‖ + λ |k| ‖u_k‖`.
  have hcs_quad : ∀ t : ℝ, 0 < t →
      2 * chiNorm0 u ≤ t⁻¹ * chiNormM1 u + t * chiNorm1 u := by
    intro t ht
    have hpt : ∀ k : NZ3, 2 * ‖u k‖ ≤ t⁻¹ * ((kNorm k)⁻¹ * ‖u k‖) + t * (kNorm k * ‖u k‖) := by
      intro k
      have hk := kNorm_pos k
      have hsq : 0 ≤ (t * kNorm k - 1) ^ 2 / (t * kNorm k) := div_nonneg (sq_nonneg _) (mul_pos ht hk).le
      have halg : t⁻¹ * (kNorm k)⁻¹ + t * kNorm k - 2 = (t * kNorm k - 1) ^ 2 / (t * kNorm k) := by
        field_simp [ne_of_gt ht, ne_of_gt hk]; ring
      have h2 : 2 ≤ t⁻¹ * (kNorm k)⁻¹ + t * kNorm k := by linarith
      nlinarith [norm_nonneg (u k)]
    have hsum_rhs : Summable (fun k : NZ3 => t⁻¹ * ((kNorm k)⁻¹ * ‖u k‖) + t * (kNorm k * ‖u k‖)) :=
      (hum1.mul_left t⁻¹).add (hu1.mul_left t)
    have hts := (hu0.mul_left 2).tsum_le_tsum hpt hsum_rhs
    rw [tsum_mul_left, Summable.tsum_add (hum1.mul_left t⁻¹) (hu1.mul_left t),
      tsum_mul_left, tsum_mul_left] at hts
    exact hts
  have hsq_le : chiNorm0 u ^ 2 ≤ chiNormM1 u * chiNorm1 u := by
    have hm1_nn : 0 ≤ chiNormM1 u :=
      tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
    have h1_nn : 0 ≤ chiNorm1 u :=
      tsum_nonneg fun k => mul_nonneg (kNorm_pos k).le (norm_nonneg _)
    by_cases h10 : chiNorm1 u = 0
    · have hu_zero : ∀ k : NZ3, ‖u k‖ = 0 := by
        intro k
        have hle : kNorm k * ‖u k‖ ≤ 0 := by
          rw [← h10]; exact hu1.le_tsum k (fun j _ => mul_nonneg (kNorm_pos j).le (norm_nonneg _))
        nlinarith [kNorm_pos k, norm_nonneg (u k)]
      have h00 : chiNorm0 u = 0 := by
        unfold chiNorm0; simp [hu_zero]
      rw [h00, h10]; norm_num
    · have h1pos : 0 < chiNorm1 u := lt_of_le_of_ne h1_nn (Ne.symm h10)
      by_cases hm0 : chiNormM1 u = 0
      · have hu_zero : ∀ k : NZ3, ‖u k‖ = 0 := by
          intro k
          have hle : (kNorm k)⁻¹ * ‖u k‖ ≤ 0 := by
            rw [← hm0]; exact hum1.le_tsum k (fun j _ => mul_nonneg (inv_nonneg.mpr (kNorm_pos j).le) (norm_nonneg _))
          have hinv : 0 < (kNorm k)⁻¹ := inv_pos.mpr (kNorm_pos k)
          nlinarith [norm_nonneg (u k)]
        have h00 : chiNorm0 u = 0 := by unfold chiNorm0; simp [hu_zero]
        rw [h00, hm0]; norm_num
      · have hmpos : 0 < chiNormM1 u := lt_of_le_of_ne hm1_nn (Ne.symm hm0)
        set t : ℝ := Real.sqrt (chiNormM1 u / chiNorm1 u)
        have htpos : 0 < t := Real.sqrt_pos.mpr (div_pos hmpos h1pos)
        have h2 := hcs_quad t htpos
        have htsq : t ^ 2 = chiNormM1 u / chiNorm1 u := Real.sq_sqrt (div_pos hmpos h1pos).le
        have hrhs : t⁻¹ * chiNormM1 u + t * chiNorm1 u = 2 * Real.sqrt (chiNormM1 u * chiNorm1 u) := by
          have hne_t : t ≠ 0 := ne_of_gt htpos
          have hne_1 : chiNorm1 u ≠ 0 := ne_of_gt h1pos
          have hprod : t * chiNorm1 u = Real.sqrt (chiNormM1 u * chiNorm1 u) := by
            dsimp only [t]
            rw [Real.sqrt_div hmpos.le, Real.sqrt_mul hmpos.le]
            have hsq1 : Real.sqrt (chiNorm1 u) ^ 2 = chiNorm1 u := Real.sq_sqrt h1pos.le
            have hne_s1 : Real.sqrt (chiNorm1 u) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1pos)
            field_simp [hne_s1]
            nlinarith [hsq1]
          have hinv_eq : t⁻¹ * chiNormM1 u = t * chiNorm1 u := by
            field_simp [hne_t]
            rw [htsq, div_mul_cancel₀ _ hne_1]
          linarith
        rw [hrhs] at h2
        have hle_sqrt : chiNorm0 u ≤ Real.sqrt (chiNormM1 u * chiNorm1 u) := by linarith
        have h0_nn : 0 ≤ chiNorm0 u := tsum_nonneg fun k => norm_nonneg _
        calc chiNorm0 u ^ 2 ≤ Real.sqrt (chiNormM1 u * chiNorm1 u) ^ 2 := by nlinarith
          _ = chiNormM1 u * chiNorm1 u := Real.sq_sqrt (mul_nonneg hm1_nn h1_nn)
  exact ⟨hum1, hu0, hsq_le⟩

/-- **Theorem 5.1 (3D Navier–Stokes Fourier Wiener Algebra Bilinear Convolution Bound):**
For ANY two divergence-free 3D Fourier velocity fields `u, v ∈ 𝒳¹(𝕋³)` on `NZ3 = ℤ³ \ {0}`:
1. Every Fourier mode of `nsBilinear u v` is exact divergence-free: `k · B(u, v)_k = 0`.
2. `‖B(u, v)‖_{𝒳⁻¹}` is summable and satisfies the exact Banach-algebra convolution bound
   `‖B(u, v)‖_{𝒳⁻¹} ≤ ‖u‖_{𝒳⁰} ‖v‖_{𝒳⁰}`.
3. Cauchy–Schwarz interpolation `‖u‖_{𝒳⁰}² ≤ ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}` and `‖v‖_{𝒳⁰}² ≤ ‖v‖_{𝒳⁻¹} ‖v‖_{𝒳¹}`
   yield the symmetric critical bilinear bound
   `‖B(u, v)‖_{𝒳⁻¹} ≤ ½ (‖u‖_{𝒳⁻¹} ‖v‖_{𝒳¹} + ‖u‖_{𝒳¹} ‖v‖_{𝒳⁻¹})`,
   and the exact self-interaction Lei–Lin estimate `‖B(u, u)‖_{𝒳⁻¹} ≤ ‖u‖_{𝒳⁻¹} ‖u‖_{𝒳¹}`. -/
theorem lei_lin_wiener_bilinear_convolution_bound
    (u v : NZ3 → Vec3C)
    (hdiv_u : ∀ p : NZ3, kDotC p.1 (u p) = 0)
    (hu1 : Summable (fun k : NZ3 => kNorm k * ‖u k‖))
    (hv1 : Summable (fun k : NZ3 => kNorm k * ‖v k‖)) :
    (∀ k : NZ3, kDotC k.1 (nsBilinear u v k) = 0) ∧
    Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖nsBilinear u v k‖) ∧
    chiNormM1 (nsBilinear u v) ≤ chiNorm0 u * chiNorm0 v ∧
    chiNorm0 u ^ 2 ≤ chiNormM1 u * chiNorm1 u ∧
    chiNormM1 (nsBilinear u v) ≤ (1 / 2 : ℝ) * (chiNormM1 u * chiNorm1 v + chiNorm1 u * chiNormM1 v) ∧
    chiNormM1 (nsBilinear u u) ≤ chiNormM1 u * chiNorm1 u := by
  rcases chiNorm0_sq_le_chiNormM1_mul_chiNorm1 hu1 with ⟨_, hu0, hcs_u⟩
  rcases chiNorm0_sq_le_chiNormM1_mul_chiNorm1 hv1 with ⟨_, hv0, hcs_v⟩
  have hdiv_B : ∀ k : NZ3, kDotC k.1 (nsBilinear u v k) = 0 := by
    intro k
    unfold nsBilinear
    rw [kDotC_smul, kDotC_lerayProjC, mul_zero]
  have hconv := tsum_conv_nonneg_le (fun p => norm_nonneg (u p)) (fun q => norm_nonneg (v q)) hu0 hv0
  have hpt : ∀ k : NZ3, (kNorm k)⁻¹ * ‖nsBilinear u v k‖ ≤
      ∑' p : NZ3, if h : k.1 - p.1 ≠ 0 then ‖u p‖ * ‖v ⟨k.1 - p.1, h⟩‖ else 0 :=
    kNorm_inv_mul_norm_nsBilinear_le hdiv_u hu0 hv0
  have hB_sum : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖nsBilinear u v k‖) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)) hpt hconv.2.1
  have hB_x0 : chiNormM1 (nsBilinear u v) ≤ chiNorm0 u * chiNorm0 v :=
    le_trans (hB_sum.tsum_le_tsum hpt hconv.2.1) hconv.2.2
  have hsymm : chiNorm0 u * chiNorm0 v ≤
      (1 / 2 : ℝ) * (chiNormM1 u * chiNorm1 v + chiNorm1 u * chiNormM1 v) := by
    have h0u : 0 ≤ chiNorm0 u := tsum_nonneg fun k => norm_nonneg _
    have h0v : 0 ≤ chiNorm0 v := tsum_nonneg fun k => norm_nonneg _
    have hm1u : 0 ≤ chiNormM1 u := tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
    have h1u : 0 ≤ chiNorm1 u := tsum_nonneg fun k => mul_nonneg (kNorm_pos k).le (norm_nonneg _)
    have hm1v : 0 ≤ chiNormM1 v := tsum_nonneg fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
    have h1v : 0 ≤ chiNorm1 v := tsum_nonneg fun k => mul_nonneg (kNorm_pos k).le (norm_nonneg _)
    have hsq : (chiNorm0 u * chiNorm0 v) ^ 2 ≤
        ((1 / 2 : ℝ) * (chiNormM1 u * chiNorm1 v + chiNorm1 u * chiNormM1 v)) ^ 2 := by
      have hprod : (chiNorm0 u * chiNorm0 v) ^ 2 ≤ (chiNormM1 u * chiNorm1 v) * (chiNorm1 u * chiNormM1 v) := by
        calc (chiNorm0 u * chiNorm0 v) ^ 2
            = chiNorm0 u ^ 2 * chiNorm0 v ^ 2 := by ring
          _ ≤ (chiNormM1 u * chiNorm1 u) * (chiNormM1 v * chiNorm1 v) :=
              mul_le_mul hcs_u hcs_v (sq_nonneg _) (mul_nonneg hm1u h1u)
          _ = (chiNormM1 u * chiNorm1 v) * (chiNorm1 u * chiNormM1 v) := by ring
      have hamgm : (chiNormM1 u * chiNorm1 v) * (chiNorm1 u * chiNormM1 v) ≤
          ((1 / 2 : ℝ) * (chiNormM1 u * chiNorm1 v + chiNorm1 u * chiNormM1 v)) ^ 2 := by
        nlinarith [sq_nonneg (chiNormM1 u * chiNorm1 v - chiNorm1 u * chiNormM1 v)]
      exact le_trans hprod hamgm
    nlinarith [mul_nonneg h0u h0v, add_nonneg (mul_nonneg hm1u h1v) (mul_nonneg h1u hm1v)]
  have hB_uu : chiNormM1 (nsBilinear u u) ≤ chiNormM1 u * chiNorm1 u := by
    have hconv_u := tsum_conv_nonneg_le (fun p => norm_nonneg (u p)) (fun q => norm_nonneg (u q)) hu0 hu0
    have hpt_u := kNorm_inv_mul_norm_nsBilinear_le hdiv_u hu0 hu0
    have hBu_sum : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖nsBilinear u u k‖) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)) hpt_u hconv_u.2.1
    have h1 := le_trans (hBu_sum.tsum_le_tsum hpt_u hconv_u.2.1) hconv_u.2.2
    have h2 : chiNorm0 u * chiNorm0 u = chiNorm0 u ^ 2 := by ring
    exact le_trans h1 (h2 ▸ hcs_u)
  exact ⟨hdiv_B, hB_sum, hB_x0, hcs_u, le_trans hB_x0 hsymm, hB_uu⟩

/-- Modewise PDE energy inequality derived directly from the 3D Navier–Stokes Fourier ODE
`u'_k(t) = -ν ‖k‖² u_k(t) + B(u(t), u(t))_k` via `ε`-regularization `φ_ε(t) = √(‖u_k(t)‖² + ε²)`
and `ε → 0⁺`. -/
private lemma mode_pde_dissipation_bound {ν T : ℝ} (hν : 0 < ν)
    (u : NZ3 → ℝ → Vec3C) (k : NZ3)
    (hode : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (u k) ((-((ν * kSq k : ℝ) : ℂ)) • u k t +
        nsBilinear (fun p => u p t) (fun p => u p t) k) t)
    (hcont_B : ContinuousOn (fun t => nsBilinear (fun p => u p t) (fun p => u p t) k) (Icc (0 : ℝ) T))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖u k t‖ + ν * kSq k * (∫ s in (0 : ℝ)..t, ‖u k s‖) ≤
      ‖u k 0‖ + ∫ s in (0 : ℝ)..t, ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖ := by
  have hcont_u : ContinuousOn (u k) (Icc (0 : ℝ) T) :=
    fun s hs => (hode s hs).continuousAt.continuousWithinAt
  have hsub_icc : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  have huicc : uIcc (0 : ℝ) t = Icc (0 : ℝ) t := uIcc_of_le ht.1
  have hint_u : IntervalIntegrable (fun s => ‖u k s‖) volume 0 t :=
    (hcont_u.norm.mono hsub_icc).intervalIntegrable_of_Icc ht.1
  have hint_B : IntervalIntegrable (fun s => ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖) volume 0 t :=
    (hcont_B.norm.mono hsub_icc).intervalIntegrable_of_Icc ht.1
  -- For every `ε > 0`, differentiate `φ_ε(s) = √(‖u_k(s)‖² + ε²)` on `[0, t]`.
  have h_eps : ∀ ε : ℝ, 0 < ε →
      ‖u k t‖ + ν * kSq k * (∫ s in (0 : ℝ)..t, ‖u k s‖) ≤
        ‖u k 0‖ + (∫ s in (0 : ℝ)..t, ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖) +
          ε * (1 + ν * kSq k * t) := by
    intro ε hε
    let nsq : ℝ → ℝ := fun s => ‖u k s‖ ^ 2
    let φ : ℝ → ℝ := fun s => Real.sqrt (nsq s + ε ^ 2)
    let B : ℝ → Vec3C := fun s => nsBilinear (fun p => u p s) (fun p => u p s) k
    have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s =>
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
    have hnsq_deriv : ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivAt nsq (2 * (-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re)) s := by
      intro s hs
      have hinner_d : HasDerivAt (fun r => @inner ℝ Vec3C _ (u k r) (u k r))
          (@inner ℝ Vec3C _ (u k s) ((-((ν * kSq k : ℝ) : ℂ)) • u k s + B s) +
           @inner ℝ Vec3C _ ((-((ν * kSq k : ℝ) : ℂ)) • u k s + B s) (u k s)) s :=
        (hode s hs).inner ℝ (hode s hs)
      have hnsq_eq : nsq = fun r => @inner ℝ Vec3C _ (u k r) (u k r) := by
        funext r; exact (real_inner_self_eq_norm_sq (u k r)).symm
      rw [hnsq_eq]
      convert hinner_d using 1
      have hsymm : @inner ℝ Vec3C _ ((-((ν * kSq k : ℝ) : ℂ)) • u k s + B s) (u k s) =
          @inner ℝ Vec3C _ (u k s) ((-((ν * kSq k : ℝ) : ℂ)) • u k s + B s) :=
        real_inner_comm _ _
      have hre_eq : ∀ x y : Vec3C, @inner ℝ Vec3C _ x y = (inner ℂ x y).re := fun x y => by
        simp [PiLp.inner_apply, Complex.inner]
      rw [hsymm, ← two_mul, hre_eq]
      rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re]
      have hself : inner ℂ (u k s) (u k s) = ((‖u k s‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [hself]
      simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero]
      ring
    have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) T,
        HasDerivAt φ ((-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re) / φ s) s := by
      intro s hs
      have hadd := (hnsq_deriv s hs).add_const (ε ^ 2)
      have hne : nsq s + ε ^ 2 ≠ 0 := ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
      have hsq := hadd.sqrt hne
      convert hsq using 1
      dsimp only [φ]
      field_simp [ne_of_gt (hφ_pos s)]
    have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) T) :=
      ((hcont_u.norm.pow 2).add continuousOn_const).sqrt
    have hder_cont : ContinuousOn
        (fun s => (-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re) / φ s) (Icc (0 : ℝ) T) := by
      have hre : ContinuousOn (fun s => (inner ℂ (u k s) (B s)).re) (Icc (0 : ℝ) T) :=
        Complex.continuous_re.comp_continuousOn (hcont_u.inner hcont_B)
      exact ((continuousOn_const.mul (hcont_u.norm.pow 2)).add hre).div hφ_cont
        (fun s _ => ne_of_gt (hφ_pos s))
    have hftc : ∫ s in (0 : ℝ)..t, (-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re) / φ s =
        φ t - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hφ_deriv s (hsub_icc (huicc ▸ hs)))
        ((hder_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.1)
    have hpt_ineq : ∀ s ∈ Icc (0 : ℝ) t,
        (-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re) / φ s + ν * kSq k * φ s ≤
          ‖B s‖ + ν * kSq k * ε := by
      intro s _
      have hφp := hφ_pos s
      have hφ_ge_norm : ‖u k s‖ ≤ φ s := by
        dsimp only [φ, nsq]
        have h1 : ‖u k s‖ ^ 2 ≤ ‖u k s‖ ^ 2 + ε ^ 2 := by nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (norm_nonneg _)] at h2
      have hφ_ge_eps : ε ≤ φ s := by
        dsimp only [φ, nsq]
        have h1 : ε ^ 2 ≤ ‖u k s‖ ^ 2 + ε ^ 2 := by nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hε.le] at h2
      have hre_le : (inner ℂ (u k s) (B s)).re ≤ ‖u k s‖ * ‖B s‖ :=
        le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
      have hre_le_φ : (inner ℂ (u k s) (B s)).re ≤ φ s * ‖B s‖ :=
        le_trans hre_le (mul_le_mul_of_nonneg_right hφ_ge_norm (norm_nonneg _))
      have hφsq : φ s ^ 2 = ‖u k s‖ ^ 2 + ε ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have hnum : (-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re) + ν * kSq k * φ s ^ 2 ≤
          (‖B s‖ + ν * kSq k * ε) * φ s := by
        have h1 : -ν * kSq k * ‖u k s‖ ^ 2 + ν * kSq k * φ s ^ 2 = ν * kSq k * ε ^ 2 := by
          rw [hφsq]; ring
        have h2 : ν * kSq k * ε ^ 2 ≤ ν * kSq k * ε * φ s := by
          have hkpos : 0 ≤ ν * kSq k * ε := by positivity [kSq_pos k]
          nlinarith
        nlinarith
      rw [div_add' _ _ _ (ne_of_gt hφp), div_le_iff₀ hφp]
      nlinarith
    have hint_φ : IntervalIntegrable φ volume 0 t :=
      (hφ_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.1
    have hint_lhs : IntervalIntegrable
        (fun s => (-ν * kSq k * ‖u k s‖ ^ 2 + (inner ℂ (u k s) (B s)).re) / φ s + ν * kSq k * φ s)
        volume 0 t :=
      ((hder_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.1).add (hint_φ.const_mul (ν * kSq k))
    have hint_rhs : IntervalIntegrable (fun s => ‖B s‖ + ν * kSq k * ε) volume 0 t :=
      hint_B.add intervalIntegrable_const
    have hint_le := intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs hpt_ineq
    rw [intervalIntegral.integral_add ((hder_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.1)
      (hint_φ.const_mul (ν * kSq k)),
      hftc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_B intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    have hnorm_le_φ : ∀ s : ℝ, ‖u k s‖ ≤ φ s := fun s => by
      dsimp only [φ, nsq]
      have h2 := Real.sqrt_le_sqrt (show ‖u k s‖ ^ 2 ≤ ‖u k s‖ ^ 2 + ε ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (norm_nonneg _)] at h2
    have hφ0_le : φ 0 ≤ ‖u k 0‖ + ε := by
      dsimp only [φ, nsq]
      have hsq : ‖u k 0‖ ^ 2 + ε ^ 2 ≤ (‖u k 0‖ + ε) ^ 2 := by nlinarith [norm_nonneg (u k 0), hε]
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (add_nonneg (norm_nonneg _) hε.le)] at h2
    have hint_u_le_φ : ∫ s in (0 : ℝ)..t, ‖u k s‖ ≤ ∫ s in (0 : ℝ)..t, φ s :=
      intervalIntegral.integral_mono_on ht.1 hint_u hint_φ (fun s _ => hnorm_le_φ s)
    have hνk_nn : 0 ≤ ν * kSq k := mul_nonneg hν.le (kSq_pos k).le
    have hmul_int := mul_le_mul_of_nonneg_left hint_u_le_φ hνk_nn
    have hnt := hnorm_le_φ t
    linarith
  -- Pass `ε → 0⁺`.
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hden_pos : 0 < 1 + ν * kSq k * t := by
    have : 0 ≤ ν * kSq k * t := mul_nonneg (mul_nonneg hν.le (kSq_pos k).le) ht.1
    linarith
  have hε := h_eps (δ / (1 + ν * kSq k * t)) (div_pos hδ hden_pos)
  rwa [div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hε

/-- **Theorem 5.2 (PDE-Derived Global-in-Time Dissipation Trap for 3D Incompressible Navier–Stokes):**
Directly from the 3D incompressible Navier–Stokes Fourier ODE
`u'_k(t) = -ν ‖k‖² u_k(t) + B(u(t), u(t))_k` (`k · u_k(t) = 0`) on `[0, T]` with NO assumed scalar
differential inequality, if `‖u(0)‖_{𝒳⁻¹} < ν`, then:
1. `‖u(t)‖_{𝒳⁻¹} ≤ ‖u(0)‖_{𝒳⁻¹}` for EVERY `t ∈ [0, T]` (monotonicity / forward invariance of the
   critical ball `{‖ · ‖_{𝒳⁻¹} ≤ ‖u(0)‖_{𝒳⁻¹}}`), and
2. `‖u(T)‖_{𝒳⁻¹} + (ν - ‖u(0)‖_{𝒳⁻¹}) ∫₀ᵀ ‖u(s)‖_{𝒳¹} ds ≤ ‖u(0)‖_{𝒳⁻¹}` (exact Lei–Lin 2011
   global dissipation bound at the sharp viscosity threshold `1`). -/
theorem lei_lin_3d_ns_pde_global_dissipation_trap
    (ν T : ℝ) (hν : 0 < ν) (hT : 0 ≤ T)
    (u : NZ3 → ℝ → Vec3C)
    (hdiv : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T, kDotC k.1 (u k t) = 0)
    (hode : ∀ k : NZ3, ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (u k) ((-((ν * kSq k : ℝ) : ℂ)) • u k t +
        nsBilinear (fun p => u p t) (fun p => u p t) k) t)
    (hsum1 : ∀ t ∈ Icc (0 : ℝ) T, Summable (fun k : NZ3 => kNorm k * ‖u k t‖))
    (hcont_m1 : ContinuousOn (fun t => chiNormM1 (fun k => u k t)) (Icc (0 : ℝ) T))
    (hint_1 : IntegrableOn (fun t => chiNorm1 (fun k => u k t)) (Icc (0 : ℝ) T) volume)
    (hcont_B : ∀ k : NZ3, ContinuousOn (fun t => nsBilinear (fun p => u p t) (fun p => u p t) k) (Icc (0 : ℝ) T))
    (hsmall : chiNormM1 (fun k => u k 0) < ν) :
    (∀ t ∈ Icc (0 : ℝ) T, chiNormM1 (fun k => u k t) ≤ chiNormM1 (fun k => u k 0)) ∧
    chiNormM1 (fun k => u k T) +
      (ν - chiNormM1 (fun k => u k 0)) * (∫ s in (0 : ℝ)..T, chiNorm1 (fun k => u k s)) ≤
      chiNormM1 (fun k => u k 0) := by
  let E : ℝ → ℝ := fun t => chiNormM1 (fun k => u k t)
  let D : ℝ → ℝ := fun t => chiNorm1 (fun k => u k t)
  -- Step 1: Derive the exact global Wiener-space integral inequality on `[0, t]` for every `t ∈ [0, T]`.
  have hglobal_ineq : ∀ t ∈ Icc (0 : ℝ) T,
      E t + ν * (∫ s in (0 : ℝ)..t, D s) ≤ E 0 + ∫ s in (0 : ℝ)..t, E s * D s := by
    intro t ht
    have hsub_icc : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    -- `E * D` is interval-integrable on `0..t` since `E` is continuous on compact `[0, T]` and `D ∈ L¹`.
    have hED_int : IntervalIntegrable (fun s => E s * D s) volume 0 t := by
      have hD_int_t : IntegrableOn D (Icc (0 : ℝ) t) volume := hint_1.mono_set hsub_icc
      have hED_icc : IntegrableOn (fun s => E s * D s) (Icc (0 : ℝ) t) volume := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_m1.mono hsub_icc)
        have hED_meas : AEStronglyMeasurable (fun s => E s * D s) (volume.restrict (Icc (0 : ℝ) t)) :=
          (hcont_m1.mono hsub_icc).aestronglyMeasurable measurableSet_Icc |>.mul hD_int_t.aestronglyMeasurable
        refine Integrable.mono' (hD_int_t.norm.const_mul M) hED_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _)
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hED_icc
    have hD_int_iv : IntervalIntegrable D volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hint_1.mono_set hsub_icc)
    -- Finite-set sum of modewise inequalities over any `K : Finset NZ3`.
    have hfin_K : ∀ K : Finset NZ3,
        ∑ k ∈ K, ((kNorm k)⁻¹ * ‖u k t‖ + ν * (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖)) ≤
          E 0 + ∫ s in (0 : ℝ)..t, E s * D s := by
      intro K
      have hmode : ∀ k ∈ K,
          (kNorm k)⁻¹ * ‖u k t‖ + ν * (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖) ≤
            (kNorm k)⁻¹ * ‖u k 0‖ +
              ∫ s in (0 : ℝ)..t, (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖ := by
        intro k _
        have hm := mode_pde_dissipation_bound hν u k (hode k) (hcont_B k) ht
        have hkpos := kNorm_pos k
        have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hkpos.le)
        rw [mul_add, mul_add] at hmul
        have h1 : (kNorm k)⁻¹ * (ν * kSq k * ∫ s in (0 : ℝ)..t, ‖u k s‖) =
            ν * ∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖ := by
          rw [intervalIntegral.integral_const_mul, ← kNorm_sq k]
          field_simp [ne_of_gt hkpos]
        have h2 : (kNorm k)⁻¹ * ∫ s in (0 : ℝ)..t, ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖ =
            ∫ s in (0 : ℝ)..t, (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖ :=
          (intervalIntegral.integral_const_mul _ _).symm
        rwa [h1, h2] at hmul
      have hsum_le := Finset.sum_le_sum hmode
      have hsum_rhs : ∑ i ∈ K, ((kNorm i)⁻¹ * ‖u i 0‖ +
            ∫ s in (0 : ℝ)..t, (kNorm i)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) i‖) =
          (∑ k ∈ K, (kNorm k)⁻¹ * ‖u k 0‖) +
            ∑ k ∈ K, ∫ s in (0 : ℝ)..t, (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖ :=
        Finset.sum_add_distrib
      rw [hsum_rhs] at hsum_le
      have h0_le : ∑ k ∈ K, (kNorm k)⁻¹ * ‖u k 0‖ ≤ E 0 := by
        have hum0 := (chiNorm0_sq_le_chiNormM1_mul_chiNorm1 (hsum1 0 ⟨le_rfl, hT⟩)).1
        exact hum0.sum_le_tsum K (fun k _ => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _))
      have hint_Bk : ∀ k ∈ K, IntervalIntegrable
          (fun s => (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖) volume 0 t := by
        intro k _
        exact (((hcont_B k).norm.mono hsub_icc).intervalIntegrable_of_Icc ht.1).const_mul _
      have hB_int_le : ∑ k ∈ K, (∫ s in (0 : ℝ)..t,
            (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖) ≤
          ∫ s in (0 : ℝ)..t, E s * D s := by
        rw [← intervalIntegral.integral_finsetSum hint_Bk]
        have hsum_int_K : IntervalIntegrable
            (fun s => ∑ k ∈ K, (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖)
            volume 0 t := by
          convert IntervalIntegrable.sum K hint_Bk using 1
          funext s; simp
        refine intervalIntegral.integral_mono_on ht.1 hsum_int_K hED_int fun s hs => ?_
        have hsT : s ∈ Icc (0 : ℝ) T := hsub_icc hs
        have hbil := lei_lin_wiener_bilinear_convolution_bound (fun p => u p s) (fun p => u p s)
          (fun p => hdiv p s hsT) (hsum1 s hsT) (hsum1 s hsT)
        have hsum_K_le : ∑ k ∈ K, (kNorm k)⁻¹ * ‖nsBilinear (fun p => u p s) (fun p => u p s) k‖ ≤
            chiNormM1 (nsBilinear (fun p => u p s) (fun p => u p s)) :=
          hbil.2.1.sum_le_tsum K (fun k _ => mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _))
        exact le_trans hsum_K_le hbil.2.2.2.2.2
      linarith
    -- Deduce summability of `∫ s in Ioc 0 t, kNorm k * ‖u k s‖` and commute `∑'` with `∫`!
    have hnn_term : ∀ k : NZ3,
        0 ≤ (kNorm k)⁻¹ * ‖u k t‖ + ν * (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖) := by
      intro k
      have h1 : 0 ≤ (kNorm k)⁻¹ * ‖u k t‖ := mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
      have h2 : 0 ≤ ∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖ :=
        intervalIntegral.integral_nonneg ht.1 (fun s _ => mul_nonneg (kNorm_pos k).le (norm_nonneg _))
      nlinarith
    have hsum_comb : Summable (fun k : NZ3 =>
        (kNorm k)⁻¹ * ‖u k t‖ + ν * (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖)) :=
      summable_of_sum_le hnn_term hfin_K
    have htsum_comb : ∑' k : NZ3, ((kNorm k)⁻¹ * ‖u k t‖ + ν * (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖)) ≤
        E 0 + ∫ s in (0 : ℝ)..t, E s * D s :=
      Real.tsum_le_of_sum_le hnn_term hfin_K
    have hsum_m1t : Summable (fun k : NZ3 => (kNorm k)⁻¹ * ‖u k t‖) :=
      (chiNorm0_sq_le_chiNormM1_mul_chiNorm1 (hsum1 t ht)).1
    have hsum_νint : Summable (fun k : NZ3 => ν * (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖)) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg hν.le
          (intervalIntegral.integral_nonneg ht.1 (fun s _ => mul_nonneg (kNorm_pos k).le (norm_nonneg _))))
        (fun k => by
          have h1 : 0 ≤ (kNorm k)⁻¹ * ‖u k t‖ := mul_nonneg (inv_nonneg.mpr (kNorm_pos k).le) (norm_nonneg _)
          linarith) hsum_comb
    have hsum_int : Summable (fun k : NZ3 => ∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖) := by
      have h := hsum_νint.mul_left ν⁻¹
      simpa [ne_of_gt hν] using h
    rw [Summable.tsum_add hsum_m1t hsum_νint, tsum_mul_left] at htsum_comb
    -- Identify `∑' k, ∫ s in 0..t, kNorm k * ‖u k s‖ = ∫ s in 0..t, D s` via `integral_tsum_of_summable_integral_norm`.
    have hswap : ∑' k : NZ3, (∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖) = ∫ s in (0 : ℝ)..t, D s := by
      have heq_ioc : ∀ k : NZ3, ∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖ =
          ∫ s in Ioc (0 : ℝ) t, kNorm k * ‖u k s‖ := fun k => intervalIntegral.integral_of_le ht.1
      simp_rw [heq_ioc]
      rw [intervalIntegral.integral_of_le ht.1]
      have hF_int : ∀ k : NZ3, Integrable (fun s => kNorm k * ‖u k s‖) (volume.restrict (Ioc (0 : ℝ) t)) := by
        intro k
        have hcont_uk : ContinuousOn (u k) (Icc (0 : ℝ) T) :=
          fun s hs => (hode k s hs).continuousAt.continuousWithinAt
        have hi : IntervalIntegrable (fun s => kNorm k * ‖u k s‖) volume 0 t :=
          ((hcont_uk.norm.mono hsub_icc).const_mul (kNorm k)).intervalIntegrable_of_Icc ht.1
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi
      have hF_sum : Summable (fun k : NZ3 => ∫ s in Ioc (0 : ℝ) t, ‖kNorm k * ‖u k s‖‖) := by
        have heq_norm : ∀ k : NZ3, (∫ s in Ioc (0 : ℝ) t, ‖kNorm k * ‖u k s‖‖) =
            ∫ s in (0 : ℝ)..t, kNorm k * ‖u k s‖ := by
          intro k
          rw [intervalIntegral.integral_of_le ht.1]
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
          rw [Real.norm_of_nonneg (mul_nonneg (kNorm_pos k).le (norm_nonneg _))]
        simp_rw [heq_norm]
        exact hsum_int
      exact integral_tsum_of_summable_integral_norm hF_int hF_sum
    rw [hswap] at htsum_comb
    exact htsum_comb
  -- Step 2: Compactness continuity bootstrap: `E(0) < ν ⇒ ∀ t ∈ [0, T], E(t) ≤ E(0)`.
  have hboot : ∀ δ' : ℝ, 0 < δ' → δ' < ν - E 0 → ∀ t ∈ Icc (0 : ℝ) T, E t ≤ E 0 + δ' := by
    intro δ' hδ' hδ'lt t ht
    by_contra hgt
    push Not at hgt
    let S : Set ℝ := { s ∈ Icc (0 : ℝ) T | E 0 + δ' ≤ E s }
    have hS_ne : S.Nonempty := ⟨t, ht, hgt.le⟩
    have hS_closed : IsClosed S := by
      have hcomp : IsClosed (Icc (0 : ℝ) T ∩ E ⁻¹' Ici (E 0 + δ')) :=
        hcont_m1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      exact hcomp
    have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed (fun s hs => hs.1)
    obtain ⟨tstar, htstar_mem, htstar_min⟩ := hS_compact.exists_isMinOn hS_ne continuous_id.continuousOn
    have hE_lt : ∀ s ∈ Ico (0 : ℝ) tstar, E s < E 0 + δ' := by
      intro s hs
      by_contra hge
      push Not at hge
      exact absurd (htstar_min ⟨⟨hs.1, le_trans hs.2.le htstar_mem.1.2⟩, hge⟩) (not_le.mpr hs.2)
    have hIneq := hglobal_ineq tstar htstar_mem.1
    have hD_int_star : IntervalIntegrable D volume 0 tstar :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htstar_mem.1.1).mpr
        (hint_1.mono_set (Icc_subset_Icc_right htstar_mem.1.2))
    have hED_int_star : IntervalIntegrable (fun s => E s * D s) volume 0 tstar := by
      have hsub_s : Icc (0 : ℝ) tstar ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right htstar_mem.1.2
      have hD_s := hint_1.mono_set hsub_s
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_m1.mono hsub_s)
      have hm := ((hcont_m1.mono hsub_s).aestronglyMeasurable measurableSet_Icc).mul hD_s.aestronglyMeasurable
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le htstar_mem.1.1).mpr <|
        Integrable.mono' (hD_s.norm.const_mul M) hm (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
    have hED_le : ∫ s in (0 : ℝ)..tstar, E s * D s ≤
        (E 0 + δ') * ∫ s in (0 : ℝ)..tstar, D s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict htstar_mem.1.1 hED_int_star
        (hD_int_star.const_mul (E 0 + δ')) ?_
      have hne_end : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) tstar), s ≠ tstar := by
        rw [ae_iff]
        have hsub : {s | ¬s ≠ tstar} ⊆ {tstar} := fun s hs => by simpa using hs
        exact measure_mono_null hsub (by simp)
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne_end] with s hs hne
      have hs_ico : s ∈ Ico (0 : ℝ) tstar := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
      have hD_nn : 0 ≤ D s := tsum_nonneg fun k => mul_nonneg (kNorm_pos k).le (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (hE_lt s hs_ico).le hD_nn
    have hD_nn_int : 0 ≤ ∫ s in (0 : ℝ)..tstar, D s :=
      intervalIntegral.integral_nonneg htstar_mem.1.1 fun s _ =>
        tsum_nonneg fun k => mul_nonneg (kNorm_pos k).le (norm_nonneg _)
    have hEt_le_E0 : E tstar ≤ E 0 := by nlinarith [htstar_mem.2]
    linarith [htstar_mem.2]
  have hmono : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ E 0 := by
    intro t ht
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let δ' : ℝ := min δ ((ν - E 0) / 2)
    have hδ'pos : 0 < δ' := lt_min hδ (by linarith)
    have hδ'lt : δ' < ν - E 0 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hle := hboot δ' hδ'pos hδ'lt t ht
    linarith [min_le_left δ ((ν - E 0) / 2)]
  -- Step 3: Substitute `E(s) ≤ E(0)` into `hglobal_ineq T`.
  have hT_ineq := hglobal_ineq T ⟨hT, le_rfl⟩
  have hD_int_T : IntervalIntegrable D volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hint_1
  have hED_int_T : IntervalIntegrable (fun s => E s * D s) volume 0 T := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_m1
    have hm := (hcont_m1.aestronglyMeasurable measurableSet_Icc).mul hint_1.aestronglyMeasurable
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr <|
      Integrable.mono' (hint_1.norm.const_mul M) hm (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
  have hED_T_le : ∫ s in (0 : ℝ)..T, E s * D s ≤ E 0 * ∫ s in (0 : ℝ)..T, D s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT hED_int_T (hD_int_T.const_mul (E 0)) fun s hs => ?_
    have hD_nn : 0 ≤ D s := tsum_nonneg fun k => mul_nonneg (kNorm_pos k).le (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (hmono s hs) hD_nn
  exact ⟨hmono, by linarith⟩

end MorpheusNS17
