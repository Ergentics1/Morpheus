/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Rational Envelope Bounds, Two-Window `L₄` Stability, and Quantization Floor Closures

Choice-free (`[propext]`; zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`)
integer- and rational-level algebraic closures supporting Theorems 2, 3, 5, and 7 of
`HorizonMetaAnalysis`.
-/

namespace HorizonMetaAnalysis

private theorem sq_nn (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem sq_pos_of_ne {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne hx with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

/-! ## 1. Rational Sum-of-Squares Derivative & Log-Derivative Identity for `R_diss(e)` (Theorem 2) -/

/-- Universal rational sum-of-squares derivative bound for `q_crit(e) = 2e³ - 3e² + 6e - 1`
    at arbitrary rational `e = eNum / eDen` (`eDen ≠ 0`):
    `2(6 eNum² - 6 eNum eDen + 6 eDen²) = 3(2 eNum - eDen)² + 9 eDen² ≥ 9 eDen² > 0`. -/
public theorem allOrbitCubic_deriv_sos_rat (eNum eDen : Int) (hd : eDen ≠ 0) :
    2 * (6 * (eNum * eNum) - 6 * (eNum * eDen) + 6 * (eDen * eDen)) =
      3 * ((2 * eNum - eDen) * (2 * eNum - eDen)) + 9 * (eDen * eDen) ∧
    9 * (eDen * eDen) ≤
      3 * ((2 * eNum - eDen) * (2 * eNum - eDen)) + 9 * (eDen * eDen) ∧
    0 < 9 * (eDen * eDen) := by
  have hsq : 0 ≤ (2 * eNum - eDen) * (2 * eNum - eDen) := sq_nn (2 * eNum - eDen)
  have hd2 : 0 < eDen * eDen := sq_pos_of_ne hd
  refine ⟨?_, by omega, by omega⟩
  rw [Int.sub_mul (2 * eNum) eDen (2 * eNum - eDen),
      Int.mul_sub (2 * eNum) (2 * eNum) eDen,
      Int.mul_sub eDen (2 * eNum) eDen]
  have a1 : 2 * eNum * (2 * eNum) = 4 * (eNum * eNum) := by ac_rfl
  have a2 : 2 * eNum * eDen = 2 * (eNum * eDen) := by ac_rfl
  have a3 : eDen * (2 * eNum) = 2 * (eNum * eDen) := by ac_rfl
  rw [a1, a2, a3, Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  omega

/-- Exact homogeneous log-derivative numerator identity linking the squared dissipation envelope
    `H(e) = (1 + e)⁹ / ((3e + e³)² (1 - e)³)` to `6 q_crit(e)`:
    at `e = n / d`, `9n(3d²+n²)(d-n) - 6(d²+n²)(d²-n²) + 3n(3d²+n²)(d+n) = 6d(2n³-3n²d+6nd²-d³)`. -/
public theorem dissipation_log_deriv_numerator (n d : Int) :
    9 * n * (3 * (d * d) + n * n) * (d - n) -
      6 * (d * d + n * n) * (d * d - n * n) +
      3 * n * (3 * (d * d) + n * n) * (d + n) =
    6 * d * (2 * (n * (n * n)) - 3 * (n * n * d) + 6 * (n * (d * d)) - d * (d * d)) := by
  let p := 3 * (d * d) + n * n
  have h13 :
      9 * n * p * (d - n) + 3 * n * p * (d + n) = 6 * n * p * (2 * d - n) := by
    rw [Int.mul_sub (9 * n * p) d n, Int.mul_add (3 * n * p) d n, Int.mul_sub (6 * n * p) (2 * d) n]
    have e1 : 9 * n * p * d + 3 * n * p * d = 6 * n * p * (2 * d) := by
      have c1 : 9 * n * p * d = 9 * (n * p * d) := by ac_rfl
      have c2 : 3 * n * p * d = 3 * (n * p * d) := by ac_rfl
      have c3 : 6 * n * p * (2 * d) = 12 * (n * p * d) := by ac_rfl
      rw [c1, c2, c3]; omega
    have e2 : 9 * n * p * n - 3 * n * p * n = 6 * n * p * n := by
      have c1 : 9 * n * p * n = 9 * (n * p * n) := by ac_rfl
      have c2 : 3 * n * p * n = 3 * (n * p * n) := by ac_rfl
      have c3 : 6 * n * p * n = 6 * (n * p * n) := by ac_rfl
      rw [c1, c2, c3]; omega
    omega
  have hreord :
      9 * n * p * (d - n) - 6 * (d * d + n * n) * (d * d - n * n) + 3 * n * p * (d + n) =
      (9 * n * p * (d - n) + 3 * n * p * (d + n)) - 6 * (d * d + n * n) * (d * d - n * n) := by
    omega
  change 9 * n * p * (d - n) - 6 * (d * d + n * n) * (d * d - n * n) + 3 * n * p * (d + n) = _
  rw [hreord, h13]
  have hA : 6 * n * p * (2 * d - n) =
      36 * (n * d * d * d) - 18 * (n * n * d * d) + 12 * (n * n * n * d) - 6 * (n * n * n * n) := by
    dsimp [p]
    rw [Int.mul_add (6 * n), Int.add_mul, Int.mul_sub, Int.mul_sub]
    have t1 : 6 * n * (3 * (d * d)) * (2 * d) = 36 * (n * d * d * d) := by ac_rfl
    have t2 : 6 * n * (3 * (d * d)) * n = 18 * (n * n * d * d) := by ac_rfl
    have t3 : 6 * n * (n * n) * (2 * d) = 12 * (n * n * n * d) := by ac_rfl
    have t4 : 6 * n * (n * n) * n = 6 * (n * n * n * n) := by ac_rfl
    rw [t1, t2, t3, t4]
    omega
  have hB : 6 * (d * d + n * n) * (d * d - n * n) =
      6 * (d * d * d * d) - 6 * (n * n * n * n) := by
    rw [Int.mul_add 6, Int.add_mul, Int.mul_sub, Int.mul_sub]
    have s1 : 6 * (d * d) * (d * d) = 6 * (d * d * d * d) := by ac_rfl
    have s2 : 6 * (d * d) * (n * n) = 6 * (n * n * d * d) := by ac_rfl
    have s3 : 6 * (n * n) * (d * d) = 6 * (n * n * d * d) := by ac_rfl
    have s4 : 6 * (n * n) * (n * n) = 6 * (n * n * n * n) := by ac_rfl
    rw [s1, s2, s3, s4]
    omega
  have hR : 6 * d * (2 * (n * (n * n)) - 3 * (n * n * d) + 6 * (n * (d * d)) - d * (d * d)) =
      12 * (n * n * n * d) - 18 * (n * n * d * d) + 36 * (n * d * d * d) - 6 * (d * d * d * d) := by
    rw [Int.mul_sub (6 * d), Int.mul_add (6 * d), Int.mul_sub (6 * d)]
    have r1 : 6 * d * (2 * (n * (n * n))) = 12 * (n * n * n * d) := by ac_rfl
    have r2 : 6 * d * (3 * (n * n * d)) = 18 * (n * n * d * d) := by ac_rfl
    have r3 : 6 * d * (6 * (n * (d * d))) = 36 * (n * d * d * d) := by ac_rfl
    have r4 : 6 * d * (d * (d * d)) = 6 * (d * d * d * d) := by ac_rfl
    rw [r1, r2, r3, r4]
  rw [hA, hB, hR]
  omega

/-- Exact integer certification of the monotonic-factor global minimum lower bound
    `R_diss(e)² ≥ (296/165)² (1+e_L)⁹ / ((3e_R+e_R³)²(1-e_L)³) > (932/100)²`
    across the bracketing interval `[e_L, e_R] = [18108/10⁵, 18109/10⁵]` containing `e_min`. -/
public theorem dissipation_envelope_global_min_lb :
    let d : Int := 100000
    let eL : Int := 18108
    let eR : Int := 18109
    (2 * eL ^ 3 - 3 * eL ^ 2 * d + 6 * eL * d ^ 2 - d ^ 3 < 0) ∧
    (0 < 2 * eR ^ 3 - 3 * eR ^ 2 * d + 6 * eR * d ^ 2 - d ^ 3) ∧
    ((932 * 165 : Int) ^ 2 * (3 * eR * d ^ 2 + eR ^ 3) ^ 2 * (d - eL) ^ 3 <
      (296 * 100 : Int) ^ 2 * (d + eL) ^ 9) := by
  decide

/-! ## 2. Kaula-Unnormalized Bennu Degree-2 Brackets (Theorem 3) -/

/-- Exact squared-integer verification of the Kaula unnormalization factors for asteroid Bennu
    (Scheeres et al. 2016, Table 3, `R₀ = 245.887 m`):
    `J₂ = √5 · 0.017511 ∈ (0.039155, 0.039157)` and `C₂₂ = √(5/12) · 0.005819 ∈ (0.003755, 0.003757)`. -/
public theorem bennu_kaula_unnormalization_brackets :
    (39155 : Int) ^ 2 < 5 * (17511 : Int) ^ 2 ∧
    5 * (17511 : Int) ^ 2 < (39157 : Int) ^ 2 ∧
    12 * (3755 : Int) ^ 2 < 5 * (5819 : Int) ^ 2 ∧
    5 * (5819 : Int) ^ 2 < 12 * (3757 : Int) ^ 2 := by
  decide

/-! ## 3. Complete Two-Window `L₄` Linear Stability Algebra & Vieta Root Signs (Theorem 5) -/

/-- Vieta root-sign necessity/sufficiency for `a r² + b r + c = 0` (`a > 0`):
    (1) `b > 0 ∧ c > 0` forces every real root `r < 0` (purely imaginary `λ = ±iω`);
    (2) `c < 0` forces `b² - 4ac > b² ≥ 0` and opposite root signs (`r₁ r₂ = c/a < 0`),
    producing a real unstable saddle pair `λ = ±√r₊ ∈ ℝ`. -/
public theorem vieta_quadratic_root_signs (a b c r r1 r2 : Int) (ha : 0 < a) :
    (0 < b → 0 < c → a * (r * r) + b * r + c = 0 → r < 0) ∧
    (c < 0 → b * b < b * b - 4 * a * c) ∧
    (c < 0 → a * (r1 * r2) = c → (0 < r1 ∧ r2 < 0) ∨ (r1 < 0 ∧ 0 < r2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hb hc hroot
    by_cases hr : r < 0
    · exact hr
    · have hge : 0 ≤ r := by omega
      have h1 : 0 ≤ a * (r * r) := Int.mul_nonneg (by omega) (sq_nn r)
      have h2 : 0 ≤ b * r := Int.mul_nonneg (by omega) hge
      omega
  · intro hc
    have h4ac : 4 * a * c < 0 := Int.mul_neg_of_pos_of_neg (by omega) hc
    omega
  · intro hc hprod
    have hneg : r1 * r2 < 0 := by
      by_cases h : r1 * r2 < 0
      · exact h
      · have hnn : 0 ≤ r1 * r2 := by omega
        have hmul : 0 ≤ a * (r1 * r2) := Int.mul_nonneg (by omega) hnn
        omega
    rcases Int.lt_or_gt_of_ne (show r1 ≠ 0 by intro h0; subst h0; simp at hneg) with h1n | h1p
    · right
      refine ⟨h1n, ?_⟩
      by_cases h2 : 0 < r2
      · exact h2
      · have h2le : r2 ≤ 0 := by omega
        have hnn : 0 ≤ r1 * r2 := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) h2le
        omega
    · left
      refine ⟨h1p, ?_⟩
      by_cases h2 : r2 < 0
      · exact h2
      · have h2ge : 0 ≤ r2 := by omega
        have hnn : 0 ≤ r1 * r2 := Int.mul_nonneg (by omega) h2ge
        omega

/-- Universal two-window ordering for spring-coupled planar `L₄` stability (`μ = μNum / μDen ∈ (0, 1/2]`):
    at `k_Δ(μ) = (27 μ(1-μ) - 1)/16`, `4 b₀(k_Δ) = (1 + 2 k_Δ)² > 0`, `k_Δ ≤ 23/64 < 3/2`,
    midpoint `b₀(3/2) ≤ -9/16 < 0`, and quadratic discriminant `D₀(μ) = 9 - 27 μ(1-μ) ≥ 9/4 > 0`,
    proving `k_Δ(μ) < k₋(μ) < 3/2 < k₊(μ) < 3` universally, paired with exact `μ = 1/20` witnesses
    at `k_s = 1/20` (Window 1 stable), `k_s = 1` (`Δ > 0, b₂ > 0`, yet `b₀ < 0` saddle!), and `k_s = 3` (Window 2 stable). -/
public theorem l4_two_window_ordering_and_witnesses (muNum muDen : Int)
    (hmuPos : 0 < muNum) (hmuHalf : 2 * muNum ≤ muDen) :
    let s := muNum * (muDen - muNum)
    let d2 := muDen * muDen
    let kNum := 27 * s - d2
    let kDen := 16 * d2
    (0 < s ∧ 4 * s ≤ d2) ∧
    (4 * (kNum * kNum) * d2 - 12 * kNum * kDen * d2 + 27 * s * (kDen * kDen) =
      (kDen + 2 * kNum) * (kDen + 2 * kNum) * d2) ∧
    (64 * kNum ≤ 23 * kDen ∧ 2 * kNum < 3 * kDen) ∧
    (4 * (27 * s - 9 * d2) ≤ -9 * d2 ∧ 9 * d2 ≤ 4 * (9 * d2 - 27 * s)) ∧
    -- Concrete μ = 1/20 = 0.05 witnesses over ℤ (cleared by 20 / 400 / 1600):
    -- k_s = 1/20 (Window 1: b2 = 22/20 > 0, b0 = 277/1600 > 0, Δ = 207/400 > 0)
    ((0 : Int) < 20 + 2 * 1 ∧ (0 : Int) < 4 * 1 - 12 * 20 + 27 * 19 ∧
      (0 : Int) < 400 - 27 * 19 + 16 * 20) ∧
    -- k_s = 1 (Intermediate saddle band: b2 = 3 > 0, Δ = 6287/400 > 0, YET b0 = -2687/1600 < 0!)
    ((0 : Int) < 1 + 2 * 1 ∧ (0 : Int) < 400 - 27 * 19 + 16 * 400 ∧
      (1600 * (1 - 3) + 27 * 19 : Int) < 0) ∧
    -- k_s = 3 (Window 2: b2 = 7 > 0, Δ = 19087/400 > 0, b0 = 513/1600 > 0)
    ((0 : Int) < 1 + 2 * 3 ∧ (0 : Int) < 400 - 27 * 19 + 16 * 3 * 400 ∧
      (0 : Int) < 1600 * (9 - 9) + 27 * 19) := by
  intro s d2 kNum kDen
  have hdenPos : 0 < muDen := by omega
  have hd2Pos : 0 < d2 := Int.mul_pos hdenPos hdenPos
  have hsPos : 0 < s := Int.mul_pos hmuPos (by omega)
  have h4s : 4 * s ≤ d2 := by
    have hsq : 0 ≤ (muDen - 2 * muNum) * (muDen - 2 * muNum) := sq_nn (muDen - 2 * muNum)
    have hexp : (muDen - 2 * muNum) * (muDen - 2 * muNum) = d2 - 4 * s := by
      dsimp [d2, s]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : muDen * (2 * muNum) = 2 * (muNum * muDen) := by ac_rfl
      have a2 : 2 * muNum * muDen = 2 * (muNum * muDen) := by ac_rfl
      have a3 : 2 * muNum * (2 * muNum) = 4 * (muNum * muNum) := by ac_rfl
      have a4 : 4 * (muNum * muDen - muNum * muNum) =
          4 * (muNum * muDen) - 4 * (muNum * muNum) := by rw [Int.mul_sub]
      rw [a1, a2, a3, a4]
      omega
    omega
  refine ⟨⟨hsPos, h4s⟩, ?_, ⟨by dsimp [kNum, kDen]; omega, by dsimp [kNum, kDen]; omega⟩,
          ⟨by omega, by omega⟩, by decide, by decide, by decide⟩
  have hdisc0 :
      (kDen + 2 * kNum) * (kDen + 2 * kNum) * d2 -
      (4 * (kNum * kNum) * d2 - 12 * kNum * kDen * d2 + 27 * s * (kDen * kDen)) =
      (kDen * kDen + 16 * kNum * kDen) * d2 - 27 * s * (kDen * kDen) := by
    have hexp : (kDen + 2 * kNum) * (kDen + 2 * kNum) =
        kDen * kDen + 4 * (kNum * kDen) + 4 * (kNum * kNum) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have b1 : kDen * (2 * kNum) = 2 * (kNum * kDen) := by ac_rfl
      have b2 : 2 * kNum * kDen = 2 * (kNum * kDen) := by ac_rfl
      have b3 : 2 * kNum * (2 * kNum) = 4 * (kNum * kNum) := by ac_rfl
      rw [b1, b2, b3]; omega
    rw [hexp, Int.add_mul, Int.add_mul, Int.add_mul]
    have c1 : 4 * (kNum * kDen) * d2 = 4 * (kNum * kDen * d2) := by ac_rfl
    have c2 : 12 * kNum * kDen * d2 = 12 * (kNum * kDen * d2) := by ac_rfl
    have c3 : 16 * kNum * kDen * d2 = 16 * (kNum * kDen * d2) := by ac_rfl
    rw [c1, c2, c3]
    omega
  have hzero : (kDen * kDen + 16 * kNum * kDen) * d2 - 27 * s * (kDen * kDen) = 0 := by
    have hf : (kDen * kDen + 16 * kNum * kDen) * d2 - 27 * s * (kDen * kDen) =
        kDen * ((kDen * d2 + 16 * kNum * d2) - 27 * s * kDen) := by
      rw [Int.add_mul (kDen * kDen) (16 * kNum * kDen) d2,
          Int.mul_sub kDen (kDen * d2 + 16 * kNum * d2) (27 * s * kDen),
          Int.mul_add kDen (kDen * d2) (16 * kNum * d2)]
      have p1 : kDen * kDen * d2 = kDen * (kDen * d2) := by ac_rfl
      have p2 : 16 * kNum * kDen * d2 = kDen * (16 * kNum * d2) := by ac_rfl
      have p3 : 27 * s * (kDen * kDen) = kDen * (27 * s * kDen) := by ac_rfl
      rw [p1, p2, p3]
    rw [hf]
    have hinner : kDen * d2 + 16 * kNum * d2 - 27 * s * kDen = 0 := by
      dsimp [kNum, kDen]
      rw [Int.mul_sub 16 (27 * s) d2, Int.sub_mul]
      have q1 : 16 * (27 * s) * d2 = 27 * s * (16 * d2) := by ac_rfl
      rw [q1]
      omega
    rw [hinner, Int.mul_zero]
  omega

/-! ## 4. Worst-Case Subtractive Upper Bound & Unconditional Half-ULP Grid Collapse (Theorem 7) -/

/-- Exact worst-case subtractive rounding upper bound and unconditional grid-quantization collapse
    past the half-ULP floor (cleared common positive denominator over `ℤ`):
    (1) `|e₁| ≤ u/2 ∧ |e₂| ≤ u/2 ⟹ |e₁ - e₂| ≤ u`;
    (2) For every grid spacing `u > 0`, integer multiple `m ∈ ℤ`, and exact residual `Δ` with
        `|Δ| ≤ u/2`, EVERY grid value `m u` satisfies `(m u - Δ)² ≥ Δ²` (i.e. `≥ 100%` error when `Δ ≠ 0`). -/
public theorem subtractive_upper_bound_and_half_ulp_collapse
    (u e1 e2 m delta : Int) (hu : 0 < u) :
    (-u ≤ 2 * e1 → 2 * e1 ≤ u → -u ≤ 2 * e2 → 2 * e2 ≤ u →
      -u ≤ e1 - e2 ∧ e1 - e2 ≤ u) ∧
    (-u ≤ 2 * delta → 2 * delta ≤ u →
      delta * delta ≤ (m * u - delta) * (m * u - delta)) := by
  refine ⟨fun h1 h2 h3 h4 => ⟨by omega, by omega⟩, ?_⟩
  intro hlo hhi
  have hdiff : (m * u - delta) * (m * u - delta) - delta * delta = m * u * (m * u - 2 * delta) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have a1 : m * u * delta = delta * (m * u) := Int.mul_comm _ _
    have a2 : m * u * (2 * delta) = 2 * (delta * (m * u)) := by ac_rfl
    rw [a1, a2]
    omega
  have hnn : 0 ≤ m * u * (m * u - 2 * delta) := by
    cases m with
    | ofNat k =>
      cases k with
      | zero =>
        change 0 ≤ (0 : Int) * u * ((0 : Int) * u - 2 * delta)
        rw [Int.zero_mul, Int.zero_mul]
        exact Int.le_refl 0
      | succ k' =>
        have hmPos : (1 : Int) ≤ Int.ofNat (k' + 1) :=
          Int.ofNat_le.mpr (Nat.succ_le_succ (Nat.zero_le k'))
        have hmuGe : u ≤ Int.ofNat (k' + 1) * u := by
          have h2 := Int.mul_le_mul_of_nonneg_right hmPos (by omega : 0 ≤ u)
          omega
        exact Int.mul_nonneg (by omega) (by omega)
    | negSucc k =>
      have hmNeg : Int.negSucc k ≤ -1 := by
        rw [Int.negSucc_eq]
        omega
      have hmuLe : Int.negSucc k * u ≤ -u := by
        have h2 := Int.mul_le_mul_of_nonneg_right hmNeg (by omega : 0 ≤ u)
        omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

end HorizonMetaAnalysis
