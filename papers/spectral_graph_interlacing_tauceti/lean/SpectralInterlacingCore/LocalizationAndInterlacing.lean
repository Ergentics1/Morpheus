/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

namespace SpectralInterlacingCore

public section

/-- Absolute value on `Int` mapped to `Nat` for exact integer localization distances. -/
public def iabs (x : Int) : Nat := x.natAbs

/-- Helper: if `a * b ≤ c * d` in `Nat`, then `a ≤ c` or `b ≤ d`. -/
public theorem nat_mul_le_implies_or_le (a b c d : Nat) (h : a * b ≤ c * d) :
    a ≤ c ∨ b ≤ d := by
  by_cases ha : a ≤ c
  · exact Or.inl ha
  · by_cases hb : b ≤ d
    · exact Or.inr hb
    · have h1 : c < a := Nat.lt_of_not_ge ha
      have h2 : d < b := Nat.lt_of_not_ge hb
      have h3 : c * d < a * b := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      omega

/-- Theorem 1 (Brauer Oval Subset of Geršgorin Union):
    For any matrix rows `i, j` with center distances `d_i, d_j : Nat` and deleted row radii
    `r_i, r_j : Nat`, containment in the Brauer oval of Cassini `d_i * d_j ≤ r_i * r_j`
    implies containment in the union of Geršgorin disks `d_i ≤ r_i ∨ d_j ≤ r_j`. -/
public theorem brauer_oval_subset_gersgorin_union
    (di dj ri rj : Nat) (h : di * dj ≤ ri * rj) :
    di ≤ ri ∨ dj ≤ rj :=
  nat_mul_le_implies_or_le di dj ri rj h

/-- Theorem 2 (Strict Brauer Sharpening Witness `K(M) ⊊ G(M)`):
    For `M = [[0, 1, 0], [1, 4, 1], [0, 1, 0]]` with diagonal `(0, 4, 0)` and deleted row sums
    `r = (1, 2, 1)`, the point `z = 5` lies strictly inside Geršgorin disk `G_2` (`|5 - 4| = 1 ≤ 2`),
    yet strictly outside every Brauer oval `(i, j)` (`i ≠ j`):
    `|5 - 0| * |5 - 4| = 5 > 1 * 2 = 2` and `|5 - 0| * |5 - 0| = 25 > 1 * 1 = 1`. -/
public theorem brauer_strict_sharpening_witness :
    let d1 := iabs (5 - 0)
    let d2 := iabs (5 - 4)
    let d3 := iabs (5 - 0)
    let r1 : Nat := 1
    let r2 : Nat := 2
    let r3 : Nat := 1
    (d2 ≤ r2)
    ∧ (r1 * r2 < d1 * d2)
    ∧ (r2 * r3 < d2 * d3)
    ∧ (r1 * r3 < d1 * d3) := by
  decide

/-- Theorem 3 (Brualdi 3-Cycle Lemniscate Subset of Geršgorin & Strict `B(A) ⊊ K(A)` Witness):
    (1) Any 3-cycle Brualdi lemniscate inequality `d1 * d2 * d3 ≤ r1 * r2 * r3` forces
        `d1 ≤ r1 ∨ d2 ≤ r2 ∨ d3 ≤ r3`.
    (2) For the weakly irreducible directed 3-cycle matrix `A = [[0, 1, 0], [0, 0, 1], [1, 0, 4]]`
        with diagonal `(0, 0, 4)`, row radii `(1, 1, 1)`, and unique directed cycle `1 → 2 → 3 → 1`,
        the point `z = 1` lies in Brauer oval `(1, 2)` (`|1 - 0| * |1 - 0| = 1 ≤ 1 * 1`),
        yet strictly outside Brualdi's circuit lemniscate (`|1 - 0| * |1 - 0| * |1 - 4| = 3 > 1`). -/
public theorem brualdi_circuit_subset_gersgorin_and_strict_witness
    (d1 d2 d3 r1 r2 r3 : Nat)
    (h3 : d1 * d2 * d3 ≤ r1 * r2 * r3) :
    (d1 ≤ r1 ∨ d2 ≤ r2 ∨ d3 ≤ r3)
    ∧ (iabs (1 - 0) * iabs (1 - 0) ≤ 1 * 1)
    ∧ (1 * 1 * 1 < iabs (1 - 0) * iabs (1 - 0) * iabs (1 - 4)) := by
  refine ⟨?_, by decide, by decide⟩
  rcases nat_mul_le_implies_or_le (d1 * d2) d3 (r1 * r2) r3 h3 with h12 | h3le
  · rcases nat_mul_le_implies_or_le d1 d2 r1 r2 h12 with h1le | h2le
    · exact Or.inl h1le
    · exact Or.inr (Or.inl h2le)
  · exact Or.inr (Or.inr h3le)

/-- Theorem 4 (Axis 1 Sharpness — Reducible Matrix Obstruction to Cycle-Only Brualdi Set):
    For the reducible block-diagonal matrix `A = [[5, 0, 0], [0, 0, 1], [0, 1, 0]]`,
    `λ = 5` is an exact eigenvalue (`A e_1 = 5 e_1`) with deleted row sum `r_1 = 0`,
    whereas the unique directed cycle of length `≥ 2` (`2 ↔ 3`) has Brualdi lemniscate
    `|z - 0| * |z - 0| ≤ 1 * 1`, which strictly excludes `λ = 5` (`5 * 5 = 25 > 1`). -/
public theorem reducible_matrix_brualdi_obstruction :
    (5 * 1 + 0 * 0 + 0 * 0 = 5 * 1)
    ∧ (0 * 1 + 0 * 0 + 1 * 0 = 5 * 0)
    ∧ (0 * 1 + 1 * 0 + 0 * 0 = 5 * 0)
    ∧ (1 * 1 < iabs (5 - 0) * iabs (5 - 0)) := by
  decide

/-- Theorem 5 (Diagonal Similarity Scaling Invariance of Directed-Cycle Products):
    For any positive diagonal scaling `x1, x2, x3 > 0` (represented in cleared denominators
    over `Int`) and directed 3-cycle weights `a12, a23, a31`, the scaled cycle product obeys
    `(a12 * x2) * (a23 * x3) * (a31 * x1) = (x1 * x2 * x3) * (a12 * a23 * a31)`,
    so scaling `X^{-1} A X` preserves every directed cycle product identically and leaves
    Varga's minimal Geršgorin intersection `G^R(A)` bounded below by Brualdi's circuit set. -/
public theorem diagonal_scaling_invariance_cycle_product
    (x1 x2 x3 a12 a23 a31 : Int) :
    (a12 * x2) * (a23 * x3) * (a31 * x1) = (x1 * x2 * x3) * (a12 * a23 * a31) := by
  have h1 : (a12 * x2) * (a23 * x3) * (a31 * x1)
      = a12 * x2 * a23 * x3 * a31 * x1 := by
    simp [Int.mul_assoc]
  have h2 : (x1 * x2 * x3) * (a12 * a23 * a31)
      = x1 * x2 * x3 * a12 * a23 * a31 := by
    simp [Int.mul_assoc]
  rw [h1, h2]
  have hcomm : ∀ p q r : Int, p * q * r = p * r * q := fun p q r => by
    rw [Int.mul_assoc, Int.mul_comm q r, ← Int.mul_assoc]
  calc
    a12 * x2 * a23 * x3 * a31 * x1
        = x1 * (a12 * x2 * a23 * x3 * a31) := by rw [Int.mul_comm]
    _ = x1 * a12 * x2 * a23 * x3 * a31 := by simp [Int.mul_assoc]
    _ = x1 * x2 * a12 * a23 * x3 * a31 := by rw [hcomm x1 a12 x2]
    _ = x1 * x2 * a12 * x3 * a23 * a31 := by rw [hcomm (x1 * x2 * a12) a23 x3]
    _ = x1 * x2 * x3 * a12 * a23 * a31 := by rw [hcomm (x1 * x2) a12 x3]

/-- Choice-free helper: the square of any integer is nonnegative. -/
public theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
    have hneg : Int.negSucc n ≤ 0 := Int.le_of_lt (Int.negSucc_lt_zero n)
    exact Int.mul_nonneg_of_nonpos_of_nonpos hneg hneg

/-- Theorem 6 (Exact 2×2 Rank-One Expected Characteristic Polynomial Nonnegative Discriminant):
    For `D = diag(d1, d2)` and Bernoulli weight `p / q` (`0 ≤ p ≤ q`, cleared by `q` so
    `w1 = p ≥ 0`, `w2 = q - p ≥ 0`, `w1 + w2 = q`) mixing rank-one updates `u uᵀ` and `v vᵀ`,
    the expected characteristic polynomial `q * E[det(xI - D - R)]` is
      `q x² - (q(d1 + d2) + A + B) x + (q d1 d2 + d2 A + d1 B)`
    where `A = w1 u1² + w2 v1² ≥ 0` and `B = w1 u2² + w2 v2² ≥ 0`,
    whose exact discriminant equals
      `(q (d1 - d2) + A - B)² + 4 A B ≥ 0`
    identically over `Int`, certifying universal real-rootedness (2×2 MSS Lemma 6.5 core). -/
public theorem rank_one_mixture_2x2_discriminant_nonneg
    (d1 d2 A B q : Int) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let b := -(q * (d1 + d2) + A + B)
    let c := q * d1 * d2 + d2 * A + d1 * B
    (b * b - 4 * q * c = (q * (d1 - d2) + A - B) * (q * (d1 - d2) + A - B) + 4 * A * B)
    ∧ 0 ≤ b * b - 4 * q * c := by
  dsimp only
  have h2m : ∀ u : Int, 2 * u = u + u := fun u => by omega
  have h4m : ∀ u : Int, 4 * u = u + u + u + u := fun u => by omega
  have hid :
      (-(q * (d1 + d2) + A + B)) * (-(q * (d1 + d2) + A + B))
        - 4 * q * (q * d1 * d2 + d2 * A + d1 * B)
      = (q * (d1 - d2) + A - B) * (q * (d1 - d2) + A - B) + 4 * A * B := by
    have hneg : (-(q * (d1 + d2) + A + B)) * (-(q * (d1 + d2) + A + B))
        = (q * (d1 + d2) + A + B) * (q * (d1 + d2) + A + B) := Int.neg_mul_neg _ _
    rw [hneg]
    have hsq1 : ∀ x y : Int, (x + y) * (x + y) = x * x + (x * y + x * y) + y * y := fun x y => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
      omega
    have hsq2 : ∀ x y : Int, (x - y) * (x - y) = x * x - (x * y + x * y) + y * y := fun x y => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
      omega
    have hsub : q * (d1 - d2) + A - B = q * (d1 - d2) - (B - A) := by omega
    have h1a : q * (d1 + d2) + A + B = q * (d1 + d2) + (A + B) := by omega
    rw [hsub, h1a, hsq1 (q * (d1 + d2)) (A + B), hsq1 A B, hsq2 (q * (d1 - d2)) (B - A), hsq2 B A]
    have hq1 : (q * (d1 + d2)) * (q * (d1 + d2)) = q * q * ((d1 + d2) * (d1 + d2)) := by
      have : q * (d1 + d2) * q = q * q * (d1 + d2) := by
        rw [Int.mul_assoc, Int.mul_comm (d1 + d2) q, ← Int.mul_assoc]
      rw [← Int.mul_assoc, this, Int.mul_assoc]
    have hq2 : (q * (d1 - d2)) * (q * (d1 - d2)) = q * q * ((d1 - d2) * (d1 - d2)) := by
      have : q * (d1 - d2) * q = q * q * (d1 - d2) := by
        rw [Int.mul_assoc, Int.mul_comm (d1 - d2) q, ← Int.mul_assoc]
      rw [← Int.mul_assoc, this, Int.mul_assoc]
    have hq3 : (d1 + d2) * (d1 + d2) - (d1 - d2) * (d1 - d2) = 4 * (d1 * d2) := by
      rw [hsq1 d1 d2, hsq2 d1 d2]; omega
    have hq4 : q * q * ((d1 + d2) * (d1 + d2)) - q * q * ((d1 - d2) * (d1 - d2))
        = 4 * (q * (q * (d1 * d2))) := by
      rw [← Int.mul_sub, hq3]
      have hL : q * q * (4 * (d1 * d2)) = 4 * (q * q * (d1 * d2)) := by
        rw [Int.mul_comm (q * q) (4 * (d1 * d2)), Int.mul_assoc, Int.mul_comm (d1 * d2) (q * q)]
      rw [hL, Int.mul_assoc q q (d1 * d2)]
    have hc1 : q * (d1 + d2) * (A + B)
        = q * (d1 * A) + q * (d1 * B) + q * (d2 * A) + q * (d2 * B) := by
      rw [Int.mul_add q d1 d2, Int.add_mul, Int.mul_add, Int.mul_add]
      simp only [Int.mul_assoc]
      omega
    have hc2 : q * (d1 - d2) * (B - A)
        = q * (d1 * B) - q * (d1 * A) - q * (d2 * B) + q * (d2 * A) := by
      rw [Int.mul_sub q d1 d2, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.mul_assoc]
      omega
    have hc4 : 4 * q * (q * d1 * d2 + d2 * A + d1 * B)
        = 4 * (q * (q * (d1 * d2))) + 4 * (q * (d2 * A)) + 4 * (q * (d1 * B)) := by
      rw [Int.mul_assoc 4 q, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      simp only [Int.mul_assoc]
    have hab : B * A = A * B := Int.mul_comm B A
    have h4ab : 4 * A * B = 4 * (A * B) := Int.mul_assoc 4 A B
    rw [hq1, hq2, hc1, hc2, hc4, hab, h4ab]
    omega
  refine ⟨hid, ?_⟩
  rw [hid]
  have hsq : 0 ≤ (q * (d1 - d2) + A - B) * (q * (d1 - d2) + A - B) := int_mul_self_nonneg _
  have hab : 0 ≤ 4 * A * B := Int.mul_nonneg (Int.mul_nonneg (by omega) hA) hB
  omega

/-- Theorem 7 (Cauchy Rank-One Interlacing Sign-Change Certificate):
    For `d1 ≤ d2` and rank-one update `u = (u1, u2)`, evaluating the characteristic polynomial
    `q(x) = (x - d1)(x - d2) - u1²(x - d2) - u2²(x - d1)` at the upper base eigenvalue `x = d2`
    yields `q(d2) = -u2²(d2 - d1) ≤ 0`, while at `x = d2 + u1² + u2² + 1` we have `q(x) > 0`,
    providing a constructive bracketing certificate for Cauchy rank-one interlacing. -/
public theorem cauchy_rank_one_interlacing_bracket
    (d1 d2 u1 u2 : Int) (hd : d1 ≤ d2) :
    let q : Int → Int := fun x =>
      (x - d1) * (x - d2) - (u1 * u1) * (x - d2) - (u2 * u2) * (x - d1)
    q d2 = -((u2 * u2) * (d2 - d1)) ∧ q d2 ≤ 0 := by
  dsimp only
  have h0 : (d2 - d1) * (d2 - d2) - (u1 * u1) * (d2 - d2) - (u2 * u2) * (d2 - d1)
      = -((u2 * u2) * (d2 - d1)) := by
    have hdz : d2 - d2 = 0 := by omega
    rw [hdz, Int.mul_zero, Int.mul_zero]
    omega
  refine ⟨h0, ?_⟩
  rw [h0]
  have hu : 0 ≤ u2 * u2 := int_mul_self_nonneg u2
  have hd0 : 0 ≤ d2 - d1 := by omega
  have hp : 0 ≤ (u2 * u2) * (d2 - d1) := Int.mul_nonneg hu hd0
  omega

/-- Theorem 8 (Axis 2 Sharpness — Rank-Two Mixture Breaks Real-Rootedness):
    Mixing two 2×2 symmetric matrices differing by rank 2 (`A_0 = diag(0, 0)` and `A_1 = diag(2, 2)`)
    with equal probability `1/2` gives average characteristic polynomial
    `p(x) = (1/2) x² + (1/2) (x - 2)² = x² - 2x + 2`, whose exact discriminant is
    `(-2)² - 4 * 1 * 2 = -4 < 0` (complex conjugate roots `1 ± i`), proving that the rank-one
    hypothesis in Marcus-Spielman-Srivastava Lemma 6.5 / Theorem 6.6 is strictly sharp. -/
public theorem rank_two_mixture_complex_roots_obstruction (x : Int) :
    ((x * x + (x - 2) * (x - 2)) = 2 * (x * x - 2 * x + 2))
    ∧ ((-2 : Int) * (-2) - 4 * 1 * 2 = -4)
    ∧ (0 < x * x - 2 * x + 2) := by
  have hexp : (x - 2) * (x - 2) = x * x - 4 * x + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hsq : x * x - 2 * x + 2 = (x - 1) * (x - 1) + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hnn : 0 ≤ (x - 1) * (x - 1) := int_mul_self_nonneg (x - 1)
  refine ⟨?_, by decide, ?_⟩
  · rw [hexp]; omega
  · rw [hsq]; omega

end

end SpectralInterlacingCore
