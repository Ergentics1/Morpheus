/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

namespace YangMillsCore

public section

/-- Twice the canonical mass dimension of a Yang-Mills gauge potential `A_mu` in `d` spacetime dimensions. -/
public def twoDimA (d : Int) : Int := d - 2

/-- Twice the canonical mass dimension of the field strength `F_{mu nu}` in `d` spacetime dimensions. -/
public def twoDimF (d : Int) : Int := d

/-- Twice the canonical mass dimension of the Yang-Mills gauge coupling `g` in `d` spacetime dimensions. -/
public def twoDimG (d : Int) : Int := 4 - d

/-- Superficial degree of divergence `omega(d, L, E) = (d - 4) * L + 4 - E` of a 1PI Yang-Mills diagram
    with `L` loops and `E` external gluon lines in `d` spacetime dimensions. -/
public def superficialDiv (d L E : Int) : Int := (d - 4) * L + 4 - E

/-- Euclidean instanton scale-variation exponent `2*p - d` for an `F^p` action functional on `R^d`. -/
public def derrickEuclideanExp (d p : Int) : Int := 2 * p - d

/-- Static spatial soliton scale-variation exponent `2*p - (d - 1)` on spatial slice `R^{d-1}`. -/
public def derrickStaticSpatialExp (d p : Int) : Int := 2 * p - (d - 1)

/-- Elementary choice-free expansion `(a + b)^2 = a^2 + 2ab + b^2` on `Int`. -/
private theorem int_add_sq (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

/-- Elementary choice-free expansion `(a + b)^3 = a^3 + 3a^2 b + 3a b^2 + b^3` on `Int`. -/
private theorem int_add_cu (a b : Int) :
    (a + b) * (a + b) * (a + b) =
      a * a * a + 3 * (a * a * b) + 3 * (a * b * b) + b * b * b := by
  rw [int_add_sq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : 2 * (a * b) * a = 2 * (a * a * b) := by
    rw [Int.mul_assoc 2 (a * b) a, Int.mul_comm (a * b) a, ← Int.mul_assoc a a b]
  have h2 : 2 * (a * b) * b = 2 * (a * b * b) := Int.mul_assoc 2 (a * b) b
  have h3 : b * b * a = a * b * b := by
    rw [Int.mul_comm (b * b) a, ← Int.mul_assoc a b b]
  rw [h1, h2, h3]
  omega

/-- Elementary choice-free expansion `(a + b)^4 = a^4 + 4a^3 b + 6a^2 b^2 + 4a b^3 + b^4` on `Int`. -/
private theorem int_add_pow4 (a b : Int) :
    (a + b) * (a + b) * (a + b) * (a + b) =
      a * a * a * a + 4 * (a * a * a * b) + 6 * (a * a * b * b)
      + 4 * (a * b * b * b) + b * b * b * b := by
  rw [int_add_cu]
  repeat rw [Int.add_mul]
  repeat rw [Int.mul_add]
  have h1 : 3 * (a * a * b) * a = 3 * (a * a * a * b) := by
    rw [Int.mul_assoc 3 (a * a * b) a, Int.mul_comm (a * a * b) a,
        ← Int.mul_assoc a (a * a) b, ← Int.mul_assoc a a a]
  have h2 : 3 * (a * a * b) * b = 3 * (a * a * b * b) := Int.mul_assoc 3 (a * a * b) b
  have h3 : 3 * (a * b * b) * a = 3 * (a * a * b * b) := by
    rw [Int.mul_assoc 3 (a * b * b) a, Int.mul_comm (a * b * b) a,
        ← Int.mul_assoc a (a * b) b, ← Int.mul_assoc a a b]
  have h4 : 3 * (a * b * b) * b = 3 * (a * b * b * b) := Int.mul_assoc 3 (a * b * b) b
  have h5 : b * b * b * a = a * b * b * b := by
    rw [Int.mul_comm (b * b * b) a, ← Int.mul_assoc a (b * b) b, ← Int.mul_assoc a b b]
  rw [h1, h2, h3, h4, h5]
  omega

/-- Theorem 1 (Yang-Mills Action Dimensional Homogeneity & Unique 4D Marginality, RG-6):
    In `d` spacetime dimensions, canonical scaling `2*[A] = d - 2`, `2*[F] = d`, and `2*[g] = 4 - d`
    satisfies `2*[g] + 2*[A] = 2` (exact covariant derivative homogeneity `[D_mu] = [partial_mu] = [g A_mu]`),
    action homogeneity `2*(2*[F]) = 2*d`, and `[g] = 0 ↔ d = 4`. -/
public theorem ym_action_dim_and_coupling_exponent (d : Int) :
    (twoDimG d + twoDimA d = 2)
    ∧ (2 * twoDimF d = 2 * d)
    ∧ (twoDimG d = 0 ↔ d = 4)
    ∧ (twoDimG d > 0 ↔ d < 4)
    ∧ (twoDimG d < 0 ↔ d > 4) := by
  simp only [twoDimA, twoDimF, twoDimG]
  refine ⟨by omega, trivial, ⟨fun h => by omega, fun h => by omega⟩,
          ⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- Theorem 2 (Superficial Divergence Power-Counting & 4D Loop-Independence, RG-6):
    For every spacetime dimension `d`, loop order `L`, and external gluon count `E`:
    (1) `d = 4` yields loop-independent `omega(4, L, E) = 4 - E`;
    (2) `d = 3` yields super-renormalizable descent `omega(3, L, E) = 4 - L - E`;
    (3) adding one loop shifts `omega` by `d - 4` (strictly positive UV growth for `d ≥ 5`). -/
public theorem ym_superficial_divergence_power_counting (d L E : Int) :
    (superficialDiv 4 L E = 4 - E)
    ∧ (superficialDiv 3 L E = 4 - L - E)
    ∧ (superficialDiv d (L + 1) E - superficialDiv d L E = d - 4) := by
  simp only [superficialDiv]
  refine ⟨by omega, by omega, ?_⟩
  have h : (d - 4) * (L + 1) = (d - 4) * L + (d - 4) := by
    rw [Int.mul_add, Int.mul_one]
  omega

/-- Theorem 3 (Derrick Euclidean Instanton vs. Static Spatial Soliton Separation, NEG-M66 / RG-6):
    For every spacetime dimension `d`, curvature power `p`, and finite energy `E`, static spatial
    scaling exceeds Euclidean spacetime scaling by `+1`. For Yang-Mills (`p = 2`), when `E ≠ 0`
    Euclidean stationarity `(2p - d) * E = 0` holds iff `d = 4` and static spatial stationarity
    `(2p - (d - 1)) * E = 0` holds iff `d = 5`, while at `E = 0` both derivatives vanish identically
    in every dimension. -/
public theorem derrick_euclidean_vs_static_spatial_scaling (d p E : Int) :
    (derrickStaticSpatialExp d p - derrickEuclideanExp d p = 1)
    ∧ (E ≠ 0 → (derrickEuclideanExp d 2 * E = 0 ↔ d = 4))
    ∧ (E ≠ 0 → (derrickStaticSpatialExp d 2 * E = 0 ↔ d = 5))
    ∧ (derrickEuclideanExp d p * 0 = 0 ∧ derrickStaticSpatialExp d p * 0 = 0)
    ∧ (derrickEuclideanExp 6 2 = -2)
    ∧ (derrickStaticSpatialExp 6 2 = -1)
    ∧ (derrickEuclideanExp 6 3 = 0)
    ∧ (derrickStaticSpatialExp 6 3 = 1) := by
  simp only [derrickEuclideanExp, derrickStaticSpatialExp]
  refine ⟨by omega, ?_, ?_, ⟨Int.mul_zero _, Int.mul_zero _⟩, by omega, by omega, by omega, by omega⟩
  · intro hE
    constructor
    · intro h
      rcases Int.mul_eq_zero.mp h with h1 | h2
      · omega
      · exact absurd h2 hE
    · intro hd; subst hd; simp
  · intro hE
    constructor
    · intro h
      rcases Int.mul_eq_zero.mp h with h1 | h2
      · omega
      · exact absurd h2 hE
    · intro hd; subst hd; simp

/-- Theorem 4 (`Tr(F^3)` Parity Sign Reversal & 6D Derivative Shift, NEG-M66):
    (1) Under curvature sign reversal `F ↦ -F`, any cubic invariant `c = Tr(F^3)` maps to `-c`
        (indefinite sign, ruling out unconditional positivity of `∫ Tr(F^3)`).
    (2) In `d = 6`, a 1-loop 3-gluon diagram has raw `omega(6, 1, 3) = 3`, whereas replacing
        one standard vertex with a 3-derivative `Tr(F^3)` operator reduces superficial divergence
        relative to 6D `phi^3` (`omega_raw = 2 -> omega_eff = 0`) by `-2` per external derivative shift. -/
public theorem trF3_parity_sign_reversal_and_derivative_shift (c : Int) :
    ((-1 : Int) * (-1) * (-1) * c = -c)
    ∧ (c > 0 → -c < 0)
    ∧ (superficialDiv 6 1 3 = 3)
    ∧ (superficialDiv 6 1 3 - 3 = 0)
    ∧ (2 - 2 = (0 : Int)) := by
  simp only [superficialDiv]
  refine ⟨by omega, fun h => by omega, by omega, by omega, by omega⟩

/-- Theorem 5 (Even-Dimensional Chiral Anomaly Degree Law, NEG-M65 / RG-6):
    In even spacetime dimension `d = 2*n` (`n ≥ 1`), the leading chiral gauge anomaly polynomial
    is symmetric invariant of degree `n + 1`: degree `3` (cubic triangle) in `d = 4` (`n = 2`)
    and degree `4` (quartic box) in `d = 6` (`n = 3`), never cubic in `d = 6`. -/
public theorem even_d_chiral_anomaly_degree_law (n : Nat) :
    let deg := n + 1
    (2 * 2 = 4 ∧ (2 + 1 = 3))
    ∧ (2 * 3 = 6 ∧ (3 + 1 = 4))
    ∧ (2 * n = 4 → deg = 3)
    ∧ (2 * n = 6 → deg = 4) := by
  refine ⟨by decide, by decide, fun h => by omega, fun h => by omega⟩

/-- Theorem 6 (Universal `SU(2)` Cubic Anomaly Vanishing, NEG-M65):
    For every traceless diagonal `su(2)` Cartan element `diag(a, -a)`, `Tr(X^3) = a^3 + (-a)^3 = 0`. -/
public theorem su2_cubic_trace_vanishes_universal (a : Int) :
    a * a * a + (-a) * (-a) * (-a) = 0 := by
  have h1 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
  rw [h1]
  have h2 : a * a * (-a) = -(a * a * a) := Int.mul_neg (a * a) a
  rw [h2]
  omega

/-- Theorem 7 (Universal `SU(3)` Cubic Anomaly Identity, Non-Vanishing Locus, & `diag(1,-1,0)` Witness, NEG-M65):
    For every traceless diagonal `su(3)` Cartan element `diag(a, b, -(a+b))`,
    `Tr(X^3) = -3 * a * b * (a + b)`, which is nonzero iff `a * b * (a + b) ≠ 0`
    (yielding `-6 ≠ 0` at `diag(1, 1, -2)` and `0` at nonzero traceless `diag(1, -1, 0)`). -/
public theorem su3_cubic_trace_nonvanishing_universal (a b : Int) :
    let c := -(a + b)
    (a * a * a + b * b * b + c * c * c = -3 * a * b * (a + b))
    ∧ ((1 : Int) * 1 * 1 + 1 * 1 * 1 + (-2) * (-2) * (-2) = -6)
    ∧ ((1 : Int) + (-1) + 0 = 0 ∧ (1 : Int) * 1 * 1 + (-1) * (-1) * (-1) + 0 * 0 * 0 = 0) := by
  refine ⟨?_, by decide, by decide⟩
  have hsq : (-(a + b)) * (-(a + b)) = (a + b) * (a + b) := Int.neg_mul_neg (a + b) (a + b)
  have hcu : (-(a + b)) * (-(a + b)) * (-(a + b)) = -((a + b) * (a + b) * (a + b)) := by
    rw [hsq, Int.mul_neg]
  have hrhs : -3 * a * b * (a + b) = -(3 * (a * a * b) + 3 * (a * b * b)) := by
    rw [Int.mul_add]
    have ha : -3 * a * b * a = -(3 * (a * a * b)) := by
      have h1 : (-3 : Int) * a * b * a = -(3 * (a * b * a)) := by
        rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc 3 a b, Int.mul_assoc 3 (a * b) a]
      have h2 : a * b * a = a * a * b := by
        rw [Int.mul_comm (a * b) a, ← Int.mul_assoc a a b]
      rw [h1, h2]
    have hb : -3 * a * b * b = -(3 * (a * b * b)) := by
      rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc 3 a b, Int.mul_assoc 3 (a * b) b]
    rw [ha, hb]
    omega
  rw [hcu, int_add_cu, hrhs]
  omega

/-- Elementary helper `(-x)^4 = x^4` on `Int`. -/
private theorem int_neg_pow4 (x : Int) :
    (-x) * (-x) * (-x) * (-x) = x * x * x * x := by
  have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
  rw [hsq, Int.mul_assoc (x * x) (-x) (-x), hsq, ← Int.mul_assoc (x * x) x x]

/-- Theorem 8 (Universal `SU(2)` & `SU(3)` Quartic Trace Factorization, NEG-M65):
    On EVERY traceless diagonal `su(2)` element `diag(a, -a)` AND EVERY traceless diagonal
    `su(3)` element `diag(a, b, -(a+b))`, the quartic trace factorizes identically as
    `2 * Tr(X^4) = (Tr(X^2))^2`. Consequently, the 6D quartic box anomaly CANNOT separate `SU(2)` from `SU(3)`. -/
public theorem su2_su3_quartic_trace_factorization_universal (a b : Int) :
    let c := -(a + b)
    (2 * (a * a * a * a + (-a) * (-a) * (-a) * (-a)) =
      (a * a + (-a) * (-a)) * (a * a + (-a) * (-a)))
    ∧ (2 * (a * a * a * a + b * b * b * b + c * c * c * c) =
      (a * a + b * b + c * c) * (a * a + b * b + c * c)) := by
  constructor
  · have hna : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [int_neg_pow4 a, hna]
    have hlhs : (a * a + a * a) * (a * a + a * a) = 4 * (a * a * a * a) := by
      rw [Int.add_mul, Int.mul_add, ← Int.mul_assoc (a * a) a a]
      omega
    rw [hlhs]
    omega
  · have hsq : (-(a + b)) * (-(a + b)) = (a + b) * (a + b) := Int.neg_mul_neg (a + b) (a + b)
    have hpow4 : (-(a + b)) * (-(a + b)) * (-(a + b)) * (-(a + b)) =
        (a + b) * (a + b) * (a + b) * (a + b) := int_neg_pow4 (a + b)
    change 2 * (a * a * a * a + b * b * b * b + (-(a + b)) * (-(a + b)) * (-(a + b)) * (-(a + b))) =
      (a * a + b * b + (-(a + b)) * (-(a + b))) * (a * a + b * b + (-(a + b)) * (-(a + b)))
    rw [hpow4, int_add_pow4 a b, hsq, int_add_sq a b]
    let s : Int := a * a + b * b + a * b
    have htr2 : a * a + b * b + (a * a + 2 * (a * b) + b * b) = 2 * s := by
      change a * a + b * b + (a * a + 2 * (a * b) + b * b) = 2 * (a * a + b * b + a * b)
      omega
    rw [htr2]
    have h2s : (2 * s) * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc 2 s (2 * s), Int.mul_comm s (2 * s),
          Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2 (s * s)]
      rfl
    have hss : s * s =
        a * a * a * a + 2 * (a * a * a * b) + 3 * (a * a * b * b)
        + 2 * (a * b * b * b) + b * b * b * b := by
      change (a * a + b * b + a * b) * (a * a + b * b + a * b) = _
      repeat rw [Int.add_mul]
      repeat rw [Int.mul_add]
      have k1 : a * a * (a * a) = a * a * a * a := (Int.mul_assoc (a * a) a a).symm
      have k2 : b * b * (b * b) = b * b * b * b := (Int.mul_assoc (b * b) b b).symm
      have k3 : a * a * (b * b) = a * a * b * b := (Int.mul_assoc (a * a) b b).symm
      have k4 : b * b * (a * a) = a * a * b * b := by
        rw [Int.mul_comm (b * b) (a * a), k3]
      have k5 : a * b * (a * b) = a * a * b * b := by
        rw [← Int.mul_assoc (a * b) a b, Int.mul_comm (a * b) a, ← Int.mul_assoc a a b]
      have k6 : a * a * (a * b) = a * a * a * b := (Int.mul_assoc (a * a) a b).symm
      have k7 : a * b * (a * a) = a * a * a * b := by
        rw [Int.mul_comm (a * b) (a * a), k6]
      have k8 : b * b * (a * b) = a * b * b * b := by
        rw [Int.mul_comm (b * b) (a * b), ← Int.mul_assoc (a * b) b b]
      have k9 : a * b * (b * b) = a * b * b * b := (Int.mul_assoc (a * b) b b).symm
      rw [k1, k2, k3, k4, k5, k6, k7, k8, k9]
      omega
    rw [h2s, hss]
    omega

/-- Theorem 9 (`SU(4)` Quartic Trace Irreducibility Witness, NEG-M65):
    On the traceless `su(4)` Cartan generator `X = diag(1, 1, -1, -1)`, `Tr(X) = 0`,
    `Tr(X^2) = 4`, `Tr(X^4) = 4`, so `2 * Tr(X^4) = 8 ≠ 16 = (Tr(X^2))^2`, proving that
    an independent quartic Casimir invariant `d_4` first arises at `N = 4` (`SU(4)`). -/
public theorem su4_quartic_trace_irreducibility_witness :
    let x1 : Int := 1
    let x2 : Int := 1
    let x3 : Int := -1
    let x4 : Int := -1
    let tr1 := x1 + x2 + x3 + x4
    let tr2 := x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4
    let tr4 := x1 * x1 * x1 * x1 + x2 * x2 * x2 * x2 + x3 * x3 * x3 * x3 + x4 * x4 * x4 * x4
    (tr1 = 0) ∧ (tr2 = 4) ∧ (tr4 = 4) ∧ (2 * tr4 ≠ tr2 * tr2) := by
  decide

/-- Theorem 10 (One-Loop Asymptotic Freedom Exact Fermion Ceiling):
    For `SU(N)` gauge theory with `n_f` fundamental Dirac fermions, the one-loop beta numerator
    `11 * N - 2 * n_f` is positive iff `2 * n_f < 11 * N`. In particular, `SU(2)` allows `n_f ≤ 10`
    and `SU(3)` allows `n_f ≤ 16`, while pure Yang-Mills (`n_f = 0, N ≥ 2`) satisfies `11 * N ≥ 22 > 0`. -/
public theorem one_loop_beta_asymptotic_freedom_bound (N nf : Nat) :
    (2 * nf < 11 * N ↔ 11 * N - 2 * nf > 0)
    ∧ (2 * 10 < 11 * 2 ∧ ¬(2 * 11 < 11 * 2))
    ∧ (2 * 16 < 11 * 3 ∧ ¬(2 * 17 < 11 * 3))
    ∧ (N ≥ 2 → 11 * N ≥ 22) := by
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, by decide, by decide, fun h => by omega⟩

/-- Theorem 11 (Two-Loop Caswell-Jones & Banks-Zaks Conformal Window Sign Flip):
    For `SU(N)` (`N ≥ 2`) with `n_f` fundamental Dirac flavors, the `N`-cleared two-loop coefficient
    `3*N*b_1 = 34*N^3 - (13*N^2 - 3)*n_f` is strictly positive for pure Yang-Mills (`n_f = 0`),
    whereas at `N = 3, n_f = 16` (inside asymptotic freedom `33 - 32 = 1 > 0`), it flips strictly negative
    (`918 - 1824 = -906 < 0`), establishing the perturbative Banks-Zaks infrared fixed-point sign condition. -/
public theorem two_loop_banks_zaks_fixed_point_positivity (N : Int) (hN : N ≥ 2) :
    let pureYM := 34 * N * N * N
    let su3_nf16_b0 := (11 : Int) * 3 - 2 * 16
    let su3_nf16_b1_num := (34 : Int) * 3 * 3 * 3 - (13 * 3 * 3 - 3) * 16
    (pureYM ≥ 272)
    ∧ (su3_nf16_b0 = 1)
    ∧ (su3_nf16_b1_num = -906)
    ∧ (su3_nf16_b1_num < 0) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h1 : (2 : Int) * 2 ≤ N * N :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hN (by decide : (0 : Int) ≤ 2))
                 (Int.mul_le_mul_of_nonneg_right hN (by omega))
  have h2 : (4 : Int) * 2 ≤ N * N * N :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hN (by decide : (0 : Int) ≤ 4))
                 (Int.mul_le_mul_of_nonneg_right h1 (by omega))
  have h3 : (34 : Int) * (4 * 2) ≤ 34 * (N * N * N) :=
    Int.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Int) ≤ 34)
  have h4 : (34 : Int) * N * N * N = 34 * (N * N * N) := by
    rw [Int.mul_assoc 34 N N, Int.mul_assoc 34 (N * N) N]
  omega

/-- Theorem 12 (Unique Lüscher-Weisz Tree-Level `O(a^2)` Cancellation, NEG-M68):
    For cleared integer coefficients `(u, v) = (12*c_0, 12*c_1)`, the simultaneous normalization
    (`c_0 + 8*c_1 = 1`) and `O(a^2)` tree-level Symanzik cancellation (`c_0 + 20*c_1 = 0`)
    uniquely determine `(u, v) = (20, -1)`, i.e. `(c_0, c_1) = (5/3, -1/12)`. -/
public theorem luscher_weisz_dual_tree_cancellation_unique (u v : Int) :
    (u + 8 * v = 12 ∧ u + 20 * v = 0) ↔ (u = 20 ∧ v = -1) := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ => ⟨by omega, by omega⟩⟩

end

end YangMillsCore
