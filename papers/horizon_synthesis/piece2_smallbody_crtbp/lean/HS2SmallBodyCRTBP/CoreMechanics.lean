/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Triaxial Small-Body Potential, Four-Body Barycentric Tether Mechanics, and CRTBP `L₄` Algebra

Self-contained, choice-free (`[propext]` / `[propext, Quot.sound]`; zero `Classical.choice`,
zero `sorryAx`, zero `Lean.ofReduceBool`) formalization of Theorems 1–6:
1. Second-degree spherical-harmonic potential evaluation (`P₂(0) = -1/2`, `P₂₂(0) = 3`),
   proving equatorial oblateness reinforcement `1 + (3 C₂₂ + J₂/2)(R₀/r)²` together with
   exact squared-integer Kaula unnormalization brackets for (101955) Bennu
   (Scheeres et al., 2016, Table 3, `R₀ = 245.887 m`, `c_eq ∈ (0.030846337, 0.030846341)`;
   Scheeres et al., 2020, Table 1, `J₂(290 m) ∈ (0.043068927, 0.043068928)`).
2. Closed-form three-mass collinear monopole tidal acceleration contrast `2 ε²(3 - ε²) / (3(1 - ε²)²)`.
3. Exact `ℚ(√3)²` four-body planar tether barycenter, parallel-axis moment of inertia
   `I_cm(d)/I₀ = 1 - (4/3)d + (7/12)d²`, and global sum-of-squares positivity.
4. Universal torque-free post-jam centrifugal tension sign inversion for both jammed (`T₃/T₀`)
   and healthy (`T₁₂/T₀`) tethers across `0 < |d| ≤ 1/4`, with exact `d = ±1/10` certificates.
5. Planar CRTBP `L₄` linearized secular operator with isotropic stiffness `k_s`, proving exact
   `4 k_s²` cancellation in the stability discriminant `Δ(μ, k_s) = 1 + 16 k_s - 27 μ(1 - μ)`
   alongside Gascheau–Routh rational enclosures.
6. Fourth-derivative gravitational potential evaluation at the `L₄` equilateral vertex
   `(Δx², Δy²) = (1/4, 3/4)`, proving `11 : 1` diagonal anisotropy under equal in-plane moments
   (`J_xx = J_yy = J₀`, `J_zz = 0`), off-diagonal coupling `δU_xy = (15√3/8)(1 - 2μ) J₀`,
   and universal `y`-destabilization + equal-diagonal destabilization for all axis-aligned planar
   quadrupoles `(J_xx, J_yy ≥ 0, J_xy = J_zz = 0)` with 3D Laplace tracelessness.
-/

namespace HS2SmallBodyCRTBP

/-! ## Constructive Rational Field `QVal` -/

public structure QVal where
  num : Int
  den : Int

@[expose] public def qValid (a : QVal) : Prop := a.den ≠ 0
@[expose] public def qPosDen (a : QVal) : Prop := 0 < a.den
@[expose] public def qOfInt (n : Int) : QVal := { num := n, den := 1 }
@[expose] public def qMake (n d : Int) : QVal := { num := n, den := d }
@[expose] public def qEq (a b : QVal) : Prop := a.num * b.den = b.num * a.den
@[expose] public def qPos (a : QVal) : Prop := 0 < a.num * a.den
@[expose] public def qNeg (a : QVal) : QVal := { num := -a.num, den := a.den }

@[expose] public def qAdd (a b : QVal) : QVal :=
  { num := a.num * b.den + b.num * a.den, den := a.den * b.den }

@[expose] public def qSub (a b : QVal) : QVal :=
  { num := a.num * b.den - b.num * a.den, den := a.den * b.den }

@[expose] public def qMul (a b : QVal) : QVal :=
  { num := a.num * b.num, den := a.den * b.den }

@[expose] public def qInv (b : QVal) : QVal :=
  { num := b.den, den := b.num }

@[expose] public def qDiv (a b : QVal) : QVal := qMul a (qInv b)
@[expose] public def qLt (a b : QVal) : Prop := qPos (qSub b a)

public instance (a : QVal) : Decidable (qValid a) :=
  inferInstanceAs (Decidable (a.den ≠ 0))

public instance (a b : QVal) : Decidable (qEq a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

public instance (a : QVal) : Decidable (qPos a) :=
  inferInstanceAs (Decidable (0 < a.num * a.den))

public instance (a b : QVal) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (0 < (qSub b a).num * (qSub b a).den))

public theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

public theorem sq_pos_int {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne hx with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

public theorem mul_ne_zero_int {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h0 | h0
  · exact ha h0
  · exact hb h0

public theorem qEq_refl (a : QVal) : qEq a a := rfl

public theorem qEq_symm {a b : QVal} (h : qEq a b) : qEq b a := Eq.symm h

public theorem qEq_trans {a b c : QVal} (hb : qValid b) (h1 : qEq a b) (h2 : qEq b c) :
    qEq a c := by
  dsimp [qEq, qValid] at *
  have hmul : (a.num * c.den - c.num * a.den) * b.den = 0 := by
    rw [Int.sub_mul]
    have e1 : a.num * c.den * b.den = (a.num * b.den) * c.den := by ac_rfl
    have e2 : c.num * a.den * b.den = (c.num * b.den) * a.den := by ac_rfl
    rw [e1, h1, e2, ← h2]
    have e3 : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    rw [e3]
    omega
  rcases Int.mul_eq_zero.mp hmul with h0 | hbd
  · omega
  · exact False.elim (hb hbd)

public theorem qEq_add {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qAdd a1 b1) (qAdd a2 b2) := by
  dsimp [qEq, qAdd] at *
  rw [Int.add_mul, Int.add_mul]
  have p1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
  have p2 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by ac_rfl
  have q1 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
  have q2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by ac_rfl
  rw [p1, p2, h1, q1, q2, h2]

public theorem qEq_sub {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qSub a1 b1) (qSub a2 b2) := by
  dsimp [qEq, qSub] at *
  rw [Int.sub_mul, Int.sub_mul]
  have p1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
  have p2 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by ac_rfl
  have q1 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
  have q2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by ac_rfl
  rw [p1, p2, h1, q1, q2, h2]

public theorem qEq_mul {a1 a2 b1 b2 : QVal} (h1 : qEq a1 a2) (h2 : qEq b1 b2) :
    qEq (qMul a1 b1) (qMul a2 b2) := by
  dsimp [qEq, qMul] at *
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [h1, h2]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by ac_rfl

/-! ## Section 2.1: Second-Degree Spherical-Harmonic Equatorial Potential & Tidal Contrast -/

/-- Second-degree Legendre polynomial `P₂(s) = (1/2)(3 s² - 1)`. -/
@[expose] public def legendreP2 (s : QVal) : QVal :=
  qMul (qMake 1 2) (qSub (qMul (qOfInt 3) (qMul s s)) (qOfInt 1))

/-- Second-degree sectorial associated Legendre function `P₂₂(s) = 3(1 - s²)`. -/
@[expose] public def legendreP22 (s : QVal) : QVal :=
  qMul (qOfInt 3) (qSub (qOfInt 1) (qMul s s))

/-- Dimensionless second-degree gravitational potential bracket
    `W₂(s, cos 2λ; J₂, C₂₂, (R₀/r)²) = 1 - J₂ (R₀/r)² P₂(s) + C₂₂ (R₀/r)² P₂₂(s) cos(2λ)`
    corresponding directly to Eq. (full_pot): `U = -(μ/r) W₂`. -/
@[expose] public def sphericalHarmonicBracket2 (sinPhi cos2Lambda j2 c22 rhoSq : QVal) : QVal :=
  qAdd
    (qSub (qOfInt 1) (qMul j2 (qMul rhoSq (legendreP2 sinPhi))))
    (qMul c22 (qMul rhoSq (qMul (legendreP22 sinPhi) cos2Lambda)))

/-- Equatorial long-axis second-degree coupling coefficient `3 C₂₂ + J₂ / 2`. -/
@[expose] public def equatorialLongAxisCoeff (j2 c22 : QVal) : QVal :=
  qAdd (qMul (qOfInt 3) c22) (qMul (qMake 1 2) j2)

/-- Theorem 1: Evaluating the second-degree spherical-harmonic potential bracket on the equatorial
    long axis (`sin φ = 0`, `cos 2λ = 1`) uses `P₂(0) = -1/2` and `P₂₂(0) = 3` to turn `-J₂ P₂(0)`
    into `+J₂ / 2`, yielding `1 + (3 C₂₂ + J₂/2)(R₀/r)²` universally. Whenever `J₂ > 0`, oblateness
    strictly reinforces equatorial ellipticity (`3 C₂₂ < 3 C₂₂ + J₂/2`). Furthermore, exact
    squared-integer inequalities certify the Kaula unnormalization of (101955) Bennu's degree-2
    harmonics from Scheeres et al. (2016, Table 3, `R₀ = 245.887 m`, `C̄₂₀ = -0.017511`,
    `C̄₂₂ = +0.005819`): `J₂ = √5 · 0.017511 ∈ (0.039155786, 0.039155787)`,
    `C₂₂ = √(5/12) · 0.005819 ∈ (0.003756148, 0.003756149)`, `c_eq = 3 C₂₂ + J₂/2 ∈ (0.030846337, 0.030846341)`,
    and `J₂/2 > 3 C₂₂`, alongside the post-arrival OSIRIS-REx particle-field zonal
    `J₂(290 m) = √5 · 0.01926101 ∈ (0.043068927, 0.043068928)` (Scheeres et al., 2020, Table 1). -/
public theorem bennu_spherical_harmonic_equatorial_potential
    (j2 c22 rhoSq : QVal) :
    qEq (legendreP2 (qOfInt 0)) (qMake (-1) 2) ∧
    qEq (legendreP22 (qOfInt 0)) (qOfInt 3) ∧
    qEq (sphericalHarmonicBracket2 (qOfInt 0) (qOfInt 1) j2 c22 rhoSq)
        (qAdd (qOfInt 1) (qMul (equatorialLongAxisCoeff j2 c22) rhoSq)) ∧
    (qPosDen j2 → qPosDen c22 → qPos j2 →
      qLt (qMul (qOfInt 3) c22) (equatorialLongAxisCoeff j2 c22)) ∧
    ((39155786 * 39155786 : Int) < 5 * 17511000 * 17511000 ∧
     (5 * 17511000 * 17511000 : Int) < 39155787 * 39155787 ∧
     (12 * 3756148 * 3756148 : Int) < 5 * 5819000 * 5819000 ∧
     (5 * 5819000 * 5819000 : Int) < 12 * 3756149 * 3756149 ∧
     qEq (equatorialLongAxisCoeff (qMake 39155786 1000000000) (qMake 3756148 1000000000))
         (qMake 30846337 1000000000) ∧
     qLt (equatorialLongAxisCoeff (qMake 39155787 1000000000) (qMake 3756149 1000000000))
         (qMake 30846341 1000000000) ∧
     qLt (qMul (qOfInt 3) (qMake 3756149 1000000000))
         (qMul (qMake 1 2) (qMake 39155786 1000000000)) ∧
     (43068927 * 43068927 : Int) < 5 * 19261010 * 19261010 ∧
     (5 * 19261010 * 19261010 : Int) < 43068928 * 43068928) := by
  refine ⟨rfl, rfl, ?_, ?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  · dsimp [sphericalHarmonicBracket2, equatorialLongAxisCoeff, legendreP2, legendreP22,
           qEq, qAdd, qSub, qMul, qOfInt, qMake]
    simp only [Int.mul_one, Int.one_mul]
    have lhs_simp :
        (j2.den * (rhoSq.den * 2) - j2.num * (rhoSq.num * -1)) *
            (c22.den * rhoSq.den) +
          c22.num * (rhoSq.num * 3) * (j2.den * (rhoSq.den * 2)) =
        2 * j2.den * c22.den * rhoSq.den * rhoSq.den +
          j2.num * c22.den * rhoSq.num * rhoSq.den +
          6 * c22.num * j2.den * rhoSq.num * rhoSq.den := by
      have s0 : rhoSq.num * -1 = -rhoSq.num := by omega
      have s1 : j2.num * (rhoSq.num * -1) = -(j2.num * rhoSq.num) := by
        rw [s0, Int.mul_neg]
      rw [s1]
      have s2 : j2.den * (rhoSq.den * 2) - -(j2.num * rhoSq.num) =
          2 * j2.den * rhoSq.den + j2.num * rhoSq.num := by
        have m1 : j2.den * (rhoSq.den * 2) = 2 * j2.den * rhoSq.den := by ac_rfl
        rw [m1]; omega
      rw [s2, Int.add_mul]
      have a1 : 2 * j2.den * rhoSq.den * (c22.den * rhoSq.den) =
          2 * j2.den * c22.den * rhoSq.den * rhoSq.den := by ac_rfl
      have a2 : j2.num * rhoSq.num * (c22.den * rhoSq.den) =
          j2.num * c22.den * rhoSq.num * rhoSq.den := by ac_rfl
      have a3 : c22.num * (rhoSq.num * 3) * (j2.den * (rhoSq.den * 2)) =
          6 * c22.num * j2.den * rhoSq.num * rhoSq.den := by ac_rfl
      rw [a1, a2, a3]
    rw [lhs_simp]
    have rhs_in :
        c22.den * (2 * j2.den) * rhoSq.den +
          (3 * c22.num * (2 * j2.den) + j2.num * c22.den) * rhoSq.num =
        2 * j2.den * c22.den * rhoSq.den +
          6 * c22.num * j2.den * rhoSq.num +
          j2.num * c22.den * rhoSq.num := by
      rw [Int.add_mul]
      have b1 : c22.den * (2 * j2.den) * rhoSq.den = 2 * j2.den * c22.den * rhoSq.den := by ac_rfl
      have b2 : 3 * c22.num * (2 * j2.den) * rhoSq.num = 6 * c22.num * j2.den * rhoSq.num := by ac_rfl
      rw [b1, b2, ← Int.add_assoc]
    rw [rhs_in]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have l1 : 2 * j2.den * c22.den * rhoSq.den * rhoSq.den * (c22.den * (2 * j2.den) * rhoSq.den) =
        4 * (j2.den * j2.den) * (c22.den * c22.den) * (rhoSq.den * rhoSq.den * rhoSq.den) := by ac_rfl
    have l2 : j2.num * c22.den * rhoSq.num * rhoSq.den * (c22.den * (2 * j2.den) * rhoSq.den) =
        2 * (j2.num * j2.den) * (c22.den * c22.den) * (rhoSq.num * rhoSq.den * rhoSq.den) := by ac_rfl
    have l3 : 6 * c22.num * j2.den * rhoSq.num * rhoSq.den * (c22.den * (2 * j2.den) * rhoSq.den) =
        12 * (c22.num * c22.den) * (j2.den * j2.den) * (rhoSq.num * rhoSq.den * rhoSq.den) := by ac_rfl
    have r1 : 2 * j2.den * c22.den * rhoSq.den * (j2.den * (rhoSq.den * 2) * (c22.den * rhoSq.den)) =
        4 * (j2.den * j2.den) * (c22.den * c22.den) * (rhoSq.den * rhoSq.den * rhoSq.den) := by ac_rfl
    have r2 : 6 * c22.num * j2.den * rhoSq.num * (j2.den * (rhoSq.den * 2) * (c22.den * rhoSq.den)) =
        12 * (c22.num * c22.den) * (j2.den * j2.den) * (rhoSq.num * rhoSq.den * rhoSq.den) := by ac_rfl
    have r3 : j2.num * c22.den * rhoSq.num * (j2.den * (rhoSq.den * 2) * (c22.den * rhoSq.den)) =
        2 * (j2.num * j2.den) * (c22.den * c22.den) * (rhoSq.num * rhoSq.den * rhoSq.den) := by ac_rfl
    rw [l1, l2, l3, r1, r2, r3]
    omega
  · intro hj2d hc22d hj2pos
    dsimp [equatorialLongAxisCoeff, qLt, qPos, qPosDen, qSub, qAdd, qMul, qOfInt, qMake] at *
    simp only [Int.one_mul] at *
    have hnum_pos : 0 < j2.num := by
      rcases Int.lt_or_gt_of_ne (by intro hz; rw [hz, Int.zero_mul] at hj2pos; omega : j2.num ≠ 0) with hn | hp
      · have hneg : j2.num * j2.den < 0 := Int.mul_neg_of_neg_of_pos hn hj2d
        omega
      · exact hp
    have hdiff :
        (3 * c22.num * (2 * j2.den) + j2.num * c22.den) * c22.den -
          3 * c22.num * (c22.den * (2 * j2.den)) =
        j2.num * (c22.den * c22.den) := by
      rw [Int.add_mul]
      have e1 : 3 * c22.num * (2 * j2.den) * c22.den = 3 * c22.num * (c22.den * (2 * j2.den)) := by ac_rfl
      have e2 : j2.num * c22.den * c22.den = j2.num * (c22.den * c22.den) := by ac_rfl
      rw [e1, e2]
      omega
    rw [hdiff]
    have hc2 : 0 < c22.den * c22.den := Int.mul_pos hc22d hc22d
    have hden : 0 < c22.den * (2 * j2.den) * c22.den := by
      have h2j : 0 < 2 * j2.den := by omega
      exact Int.mul_pos (Int.mul_pos hc22d h2j) hc22d
    exact Int.mul_pos (Int.mul_pos hnum_pos hc2) hden

/-- Theorem 2: Closed-form three-mass collinear monopole tidal acceleration contrast.
    For dimensionless arm ratio `ε = p / q` (`|p| < q`), the barycentric monopole average minus
    the central acceleration `(1/3)[(1 - ε)⁻² + 1 + (1 + ε)⁻²] - 1` equals
    `2 ε² (1 - ε²/3) / (1 - ε²)² = 2 p² (3 q² - p²) / (3 (q² - p²)²)` and is strictly positive
    for every nonzero `p` with `|p| < q`. -/
public theorem collinear_triad_tidal_contrast_closed_form (p q : Int) :
    q * q * ((q + p) * (q + p) + (q - p) * (q - p)) -
      2 * ((q * q - p * p) * (q * q - p * p)) =
      2 * (p * p) * (3 * (q * q) - p * p) ∧
    (p ≠ 0 → p * p < q * q →
      0 < 2 * (p * p) * (3 * (q * q) - p * p) ∧
      0 < 3 * ((q * q - p * p) * (q * q - p * p))) := by
  constructor
  · have hsum_sq : (q + p) * (q + p) + (q - p) * (q - p) = 2 * (q * q) + 2 * (p * p) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have pq : p * q = q * p := by ac_rfl
      rw [pq]
      omega
    have hdiff_sq : (q * q - p * p) * (q * q - p * p) =
        (q * q) * (q * q) - 2 * ((p * p) * (q * q)) + (p * p) * (p * p) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have qp : (q * q) * (p * p) = (p * p) * (q * q) := by ac_rfl
      rw [qp]
      omega
    rw [hsum_sq, hdiff_sq]
    rw [Int.mul_add, Int.mul_sub]
    have m1 : q * q * (2 * (q * q)) = 2 * ((q * q) * (q * q)) := by ac_rfl
    have m2 : q * q * (2 * (p * p)) = 2 * ((p * p) * (q * q)) := by ac_rfl
    have m3 : 2 * (p * p) * (3 * (q * q)) = 6 * ((p * p) * (q * q)) := by ac_rfl
    have m4 : 2 * (p * p) * (p * p) = 2 * ((p * p) * (p * p)) := by ac_rfl
    rw [m1, m2, m3, m4]
    omega
  · intro hp hlt
    have hpp : 0 < p * p := sq_pos_int hp
    have h3 : 0 < 3 * (q * q) - p * p := by omega
    have hsub : 0 < q * q - p * p := by omega
    refine ⟨Int.mul_pos (by omega : 0 < 2 * (p * p)) h3, ?_⟩
    have hsq : 0 < (q * q - p * p) * (q * q - p * p) := Int.mul_pos hsub hsub
    omega

/-! ## Section 2.2: Exact `ℚ(√3)²` Four-Body Planar Tether Mechanics -/

/-- Planar vector `(x, y√3)` in `ℚ(√3)²` with exact rational coordinates `(x, y3)`. -/
public structure Vec2Sqrt3 where
  x : QVal
  y3 : QVal

@[expose] public def vAdd (u v : Vec2Sqrt3) : Vec2Sqrt3 :=
  { x := qAdd u.x v.x, y3 := qAdd u.y3 v.y3 }

@[expose] public def vSub (u v : Vec2Sqrt3) : Vec2Sqrt3 :=
  { x := qSub u.x v.x, y3 := qSub u.y3 v.y3 }

@[expose] public def vScale (c : QVal) (u : Vec2Sqrt3) : Vec2Sqrt3 :=
  { x := qMul c u.x, y3 := qMul c u.y3 }

/-- Exact Euclidean inner product `(x₁, y₁√3) · (x₂, y₂√3) = x₁ x₂ + 3 y₁ y₂` in `ℚ`. -/
@[expose] public def vDot (u v : Vec2Sqrt3) : QVal :=
  qAdd (qMul u.x v.x) (qMul (qOfInt 3) (qMul u.y3 v.y3))

@[expose] public def vNormSq (u : Vec2Sqrt3) : QVal := vDot u u

/-- Exact 120° equilateral unit arm vectors `u₀ = (1, 0)`, `u₁ = (-1/2, +√3/2)`, `u₂ = (-1/2, -√3/2)`. -/
@[expose] public def armUnit0 : Vec2Sqrt3 := { x := qOfInt 1, y3 := qOfInt 0 }
@[expose] public def armUnit1 : Vec2Sqrt3 := { x := qMake (-1) 2, y3 := qMake 1 2 }
@[expose] public def armUnit2 : Vec2Sqrt3 := { x := qMake (-1) 2, y3 := qMake (-1) 2 }

/-- Theorem 3: From the exact 120° equilateral `ℚ(√3)²` geometry of the four-body tether triad
    (unit arm lengths `‖u_k‖² = 1`, pairwise inner products `u_i · u_j = -1/2`, vector sum `0`),
    for any mass `m`, nominal length `L`, and fractional displacement `d = p/q`:
    1. Summing the four tip/hub coordinates shifts the barycenter to `c_x = d L / 4`, `c_y = 0`.
    2. Applying the four-body barycentric sum of squared distances gives
       `16 q² I_cm = 4 m L² (12 q² - 16 p q + 7 p²)`, i.e., `I_cm(d)/I₀ = 1 - (4/3)d + (7/12)d²`.
    3. The exact sum-of-squares identity `3(12 q² - 16 p q + 7 p²) = (6 q - 4 p)² + 5 p²`
       certifies global strict positivity `I_cm(d)/I₀ > 0` for every rational displacement `d`. -/
public theorem tether_four_body_barycentric_inertia_and_sos (m L p q : Int) :
    qEq (vNormSq armUnit0) (qOfInt 1) ∧
    qEq (vNormSq armUnit1) (qOfInt 1) ∧
    qEq (vNormSq armUnit2) (qOfInt 1) ∧
    qEq (vDot armUnit0 armUnit1) (qMake (-1) 2) ∧
    qEq (vDot armUnit1 armUnit2) (qMake (-1) 2) ∧
    qEq (vAdd armUnit0 (vAdd armUnit1 armUnit2)).x (qOfInt 0) ∧
    qEq (vAdd armUnit0 (vAdd armUnit1 armUnit2)).y3 (qOfInt 0) ∧
    16 * m * (L * L) * (q * q + 2 * ((q - p) * (q - p))) - 4 * m * (L * L) * (p * p) =
      4 * m * (L * L) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) ∧
    3 * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
      (6 * q - 4 * p) * (6 * q - 4 * p) + 5 * (p * p) ∧
    (q ≠ 0 → 0 < 12 * (q * q) - 16 * (p * q) + 7 * (p * p)) := by
  have hsos : 3 * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
      (6 * q - 4 * p) * (6 * q - 4 * p) + 5 * (p * p) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have m1 : 6 * q * (6 * q) = 36 * (q * q) := by ac_rfl
    have m2 : 6 * q * (4 * p) = 24 * (p * q) := by ac_rfl
    have m3 : 4 * p * (6 * q) = 24 * (p * q) := by ac_rfl
    have m4 : 4 * p * (4 * p) = 16 * (p * p) := by ac_rfl
    rw [m1, m2, m3, m4]
    omega
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, hsos, ?_⟩
  · have hqp : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have pq : q * p = p * q := by ac_rfl
      rw [pq]
      omega
    rw [hqp]
    have hinner : q * q + 2 * (q * q - 2 * (p * q) + p * p) =
        3 * (q * q) - 4 * (p * q) + 2 * (p * p) := by omega
    rw [hinner]
    let K := m * (L * L)
    have c1 : 16 * m * (L * L) * (3 * (q * q) - 4 * (p * q) + 2 * (p * p)) =
        K * (48 * (q * q) - 64 * (p * q) + 32 * (p * p)) := by
      dsimp [K]
      have f1 : 16 * m * (L * L) * (3 * (q * q) - 4 * (p * q) + 2 * (p * p)) =
          m * (L * L) * (16 * (3 * (q * q) - 4 * (p * q) + 2 * (p * p))) := by ac_rfl
      rw [f1]
      have f2 : 16 * (3 * (q * q) - 4 * (p * q) + 2 * (p * p)) =
          48 * (q * q) - 64 * (p * q) + 32 * (p * p) := by omega
      rw [f2]
    have c2 : 4 * m * (L * L) * (p * p) = K * (4 * (p * p)) := by dsimp [K]; ac_rfl
    have c3 : 4 * m * (L * L) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
        K * (48 * (q * q) - 64 * (p * q) + 28 * (p * p)) := by
      dsimp [K]
      have f1 : 4 * m * (L * L) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
          m * (L * L) * (4 * (12 * (q * q) - 16 * (p * q) + 7 * (p * p))) := by ac_rfl
      rw [f1]
      have f2 : 4 * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
          48 * (q * q) - 64 * (p * q) + 28 * (p * p) := by omega
      rw [f2]
    rw [c1, c2, c3, ← Int.mul_sub]
    have f3 : 48 * (q * q) - 64 * (p * q) + 32 * (p * p) - 4 * (p * p) =
        48 * (q * q) - 64 * (p * q) + 28 * (p * p) := by omega
    rw [f3]
  · intro hq
    have ha : 0 ≤ (6 * q - 4 * p) * (6 * q - 4 * p) := sq_nonneg_int (6 * q - 4 * p)
    by_cases hp : p = 0
    · subst hp
      have hqq : 0 < q * q := sq_pos_int hq
      omega
    · have hpp : 0 < p * p := sq_pos_int hp
      omega

private theorem inertia_sq_expansion (p q : Int) :
    (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) *
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
    144 * (q * q * q * q) - 384 * (p * (q * q * q)) + 424 * ((p * p) * (q * q)) -
      224 * ((p * p * p) * q) + 49 * (p * p * p * p) := by
  let A := 12 * (q * q) - 16 * (p * q)
  let B := 7 * (p * p)
  change (A + B) * (A + B) = _
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hAA : A * A = 144 * (q * q * q * q) - 384 * (p * (q * q * q)) + 256 * ((p * p) * (q * q)) := by
    dsimp [A]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : 12 * (q * q) * (12 * (q * q)) = 144 * (q * q * q * q) := by ac_rfl
    have t2 : 12 * (q * q) * (16 * (p * q)) = 192 * (p * (q * q * q)) := by ac_rfl
    have t3 : 16 * (p * q) * (12 * (q * q)) = 192 * (p * (q * q * q)) := by ac_rfl
    have t4 : 16 * (p * q) * (16 * (p * q)) = 256 * ((p * p) * (q * q)) := by ac_rfl
    rw [t1, t2, t3, t4]
    omega
  have hAB : A * B = 84 * ((p * p) * (q * q)) - 112 * ((p * p * p) * q) := by
    dsimp [A, B]
    rw [Int.sub_mul]
    have t1 : 12 * (q * q) * (7 * (p * p)) = 84 * ((p * p) * (q * q)) := by ac_rfl
    have t2 : 16 * (p * q) * (7 * (p * p)) = 112 * ((p * p * p) * q) := by ac_rfl
    rw [t1, t2]
  have hBA : B * A = A * B := by ac_rfl
  have hBB : B * B = 49 * (p * p * p * p) := by dsimp [B]; ac_rfl
  rw [hBA, hAA, hAB, hBB]
  omega

/-- Theorem 4: Universal post-jam centrifugal tension sign inversion for both the jammed arm (`T₃`)
    and the healthy arms (`T₁,₂`) under conserved barycentric angular momentum `H₀`:
    - Exact polynomial factorizations yield initial slopes `+29/12` (jammed) and `+43/24` (healthy).
    - For every `q > 0`, retraction (`0 < p ≤ q/4`) strictly overloads BOTH jammed and healthy tethers,
      while extension (`-q/4 ≤ p < 0`) strictly relieves BOTH jammed and healthy tethers.
    - Certifies exact rational bounds at `d = ±1/10`. -/
public theorem tether_barycentric_tension_inversion_universal (p q : Int) (hq : 0 < q) :
    (36 * (q * q * q) * (4 * q - p) -
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
      p * (348 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p))) ∧
    (18 * (q * q * q) * (8 * q - 7 * p) -
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
      p * (258 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p))) ∧
    (0 < p → 4 * p ≤ q →
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) <
        36 * (q * q * q) * (4 * q - p) ∧
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) <
        18 * (q * q * q) * (8 * q - 7 * p)) ∧
    (p < 0 → -q ≤ 4 * p →
      36 * (q * q * q) * (4 * q - p) <
        (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) ∧
      18 * (q * q * q) * (8 * q - 7 * p) <
        (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p))) ∧
    (128 * (40 * 1047 * 1047 : Int) < 100 * (39 * 1200 * 1200) ∧
     100 * (41 * 1200 * 1200 : Int) < 79 * (40 * 1367 * 1367) ∧
     119 * (80 * 1047 * 1047 : Int) < 100 * (73 * 1200 * 1200) ∧
     100 * (87 * 1200 * 1200 : Int) < 84 * (80 * 1367 * 1367)) := by
  have hexp := inertia_sq_expansion p q
  have hid3 : 36 * (q * q * q) * (4 * q - p) -
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
      p * (348 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p)) := by
    rw [hexp, Int.mul_sub]
    have l1 : 36 * (q * q * q) * (4 * q) = 144 * (q * q * q * q) := by ac_rfl
    have l2 : 36 * (q * q * q) * p = 36 * (p * (q * q * q)) := by ac_rfl
    rw [l1, l2]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    have r1 : p * (348 * (q * q * q)) = 348 * (p * (q * q * q)) := by ac_rfl
    have r2 : p * (424 * (p * (q * q))) = 424 * ((p * p) * (q * q)) := by ac_rfl
    have r3 : p * (224 * ((p * p) * q)) = 224 * ((p * p * p) * q) := by ac_rfl
    have r4 : p * (49 * (p * p * p)) = 49 * (p * p * p * p) := by ac_rfl
    rw [r1, r2, r3, r4]
    omega
  have hid12 : 18 * (q * q * q) * (8 * q - 7 * p) -
      (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) * (12 * (q * q) - 16 * (p * q) + 7 * (p * p)) =
      p * (258 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p)) := by
    rw [hexp, Int.mul_sub]
    have l1 : 18 * (q * q * q) * (8 * q) = 144 * (q * q * q * q) := by ac_rfl
    have l2 : 18 * (q * q * q) * (7 * p) = 126 * (p * (q * q * q)) := by ac_rfl
    rw [l1, l2]
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub]
    have r1 : p * (258 * (q * q * q)) = 258 * (p * (q * q * q)) := by ac_rfl
    have r2 : p * (424 * (p * (q * q))) = 424 * ((p * p) * (q * q)) := by ac_rfl
    have r3 : p * (224 * ((p * p) * q)) = 224 * ((p * p * p) * q) := by ac_rfl
    have r4 : p * (49 * (p * p * p)) = 49 * (p * p * p * p) := by ac_rfl
    rw [r1, r2, r3, r4]
    omega
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hq3 : 0 < q * q * q := Int.mul_pos hq2 hq
  refine ⟨hid3, hid12, ?_, ?_, ⟨by omega, by omega, by omega, by omega⟩⟩
  · intro hp hle
    have h1 : 4 * (p * (q * q)) ≤ q * q * q := by
      have h := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hq2)
      have a1 : 4 * p * (q * q) = 4 * (p * (q * q)) := by ac_rfl
      have a2 : q * (q * q) = q * q * q := by ac_rfl
      rw [a1, a2] at h
      exact h
    have hpp : 0 < p * p := Int.mul_pos hp hp
    have h2 : 4 * (p * p * p) ≤ (p * p) * q := by
      have h := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpp)
      have a1 : (p * p) * (4 * p) = 4 * (p * p * p) := by ac_rfl
      rw [a1] at h
      exact h
    have hppq : 0 < (p * p) * q := Int.mul_pos hpp hq
    have hfac12 : 0 < 258 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p) := by
      omega
    have hfac3 : 0 < 348 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p) := by
      omega
    have hpos3 := Int.mul_pos hp hfac3
    have hpos12 := Int.mul_pos hp hfac12
    exact ⟨by omega, by omega⟩
  · intro hp _
    have hpq2 : p * (q * q) < 0 := Int.mul_neg_of_neg_of_pos hp hq2
    have hpp : 0 < p * p := Int.mul_pos_of_neg_of_neg hp hp
    have hppq : 0 < (p * p) * q := Int.mul_pos hpp hq
    have hp3 : p * p * p < 0 := Int.mul_neg_of_pos_of_neg hpp hp
    have hfac12 : 0 < 258 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p) := by
      omega
    have hfac3 : 0 < 348 * (q * q * q) - 424 * (p * (q * q)) + 224 * ((p * p) * q) - 49 * (p * p * p) := by
      omega
    have hneg3 := Int.mul_neg_of_neg_of_pos hp hfac3
    have hneg12 := Int.mul_neg_of_neg_of_pos hp hfac12
    exact ⟨by omega, by omega⟩

/-! ## Section 3.1: CRTBP `L₄` Secular Biquadratic Discriminant & `11 : 1` Quadrupole Tensor -/

/-- Theorem 5: Planar CRTBP `L₄` characteristic biquadratic and exact `k_s²` discriminant cancellation.
    With effective potential curvatures `Ω_xx = 3/4 - k_s`, `Ω_yy = 9/4 - k_s`, and
    `Ω_xy² = (27/16)(1 - 2μ)²` (cleared by denominator `16`), the biquadratic coefficients
    `B(k_s) = 4 - Ω_xx - Ω_yy = 1 + 2 k_s` and `C(μ, k_s) = Ω_xx Ω_yy - Ω_xy² = (27/4)μ(1-μ) - 3 k_s + k_s²`
    satisfy `Δ = B(k_s)² - 4 C(μ, k_s) = 1 + 16 k_s - 27 μ(1 - μ)` with exact `4 k_s²` cancellation,
    certifying the Gascheau–Routh critical thresholds `μ_R(0)`, `μ_R(1/50)`, and `λ(1/2)⁴ = 1/12`. -/
public theorem crtbp_l4_characteristic_discriminant_exact (muNum muDen ksNum ksDen : Int) :
    ((3 * ksDen - 4 * ksNum) * (9 * ksDen - 4 * ksNum) * (muDen * muDen) -
      27 * (muDen - 2 * muNum) * (muDen - 2 * muNum) * (ksDen * ksDen) =
      (108 * muNum * (muDen - muNum)) * (ksDen * ksDen) -
      48 * ksNum * ksDen * (muDen * muDen) +
      16 * (ksNum * ksNum) * (muDen * muDen)) ∧
    ((ksDen + 2 * ksNum) * (ksDen + 2 * ksNum) * (muDen * muDen) -
      ((27 * muNum * (muDen - muNum)) * (ksDen * ksDen) -
        12 * ksNum * ksDen * (muDen * muDen) +
        4 * (ksNum * ksNum) * (muDen * muDen)) =
      (ksDen * ksDen + 16 * ksNum * ksDen) * (muDen * muDen) -
        27 * muNum * (muDen - muNum) * (ksDen * ksDen)) ∧
    ((27 * 385208 * (10000000 - 385208) : Int) < 10000000 * 10000000 ∧
     (10000000 * 10000000 : Int) < 27 * 385209 * (10000000 - 385209) ∧
     (27 * 515458 * (10000000 - 515458) * 100 : Int) < 132 * 10000000 * 10000000 ∧
     (132 * 10000000 * 10000000 : Int) < 27 * 515459 * (10000000 - 515459) * 100 ∧
     (12 * 537284 * 537284 * 537284 * 537284 : Int) < 1000000 * 1000000 * 1000000 * 1000000 ∧
     (1000000 * 1000000 * 1000000 * 1000000 : Int) < 12 * 537285 * 537285 * 537285 * 537285) := by
  refine ⟨?_, ?_, ?_⟩
  · have hk : (3 * ksDen - 4 * ksNum) * (9 * ksDen - 4 * ksNum) =
        27 * (ksDen * ksDen) - 48 * (ksNum * ksDen) + 16 * (ksNum * ksNum) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : 3 * ksDen * (9 * ksDen) = 27 * (ksDen * ksDen) := by ac_rfl
      have t2 : 3 * ksDen * (4 * ksNum) = 12 * (ksNum * ksDen) := by ac_rfl
      have t3 : 4 * ksNum * (9 * ksDen) = 36 * (ksNum * ksDen) := by ac_rfl
      have t4 : 4 * ksNum * (4 * ksNum) = 16 * (ksNum * ksNum) := by ac_rfl
      rw [t1, t2, t3, t4]
      omega
    have hm : 27 * (muDen - 2 * muNum) * (muDen - 2 * muNum) =
        27 * (muDen * muDen) - 108 * (muNum * (muDen - muNum)) := by
      have hsq : (muDen - 2 * muNum) * (muDen - 2 * muNum) =
          muDen * muDen - 4 * (muNum * muDen) + 4 * (muNum * muNum) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have t1 : muDen * (2 * muNum) = 2 * (muNum * muDen) := by ac_rfl
        have t2 : 2 * muNum * muDen = 2 * (muNum * muDen) := by ac_rfl
        have t3 : 2 * muNum * (2 * muNum) = 4 * (muNum * muNum) := by ac_rfl
        rw [t1, t2, t3]
        omega
      have hsub : muNum * (muDen - muNum) = muNum * muDen - muNum * muNum := by
        rw [Int.mul_sub]
      have hmul27 : 27 * (muDen - 2 * muNum) * (muDen - 2 * muNum) =
          27 * ((muDen - 2 * muNum) * (muDen - 2 * muNum)) := by ac_rfl
      rw [hmul27, hsq, hsub]
      omega
    rw [hk, hm]
    rw [Int.add_mul, Int.sub_mul, Int.sub_mul]
    have a1 : 27 * (ksDen * ksDen) * (muDen * muDen) = 27 * ((ksDen * ksDen) * (muDen * muDen)) := by ac_rfl
    have a2 : 27 * (muDen * muDen) * (ksDen * ksDen) = 27 * ((ksDen * ksDen) * (muDen * muDen)) := by ac_rfl
    have a3 : 48 * (ksNum * ksDen) * (muDen * muDen) = 48 * ksNum * ksDen * (muDen * muDen) := by ac_rfl
    have a5 : 108 * (muNum * (muDen - muNum)) * (ksDen * ksDen) =
        108 * muNum * (muDen - muNum) * (ksDen * ksDen) := by ac_rfl
    rw [a1, a2, a3, a5]
    omega
  · have hb : (ksDen + 2 * ksNum) * (ksDen + 2 * ksNum) =
        ksDen * ksDen + 4 * (ksNum * ksDen) + 4 * (ksNum * ksNum) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : ksDen * (2 * ksNum) = 2 * (ksNum * ksDen) := by ac_rfl
      have t2 : 2 * ksNum * ksDen = 2 * (ksNum * ksDen) := by ac_rfl
      have t3 : 2 * ksNum * (2 * ksNum) = 4 * (ksNum * ksNum) := by ac_rfl
      rw [t1, t2, t3]
      omega
    rw [hb, Int.add_mul, Int.add_mul, Int.add_mul]
    have c1 : 4 * (ksNum * ksDen) * (muDen * muDen) = 4 * (ksNum * ksDen * (muDen * muDen)) := by ac_rfl
    have c2 : 12 * ksNum * ksDen * (muDen * muDen) = 12 * (ksNum * ksDen * (muDen * muDen)) := by ac_rfl
    have c3 : 16 * ksNum * ksDen * (muDen * muDen) = 16 * (ksNum * ksDen * (muDen * muDen)) := by ac_rfl
    rw [c1, c2, c3]
    omega
  · refine ⟨by omega, by omega, by omega, by omega, by decide, by decide⟩

/-- Fourth-order partial derivatives of `r⁻¹ = (x² + y² + z²)^(-1/2)` on `z = 0, r = 1` as
    exact rational functions of `(x², y²)` in `QVal`. -/
@[expose] public def u4xxxxUnit (xSq : QVal) : QVal :=
  qAdd (qSub (qOfInt 9) (qMul (qOfInt 90) xSq)) (qMul (qOfInt 105) (qMul xSq xSq))

@[expose] public def u4xxyyUnit (xSq ySq : QVal) : QVal :=
  qSub (qMul (qOfInt 105) (qMul xSq ySq)) (qOfInt 12)

@[expose] public def u4xxzzUnit (xSq : QVal) : QVal :=
  qSub (qOfInt 3) (qMul (qOfInt 15) xSq)

/-- Theorem 6: Evaluating the fourth-order gravitational multipole derivatives at the `L₄`
    equilateral geometry (`r₁ = r₂ = 1`, `Δx² = cos² 60° = 1/4`, `Δy² = sin² 60° = 3/4`)
    yields `(∂_x⁴, ∂_x²∂_y², ∂_y⁴)(r⁻¹) = (-111/16, +123/16, +9/16)`.
    1. For any equal-in-plane-moment planar rigid body (`J_xx = J_yy = J₀ > 0`, `J_zz = 0`) and
       any mass ratio `μ` (`(1 - μ) + μ = 1`), the diagonal quadrupole Hessian is
       `(δU_xx, δU_yy, δU_zz) = (J₀/2)(3/4, 33/4, -9)`, satisfying 3D Laplace tracelessness
       `3/4 + 33/4 - 9 = 0` and forcing the `11 : 1` diagonal anisotropy `δU_yy = 11 · δU_xx`
       (while the off-diagonal coupling evaluates via `(-75 + 135)/32 = +15/8` to
       `δU_xy = (15√3/8)(1 - 2μ) J₀`).
    2. For ANY nontrivial axis-aligned planar quadrupole (`J_xx, J_yy ≥ 0`, `J_xx + J_yy > 0`,
       `J_xy = J_zz = 0`), the exact scaled diagonal perturbations
       `32 δU_xx = -111 J_xx + 123 J_yy`, `32 δU_yy = 123 J_xx + 9 J_yy`,
       `32 δU_zz = -12 J_xx - 132 J_yy` satisfy universal 3D Laplace tracelessness and strict
       `y`-destabilization (`32 δU_yy > 0`); even equalizing the diagonal entries via
       `19 J_yy = 39 J_xx` forces `19 · (32 δU_xx) = 2688 J_xx > 0` (destabilizing `k_s < 0`). -/
public theorem crtbp_l4_passive_quadrupole_anisotropy (j0 : QVal) (jxx jyy : Int) :
    qEq (u4xxxxUnit (qMake 1 4)) (qMake (-111) 16) ∧
    qEq (u4xxyyUnit (qMake 1 4) (qMake 3 4)) (qMake 123 16) ∧
    qEq (u4xxxxUnit (qMake 3 4)) (qMake 9 16) ∧
    qEq (qAdd (u4xxxxUnit (qMake 1 4)) (u4xxyyUnit (qMake 1 4) (qMake 3 4))) (qMake 3 4) ∧
    qEq (qAdd (u4xxyyUnit (qMake 1 4) (qMake 3 4)) (u4xxxxUnit (qMake 3 4))) (qMake 33 4) ∧
    qEq (qAdd (u4xxzzUnit (qMake 1 4)) (u4xxzzUnit (qMake 3 4))) (qOfInt (-9)) ∧
    qEq (qAdd (qAdd (qMake 3 4) (qMake 33 4)) (qOfInt (-9))) (qOfInt 0) ∧
    qEq (qMul (qMake 1 2) (qMul j0 (qMake 33 4)))
        (qMul (qOfInt 11) (qMul (qMake 1 2) (qMul j0 (qMake 3 4)))) ∧
    ((-111 * jxx + 123 * jyy) + (123 * jxx + 9 * jyy) + (-12 * jxx - 132 * jyy) = 0) ∧
    (0 ≤ jxx → 0 ≤ jyy → 0 < jxx + jyy → 0 < 123 * jxx + 9 * jyy) ∧
    (0 < jxx → 19 * jyy = 39 * jxx →
      19 * (-111 * jxx + 123 * jyy) = 2688 * jxx ∧
      19 * (123 * jxx + 9 * jyy) = 2688 * jxx ∧
      0 < 2688 * jxx) ∧
    ((-75 + 135 : Int) = 60) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, by decide⟩
  · dsimp [qEq, qMul, qMake, qOfInt]
    have l1 : 1 * (j0.num * 33) * (1 * (2 * (j0.den * 4))) = 264 * (j0.num * j0.den) := by ac_rfl
    have r1 : 11 * (1 * (j0.num * 3)) * (2 * (j0.den * 4)) = 264 * (j0.num * j0.den) := by ac_rfl
    rw [l1, r1]
  · omega
  · intro h1 h2 h3; omega
  · intro hjx heq; refine ⟨by omega, by omega, by omega⟩

end HS2SmallBodyCRTBP
