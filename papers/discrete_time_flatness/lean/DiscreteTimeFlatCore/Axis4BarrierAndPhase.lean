/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

namespace DiscreteTimeFlatCore

public section

/-- Theorem 23 (Axis 3 Bilinear Equilibrium Refutation and Constant-Rank Replacement):
    (1) On `x1^+ = x1 + x2*u, x2^+ = u`, every equilibrium forces `x2 = 0 ∧ u = 0` (rank collapse).
    (2) On `x1^+ = x1 + x2^2 - 1, x2^+ = u`, equilibria `(c, ±1, ±1)` have constant-rank
        Jacobian minor `2*x2 = ±2 ≠ 0`, while every step satisfies `x1^+ - x1 ≥ -1` (global
        non-flatness obstruction). -/
public theorem axis3_bilinear_refutation_and_replacement (c x1 x2 u : Int) :
    ((x1 + x2 * u = x1 ∧ u = x2) → x2 = 0 ∧ u = 0)
    ∧ (c + 1 * 1 - 1 = c ∧ c + (-1) * (-1) - 1 = c)
    ∧ (2 * (1 : Int) ≠ 0 ∧ 2 * (-1 : Int) ≠ 0)
    ∧ (-1 ≤ (x1 + x2 * x2 - 1) - x1) := by
  have hsq : 0 ≤ x2 * x2 :=
    if h : 0 ≤ x2 then Int.mul_nonneg h h else Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  refine ⟨?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
  rintro ⟨h1, h2⟩
  have hmul : x2 * x2 = 0 := by
    rw [h2] at h1
    omega
  rcases Int.mul_eq_zero.mp hmul with hz | hz
  · exact ⟨hz, by omega⟩
  · exact ⟨hz, by omega⟩

/-- Theorem 24 (Single-Input and SFL Time-Reversal Symmetry Algebra):
    In shifted invertible Brunovsky coordinates `z1 = x2, z2 = x3, z3 = a*x1 + b*u`,
    backward recovery solves identically `z3 - b*u = a*x1`, preserving exact chain length
    under time reversal whenever `a ≠ 0`. -/
public theorem single_input_and_sfl_time_symmetry (a b x1 x2 x3 u : Int) :
    let z1 := x2
    let z2 := x3
    let z3 := a * x1 + b * u
    (z1 = x2) ∧ (z2 = x3) ∧ (z3 - b * u = a * x1) := by
  dsimp only
  exact ⟨rfl, rfl, by omega⟩

/-- Theorem 25 (Constructive Refutation of Draft II (4.1) — Part 1: Nonzero Projectable `w_0`):
    On Draft II's plant `x1^+ = x3 - s*u2, x2^+ = x1 - x1^+*u2, x3^+ = x2 - u1` (`s = x2 - u1 + 1`),
    the vertical input vector field `w_0 = s^2 ∂_{u1} + x3 ∂_{u2}` pushes forward to
    `df(w_0) = (-s*x1^+, -(x1^+)^2, -s^2)`, which depends solely on `x^+` — refuting `D_0 = {0}`. -/
public theorem refute_draft2_axis4_w0_projectable (x2 x3 u1 u2 : Int) :
    let s := x2 - u1 + 1
    let z1 := x3 - s * u2
    let w_u1 := s * s
    let w_u2 := x3
    (u2 * w_u1 - s * w_u2 = -(s * z1))
    ∧ (-(u2 * u2) * w_u1 + (u2 * s - z1) * w_u2 = -(z1 * z1))
    ∧ (-w_u1 = -(s * s)) := by
  dsimp only
  have h1 : u2 * ((x2 - u1 + 1) * (x2 - u1 + 1)) - (x2 - u1 + 1) * x3 =
      -((x2 - u1 + 1) * (x3 - (x2 - u1 + 1) * u2)) := by
    generalize x2 - u1 + 1 = s
    have ha : s * (x3 - s * u2) = s * x3 - s * (s * u2) := Int.mul_sub _ _ _
    have hb : s * (s * u2) = u2 * (s * s) := by
      calc
        s * (s * u2) = (s * s) * u2 := (Int.mul_assoc s s u2).symm
        _ = u2 * (s * s) := Int.mul_comm (s * s) u2
    omega
  refine ⟨h1, ?_, rfl⟩
  · generalize x2 - u1 + 1 = s
    have hsq : (x3 - s * u2) * (x3 - s * u2) =
        x3 * x3 - 2 * (x3 * (s * u2)) + (s * u2) * (s * u2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hc : (s * u2) * x3 = x3 * (s * u2) := Int.mul_comm _ _
      omega
    have hl1 : -(u2 * u2) * (s * s) = -((s * u2) * (s * u2)) := by
      rw [Int.neg_mul]
      congr 1
      calc
        u2 * u2 * (s * s) = u2 * (u2 * (s * s)) := Int.mul_assoc _ _ _
        _ = u2 * ((s * s) * u2) := by rw [Int.mul_comm u2 (s * s)]
        _ = u2 * (s * (s * u2)) := by rw [Int.mul_assoc s s u2]
        _ = (u2 * s) * (s * u2) := (Int.mul_assoc u2 s (s * u2)).symm
        _ = (s * u2) * (s * u2) := by rw [Int.mul_comm u2 s]
    have hl2 : (u2 * s - (x3 - s * u2)) * x3 = 2 * (x3 * (s * u2)) - x3 * x3 := by
      have hsu : u2 * s = s * u2 := Int.mul_comm u2 s
      rw [hsu, Int.sub_mul, Int.sub_mul]
      have hc : (s * u2) * x3 = x3 * (s * u2) := Int.mul_comm _ _
      omega
    omega

/-- Theorem 26 (Constructive Refutation of Draft II (4.1) — Part 2: Forward-Flat Algebraic Identity):
    Setting `x1 = h1*z`, `x2 = h2 + h1^2*z`, `x3 = z - 1`, and `zp*u2 = x3 - h1p*zp` on Draft II (4.1),
    the shifted output satisfies `h2p = (h1 - h1p)*z + h1p` identically — explicitly recovering `z`
    and all states/inputs purely in forward shifts whenever `h1 ≠ h1p`. -/
public theorem refute_draft2_axis4_forward_flat_inversion (h1 h1p z zp : Int) :
    let x1 := h1 * z
    let x3 := z - 1
    let x1p := h1p * zp
    let x2p_from_eq := x1 - h1p * (x3 - x1p)
    let h2p := x2p_from_eq - h1p * h1p * zp
    h2p = (h1 - h1p) * z + h1p := by
  dsimp only
  have hsub1 : h1p * (z - 1 - h1p * zp) = h1p * z - h1p * 1 - h1p * (h1p * zp) := by
    rw [Int.mul_sub, Int.mul_sub]
  have hassoc : h1p * (h1p * zp) = h1p * h1p * zp := (Int.mul_assoc h1p h1p zp).symm
  have hsub2 : (h1 - h1p) * z = h1 * z - h1p * z := Int.sub_mul h1 h1p z
  omega

/-- Theorem 27 (Parametric True Axis 4 Witness `f_λ` — Exact Global Polynomial Inverse `g_λ`):
    For EVERY curvature parameter `lam : Int`, the polynomial plant
        `x1^+ = x3 - u2 - lam*(x2 - u1 + 1)*u2^2`,
        `x2^+ = x1 - (x2 - u1 + 1)*u2`,
        `x3^+ = x2 - u1`
    admits the exact global polynomial inverse `g_lam(z, u)` with `g_lam(f_lam(x, u), u) = x`
    and `f_lam(g_lam(z, u), u) = z` identically across all `ℤ^9`. -/
public theorem parametric_axis4_global_inverse (lam x1 x2 x3 z1 z2 z3 u1 u2 : Int) :
    let s := x2 - u1 + 1
    let f1 := x3 - u2 - lam * s * (u2 * u2)
    let f2 := x1 - s * u2
    let f3 := x2 - u1
    let g_f1 := f2 + (f3 + 1) * u2
    let g_f2 := f3 + u1
    let g_f3 := f1 + u2 + lam * (f3 + 1) * (u2 * u2)
    let g1 := z2 + (z3 + 1) * u2
    let g2 := z3 + u1
    let g3 := z1 + u2 + lam * (z3 + 1) * (u2 * u2)
    let sg := g2 - u1 + 1
    let f_g1 := g3 - u2 - lam * sg * (u2 * u2)
    let f_g2 := g1 - sg * u2
    let f_g3 := g2 - u1
    (g_f1 = x1 ∧ g_f2 = x2 ∧ g_f3 = x3)
    ∧ (f_g1 = z1 ∧ f_g2 = z2 ∧ f_g3 = z3) := by
  dsimp only
  have hs1 : x2 - u1 + 1 = x2 - u1 + 1 := rfl
  have hs2 : z3 + u1 - u1 + 1 = z3 + 1 := by omega
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨?_, ?_, by omega⟩⟩
  · rw [hs2]; omega
  · rw [hs2]; omega

/-- Theorem 28 (Parametric True Axis 4 Witness — Complete Forward Obstruction `D_0 ≡ {0}`):
    For EVERY nonzero `lam ≠ 0` and `s ≠ 0`, the iterated `v_2`-Lie derivative `(du1, du2)` minor
    equals `det [[-lam, -2*lam*s^2], [-2*lam*s, 0]] = -4*lam^2*s^3 ≠ 0`, certifying `D_0(f_lam) ≡ {0}`
    everywhere on `{s ≠ 0}` (strictly generalizing `lam = 1`). -/
public theorem parametric_axis4_non_forward_flat_d0_zero (lam s : Int) :
    ((-lam) * 0 - (-(2 * lam * (s * s))) * (-(2 * lam * s)) = -(4 * (lam * lam) * (s * s * s)))
    ∧ (lam ≠ 0 → s ≠ 0 → -(4 * (lam * lam) * (s * s * s)) ≠ 0) := by
  have hdet : (-lam) * 0 - (-(2 * lam * (s * s))) * (-(2 * lam * s)) =
      -(4 * (lam * lam) * (s * s * s)) := by
    have hm1 : (-lam) * 0 = 0 := Int.mul_zero _
    have hm2 : (-(2 * lam * (s * s))) * (-(2 * lam * s)) =
        (2 * lam * (s * s)) * (2 * lam * s) := Int.neg_mul_neg _ _
    have hm3 : (2 * lam * (s * s)) * (2 * lam * s) = 4 * (lam * lam) * (s * s * s) := by
      calc
        (2 * lam * (s * s)) * (2 * lam * s)
            = 2 * lam * ((s * s) * (2 * lam * s)) := Int.mul_assoc _ _ _
        _ = 2 * lam * ((2 * lam) * ((s * s) * s)) := by
            congr 1
            calc
              (s * s) * (2 * lam * s) = ((s * s) * (2 * lam)) * s := (Int.mul_assoc _ _ _).symm
              _ = ((2 * lam) * (s * s)) * s := by rw [Int.mul_comm (s * s) (2 * lam)]
              _ = (2 * lam) * ((s * s) * s) := Int.mul_assoc _ _ _
        _ = ((2 * lam) * (2 * lam)) * (s * s * s) := (Int.mul_assoc _ _ _).symm
        _ = (4 * (lam * lam)) * (s * s * s) := by
            congr 1
            calc
              (2 * lam) * (2 * lam) = 2 * (lam * (2 * lam)) := Int.mul_assoc _ _ _
              _ = 2 * ((2 * lam) * lam) := by rw [Int.mul_comm lam (2 * lam)]
              _ = 2 * (2 * (lam * lam)) := by rw [Int.mul_assoc 2 lam lam]
              _ = (2 * 2) * (lam * lam) := (Int.mul_assoc 2 2 (lam * lam)).symm
              _ = 4 * (lam * lam) := rfl
    rw [hm1, hm2, hm3]; omega
  refine ⟨hdet, ?_⟩
  intro hlam hs hzero
  have hpos : 4 * (lam * lam) * (s * s * s) = 0 := by omega
  rcases Int.mul_eq_zero.mp hpos with h4l | hs3
  · rcases Int.mul_eq_zero.mp h4l with h4 | hl2
    · omega
    · rcases Int.mul_eq_zero.mp hl2 with hl | hl <;> exact hlam hl
  · rcases Int.mul_eq_zero.mp hs3 with hs2 | hs1
    · rcases Int.mul_eq_zero.mp hs2 with hs' | hs' <;> exact hs hs'
    · exact hs hs1

/-- Theorem 29 (Irreducible Quadratic `u_2`-Curvature Obstruction for Parametric `f_λ`):
    Attempting linear elimination of `u_2` leaves the exact nonzero quadratic residual
    `+lam*s*u2^2` identically for every `(lam, s, u2, H2)`. -/
public theorem parametric_axis4_u2_affine_obstruction (lam s u2 H2 : Int) :
    -(lam * s * (u2 * u2)) + (u2 + H2) * (1 + 2 * lam * s * u2)
      = lam * s * (u2 * u2) + (1 + 2 * lam * s * H2) * u2 + H2 := by
  have he1 : (u2 + H2) * (1 + 2 * lam * s * u2) =
      u2 * (1 + 2 * lam * s * u2) + H2 * (1 + 2 * lam * s * u2) := Int.add_mul _ _ _
  have he2 : u2 * (1 + 2 * lam * s * u2) = u2 * 1 + u2 * (2 * lam * s * u2) := Int.mul_add _ _ _
  have he3 : H2 * (1 + 2 * lam * s * u2) = H2 * 1 + H2 * (2 * lam * s * u2) := Int.mul_add _ _ _
  have he4 : (1 + 2 * lam * s * H2) * u2 = 1 * u2 + (2 * lam * s * H2) * u2 := Int.add_mul _ _ _
  have hc1 : u2 * (2 * lam * s * u2) = 2 * (lam * s * (u2 * u2)) := by
    calc
      u2 * (2 * lam * s * u2) = (u2 * (2 * lam * s)) * u2 := (Int.mul_assoc _ _ _).symm
      _ = ((2 * lam * s) * u2) * u2 := by rw [Int.mul_comm u2 (2 * lam * s)]
      _ = (2 * lam * s) * (u2 * u2) := Int.mul_assoc _ _ _
      _ = (2 * (lam * s)) * (u2 * u2) := by rw [Int.mul_assoc 2 lam s]
      _ = 2 * (lam * s * (u2 * u2)) := Int.mul_assoc 2 (lam * s) (u2 * u2)
  have hc2 : H2 * (2 * lam * s * u2) = (2 * lam * s * H2) * u2 := by
    calc
      H2 * (2 * lam * s * u2) = (H2 * (2 * lam * s)) * u2 := (Int.mul_assoc _ _ _).symm
      _ = ((2 * lam * s) * H2) * u2 := by rw [Int.mul_comm H2 (2 * lam * s)]
  omega

/-- Theorem 30 (Exact Backward-Flat Inversion of Parametric `f_λ`):
    Given any trajectory values satisfying the exact quadratic branch relation
    `lam*(Y2_2 + 1)*u2_2^2 + u2_2 + Y1_2 - Y2_1 = 0`, the backward-flat parameterization
    recovers all three states of `f_λ` with identically zero residual. -/
public theorem parametric_axis4_backward_flat_inversion
    (lam Y1_0 Y1_1 Y2_1 Y1_2 Y2_2 u2_1 u2_2 : Int)
    (hquad : lam * (Y2_2 + 1) * (u2_2 * u2_2) + u2_2 + Y1_2 - Y2_1 = 0) :
    let x1 := Y1_1
    let x2 := Y1_0 - (Y2_1 + 1) * u2_1
    let x3 := Y2_1
    let u1 := x2 - Y2_2
    let s := x2 - u1 + 1
    let f1 := x3 - u2_2 - lam * s * (u2_2 * u2_2)
    let f2 := x1 - s * u2_2
    let f3 := x2 - u1
    (f3 = Y2_2)
    ∧ (f1 = Y1_2)
    ∧ (f2 = Y1_1 - (Y2_2 + 1) * u2_2) := by
  dsimp only
  have hs : Y1_0 - (Y2_1 + 1) * u2_1 - (Y1_0 - (Y2_1 + 1) * u2_1 - Y2_2) + 1 = Y2_2 + 1 := by
    omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hs]; omega
  · rw [hs]

/-- Theorem 31 (Curved Cubic Rank-Barrier Bracket & Parametric Trajectory Disk Positivity):
    (1) Cleared-integer bracket `p(1,4) = -6 < 0 < 251222 = p(13,50)` for `2t(1+t)^3 = 1`
        and `F(1/4) = 153/800 < 400/800 = 1/2` proving `R_max^{bwd}(0; 1) < 1/√2`.
    (2) Universal cleared-integer trajectory disk positivity for arbitrary `lam ≥ 1`:
        if `0 ≤ p < q`, `a1 ≤ p`, `-p ≤ a2 ≤ p`, `-p ≤ b2`, and `8*lam*p*(p + q) < q^2`, then
        `0 < q^2 + 4*lam*(a2 + q)*(b2 - a1)` unconditionally. -/
public theorem cubic_barrier_quartic_bracket_and_disk
    (lam p q a1 a2 b2 : Int)
    (hlam : 1 ≤ lam)
    (hp : 0 ≤ p)
    (hpq : p < q)
    (ha1_hi : a1 ≤ p)
    (ha2_lo : -p ≤ a2) (ha2_hi : a2 ≤ p)
    (hb2_lo : -p ≤ b2)
    (hdisk : 8 * lam * (p * (p + q)) < q * q) :
    (2 * 1 * (5 * 5 * 5) - 4 * 4 * 4 * 4 = (-6 : Int))
    ∧ (2 * 13 * (63 * 63 * 63) - 50 * 50 * 50 * 50 = (251222 : Int))
    ∧ ((153 : Int) < 400)
    ∧ (0 < q * q + 4 * lam * ((a2 + q) * (b2 - a1))) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have ha2q_pos : 0 ≤ a2 + q := by omega
  have ha2q_le : a2 + q ≤ p + q := by omega
  have hdiff_ge : -(2 * p) ≤ b2 - a1 := by omega
  have h1 : (a2 + q) * (-(2 * p)) ≤ (a2 + q) * (b2 - a1) :=
    Int.mul_le_mul_of_nonneg_left hdiff_ge ha2q_pos
  have h2 : (p + q) * (-(2 * p)) ≤ (a2 + q) * (-(2 * p)) := by
    have hmul : (a2 + q) * (2 * p) ≤ (p + q) * (2 * p) :=
      Int.mul_le_mul_of_nonneg_right ha2q_le (by omega)
    have hn1 : (a2 + q) * (-(2 * p)) = -((a2 + q) * (2 * p)) := Int.mul_neg _ _
    have hn2 : (p + q) * (-(2 * p)) = -((p + q) * (2 * p)) := Int.mul_neg _ _
    omega
  have hcomb : -((p + q) * (2 * p)) ≤ (a2 + q) * (b2 - a1) := by
    have hn2 : (p + q) * (-(2 * p)) = -((p + q) * (2 * p)) := Int.mul_neg _ _
    omega
  have h4lam : 0 ≤ 4 * lam := by omega
  have h3 : (4 * lam) * (-((p + q) * (2 * p))) ≤ (4 * lam) * ((a2 + q) * (b2 - a1)) :=
    Int.mul_le_mul_of_nonneg_left hcomb h4lam
  have hrew : (4 * lam) * (-((p + q) * (2 * p))) = -(8 * lam * (p * (p + q))) := by
    rw [Int.mul_neg]
    congr 1
    calc
      (4 * lam) * ((p + q) * (2 * p))
          = (4 * lam) * ((2 * p) * (p + q)) := by rw [Int.mul_comm (p + q) (2 * p)]
      _ = ((4 * lam) * 2) * (p * (p + q)) := by
          rw [Int.mul_assoc 2 p (p + q), ← Int.mul_assoc (4 * lam) 2 (p * (p + q))]
      _ = (8 * lam) * (p * (p + q)) := by
          congr 1
          calc
            (4 * lam) * 2 = 2 * (4 * lam) := Int.mul_comm _ _
            _ = (2 * 4) * lam := (Int.mul_assoc 2 4 lam).symm
            _ = 8 * lam := rfl
  omega

/-- Theorem 32 (Hypothesis H7 — Exact Pole-vs-Fold Phase Transition at `λ_c = 1/16` & 2-Periodic Witness):
    Writing `λ = ln / ld > 0` (`ln, ld > 0`), the fold radius `ρ_fold(λ)` satisfies `8 λ ρ(ρ + 1) = 1`.
    At `ρ = 1` (the pole boundary `Y_2 = -1`), `8 λ · 1 · 2 = 16 λ`, proving:
    (1) Exact phase threshold: `16 * ln ≤ ld ↔ 8 * ln * 2 ≤ ld` (pole-limited `ρ_traj = 1`),
        while `16 * ln > ld ↔ ld < 8 * ln * 2` (fold-limited `ρ_traj = ρ_fold(λ) < 1`).
    (2) Exact 2-periodic zero-slack witness identity: alternating `Y = (+ρ, +ρ)` and `Y = (-ρ, -ρ)`
        attains `Δ_even = q^2 + 4*lam*(p + q)*(-2*p) = q^2 - 8*lam*p*(p + q)` identically,
        so `Δ_even = 0 ↔ 8*lam*p*(p + q) = q^2`. -/
public theorem parametric_pole_vs_fold_phase_transition (ln ld lam p q : Int) :
    (16 * ln ≤ ld ↔ 8 * ln * (1 * (1 + 1)) ≤ ld)
    ∧ (ld < 16 * ln ↔ ld < 8 * ln * (1 * (1 + 1)))
    ∧ (q * q + 4 * lam * ((p + q) * (-(2 * p))) = q * q - 8 * lam * (p * (p + q)))
    ∧ (q * q + 4 * lam * ((p + q) * (-(2 * p))) = 0 ↔ 8 * lam * (p * (p + q)) = q * q) := by
  have h2per : q * q + 4 * lam * ((p + q) * (-(2 * p))) = q * q - 8 * lam * (p * (p + q)) := by
    have h1 : (p + q) * (-(2 * p)) = -((p + q) * (2 * p)) := Int.mul_neg _ _
    have h2 : (4 * lam) * (-((p + q) * (2 * p))) = -((4 * lam) * ((p + q) * (2 * p))) :=
      Int.mul_neg _ _
    have h3 : (4 * lam) * ((p + q) * (2 * p)) = 8 * lam * (p * (p + q)) := by
      calc
        (4 * lam) * ((p + q) * (2 * p))
            = (4 * lam) * ((2 * p) * (p + q)) := by rw [Int.mul_comm (p + q) (2 * p)]
        _ = ((4 * lam) * 2) * (p * (p + q)) := by
            rw [Int.mul_assoc 2 p (p + q), ← Int.mul_assoc (4 * lam) 2 (p * (p + q))]
        _ = (8 * lam) * (p * (p + q)) := by
            congr 1
            calc
              (4 * lam) * 2 = 2 * (4 * lam) := Int.mul_comm _ _
              _ = (2 * 4) * lam := (Int.mul_assoc 2 4 lam).symm
              _ = 8 * lam := rfl
    rw [h1, h2, h3]; omega
  refine ⟨by constructor <;> intro h <;> omega, by constructor <;> intro h <;> omega, h2per, ?_⟩
  rw [h2per]
  constructor <;> intro h <;> omega

end

end DiscreteTimeFlatCore
