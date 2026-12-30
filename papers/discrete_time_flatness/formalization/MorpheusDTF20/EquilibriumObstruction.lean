-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusDTF20.Edition2Frontiers

/-!
# Equilibrium-Local Strict Backward-Flatness & Tangent Obstruction on Plant (4.1)

Formalizes the exact dichotomy on Draft II `(3, 2)` Plant (4.1) (`ERR-19` / `NEG-M82`):
1. Step-0 projectability (`w_0 ∈ D_0`) disproves solely `D_0 = {0}`, and generic forward-flatness
   holds on the open dense non-equilibrium locus `{h_1 ≠ h_1^+, z^+ ≠ 0}`.
2. At every equilibrium where `h_1 = x_1 / (x_3 + 1)` is defined, the divisor `h_1 - h_1^+` vanishes
   identically.
3. Under the equilibrium-local definition around the origin, Plant (4.1) is strictly backward-flat
   with explicit smooth backward inverse `Y = (x_1^+, x_3^+)` on `{1 + Y_2 ≠ 0}` (regular at `0`).
4. Along the invariant trajectory family `x_1 = x_2 = 0, x_3 = z_t, u_1 = -z_{t+1},
   u_2 = z_t / (1 + z_{t+1})`, the exact Fréchet derivative obeys
   `dx_2(t + 1) = dx_1(t) - u_2(t) * dx_1(t + 1)`, which by backward induction forces EVERY
   partial derivative `(A_j, B_j)` (`0 ≤ j ≤ R`) of ANY finite-horizon smooth forward
   reconstruction of `(x_1, x_2)` to vanish identically along the family (including at the origin).
-/

namespace MorpheusDTF20

private def prependSeq (c : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | k + 1 => w k

private theorem prependSeq_shift (c : ℝ) (w : ℕ → ℝ) :
    (fun k => prependSeq c w (k + 1)) = w := rfl

private theorem prependSeq_bound {c ε : ℝ} {w : ℕ → ℝ}
    (hc : |c| < ε) (hw : ∀ k, |w k| < ε) :
    ∀ k, |prependSeq c w k| < ε
  | 0 => hc
  | k + 1 => hw k

private theorem one_add_ne_zero_of_abs_lt_one {a : ℝ} (ha : |a| < 1) :
    (1 : ℝ) + a ≠ 0 := by
  have hlt : -1 < a := (abs_lt.mp ha).1
  linarith

private theorem vanishing_step_of_linear_coeff
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w : ℕ → ℝ} (hw : ∀ k, |w k| < ε)
    {a b : Fin 2 → ℝ}
    (hrel : ∀ c : ℝ, |c| < ε → b = -(c / (1 + w 0)) • a) :
    a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    have h0 := hrel 0 (by simpa [abs_zero] using hε0)
    simpa [zero_div, neg_zero, zero_smul] using h0
  have hc_abs : |ε / 2| < ε := by
    rw [abs_of_pos (half_pos hε0)]
    linarith
  have hc_ne : ε / 2 ≠ 0 := ne_of_gt (half_pos hε0)
  have hw0_lt1 : |w 0| < 1 := lt_trans (hw 0) hε1
  have hden : (1 : ℝ) + w 0 ≠ 0 := one_add_ne_zero_of_abs_lt_one hw0_lt1
  have hcoeff_ne : -((ε / 2) / (1 + w 0)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hc_ne hden)
  have h1 := hrel (ε / 2) hc_abs
  rw [hb0] at h1
  have ha0 : a = 0 := by
    rcases smul_eq_zero.mp h1.symm with hzero | ha
    · exact False.elim (hcoeff_ne hzero)
    · exact ha
  exact ⟨ha0, hb0⟩

/-- Universal arbitrary-horizon backward-induction proof that every partial derivative `(A_j, B_j)`
    (`0 ≤ j ≤ R`) of any smooth forward reconstruction of `(x_1, x_2)` vanishes identically along
    the small-amplitude invariant family `x_1 = x_2 = 0, x_3 = z_t` (including at the origin). -/
public theorem draft2_forward_reconstruction_derivatives_vanish
    (R : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (A B : (ℕ → ℝ) → Fin (R + 1) → (Fin 2 → ℝ))
    (hlast : ∀ z : ℕ → ℝ, (∀ k, |z k| < ε) →
      B (fun k => z (k + 1)) (Fin.last R)
        = -(z 0 / (1 + z 1)) • A (fun k => z (k + 1)) (Fin.last R))
    (hstep : ∀ z : ℕ → ℝ, (∀ k, |z k| < ε) → ∀ j : Fin R,
      B (fun k => z (k + 1)) j.castSucc
        = A z j.succ - (z 0 / (1 + z 1)) • A (fun k => z (k + 1)) j.castSucc) :
    ∀ w : ℕ → ℝ, (∀ k, |w k| < ε) → ∀ j : Fin (R + 1), A w j = 0 ∧ B w j = 0 := by
  have hdown : ∀ m : ℕ, (hm : m ≤ R) →
      ∀ w : ℕ → ℝ, (∀ k, |w k| < ε) →
        A w ⟨R - m, by omega⟩ = 0 ∧ B w ⟨R - m, by omega⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ w hw
      have hidx : (⟨R - 0, by omega⟩ : Fin (R + 1)) = Fin.last R := by
        ext
        simp
      rw [hidx]
      exact vanishing_step_of_linear_coeff hε0 hε1 hw fun c hc => by
        simpa [prependSeq, prependSeq_shift] using hlast (prependSeq c w) (prependSeq_bound hc hw)
    | succ m ih =>
      intro hm w hw
      have hprev := ih (by omega)
      let j : Fin R := ⟨R - (m + 1), by omega⟩
      have hj_cast : j.castSucc = ⟨R - (m + 1), by omega⟩ := rfl
      have hj_succ : j.succ = ⟨R - m, by omega⟩ := by
        ext
        dsimp [j]
        omega
      rw [← hj_cast]
      exact vanishing_step_of_linear_coeff hε0 hε1 hw fun c hc => by
        have hrec := hstep (prependSeq c w) (prependSeq_bound hc hw) j
        have hAprev : A (prependSeq c w) j.succ = 0 := by
          rw [hj_succ]
          exact (hprev (prependSeq c w) (prependSeq_bound hc hw)).1
        rw [hAprev, zero_sub] at hrec
        simpa [prependSeq, prependSeq_shift] using hrec
  intro w hw j
  have hmj : R - j.val ≤ R := Nat.sub_le R j.val
  have heq : (⟨R - (R - j.val), by omega⟩ : Fin (R + 1)) = j := by
    ext
    dsimp only
    omega
  simpa [heq] using hdown (R - j.val) hmj w hw

/-- Complete Theorem 7 discharge for Draft II `(3, 2)` Plant (4.1):
    (1) Global `HasFDerivAt` & Step-0 nonzero projectable field `w_0 ∈ D_0` (disproving `D_0 = {0}`);
    (2) Generic non-equilibrium forward-flatness on `{h_1 ≠ h_1^+, z^+ ≠ 0}` paired with exact
        vanishing of `h_1 - h_1^+` at every equilibrium where `h_1` is defined;
    (3) Exact equilibrium-local smooth backward-flat inversion with `Y = (x_1^+, x_3^+)` on
        `{1 + Y_2 ≠ 0}` (regular at the origin `Y = 0`);
    (4) Exact invariant family `x_1 = x_2 = 0, x_3 = z_t, u_1 = -z_{t+1}, u_2 = z_t / (1 + z_{t+1})`,
        exact Fréchet tangent relation `dx_2(t + 1) = dx_1(t) - u_2(t) * dx_1(t + 1)`, and
        universal arbitrary-horizon vanishing of all smooth forward-reconstruction derivatives. -/
public theorem draft2_axis4_plant_generic_vs_equilibrium_local
    (x : Fin 3 → ℝ) (u : Fin 2 → ℝ)
    (h1 h1p h2 z zp : ℝ) (hzp : zp ≠ 0) (hh : h1 ≠ h1p) :
    HasFDerivAt (Function.uncurry draft2F) (draft2DF x u) (x, u)
    ∧ (let s := x 1 - u 0 + 1
       let z1 := draft2F x u 0
       draft2DF x u (0, ![s ^ 2, x 2]) = ![-s * z1, -(z1 ^ 2), -(s ^ 2)])
    ∧ (let xv : Fin 3 → ℝ := ![h1 * z, h2 + h1 ^ 2 * z, z - 1]
       let uv : Fin 2 → ℝ := ![h2 + h1 ^ 2 * z - (zp - 1), (z - 1 - h1p * zp) / zp]
       let h2p := draft2F xv uv 1 - h1p ^ 2 * zp
       h2p = (h1 - h1p) * z + h1p ∧ (h2p - h1p) / (h1 - h1p) = z)
    ∧ (∀ xe : Fin 3 → ℝ, ∀ ue : Fin 2 → ℝ,
        draft2F xe ue = xe → xe 2 + 1 ≠ 0 →
        xe 0 / (xe 2 + 1) - draft2F xe ue 0 / (draft2F xe ue 2 + 1) = 0)
    ∧ (∀ Y1 Y2 : ℕ → ℝ, (∀ k : ℕ, 1 + Y2 k ≠ 0) → ∀ t : ℕ,
        let u2 := fun k => (Y2 (k + 1) - Y1 (k + 2)) / (1 + Y2 (k + 2))
        let xSeq := fun k =>
          ![Y1 (k + 1),
            Y1 k - Y1 (k + 1) * ((Y2 k - Y1 (k + 1)) / (1 + Y2 (k + 1))),
            Y2 (k + 1)]
        let uSeq := fun k => ![xSeq k 1 - Y2 (k + 2), u2 k]
        draft2F (xSeq t) (uSeq t) = xSeq (t + 1)
        ∧ draft2F (xSeq t) (uSeq t) 0 = Y1 (t + 2)
        ∧ draft2F (xSeq t) (uSeq t) 2 = Y2 (t + 2))
    ∧ (∀ zSeq : ℕ → ℝ, (∀ k : ℕ, 1 + zSeq (k + 1) ≠ 0) →
        ∀ t : ℕ, ∀ dx : Fin 3 → ℝ, ∀ du : Fin 2 → ℝ,
          let u2t := zSeq t / (1 + zSeq (t + 1))
          draft2F ![0, 0, zSeq t] ![-zSeq (t + 1), u2t] = ![0, 0, zSeq (t + 1)]
          ∧ draft2DF ![0, 0, zSeq t] ![-zSeq (t + 1), u2t] (dx, du) 1
              = dx 0 - u2t * draft2DF ![0, 0, zSeq t] ![-zSeq (t + 1), u2t] (dx, du) 0)
    ∧ (∀ (R : ℕ) (ε : ℝ), 0 < ε → ε < 1 →
        ∀ (A B : (ℕ → ℝ) → Fin (R + 1) → (Fin 2 → ℝ)),
          (∀ zSeq : ℕ → ℝ, (∀ k, |zSeq k| < ε) →
            B (fun k => zSeq (k + 1)) (Fin.last R)
              = -(zSeq 0 / (1 + zSeq 1)) • A (fun k => zSeq (k + 1)) (Fin.last R)) →
          (∀ zSeq : ℕ → ℝ, (∀ k, |zSeq k| < ε) → ∀ j : Fin R,
            B (fun k => zSeq (k + 1)) j.castSucc
              = A zSeq j.succ
                  - (zSeq 0 / (1 + zSeq 1)) • A (fun k => zSeq (k + 1)) j.castSucc) →
          ∀ w : ℕ → ℝ, (∀ k, |w k| < ε) → ∀ j : Fin (R + 1), A w j = 0 ∧ B w j = 0) := by
  have hbase := refute_draft2_axis4_plant_forward_flat x u h1 h1p h2 z zp hzp hh
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_, ?_, ?_, ?_⟩
  · intro xe ue heq _
    rw [heq, sub_self]
  · intro Y1 Y2 hY2 t
    dsimp only
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hden : 1 + Y2 (t + 2) ≠ 0 := hY2 (t + 2)
    have hstep : draft2F
        ![Y1 (t + 1),
          Y1 t - Y1 (t + 1) * ((Y2 t - Y1 (t + 1)) / (1 + Y2 (t + 1))),
          Y2 (t + 1)]
        ![Y1 t - Y1 (t + 1) * ((Y2 t - Y1 (t + 1)) / (1 + Y2 (t + 1))) - Y2 (t + 2),
          (Y2 (t + 1) - Y1 (t + 2)) / (1 + Y2 (t + 2))]
        = ![Y1 (t + 2),
            Y1 (t + 1) - Y1 (t + 2) * ((Y2 (t + 1) - Y1 (t + 2)) / (1 + Y2 (t + 2))),
            Y2 (t + 2)] := by
      ext i
      fin_cases i
      · simp [draft2F, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden]
        ring
      · simp [draft2F, Matrix.cons_val_zero, Matrix.cons_val_one]
        left
        field_simp [hden]
        ring
      · simp [draft2F, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨hstep, ?_, ?_⟩
    · rw [hstep]
      simp
    · rw [hstep]
      simp
  · intro zSeq hz t dx du
    dsimp only
    have hden : 1 + zSeq (t + 1) ≠ 0 := hz t
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i
      · simp [draft2F, Matrix.cons_val_zero, Matrix.cons_val_one]
        field_simp [hden]
        ring
      · simp [draft2F, Matrix.cons_val_zero, Matrix.cons_val_one]
        left
        field_simp [hden]
        ring
      · simp [draft2F, Matrix.cons_val_zero, Matrix.cons_val_one]
    · simp [draft2DF, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hden]
      ring
  · intro R ε hε0 hε1 A B hlast hstep
    exact draft2_forward_reconstruction_derivatives_vanish R ε hε0 hε1 A B hlast hstep

end MorpheusDTF20
