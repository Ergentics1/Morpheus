-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Morpheus Paper #17 — Nine-Point Arakawa (1966) Discrete Jacobian (`MorpheusNS17.DiscreteAndCritical`)

Universal 9-point periodic Arakawa discrete Jacobian `J_A = (J_{++} + J_{+×} + J_{×+}) / 12`
on `(ZMod N)²` for every `N ≥ 1`, proving exact pointwise antisymmetry and exact discrete
energy/enstrophy orthogonality `∑ ψ J_A(ψ, ω) = 0`, `∑ ω J_A(ψ, ω) = 0` imported by
`MorpheusNS17.ArakawaEvolution`.
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators

/-- First component `J_{++}` of the 9-point periodic Arakawa discrete Jacobian on `(ZMod N)²`. -/
def arakawaJ_pp {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  let i := p.1
  let j := p.2
  (ψ (i + 1, j) - ψ (i - 1, j)) * (ω (i, j + 1) - ω (i, j - 1)) -
  (ψ (i, j + 1) - ψ (i, j - 1)) * (ω (i + 1, j) - ω (i - 1, j))

/-- Second component `J_{+×}` of the 9-point periodic Arakawa discrete Jacobian on `(ZMod N)²`. -/
def arakawaJ_px {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  let i := p.1
  let j := p.2
  ψ (i + 1, j) * (ω (i + 1, j + 1) - ω (i + 1, j - 1)) -
  ψ (i - 1, j) * (ω (i - 1, j + 1) - ω (i - 1, j - 1)) -
  ψ (i, j + 1) * (ω (i + 1, j + 1) - ω (i - 1, j + 1)) +
  ψ (i, j - 1) * (ω (i + 1, j - 1) - ω (i - 1, j - 1))

/-- Third component `J_{×+}` of the 9-point periodic Arakawa discrete Jacobian on `(ZMod N)²`. -/
def arakawaJ_xp {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  let i := p.1
  let j := p.2
  ω (i, j + 1) * (ψ (i + 1, j + 1) - ψ (i - 1, j + 1)) -
  ω (i, j - 1) * (ψ (i + 1, j - 1) - ψ (i - 1, j - 1)) -
  ω (i + 1, j) * (ψ (i + 1, j + 1) - ψ (i + 1, j - 1)) +
  ω (i - 1, j) * (ψ (i - 1, j + 1) - ψ (i - 1, j - 1))

/-- Normalized 9-point Arakawa (1966) discrete Jacobian `J_A = (J_{++} + J_{+×} + J_{×+}) / 12`. -/
noncomputable def arakawaJ {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  (1 / 12 : ℝ) * (arakawaJ_pp ψ ω p + arakawaJ_px ψ ω p + arakawaJ_xp ψ ω p)

private lemma sum_torus_shift {N : ℕ} [NeZero N] (a b : ZMod N)
    (f : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, f (p.1 + a, p.2 + b) = ∑ p : ZMod N × ZMod N, f p := by
  refine Fintype.sum_equiv (Equiv.addRight (a, b)) _ _ fun p => ?_
  rfl

private lemma arakawaJ_antisymm {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) :
    arakawaJ ψ ω p = -arakawaJ ω ψ p := by
  unfold arakawaJ arakawaJ_pp arakawaJ_px arakawaJ_xp
  ring

private lemma arakawa_sum_energy_pp_px {N : ℕ} [NeZero N] (ψ ω : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, ψ p * (arakawaJ_pp ψ ω p + arakawaJ_px ψ ω p) = 0 := by
  have hexp : ∀ p : ZMod N × ZMod N,
      ψ p * (arakawaJ_pp ψ ω p + arakawaJ_px ψ ω p) =
      (ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1 + 1, p.2 + 1) -
        ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 + 1)) +
      (ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 - 1) -
        ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1 + 1, p.2 - 1)) +
      (ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 + 1) -
        ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 + 1)) +
      (ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 - 1) -
        ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 - 1)) +
      (ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2) -
        ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 + 1, p.2 + 1)) +
      (ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2 + 1) -
        ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 - 1, p.2)) +
      (ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2 - 1) -
        ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 + 1, p.2)) +
      (ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2) -
        ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 - 1, p.2 - 1)) := fun p => by
    unfold arakawaJ_pp arakawaJ_px
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1 + 1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 + 1) := by
    rw [← sum_torus_shift (-1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1 + 1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + -1 + 1 = p.1 := by ring
    have hb : p.1 + -1 = p.1 - 1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hb, hc]; ring
  have h2 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1 + 1, p.2 - 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hc]; ring
  have h3 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 + 1) := by
    rw [← sum_torus_shift (-1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + -1 + 1 = p.1 := by ring
    have hb : p.1 + -1 = p.1 - 1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hb, hc]; ring
  have h4 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 - 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hc]; ring
  have h5 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 + 1, p.2 + 1) := by
    rw [← sum_torus_shift (0 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + 1 - 1 = p.2 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hc]; ring
  have h6 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 - 1, p.2) := by
    rw [← sum_torus_shift (0 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + -1 + 1 = p.2 := by ring
    have hb : p.2 + -1 = p.2 - 1 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hb, hc]; ring
  have h7 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 + 1, p.2) := by
    rw [← sum_torus_shift (0 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + 1 - 1 = p.2 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hc]; ring
  have h8 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 - 1, p.2 - 1) := by
    rw [← sum_torus_shift (0 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + -1 + 1 = p.2 := by ring
    have hb : p.2 + -1 = p.2 - 1 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hb, hc]; ring
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  ring

private lemma arakawa_sum_energy_xp {N : ℕ} [NeZero N] (ψ ω : ZMod N × ZMod N → ℝ) :
    ∑ p : ZMod N × ZMod N, ψ p * arakawaJ_xp ψ ω p = 0 := by
  have hexp : ∀ p : ZMod N × ZMod N,
      ψ p * arakawaJ_xp ψ ω p =
      (ψ (p.1, p.2) * ω (p.1, p.2 + 1) * ψ (p.1 + 1, p.2 + 1) -
        ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 - 1)) +
      (ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 - 1) -
        ψ (p.1, p.2) * ω (p.1, p.2 + 1) * ψ (p.1 - 1, p.2 + 1)) +
      (ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 + 1) -
        ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 + 1, p.2 - 1)) +
      (ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 - 1, p.2 - 1) -
        ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 + 1)) := fun p => by
    unfold arakawaJ_xp
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 + 1) * ψ (p.1 + 1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 - 1) := by
    rw [← sum_torus_shift (-1 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1, p.2 + 1) * ψ (p.1 + 1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + -1 + 1 = p.1 := by ring
    have hb : p.2 + -1 + 1 = p.2 := by ring
    have hc : p.1 + -1 = p.1 - 1 := by ring
    have hd : p.2 + -1 = p.2 - 1 := by ring
    rw [ha, hb, hc, hd]; ring
  have h2 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 + 1) * ψ (p.1 - 1, p.2 + 1) := by
    rw [← sum_torus_shift (-1 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + -1 + 1 = p.1 := by ring
    have hb : p.2 + 1 - 1 = p.2 := by ring
    have hc : p.1 + -1 = p.1 - 1 := by ring
    rw [ha, hb, hc]; ring
  have h3 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 + 1, p.2 - 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hb : p.2 + -1 + 1 = p.2 := by ring
    have hd : p.2 + -1 = p.2 - 1 := by ring
    rw [ha, hb, hd]; ring
  have h4 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 - 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 + 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 - 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hb : p.2 + 1 - 1 = p.2 := by ring
    rw [ha, hb]; ring
  rw [h1, h2, h3, h4]
  ring

/-- Universal 2D 9-point Arakawa (1966) discrete Jacobian antisymmetry, kinetic-energy
orthogonality, and enstrophy orthogonality on `(ZMod N)²` for every `N ≥ 1` (Theorem 2.2). -/
theorem arakawa_jacobian_antisymm_energy_enstrophy (N : ℕ) [NeZero N]
    (ψ ω : ZMod N × ZMod N → ℝ) :
    (∀ p : ZMod N × ZMod N, arakawaJ ψ ω p = -arakawaJ ω ψ p) ∧
    (∑ p : ZMod N × ZMod N, ψ p * arakawaJ ψ ω p = 0) ∧
    (∑ p : ZMod N × ZMod N, ω p * arakawaJ ψ ω p = 0) := by
  have henergy : ∀ f g : ZMod N × ZMod N → ℝ,
      ∑ p : ZMod N × ZMod N, f p * arakawaJ f g p = 0 := by
    intro f g
    have hsplit : ∀ p, f p * arakawaJ f g p =
        (1 / 12 : ℝ) * (f p * (arakawaJ_pp f g p + arakawaJ_px f g p) + f p * arakawaJ_xp f g p) := fun p => by
      unfold arakawaJ
      ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib,
      arakawa_sum_energy_pp_px f g, arakawa_sum_energy_xp f g]
    ring
  refine ⟨arakawaJ_antisymm ψ ω, henergy ψ ω, ?_⟩
  have hsw : ∀ p, ω p * arakawaJ ψ ω p = -(ω p * arakawaJ ω ψ p) := fun p => by
    rw [arakawaJ_antisymm ψ ω p]
    ring
  simp_rw [hsw, Finset.sum_neg_distrib, henergy ω ψ, neg_zero]

end MorpheusNS17
