module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
public import MorpheusNS17.SpectralAlgebra

/-!
# Morpheus Paper #17 — Discrete PDE Conservation & Critical-Space Regularity (`MorpheusNS17.DiscreteAndCritical`)

Canonical Mathlib4 `v4.36.0` proofs over `ZMod N`, `ℝ`, `HasDerivAt`, `intervalIntegral`,
and `HasSum`:
7. Exact universal 2D nine-point Arakawa (1966) discrete Jacobian antisymmetry, kinetic-energy
   conservation, and enstrophy conservation on `(ZMod N)²` for every `N ≥ 1` (Theorem 2.2).
8. Universal 3D divergence-free Lei–Lin Wiener-algebra bilinear frequency kernel (Theorem 3.1).
9. Actual real-calculus `HasDerivAt` + `intervalIntegral` Lei–Lin ODE regularity trap
   `y(T) + (ν - y(0)) ∫₀ᵀ z ≤ y(0)` (Theorem 3.1, Eq. 3.2).
10. Normalized Koch–Tataru `BMO⁻¹` Picard contraction on `[0, R_*]` with exact root
    `R_* = (2 - √2)/4`, Lipschitz constant `1 - 1/√2 < 1`, and uniqueness (Section 3.2, Eq. 3.3).
11. Optimal `θ = 1/3` Marcinkiewicz `L^{3/2}` multiplier `243`, sound linear majorant
    `2.1 C₁ + 4.2 C₂`, and refutation of `2 C₁ + 4 C₂` (Theorem 5.2(2), Eq. 5.1, `NEG-NS4`).
12. Exact finite partial sums and infinite `HasSum` convergence for dyadic `2 C₀` and
    quadrupole `(4/3) C₀` exterior Carleman tails (Theorem 5.2(3), Theory T3).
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

/-- Normalized Koch–Tataru `BMO⁻¹` quadratic Picard operator `T(R) = 1/8 + R²`. -/
noncomputable def ktPicardMap (R : ℝ) : ℝ := (1 / 8 : ℝ) + R ^ 2

/-- Exact certified Koch–Tataru contraction radius `R_* = (2 - √2) / 4`. -/
noncomputable def ktRadius : ℝ := (2 - Real.sqrt 2) / 4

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
    rw [ha, hb, hc]
    ring
  have h2 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1 + 1, p.2 - 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hc]
    ring
  have h3 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 + 1) := by
    rw [← sum_torus_shift (-1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + -1 + 1 = p.1 := by ring
    have hb : p.1 + -1 = p.1 - 1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hb, hc]
    ring
  have h4 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1 + 1, p.2) * ω (p.1, p.2 - 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (0 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1 - 1, p.2) * ω (p.1 - 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hc : p.2 + 0 = p.2 := add_zero p.2
    rw [ha, hc]
    ring
  have h5 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 + 1, p.2 + 1) := by
    rw [← sum_torus_shift (0 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + 1 - 1 = p.2 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hc]
    ring
  have h6 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 - 1, p.2) := by
    rw [← sum_torus_shift (0 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + -1 + 1 = p.2 := by ring
    have hb : p.2 + -1 = p.2 - 1 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hb, hc]
    ring
  have h7 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 + 1, p.2) := by
    rw [← sum_torus_shift (0 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 + 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + 1 - 1 = p.2 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hc]
    ring
  have h8 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ψ (p.1, p.2 - 1) * ω (p.1 - 1, p.2 - 1) := by
    rw [← sum_torus_shift (0 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ψ (p.1, p.2 + 1) * ω (p.1 - 1, p.2))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.2 + -1 + 1 = p.2 := by ring
    have hb : p.2 + -1 = p.2 - 1 := by ring
    have hc : p.1 + 0 = p.1 := add_zero p.1
    rw [ha, hb, hc]
    ring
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
    rw [ha, hb, hc, hd]
    ring
  have h2 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 + 1) * ψ (p.1 - 1, p.2 + 1) := by
    rw [← sum_torus_shift (-1 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + -1 + 1 = p.1 := by ring
    have hb : p.2 + 1 - 1 = p.2 := by ring
    have hc : p.1 + -1 = p.1 - 1 := by ring
    rw [ha, hb, hc]
    ring
  have h3 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 + 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 + 1, p.2 - 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (-1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1 - 1, p.2) * ψ (p.1 - 1, p.2 + 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hb : p.2 + -1 + 1 = p.2 := by ring
    have hd : p.2 + -1 = p.2 - 1 := by ring
    rw [ha, hb, hd]
    ring
  have h4 : ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 - 1, p.2 - 1) =
      ∑ p : ZMod N × ZMod N, ψ (p.1, p.2) * ω (p.1 + 1, p.2) * ψ (p.1 + 1, p.2 + 1) := by
    rw [← sum_torus_shift (1 : ZMod N) (1 : ZMod N)
      (fun p => ψ (p.1, p.2) * ω (p.1, p.2 - 1) * ψ (p.1 - 1, p.2 - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    have ha : p.1 + 1 - 1 = p.1 := by ring
    have hb : p.2 + 1 - 1 = p.2 := by ring
    rw [ha, hb]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- 7. Universal 2D 9-point Arakawa (1966) discrete Jacobian antisymmetry, kinetic-energy
conservation, and enstrophy conservation on `(ZMod N)²` for every `N ≥ 1` (Theorem 2.2, Eq. 2.1). -/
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

/-- 8. Universal 3D divergence-free Lei–Lin Wiener-algebra bilinear frequency kernel inequality:
using `û(p) · p = 0 ⇒ û(p) · q = û(p) · (p + q)` and AM–GM on `‖p‖, ‖q‖` (Theorem 3.1). -/
theorem lei_lin_wiener_bilinear_kernel (p q up uq : Fin 3 → ℝ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) (hdiv : dot3 up p = 0) :
    |dot3 up q| * eucNorm uq / eucNorm (p + q) ≤
      (1 / 2 : ℝ) * ((eucNorm up / eucNorm p) * (eucNorm q * eucNorm uq) +
        (eucNorm p * eucNorm up) * (eucNorm uq / eucNorm q)) := by
  have hp_pos : 0 < eucNorm p := eucNorm_pos_of_ne_zero hp
  have hq_pos : 0 < eucNorm q := eucNorm_pos_of_ne_zero hq
  have hpq_pos : 0 < eucNorm (p + q) := eucNorm_pos_of_ne_zero hpq
  have hup_nn : 0 ≤ eucNorm up := Real.sqrt_nonneg _
  have huq_nn : 0 ≤ eucNorm uq := Real.sqrt_nonneg _
  have hdot_eq : dot3 up q = dot3 up (p + q) := by
    have hadd : dot3 up (p + q) = dot3 up p + dot3 up q := by
      unfold dot3
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    linarith
  have hcs : |dot3 up q| ≤ eucNorm up * eucNorm (p + q) := by
    rw [hdot_eq]
    exact abs_dot3_le_eucNorm_mul up (p + q)
  have hstep1 : |dot3 up q| * eucNorm uq / eucNorm (p + q) ≤ eucNorm up * eucNorm uq := by
    rw [div_le_iff₀ hpq_pos]
    calc |dot3 up q| * eucNorm uq
        ≤ (eucNorm up * eucNorm (p + q)) * eucNorm uq := mul_le_mul_of_nonneg_right hcs huq_nn
      _ = eucNorm up * eucNorm uq * eucNorm (p + q) := by ring
  have hamgm : 1 ≤ (1 / 2 : ℝ) * (eucNorm q / eucNorm p + eucNorm p / eucNorm q) := by
    have hsq : 0 ≤ (eucNorm p - eucNorm q) ^ 2 := sq_nonneg _
    have hmul : 2 * (eucNorm p * eucNorm q) ≤ eucNorm p ^ 2 + eucNorm q ^ 2 := by nlinarith
    have hden : 0 < eucNorm p * eucNorm q := mul_pos hp_pos hq_pos
    have hdiv' : 2 ≤ (eucNorm p ^ 2 + eucNorm q ^ 2) / (eucNorm p * eucNorm q) :=
      (le_div_iff₀ hden).mpr (by linarith)
    have hrew : (eucNorm p ^ 2 + eucNorm q ^ 2) / (eucNorm p * eucNorm q) =
        eucNorm q / eucNorm p + eucNorm p / eucNorm q := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
      ring
    linarith
  have hstep2 : eucNorm up * eucNorm uq ≤
      (1 / 2 : ℝ) * ((eucNorm up / eucNorm p) * (eucNorm q * eucNorm uq) +
        (eucNorm p * eucNorm up) * (eucNorm uq / eucNorm q)) := by
    have hrew : (1 / 2 : ℝ) * ((eucNorm up / eucNorm p) * (eucNorm q * eucNorm uq) +
        (eucNorm p * eucNorm up) * (eucNorm uq / eucNorm q)) =
        ((1 / 2 : ℝ) * (eucNorm q / eucNorm p + eucNorm p / eucNorm q)) * (eucNorm up * eucNorm uq) := by
      ring
    rw [hrew]
    calc eucNorm up * eucNorm uq = 1 * (eucNorm up * eucNorm uq) := (one_mul _).symm
      _ ≤ ((1 / 2 : ℝ) * (eucNorm q / eucNorm p + eucNorm p / eucNorm q)) * (eucNorm up * eucNorm uq) :=
        mul_le_mul_of_nonneg_right hamgm (mul_nonneg hup_nn huq_nn)
  exact le_trans hstep1 hstep2

/-- 9. Actual real-calculus `HasDerivAt` + `intervalIntegral` Lei–Lin ODE regularity trap
(Theorem 3.1, Eq. 3.2): `y' + ν z ≤ y z` with `y(0) < ν`, `z ≥ 0` forces `y(t) ≤ y(0)` on `[0, T]`
and `y(T) + (ν - y(0)) ∫₀ᵀ z(s) ds ≤ y(0)`. -/
theorem lei_lin_wiener_ode_trap (ν T : ℝ) (y y' z : ℝ → ℝ)
    (hT : 0 ≤ T) (hy0 : y 0 < ν)
    (hz_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hy_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (y' t) t)
    (hode : ∀ t ∈ Set.Icc 0 T, y' t + ν * z t ≤ y t * z t) :
    (∀ t ∈ Set.Icc 0 T, y t ≤ y 0) ∧
    y T + (ν - y 0) * ∫ s in (0 : ℝ)..T, z s ≤ y 0 := by
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun t ht => (hy_deriv t ht).continuousAt.continuousWithinAt
  have hy_le : ∀ t ∈ Set.Icc 0 T, y t ≤ y 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₁, ht₁, hyt₁⟩
    let S : Set ℝ := {t ∈ Set.Icc 0 T | y 0 < y t}
    have hS_ne : S.Nonempty := ⟨t₁, ht₁, hyt₁⟩
    have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set t₀ : ℝ := sInf S
    have ht₀_ge : 0 ≤ t₀ := le_csInf hS_ne fun s hs => hs.1.1
    have ht₀_le : t₀ ≤ T := le_trans (csInf_le hS_bdd ⟨ht₁, hyt₁⟩) ht₁.2
    have ht₀_mem : t₀ ∈ Set.Icc 0 T := ⟨ht₀_ge, ht₀_le⟩
    have hyt₀_le : y t₀ ≤ y 0 := by
      by_cases h0 : t₀ = 0
      · rw [h0]
      · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_ge (Ne.symm h0)
        by_contra hgt
        push Not at hgt
        have hcont0 := (hy_deriv t₀ ht₀_mem).continuousAt
        rw [Metric.continuousAt_iff] at hcont0
        rcases hcont0 (y t₀ - y 0) (sub_pos.mpr hgt) with ⟨ε, hε, hball⟩
        let s := max 0 (t₀ - ε / 2)
        have hs_lt : s < t₀ := by
          simp only [s, max_lt_iff]
          exact ⟨ht₀_pos, by linarith⟩
        have hs_mem : s ∈ Set.Icc 0 T := ⟨le_max_left _ _, le_trans (le_of_lt hs_lt) ht₀_le⟩
        have hs_dist : dist s t₀ < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
          have : t₀ - ε / 2 ≤ s := le_max_right _ _
          linarith
        have hys_gt : y 0 < y s := by
          have := hball hs_dist
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).1]
        have hs_in_S : s ∈ S := ⟨hs_mem, hys_gt⟩
        have := csInf_le hS_bdd hs_in_S
        linarith
    have hyt₀_lt_nu : y t₀ < ν := lt_of_le_of_lt hyt₀_le hy0
    have hcont_t₀ := (hy_deriv t₀ ht₀_mem).continuousAt
    rw [Metric.continuousAt_iff] at hcont_t₀
    rcases hcont_t₀ (ν - y t₀) (sub_pos.mpr hyt₀_lt_nu) with ⟨δ, hδ, hball⟩
    let b := min T (t₀ + δ / 2)
    have ht₀_le_b : t₀ ≤ b := le_min ht₀_le (by linarith)
    have hb_le_T : b ≤ T := min_le_left _ _
    have hanti : AntitoneOn y (Set.Icc t₀ b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ b) ?_ ?_ ?_
      · exact hy_cont.mono fun s hs => ⟨le_trans ht₀_ge hs.1, le_trans hs.2 hb_le_T⟩
      · intro s hs
        have hs_icc : s ∈ Set.Icc 0 T :=
          ⟨le_trans ht₀_ge (interior_subset hs).1, le_trans (interior_subset hs).2 hb_le_T⟩
        exact (hy_deriv s hs_icc).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs_sub : s ∈ Set.Icc t₀ b := interior_subset hs
        have hs_icc : s ∈ Set.Icc 0 T := ⟨le_trans ht₀_ge hs_sub.1, le_trans hs_sub.2 hb_le_T⟩
        rw [(hy_deriv s hs_icc).deriv]
        have hs_dist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs_sub.1)]
          have : b ≤ t₀ + δ / 2 := min_le_right _ _
          linarith [hs_sub.2]
        have hys_lt_nu : y s < ν := by
          have := hball hs_dist
          rw [Real.dist_eq] at this
          linarith [(abs_lt.mp this).2]
        have hode_s := hode s hs_icc
        have hz_s := hz_nn s hs_icc
        nlinarith
    by_cases htb : t₀ = T
    · have ht₁_eq : t₁ = T := le_antisymm ht₁.2 (by rw [← htb]; exact csInf_le hS_bdd ⟨ht₁, hyt₁⟩)
      rw [ht₁_eq, ← htb] at hyt₁
      linarith
    · have ht₀_lt_b : t₀ < b := lt_min (lt_of_le_of_ne ht₀_le htb) (by linarith)
      rcases exists_lt_of_csInf_lt hS_ne ht₀_lt_b with ⟨s, hs_in_S, hs_lt_b⟩
      have ht₀_le_s : t₀ ≤ s := csInf_le hS_bdd hs_in_S
      have hys_le : y s ≤ y t₀ := hanti ⟨le_refl t₀, ht₀_le_b⟩ ⟨ht₀_le_s, le_of_lt hs_lt_b⟩ ht₀_le_s
      have : y 0 < y s := hs_in_S.2
      linarith
  refine ⟨hy_le, ?_⟩
  let F : ℝ → ℝ := fun t => y t + (ν - y 0) * ∫ s in (0 : ℝ)..t, z s
  have hF_deriv_int : ∀ t ∈ interior (Set.Icc 0 T),
      HasDerivAt F (y' t + (ν - y 0) * z t) t := by
    intro t ht
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc 0 T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hint : IntervalIntegrable z MeasureTheory.volume 0 t :=
      (hz_cont.mono (Set.Icc_subset_Icc_right (le_of_lt ht.2))).intervalIntegrable_of_Icc (le_of_lt ht.1)
    have hzm : StronglyMeasurableAtFilter z (nhds t) MeasureTheory.volume :=
      (hz_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hzc : ContinuousAt z t := hz_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hprim := intervalIntegral.integral_hasDerivAt_right hint hzm hzc
    exact (hy_deriv t ht_icc).fun_add (hprim.const_mul (ν - y 0))
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    have hz_int : IntervalIntegrable z MeasureTheory.volume 0 T :=
      hz_cont.intervalIntegrable_of_Icc hT
    have hprim_cont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, z s) (Set.Icc 0 T) := by
      have hsub : Set.Icc 0 T ⊆ Set.uIcc 0 T := by rw [Set.uIcc_of_le hT]
      exact (intervalIntegral.continuousOn_primitive_interval' hz_int Set.left_mem_uIcc).mono hsub
    exact hy_cont.add (continuousOn_const.mul hprim_cont)
  have hF_anti : AntitoneOn F (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hF_cont ?_ ?_
    · intro t ht
      exact (hF_deriv_int t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF_deriv_int t ht).deriv]
      have ht_icc : t ∈ Set.Icc 0 T := interior_subset ht
      have hode_t := hode t ht_icc
      have hyt := hy_le t ht_icc
      have hzt := hz_nn t ht_icc
      nlinarith
  have hFT : F T ≤ F 0 := hF_anti ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT
  simpa [F] using hFT

/-- 10. Normalized Koch–Tataru `BMO⁻¹` Picard contraction on `[0, R_*]` with exact root
`R_* = (2 - √2) / 4`, invariance, Lipschitz constant `1 - 1 / √2 < 1`, and fixed-point
uniqueness (Section 3.2, Eq. 3.3). -/
theorem koch_tataru_picard_contraction (x y : ℝ)
    (hx : x ∈ Set.Icc 0 ktRadius) (hy : y ∈ Set.Icc 0 ktRadius) :
    (0 < ktRadius ∧ ktPicardMap ktRadius = ktRadius) ∧
    ktPicardMap x ∈ Set.Icc 0 ktRadius ∧
    |ktPicardMap x - ktPicardMap y| ≤ (1 - 1 / Real.sqrt 2) * |x - y| ∧
    (1 - 1 / Real.sqrt 2 < 1) ∧
    (ktPicardMap x = x → x = ktRadius) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by nlinarith
  have hr_pos : 0 < ktRadius := by
    unfold ktRadius
    linarith
  have hfix : ktPicardMap ktRadius = ktRadius := by
    unfold ktPicardMap ktRadius
    nlinarith [hsq2]
  have h2r : 2 * ktRadius = 1 - 1 / Real.sqrt 2 := by
    unfold ktRadius
    field_simp [ne_of_gt hsqrt2_pos]
    nlinarith [hsq2]
  have hL_lt : 1 - 1 / Real.sqrt 2 < 1 := by
    have : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr hsqrt2_pos
    linarith
  have hinv : ktPicardMap x ∈ Set.Icc 0 ktRadius := by
    constructor
    · unfold ktPicardMap
      positivity
    · rw [← hfix]
      unfold ktPicardMap
      nlinarith [hx.1, hx.2]
  have hcontr : |ktPicardMap x - ktPicardMap y| ≤ (1 - 1 / Real.sqrt 2) * |x - y| := by
    have hdiff : ktPicardMap x - ktPicardMap y = (x + y) * (x - y) := by
      unfold ktPicardMap
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1), ← h2r]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (abs_nonneg _)
  refine ⟨⟨hr_pos, hfix⟩, hinv, hcontr, hL_lt, ?_⟩
  intro hxf
  have hdist : |x - ktRadius| ≤ (1 - 1 / Real.sqrt 2) * |x - ktRadius| := by
    have hr_mem : ktRadius ∈ Set.Icc 0 ktRadius := ⟨le_of_lt hr_pos, le_refl _⟩
    have hc : |ktPicardMap x - ktPicardMap ktRadius| ≤ (1 - 1 / Real.sqrt 2) * |x - ktRadius| := by
      have hdiff : ktPicardMap x - ktPicardMap ktRadius = (x + ktRadius) * (x - ktRadius) := by
        unfold ktPicardMap; ring
      rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg hx.1 hr_mem.1), ← h2r]
      exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) (abs_nonneg _)
    rwa [hxf, hfix] at hc
  have hzero : |x - ktRadius| = 0 := by nlinarith [abs_nonneg (x - ktRadius)]
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- 11. Optimal `θ = 1/3` Marcinkiewicz `L^{3/2}` multiplier `243`, unique optimality on `(0, 1)`,
sound linear majorant `2.1 C₁ + 4.2 C₂`, and refutation of `2 C₁ + 4 C₂` (Theorem 5.2(2), Eq. 5.1,
`NEG-NS4`). -/
theorem marcinkiewicz_l32_optimal_multiplier_and_linear_majorant
    (θ C₁ C₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    (243 ≤ 36 / (θ * (1 - θ) ^ 2)) ∧
    (36 / (θ * (1 - θ) ^ 2) = 243 ↔ θ = 1 / 3) ∧
    (243 * C₁ * C₂ ^ 2 ≤ ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) ^ 3) ∧
    (¬ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 243 * a * b ^ 2 ≤ (2 * a + 4 * b) ^ 3) := by
  have hden_pos : 0 < θ * (1 - θ) ^ 2 := mul_pos hθ0 (sq_pos_of_pos (sub_pos.mpr hθ1))
  have hpoly : 4 - 27 * (θ * (1 - θ) ^ 2) = (1 - 3 * θ) ^ 2 * (4 - 3 * θ) := by ring
  have h43 : 0 < 4 - 3 * θ := by linarith
  have hle_den : 27 * (θ * (1 - θ) ^ 2) ≤ 4 := by
    have : 0 ≤ (1 - 3 * θ) ^ 2 * (4 - 3 * θ) := mul_nonneg (sq_nonneg _) (le_of_lt h43)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hden_pos]
    linarith
  · rw [div_eq_iff (ne_of_gt hden_pos)]
    constructor
    · intro heq
      have h0 : (1 - 3 * θ) ^ 2 * (4 - 3 * θ) = 0 := by linarith
      have hsq0 : (1 - 3 * θ) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt h43)
      linarith [sq_eq_zero_iff.mp hsq0]
    · intro hthird
      rw [hthird]
      norm_num
  · have hamgm : 27 * C₁ * C₂ ^ 2 ≤ (C₁ + 2 * C₂) ^ 3 := by
      have hid : (C₁ + 2 * C₂) ^ 3 - 27 * C₁ * C₂ ^ 2 = (C₁ - C₂) ^ 2 * (C₁ + 8 * C₂) := by ring
      have hnn : 0 ≤ (C₁ - C₂) ^ 2 * (C₁ + 8 * C₂) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hscale : ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) ^ 3 =
        (9261 / 1000 : ℝ) * (C₁ + 2 * C₂) ^ 3 := by ring
    rw [hscale]
    have hnn_c : 0 ≤ C₁ * C₂ ^ 2 := mul_nonneg hC₁ (sq_nonneg C₂)
    nlinarith
  · intro hall
    have hbad := hall 1 1 (by norm_num) (by norm_num)
    norm_num at hbad

/-- 12. Exact finite partial sums and infinite `HasSum` convergence for dyadic `2 C₀` and
quadrupole `(4/3) C₀` exterior Carleman tails (`33.3%` tightening, Theorem 5.2(3), Theory T3). -/
theorem dyadic_and_quadrupole_annular_series (C₀ : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, C₀ * (1 / 2 : ℝ) ^ j = C₀ * (2 - 2 * (1 / 2 : ℝ) ^ m)) ∧
    HasSum (fun j : ℕ => C₀ * (1 / 2 : ℝ) ^ j) (2 * C₀) ∧
    (∑ j ∈ Finset.range m, C₀ * (1 / 4 : ℝ) ^ j = C₀ * ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m))) ∧
    HasSum (fun j : ℕ => C₀ * (1 / 4 : ℝ) ^ j) ((4 / 3 : ℝ) * C₀) := by
  have hgeom2 : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    rw [geom_sum_eq (by norm_num)]
    ring
  have hgeom4 : ∑ j ∈ Finset.range m, (1 / 4 : ℝ) ^ j = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m) := by
    rw [geom_sum_eq (by norm_num)]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, hgeom2]
  · have hs := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left C₀
    convert hs using 1
    ring
  · rw [← Finset.mul_sum, hgeom4]
  · have hs := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left C₀
    convert hs using 1
    ring

end MorpheusNS17
