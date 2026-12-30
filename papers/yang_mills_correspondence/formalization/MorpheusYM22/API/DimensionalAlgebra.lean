-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polymorphic Dimensional Algebra, Derrick Scale Variation, & RG Scaling API

Reusable Mathlib4 `v4.36.0` library (`MorpheusYM22.API.DimensionalAlgebra`) providing:
- Polymorphic half-integer dimensional vector arithmetic (`Fin k → ℤ`, scaled by `2`) and
  exact Buckingham-Π dimensionless nullspace invariance;
- Canonical `d`-dimensional Yang–Mills action, field, coupling, and 1PI power-counting laws;
- Exact `HasDerivAt` Derrick scale-variation derivative separating `d`-dimensional Euclidean
  instantons (`2p - d`) from `(d - 1)`-dimensional static spatial solitons (`2p - (d - 1)`);
- Perturbative 1-loop asymptotic-freedom and 2-loop Caswell–Jones / Banks–Zaks sign laws;
- Exact uniqueness of the tree-level `O(a^2)` Lüscher–Weisz Symanzik improvement pair.
-/

namespace MorpheusYM22.API

@[expose] public section

/-- Polymorphic half-integer dimensional exponent vector (entries represent `2 * [Q]_i`). -/
abbrev HalfDimVec (k : ℕ) := Fin k → ℤ

/-- Product of two dimensional quantities adds their half-integer exponent vectors. -/
def dimMul {k : ℕ} (u v : HalfDimVec k) : HalfDimVec k := fun i => u i + v i

/-- Raising a dimensional quantity to an integer power scales its exponent vector. -/
def dimPow {k : ℕ} (n : ℤ) (u : HalfDimVec k) : HalfDimVec k := fun i => n * u i

/-- A vector is dimensionless iff all half-integer exponents vanish. -/
def isDimensionless {k : ℕ} (u : HalfDimVec k) : Prop := ∀ i : Fin k, u i = 0

/-- Buckingham-Π invariance: any integer linear combination of dimensionless combinations
    remains dimensionless. -/
theorem buckingham_pi_linear_closure {k m : ℕ} (c : Fin m → ℤ) (u : Fin m → HalfDimVec k)
    (hu : ∀ j : Fin m, isDimensionless (u j)) :
    isDimensionless (fun i => ∑ j : Fin m, c j * u j i) := by
  intro i
  apply Finset.sum_eq_zero
  intro j _
  rw [hu j i, mul_zero]

/-- Canonical mass dimension of the Yang–Mills gauge potential `A_μ` in `d` spacetime dimensions. -/
noncomputable def ymDimA (d : ℝ) : ℝ := (d - 2) / 2

/-- Canonical mass dimension of the Yang–Mills field strength `F_{μν}` in `d` spacetime dimensions. -/
noncomputable def ymDimF (d : ℝ) : ℝ := d / 2

/-- Canonical mass dimension of the Yang–Mills gauge coupling `g` in `d` spacetime dimensions. -/
noncomputable def ymDimG (d : ℝ) : ℝ := (4 - d) / 2

/-- Superficial degree of divergence `ω(d, L, E) = (d - 4) * L + 4 - E` of a 1PI gluon diagram. -/
def ymSuperficialDiv (d L E : ℝ) : ℝ := (d - 4) * L + 4 - E

/-- Yang–Mills canonical dimensional homogeneity and unique 4D marginality (`RG-6`). -/
theorem ym_dimensional_homogeneity (d : ℝ) :
    (ymDimG d + ymDimA d = 1)
    ∧ (2 * ymDimF d = d)
    ∧ (ymDimG d = 0 ↔ d = 4)
    ∧ (ymDimG d > 0 ↔ d < 4)
    ∧ (ymDimG d < 0 ↔ d > 4) := by
  unfold ymDimA ymDimF ymDimG
  refine ⟨by ring, by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith, fun h => by linarith⟩,
          ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Exact `HasDerivAt` Derrick scale variation at `λ = 1` for a homogeneous energy/action
    functional `λ ↦ λ^α * E`: `d/dλ|_{λ=1} (λ^α * E) = α * E`. -/
theorem derrick_hasDerivAt_one (α E : ℝ) :
    HasDerivAt (fun lam : ℝ => lam ^ α * E) (α * E) 1 := by
  have h1 : HasDerivAt (fun lam : ℝ => lam ^ α) (α * (1 : ℝ) ^ (α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ α * E) (α * (1 : ℝ) ^ (α - 1) * E) 1 :=
    h1.mul_const E
  simpa using h2

/-- Derrick Euclidean (`2p - d`) vs. static spatial (`2p - (d - 1)`) criticality separation (`NEG-M66`),
    with explicit non-triviality hypothesis `E ≠ 0` for the stationarity equivalences and an explicit
    `E = 0` vanishing witness (`(2*p - d) * 0 = 0` in every dimension). -/
theorem derrick_euclidean_vs_spatial_critical (d p E : ℝ) :
    HasDerivAt (fun lam : ℝ => lam ^ (2 * p - d) * E) ((2 * p - d) * E) 1
    ∧ HasDerivAt (fun lam : ℝ => lam ^ (2 * p - (d - 1)) * E) ((2 * p - (d - 1)) * E) 1
    ∧ (E ≠ 0 → (((2 * (2 : ℝ) - d) * E = 0) ↔ d = 4))
    ∧ (E ≠ 0 → (((2 * (2 : ℝ) - (d - 1)) * E = 0) ↔ d = 5))
    ∧ ((2 * p - d) * (0 : ℝ) = 0)
    ∧ (2 * (2 : ℝ) - 6 = -2)
    ∧ (2 * (2 : ℝ) - (6 - 1) = -1) := by
  refine ⟨derrick_hasDerivAt_one (2 * p - d) E,
          derrick_hasDerivAt_one (2 * p - (d - 1)) E,
          ?_, ?_, mul_zero _, by norm_num, by norm_num⟩
  · intro hE
    rw [mul_eq_zero]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h hE
    · intro hd; left; linarith
  · intro hE
    rw [mul_eq_zero]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h hE
    · intro hd; left; linarith

/-- One-loop Yang–Mills beta numerator `b0_num(N, nf) = 11*N - 2*nf` and two-loop Caswell–Jones
    numerator `3*N*b1 = 34*N^3 - (13*N^2 - 3)*nf`. -/
def rgOneLoopNum (N nf : ℝ) : ℝ := 11 * N - 2 * nf

/-- Cleared two-loop Caswell–Jones beta numerator `3*N*b1 = 34*N^3 - (13*N^2 - 3)*nf`. -/
def rgTwoLoopClearedNum (N nf : ℝ) : ℝ := 34 * N ^ 3 - (13 * N ^ 2 - 3) * nf

/-- Universal asymptotic freedom & Banks–Zaks infrared sign flip. -/
theorem rg_asymptotic_freedom_and_banks_zaks (N nf : ℝ) :
    (rgOneLoopNum N nf > 0 ↔ 2 * nf < 11 * N)
    ∧ (N ≥ 2 → rgTwoLoopClearedNum N 0 ≥ 272)
    ∧ (rgOneLoopNum 3 16 = 1 ∧ rgTwoLoopClearedNum 3 16 = -906) := by
  unfold rgOneLoopNum rgTwoLoopClearedNum
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_, ⟨by norm_num, by norm_num⟩⟩
  intro hN
  have hsq : N ^ 2 ≥ 4 := by nlinarith
  have hcu : N ^ 3 ≥ 8 := by nlinarith
  linarith

/-- Exact uniqueness of tree-level `O(a^2)` Lüscher–Weisz Symanzik coefficients `(5/3, -1/12)`. -/
theorem luscher_weisz_unique (c0 c1 : ℝ) :
    (c0 + 8 * c1 = 1 ∧ c0 + 20 * c1 = 0) ↔ (c0 = 5 / 3 ∧ c1 = -1 / 12) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> norm_num

end

end MorpheusYM22.API
