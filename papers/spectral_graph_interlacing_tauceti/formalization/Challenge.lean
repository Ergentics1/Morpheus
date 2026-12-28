-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Palomar Challenge Surface (`Challenge`) — Morpheus Paper #21 Edition 2 (20/20 Spectral & Open-Problem Suite)

Pure term-mode definitions and 20 standalone universally quantified theorems over
canonical Mathlib4 `v4.36.0` matrix localization, polynomial interlacing,
simple-graph adjacency powers, Ihara–Bass root-circle / functional symmetry,
universal Moore-shell Rayleigh obstructions, perturbed Kesten–McKay resolvent
loop stability, and complete end-to-end closures of Open Problems 1–3 (`K_4`
random `r`-lift peak mechanism and `r = 5` positive-edge onset, exact `√5`
extremal cubic plateau at `n = 16, 18, 20`, Hermitian spectral resolvent / Ward
identity / deterministic edge exclusion, and full `MeasureTheory.IsProbabilityMeasure`
`L^{2p}(ℙ)` loop-hierarchy probabilistic edge rigidity).
-/

namespace MorpheusSGI21Challenge

@[expose] public section

open Matrix Polynomial MeasureTheory Filter
open scoped ENNReal Topology

/-- Pure term-mode deleted row-sum radius `r_i(A) = ∑_{k ≠ i} ‖A i k‖`. -/
public noncomputable def deletedRowSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖A i k‖

/-- Pure term-mode Geršgorin disk union containment `z ∈ G(A)`. -/
public def memGersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i : n, ‖z - A i i‖ ≤ deletedRowSum A i

/-- Pure term-mode Brauer oval-of-Cassini union containment `z ∈ K(A)`. -/
public def memBrauer {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i j : n, i ≠ j ∧ ‖z - A i i‖ * ‖z - A j j‖ ≤ deletedRowSum A i * deletedRowSum A j

/-- Pure term-mode cyclic successor on `Fin k` (`k ≥ 2`). -/
public def cyclicSucc {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)⟩

/-- Pure term-mode Brauer strict-sharpening witness matrix. -/
public def brauerWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 4, 1; 0, 1, 0]

/-- Pure term-mode Brualdi directed 3-cycle witness matrix. -/
public def brualdiCycleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 4]

/-- Pure term-mode reducible Axis-1 witness matrix. -/
public def reducibleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![5, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Pure term-mode 2×2 symmetric diagonal-plus-rank-one matrix. -/
public def diagPlusRankOne (d1 d2 u1 u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1, u1 * u2; u2 * u1, d2 + u2 * u2]

/-- Pure term-mode weakly irreducible 3×3 matrix `M_*` strictly separating all four
    localization inclusions `σ(M_*) ⊊ G^ℝ(M_*) ⊊ B(M_*) ⊊ K(M_*) ⊊ G(M_*)`. -/
public def mStarMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1; 1, 0, 6]

/-- Pure term-mode `n`-dimensional rank-one secular polynomial
    `∏ i, (X - C (d i)) - ∑ i, C (a i) * ∏ j ∈ univ.erase i, (X - C (d j))`. -/
public noncomputable def secularPoly {n : ℕ} (d a : Fin n → ℝ) : ℝ[X] :=
  (∏ i : Fin n, (X - C (d i))) -
    ∑ i : Fin n, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))

/-- Pure term-mode 3×3 diagonal matrix plus two symmetric rank-one updates `u u^T + w w^T`. -/
public def diagPlusTwoRankOne3 (d u w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then d i else 0) + u i * u j + w i * w j

/-- Pure term-mode reduced quartic `Q(y) = y^4 - 12 y^3 + 42 y^2 - 40 y + 6` for `K_4` 3-lifts. -/
public def k4ThreeLiftQuartic (y : ℝ) : ℝ :=
  y ^ 4 - 12 * y ^ 3 + 42 * y ^ 2 - 40 * y + 6

/-- Target 1: Universal Brauer ⊆ Geršgorin containment & strict `K(M) ⊊ G(M)` witness. -/
theorem brauer_oval_subset_gersgorin_and_strict_sharpening :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ),
      memBrauer A z → memGersgorin A z)
    ∧ (memGersgorin brauerWitnessMat (5 : ℂ) ∧ ¬ memBrauer brauerWitnessMat (5 : ℂ)) := by
  sorry

/-- Target 2: Universal Brualdi cycle ⊆ Brauer ovals & strict `B(A) ⊊ K(A)` witness. -/
theorem brualdi_cycle_subset_brauer_and_strict_sharpening :
    (∀ (k : ℕ) (_hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ r i) →
      (∏ i : Fin k, d i ≤ ∏ i : Fin k, r i) →
      ∃ i j : Fin k, i ≠ j ∧ d i * d j ≤ r i * r j)
    ∧ (memBrauer brualdiCycleWitnessMat (1 : ℂ)
      ∧ (∏ i : Fin 3, deletedRowSum brualdiCycleWitnessMat i)
        < (∏ i : Fin 3, ‖(1 : ℂ) - brualdiCycleWitnessMat i i‖)) := by
  sorry

/-- Target 3: Constructive Varga–Brualdi diagonal scaling & Axis-1 reducible obstruction. -/
theorem varga_scaling_outside_brualdi_and_reducible_obstruction :
    (∀ (k : ℕ) (hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 < d i) → (∀ i, 0 < r i) →
      (∏ i : Fin k, r i < ∏ i : Fin k, d i) →
      ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ ∀ i, r i * x (cyclicSucc hk i) < d i * x i)
    ∧ (reducibleWitnessMat.mulVec ![1, 0, 0] = (5 : ℂ) • ![1, 0, 0]
      ∧ deletedRowSum reducibleWitnessMat 1 * deletedRowSum reducibleWitnessMat 2
        < ‖(5 : ℂ) - reducibleWitnessMat 1 1‖ * ‖(5 : ℂ) - reducibleWitnessMat 2 2‖) := by
  sorry

/-- Target 4: Universal 2×2 rank-one expected characteristic polynomial real splitting (MSS core). -/
theorem rank_one_expected_charpoly_splits_2x2
    (d1 d2 u1 u2 v1 v2 p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let E : ℝ[X] :=
      C p * (diagPlusRankOne d1 d2 u1 u2).charpoly
        + C (1 - p) * (diagPlusRankOne d1 d2 v1 v2).charpoly
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E = (X - C r1) * (X - C r2) := by
  sorry

/-- Target 5: Universal 2×2 Cauchy rank-one interlacing theorem. -/
theorem cauchy_rank_one_interlacing_2x2 (d1 d2 u1 u2 : ℝ) (hd : d1 ≤ d2) :
    let q : ℝ[X] := (diagPlusRankOne d1 d2 u1 u2).charpoly
    (0 ≤ q.eval d1 ∧ q.eval d2 ≤ 0)
    ∧ ∃ lam1 lam2 : ℝ, d1 ≤ lam1 ∧ lam1 ≤ d2 ∧ d2 ≤ lam2 ∧ q = (X - C lam1) * (X - C lam2) := by
  sorry

/-- Target 6: Axis-2 sharpness — rank-two symmetric mixture breaks real splitting. -/
theorem rank_two_mixture_breaks_real_splitting :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let p : ℝ[X] := C (1 / 2 : ℝ) * A0.charpoly + C (1 / 2 : ℝ) * A1.charpoly
    (p = X ^ 2 - C 2 * X + C 2)
    ∧ (∀ x : ℝ, 1 ≤ p.eval x)
    ∧ (¬ ∃ r1 r2 : ℝ, p = (X - C r1) * (X - C r2)) := by
  sorry

/-- Target 7: Axis-3 sharpness — universal vertexwise `K_4` closed-walk excess over `SimpleGraph.adjMatrix`. -/
theorem k4_universal_cover_walk_excess (v : Fin 4) :
    let A : Matrix (Fin 4) (Fin 4) ℕ := (⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ
    ((A ^ 2) v v = 3)
    ∧ ((A ^ 3) v v = 6)
    ∧ ((A ^ 4) v v = 21 ∧ 15 < (A ^ 4) v v)
    ∧ ((A ^ 6) v v = 183 ∧ 87 < (A ^ 6) v v) := by
  sorry

/-- Target 8: Universal Alon–Boppana trace spectral floor & sixth-moment `n ≥ 30` cubic bound. -/
theorem alon_boppana_trace_spectral_floor :
    (∀ (n : ℕ) (hn : 2 ≤ n) (d ℓ : ℕ) (T lam : ℝ) (μ : Fin n → ℝ),
      0 ≤ lam →
      μ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = (d : ℝ) →
      (∀ i : Fin n, i ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ → |μ i| ≤ lam) →
      ((n : ℝ) * T ≤ ∑ i : Fin n, (μ i) ^ (2 * ℓ)) →
      (n : ℝ) * T ≤ (d : ℝ) ^ (2 * ℓ) + ((n : ℝ) - 1) * lam ^ (2 * ℓ))
    ∧ (∀ n : ℕ, 30 ≤ n → (3 : ℝ) ^ 6 + ((n : ℝ) - 1) * (2 : ℝ) ^ 6 < (n : ℝ) * 87) := by
  sorry

/-- Target 9: Simultaneous four-link strict separation on `M_*` and universal multi-cycle Neumann scaling residual identity. -/
theorem mstar_four_link_separation_and_global_neumann_residual :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (x : n → ℝ),
      (∀ i, 0 < x i) →
      (∀ i, 0 < ‖z - A i i‖) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j = ‖z - A i i‖ * (x i - 1)) →
      ∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i = ‖z - A i i‖ * (1 - (x i)⁻¹)
        ∧ (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j) / x i < ‖z - A i i‖)
    ∧ (memGersgorin mStarMat (2 : ℂ) ∧ ¬ memBrauer mStarMat (2 : ℂ))
    ∧ (memBrauer mStarMat ((23 / 4 : ℝ) : ℂ)
        ∧ deletedRowSum mStarMat 0 * deletedRowSum mStarMat 1
            < ‖((23 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ * ‖((23 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
        ∧ (∏ i : Fin 3, deletedRowSum mStarMat i)
            < ∏ i : Fin 3, ‖((23 / 4 : ℝ) : ℂ) - mStarMat i i‖)
    ∧ (‖((5 / 4 : ℝ) : ℂ) - mStarMat 0 0‖ * ‖((5 / 4 : ℝ) : ℂ) - mStarMat 1 1‖
          ≤ deletedRowSum mStarMat 0 * deletedRowSum mStarMat 1
        ∧ ∃ x : Fin 3 → ℝ, (∀ i, 0 < x i) ∧
          ∀ i, (∑ j ∈ Finset.univ.erase i, ‖mStarMat i j‖ * x j) / x i
            < ‖((5 / 4 : ℝ) : ℂ) - mStarMat i i‖)
    ∧ ((∀ x : Fin 3 → ℝ, (∀ i, 0 < x i) →
          ∃ i : Fin 3, ‖(1 : ℂ) - mStarMat i i‖ * x i
            ≤ ∑ j ∈ Finset.univ.erase i, ‖mStarMat i j‖ * x j)
        ∧ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - mStarMat).det = (-1 : ℂ)) := by
  sorry

/-- Target 10: Universal equimodular boundary realization over arbitrary `Matrix n n ℂ`. -/
theorem equimodular_boundary_realization_universal
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) (u : n → ℝ)
    (hu : ∀ i, 0 < u i) (hz : ∀ i, z ≠ A i i)
    (hperron : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * u j = ‖z - A i i‖ * u i) :
    ∃ B : Matrix n n ℂ,
      (∀ i, B i i = A i i)
      ∧ (∀ i j, ‖B i j‖ = ‖A i j‖)
      ∧ (∀ i, (u i : ℂ) ≠ 0)
      ∧ B.mulVec (fun j => (u j : ℂ)) = z • (fun j => (u j : ℂ)) := by
  sorry

/-- Target 11: Universal `n`-dimensional rank-one secular collapse, diagonal pole sign alternation, and exact `3×3` two-summand mixed-minor identity. -/
theorem rank_one_secular_collapse_and_pole_alternation :
    (∀ (n m : ℕ) (d : Fin n → ℝ) (p : Fin m → ℝ) (v : Fin m → Fin n → ℝ),
      (∑ s : Fin m, p s = 1) →
      (∑ s : Fin m, C (p s) * secularPoly d (fun i => (v s i) ^ 2))
        = secularPoly d (fun i => ∑ s : Fin m, p s * (v s i) ^ 2))
    ∧ (∀ (n : ℕ) (d A : Fin n → ℝ) (k : Fin n),
      (secularPoly d A).eval (d k) = -(A k) * ∏ j ∈ Finset.univ.erase k, (d k - d j))
    ∧ (∀ (d u w : Fin 3 → ℝ) (x : ℝ),
      (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - diagPlusTwoRankOne3 d u w).det =
        (x - d 0) * (x - d 1) * (x - d 2)
        - (u 0 ^ 2 + w 0 ^ 2) * (x - d 1) * (x - d 2)
        - (u 1 ^ 2 + w 1 ^ 2) * (x - d 0) * (x - d 2)
        - (u 2 ^ 2 + w 2 ^ 2) * (x - d 0) * (x - d 1)
        + (u 0 * w 1 - u 1 * w 0) ^ 2 * (x - d 2)
        + (u 0 * w 2 - u 2 * w 0) ^ 2 * (x - d 1)
        + (u 1 * w 2 - u 2 * w 1) ^ 2 * (x - d 0)) := by
  sorry

/-- Target 12: Unconditional `m = 2` real multiaffine Rayleigh equivalence (`bc - ad ≥ 0`) and elementary Pólya–Schur `(1 - ∂_z)` stability step. -/
theorem rayleigh_m2_unconditional_iff_and_polya_schur_step :
    (∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      ((∀ u1 u2 : ℂ, 0 < u1.im → 0 < u2.im →
          (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) ≠ 0)
        ↔ 0 ≤ b * c - a * d))
    ∧ (∀ z ζ : ℂ, 0 < z.im → ζ.im ≤ 0 →
      z - ζ ≠ 0 ∧ 0 < (-(1 / (z - ζ))).im) := by
  sorry

/-- Target 13: Universal `d`-regular Moore-shell Rayleigh identity, sharp `n ≥ 14` cubic closure, and bipartite cubic obstructions (`n ≥ 24, 32`). -/
theorem universal_moore_shell_obstruction_and_exact_n14_cubic_closure :
    (∀ (d nu k : ℝ), nu ^ 2 + nu = d - 1 →
      let a0 := -(d * nu)
      let a1 := nu - (d - 1)
      (a0 + d * a1 + d * (d - 1) = 0)
      ∧ ((2 * d * a0 * a1 + 2 * d * (d - 1) * a1 + (d * (d - 1) ^ 2 - k))
          - nu * (a0 ^ 2 + d * a1 ^ 2 + d * (d - 1)) = -k))
    ∧ (∀ μ : ℝ, |μ| ≤ 2 → μ ^ 4 - 4 * μ ^ 2 ≤ 0)
    ∧ (∀ (k : ℝ), 0 < k → (-2 : ℝ) - k / 90 < -2)
    ∧ (∀ (n : ℕ), 24 ≤ n → 2 * (3 : ℝ) ^ 6 + ((n : ℝ) - 2) * (Real.sqrt 3) ^ 6 < (n : ℝ) * 87)
    ∧ (∀ (n : ℕ), 32 ≤ n → 2 * ((3 : ℝ) ^ 4 - 4 * (3 : ℝ) ^ 2) < 3 * (n : ℝ)) := by
  sorry

/-- Target 14: Ramanujan–Ihara root-circle equivalence, completed spectral functional equation `Ξ_G(1/((d-1)u)) = Ξ_G(u)`, and weighted 2×2 Schur edge block. -/
theorem ihara_bass_ramanujan_circle_and_completed_functional_eq :
    (∀ (d μ : ℝ) (ν : ℂ), 2 ≤ d →
      ν ^ 2 - (μ : ℂ) * ν + ((d - 1 : ℝ) : ℂ) = 0 →
      (‖ν‖ = Real.sqrt (d - 1) ↔ |μ| ≤ 2 * Real.sqrt (d - 1)))
    ∧ (∀ (d μ : ℝ) (u : ℂ), 2 ≤ d → u ≠ 0 →
      let s : ℂ := ((Real.sqrt (d - 1) : ℝ) : ℂ)
      let v : ℂ := 1 / (((d - 1 : ℝ) : ℂ) * u)
      (s * v)⁻¹ * (1 - (μ : ℂ) * v + ((d - 1 : ℝ) : ℂ) * v ^ 2)
        = (s * u)⁻¹ * (1 - (μ : ℂ) * u + ((d - 1 : ℝ) : ℂ) * u ^ 2))
    ∧ (∀ (u w : ℂ), (!![(1 : ℂ), u * w; u * w, 1]).det = 1 - u ^ 2 * w ^ 2) := by
  sorry

/-- Target 15: Exact Kesten–McKay cavity/root resolvent loop equations and non-perturbative bulk stability bound `‖δ‖ ≤ 2‖E‖/‖s‖`. -/
theorem kesten_mckay_loop_equations_and_perturbed_stability_bound :
    (∀ (d z m_cav m_d : ℂ),
      (d - 1) * m_cav ^ 2 + z * m_cav + 1 = 0 →
      (z + d * m_cav) * m_d + 1 = 0 →
      (d ^ 2 - z ^ 2) * m_d ^ 2 + (d - 2) * z * m_d + (d - 1) = 0
      ∧ ((d - 2) * z) ^ 2 - 4 * (d ^ 2 - z ^ 2) * (d - 1) = d ^ 2 * (z ^ 2 - 4 * (d - 1)))
    ∧ (∀ (d z m_cav m E : ℂ),
      (d - 1) * m_cav ^ 2 + z * m_cav + 1 = 0 →
      (d - 1) * m ^ 2 + z * m + 1 = E →
      let s := 2 * (d - 1) * m_cav + z
      let δ := m - m_cav
      s ^ 2 = z ^ 2 - 4 * (d - 1) ∧ (d - 1) * δ ^ 2 + s * δ = E)
    ∧ (∀ (d : ℝ) (s E w sq : ℂ),
      2 ≤ d → s ≠ 0 →
      ‖E‖ ≤ ‖s‖ ^ 2 / (4 * (d - 1)) →
      w = 4 * ((d - 1 : ℝ) : ℂ) * E / s ^ 2 →
      sq ^ 2 = 1 + w → 0 ≤ sq.re →
      let δ := 2 * E / (s * (1 + sq))
      ‖w‖ ≤ 1 ∧ ((d - 1 : ℝ) : ℂ) * δ ^ 2 + s * δ = E ∧ ‖δ‖ ≤ 2 * ‖E‖ / ‖s‖) := by
  sorry

/-- Target 16: `K_4` matching polynomial root separation and exact 216-covering 3-lift Ramanujan strip root enclosure `(-√7, √7) ⊊ (-2√2, 2√2)`. -/
theorem k4_matching_poly_and_3lift_ramanujan_root_enclosure :
    (Real.sqrt 5 < Real.sqrt (3 + Real.sqrt 6)
      ∧ Real.sqrt (3 + Real.sqrt 6) < 2 * Real.sqrt 2)
    ∧ (∀ x : ℝ, (x ^ 4 - 6 * x ^ 2 + 3) ^ 2 - 4 * x ^ 2 - 3
        = x ^ 8 - 12 * x ^ 6 + 42 * x ^ 4 - 40 * x ^ 2 + 6)
    ∧ (∃ y1 y2 y3 y4 : ℝ,
        0 < y1 ∧ y1 < 1 ∧ 1 < y2 ∧ y2 < 2 ∧ 2 < y3 ∧ y3 < 5 ∧ 5 < y4 ∧ y4 < 7
        ∧ k4ThreeLiftQuartic y1 = 0 ∧ k4ThreeLiftQuartic y2 = 0
        ∧ k4ThreeLiftQuartic y3 = 0 ∧ k4ThreeLiftQuartic y4 = 0)
    ∧ (Real.sqrt 7 < 2 * Real.sqrt 2) := by
  sorry

/-- Pure term-mode real adjacency matrix of a 3-regular graph from its neighbor function. -/
public def cubicAdjMat {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j = nbr i 0 ∨ j = nbr i 1 ∨ j = nbr i 2 then 1 else 0

/-- Pure term-mode `4×4` Hermitian single-edge twisted `K_4` adjacency matrix `H(θ)`. -/
public noncomputable def twistedK4Mat (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 1;
     1, 0, Complex.exp ((θ : ℂ) * Complex.I), 1;
     1, Complex.exp (-((θ : ℂ) * Complex.I)), 0, 1;
     1, 1, 1, 0]

/-- Pure term-mode `r = 3` negative-edge non-Ramanujan cubic factor `x^3 + x^2 - 5x + 1`. -/
public def op1Lift3Cubic (x : ℝ) : ℝ :=
  x ^ 3 + x ^ 2 - 5 * x + 1

/-- Pure term-mode `r = 4` Class-1 negative-edge non-Ramanujan quintic factor. -/
public def op1Lift4Quintic (x : ℝ) : ℝ :=
  x ^ 5 + x ^ 4 - 10 * x ^ 3 - 6 * x ^ 2 + 21 * x + 1

/-- Pure term-mode `r = 4` Class-2 negative-edge non-Ramanujan octic factor. -/
public def op1Lift4Octic (x : ℝ) : ℝ :=
  x ^ 8 - 16 * x ^ 6 + 2 * x ^ 5 + 80 * x ^ 4 - 20 * x ^ 3 - 127 * x ^ 2 + 48 * x + 4

/-- Pure term-mode `20`-vertex non-Abelian `5`-lift of `K_4` neighbor table (OP1 onset witness). -/
public def k4Lift5PosNbr (i : Fin 20) : Fin 3 → Fin 20 :=
  match i.1 with
  | 0 => ![5, 10, 15] | 1 => ![6, 11, 16] | 2 => ![7, 12, 17] | 3 => ![8, 13, 18]
  | 4 => ![9, 14, 19] | 5 => ![0, 11, 15] | 6 => ![1, 10, 17] | 7 => ![2, 13, 16]
  | 8 => ![3, 12, 19] | 9 => ![4, 14, 18] | 10 => ![0, 6, 15] | 11 => ![1, 5, 16]
  | 12 => ![2, 8, 17] | 13 => ![3, 7, 18] | 14 => ![4, 9, 19] | 15 => ![0, 5, 10]
  | 16 => ![1, 7, 11] | 17 => ![2, 6, 12] | 18 => ![3, 9, 13] | _ => ![4, 8, 14]

/-- Pure term-mode `16`-vertex unique non-bipartite cubic minimizer (`V_4`-lift of `K_4`). -/
public def cubicMin16Nbr (i : Fin 16) : Fin 3 → Fin 16 :=
  match i.1 with
  | 0 => ![3, 8, 14] | 1 => ![2, 3, 4] | 2 => ![1, 3, 13] | 3 => ![0, 1, 2]
  | 4 => ![1, 5, 6] | 5 => ![4, 10, 11] | 6 => ![4, 8, 9] | 7 => ![9, 11, 15]
  | 8 => ![0, 6, 9] | 9 => ![6, 7, 8] | 10 => ![5, 11, 13] | 11 => ![5, 7, 10]
  | 12 => ![13, 14, 15] | 13 => ![2, 10, 12] | 14 => ![0, 12, 15] | _ => ![7, 12, 14]

/-- Pure term-mode `18`-vertex unique non-bipartite cubic minimizer (`4`-inflated Petersen). -/
public def cubicMin18Nbr (i : Fin 18) : Fin 3 → Fin 18 :=
  match i.1 with
  | 0 => ![6, 7, 16] | 1 => ![12, 13, 17] | 2 => ![14, 15, 17] | 3 => ![5, 7, 12]
  | 4 => ![5, 8, 9] | 5 => ![3, 4, 14] | 6 => ![0, 7, 11] | 7 => ![0, 3, 6]
  | 8 => ![4, 9, 16] | 9 => ![4, 8, 10] | 10 => ![9, 11, 13] | 11 => ![6, 10, 15]
  | 12 => ![1, 3, 13] | 13 => ![1, 10, 12] | 14 => ![2, 5, 15] | 15 => ![2, 11, 14]
  | 16 => ![0, 8, 17] | _ => ![1, 2, 16]

/-- Pure term-mode `20`-vertex unique non-bipartite cubic minimizer (Regular Dodecahedron). -/
public def cubicMin20DodecNbr (i : Fin 20) : Fin 3 → Fin 20 :=
  match i.1 with
  | 0 => ![10, 12, 16] | 1 => ![15, 17, 18] | 2 => ![3, 5, 18] | 3 => ![2, 10, 17]
  | 4 => ![5, 6, 19] | 5 => ![2, 4, 11] | 6 => ![4, 7, 8] | 7 => ![6, 11, 12]
  | 8 => ![6, 9, 13] | 9 => ![8, 15, 19] | 10 => ![0, 3, 11] | 11 => ![5, 7, 10]
  | 12 => ![0, 7, 13] | 13 => ![8, 12, 14] | 14 => ![13, 15, 16] | 15 => ![1, 9, 14]
  | 16 => ![0, 14, 17] | 17 => ![1, 3, 16] | 18 => ![1, 2, 19] | _ => ![4, 9, 18]

/-- Pure term-mode spectral resolvent `G(H, z) = U * diag((λ_k - z)⁻¹) * Uᴴ`. -/
public noncomputable def hermitianResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) : Matrix n n ℂ :=
  (hH.eigenvectorUnitary : Matrix n n ℂ)
    * Matrix.diagonal (fun k : n => ((hH.eigenvalues k : ℂ) - z)⁻¹)
    * star (hH.eigenvectorUnitary : Matrix n n ℂ)

/-- Pure term-mode normalized Stieltjes transform `m_N(H, z) = |n|⁻¹ * tr(G(H, z))`. -/
public noncomputable def normalizedStieltjes {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (z : ℂ) : ℂ :=
  ((Fintype.card n : ℂ))⁻¹ * (hermitianResolvent hH z).trace

/-- Pure term-mode arbitrary-order `k`-point resolvent product `G(H, z₁) ⋯ G(H, z_k)`. -/
public noncomputable def multiResolvent {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : List ℂ → Matrix n n ℂ
  | [] => 1
  | z :: zs => hermitianResolvent hH z * multiResolvent hH zs

/-- Target 17 (OP1): Analytic single-edge twist `K_4` determinant, `r ∈ {2,3,4,5}` vs. `r = 6`
    positive-edge threshold separation, `r = 3, 4` negative-edge IVT roots, non-Abelian `r = 5`
    positive-edge onset on a `20×20` lift matrix, and exact non-monotonic lift peak inequalities. -/
theorem op1_k4_lift_peak_mechanism_and_r5_onset :
    (∀ (θ : ℝ) (x : ℂ),
      (twistedK4Mat θ).IsHermitian
      ∧ (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - twistedK4Mat θ).det
          = (x + 1) * (x ^ 3 - x ^ 2 - 5 * x + 1 - 4 * Complex.cos (θ : ℂ)))
    ∧ (let g := fun (θ x : ℝ) => x ^ 3 - x ^ 2 - 5 * x + 1 - 4 * Real.cos θ
       0 < g Real.pi (2 * Real.sqrt 2)
       ∧ 0 < g (2 * Real.pi / 3) (2 * Real.sqrt 2)
       ∧ 0 < g (Real.pi / 2) (2 * Real.sqrt 2)
       ∧ 0 < g (2 * Real.pi / 5) (2 * Real.sqrt 2)
       ∧ g (Real.pi / 3) (2 * Real.sqrt 2) < 0
       ∧ ∃ μ ∈ Set.Ioo (2 * Real.sqrt 2) (3 : ℝ), g (Real.pi / 3) μ = 0)
    ∧ ((∃ μ ∈ Set.Ioo (-3 : ℝ) (-(2 * Real.sqrt 2)), op1Lift3Cubic μ = 0)
       ∧ (∃ μ ∈ Set.Ioo (-3 : ℝ) (-(2 * Real.sqrt 2)), op1Lift4Quintic μ = 0)
       ∧ (∃ μ ∈ Set.Ioo (-3 : ℝ) (-(2 * Real.sqrt 2)), op1Lift4Octic μ = 0))
    ∧ ((cubicAdjMat k4Lift5PosNbr).IsHermitian
       ∧ cubicAdjMat k4Lift5PosNbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
       ∧ ∃ (μ : ℝ) (u : Fin 20 → ℝ),
           u ≠ 0 ∧ (∑ i : Fin 20, u i = 0)
           ∧ cubicAdjMat k4Lift5PosNbr *ᵥ u = μ • u
           ∧ 2 * Real.sqrt 2 < μ)
    ∧ ((158 : ℝ) / 194 < 6 / 7 ∧ (6 : ℝ) / 7 < 11808 / 12858 ∧ 11808 + 186 + 864 = 12858) := by
  sorry

/-- Target 18 (OP2): Universal `d`-regular quartic-moment spectral floor (`λ > 2` for all cubic
    graphs with `n ≥ 16`) and exact extremal `√5` plateau at `n = 16, 18, 20` (`G_{16}^*`,
    `G_{18}^*`, and Regular Dodecahedron) with minimal-polynomial spectral containment and
    explicit `±√5` nontrivial eigenvectors on `1^⊥`. -/
theorem op2_extremal_cubic_n16_n18_n20_exact_sqrt5_plateau :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = d) →
      ((G.adjMatrix ℕ ^ 2).trace = d * Fintype.card V)
        ∧ (d * (2 * d - 1) * Fintype.card V ≤ (G.adjMatrix ℕ ^ 4).trace))
    ∧ (∀ (m : ℕ) (hm : 16 ≤ m) (lam : ℝ) (μ : Fin m → ℝ),
      μ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 15) hm⟩ = 3 →
      (∀ i : Fin m, i ≠ ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 15) hm⟩ → |μ i| ≤ lam) →
      (∑ i : Fin m, (μ i) ^ 2 = 3 * (m : ℝ)) →
      (15 * (m : ℝ) ≤ ∑ i : Fin m, (μ i) ^ 4) →
      4 < (5 * (m : ℝ) - 27) / ((m : ℝ) - 3)
        ∧ (5 * (m : ℝ) - 27) / ((m : ℝ) - 3) ≤ lam ^ 2)
    ∧ (∃ hA : (cubicAdjMat cubicMin16Nbr).IsHermitian,
        cubicAdjMat cubicMin16Nbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
        ∧ (∀ k : Fin 16, hA.eigenvalues k ≠ 3 → |hA.eigenvalues k| ≤ Real.sqrt 5)
        ∧ (∃ u : Fin 16 → ℝ, u ≠ 0 ∧ (∑ i : Fin 16, u i = 0)
            ∧ cubicAdjMat cubicMin16Nbr *ᵥ u = (Real.sqrt 5) • u)
        ∧ (∃ u : Fin 16 → ℝ, u ≠ 0 ∧ (∑ i : Fin 16, u i = 0)
            ∧ cubicAdjMat cubicMin16Nbr *ᵥ u = (-(Real.sqrt 5)) • u))
    ∧ (∃ hA : (cubicAdjMat cubicMin18Nbr).IsHermitian,
        cubicAdjMat cubicMin18Nbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
        ∧ (∀ k : Fin 18, hA.eigenvalues k ≠ 3 → |hA.eigenvalues k| ≤ Real.sqrt 5)
        ∧ (∃ u : Fin 18 → ℝ, u ≠ 0 ∧ (∑ i : Fin 18, u i = 0)
            ∧ cubicAdjMat cubicMin18Nbr *ᵥ u = (Real.sqrt 5) • u)
        ∧ (∃ u : Fin 18 → ℝ, u ≠ 0 ∧ (∑ i : Fin 18, u i = 0)
            ∧ cubicAdjMat cubicMin18Nbr *ᵥ u = (-(Real.sqrt 5)) • u))
    ∧ (∃ hA : (cubicAdjMat cubicMin20DodecNbr).IsHermitian,
        cubicAdjMat cubicMin20DodecNbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
        ∧ (∀ k : Fin 20, hA.eigenvalues k ≠ 3 → |hA.eigenvalues k| ≤ Real.sqrt 5)
        ∧ (∃ u : Fin 20 → ℝ, u ≠ 0 ∧ (∑ i : Fin 20, u i = 0)
            ∧ cubicAdjMat cubicMin20DodecNbr *ᵥ u = (Real.sqrt 5) • u)
        ∧ (∃ u : Fin 20 → ℝ, u ≠ 0 ∧ (∑ i : Fin 20, u i = 0)
            ∧ cubicAdjMat cubicMin20DodecNbr *ᵥ u = (-(Real.sqrt 5)) • u))
    ∧ (2 < Real.sqrt 5 ∧ Real.sqrt 5 < (1 + Real.sqrt 13) / 2
        ∧ (1 + Real.sqrt 13) / 2 < 2 * Real.sqrt 2) := by
  sorry

/-- Target 19 (OP3 Part A): Universal finite-dimensional Hermitian spectral resolvent two-sided
    inverse, first resolvent identity, exact row-wise and tracial Ward identities, and
    deterministic spectral-edge exclusion theorem. -/
theorem op3_hermitian_resolvent_ward_and_edge_exclusion :
    (∀ (n : Type) [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
      {z : ℂ}, z.im ≠ 0 →
      (H - z • (1 : Matrix n n ℂ)) * hermitianResolvent hH z = 1
        ∧ hermitianResolvent hH z * (H - z • (1 : Matrix n n ℂ)) = 1)
    ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
      {z₁ z₂ : ℂ}, z₁.im ≠ 0 → z₂.im ≠ 0 →
      hermitianResolvent hH z₁ - hermitianResolvent hH z₂ =
        (z₁ - z₂) • (hermitianResolvent hH z₁ * hermitianResolvent hH z₂))
    ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
      {z : ℂ}, z.im ≠ 0 →
      (∀ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 =
          (hermitianResolvent hH z i i).im / z.im)
        ∧ ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖hermitianResolvent hH z i j‖ ^ 2 =
          (normalizedStieltjes hH z).im / z.im))
    ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
      (E : ℝ) {η : ℝ}, 0 < η →
      (normalizedStieltjes hH (E + η * Complex.I)).im < 1 / (2 * (Fintype.card n : ℝ) * η) →
      ∀ k : n, η < |hH.eigenvalues k - E|) := by
  sorry

/-- Target 20 (OP3 Part B): Arbitrary-order `k`-point resolvent loop-hierarchy recursion, full
    `MeasureTheory.IsProbabilityMeasure` `L^{2p}(ℙ)` probabilistic spectral-edge rigidity theorem,
    and universal `N → ∞` asymptotic high-moment loop-error vanishing. -/
theorem op3_probabilistic_loop_hierarchy_edge_rigidity :
    (∀ (n : Type) [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
      (zs : List ℂ) {z₁ z₂ : ℂ}, z₁.im ≠ 0 → z₂.im ≠ 0 →
      (multiResolvent hH zs).trace =
          ∑ i : n, (zs.map (fun z => ((hH.eigenvalues i : ℂ) - z)⁻¹)).prod
        ∧ multiResolvent hH (zs ++ [z₁]) - multiResolvent hH (zs ++ [z₂]) =
          (z₁ - z₂) • multiResolvent hH (zs ++ [z₁, z₂]))
    ∧ (∀ (Ω : Type) [MeasurableSpace Ω] (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
      (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
      (H : Ω → Matrix n n ℂ) (hH : ∀ ω, (H ω).IsHermitian)
      (E₀ η s_norm ε : ℝ), 0 < η → 0 < s_norm → 0 < ε →
      ∀ (p : ℕ) (m_ref : ℂ) (E_loop : Ω → ℂ) (G : Set Ω),
      AEMeasurable (fun ω => ENNReal.ofReal (‖E_loop ω‖ ^ (2 * p))) ℙ →
      m_ref.im + ε < 1 / (2 * (Fintype.card n : ℝ) * η) →
      (∀ ω ∈ G,
        ‖normalizedStieltjes (hH ω) (E₀ + η * Complex.I) - m_ref‖ ≤
          (2 / s_norm) * ‖E_loop ω‖) →
      ℙ {ω : Ω | ∃ k : n, |(hH ω).eigenvalues k - E₀| ≤ η} ≤
        ℙ Gᶜ + ENNReal.ofReal ((2 / (s_norm * ε)) ^ (2 * p))
          * ∫⁻ ω, ENNReal.ofReal (‖E_loop ω‖ ^ (2 * p)) ∂ℙ)
    ∧ (∀ (c : ℝ) (p : ℕ), 1 ≤ p → ∀ (α : ℝ), 0 < α →
      Tendsto (fun N : ℕ => c / (N : ℝ) ^ ((2 * (p : ℝ)) * α)) atTop (nhds 0)) := by
  sorry

end

end MorpheusSGI21Challenge
