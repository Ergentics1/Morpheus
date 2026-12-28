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

/-!
# Palomar Challenge Surface (`Challenge`) — Morpheus Paper #21 Edition 2 (16/16 Spectral Suite)

Pure term-mode definitions and 16 standalone universally quantified theorems over
canonical Mathlib4 `v4.36.0` matrix localization, polynomial interlacing,
simple-graph adjacency powers, Ihara–Bass root-circle / functional symmetry,
universal Moore-shell Rayleigh obstructions, and perturbed Kesten–McKay resolvent
loop stability.
-/

namespace MorpheusSGI21Challenge

@[expose] public section

open Polynomial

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

end

end MorpheusSGI21Challenge
