-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import MorpheusSGI21

namespace MorpheusSGI21Challenge

@[expose] public section

open Polynomial

public noncomputable def deletedRowSum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i : n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖A i k‖

public def memGersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i : n, ‖z - A i i‖ ≤ deletedRowSum A i

public def memBrauer {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∃ i j : n, i ≠ j ∧ ‖z - A i i‖ * ‖z - A j j‖ ≤ deletedRowSum A i * deletedRowSum A j

public def cyclicSucc {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)⟩

public def brauerWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 4, 1; 0, 1, 0]

public def brualdiCycleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 4]

public def reducibleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![5, 0, 0; 0, 0, 1; 0, 1, 0]

public def diagPlusRankOne (d1 d2 u1 u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1, u1 * u2; u2 * u1, d2 + u2 * u2]

theorem brauer_oval_subset_gersgorin_and_strict_sharpening :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ),
      memBrauer A z → memGersgorin A z)
    ∧ (memGersgorin brauerWitnessMat (5 : ℂ) ∧ ¬ memBrauer brauerWitnessMat (5 : ℂ)) :=
  MorpheusSGI21.brauer_oval_subset_gersgorin_and_strict_sharpening

theorem brualdi_cycle_subset_brauer_and_strict_sharpening :
    (∀ (k : ℕ) (_hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ r i) →
      (∏ i : Fin k, d i ≤ ∏ i : Fin k, r i) →
      ∃ i j : Fin k, i ≠ j ∧ d i * d j ≤ r i * r j)
    ∧ (memBrauer brualdiCycleWitnessMat (1 : ℂ)
      ∧ (∏ i : Fin 3, deletedRowSum brualdiCycleWitnessMat i)
        < (∏ i : Fin 3, ‖(1 : ℂ) - brualdiCycleWitnessMat i i‖)) :=
  MorpheusSGI21.brualdi_cycle_subset_brauer_and_strict_sharpening

theorem varga_scaling_outside_brualdi_and_reducible_obstruction :
    (∀ (k : ℕ) (hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 < d i) → (∀ i, 0 < r i) →
      (∏ i : Fin k, r i < ∏ i : Fin k, d i) →
      ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ ∀ i, r i * x (cyclicSucc hk i) < d i * x i)
    ∧ (reducibleWitnessMat.mulVec ![1, 0, 0] = (5 : ℂ) • ![1, 0, 0]
      ∧ deletedRowSum reducibleWitnessMat 1 * deletedRowSum reducibleWitnessMat 2
        < ‖(5 : ℂ) - reducibleWitnessMat 1 1‖ * ‖(5 : ℂ) - reducibleWitnessMat 2 2‖) :=
  MorpheusSGI21.varga_scaling_outside_brualdi_and_reducible_obstruction

theorem rank_one_expected_charpoly_splits_2x2
    (d1 d2 u1 u2 v1 v2 p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let E : ℝ[X] :=
      C p * (diagPlusRankOne d1 d2 u1 u2).charpoly
        + C (1 - p) * (diagPlusRankOne d1 d2 v1 v2).charpoly
    ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E = (X - C r1) * (X - C r2) :=
  MorpheusSGI21.rank_one_expected_charpoly_splits_2x2 d1 d2 u1 u2 v1 v2 p hp0 hp1

theorem cauchy_rank_one_interlacing_2x2 (d1 d2 u1 u2 : ℝ) (hd : d1 ≤ d2) :
    let q : ℝ[X] := (diagPlusRankOne d1 d2 u1 u2).charpoly
    (0 ≤ q.eval d1 ∧ q.eval d2 ≤ 0)
    ∧ ∃ lam1 lam2 : ℝ, d1 ≤ lam1 ∧ lam1 ≤ d2 ∧ d2 ≤ lam2 ∧ q = (X - C lam1) * (X - C lam2) :=
  MorpheusSGI21.cauchy_rank_one_interlacing_2x2 d1 d2 u1 u2 hd

theorem rank_two_mixture_breaks_real_splitting :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let p : ℝ[X] := C (1 / 2 : ℝ) * A0.charpoly + C (1 / 2 : ℝ) * A1.charpoly
    (p = X ^ 2 - C 2 * X + C 2)
    ∧ (∀ x : ℝ, 1 ≤ p.eval x)
    ∧ (¬ ∃ r1 r2 : ℝ, p = (X - C r1) * (X - C r2)) :=
  MorpheusSGI21.rank_two_mixture_breaks_real_splitting

theorem k4_universal_cover_walk_excess (v : Fin 4) :
    let A : Matrix (Fin 4) (Fin 4) ℕ := (⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ
    ((A ^ 2) v v = 3)
    ∧ ((A ^ 3) v v = 6)
    ∧ ((A ^ 4) v v = 21 ∧ 15 < (A ^ 4) v v)
    ∧ ((A ^ 6) v v = 183 ∧ 87 < (A ^ 6) v v) :=
  MorpheusSGI21.k4_universal_cover_walk_excess v

theorem alon_boppana_trace_spectral_floor :
    (∀ (n : ℕ) (hn : 2 ≤ n) (d ℓ : ℕ) (T lam : ℝ) (μ : Fin n → ℝ),
      0 ≤ lam →
      μ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = (d : ℝ) →
      (∀ i : Fin n, i ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ → |μ i| ≤ lam) →
      ((n : ℝ) * T ≤ ∑ i : Fin n, (μ i) ^ (2 * ℓ)) →
      (n : ℝ) * T ≤ (d : ℝ) ^ (2 * ℓ) + ((n : ℝ) - 1) * lam ^ (2 * ℓ))
    ∧ (∀ n : ℕ, 30 ≤ n → (3 : ℝ) ^ 6 + ((n : ℝ) - 1) * (2 : ℝ) ^ 6 < (n : ℝ) * 87) :=
  MorpheusSGI21.alon_boppana_trace_spectral_floor

end

end MorpheusSGI21Challenge
