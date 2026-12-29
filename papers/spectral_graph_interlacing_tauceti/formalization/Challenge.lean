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
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Palomar Challenge Surface (`Challenge`) — Morpheus Paper #21 Edition 3 + OP3 `OF-1`/`OF-1B` (23/23 Suite)

Pure term-mode definitions and 23 standalone universally quantified theorems over canonical Mathlib4
`v4.36.0` types backing Morpheus Paper #21 Edition 3 (Targets 1–20), the uniform `d`-regular
ensemble McKay switching-IBP / Ward / Young / Citardauq bootstrap derivation (Targets 21–22), and
the `OF-1B` symbolic `n`-dependent McKay subgraph/short-cycle/`R`-ball tree-defect, configuration-model
Bollobás–McKay, switching-forest sub-Gaussian closure, and `𝒢_{8,3}` witness suite (Target 23).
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

/-- Pure term-mode Varga minimal Geršgorin containment `z ∈ G^ℝ(A)`. -/
public def memMinimalGersgorin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (z : ℂ) : Prop :=
  ∀ x : n → ℝ, (∀ i, 0 < x i) →
    ∃ i : n, ‖z - A i i‖ * x i ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * x j

/-- Pure term-mode cyclic successor on `Fin k` (`k ≥ 2`). -/
public def cyclicSucc {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two hk)⟩

/-- Existence of a directed cycle of length `k ≥ 2` in the off-diagonal digraph `Γ(A)`. -/
public def HasDirectedCycle {n : Type*} (A : Matrix n n ℂ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (γ : Fin k → n),
    ∀ i : Fin k, γ i ≠ γ (cyclicSucc hk i) ∧ A (γ i) (γ (cyclicSucc hk i)) ≠ 0

/-- Pure term-mode Brauer strict-sharpening witness matrix `M_1`. -/
public def brauerWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 4, 1; 0, 1, 0]

/-- Pure term-mode Brualdi directed 3-cycle witness matrix `M_2`. -/
public def brualdiCycleWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 4]

/-- Pure term-mode Theorem 3 reducible acyclic upper-triangular witness matrix `M_red`. -/
public def reducibleAcyclicMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 0, 0, 1; 0, 0, 4]

/-- Pure term-mode weakly irreducible 3×3 matrix `M_*` separating all four localization links. -/
public def mStarMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; 1, 0, 1; 1, 0, 6]

/-- Pure term-mode strongly connected 3×3 integer witness `M_b` for equimodular realization. -/
public def mbBoundaryMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 2, 0; 1, 0, 1; 0, 2, 4]

/-- Pure term-mode equimodular sign-flip matrix `B ∈ Ω(M_b)` realizing `z = 2` on `(1, 1, 1)`. -/
public def mbEquimodularMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 2, 0; 1, 0, 1; 0, -2, 4]

/-- Pure term-mode reducible 4×4 two-SCC block-upper-triangular matrix `A_{2SCC}(α)`. -/
public def twoSccMat (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, (α : ℂ), 0; 1, 0, 0, 0; 0, 0, 6, 2; 0, 0, 2, 6]

/-- Pure term-mode 2×2 symmetric diagonal-plus-rank-one matrix. -/
public def diagPlusRankOne (d1 d2 u1 u2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1, u1 * u2; u2 * u1, d2 + u2 * u2]

/-- Pure term-mode 2×2 symmetric diagonal-plus-two-rank-one matrix `D + u u^T + w w^T`. -/
public def diagPlusTwoRankOne2 (d1 d2 u1 u2 w1 w2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![d1 + u1 * u1 + w1 * w1, u1 * u2 + w1 * w2;
     u2 * u1 + w2 * w1, d2 + u2 * u2 + w2 * w2]

/-- Pure term-mode `n`-dimensional rank-one secular polynomial. -/
public noncomputable def secularPoly {n : ℕ} (d a : Fin n → ℝ) : ℝ[X] :=
  (∏ i : Fin n, (X - C (d i))) -
    ∑ i : Fin n, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (d j))

/-- Pure term-mode 3×3 diagonal matrix plus two symmetric rank-one updates `u u^T + w w^T`. -/
public def diagPlusTwoRankOne3 (d u w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then d i else 0) + u i * u j + w i * w j

/-- Pure term-mode sign helper `true ↦ 1`, `false ↦ -1`. -/
public def boolSign (b : Bool) : ℤ := if b then 1 else -1

/-- Pure term-mode literal `4×4` signed adjacency matrix of `K_4`. -/
public def signedK4Mat (s : Fin 6 → Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  let a := boolSign (s 0); let b := boolSign (s 1); let c := boolSign (s 2)
  let d := boolSign (s 3); let e := boolSign (s 4); let f := boolSign (s 5)
  !![0, a, b, c; a, 0, d, e; b, d, 0, f; c, e, f, 0]

/-- Pure term-mode enumeration of `S_3` (`Fin 6 → Fin 3 → Fin 3`). -/
public def s3Perm (p : Fin 6) : Fin 3 → Fin 3 :=
  match p.1 with
  | 0 => ![0, 1, 2] | 1 => ![0, 2, 1] | 2 => ![1, 0, 2]
  | 3 => ![1, 2, 0] | 4 => ![2, 0, 1] | _ => ![2, 1, 0]

/-- Pure term-mode inverse in `S_3`. -/
public def s3Inv (p : Fin 6) : Fin 6 :=
  match p.1 with | 3 => 4 | 4 => 3 | _ => p

/-- Pure term-mode decoding of `t : Fin 216` into its three non-tree `S_3` permutations. -/
public def liftEdgePerm (t : Fin 216) (u v : Fin 4) : Fin 6 :=
  let p12 : Fin 6 := Fin.ofNat 6 (t.1 / 36)
  let p13 : Fin 6 := Fin.ofNat 6 (t.1 / 6)
  let p23 : Fin 6 := Fin.ofNat 6 t.1
  match u.1, v.1 with
  | 1, 2 => p12 | 2, 1 => s3Inv p12
  | 1, 3 => p13 | 3, 1 => s3Inv p13
  | 2, 3 => p23 | 3, 2 => s3Inv p23
  | _, _ => 0

/-- Pure term-mode literal `12×12` symmetric adjacency matrix of `3`-lift `t : Fin 216` of `K_4`. -/
public def lift3AdjMat (t : Fin 216) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    let u : Fin 4 := Fin.ofNat 4 (i.1 / 3)
    let v : Fin 4 := Fin.ofNat 4 (j.1 / 3)
    let fi : Fin 3 := Fin.ofNat 3 i.1
    let fj : Fin 3 := Fin.ofNat 3 j.1
    if u ≠ v ∧ fj = s3Perm (liftEdgePerm t u v) fi then 1 else 0

/-- Pure term-mode `2×2` irreducible `S_3` fiber block in the `{e_0 - e_1, e_0 - e_2}` basis. -/
public def s3NewBlock (p : Fin 6) : Matrix (Fin 2) (Fin 2) ℤ :=
  match p.1 with
  | 0 => !![1, 0; 0, 1]   | 1 => !![0, 1; 1, 0]   | 2 => !![-1, -1; 0, 1]
  | 3 => !![0, 1; -1, -1] | 4 => !![-1, -1; 1, 0] | _ => !![1, 0; -1, -1]

/-- Pure term-mode `8×8` new-eigenvalue adjacency matrix of `3`-lift `t : Fin 216` of `K_4`. -/
public def lift3NewMat (t : Fin 216) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    let u : Fin 4 := Fin.ofNat 4 (i.1 / 2)
    let v : Fin 4 := Fin.ofNat 4 (j.1 / 2)
    let r : Fin 2 := Fin.ofNat 2 i.1
    let c : Fin 2 := Fin.ofNat 2 j.1
    if u = v then 0 else s3NewBlock (liftEdgePerm t u v) r c

/-- Pure term-mode radial walk count `u_r(k)` on the infinite `d`-regular Bethe tree `𝕋_d`. -/
public def treeWalkAux (d : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => treeWalkAux d k 1
  | k + 1, 1 => d * treeWalkAux d k 0 + treeWalkAux d k 2
  | k + 1, r + 2 => (d - 1) * treeWalkAux d k (r + 1) + treeWalkAux d k (r + 3)

/-- Pure term-mode closed walk count `T_d(k)` from a fixed root on `𝕋_d`. -/
public def treeWalkCount (d k : ℕ) : ℕ :=
  treeWalkAux d k 0

/-- Pure term-mode real adjacency matrix of a 3-regular graph from its neighbor function. -/
public def cubicAdjMat {m : ℕ} (nbr : Fin m → Fin 3 → Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j = nbr i 0 ∨ j = nbr i 1 ∨ j = nbr i 2 then 1 else 0

/-- Pure term-mode minimal `8`-vertex connected cubic counterexample `G_8^tri` (`ERR-SGI-05`). -/
public def g8TriNbr (i : Fin 8) : Fin 3 → Fin 8 :=
  match i.1 with
  | 0 => ![1, 2, 3] | 1 => ![0, 2, 4] | 2 => ![0, 1, 5]
  | 3 => ![0, 6, 7] | 4 => ![1, 6, 7] | 5 => ![2, 6, 7]
  | 6 => ![3, 4, 5] | _ => ![3, 4, 5]

/-- Pure term-mode Petersen graph neighbor table (`10` vertices, girth `5`). -/
public def petersenNbr (i : Fin 10) : Fin 3 → Fin 10 :=
  match i.1 with
  | 0 => ![1, 4, 5] | 1 => ![0, 2, 6] | 2 => ![1, 3, 7] | 3 => ![2, 4, 8] | 4 => ![0, 3, 9]
  | 5 => ![0, 7, 8] | 6 => ![1, 8, 9] | 7 => ![2, 5, 9] | 8 => ![3, 5, 6] | _ => ![4, 6, 7]

/-- Pure term-mode `12`-vertex Truncated Tetrahedron neighbor table (`λ = 2`). -/
public def truncatedTetraNbr (i : Fin 12) : Fin 3 → Fin 12 :=
  match i.1 with
  | 0 => ![1, 2, 3] | 1 => ![0, 2, 6] | 2 => ![0, 1, 9]
  | 3 => ![0, 4, 5] | 4 => ![3, 5, 7] | 5 => ![3, 4, 10]
  | 6 => ![1, 7, 8] | 7 => ![4, 6, 8] | 8 => ![6, 7, 11]
  | 9 => ![2, 10, 11] | 10 => ![5, 9, 11] | _ => ![8, 9, 10]

/-- Pure term-mode `14`-vertex cubic minimizer `G_{14}^*` (`λ = (1 + √13)/2`). -/
public def cubicMin14Nbr (i : Fin 14) : Fin 3 → Fin 14 :=
  match i.1 with
  | 0 => ![1, 5, 12] | 1 => ![0, 2, 6] | 2 => ![1, 7, 9] | 3 => ![5, 6, 10]
  | 4 => ![6, 7, 13] | 5 => ![0, 3, 7] | 6 => ![1, 3, 4] | 7 => ![2, 4, 5]
  | 8 => ![9, 10, 11] | 9 => ![2, 8, 10] | 10 => ![3, 8, 9] | 11 => ![8, 12, 13]
  | 12 => ![0, 11, 13] | _ => ![4, 11, 12]

/-- Pure term-mode `n`-eigenvalue Ihara–Bass spectral product `∏_i (1 - μ_i u + (d - 1) u^2)`. -/
public noncomputable def iharaSpectralProd {n : Type*} [Fintype n]
    (d : ℕ) (μ : n → ℝ) (u : ℂ) : ℂ :=
  ∏ i : n, (1 - (μ i : ℂ) * u + ((d - 1 : ℝ) : ℂ) * u ^ 2)

/-- Pure term-mode Hashimoto non-backtracking operator `B` on an oriented arc table. -/
public def hashimotoMatInt {v m : ℕ} (arcs : Fin m → Fin v × Fin v) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun e f => if (arcs e).2 = (arcs f).1 ∧ (arcs f).2 ≠ (arcs e).1 then 1 else 0

/-- Pure term-mode `12`-arc directed table for `K_4`. -/
public def k4Arcs (e : Fin 12) : Fin 4 × Fin 4 :=
  match e.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 0) | 4 => (1, 2) | 5 => (1, 3)
  | 6 => (2, 0) | 7 => (2, 1) | 8 => (2, 3) | 9 => (3, 0) | 10 => (3, 1) | _ => (3, 2)

/-- Pure term-mode `10`-arc directed table for irregular `K_4 - e`. -/
public def k4MinusEArcs (e : Fin 10) : Fin 4 × Fin 4 :=
  match e.1 with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 0) | 4 => (1, 2)
  | 5 => (1, 3) | 6 => (2, 0) | 7 => (2, 1) | 8 => (3, 0) | _ => (3, 1)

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

/-- Pure term-mode finite ensemble `𝒢_{n,d}` of `d`-regular simple graphs on `Fin n`. -/
public abbrev RegularGraph (n d : ℕ) : Type :=
  { G : SimpleGraph (Fin n) // ∀ v : Fin n, (G.neighborSet v).ncard = d }

/-- Pure term-mode discrete measurable space `⊤` on `𝒢_{n,d}`. -/
public abbrev regGraphMeasurableSpace (n d : ℕ) : MeasurableSpace (RegularGraph n d) := ⊤

/-- Pure term-mode uniform probability measure `ℙ_{n,d}` on `𝒢_{n,d}`. -/
public noncomputable def uniformRegularProb (n d : ℕ) :
    @Measure (RegularGraph n d) (regGraphMeasurableSpace n d) :=
  ((Nat.card (RegularGraph n d) : ℝ≥0∞))⁻¹ •
    @Measure.count (RegularGraph n d) (regGraphMeasurableSpace n d)

/-- Pure term-mode real uniform expectation `𝔼_{n,d}[f]` on `𝒢_{n,d}`. -/
public noncomputable def uniformRegularExpectTsum {n d : ℕ} (f : RegularGraph n d → ℝ) : ℝ :=
  ((Nat.card (RegularGraph n d) : ℝ))⁻¹ * ∑' G : RegularGraph n d, f G

/-- Pure term-mode complex uniform expectation `𝔼_{n,d}[f]` on `𝒢_{n,d}`. -/
public noncomputable def uniformRegularExpectComplexTsum {n d : ℕ} (f : RegularGraph n d → ℂ) : ℂ :=
  ((Nat.card (RegularGraph n d) : ℂ))⁻¹ * ∑' G : RegularGraph n d, f G

/-- Pure term-mode principal submatrix `H^{(T)}` obtained by deleting index subset `T`. -/
public def deletedMatrix {n : Type*} [DecidableEq n] (H : Matrix n n ℂ) (T : Finset n) :
    Matrix {x : n // x ∉ T} {x : n // x ∉ T} ℂ :=
  Matrix.of fun i j => H i.1 j.1

/-- Pure term-mode complex adjacency matrix `A(G)` on `Fin n`. -/
public noncomputable def adjMatrixComplex {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => open Classical in if G.Adj i j then (1 : ℂ) else 0

/-- Pure term-mode scaled Hermitian adjacency matrix `(√(d-1))⁻¹ • A(G)` on `Fin n`. -/
public noncomputable def scaledAdj {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) • adjMatrixComplex G

/-- Pure term-mode unordered pair predicate `{x, y} = {a, b}`. -/
public def isPair {α : Type*} (a b x y : α) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- Pure term-mode admissibility of McKay 2-edge switching `(u₁,v₁),(u₂,v₂) ↦ (u₁,u₂),(v₁,v₂)`. -/
public def SwitchAdmissible {n : ℕ} (G : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ : Fin n) : Prop :=
  u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧ u₂ ≠ v₂
    ∧ G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ ¬ G.Adj u₁ u₂ ∧ ¬ G.Adj v₁ v₂

/-- Pure term-mode adjacency relation after McKay 2-edge switching `(u₁, v₁, u₂, v₂)`. -/
public def mckaySwitchAdj {n : ℕ} (G : SimpleGraph (Fin n)) (u₁ v₁ u₂ v₂ x y : Fin n) : Prop :=
  (G.Adj x y ∧ ¬ isPair u₁ v₁ x y ∧ ¬ isPair u₂ v₂ x y)
    ∨ ((isPair u₁ u₂ x y ∨ isPair v₁ v₂ x y) ∧ x ≠ y)

/-- Pure term-mode count of switching-forbidden partner directed edges `(u₂, v₂)` for `(u₁, v₁)`. -/
public noncomputable def switchDefect {n d : ℕ} (G : RegularGraph n d) (u₁ v₁ : Fin n) : ℕ :=
  open Classical in
  n * d - (Finset.univ.filter fun p : Fin n × Fin n => SwitchAdmissible G.1 u₁ v₁ p.1 p.2).card

/-- Pure term-mode Ward fluctuation control scale `Ψ(N, η, y) = √(y / (N η)) + 1 / (N η)`. -/
public noncomputable def wardScaleReal (N η y : ℝ) : ℝ :=
  Real.sqrt (y / (N * η)) + 1 / (N * η)

/-- Target 1 (Theorem 1): Universal Brauer ⊆ Geršgorin containment & strict `K(M_1) ⊊ G(M_1)` witness. -/
theorem brauer_oval_subset_gersgorin_and_strict_sharpening :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ),
      memBrauer A z → memGersgorin A z)
    ∧ (memGersgorin brauerWitnessMat (5 : ℂ) ∧ ¬ memBrauer brauerWitnessMat (5 : ℂ)) := by
  sorry

/-- Target 2 (Theorem 2): Universal Brualdi cycle ⊆ Brauer ovals & strict `B(M_2) ⊊ K(M_2)` witness. -/
theorem brualdi_cycle_subset_brauer_and_strict_sharpening :
    (∀ (k : ℕ) (_hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 ≤ d i) → (∀ i, 0 ≤ r i) →
      (∏ i : Fin k, d i ≤ ∏ i : Fin k, r i) →
      ∃ i j : Fin k, i ≠ j ∧ d i * d j ≤ r i * r j)
    ∧ (memBrauer brualdiCycleWitnessMat (1 : ℂ)
      ∧ (∏ i : Fin 3, deletedRowSum brualdiCycleWitnessMat i)
        < (∏ i : Fin 3, ‖(1 : ℂ) - brualdiCycleWitnessMat i i‖)) := by
  sorry

/-- Target 3 (Theorem 3): Constructive Varga cycle scaling, universal strict-upper-triangular
    acyclicity, and exact manuscript witness `M_red = !![0, 1, 0; 0, 0, 1; 0, 0, 4]` with
    `¬ HasDirectedCycle M_red` and explicit eigenvalues `0, 4`. -/
theorem varga_scaling_outside_brualdi_and_reducible_obstruction :
    (∀ (k : ℕ) (hk : 2 ≤ k) (d r : Fin k → ℝ),
      (∀ i, 0 < d i) → (∀ i, 0 < r i) →
      (∏ i : Fin k, r i < ∏ i : Fin k, d i) →
      ∃ x : Fin k → ℝ, (∀ i, 0 < x i) ∧ ∀ i, r i * x (cyclicSucc hk i) < d i * x i)
    ∧ (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℂ),
        (∀ i j : Fin m, i ≠ j → A i j ≠ 0 → i.1 < j.1) → ¬ HasDirectedCycle A)
    ∧ (¬ HasDirectedCycle reducibleAcyclicMat)
    ∧ (∀ z : ℂ, (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - reducibleAcyclicMat).det = z ^ 2 * (z - 4))
    ∧ (reducibleAcyclicMat *ᵥ ![1, 0, 0] = (0 : ℂ) • ![1, 0, 0])
    ∧ (reducibleAcyclicMat *ᵥ ![1, 4, 16] = (4 : ℂ) • ![1, 4, 16]) := by
  sorry

/-- Target 4 (Theorem 6(i)): Universal single-summand AND arbitrary-finite-support two-summand
    independent `2×2` expected characteristic polynomial real splitting (`D + u u^T + w w^T`). -/
theorem rank_one_expected_charpoly_splits_2x2 (d1 d2 : ℝ) :
    (∀ (u1 u2 u1' u2' p : ℝ), 0 ≤ p → p ≤ 1 →
      let E1 : ℝ[X] :=
        C p * (diagPlusRankOne d1 d2 u1 u2).charpoly
          + C (1 - p) * (diagPlusRankOne d1 d2 u1' u2').charpoly
      ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E1 = (X - C r1) * (X - C r2))
    ∧ (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
        (p : ι → ℝ) (q : κ → ℝ) (u1 u2 : ι → ℝ) (w1 w2 : κ → ℝ),
        (∀ i, 0 ≤ p i) → (∑ i : ι, p i = 1) →
        (∀ j, 0 ≤ q j) → (∑ j : κ, q j = 1) →
        let E2 : ℝ[X] :=
          ∑ i : ι, ∑ j : κ,
            C (p i * q j) * (diagPlusTwoRankOne2 d1 d2 (u1 i) (u2 i) (w1 j) (w2 j)).charpoly
        ∃ r1 r2 : ℝ, r1 ≤ r2 ∧ E2 = (X - C r1) * (X - C r2)) := by
  sorry

/-- Target 5 (Theorem 7): Universal 2×2 Cauchy rank-one interlacing theorem. -/
theorem cauchy_rank_one_interlacing_2x2 (d1 d2 u1 u2 : ℝ) (hd : d1 ≤ d2) :
    let q : ℝ[X] := (diagPlusRankOne d1 d2 u1 u2).charpoly
    (0 ≤ q.eval d1 ∧ q.eval d2 ≤ 0)
    ∧ ∃ lam1 lam2 : ℝ, d1 ≤ lam1 ∧ lam1 ≤ d2 ∧ d2 ≤ lam2 ∧ q = (X - C lam1) * (X - C lam2) := by
  sorry

/-- Target 6 (Theorem 6(ii) & `ERR-SGI-04`): Symmetric rank-2 mixture `0, 2I_2` breaks real
    splitting (`X^2 - 2X + 2 ≥ 1`) AND explicit refutation of retired Edition 2 non-symmetric pair
    `diag(0, 2), !![1, 1; -1, 1]` whose average is `(X - 1)^2`. -/
theorem rank_two_mixture_breaks_real_splitting :
    (let A0 : Matrix (Fin 2) (Fin 2) ℝ := 0
     let A1 : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let p : ℝ[X] := C (1 / 2 : ℝ) * A0.charpoly + C (1 / 2 : ℝ) * A1.charpoly
     (p = X ^ 2 - C 2 * X + C 2)
     ∧ (∀ x : ℝ, 1 ≤ p.eval x)
     ∧ (¬ ∃ r1 r2 : ℝ, p = (X - C r1) * (X - C r2)))
    ∧ (let B1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 2]
       let B2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]
       C (1 / 2 : ℝ) * B1.charpoly + C (1 / 2 : ℝ) * B2.charpoly = (X - C 1) * (X - C 1)) := by
  sorry

/-- Target 7 (Theorem 11 & `ERR-SGI-05`): Serre parity, `T_3(0..10)` & `T_4(0..8)` tables,
    universal `SimpleGraph` closed-walk floor `T_d(k) ≤ (A^k)_{vv}`, exact `k = 3` triangle excess
    equivalence, minimal `8`-vertex connected cubic counterexample `G_8^tri` (`(A^3)_{3,3} = 0`),
    and `K_4`/`Petersen` girth-excess benchmarks. -/
theorem k4_universal_cover_walk_excess :
    (∀ d m : ℕ, treeWalkCount d (2 * m + 1) = 0)
    ∧ (treeWalkCount 3 0 = 1 ∧ treeWalkCount 3 2 = 3 ∧ treeWalkCount 3 4 = 15
        ∧ treeWalkCount 3 6 = 87 ∧ treeWalkCount 3 8 = 543 ∧ treeWalkCount 3 10 = 3543)
    ∧ (treeWalkCount 4 0 = 1 ∧ treeWalkCount 4 2 = 4 ∧ treeWalkCount 4 4 = 28
        ∧ treeWalkCount 4 6 = 232 ∧ treeWalkCount 4 8 = 2092)
    ∧ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ), (∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) →
        ∀ (v : V) (k : ℕ), treeWalkCount d k ≤ (G.adjMatrix ℕ ^ k) v v)
    ∧ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V),
        0 < (G.adjMatrix ℕ ^ 3) v v ↔ ∃ u w : V, G.Adj v u ∧ G.Adj u w ∧ G.Adj w v)
    ∧ (∃ (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj),
        (∀ i j : Fin 8, G.Adj i j ↔ j = g8TriNbr i 0 ∨ j = g8TriNbr i 1 ∨ j = g8TriNbr i 2)
        ∧ (∀ v : Fin 8, (Finset.univ.filter (G.Adj v)).card = 3)
        ∧ (∀ v : Fin 8, 0 < (((1 : Matrix (Fin 8) (Fin 8) ℕ) + G.adjMatrix ℕ) ^ 3) 0 v)
        ∧ (G.adjMatrix ℕ ^ 3) 0 0 = 2
        ∧ (G.adjMatrix ℕ ^ 3).trace = 6
        ∧ (G.adjMatrix ℕ ^ 3) 3 3 = treeWalkCount 3 3)
    ∧ (∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℕ ^ 3) v v - treeWalkCount 3 3 = 6)
    ∧ (∀ v : Fin 10,
        let A := Matrix.of fun i j : Fin 10 =>
          if j = petersenNbr i 0 ∨ j = petersenNbr i 1 ∨ j = petersenNbr i 2 then (1 : ℕ) else 0
        (A ^ 5) v v - treeWalkCount 3 5 = 12) := by
  sorry

/-- Target 8 (Theorem 12): Universal `SimpleGraph` Alon–Boppana trace floor over ALL finite
    `d`-regular graphs, unconditional cubic `n ≤ 15` Tier-2 theorem directly on `SimpleGraph V`,
    and analytic `n ≥ 30` / `n ≥ 22` / bipartite `n ≥ 24, 32` cascade bounds. -/
theorem alon_boppana_trace_spectral_floor :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      (∀ v : V, (Finset.univ.filter (G.Adj v)).card = d) →
      ∃ hA : (G.adjMatrix ℝ).IsHermitian,
        (∀ (ℓ : ℕ) (lam : ℝ) (i0 : V), 0 ≤ lam →
          hA.eigenvalues i0 = (d : ℝ) →
          (∀ i : V, i ≠ i0 → |hA.eigenvalues i| ≤ lam) →
          (Fintype.card V : ℝ) * (treeWalkCount d (2 * ℓ) : ℝ) ≤
            (d : ℝ) ^ (2 * ℓ) + ((Fintype.card V : ℝ) - 1) * lam ^ (2 * ℓ))
        ∧ (d = 3 → ∀ (i0 : V), hA.eigenvalues i0 = 3 →
            (∀ i : V, i ≠ i0 → |hA.eigenvalues i| ≤ 2) → Fintype.card V ≤ 15))
    ∧ (∀ n : ℕ, 30 ≤ n → (3 : ℝ) ^ 6 + ((n : ℝ) - 1) * (2 : ℝ) ^ 6 < (n : ℝ) * 87)
    ∧ (∀ n : ℕ, 22 ≤ n → (3 : ℝ) ^ 8 + ((n : ℝ) - 1) * (2 : ℝ) ^ 8 < (n : ℝ) * 543)
    ∧ (∀ n : ℕ, 24 ≤ n → 2 * (3 : ℝ) ^ 6 + ((n : ℝ) - 2) * (Real.sqrt 3) ^ 6 < (n : ℝ) * 87)
    ∧ (∀ n : ℕ, 32 ≤ n → 2 * ((3 : ℝ) ^ 4 - 4 * (3 : ℝ) ^ 2) < 3 * (n : ℝ)) := by
  sorry

/-- Target 9 (Theorem 4): Simultaneous four-link strict separation on `M_*` (including exact
    Neumann vector `(1159, 1315, 351)/107` and sextic boundary) and universal Neumann contraction. -/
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
        ∧ (∀ i : Fin 3,
            (∑ j ∈ Finset.univ.erase i, ‖mStarMat i j‖ * (![9, 11, 2] : Fin 3 → ℝ) j)
              / (![9, 11, 2] : Fin 3 → ℝ) i < ‖((5 / 4 : ℝ) : ℂ) - mStarMat i i‖)
        ∧ (∀ i : Fin 3,
            ∑ j ∈ Finset.univ.erase i,
                ‖mStarMat i j‖ * (![1159 / 107, 1315 / 107, 351 / 107] : Fin 3 → ℝ) j
              = ‖((5 / 4 : ℝ) : ℂ) - mStarMat i i‖
                  * ((![1159 / 107, 1315 / 107, 351 / 107] : Fin 3 → ℝ) i - 1)))
    ∧ (memMinimalGersgorin mStarMat (1 : ℂ)
        ∧ ((1 : Matrix (Fin 3) (Fin 3) ℂ) - mStarMat).det = (-1 : ℂ)
        ∧ (((1 : ℝ) ^ 2 - 1) ^ 2 * ((1 : ℝ) - 6) ^ 2 < 1
            ∧ (1 : ℝ) < (((5 / 4 : ℝ) ^ 2 - 1) ^ 2 * ((5 / 4 : ℝ) - 6) ^ 2))) := by
  sorry

/-- Target 10 (Theorem 5): Universal equimodular phase-alignment construction, UNCONDITIONAL
    `M_b` / `B` boundary witness (zero Perron assumption), and complete reducible `A_{2SCC}(α)`
    adaptive scaling equivalence `ε < 2 / α`. -/
theorem equimodular_boundary_realization_universal :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (u : n → ℝ),
      (∀ i, 0 < u i) → (∀ i, z ≠ A i i) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * u j = ‖z - A i i‖ * u i) →
      ∃ B : Matrix n n ℂ,
        (∀ i, B i i = A i i) ∧ (∀ i j, ‖B i j‖ = ‖A i j‖) ∧ (∀ i, (u i : ℂ) ≠ 0)
        ∧ B.mulVec (fun j => (u j : ℂ)) = z • (fun j => (u j : ℂ)))
    ∧ (memMinimalGersgorin mbBoundaryMat (2 : ℂ)
        ∧ ((2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - mbBoundaryMat).det = (-8 : ℂ)
        ∧ (∀ i, mbEquimodularMat i i = mbBoundaryMat i i)
        ∧ (∀ i j, ‖mbEquimodularMat i j‖ = ‖mbBoundaryMat i j‖)
        ∧ mbEquimodularMat *ᵥ ![1, 1, 1] = (2 : ℂ) • ![1, 1, 1])
    ∧ (∀ (α : ℝ) (x : ℂ),
        (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - twoSccMat α).det =
          (x - 1) * (x + 1) * (x - 4) * (x - 8))
    ∧ (memGersgorin (twoSccMat 5) (3 : ℂ)
        ∧ ∀ i : Fin 4,
            (∑ j ∈ Finset.univ.erase i, ‖twoSccMat 5 i j‖ * (![20, 20, 1, 1] : Fin 4 → ℝ) j)
              / (![20, 20, 1, 1] : Fin 4 → ℝ) i < ‖(3 : ℂ) - twoSccMat 5 i i‖)
    ∧ (∀ (α ε : ℝ), 0 < α → 0 < ε →
        ((∀ i : Fin 4,
            (∑ j ∈ Finset.univ.erase i, ‖twoSccMat α i j‖ * (![1, 1, ε, ε] : Fin 4 → ℝ) j)
              / (![1, 1, ε, ε] : Fin 4 → ℝ) i < ‖(3 : ℂ) - twoSccMat α i i‖)
          ↔ ε < 2 / α)) := by
  sorry

/-- Target 11 (Theorem 8): Universal `n`-dimensional Matrix Determinant Lemma, secular convex
    collapse, strict pole sign alternation & IVT existence of ALL `n` interlacing roots, and exact
    `3×3` two-summand mixed-minor identity. -/
theorem rank_one_secular_collapse_and_pole_alternation :
    (∀ (n : ℕ) (d u : Fin n → ℝ) (x : ℝ),
      (Matrix.of fun i j : Fin n =>
        (if i = j then x - d i else 0) - u i * u j).det
        = (secularPoly d (fun i => (u i) ^ 2)).eval x)
    ∧ (∀ (n m : ℕ) (d : Fin n → ℝ) (p : Fin m → ℝ) (v : Fin m → Fin n → ℝ),
      (∑ s : Fin m, p s = 1) →
      (∑ s : Fin m, C (p s) * secularPoly d (fun i => (v s i) ^ 2))
        = secularPoly d (fun i => ∑ s : Fin m, p s * (v s i) ^ 2))
    ∧ (∀ (n : ℕ) (d A : Fin n → ℝ) (k : Fin n),
      (secularPoly d A).eval (d k) = -(A k) * ∏ j ∈ Finset.univ.erase k, (d k - d j))
    ∧ (∀ (n : ℕ) (hn : 1 ≤ n) (d a : Fin n → ℝ), StrictMono d → (∀ i, 0 < a i) →
      (∀ (k : Fin n) (hk : k.1 + 1 < n),
        ∃ r ∈ Set.Ioo (d k) (d ⟨k.1 + 1, hk⟩), (secularPoly d a).eval r = 0)
      ∧ (∃ r ∈ Set.Ioo
            (d ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) Nat.one_pos⟩)
            (d ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) Nat.one_pos⟩
              + (∑ i : Fin n, a i) + 1),
          (secularPoly d a).eval r = 0))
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

/-- Target 12 (Theorem 9): Unconditional `m = 2` real multiaffine Rayleigh equivalence
    (`bc - ad ≥ 0`) AND full arbitrary-degree Pólya–Schur real-rootedness preserver `f + α f'`. -/
theorem rayleigh_m2_unconditional_iff_and_polya_schur_step :
    (∀ (a b c d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
      ((∀ u1 u2 : ℂ, 0 < u1.im → 0 < u2.im →
          (a : ℂ) * u1 * u2 + (b : ℂ) * u1 + (c : ℂ) * u2 + (d : ℂ) ≠ 0)
        ↔ 0 ≤ b * c - a * d))
    ∧ (∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (c : ℝ), c ≠ 0 →
      ∀ (r : ι → ℝ) (α : ℝ),
      let f : ℝ[X] := C c * ∏ i ∈ s, (X - C (r i))
      let g : ℝ[X] := f + C α * f.derivative
      ∀ z : ℂ, z.im ≠ 0 → (g.map (algebraMap ℝ ℂ)).eval z ≠ 0) := by
  sorry

/-- Target 13 (Theorem 13): Universal `SimpleGraph` girth-`≥ 5` Moore-shell Rayleigh theorem
    yielding a genuine nontrivial eigenvector on `1^⊥`, exact `n = 12` Truncated Tetrahedron
    (`λ = 2`), and exact `n = 14` cubic minimizer `G_{14}^*` (`λ = (1 + √13)/2`). -/
theorem universal_moore_shell_obstruction_and_exact_n14_cubic_closure :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 3 ≤ d →
      (∀ x : V, (Finset.univ.filter (G.Adj x)).card = d) →
      (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c) →
      (∀ a b : V, a ≠ b → (Finset.univ.filter (fun u => G.Adj a u ∧ G.Adj u b)).card ≤ 1) →
      ∀ v : V,
        let ν : ℝ := (-1 - Real.sqrt (4 * (d : ℝ) - 3)) / 2
        let S1 : Finset V := Finset.univ.filter (G.Adj v)
        let S2 : Finset V := Finset.univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u ∈ S1, G.Adj u w)
        let f : V → ℝ := fun x =>
          if x = v then -((d : ℝ) * ν)
          else if x ∈ S1 then ν - ((d : ℝ) - 1)
          else if x ∈ S2 then 1
          else 0
        let k_out : ℕ := ∑ w ∈ S2, (Finset.univ.filter (fun z => G.Adj w z ∧ z ∉ S1 ∧ z ∉ S2)).card
        (∑ x : V, f x = 0)
        ∧ (0 < dotProduct f f)
        ∧ (dotProduct f (G.adjMatrix ℝ *ᵥ f) - ν * dotProduct f f = -(k_out : ℝ))
        ∧ (∃ (μ : ℝ) (u : V → ℝ), u ≠ 0 ∧ (∑ x : V, u x = 0)
            ∧ G.adjMatrix ℝ *ᵥ u = μ • u
            ∧ μ ≤ ν - (k_out : ℝ) / dotProduct f f))
    ∧ (∃ hA : (cubicAdjMat truncatedTetraNbr).IsHermitian,
        cubicAdjMat truncatedTetraNbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
        ∧ (∀ k : Fin 12, hA.eigenvalues k ≠ 3 → |hA.eigenvalues k| ≤ 2)
        ∧ (∃ u : Fin 12 → ℝ, u ≠ 0 ∧ (∑ i : Fin 12, u i = 0)
            ∧ cubicAdjMat truncatedTetraNbr *ᵥ u = (-2 : ℝ) • u))
    ∧ (∃ hA : (cubicAdjMat cubicMin14Nbr).IsHermitian,
        cubicAdjMat cubicMin14Nbr *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ))
        ∧ (∀ k : Fin 14, hA.eigenvalues k ≠ 3 → |hA.eigenvalues k| ≤ (1 + Real.sqrt 13) / 2)
        ∧ (∃ u : Fin 14 → ℝ, u ≠ 0 ∧ (∑ i : Fin 14, u i = 0)
            ∧ cubicAdjMat cubicMin14Nbr *ᵥ u = (-((1 + Real.sqrt 13) / 2)) • u)) := by
  sorry

/-- Target 14 (Theorem 14): Full `n`-eigenvalue Ihara–Bass Ramanujan circle & completed product
    functional equation, weighted `2×2` Schur block, and exact `12×12` `K_4` & `10×10` `K_4 - e`
    Hashimoto non-backtracking operator traces `tr(B^1..B^6)`. -/
theorem ihara_bass_ramanujan_circle_and_completed_functional_eq :
    (∀ (d : ℕ), 2 ≤ d → ∀ lam : ℝ,
      (∀ u : ℂ, 1 - (lam : ℂ) * u + ((d - 1 : ℝ) : ℂ) * u ^ 2 = 0 →
        ‖u‖ = (Real.sqrt ((d : ℝ) - 1))⁻¹)
      ↔ |lam| ≤ 2 * Real.sqrt ((d : ℝ) - 1))
    ∧ (∀ (n : Type) [Fintype n] (d : ℕ), 2 ≤ d → ∀ (μ : n → ℝ),
        (∀ u : ℂ, u ≠ 0 →
          (((d - 1 : ℝ) : ℂ) ^ Fintype.card n * u ^ (2 * Fintype.card n)) *
            iharaSpectralProd d μ ((((d - 1 : ℝ) : ℂ) * u)⁻¹) = iharaSpectralProd d μ u)
        ∧ ((∀ i : n, |μ i| ≤ 2 * Real.sqrt ((d : ℝ) - 1)) →
            ∀ u : ℂ, iharaSpectralProd d μ u = 0 → ‖u‖ = (Real.sqrt ((d : ℝ) - 1))⁻¹))
    ∧ (∀ (u w12 q1 q2 : ℂ),
        let W : Matrix (Fin 2) (Fin 2) ℂ := !![0, w12; w12, 0]
        let Q : Matrix (Fin 2) (Fin 2) ℂ := !![q1, 0; 0, q2]
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) - u • W + u ^ 2 • Q).det =
          (1 + q1 * u ^ 2) * (1 + q2 * u ^ 2) - w12 ^ 2 * u ^ 2)
    ∧ (let B4 := hashimotoMatInt k4Arcs
       let B4e := hashimotoMatInt k4MinusEArcs
       ((B4 ^ 1).trace = 0 ∧ (B4 ^ 2).trace = 0 ∧ (B4 ^ 3).trace = 24
         ∧ (B4 ^ 4).trace = 24 ∧ (B4 ^ 5).trace = 0 ∧ (B4 ^ 6).trace = 96)
       ∧ ((B4e ^ 1).trace = 0 ∧ (B4e ^ 2).trace = 0 ∧ (B4e ^ 3).trace = 12
         ∧ (B4e ^ 4).trace = 8 ∧ (B4e ^ 5).trace = 0 ∧ (B4e ^ 6).trace = 24)) := by
  sorry

/-- Target 15 (Theorem 15): Exact Kesten–McKay cavity/root elimination, UNCONDITIONAL principal
    Stieltjes branch construction, UNCONDITIONAL perturbed cavity Citardauq construction & stability
    bound (`‖δ‖ ≤ 2 ‖E‖ / ‖s‖`, zero branch assumption!), and universal real-exponent Ward edge
    crossover `n^{-2/3} < n^{-1/2}`. -/
theorem kesten_mckay_loop_equations_and_perturbed_stability_bound :
    (∀ (d : ℕ) (z m mG : ℂ), 2 ≤ d →
      z - ((d - 1 : ℝ) : ℂ) * m ≠ 0 → z - (d : ℂ) * m ≠ 0 →
      m = (z - ((d - 1 : ℝ) : ℂ) * m)⁻¹ → mG = (z - (d : ℂ) * m)⁻¹ →
      ((d - 1 : ℝ) : ℂ) * m ^ 2 - z * m + 1 = 0
      ∧ 2 * (z ^ 2 - ((d : ℂ) ^ 2)) * mG =
          (d : ℂ) * (z - 2 * ((d - 1 : ℝ) : ℂ) * m) - ((d - 2 : ℝ) : ℂ) * z)
    ∧ (∀ (d : ℕ), 2 ≤ d → ∀ (z : ℂ), 0 < z.im →
        ∃ m : ℂ,
          ((d - 1 : ℝ) : ℂ) * m ^ 2 - z * m + 1 = 0
          ∧ m.im < 0
          ∧ ‖m‖ < (Real.sqrt ((d : ℝ) - 1))⁻¹
          ∧ 0 < 1 - ((d : ℝ) - 1) * ‖m‖ ^ 2
          ∧ 1 - ((d : ℝ) - 1) * ‖m‖ ^ 2 ≤ ‖1 - ((d - 1 : ℝ) : ℂ) * m ^ 2‖)
    ∧ (∀ (d : ℕ), 2 ≤ d → ∀ (z m E : ℂ),
        ((d - 1 : ℝ) : ℂ) * m ^ 2 + z * m + 1 = 0 →
        2 * ((d - 1 : ℝ) : ℂ) * m + z ≠ 0 →
        let s : ℂ := 2 * ((d - 1 : ℝ) : ℂ) * m + z
        (∃ w δ : ℂ,
          w ^ 2 = s ^ 2 + 4 * ((d - 1 : ℝ) : ℂ) * E
          ∧ s + w ≠ 0
          ∧ δ = 2 * E / (s + w)
          ∧ ((d - 1 : ℝ) : ℂ) * δ ^ 2 + s * δ - E = 0
          ∧ ((d - 1 : ℝ) : ℂ) * (m + δ) ^ 2 + z * (m + δ) + 1 = E
          ∧ ‖δ‖ ≤ 2 * ‖E‖ / ‖s‖)
        ∧ (∀ δ' : ℂ,
            ((d - 1 : ℝ) : ℂ) * δ' ^ 2 + s * δ' - E = 0 →
            ‖δ'‖ ≤ ‖s‖ / (2 * ((d : ℝ) - 1)) →
            ‖δ'‖ ≤ 2 * ‖E‖ / ‖s‖))
    ∧ (∀ n : ℝ, 1 < n → n ^ (-(2 / 3 : ℝ)) < n ^ (-(1 / 2 : ℝ)))
    ∧ ((64 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 16 ∧ (64 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 8
      ∧ (1 / 16 : ℝ) < 1 / 8) := by
  sorry

open Classical in
/-- Target 16 (Theorem 10): Complete kernel-checked `64`-signing census AND `216`-lift `3`-lift
    census of `K_4` directly from literal `4×4` and `12×12` adjacency matrices (`48+8+8 = 64`;
    `158` Ramanujan incl. `6` TT + `36` non-Ramanujan + `22` disconnected + `0` bipartite = `216`;
    exact expected polynomials and `4`-root IVT enclosure inside `(0, 7) ⊂ (0, 8)`). -/
theorem k4_matching_poly_and_3lift_ramanujan_root_enclosure :
    ((Finset.univ.filter fun s : Fin 6 → Bool =>
        (signedK4Mat s).charpoly = (X ^ 2 - C 5) * (X ^ 2 - C 1)).card = 48)
    ∧ ((Finset.univ.filter fun s : Fin 6 → Bool =>
        (signedK4Mat s).charpoly = (X - C 3) * (X + C 1) ^ 3).card = 8)
    ∧ ((Finset.univ.filter fun s : Fin 6 → Bool =>
        (signedK4Mat s).charpoly = (X + C 3) * (X - C 1) ^ 3).card = 8)
    ∧ ((∑ s : Fin 6 → Bool, (signedK4Mat s).charpoly) = C 64 * (X ^ 4 - C 6 * X ^ 2 + C 3))
    ∧ (∀ x : ℝ, x ^ 4 - 6 * x ^ 2 + 3 = 0 → |x| < 2 * Real.sqrt 2)
    ∧ (∀ t : Fin 216,
        (lift3AdjMat t).charpoly = (X - C 3) * (X + C 1) ^ 3 * (lift3NewMat t).charpoly)
    ∧ ((Finset.univ.filter fun t : Fin 216 =>
        ((lift3NewMat t).charpoly.map (Int.castRingHom ℝ)).eval 3 = 0).card = 22)
    ∧ ((Finset.univ.filter fun t : Fin 216 =>
        ((lift3NewMat t).charpoly.map (Int.castRingHom ℝ)).eval 3 ≠ 0 ∧
        ((lift3NewMat t).charpoly.map (Int.castRingHom ℝ)).eval (-3) = 0).card = 0)
    ∧ ((Finset.univ.filter fun t : Fin 216 =>
        ∀ x : ℝ, 2 * Real.sqrt 2 ≤ |x| →
          ((lift3NewMat t).charpoly.map (Int.castRingHom ℝ)).eval x ≠ 0).card = 158)
    ∧ ((Finset.univ.filter fun t : Fin 216 =>
        (lift3NewMat t).charpoly = X ^ 2 * (X - C 2) ^ 3 * (X + C 2) ^ 3).card = 6)
    ∧ ((Finset.univ.filter fun t : Fin 216 =>
        ((lift3NewMat t).charpoly.map (Int.castRingHom ℝ)).eval 3 ≠ 0 ∧
        ∃ r : ℝ, 2 * Real.sqrt 2 < |r| ∧ |r| < 3 ∧
          ((lift3NewMat t).charpoly.map (Int.castRingHom ℝ)).eval r = 0).card = 36)
    ∧ ((∑ t : Fin 216, (lift3NewMat t).charpoly) =
        C 216 * (X ^ 8 - C 12 * X ^ 6 + C 42 * X ^ 4 - C 40 * X ^ 2 + C 6))
    ∧ (let Q : ℝ[X] := X ^ 4 - C 12 * X ^ 3 + C 42 * X ^ 2 - C 40 * X + C 6
       (∃ y1 ∈ Set.Ioo (0 : ℝ) (1 / 2), Q.eval y1 = 0)
       ∧ (∃ y2 ∈ Set.Ioo (1 / 2 : ℝ) 2, Q.eval y2 = 0)
       ∧ (∃ y3 ∈ Set.Ioo (2 : ℝ) 5, Q.eval y3 = 0)
       ∧ (∃ y4 ∈ Set.Ioo (5 : ℝ) 7, Q.eval y4 = 0)) := by
  sorry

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

/-- Target 21 (OP3 Part A, `M-R1`–`M-R3`): Non-vacuous `𝒢_{4,3}, 𝒢_{6,3}` (`2 ≤ |𝒢_{6,3}|`), McKay
    2-edge switching involution & `O(d/n)` defect bound, universal Hermitian Schur/vertex-removal/Born
    identities, and exact finite-`n` McKay switching integration-by-parts on `(𝒢_{n,d}, ℙ_{n,d})`. -/
theorem op3_mckay_switching_schur_cavity_and_ibp :
    (Nonempty (RegularGraph 4 3) ∧ Nonempty (RegularGraph 6 3) ∧ 2 ≤ Nat.card (RegularGraph 6 3))
    ∧ (∀ (n d : ℕ) (G : RegularGraph n d) (u₁ v₁ u₂ v₂ : Fin n), SwitchAdmissible G.1 u₁ v₁ u₂ v₂ →
      ∃ G' : RegularGraph n d, (∀ x y, G'.1.Adj x y ↔ mckaySwitchAdj G.1 u₁ v₁ u₂ v₂ x y)
        ∧ SwitchAdmissible G'.1 u₁ u₂ v₁ v₂ ∧ (∀ x y, mckaySwitchAdj G'.1 u₁ u₂ v₁ v₂ x y ↔ G.1.Adj x y))
    ∧ (∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ (G : RegularGraph n d) (u₁ v₁ : Fin n), G.1.Adj u₁ v₁ →
      switchDefect G u₁ v₁ ≤ 2 * d ^ 2 + 4 * d
        ∧ (switchDefect G u₁ v₁ : ℝ) / ((n * d : ℕ) : ℝ) ≤ (2 * (d : ℝ) + 4) / (n : ℝ))
    ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.IsHermitian) {z : ℂ},
      z.im ≠ 0 → ∀ (i : n) (hHi : (deletedMatrix H {i}).IsHermitian),
      (hermitianResolvent hH z i i * (H i i - z - ∑ j : {x : n // x ∉ ({i} : Finset n)},
          ∑ k : {x : n // x ∉ ({i} : Finset n)}, H i j.1 * hermitianResolvent hHi z j k * H k.1 i) = 1
        ∧ hermitianResolvent hH z i i ≠ 0)
      ∧ (∀ j k : {x : n // x ∉ ({i} : Finset n)},
        hermitianResolvent hH z j.1 k.1 - hermitianResolvent hHi z j k =
          hermitianResolvent hH z j.1 i * hermitianResolvent hH z i k.1 / hermitianResolvent hH z i i))
    ∧ (∀ (n : Type) [Fintype n] [DecidableEq n] {H H' : Matrix n n ℂ} (hH : H.IsHermitian)
      (hH' : H'.IsHermitian) {z : ℂ}, z.im ≠ 0 → ∀ M : ℕ,
      let G := hermitianResolvent hH z; let G' := hermitianResolvent hH' z; let K := G * (H' - H)
      G' - G = (∑ r ∈ Finset.range M, ((-1 : ℂ) ^ (r + 1)) • (K ^ (r + 1) * G))
        + ((-1 : ℂ) ^ (M + 1)) • (K ^ (M + 1) * G'))
    ∧ (∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ (u₁ v₁ : Fin n) (T : Fin n → Fin n → RegularGraph n d → RegularGraph n d),
      (∀ u₂ v₂ G, SwitchAdmissible G.1 u₁ u₂ v₁ v₂ →
        ∀ x y, (T u₂ v₂ G).1.Adj x y ↔ mckaySwitchAdj G.1 u₁ u₂ v₁ v₂ x y) →
      ∀ (F : RegularGraph n d → ℂ),
      uniformRegularExpectComplexTsum (fun G => adjMatrixComplex G.1 u₁ v₁ * F G) =
        (((n * d : ℕ) : ℂ))⁻¹ * (∑ u₂ : Fin n, ∑ v₂ : Fin n, uniformRegularExpectComplexTsum (fun G =>
          open Classical in (if SwitchAdmissible G.1 u₁ u₂ v₁ v₂ then (1 : ℂ) else 0) * (F G + (F (T u₂ v₂ G) - F G))))
        + (((n * d : ℕ) : ℂ))⁻¹ * uniformRegularExpectComplexTsum (fun G =>
          (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G)) := by
  sorry

/-- Target 22 (OP3 Part B, `M-R4`–`M-R6`): Ward edge critical-scaling trichotomy at `η = N^{-2/3+ε}`,
    unconditional Young/sub-Gaussian `L^m` recursive closure, IVT downward Citardauq bootstrap, and
    end-to-end spectral-edge rigidity directly on `(RegularGraph n d, uniformRegularProb n d)`. -/
theorem op3_ward_young_closure_bootstrap_and_regular_ensemble_rigidity :
    ((∀ (N : ℝ), 0 < N → ∀ ε : ℝ, let η := N ^ (-(2 / 3 : ℝ) + ε)
      wardScaleReal N η (Real.sqrt η) / Real.sqrt η = N ^ (-(3 / 4 : ℝ) * ε) + N ^ (-(3 / 2 : ℝ) * ε))
      ∧ (∀ (N : ℝ), 0 < N → wardScaleReal N (N ^ (-(2 / 3 : ℝ))) (Real.sqrt (N ^ (-(2 / 3 : ℝ)))) /
          Real.sqrt (N ^ (-(2 / 3 : ℝ))) = 2)
      ∧ (∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => let η := (N : ℝ) ^ (-(2 / 3 : ℝ) + ε)
          wardScaleReal (N : ℝ) η (Real.sqrt η) / Real.sqrt η) atTop (nhds 0)))
    ∧ (∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ), (∀ ω, 0 ≤ X ω) → ∀ (m : ℕ), 1 ≤ m →
      ∀ (B Ψ : ℝ), 0 ≤ B → 0 ≤ Ψ → ∀ (C : ℕ → ℝ), (∀ r, 0 ≤ C r) → (∀ r ∈ Finset.Icc 1 m, C r ≤ B ^ r) →
      ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m ≤
        ∑ r ∈ Finset.Icc 1 m, C r * Ψ ^ r * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ (m - r))) →
      (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, X ω ^ m ≤ (3 * B * Ψ) ^ m)
    ∧ (∀ (η_min η_max : ℝ), η_min ≤ η_max → ∀ (z m q E : ℝ → ℂ),
      ContinuousOn z (Set.Icc η_min η_max) → ContinuousOn m (Set.Icc η_min η_max) → ContinuousOn q (Set.Icc η_min η_max) →
      (∀ η ∈ Set.Icc η_min η_max, m η ^ 2 + z η * m η + 1 = 0) →
      (∀ η ∈ Set.Icc η_min η_max, q η ^ 2 + z η * q η + 1 = E η) →
      (∀ η ∈ Set.Icc η_min η_max, 2 * m η + z η ≠ 0) →
      (∀ η ∈ Set.Icc η_min η_max, 4 * ‖E η‖ < ‖2 * m η + z η‖ ^ 2) →
      ‖q η_max - m η_max‖ ≤ ‖2 * m η_max + z η_max‖ / 2 →
      ∀ η ∈ Set.Icc η_min η_max, ‖q η - m η‖ < ‖2 * m η + z η‖ / 2 ∧ ‖q η - m η‖ ≤ 2 * ‖E η‖ / ‖2 * m η + z η‖)
    ∧ (∀ (n d : ℕ) (G : RegularGraph n d), (scaledAdj d G.1).IsHermitian)
    ∧ (∀ (n d p : ℕ) [NeZero n] [Nonempty (RegularGraph n d)], 1 ≤ p →
      ∀ (hH : ∀ G : RegularGraph n d, (scaledAdj d G.1).IsHermitian) (E₀ η s_norm ε B Ψ : ℝ),
      0 < η → 0 < s_norm → 0 < ε → 0 ≤ B → 0 ≤ Ψ →
      ∀ (m_ref : ℂ) (E_loop : RegularGraph n d → ℂ) (Ω_good : Set (RegularGraph n d)) (C : ℕ → ℝ),
      (∀ r, 0 ≤ C r) → (∀ r ∈ Finset.Icc 1 (2 * p), C r ≤ B ^ r) → m_ref.im + ε < 1 / (2 * (n : ℝ) * η) →
      (∀ G ∈ Ω_good, ‖normalizedStieltjes (hH G) (E₀ + η * Complex.I) - m_ref‖ ≤ (2 / s_norm) * ‖E_loop G‖) →
      (open Classical in let X : RegularGraph n d → ℝ := fun G => if G ∈ Ω_good then ‖E_loop G‖ else 0
        uniformRegularExpectTsum (fun G => X G ^ (2 * p)) ≤
          ∑ r ∈ Finset.Icc 1 (2 * p), C r * Ψ ^ r * uniformRegularExpectTsum (fun G => X G ^ (2 * p - r))) →
      uniformRegularProb n d {G : RegularGraph n d | ∃ k : Fin n, |(hH G).eigenvalues k - E₀| ≤ η} ≤
        uniformRegularProb n d Ω_goodᶜ + ENNReal.ofReal ((6 * B * Ψ / (s_norm * ε)) ^ (2 * p))) := by
  sorry

/-- Target 23 (`OF-1B` Symbolic `n`-Dependent Subgraph/Short-Cycle/Tree-Defect, Configuration-Model,
    Switching-Forest Sub-Gaussian Closure, & `𝒢_{8,3}` Non-Vacuity): direct uniform McKay edge and
    short-cycle bounds on `(𝒢_{n,d}, ℙ_{n,d})`, `R`-ball local tree-defect `O(C(d,R)/n) → 0` decay,
    configuration-model `k`-edge & Bollobás–McKay `L`-cycle envelopes, binomial switching-forest
    sub-Gaussian `L^{2p}` closure, and `4 ≤ |𝒢_{8,3}|`. -/
theorem op3_of1b_mckay_subgraph_short_cycle_cm_and_switching_forest :
    (∀ (n d : ℕ) [Nonempty (RegularGraph n d)] (u₁ v₁ : Fin n), u₁ ≠ v₁ → 2 * d ^ 2 + 4 * d < n * d →
      uniformRegularProb n d {G : RegularGraph n d | G.1.Adj u₁ v₁} ≤
        ENNReal.ofReal ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ))))
    ∧ (∀ (n d L : ℕ) [Nonempty (RegularGraph n d)] (hL : 3 ≤ L), 2 * d ^ 2 + 4 * d + 2 * L < n * d →
      uniformRegularExpectTsum (fun G : RegularGraph n d => open Classical in
        ((Finset.univ.filter fun c : Fin L ↪ Fin n =>
          ∀ i : Fin L, G.1.Adj (c i)
            (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)⟩)).card : ℝ)) ≤
        (n : ℝ) ^ L * ((d : ℝ) ^ 2 / ((n : ℝ) * (d : ℝ) - (d : ℝ) ^ 2 - 4 * (d : ℝ) - 2 * (L : ℝ))) ^ L)
    ∧ (∀ (d R : ℕ), 1 ≤ d → ∃ C : ℝ, 0 ≤ C ∧ Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (nhds 0) ∧
      ∀ (n : ℕ) [Nonempty (RegularGraph n d)] (v₀ : Fin n), 1 ≤ n →
        2 * (d ^ 2 + 4 * d + 2 * (2 * R + 1)) ≤ n * d →
        uniformRegularProb n d {G : RegularGraph n d |
          ∃ s ∈ Finset.range (R + 1), ∃ L, ∃ hL : L ∈ Finset.Icc 3 (2 * R + 1 - 2 * s),
          ∃ (w : Fin (s + L) ↪ Fin n),
            let hLpos : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) (Finset.mem_Icc.mp hL).1
            w ⟨0, Nat.lt_of_lt_of_le hLpos (Nat.le_add_left L s)⟩ = v₀ ∧
            (∀ j : Fin s, G.1.Adj (w ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right s L)⟩)
              (w ⟨j.1 + 1, Nat.add_lt_add_of_lt_of_le j.2 (Nat.succ_le_of_lt hLpos)⟩)) ∧
            (∀ k : Fin L, G.1.Adj (w ⟨s + k.1, Nat.add_lt_add_left k.2 s⟩)
              (w ⟨s + (k.1 + 1) % L, Nat.add_lt_add_left (Nat.mod_lt (k.1 + 1) hLpos) s⟩))} ≤
          ENNReal.ofReal (C / (n : ℝ)))
    ∧ ((∀ (n d k : ℕ), 1 ≤ n → 1 ≤ d → 4 * k ≤ n * d →
        (∏ j ∈ Finset.range k, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹) ≤ (2 / ((n : ℝ) * (d : ℝ))) ^ k)
      ∧ (∀ (n d L : ℕ), 1 ≤ n → 2 ≤ d → 3 ≤ L → 4 * L ≤ n * d →
        (2 * (L : ℝ))⁻¹ * (Nat.descFactorial n L : ℝ) * ((d * (d - 1) : ℕ) : ℝ) ^ L *
          (∏ j ∈ Finset.range L, (((n * d - 1 - 2 * j : ℕ) : ℝ))⁻¹) ≤ (2 * ((d - 1 : ℕ) : ℝ)) ^ L / (2 * (L : ℝ))))
    ∧ ((∀ (n d p : ℕ) [Nonempty (RegularGraph n d)], 1 ≤ p →
        ∀ (E : RegularGraph n d → ℂ) (Ω_good : Set (RegularGraph n d)) (C_sw Ψ : ℝ),
        0 ≤ C_sw → 0 ≤ Ψ → ∀ (C : ℕ → ℝ), (∀ r, 0 ≤ C r) →
        (∀ r ∈ Finset.Icc 1 (2 * p), C r ≤ (Nat.choose (2 * p) r : ℝ) * C_sw ^ r) →
        (open Classical in let X : RegularGraph n d → ℝ := fun G => if G ∈ Ω_good then ‖E G‖ else 0
          uniformRegularExpectTsum (fun G => X G ^ (2 * p)) ≤
            ∑ r ∈ Finset.Icc 1 (2 * p), C r * Ψ ^ r * uniformRegularExpectTsum (fun G => X G ^ (2 * p - r))) →
        (open Classical in uniformRegularExpectTsum (fun G => (if G ∈ Ω_good then ‖E G‖ else 0) ^ (2 * p)) ≤
          (6 * (p : ℝ) * C_sw * Ψ) ^ (2 * p)))
      ∧ 4 ≤ Nat.card (RegularGraph 8 3)) := by
  sorry

end

end MorpheusSGI21Challenge
