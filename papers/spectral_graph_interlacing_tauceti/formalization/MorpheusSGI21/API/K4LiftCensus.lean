-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact Exhaustive `K_4` Signing (`64`) & `3`-Lift (`216`) Spectral Census API

Kernel-checked Mathlib4 formalization (`MorpheusSGI21.API.K4LiftCensus`) closing **Theorem 10**
of Morpheus Paper #21 in full directly from the literal `4×4` signed adjacency matrices and
`12×12` `3`-lift adjacency matrices:
- All `64` signings of `K_4`: `48` Ramanujan (`ρ = √5`), `16` non-Ramanujan (`ρ = 3`), exact
  average `X^4 - 6 X^2 + 3` (`√(3 + √6) < 2√2`);
- All `216` gauge-fixed `3`-lifts of `K_4`: universal `12 = 4 + 8` old/new factorization,
  universal `(S_4 × S_3)` gauge-preserving permutation isomorphism, `11`-orbit exact integer
  block-diagonalization, exact census (`158` connected Ramanujan incl. `6` Truncated Tetrahedra,
  `36` connected non-Ramanujan, `22` disconnected, `0` connected bipartite), exact expected
  polynomial `X^8 - 12 X^6 + 42 X^4 - 40 X^2 + 6`, and `4`-root IVT enclosure in `(0, 7) ⊂ (0, 8)`.
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix Polynomial

/-! ### Part 0: Reusable Integer Similarity & Block-Diagonal Charpoly Infrastructure -/

/-- Polymorphic exact integer similarity invariance of `Matrix.charpoly`:
    if `Q * Qi = d • 1`, `Qi * Q = d • 1` (`d ≠ 0`), and `M * Q = Q * T` over `ℤ`,
    then `M.charpoly = T.charpoly`. -/
public lemma charpoly_eq_of_int_conj {n : ℕ} (M T Q Qi : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hd : d ≠ 0)
    (hinv_r : Q * Qi = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hinv_l : Qi * Q = d • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hconj : M * Q = Q * T) :
    M.charpoly = T.charpoly := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  have hdq : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hQ_inv : (Q.map φ) * (((d : ℚ)⁻¹) • (Qi.map φ)) = 1 := by
    rw [Matrix.mul_smul]
    have hmul : Q.map φ * Qi.map φ = (Q * Qi).map φ :=
      (RingHom.mapMatrix φ).map_mul Q Qi |>.symm
    rw [hmul, hinv_r]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, φ,
      Int.coe_castRingHom]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ hdq]
    · simp [hij]
  have hQ_linv : (((d : ℚ)⁻¹) • (Qi.map φ)) * (Q.map φ) = 1 := by
    rw [Matrix.smul_mul]
    have hmul : Qi.map φ * Q.map φ = (Qi * Q).map φ :=
      (RingHom.mapMatrix φ).map_mul Qi Q |>.symm
    rw [hmul, hinv_l]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul, φ,
      Int.coe_castRingHom]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ hdq]
    · simp [hij]
  have hconj_q : M.map φ * Q.map φ = Q.map φ * T.map φ := by
    have h1 : M.map φ * Q.map φ = (M * Q).map φ := (RingHom.mapMatrix φ).map_mul M Q |>.symm
    have h2 : Q.map φ * T.map φ = (Q * T).map φ := (RingHom.mapMatrix φ).map_mul Q T |>.symm
    rw [h1, h2, hconj]
  have hT_eq : T.map φ = ((((d : ℚ)⁻¹) • (Qi.map φ)) * M.map φ) * Q.map φ := by
    rw [Matrix.mul_assoc, hconj_q, ← Matrix.mul_assoc, hQ_linv, Matrix.one_mul]
  have hcp_q : (M.map φ).charpoly = (T.map φ).charpoly := by
    rw [hT_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQ_inv, Matrix.one_mul]
  rw [Matrix.charpoly_map, Matrix.charpoly_map] at hcp_q
  exact Polynomial.map_injective φ Int.cast_injective hcp_q

private lemma charpoly_fin_two_int (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, zero_sub,
    map_add, map_sub, map_mul]
  ring

private lemma charpoly_fin_three_companion_int (c0 c1 c2 : ℤ) :
    (!![(0 : ℤ), 0, c0; 1, 0, c1; 0, 1, c2]).charpoly =
      X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0 := by
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  simp [Matrix.scalar_apply, RingHom.mapMatrix_apply]
  ring

private def block111122 (a0 a1 a2 a3 p1 q1 r1 s1 p2 q2 r2 s2 : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![a0, 0, 0, 0, 0, 0, 0, 0; 0, a1, 0, 0, 0, 0, 0, 0;
     0, 0, a2, 0, 0, 0, 0, 0; 0, 0, 0, a3, 0, 0, 0, 0;
     0, 0, 0, 0, p1, q1, 0, 0; 0, 0, 0, 0, r1, s1, 0, 0;
     0, 0, 0, 0, 0, 0, p2, q2; 0, 0, 0, 0, 0, 0, r2, s2]

private def block1133 (a0 a1 c0 c1 c2 d0 d1 d2 : ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  !![a0, 0, 0, 0, 0, 0, 0, 0; 0, a1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, c0, 0, 0, 0; 0, 0, 1, 0, c1, 0, 0, 0;
     0, 0, 0, 1, c2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, d0;
     0, 0, 0, 0, 0, 1, 0, d1; 0, 0, 0, 0, 0, 0, 1, d2]

private lemma charpoly_block111122 (a0 a1 a2 a3 p1 q1 r1 s1 p2 q2 r2 s2 : ℤ) :
    (block111122 a0 a1 a2 a3 p1 q1 r1 s1 p2 q2 r2 s2).charpoly =
      (X - C a0) * (X - C a1) * (X - C a2) * (X - C a3)
      * (X ^ 2 - C (p1 + s1) * X + C (p1 * s1 - q1 * r1))
      * (X ^ 2 - C (p2 + s2) * X + C (p2 * s2 - q2 * r2)) := by
  let e8 : Fin 8 ≃ (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) :=
    (finSumFinEquiv (m := 4) (n := 4)).symm.trans
      (Equiv.sumCongr (finSumFinEquiv (m := 2) (n := 2)).symm
        (finSumFinEquiv (m := 2) (n := 2)).symm)
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a0, 0; 0, a1]
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![a2, 0; 0, a3]
  let C1 : Matrix (Fin 2) (Fin 2) ℤ := !![p1, q1; r1, s1]
  let C2 : Matrix (Fin 2) (Fin 2) ℤ := !![p2, q2; r2, s2]
  have hre : (block111122 a0 a1 a2 a3 p1 q1 r1 s1 p2 q2 r2 s2).reindex e8 e8 =
      Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 (Matrix.fromBlocks C1 0 0 C2) := by
    ext i j
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.charpoly_reindex e8, hre]
  simp only [Matrix.charpoly_fromBlocks_zero₁₂, charpoly_fin_two_int, A, B, C1, C2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
    map_add, map_mul]
  ring

private lemma charpoly_block1133 (a0 a1 c0 c1 c2 d0 d1 d2 : ℤ) :
    (block1133 a0 a1 c0 c1 c2 d0 d1 d2).charpoly =
      (X - C a0) * (X - C a1)
      * (X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0)
      * (X ^ 3 - C d2 * X ^ 2 - C d1 * X - C d0) := by
  let e8 : Fin 8 ≃ Fin 2 ⊕ (Fin 3 ⊕ Fin 3) :=
    (finSumFinEquiv (m := 2) (n := 6)).symm.trans
      (Equiv.sumCongr (Equiv.refl (Fin 2)) (finSumFinEquiv (m := 3) (n := 3)).symm)
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a0, 0; 0, a1]
  let C1 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, c0; 1, 0, c1; 0, 1, c2]
  let C2 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, d0; 1, 0, d1; 0, 1, d2]
  have hre : (block1133 a0 a1 c0 c1 c2 d0 d1 d2).reindex e8 e8 =
      Matrix.fromBlocks A 0 0 (Matrix.fromBlocks C1 0 0 C2) := by
    ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.charpoly_reindex e8, hre]
  simp only [Matrix.charpoly_fromBlocks_zero₁₂, charpoly_fin_two_int,
    charpoly_fin_three_companion_int, A, C1, C2,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
    map_add, map_mul]
  ring

/-! ### Part 1: Exact Exhaustive `64`-Signing Census of `K_4` -/

/-- Sign helper `true ↦ 1`, `false ↦ -1`. -/
public def boolSign (b : Bool) : ℤ := if b then 1 else -1

/-- Literal `4×4` signed adjacency matrix of `K_4` for edge signing `s : Fin 6 → Bool`. -/
public def signedK4Mat (s : Fin 6 → Bool) : Matrix (Fin 4) (Fin 4) ℤ :=
  let a := boolSign (s 0); let b := boolSign (s 1); let c := boolSign (s 2)
  let d := boolSign (s 3); let e := boolSign (s 4); let f := boolSign (s 5)
  !![0, a, b, c; a, 0, d, e; b, d, 0, f; c, e, f, 0]

private lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by cases b <;> rfl

/-- Universal `4×4` closed-form characteristic polynomial of every `K_4` signing. -/
public lemma signedK4Mat_charpoly (s : Fin 6 → Bool) :
    let a := boolSign (s 0); let b := boolSign (s 1); let c := boolSign (s 2)
    let d := boolSign (s 3); let e := boolSign (s 4); let f := boolSign (s 5)
    let t0 := a * b * d; let t1 := a * c * e; let t2 := b * c * f; let t3 := d * e * f
    (signedK4Mat s).charpoly =
      X ^ 4 - C 6 * X ^ 2 - C (2 * (t0 + t1 + t2 + t3)) * X
        + C (3 - 2 * (t0 * t1 + t0 * t2 + t1 * t2)) := by
  intro a b c d e f t0 t1 t2 t3
  have ha : a ^ 2 = 1 := boolSign_sq (s 0)
  have hb : b ^ 2 = 1 := boolSign_sq (s 1)
  have hc : c ^ 2 = 1 := boolSign_sq (s 2)
  have hd : d ^ 2 = 1 := boolSign_sq (s 3)
  have he : e ^ 2 = 1 := boolSign_sq (s 4)
  have hf : f ^ 2 = 1 := boolSign_sq (s 5)
  have hdet_raw : (signedK4Mat s).charpoly =
      X ^ 4 - C (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) * X ^ 2
      - C (2 * (t0 + t1 + t2 + t3)) * X
      + C (a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2
          - 2 * (a * b * e * f + a * c * d * f + b * c * d * e)) := by
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, signedK4Mat, Fin.succAbove, Fin.lt_def, Fin.ext_iff, t0, t1, t2, t3]
    ring
  have hc2 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 = 6 := by
    rw [ha, hb, hc, hd, he, hf]; norm_num
  have hc0 : a ^ 2 * f ^ 2 + b ^ 2 * e ^ 2 + c ^ 2 * d ^ 2
      - 2 * (a * b * e * f + a * c * d * f + b * c * d * e)
      = 3 - 2 * (t0 * t1 + t0 * t2 + t1 * t2) := by
    have h1 : t0 * t1 = a ^ 2 * (b * c * d * e) := by simp only [t0, t1]; ring
    have h2 : t0 * t2 = b ^ 2 * (a * c * d * f) := by simp only [t0, t2]; ring
    have h3 : t1 * t2 = c ^ 2 * (a * b * e * f) := by simp only [t1, t2]; ring
    rw [h1, h2, h3, ha, hb, hc, hd, he, hf]; ring
  rw [hdet_raw, hc2, hc0]

/-- Classification of a `K_4` signing by its exact triangle-sign sum `t0 + t1 + t2 + t3`. -/
public def signingTriSum (s : Fin 6 → Bool) : ℤ :=
  boolSign (s 0) * boolSign (s 1) * boolSign (s 3)
  + boolSign (s 0) * boolSign (s 2) * boolSign (s 4)
  + boolSign (s 1) * boolSign (s 2) * boolSign (s 5)
  + boolSign (s 3) * boolSign (s 4) * boolSign (s 5)

/-- **Theorem 10(i) Complete Kernel-Checked `64`-Signing Census of `K_4`.** -/
public theorem k4_64_signings_exact_census :
    ((Finset.univ.filter fun s : Fin 6 → Bool =>
        (signedK4Mat s).charpoly = (X ^ 2 - C 5) * (X ^ 2 - C 1)).card = 48)
    ∧ ((Finset.univ.filter fun s : Fin 6 → Bool =>
        (signedK4Mat s).charpoly = (X - C 3) * (X + C 1) ^ 3).card = 8)
    ∧ ((Finset.univ.filter fun s : Fin 6 → Bool =>
        (signedK4Mat s).charpoly = (X + C 3) * (X - C 1) ^ 3).card = 8)
    ∧ ((∑ s : Fin 6 → Bool, (signedK4Mat s).charpoly) = C 64 * (X ^ 4 - C 6 * X ^ 2 + C 3))
    ∧ (∀ x : ℝ, x ^ 4 - 6 * x ^ 2 + 3 = 0 → |x| < 2 * Real.sqrt 2) := by
  have hclass : ∀ s : Fin 6 → Bool,
      (signingTriSum s = 0 ∧ (signedK4Mat s).charpoly = (X ^ 2 - C 5) * (X ^ 2 - C 1))
      ∨ (signingTriSum s = 4 ∧ (signedK4Mat s).charpoly = (X - C 3) * (X + C 1) ^ 3)
      ∨ (signingTriSum s = -4 ∧ (signedK4Mat s).charpoly = (X + C 3) * (X - C 1) ^ 3) := by
    intro s
    have hspec := signedK4Mat_charpoly s
    dsimp only at hspec
    have htri : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let a := boolSign b0; let b := boolSign b1; let c := boolSign b2
        let d := boolSign b3; let e := boolSign b4; let f := boolSign b5
        let t0 := a * b * d; let t1 := a * c * e; let t2 := b * c * f; let t3 := d * e * f
        (t0 + t1 + t2 + t3 = 0 ∧ 3 - 2 * (t0 * t1 + t0 * t2 + t1 * t2) = 5)
        ∨ (t0 + t1 + t2 + t3 = 4 ∧ 3 - 2 * (t0 * t1 + t0 * t2 + t1 * t2) = -3)
        ∨ (t0 + t1 + t2 + t3 = -4 ∧ 3 - 2 * (t0 * t1 + t0 * t2 + t1 * t2) = -3) := by
      decide +kernel
    rcases htri (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, ?_⟩; rw [hspec, h1, h2]; norm_num; ring
    · right; left; refine ⟨h1, ?_⟩; rw [hspec, h1, h2]; norm_num; ring
    · right; right; refine ⟨h1, ?_⟩; rw [hspec, h1, h2]; norm_num; ring
  have hne01 : (X ^ 2 - C (5 : ℤ)) * (X ^ 2 - C 1) ≠ (X - C 3) * (X + C 1) ^ 3 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hne02 : (X ^ 2 - C (5 : ℤ)) * (X ^ 2 - C 1) ≠ (X + C 3) * (X - C 1) ^ 3 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hne12 : (X - C (3 : ℤ)) * (X + C 1) ^ 3 ≠ (X + C 3) * (X - C 1) ^ 3 := by
    intro h; have := congrArg (Polynomial.eval 1) h; norm_num at this
  have hfilt0 : (Finset.univ.filter fun s : Fin 6 → Bool =>
      (signedK4Mat s).charpoly = (X ^ 2 - C 5) * (X ^ 2 - C 1))
      = Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = 0 := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hclass s with ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hp⟩
    · rw [hs, hp]; exact iff_of_true rfl rfl
    · rw [hs, hp]; exact iff_of_false hne01.symm (by decide)
    · rw [hs, hp]; exact iff_of_false hne02.symm (by decide)
  have hfilt1 : (Finset.univ.filter fun s : Fin 6 → Bool =>
      (signedK4Mat s).charpoly = (X - C 3) * (X + C 1) ^ 3)
      = Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = 4 := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hclass s with ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hp⟩
    · rw [hs, hp]; exact iff_of_false hne01 (by decide)
    · rw [hs, hp]; exact iff_of_true rfl rfl
    · rw [hs, hp]; exact iff_of_false hne12.symm (by decide)
  have hfilt2 : (Finset.univ.filter fun s : Fin 6 → Bool =>
      (signedK4Mat s).charpoly = (X + C 3) * (X - C 1) ^ 3)
      = Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = -4 := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hclass s with ⟨hs, hp⟩ | ⟨hs, hp⟩ | ⟨hs, hp⟩
    · rw [hs, hp]; exact iff_of_false hne02 (by decide)
    · rw [hs, hp]; exact iff_of_false hne12 (by decide)
    · rw [hs, hp]; exact iff_of_true rfl rfl
  have hc48 : (Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = 0).card = 48 := by
    decide +kernel
  have hc8a : (Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = 4).card = 8 := by
    decide +kernel
  have hc8b : (Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = -4).card = 8 := by
    decide +kernel
  refine ⟨by rw [hfilt0, hc48], by rw [hfilt1, hc8a], by rw [hfilt2, hc8b], ?_, ?_⟩
  · set S0 := Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = 0
    set S1 := Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = 4
    set S2 := Finset.univ.filter fun s : Fin 6 → Bool => signingTriSum s = -4
    have huniv : (Finset.univ : Finset (Fin 6 → Bool)) = S0 ∪ (S1 ∪ S2) := by
      ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, S0, S1, S2, true_and]
      rcases hclass s with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro s h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd0 : Disjoint S0 (S1 ∪ S2) := by
      rw [Finset.disjoint_left]; intro s h0 h12
      have h0' := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    rw [huniv, Finset.sum_union hd0, Finset.sum_union hd12]
    have hs0 : ∑ s ∈ S0, (signedK4Mat s).charpoly = 48 • ((X ^ 2 - C 5) * (X ^ 2 - C 1)) := by
      rw [Finset.sum_congr rfl fun s hs => by
        rcases hclass s with ⟨_, hp⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact hp
        · exact absurd (Finset.mem_filter.mp hs).2 (by omega)
        · exact absurd (Finset.mem_filter.mp hs).2 (by omega)]
      rw [Finset.sum_const, hc48]
    have hs1 : ∑ s ∈ S1, (signedK4Mat s).charpoly = 8 • ((X - C 3) * (X + C 1) ^ 3) := by
      rw [Finset.sum_congr rfl fun s hs => by
        rcases hclass s with ⟨h, _⟩ | ⟨_, hp⟩ | ⟨h, _⟩
        · exact absurd (Finset.mem_filter.mp hs).2 (by omega)
        · exact hp
        · exact absurd (Finset.mem_filter.mp hs).2 (by omega)]
      rw [Finset.sum_const, hc8a]
    have hs2 : ∑ s ∈ S2, (signedK4Mat s).charpoly = 8 • ((X + C 3) * (X - C 1) ^ 3) := by
      rw [Finset.sum_congr rfl fun s hs => by
        rcases hclass s with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hp⟩
        · exact absurd (Finset.mem_filter.mp hs).2 (by omega)
        · exact absurd (Finset.mem_filter.mp hs).2 (by omega)
        · exact hp]
      rw [Finset.sum_const, hc8b]
    rw [hs0, hs1, hs2]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, map_ofNat, map_one]; ring
  · intro x hx
    have hsq : x ^ 2 < 8 := by nlinarith [sq_nonneg (x ^ 2 - 3)]
    have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
    have hpos : 0 < 2 * Real.sqrt 2 := by positivity
    nlinarith [sq_abs x, abs_nonneg x]

/-! ### Part 2: Exact Exhaustive `216`-Lift `3`-Lift Census of `K_4` -/

/-- Exact enumeration of `S_3` (`Fin 6 → Fin 3 → Fin 3`). -/
public def s3Perm (p : Fin 6) : Fin 3 → Fin 3 :=
  match p.1 with
  | 0 => ![0, 1, 2] | 1 => ![0, 2, 1] | 2 => ![1, 0, 2]
  | 3 => ![1, 2, 0] | 4 => ![2, 0, 1] | _ => ![2, 1, 0]

/-- Inverse in `S_3`. -/
public def s3Inv (p : Fin 6) : Fin 6 :=
  match p.1 with | 3 => 4 | 4 => 3 | _ => p

/-- Group composition in `S_3`: `s3Perm (s3Mul p q) x = s3Perm p (s3Perm q x)`. -/
public def s3Mul (p q : Fin 6) : Fin 6 :=
  match p.1 with
  | 0 => ![0, 1, 2, 3, 4, 5] q
  | 1 => ![1, 0, 4, 5, 2, 3] q
  | 2 => ![2, 3, 0, 1, 5, 4] q
  | 3 => ![3, 2, 5, 4, 0, 1] q
  | 4 => ![4, 5, 1, 0, 3, 2] q
  | _ => ![5, 4, 3, 2, 1, 0] q

private lemma s3Perm_mul (p q : Fin 6) (x : Fin 3) :
    s3Perm (s3Mul p q) x = s3Perm p (s3Perm q x) := by revert p q x; decide +kernel

private lemma s3Perm_inv_left (p : Fin 6) (x : Fin 3) :
    s3Perm (s3Inv p) (s3Perm p x) = x := by revert p x; decide +kernel

private lemma s3Perm_inv_right (p : Fin 6) (x : Fin 3) :
    s3Perm p (s3Perm (s3Inv p) x) = x := by revert p x; decide +kernel

/-- Exact enumeration of `S_4` (`Fin 24 → Fin 4 → Fin 4`). -/
public def s4Perm (a : Fin 24) : Fin 4 → Fin 4 :=
  match a.1 with
  | 0 => ![0, 1, 2, 3] | 1 => ![0, 1, 3, 2]
  | 2 => ![0, 2, 1, 3] | 3 => ![0, 2, 3, 1]
  | 4 => ![0, 3, 1, 2] | 5 => ![0, 3, 2, 1]
  | 6 => ![1, 0, 2, 3] | 7 => ![1, 0, 3, 2]
  | 8 => ![1, 2, 0, 3] | 9 => ![1, 2, 3, 0]
  | 10 => ![1, 3, 0, 2] | 11 => ![1, 3, 2, 0]
  | 12 => ![2, 0, 1, 3] | 13 => ![2, 0, 3, 1]
  | 14 => ![2, 1, 0, 3] | 15 => ![2, 1, 3, 0]
  | 16 => ![2, 3, 0, 1] | 17 => ![2, 3, 1, 0]
  | 18 => ![3, 0, 1, 2] | 19 => ![3, 0, 2, 1]
  | 20 => ![3, 1, 0, 2] | 21 => ![3, 1, 2, 0]
  | 22 => ![3, 2, 0, 1] | _ => ![3, 2, 1, 0]

/-- Decode `t : Fin 216` into its spanning-tree-free edge permutations `(p12, p13, p23)`. -/
public def liftEdgePerm (t : Fin 216) (u v : Fin 4) : Fin 6 :=
  let p12 : Fin 6 := Fin.ofNat 6 (t.1 / 36)
  let p13 : Fin 6 := Fin.ofNat 6 (t.1 / 6)
  let p23 : Fin 6 := Fin.ofNat 6 t.1
  match u.1, v.1 with
  | 1, 2 => p12 | 2, 1 => s3Inv p12
  | 1, 3 => p13 | 3, 1 => s3Inv p13
  | 2, 3 => p23 | 3, 2 => s3Inv p23
  | _, _ => 0

private lemma liftEdgePerm_inv (t : Fin 216) (u v : Fin 4) :
    liftEdgePerm t v u = s3Inv (liftEdgePerm t u v) := by
  have hinv_inv : ∀ p : Fin 6, s3Inv (s3Inv p) = p := by decide +kernel
  have hinv0 : s3Inv 0 = 0 := rfl
  fin_cases u <;> fin_cases v <;> simp [liftEdgePerm, hinv_inv, hinv0]

/-- Literal `12×12` symmetric adjacency matrix of `3`-lift `t : Fin 216` of `K_4`. -/
public def lift3AdjMat (t : Fin 216) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    let u : Fin 4 := Fin.ofNat 4 (i.1 / 3)
    let v : Fin 4 := Fin.ofNat 4 (j.1 / 3)
    let fi : Fin 3 := Fin.ofNat 3 i.1
    let fj : Fin 3 := Fin.ofNat 3 j.1
    if u ≠ v ∧ fj = s3Perm (liftEdgePerm t u v) fi then 1 else 0

/-- Exact `4×4` adjacency matrix of `K_4`. -/
public def k4AdjMat : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun u v => if u = v then 0 else 1

/-- Exact `2×2` irreducible `S_3` representation block in the `{e_0 - e_1, e_0 - e_2}` fiber basis. -/
public def s3NewBlock (p : Fin 6) : Matrix (Fin 2) (Fin 2) ℤ :=
  match p.1 with
  | 0 => !![1, 0; 0, 1]   | 1 => !![0, 1; 1, 0]   | 2 => !![-1, -1; 0, 1]
  | 3 => !![0, 1; -1, -1] | 4 => !![-1, -1; 1, 0] | _ => !![1, 0; -1, -1]

/-- Exact `8×8` new-eigenvalue adjacency matrix of `3`-lift `t : Fin 216` of `K_4`. -/
public def lift3NewMat (t : Fin 216) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j =>
    let u : Fin 4 := Fin.ofNat 4 (i.1 / 2)
    let v : Fin 4 := Fin.ofNat 4 (j.1 / 2)
    let r : Fin 2 := Fin.ofNat 2 i.1
    let c : Fin 2 := Fin.ofNat 2 j.1
    if u = v then 0 else s3NewBlock (liftEdgePerm t u v) r c

private def u3Fiber : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, -1, 0; 1, 0, -1]
private def ui3Fiber : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; 1, -2, 1; 1, 1, -2]

private def U12Mat : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    let u : Fin 4 := ⟨i.1 / 3, by omega⟩
    let r : Fin 3 := ⟨i.1 % 3, by omega⟩
    if h : j.1 < 4 then
      if u.1 = j.1 then u3Fiber r 0 else 0
    else
      let v : Fin 4 := ⟨(j.1 - 4) / 2, by omega⟩
      let c : Fin 2 := ⟨(j.1 - 4) % 2, by omega⟩
      if u = v then u3Fiber r ⟨c.1 + 1, by omega⟩ else 0

private def U12InvMat : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    let v : Fin 4 := ⟨j.1 / 3, by omega⟩
    let c : Fin 3 := ⟨j.1 % 3, by omega⟩
    if h : i.1 < 4 then
      if i.1 = v.1 then ui3Fiber 0 c else 0
    else
      let u : Fin 4 := ⟨(i.1 - 4) / 2, by omega⟩
      let r : Fin 2 := ⟨(i.1 - 4) % 2, by omega⟩
      if u = v then ui3Fiber ⟨r.1 + 1, by omega⟩ c else 0

private def blockOldNew (t : Fin 216) : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun i j =>
    if hi : i.1 < 4 then
      if hj : j.1 < 4 then k4AdjMat ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else
      if hj : j.1 < 4 then 0 else lift3NewMat t ⟨i.1 - 4, by omega⟩ ⟨j.1 - 4, by omega⟩

private lemma k4AdjMat_charpoly :
    k4AdjMat.charpoly = (X - C 3) * (X + C 1) ^ 3 := by
  have heq : k4AdjMat = signedK4Mat (fun _ => true) := by decide +kernel
  rw [heq]
  have h := signedK4Mat_charpoly (fun _ => true)
  dsimp only at h
  rw [h]; norm_num [boolSign]; ring

private def fin12Equiv43 : Fin 12 ≃ Fin 4 × Fin 3 where
  toFun i := (⟨i.1 / 3, by omega⟩, ⟨i.1 % 3, by omega⟩)
  invFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def fin12Equiv48 : Fin 12 ≃ Fin 4 ⊕ (Fin 4 × Fin 2) where
  toFun i :=
    if h : i.1 < 4 then Sum.inl ⟨i.1, h⟩
    else Sum.inr (⟨(i.1 - 4) / 2, by omega⟩, ⟨(i.1 - 4) % 2, by omega⟩)
  invFun s := match s with
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (w, c) => ⟨4 + 2 * w.1 + c.1, by omega⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private lemma sum_fin12_3 (F : Fin 12 → ℤ) :
    (∑ x : Fin 12, F x) = ∑ w : Fin 4, ∑ f : Fin 3, F ⟨3 * w.1 + f.1, by omega⟩ := by
  rw [Fintype.sum_equiv fin12Equiv43 F (fun p => F (fin12Equiv43.symm p))
    (fun x => by simp [fin12Equiv43.symm_apply_apply]), Fintype.sum_prod_type]
  rfl

private lemma sum_fin12_48 (F : Fin 12 → ℤ) :
    (∑ x : Fin 12, F x) =
      (∑ a : Fin 4, F ⟨a.1, by omega⟩)
      + ∑ w : Fin 4, ∑ c : Fin 2, F ⟨4 + 2 * w.1 + c.1, by omega⟩ := by
  rw [Fintype.sum_equiv fin12Equiv48 F (fun s => F (fin12Equiv48.symm s))
    (fun x => by simp [fin12Equiv48.symm_apply_apply]), Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- Universal `12 = 4 + 8` old/new characteristic polynomial factorization for EVERY `t : Fin 216`. -/
public theorem lift3AdjMat_charpoly_factor (t : Fin 216) :
    (lift3AdjMat t).charpoly = (X - C 3) * (X + C 1) ^ 3 * (lift3NewMat t).charpoly := by
  have hinv_r : U12Mat * U12InvMat = (3 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
    decide +kernel
  have hinv_l : U12InvMat * U12Mat = (3 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
    decide +kernel
  have hfiber0 : ∀ (p : Fin 6) (r : Fin 3),
      (∑ f : Fin 3, (if f = s3Perm p r then (1 : ℤ) else 0) * u3Fiber f 0) = u3Fiber r 0 := by
    decide +kernel
  have hfiber1 : ∀ (p : Fin 6) (r : Fin 3) (col : Fin 2),
      (∑ f : Fin 3, (if f = s3Perm p r then (1 : ℤ) else 0) * u3Fiber f ⟨col.1 + 1, by omega⟩) =
        ∑ c : Fin 2, u3Fiber r ⟨c.1 + 1, by omega⟩ * s3NewBlock p c col := by
    decide +kernel
  have hU_old : ∀ (w : Fin 4) (f : Fin 3) (v : Fin 4),
      U12Mat ⟨3 * w.1 + f.1, by omega⟩ ⟨v.1, by omega⟩ = if w = v then u3Fiber f 0 else 0 := by
    decide +kernel
  have hU_new : ∀ (w : Fin 4) (f : Fin 3) (v : Fin 4) (col : Fin 2),
      U12Mat ⟨3 * w.1 + f.1, by omega⟩ ⟨4 + 2 * v.1 + col.1, by omega⟩ =
        if w = v then u3Fiber f ⟨col.1 + 1, by omega⟩ else 0 := by
    decide +kernel
  have hAdj_at : ∀ (u w : Fin 4) (r f : Fin 3),
      lift3AdjMat t ⟨3 * u.1 + r.1, by omega⟩ ⟨3 * w.1 + f.1, by omega⟩ =
        if u ≠ w ∧ f = s3Perm (liftEdgePerm t u w) r then 1 else 0 := by
    intro u w r f
    have hdu : Fin.ofNat 4 ((3 * u.1 + r.1) / 3) = u := Fin.ext (by simp [Fin.ofNat]; omega)
    have hdw : Fin.ofNat 4 ((3 * w.1 + f.1) / 3) = w := Fin.ext (by simp [Fin.ofNat]; omega)
    have hmu : Fin.ofNat 3 (3 * u.1 + r.1) = r := Fin.ext (by simp [Fin.ofNat])
    have hmw : Fin.ofNat 3 (3 * w.1 + f.1) = f := Fin.ext (by simp [Fin.ofNat])
    simp only [lift3AdjMat, Matrix.of_apply]
    rw [hdu, hdw, hmu, hmw]
  have hBlk_oo : ∀ (a v : Fin 4),
      blockOldNew t ⟨a.1, by omega⟩ ⟨v.1, by omega⟩ = if a = v then 0 else 1 := by
    intro a v; simp [blockOldNew, k4AdjMat, a.2, v.2, Fin.val_inj]
  have hBlk_no : ∀ (w v : Fin 4) (c : Fin 2),
      blockOldNew t ⟨4 + 2 * w.1 + c.1, by omega⟩ ⟨v.1, by omega⟩ = 0 := by
    intro w v c; have hge : ¬ (4 + 2 * w.1 + c.1 < 4) := by omega
    simp [blockOldNew, hge, v.2]
  have hBlk_on : ∀ (a v : Fin 4) (col : Fin 2),
      blockOldNew t ⟨a.1, by omega⟩ ⟨4 + 2 * v.1 + col.1, by omega⟩ = 0 := by
    intro a v col; have hge : ¬ (4 + 2 * v.1 + col.1 < 4) := by omega
    simp [blockOldNew, a.2, hge]
  have hBlk_nn : ∀ (w v : Fin 4) (c col : Fin 2),
      blockOldNew t ⟨4 + 2 * w.1 + c.1, by omega⟩ ⟨4 + 2 * v.1 + col.1, by omega⟩ =
        if w = v then 0 else s3NewBlock (liftEdgePerm t w v) c col := by
    intro w v c col
    have hge1 : ¬ (4 + 2 * w.1 + c.1 < 4) := by omega
    have hge2 : ¬ (4 + 2 * v.1 + col.1 < 4) := by omega
    have hdw : Fin.ofNat 4 ((4 + 2 * w.1 + c.1 - 4) / 2) = w :=
      Fin.ext (by simp [Fin.ofNat]; omega)
    have hdv : Fin.ofNat 4 ((4 + 2 * v.1 + col.1 - 4) / 2) = v :=
      Fin.ext (by simp [Fin.ofNat]; omega)
    have hmc : Fin.ofNat 2 (4 + 2 * w.1 + c.1 - 4) = c :=
      Fin.ext (by simp [Fin.ofNat]; omega)
    have hmcol : Fin.ofNat 2 (4 + 2 * v.1 + col.1 - 4) = col :=
      Fin.ext (by simp [Fin.ofNat]; omega)
    simp only [blockOldNew, Matrix.of_apply, hge1, hge2, ↓reduceDIte, lift3NewMat]
    rw [hdw, hdv, hmc, hmcol]
  have hconj : lift3AdjMat t * U12Mat = U12Mat * blockOldNew t := by
    ext i j
    obtain ⟨⟨u, r⟩, rfl⟩ := fin12Equiv43.symm.surjective i
    obtain ⟨s, rfl⟩ := fin12Equiv48.symm.surjective j
    simp only [Matrix.mul_apply, fin12Equiv43, fin12Equiv48, Equiv.coe_fn_symm_mk]
    rw [sum_fin12_3, sum_fin12_48]
    rcases s with v | ⟨v, col⟩
    · simp only [hAdj_at, hU_old, hBlk_oo, hBlk_no, mul_zero, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single (a := v), Finset.sum_eq_single (a := u)]
      · by_cases huv : u = v
        · simp [huv]
        · simp only [huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte, mul_one]
          exact hfiber0 (liftEdgePerm t u v) r
      · intro a _ hau; simp [hau.symm]
      · intro h; exact absurd (Finset.mem_univ u) h
      · intro w _ hwv; simp [hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · simp only [hAdj_at, hU_new, hBlk_on, hBlk_nn, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single (a := v), Finset.sum_eq_single (a := u)]
      · by_cases huv : u = v
        · simp [huv]
        · simp only [huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          exact hfiber1 (liftEdgePerm t u v) r col
      · intro w _ hwu; simp [hwu.symm]
      · intro h; exact absurd (Finset.mem_univ u) h
      · intro w _ hwv; simp [hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
  rw [charpoly_eq_of_int_conj (lift3AdjMat t) (blockOldNew t) U12Mat U12InvMat 3 (by decide) hinv_r hinv_l hconj]
  let e12 : Fin 12 ≃ Fin 4 ⊕ Fin 8 := (finSumFinEquiv (m := 4) (n := 8)).symm
  have hre : (blockOldNew t).reindex e12 e12 = Matrix.fromBlocks k4AdjMat 0 0 (lift3NewMat t) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · have hi : (finSumFinEquiv (m := 4) (n := 8) (Sum.inl i)).1 = i.1 := Fin.val_castAdd 8 i
      have hj : (finSumFinEquiv (m := 4) (n := 8) (Sum.inl j)).1 = j.1 := Fin.val_castAdd 8 j
      simp [e12, blockOldNew, hi, hj]
    · have hi : (finSumFinEquiv (m := 4) (n := 8) (Sum.inl i)).1 = i.1 := Fin.val_castAdd 8 i
      have hj : (finSumFinEquiv (m := 4) (n := 8) (Sum.inr j)).1 = 4 + j.1 := Fin.val_natAdd 4 j
      simp [e12, blockOldNew, hi, hj]
    · have hi : (finSumFinEquiv (m := 4) (n := 8) (Sum.inr i)).1 = 4 + i.1 := Fin.val_natAdd 4 i
      have hj : (finSumFinEquiv (m := 4) (n := 8) (Sum.inl j)).1 = j.1 := Fin.val_castAdd 8 j
      simp [e12, blockOldNew, hi, hj]
    · have hi : (finSumFinEquiv (m := 4) (n := 8) (Sum.inr i)).1 = 4 + i.1 := Fin.val_natAdd 4 i
      have hj : (finSumFinEquiv (m := 4) (n := 8) (Sum.inr j)).1 = 4 + j.1 := Fin.val_natAdd 4 j
      simp [e12, blockOldNew, hi, hj]
  rw [← Matrix.charpoly_reindex e12, hre, Matrix.charpoly_fromBlocks_zero₁₂, k4AdjMat_charpoly]

/-! #### Universal `(S_4 × S_3)` Gauge-Preserving Permutation Isomorphism -/

/-- Gauge-preserving `(S_4 × S_3)` fiber gauge for vertex relabeling `a ∈ S_4` and root fiber `g ∈ S_3`. -/
public def liftGauge (t : Fin 216) (a : Fin 24) (g : Fin 6) (v : Fin 4) : Fin 6 :=
  if v = 0 then g else s3Mul (liftEdgePerm t (s4Perm a 0) (s4Perm a v)) g

/-- Gauge-preserving `(S_4 × S_3)` action on `3`-lifts of `K_4`. -/
public def applyLiftAction (t : Fin 216) (a : Fin 24) (g : Fin 6) : Fin 216 :=
  let h := liftGauge t a g
  let p12 := s3Mul (s3Inv (h 2)) (s3Mul (liftEdgePerm t (s4Perm a 1) (s4Perm a 2)) (h 1))
  let p13 := s3Mul (s3Inv (h 3)) (s3Mul (liftEdgePerm t (s4Perm a 1) (s4Perm a 3)) (h 1))
  let p23 := s3Mul (s3Inv (h 3)) (s3Mul (liftEdgePerm t (s4Perm a 2) (s4Perm a 3)) (h 2))
  ⟨36 * p12.1 + 6 * p13.1 + p23.1, by omega⟩

private lemma liftEdgePerm_mk (p12 p13 p23 : Fin 6) :
    liftEdgePerm ⟨36 * p12.1 + 6 * p13.1 + p23.1, by omega⟩ 1 2 = p12
    ∧ liftEdgePerm ⟨36 * p12.1 + 6 * p13.1 + p23.1, by omega⟩ 1 3 = p13
    ∧ liftEdgePerm ⟨36 * p12.1 + 6 * p13.1 + p23.1, by omega⟩ 2 3 = p23 := by
  revert p12 p13 p23; decide +kernel

private lemma s4Perm_bijective (a : Fin 24) : Function.Bijective (s4Perm a) := by
  have hinj : ∀ a : Fin 24, Function.Injective (s4Perm a) := by decide +kernel
  exact Finite.injective_iff_bijective.mp (hinj a)

private lemma s3Perm_bijective (p : Fin 6) : Function.Bijective (s3Perm p) := by
  have hinj : ∀ p : Fin 6, Function.Injective (s3Perm p) := by decide +kernel
  exact Finite.injective_iff_bijective.mp (hinj p)

/-- Universal charpoly invariance of `lift3NewMat` under the full `(S_4 × S_3)` gauge action. -/
public theorem lift3NewMat_charpoly_applyLiftAction (t : Fin 216) (a : Fin 24) (g : Fin 6) :
    (lift3NewMat (applyLiftAction t a g)).charpoly = (lift3NewMat t).charpoly := by
  let fwd : Fin 12 → Fin 12 := fun i =>
    let v : Fin 4 := ⟨i.1 / 3, by omega⟩
    let f : Fin 3 := ⟨i.1 % 3, by omega⟩
    ⟨3 * (s4Perm a v).1 + (s3Perm (liftGauge t a g v) f).1, by omega⟩
  have hfwd_inj : Function.Injective fwd := by
    intro i j hij
    have hval := congrArg Fin.val hij
    simp only [fwd] at hval
    have hv : s4Perm a ⟨i.1 / 3, by omega⟩ = s4Perm a ⟨j.1 / 3, by omega⟩ := Fin.ext (by omega)
    have hdiv : i.1 / 3 = j.1 / 3 := congrArg Fin.val ((s4Perm_bijective a).1 hv)
    have hv_eq : (⟨i.1 / 3, by omega⟩ : Fin 4) = ⟨j.1 / 3, by omega⟩ := Fin.ext hdiv
    rw [hv_eq] at hval
    have hf : s3Perm (liftGauge t a g ⟨j.1 / 3, by omega⟩) ⟨i.1 % 3, by omega⟩ =
        s3Perm (liftGauge t a g ⟨j.1 / 3, by omega⟩) ⟨j.1 % 3, by omega⟩ := Fin.ext (by omega)
    have hmod : i.1 % 3 = j.1 % 3 := congrArg Fin.val ((s3Perm_bijective _).1 hf)
    exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin 12) := Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)
  have hedge : ∀ u v : Fin 4, u ≠ v →
      ∀ f : Fin 3,
        s3Perm (liftGauge t a g v) (s3Perm (liftEdgePerm (applyLiftAction t a g) u v) f) =
          s3Perm (liftEdgePerm t (s4Perm a u) (s4Perm a v)) (s3Perm (liftGauge t a g u) f) := by
    intro u v huv f
    have hmul_inv : ∀ p q : Fin 6, s3Inv (s3Mul p q) = s3Mul (s3Inv q) (s3Inv p) := by
      decide +kernel
    have hinv_inv : ∀ p : Fin 6, s3Inv (s3Inv p) = p := by decide +kernel
    have hs3_0 : ∀ x : Fin 3, s3Perm 0 x = x := by decide +kernel
    have hE0v : ∀ v : Fin 4, liftEdgePerm (applyLiftAction t a g) 0 v = 0 := fun v => by
      fin_cases v <;> rfl
    have hEv0 : ∀ u : Fin 4, liftEdgePerm (applyLiftAction t a g) u 0 = 0 := fun u => by
      fin_cases u <;> rfl
    have hmk := liftEdgePerm_mk
      (s3Mul (s3Inv (liftGauge t a g 2)) (s3Mul (liftEdgePerm t (s4Perm a 1) (s4Perm a 2)) (liftGauge t a g 1)))
      (s3Mul (s3Inv (liftGauge t a g 3)) (s3Mul (liftEdgePerm t (s4Perm a 1) (s4Perm a 3)) (liftGauge t a g 1)))
      (s3Mul (s3Inv (liftGauge t a g 3)) (s3Mul (liftEdgePerm t (s4Perm a 2) (s4Perm a 3)) (liftGauge t a g 2)))
    have hE12 : liftEdgePerm (applyLiftAction t a g) 1 2 =
        s3Mul (s3Inv (liftGauge t a g 2))
          (s3Mul (liftEdgePerm t (s4Perm a 1) (s4Perm a 2)) (liftGauge t a g 1)) := hmk.1
    have hE13 : liftEdgePerm (applyLiftAction t a g) 1 3 =
        s3Mul (s3Inv (liftGauge t a g 3))
          (s3Mul (liftEdgePerm t (s4Perm a 1) (s4Perm a 3)) (liftGauge t a g 1)) := hmk.2.1
    have hE23 : liftEdgePerm (applyLiftAction t a g) 2 3 =
        s3Mul (s3Inv (liftGauge t a g 3))
          (s3Mul (liftEdgePerm t (s4Perm a 2) (s4Perm a 3)) (liftGauge t a g 2)) := hmk.2.2
    match u, v with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact absurd rfl huv
    | 0, 1 | 0, 2 | 0, 3 => rw [hE0v, hs3_0]; simp [liftGauge, s3Perm_mul]
    | 1, 0 | 2, 0 | 3, 0 => rw [hEv0, hs3_0, liftEdgePerm_inv]; simp [liftGauge, s3Perm_mul, s3Perm_inv_left]
    | 1, 2 => rw [hE12]; simp only [s3Perm_mul, s3Perm_inv_right]
    | 1, 3 => rw [hE13]; simp only [s3Perm_mul, s3Perm_inv_right]
    | 2, 3 => rw [hE23]; simp only [s3Perm_mul, s3Perm_inv_right]
    | 2, 1 =>
      rw [liftEdgePerm_inv, hE12, hmul_inv, hmul_inv, hinv_inv, ← liftEdgePerm_inv]
      simp only [s3Perm_mul, s3Perm_inv_right]
    | 3, 1 =>
      rw [liftEdgePerm_inv, hE13, hmul_inv, hmul_inv, hinv_inv, ← liftEdgePerm_inv]
      simp only [s3Perm_mul, s3Perm_inv_right]
    | 3, 2 =>
      rw [liftEdgePerm_inv, hE23, hmul_inv, hmul_inv, hinv_inv, ← liftEdgePerm_inv]
      simp only [s3Perm_mul, s3Perm_inv_right]
  have hre : (lift3AdjMat t).reindex σ.symm σ.symm = lift3AdjMat (applyLiftAction t a g) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    change lift3AdjMat t (fwd i) (fwd j) = lift3AdjMat (applyLiftAction t a g) i j
    simp only [lift3AdjMat, Matrix.of_apply, fwd]
    set u : Fin 4 := ⟨i.1 / 3, by omega⟩
    set v : Fin 4 := ⟨j.1 / 3, by omega⟩
    set fi : Fin 3 := ⟨i.1 % 3, by omega⟩
    set fj : Fin 3 := ⟨j.1 % 3, by omega⟩
    have hu_eq : Fin.ofNat 4 (i.1 / 3) = u := Fin.ext (by simp [Fin.ofNat, u]; omega)
    have hv_eq : Fin.ofNat 4 (j.1 / 3) = v := Fin.ext (by simp [Fin.ofNat, v]; omega)
    have hfi_eq : Fin.ofNat 3 i.1 = fi := Fin.ext (by simp [Fin.ofNat, fi])
    have hfj_eq : Fin.ofNat 3 j.1 = fj := Fin.ext (by simp [Fin.ofNat, fj])
    have hdu : Fin.ofNat 4 ((3 * (s4Perm a u).1 + (s3Perm (liftGauge t a g u) fi).1) / 3) =
        s4Perm a u := Fin.ext (by simp [Fin.ofNat]; omega)
    have hdv : Fin.ofNat 4 ((3 * (s4Perm a v).1 + (s3Perm (liftGauge t a g v) fj).1) / 3) =
        s4Perm a v := Fin.ext (by simp [Fin.ofNat]; omega)
    have hmu : Fin.ofNat 3 (3 * (s4Perm a u).1 + (s3Perm (liftGauge t a g u) fi).1) =
        s3Perm (liftGauge t a g u) fi := Fin.ext (by simp [Fin.ofNat])
    have hmv : Fin.ofNat 3 (3 * (s4Perm a v).1 + (s3Perm (liftGauge t a g v) fj).1) =
        s3Perm (liftGauge t a g v) fj := Fin.ext (by simp [Fin.ofNat])
    rw [hdu, hdv, hmu, hmv, hu_eq, hv_eq, hfi_eq, hfj_eq]
    change (if s4Perm a u ≠ s4Perm a v ∧
        s3Perm (liftGauge t a g v) fj =
          s3Perm (liftEdgePerm t (s4Perm a u) (s4Perm a v)) (s3Perm (liftGauge t a g u) fi)
        then (1 : ℤ) else 0) =
      if u ≠ v ∧ fj = s3Perm (liftEdgePerm (applyLiftAction t a g) u v) fi then 1 else 0
    by_cases huv : u = v
    · simp [huv]
    · have hauv : s4Perm a u ≠ s4Perm a v := fun h => huv ((s4Perm_bijective a).1 h)
      have hiff : s3Perm (liftGauge t a g v) fj =
          s3Perm (liftEdgePerm t (s4Perm a u) (s4Perm a v)) (s3Perm (liftGauge t a g u) fi) ↔
          fj = s3Perm (liftEdgePerm (applyLiftAction t a g) u v) fi := by
        rw [← hedge u v huv fi]
        exact (s3Perm_bijective (liftGauge t a g v)).1.eq_iff
      simp [huv, hauv, hiff]
  have h12 : (lift3AdjMat (applyLiftAction t a g)).charpoly = (lift3AdjMat t).charpoly := by
    rw [← hre, Matrix.charpoly_reindex]
  rw [lift3AdjMat_charpoly_factor, lift3AdjMat_charpoly_factor] at h12
  have hk4_nz : ((X - C (3 : ℤ)) * (X + C 1) ^ 3) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  exact mul_left_cancel₀ hk4_nz h12

/-! #### Exact `11`-Orbit Representatives, Cover Map (`216/216`), and Block-Diagonal Certificates -/

/-- The `11` canonical orbit representatives in `Fin 216`. -/
public def orbitRep : Fin 11 → Fin 216 :=
  ![8, 45, 52, 1, 44, 3, 22, 53, 129, 43, 0]

/-- Exact `216`-element orbit cover table `(cid, a, g)` mapping every `t : Fin 216` to its orbit. -/
public def liftCover (t : Fin 216) : Fin 11 × Fin 24 × Fin 6 :=
  let a : Fin 6 := ⟨t.1 / 36, by omega⟩
  let b : Fin 6 := ⟨(t.1 / 6) % 6, by omega⟩
  let c : Fin 6 := ⟨t.1 % 6, by omega⟩
  match a.1, b.1 with
  | 0, 0 => ![(10, 0, 0), (3, 0, 0), (3, 0, 3), (5, 0, 0), (5, 0, 1), (3, 0, 2)] c
  | 0, 1 => ![(3, 2, 0), (3, 12, 0), (0, 0, 0), (0, 6, 1), (0, 6, 0), (0, 0, 1)] c
  | 0, 2 => ![(3, 2, 3), (0, 0, 5), (3, 12, 3), (0, 6, 5), (0, 6, 3), (0, 0, 3)] c
  | 0, 3 => ![(5, 2, 0), (0, 8, 1), (0, 8, 5), (5, 12, 1), (6, 0, 0), (0, 8, 2)] c
  | 0, 4 => ![(5, 2, 1), (0, 8, 0), (0, 8, 3), (6, 0, 1), (5, 12, 0), (0, 8, 4)] c
  | 0, _ => ![(3, 2, 2), (0, 0, 4), (0, 0, 2), (0, 6, 2), (0, 6, 4), (3, 12, 2)] c
  | 1, 0 => ![(3, 3, 0), (3, 13, 0), (0, 1, 0), (0, 7, 0), (0, 7, 1), (0, 1, 1)] c
  | 1, 1 => ![(3, 16, 0), (9, 0, 0), (4, 0, 0), (1, 0, 0), (1, 0, 1), (4, 0, 1)] c
  | 1, 2 => ![(0, 4, 0), (4, 2, 0), (4, 3, 5), (0, 18, 0), (2, 0, 0), (7, 0, 0)] c
  | 1, 3 => ![(0, 10, 0), (1, 2, 0), (0, 20, 0), (1, 12, 1), (2, 12, 0), (2, 2, 1)] c
  | 1, 4 => ![(0, 10, 1), (1, 2, 1), (2, 2, 0), (2, 12, 1), (1, 12, 0), (0, 20, 1)] c
  | 1, _ => ![(0, 4, 1), (4, 2, 1), (7, 0, 1), (2, 0, 1), (0, 18, 1), (4, 3, 4)] c
  | 2, 0 => ![(3, 3, 3), (0, 1, 5), (3, 13, 3), (0, 7, 3), (0, 7, 5), (0, 1, 3)] c
  | 2, 1 => ![(0, 4, 5), (4, 3, 0), (4, 2, 5), (2, 0, 5), (0, 18, 5), (7, 0, 5)] c
  | 2, 2 => ![(3, 16, 3), (4, 0, 5), (9, 0, 3), (1, 0, 3), (1, 0, 5), (4, 0, 3)] c
  | 2, 3 => ![(0, 10, 3), (2, 2, 5), (1, 2, 3), (1, 12, 5), (2, 12, 3), (0, 20, 3)] c
  | 2, 4 => ![(0, 10, 5), (0, 20, 5), (1, 2, 5), (2, 12, 5), (1, 12, 3), (2, 2, 3)] c
  | 2, _ => ![(0, 4, 3), (7, 0, 3), (4, 2, 3), (0, 18, 3), (2, 0, 3), (4, 3, 2)] c
  | 3, 0 => ![(5, 3, 0), (0, 9, 1), (0, 9, 5), (6, 1, 0), (5, 13, 1), (0, 9, 2)] c
  | 3, 1 => ![(0, 11, 0), (1, 3, 0), (0, 21, 0), (2, 13, 0), (1, 13, 1), (2, 3, 1)] c
  | 3, 2 => ![(0, 11, 3), (2, 3, 5), (1, 3, 3), (2, 13, 3), (1, 13, 5), (0, 21, 3)] c
  | 3, 3 => ![(5, 16, 0), (1, 16, 0), (1, 16, 3), (8, 0, 0), (8, 1, 0), (1, 16, 4)] c
  | 3, 4 => ![(6, 4, 1), (2, 16, 1), (2, 16, 5), (6, 18, 0), (8, 2, 1), (2, 16, 2)] c
  | 3, _ => ![(0, 11, 4), (0, 21, 4), (2, 3, 2), (2, 13, 4), (1, 13, 2), (1, 3, 4)] c
  | 4, 0 => ![(5, 3, 1), (0, 9, 0), (0, 9, 3), (5, 13, 0), (6, 1, 1), (0, 9, 4)] c
  | 4, 1 => ![(0, 11, 1), (1, 3, 1), (2, 3, 0), (1, 13, 0), (2, 13, 1), (0, 21, 1)] c
  | 4, 2 => ![(0, 11, 5), (0, 21, 5), (1, 3, 5), (1, 13, 3), (2, 13, 5), (2, 3, 3)] c
  | 4, 3 => ![(6, 4, 0), (2, 16, 0), (2, 16, 3), (8, 2, 0), (6, 18, 1), (2, 16, 4)] c
  | 4, 4 => ![(5, 16, 1), (1, 16, 1), (1, 16, 5), (8, 1, 1), (8, 0, 1), (1, 16, 2)] c
  | 4, _ => ![(0, 11, 2), (2, 3, 4), (0, 21, 2), (1, 13, 4), (2, 13, 2), (1, 3, 2)] c
  | _, 0 => ![(3, 3, 2), (0, 1, 4), (0, 1, 2), (0, 7, 4), (0, 7, 2), (3, 13, 2)] c
  | _, 1 => ![(0, 4, 4), (4, 3, 1), (7, 0, 4), (0, 18, 4), (2, 0, 4), (4, 2, 4)] c
  | _, 2 => ![(0, 4, 2), (7, 0, 2), (4, 3, 3), (2, 0, 2), (0, 18, 2), (4, 2, 2)] c
  | _, 3 => ![(0, 10, 4), (0, 20, 4), (2, 2, 2), (1, 12, 2), (2, 12, 4), (1, 2, 4)] c
  | _, 4 => ![(0, 10, 2), (2, 2, 4), (0, 20, 2), (2, 12, 2), (1, 12, 4), (1, 2, 2)] c
  | _, _ => ![(3, 16, 2), (4, 0, 4), (4, 0, 2), (1, 0, 4), (1, 0, 2), (9, 0, 2)] c

private lemma liftCover_exact (t : Fin 216) :
    let e := liftCover t
    applyLiftAction (orbitRep e.1) e.2.1 e.2.2 = t := by
  revert t; decide +kernel

private def orbitT0 : Matrix (Fin 8) (Fin 8) ℤ := block111122 (-1) (-1) 2 (-2) 0 3 1 (-1) 0 (-1) 1 3
private def orbitT1 : Matrix (Fin 8) (Fin 8) ℤ := block1133 (-1) 1 (-1) 5 (-1) (-3) 5 1
private def orbitT2 : Matrix (Fin 8) (Fin 8) ℤ := block111122 0 2 2 (-2) 0 2 1 0 0 2 1 (-2)
private def orbitT3 : Matrix (Fin 8) (Fin 8) ℤ := block111122 3 1 (-1) (-1) (-1) 0 0 (-1) 0 5 1 0
private def orbitT4 : Matrix (Fin 8) (Fin 8) ℤ := block111122 1 1 (-1) (-1) 0 3 1 0 0 7 1 0
private def orbitT5 : Matrix (Fin 8) (Fin 8) ℤ := block1133 (-1) (-1) (-3) 5 1 (-3) 5 1
private def orbitT6 : Matrix (Fin 8) (Fin 8) ℤ := block111122 (-1) (-1) 2 2 0 3 1 (-1) 0 3 1 (-1)
private def orbitT7 : Matrix (Fin 8) (Fin 8) ℤ := block111122 0 0 2 2 2 0 0 (-2) (-2) 0 0 (-2)
private def orbitT8 : Matrix (Fin 8) (Fin 8) ℤ := block111122 0 0 2 2 0 2 1 (-2) 0 2 1 (-2)
private def orbitT9 : Matrix (Fin 8) (Fin 8) ℤ := block111122 3 (-3) 1 1 1 0 0 (-1) (-1) 0 0 (-1)
private def orbitT10 : Matrix (Fin 8) (Fin 8) ℤ := block111122 3 3 (-1) (-1) (-1) 0 0 (-1) (-1) 0 0 (-1)

private def orbitQ0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 1, -2, 0, -2, 2, 0, 0; -1, -2, 1, -1, 1, -1, 3, 7; 1, 0, -2, -2, 1, -1, -1, 1; 1, 0, 1, 1, -2, 2, 4, 6;
     0, -1, -2, 2, 1, -1, 1, -1; 0, 2, 1, -1, 1, -1, 3, 7; 0, 0, 0, 0, 0, -6, 0, 0; 0, 0, 0, 2, 0, 3, 0, 5]
private def orbitQ1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 1, -1, 5, 1, 1, 5; -1, 1, -1, 1, -5, 1, 1, 5; 1, -1, -1, 1, -5, 1, 1, 5; 1, 1, 1, -1, 5, 1, 1, 5;
     0, 0, 0, 2, -4, 0, 2, 4; 0, 0, 0, -2, 2, 0, 2, -2; 0, 0, 0, 2, -2, 0, 2, -2; 0, 0, 0, -2, 4, 0, 2, 4]
private def orbitQ2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 1, -1, 0, 0, 0, 2, -2; -1, 1, 2, -1, -1, 1, -1, 1; 2, 1, -1, 0, 0, 0, -2, 2; -1, 1, 2, -1, 1, -1, 1, -1;
     -1, 1, 0, 1, 0, 1, 0, 3; -1, 1, 0, 1, 0, -1, 0, -3; -1, 0, -1, -1, 0, -1, 0, 3; 2, 0, 2, 2, 0, 0, 0, 0]
private def orbitQ3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -1, 0, -1, -1, -1, -1; 1, 0, 0, -1, -1, -1, 1, 1; 1, 0, 1, 0, 0, 0, -1, -1; 1, 0, 0, 1, 0, 0, 1, 1;
     1, 1, 0, 0, 1, 0, 0, -2; 1, -1, 0, 0, 1, 0, 0, 2; 1, -1, 0, 0, 0, 1, 0, -2; 1, 1, 0, 0, 0, 1, 0, 2]
private def orbitQ4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, -1, 0, 1, 1, -1, 3; 1, 0, -1, 0, -1, 1, 1, -1; -1, 0, 1, 0, -1, 1, 1, -1; 1, 0, 1, 0, 1, 1, -1, 3;
     0, -1, 0, 1, 1, 1, 1, -3; 0, 0, 0, -2, 0, -2, 0, 2; 0, 1, 0, -1, 1, 1, 1, -3; 0, 0, 0, 2, 0, -2, 0, 2]
private def orbitQ5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, 0, 1, 1, 5, 0, 0, 0; 0, -1, 0, 0, 0, 1, 1, 5; 1, 0, 1, 1, 5, 0, 0, 0; 0, 1, 0, 0, 0, 1, 1, 5;
     0, 0, 0, 2, 2, 0, 0, 2; 0, 0, 0, 0, -2, 0, 2, 0; 0, 0, 0, 2, 0, 0, 0, -2; 0, 0, 0, 0, 2, 0, 2, 2]
private def orbitQ6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 1, 0, 0, 0, 1, -1; 1, 0, 0, 1, -1, 1, -1, 1; 0, 1, 1, 0, -1, 1, -1, 1; -1, -1, 0, 1, 1, -1, 0, 0;
     1, 0, 1, 0, 1, -1, 0, 0; 0, 1, 0, 1, 0, 0, 1, -1; 0, 0, 0, 0, 0, 0, 0, 3; 0, 0, 0, 0, 0, -3, 0, -3]
private def orbitQ7 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 1, 5, 1, 1, -1, -1; 1, 0, 1, 2, 4, -1, 0, 0; 0, 1, 1, 1, -1, -1, 1, 1; -1, -1, 1, 4, 5, 1, 0, -1;
     -1, -1, 1, 6, 3, -1, 0, 1; 1, 0, 1, 0, 0, 1, 0, 0; 1, 0, 0, 3, 0, 0, 1, 0; 0, 1, 0, 0, 3, 0, 0, 1]
private def orbitQ8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 1, 1, -1, 1, 0, 0; 1, 0, -1, 0, 0, 0, -1, 1; 0, 1, 0, 1, 0, -1, 0, 1; -1, -1, -1, -1, 0, -1, 0, -2;
     -1, -1, 1, 1, 1, -1, 0, 0; 1, 0, -1, 0, 0, 0, 1, -1; 1, 0, 1, 0, 0, -2, 0, -1; 0, 1, 0, 1, 0, 1, 0, -1]
private def orbitQ9 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, -1, -1, -1, -1, -1, -1; 1, -1, 1, 1, 1, -1, -1, -1; 1, -1, -1, 0, 0, 1, 0, 0; 1, 1, 1, 0, 0, 1, 0, 0;
     1, -1, 0, -1, 0, 0, 1, 0; 1, 1, 0, 1, 0, 0, 1, 0; 1, -1, 0, 0, -1, 0, 0, 1; 1, 1, 0, 0, 1, 0, 0, 1]
private def orbitQ10 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, -1, 0, -1, 0, -1, 0; 0, 1, 0, -1, 0, -1, 0, -1; 1, 0, 1, 0, 0, 0, 0, 0; 0, 1, 0, 1, 0, 0, 0, 0;
     1, 0, 0, 0, 1, 0, 0, 0; 0, 1, 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0, 1]

private def orbitQi0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-88, -66, 88, 88, 0, -22, 0, 0; 22, -66, -22, -22, 0, 88, 0, 0; -55, 0, -55, 0, -55, 0, 0, 0; -15, -30, -45, 0, 45, 0, 30, 60;
     -55, 0, 0, -55, 55, 55, -55, 0; 0, 0, 0, 0, 0, 0, -55, 0; 3, 6, -24, 33, 57, 33, -39, -78; 6, 12, 18, 0, -18, 0, 21, 42]
private def orbitQi1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3, -3, 3, 3, 0, 0, 0, 0; -3, 3, -3, 3, 0, 0, 0, 0; 3, -3, -3, 3, 12, 9, -9, -12; 0, 0, 0, 0, -3, -6, 6, 3;
     0, 0, 0, 0, -3, -3, 3, 3; 3, 3, 3, 3, -6, 3, 3, -6; 0, 0, 0, 0, 1, 2, 2, 1; 0, 0, 0, 0, 1, -1, -1, 1]
private def orbitQi2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![6, 0, 6, 0, -6, -6, 0, 6; 9, 6, 9, 6, 9, 9, 0, -3; -3, 6, -3, 6, -3, -3, 0, 9; -3, -6, -3, -6, 9, 9, 0, 9;
     -12, -24, 12, 24, 12, -12, -24, -12; 0, 0, 0, 0, 12, -12, -24, -12; 12, 0, -12, 0, 4, -4, 8, 4; 0, 0, 0, 0, 4, -4, 8, 4]
private def orbitQi3 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; 0, 0, 0, 0, 2, -2, -2, 2; -3, 1, 5, 1, -1, -1, -1, -1; 1, -3, 1, 5, -1, -1, -1, -1;
     -1, -1, -1, -1, 3, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, 3; -2, 2, -2, 2, 1, -1, 1, -1; 0, 0, 0, 0, -1, 1, -1, 1]
private def orbitQi4 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, 2, -2, 2, 0, 0, 0, 0; 0, 0, 0, 0, -4, -2, 4, 2; -2, -2, 2, 2, 0, 0, 0, 0; 0, 0, 0, 0, 0, -2, 0, 2;
     1, -1, -1, 1, 2, 1, 2, 1; 1, 1, 1, 1, 0, -1, 0, -1; 1, 3, 3, 1, 2, 3, 2, 3; 1, 1, 1, 1, 0, 1, 0, 1]
private def orbitQi5 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-3, 0, 3, 0, 0, 0, 0, 0; 0, -3, 0, 3, 0, 0, 0, 0; 3, 0, 3, 0, 3, 9, -6, -9; 0, 0, 0, 0, 2, 1, 1, -1;
     0, 0, 0, 0, -1, -2, 1, 2; 0, 3, 0, 3, -9, -6, 9, 3; 0, 0, 0, 0, -1, 1, 1, 2; 0, 0, 0, 0, 2, 1, -2, -1]
private def orbitQi6 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, -1, -1, 1, 0, 0, 0; -1, -1, 1, 0, 0, 1, 0, 0; 1, 0, 1, 0, 1, 0, 0, 0; 0, 1, 0, 1, 0, 1, 0, 0;
     -1, -1, 0, 1, 1, 0, -1, -1; 0, 0, 0, 0, 0, 0, -1, -1; 1, 0, -1, -1, 0, 1, 1, 0; 0, 0, 0, 0, 0, 0, 1, 0]
private def orbitQi7 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 6, -6, -6, 0, 6, 6, 0; 6, 0, 6, 0, -6, -6, 0, 6; 0, 3, 9, 3, 0, 9, -9, -6; 2, -1, -1, -1, 2, -1, 3, 0;
     -1, 2, -1, 2, -1, -1, 0, 3; 0, -9, -3, 3, 0, 9, 3, 6; -6, -3, 9, 9, -6, -3, 9, 0; -3, -6, -3, -6, 9, 9, 0, 9]
private def orbitQi8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 3, -3, -3, 0, 3, 3, 0; -3, -3, 3, 0, -3, -3, 0, 3; 0, -3, -3, -3, 0, -3, 3, 0; 3, 3, 3, 0, 3, 3, 0, 3;
     -6, 0, -4, -2, 6, 0, -2, 2; 0, 0, -4, -2, 0, 0, -2, 2; 0, -6, 2, -2, 0, 6, -2, -4; 0, 0, 2, -2, 0, 0, -2, -4]
private def orbitQi9 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; 1, -1, -1, 1, -1, 1, -1, 1; -1, 1, -3, 3, 1, -1, 1, -1; -1, 1, 1, -1, -3, 3, 1, -1;
     -1, 1, 1, -1, 1, -1, -3, 3; -1, -1, 3, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, 3]
private def orbitQi10 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 1, 0, 1, 0, 1, 0; 0, 1, 0, 1, 0, 1, 0, 1; -1, 0, 3, 0, -1, 0, -1, 0; 0, -1, 0, 3, 0, -1, 0, -1;
     -1, 0, -1, 0, 3, 0, -1, 0; 0, -1, 0, -1, 0, 3, 0, -1; -1, 0, -1, 0, -1, 0, 3, 0; 0, -1, 0, -1, 0, -1, 0, 3]

/-- Exact factored degree-8 new-eigenvalue characteristic polynomial of each of the `11` orbits. -/
public noncomputable def orbitCharpoly (c : Fin 11) : ℤ[X] :=
  ![(X + C 1) ^ 2 * (X - C 2) * (X + C 2) * (X ^ 2 + X - C 3) * (X ^ 2 - C 3 * X + C 1),
    (X + C 1) * (X - C 1) * (X ^ 3 + X ^ 2 - C 5 * X + C 1) * (X ^ 3 - X ^ 2 - C 5 * X + C 3),
    X * (X - C 2) ^ 2 * (X + C 2) * (X ^ 2 - C 2) * (X ^ 2 + C 2 * X - C 2),
    (X - C 3) * (X - C 1) * (X + C 1) ^ 4 * (X ^ 2 - C 5),
    (X - C 1) ^ 2 * (X + C 1) ^ 2 * (X ^ 2 - C 3) * (X ^ 2 - C 7),
    (X + C 1) ^ 2 * (X ^ 3 - X ^ 2 - C 5 * X + C 3) ^ 2,
    (X + C 1) ^ 2 * (X - C 2) ^ 2 * (X ^ 2 + X - C 3) ^ 2,
    X ^ 2 * (X - C 2) ^ 3 * (X + C 2) ^ 3,
    X ^ 2 * (X - C 2) ^ 2 * (X ^ 2 + C 2 * X - C 2) ^ 2,
    (X - C 3) * (X + C 3) * (X - C 1) ^ 3 * (X + C 1) ^ 3,
    (X - C 3) ^ 2 * (X + C 1) ^ 6] c

private lemma orbitRep_charpoly_eq (c : Fin 11) :
    (lift3NewMat (orbitRep c)).charpoly = orbitCharpoly c := by
  match c with
  | ⟨0, _⟩ =>
    have hir : orbitQ0 * orbitQi0 = (330 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi0 * orbitQ0 = (330 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 0) * orbitQ0 = orbitQ0 * orbitT0 := by decide +kernel
    rw [show (⟨0, by omega⟩ : Fin 11) = 0 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 330 (by decide) hir hil hc, orbitT0, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨1, _⟩ =>
    have hir : orbitQ1 * orbitQi1 = (12 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi1 * orbitQ1 = (12 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 1) * orbitQ1 = orbitQ1 * orbitT1 := by decide +kernel
    rw [show (⟨1, by omega⟩ : Fin 11) = 1 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 12 (by decide) hir hil hc, orbitT1, charpoly_block1133]
    apply sub_eq_zero.mp; simp [orbitCharpoly]
  | ⟨2, _⟩ =>
    have hir : orbitQ2 * orbitQi2 = (48 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi2 * orbitQ2 = (48 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 2) * orbitQ2 = orbitQ2 * orbitT2 := by decide +kernel
    rw [show (⟨2, by omega⟩ : Fin 11) = 2 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 48 (by decide) hir hil hc, orbitT2, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨3, _⟩ =>
    have hir : orbitQ3 * orbitQi3 = (8 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi3 * orbitQ3 = (8 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 3) * orbitQ3 = orbitQ3 * orbitT3 := by decide +kernel
    rw [show (⟨3, by omega⟩ : Fin 11) = 3 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 8 (by decide) hir hil hc, orbitT3, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨4, _⟩ =>
    have hir : orbitQ4 * orbitQi4 = (8 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi4 * orbitQ4 = (8 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 4) * orbitQ4 = orbitQ4 * orbitT4 := by decide +kernel
    rw [show (⟨4, by omega⟩ : Fin 11) = 4 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 8 (by decide) hir hil hc, orbitT4, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨5, _⟩ =>
    have hir : orbitQ5 * orbitQi5 = (6 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi5 * orbitQ5 = (6 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 5) * orbitQ5 = orbitQ5 * orbitT5 := by decide +kernel
    rw [show (⟨5, by omega⟩ : Fin 11) = 5 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 6 (by decide) hir hil hc, orbitT5, charpoly_block1133]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨6, _⟩ =>
    have hir : orbitQ6 * orbitQi6 = (3 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi6 * orbitQ6 = (3 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 6) * orbitQ6 = orbitQ6 * orbitT6 := by decide +kernel
    rw [show (⟨6, by omega⟩ : Fin 11) = 6 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 3 (by decide) hir hil hc, orbitT6, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨7, _⟩ =>
    have hir : orbitQ7 * orbitQi7 = (24 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi7 * orbitQ7 = (24 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 7) * orbitQ7 = orbitQ7 * orbitT7 := by decide +kernel
    rw [show (⟨7, by omega⟩ : Fin 11) = 7 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 24 (by decide) hir hil hc, orbitT7, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨8, _⟩ =>
    have hir : orbitQ8 * orbitQi8 = (12 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi8 * orbitQ8 = (12 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 8) * orbitQ8 = orbitQ8 * orbitT8 := by decide +kernel
    rw [show (⟨8, by omega⟩ : Fin 11) = 8 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 12 (by decide) hir hil hc, orbitT8, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨9, _⟩ =>
    have hir : orbitQ9 * orbitQi9 = (8 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi9 * orbitQ9 = (8 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 9) * orbitQ9 = orbitQ9 * orbitT9 := by decide +kernel
    rw [show (⟨9, by omega⟩ : Fin 11) = 9 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 8 (by decide) hir hil hc, orbitT9, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring
  | ⟨10, _⟩ =>
    have hir : orbitQ10 * orbitQi10 = (4 : ℤ) • 1 := by decide +kernel
    have hil : orbitQi10 * orbitQ10 = (4 : ℤ) • 1 := by decide +kernel
    have hc : lift3NewMat (orbitRep 10) * orbitQ10 = orbitQ10 * orbitT10 := by decide +kernel
    rw [show (⟨10, by omega⟩ : Fin 11) = 10 from rfl,
      charpoly_eq_of_int_conj _ _ _ _ 4 (by decide) hir hil hc, orbitT10, charpoly_block111122]
    apply sub_eq_zero.mp; simp [orbitCharpoly]; ring

/-- Exact new-eigenvalue characteristic polynomial of EVERY `t : Fin 216`. -/
public theorem lift3NewMat_charpoly_eq (t : Fin 216) :
    (lift3NewMat t).charpoly = orbitCharpoly (liftCover t).1 := by
  have hcov := liftCover_exact t
  dsimp only at hcov
  conv_lhs => rw [← hcov]
  rw [lift3NewMat_charpoly_applyLiftAction, orbitRep_charpoly_eq]

private lemma orbit_ramanujan_spec (c : Fin 11)
    (hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8) :
    ∀ x : ℝ, 2 * Real.sqrt 2 ≤ |x| →
      ((orbitCharpoly c).map (Int.castRingHom ℝ)).eval x ≠ 0 := by
  intro x hx
  have h8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
  have hx2 : 8 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, Real.sqrt_nonneg 2]
  have hne0 : x ≠ 0 := by intro h; rw [h] at hx2; norm_num at hx2
  have hne_p1 : x + 1 ≠ 0 := by intro h; nlinarith
  have hne_m1 : x - 1 ≠ 0 := by intro h; nlinarith
  have hne_p2 : x + 2 ≠ 0 := by intro h; nlinarith
  have hne_m2 : x - 2 ≠ 0 := by intro h; nlinarith
  have hq1 : x ^ 2 + x - 3 ≠ 0 := by
    intro h; have : x ^ 4 - 7 * x ^ 2 + 9 = 0 := by nlinarith
    nlinarith
  have hq2 : x ^ 2 - 3 * x + 1 ≠ 0 := by
    intro h; have : x ^ 4 - 7 * x ^ 2 + 1 = 0 := by nlinarith
    nlinarith
  have hq3 : x ^ 2 - 2 ≠ 0 := by nlinarith
  have hq4 : x ^ 2 + 2 * x - 2 ≠ 0 := by
    intro h; have : x ^ 4 - 8 * x ^ 2 + 4 = 0 := by nlinarith
    nlinarith
  have hq5 : x ^ 2 - 3 ≠ 0 := by nlinarith
  have hq6 : x ^ 2 - 7 ≠ 0 := by nlinarith
  have hcub : x ^ 3 - x ^ 2 - 5 * x + 3 ≠ 0 := by
    intro h
    have hlin : x * (x ^ 2 - 5) = x ^ 2 - 3 := by nlinarith
    have hsq : x ^ 2 * (x ^ 2 - 5) ^ 2 = (x ^ 2 - 3) ^ 2 := by nlinarith [hlin]
    have hid : x ^ 2 * (x ^ 2 - 5) ^ 2 - (x ^ 2 - 3) ^ 2 =
        (x ^ 2 - 8) * ((x ^ 2 - 3 / 2) ^ 2 + 19 / 4) + 47 := by ring
    nlinarith [sq_nonneg (x ^ 2 - 3 / 2)]
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [orbitCharpoly, hne0, hne_p1, hne_m1, hne_p2, hne_m2, hq1, hq2, hq3, hq4, hq5, hq6, hcub]

private lemma orbit1_non_ramanujan :
    ((orbitCharpoly 1).map (Int.castRingHom ℝ)).eval 3 ≠ 0
    ∧ ((orbitCharpoly 1).map (Int.castRingHom ℝ)).eval (-3) ≠ 0
    ∧ ∃ r : ℝ, 2 * Real.sqrt 2 < |r| ∧ |r| < 3 ∧
        ((orbitCharpoly 1).map (Int.castRingHom ℝ)).eval r = 0 := by
  refine ⟨by simp [orbitCharpoly]; norm_num, by simp [orbitCharpoly]; norm_num, ?_⟩
  let q : ℝ[X] := X ^ 3 + X ^ 2 - C 5 * X + C 1
  have hcont : Continuous (fun x : ℝ => q.eval x) := Polynomial.continuous q
  have hlo : q.eval (-3) < 0 := by simp [q]; norm_num
  have hhi : 0 < q.eval (-(2 * Real.sqrt 2)) := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
    have hev : q.eval (-(2 * Real.sqrt 2)) = 9 - 6 * Real.sqrt 2 := by
      simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; nlinarith [hs2]
    rw [hev]; linarith
  have hlt : (-3 : ℝ) < -(2 * Real.sqrt 2) := by
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  obtain ⟨r, hr, hqr⟩ := intermediate_value_Icc hlt.le hcont.continuousOn ⟨hlo.le, hhi.le⟩
  have hr_gt : -3 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have hr_lt : r < -(2 * Real.sqrt 2) := lt_of_le_of_ne hr.2 (by rintro rfl; linarith)
  have hpos : 0 < 2 * Real.sqrt 2 := by positivity
  have hr_neg : r < 0 := by linarith
  refine ⟨r, by rw [abs_of_neg hr_neg]; linarith, by rw [abs_of_neg hr_neg]; linarith, ?_⟩
  have hq_ev : r ^ 3 + r ^ 2 - 5 * r + 1 = 0 := by simpa [q] using hqr
  simp [orbitCharpoly]; left; right; exact hq_ev

open Classical in
/-- **Theorem 10(ii) Complete Kernel-Checked `216`-Lift `3`-Lift Census & Expected Polynomial of `K_4`.** -/
public theorem k4_216_3lifts_exact_census :
    ((Finset.univ.filter fun t : Fin 216 =>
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
  have hdisc_c : ∀ c : Fin 11,
      (((orbitCharpoly c).map (Int.castRingHom ℝ)).eval 3 = 0) ↔ (c = 3 ∨ c = 9 ∨ c = 10) := by
    intro c; fin_cases c <;> simp [orbitCharpoly] <;> norm_num
  have hbip_c : ∀ c : Fin 11,
      ¬ (((orbitCharpoly c).map (Int.castRingHom ℝ)).eval 3 ≠ 0 ∧
         ((orbitCharpoly c).map (Int.castRingHom ℝ)).eval (-3) = 0) := by
    intro c; fin_cases c <;> simp [orbitCharpoly] <;> norm_num
  have hram_c : ∀ c : Fin 11,
      (∀ x : ℝ, 2 * Real.sqrt 2 ≤ |x| →
        ((orbitCharpoly c).map (Int.castRingHom ℝ)).eval x ≠ 0) ↔
        (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8) := by
    intro c; constructor
    · intro hall; by_contra hnot
      have hbad : c = 1 ∨ c = 3 ∨ c = 9 ∨ c = 10 := by fin_cases c <;> simp_all
      have h3 : 2 * Real.sqrt 2 ≤ |(3 : ℝ)| := by
        have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        rw [abs_of_pos (by norm_num)]; nlinarith [Real.sqrt_nonneg 2]
      rcases hbad with rfl | rfl | rfl | rfl
      · obtain ⟨_, _, r, hr1, _, hrr⟩ := orbit1_non_ramanujan; exact hall r hr1.le hrr
      · exact hall 3 h3 (by simp [orbitCharpoly])
      · exact hall 3 h3 (by simp [orbitCharpoly])
      · exact hall 3 h3 (by simp [orbitCharpoly])
    · exact orbit_ramanujan_spec c
  have htt_c : ∀ c : Fin 11,
      orbitCharpoly c = X ^ 2 * (X - C 2) ^ 3 * (X + C 2) ^ 3 ↔ c = 7 := by
    intro c; constructor
    · intro h; fin_cases c
      all_goals
        first
        | rfl
        | (exfalso; have h1 := congrArg (Polynomial.eval 1) h; simp [orbitCharpoly] at h1)
    · rintro rfl; rfl
  have hnonram_c : ∀ c : Fin 11,
      (((orbitCharpoly c).map (Int.castRingHom ℝ)).eval 3 ≠ 0 ∧
       ∃ r : ℝ, 2 * Real.sqrt 2 < |r| ∧ |r| < 3 ∧
         ((orbitCharpoly c).map (Int.castRingHom ℝ)).eval r = 0) ↔ c = 1 := by
    intro c; constructor
    · rintro ⟨hne3, r, hr1, _, hrr⟩; by_contra hne1
      have hcases : (c = 3 ∨ c = 9 ∨ c = 10) ∨
          (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8) := by
        fin_cases c <;> simp_all
      rcases hcases with hd | hr
      · exact hne3 ((hdisc_c c).mpr hd)
      · exact orbit_ramanujan_spec c hr r hr1.le hrr
    · rintro rfl; exact ⟨orbit1_non_ramanujan.1, orbit1_non_ramanujan.2.2⟩
  have hcnt_disc : (Finset.univ.filter fun t : Fin 216 =>
      (liftCover t).1 = 3 ∨ (liftCover t).1 = 9 ∨ (liftCover t).1 = 10).card = 22 := by
    decide +kernel
  have hcnt_ram : (Finset.univ.filter fun t : Fin 216 =>
      (liftCover t).1 = 0 ∨ (liftCover t).1 = 2 ∨ (liftCover t).1 = 4 ∨
      (liftCover t).1 = 5 ∨ (liftCover t).1 = 6 ∨ (liftCover t).1 = 7 ∨
      (liftCover t).1 = 8).card = 158 := by
    decide +kernel
  have hcnt_tt : (Finset.univ.filter fun t : Fin 216 => (liftCover t).1 = 7).card = 6 := by
    decide +kernel
  have hcnt_nr : (Finset.univ.filter fun t : Fin 216 => (liftCover t).1 = 1).card = 36 := by
    decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcnt_disc]; apply congrArg Finset.card; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift3NewMat_charpoly_eq, hdisc_c]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _; rw [lift3NewMat_charpoly_eq]; exact hbip_c (liftCover t).1
  · rw [← hcnt_ram]; apply congrArg Finset.card; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift3NewMat_charpoly_eq, hram_c]
  · rw [← hcnt_tt]; apply congrArg Finset.card; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift3NewMat_charpoly_eq, htt_c]
  · rw [← hcnt_nr]; apply congrArg Finset.card; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift3NewMat_charpoly_eq, hnonram_c]
  · have hfib : (∑ t : Fin 216, (lift3NewMat t).charpoly) =
        ∑ c : Fin 11, (Finset.univ.filter fun t : Fin 216 => (liftCover t).1 = c).card • orbitCharpoly c := by
      calc
        ∑ t : Fin 216, (lift3NewMat t).charpoly
            = ∑ t : Fin 216, orbitCharpoly (liftCover t).1 :=
              Finset.sum_congr rfl fun t _ => lift3NewMat_charpoly_eq t
        _ = ∑ c : Fin 11, ∑ t ∈ Finset.univ.filter (fun t : Fin 216 => (liftCover t).1 = c),
              orbitCharpoly (liftCover t).1 :=
              (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ c : Fin 11, (Finset.univ.filter fun t : Fin 216 => (liftCover t).1 = c).card • orbitCharpoly c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2], Finset.sum_const]
    have hcard : ∀ c : Fin 11,
        (Finset.univ.filter fun t : Fin 216 => (liftCover t).1 = c).card =
          (![72, 36, 36, 18, 18, 12, 8, 6, 6, 3, 1] : Fin 11 → ℕ) c := by
      decide +kernel
    rw [hfib, Finset.sum_congr rfl fun c _ => by rw [hcard c]]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul,
      orbitCharpoly, map_ofNat, map_one]; ring
  · dsimp only
    let Q : ℝ[X] := X ^ 4 - C 12 * X ^ 3 + C 42 * X ^ 2 - C 40 * X + C 6
    have hcont : Continuous (fun y : ℝ => Q.eval y) := Polynomial.continuous Q
    have h0 : 0 < Q.eval 0 := by simp [Q]
    have h1 : Q.eval (1 / 2) < 0 := by simp [Q]; norm_num
    have h2 : 0 < Q.eval 2 := by simp [Q]; norm_num
    have h5 : Q.eval 5 < 0 := by simp [Q]; norm_num
    have h7 : 0 < Q.eval 7 := by simp [Q]; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨y, hy, hq⟩ := intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨h1.le, h0.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hy.2 (by rintro rfl; linarith)⟩, hq⟩
    · obtain ⟨y, hy, hq⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨h1.le, h2.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hy.2 (by rintro rfl; linarith)⟩, hq⟩
    · obtain ⟨y, hy, hq⟩ := intermediate_value_Icc' (by norm_num) hcont.continuousOn ⟨h5.le, h2.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hy.2 (by rintro rfl; linarith)⟩, hq⟩
    · obtain ⟨y, hy, hq⟩ := intermediate_value_Icc (by norm_num) hcont.continuousOn ⟨h5.le, h7.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hy.2 (by rintro rfl; linarith)⟩, hq⟩

end

end MorpheusSGI21.API
