-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import MorpheusSGI21.API.RegularEnsemble
public import MorpheusSGI21.API.CavitySchur

/-!
# Exact Cavity Loop Equation & Discrete McKay Switching Integration-by-Parts (`M-R3`)

First-principles Mathlib4 `v4.36.0` derivation (`MorpheusSGI21.API.SwitchingIBP`) fusing
`RegularEnsemble` (`M-R1`) and `CavitySchur` (`M-R2`) directly on `(𝒢_{n,d}, ℙ_{n,d})`:

1. **Exact Averaged Cavity Green's Function `Q_G(z)` & Universal Entry Bound:**
   - `cavityAvg G z = (n * d)⁻¹ ∑_{i ~ j} R^{(i)}_{j j}(G, z)` where `R(G, z) = (A(G)/√(d-1) - zI)⁻¹`.
   - `cavityAvg_norm_le`: `‖Q_G(z)‖ ≤ |z.im|⁻¹` unconditionally for every `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 1`).
2. **Exact Vertex-Level & Full-Stieltjes Cavity Transfer Equations:**
   - `vertex_cavity_equation`: `R_{i i} * (-z - (d / (d - 1)) * Q_G - ϒ_i) = 1` for every `i`.
   - `stieltjes_cavity_transfer_eq`: exact exact relation
     `(-z - (d/(d-1)) m_sc) * (m_G - m_d) = (d/(d-1)) * (Q_G - m_sc) * m_G + E_vert(G, z)`
     with unconditional nonvanishing denominator bound `z.im ≤ ‖-z - (d/(d-1)) m_sc‖` whenever
     `0 < z.im` and `0 ≤ m_sc.im`.
3. **Exact Directed-Edge Cavity Equation & Global Quadratic Loop Equation:**
   - `directed_edge_cavity_equation`: for EVERY directed edge `i ~_G j`,
     `R^{(i)}_{j j} * (-z - Q_G - ϒ^{(i)}_j) = 1`.
   - `exact_cavity_quadratic_defect_identity`: averaging over all `n * d` directed edges yields
     **UNCONDITIONALLY FOR EVERY `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 2`)**:
     `Q_G(z)^2 + z * Q_G(z) + 1 = E_cav(G, z)`,
     where `E_cav(G, z) = -(n * d)⁻¹ ∑_{i ~ j} R^{(i)}_{j j} * ϒ^{(i)}_j`.
4. **Exact Discrete McKay Switching Integration-by-Parts (`mckay_switching_ibp_exact`) & `L^{2p}` Expansion:**
   - Discrete switching derivative `switchDeriv q F G = F (mckaySwitch G q) - F G` and exact
     discrete Leibniz product rule `switchDeriv_mul`.
   - Exact finite-`n` Stein/Glauber switching-IBP identity on `(𝒢_{n,d}, ℙ_{n,d})` decomposing
     `𝔼_{n,d}[A_{u₁ v₁} F(G)]` into the partner non-edge term, switching-derivative term, and
     exact `O(d/n)` simple-graph boundary defect `b_G(u₁, v₁) / (n * d)`.
   - Exact `2p`-th moment switching-IBP decomposition `high_moment_switching_ibp_decomp` for any
     directed-edge averaged loop error (in particular `E_cav(G, z)`).
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix

section CavitySelfConsistency

/-- Resolvent `R(G, z) = (H(G) - zI)⁻¹` of the scaled adjacency `H(G) = (√(d-1))⁻¹ A(G)`. -/
public noncomputable def regResolvent {n d : ℕ} (G : RegularGraph n d) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  hermitianResolvent (scaledAdj_isHermitian d G.1) z

/-- Normalized Stieltjes transform `m_G(z) = n⁻¹ tr(R(G, z))`. -/
public noncomputable def regStieltjes {n d : ℕ} (G : RegularGraph n d) (z : ℂ) : ℂ :=
  normalizedStieltjes (scaledAdj_isHermitian d G.1) z

/-- Subset-deleted resolvent `R^{(T)}(G, z)` on `{x : Fin n // x ∉ T}`. -/
public noncomputable def regDelResolvent {n d : ℕ} (G : RegularGraph n d)
    (T : Finset (Fin n)) (z : ℂ) :
    Matrix {x : Fin n // x ∉ T} {x : Fin n // x ∉ T} ℂ :=
  hermitianResolvent (deletedMatrix_isHermitian (scaledAdj_isHermitian d G.1) T) z

/-- Cavity diagonal entry `R^{(i)}_{j j}(G, z)` for `j ≠ i` (and `0` if `j = i`). -/
public noncomputable def cavityDiag {n d : ℕ} (G : RegularGraph n d) (z : ℂ)
    (i j : Fin n) : ℂ :=
  open Classical in
  if h : j ∉ ({i} : Finset (Fin n)) then
    regDelResolvent G {i} z ⟨j, h⟩ ⟨j, h⟩
  else
    0

/-- Exact averaged cavity Green's function `Q_G(z) = (n * d)⁻¹ ∑_{i ~ j} R^{(i)}_{j j}(G, z)`. -/
public noncomputable def cavityAvg {n d : ℕ} (G : RegularGraph n d) (z : ℂ) : ℂ :=
  open Classical in
  (((n * d : ℕ) : ℂ))⁻¹ *
    ∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0

private lemma card_nbr_eq {n d : ℕ} (G : RegularGraph n d) (i : Fin n) :
    open Classical in
    (Finset.univ.filter (fun j : Fin n => G.1.Adj i j)).card = d := by
  classical
  have hset : (G.1.neighborSet i).toFinset = Finset.univ.filter (fun j : Fin n => G.1.Adj i j) := by
    ext j; simp [SimpleGraph.mem_neighborSet]
  rw [← hset, ← Set.ncard_eq_toFinset_card']
  exact G.2 i

/-- **Unconditional Norm Bound on `Q_G(z)`:** For EVERY `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 1`) and
    EVERY `z` with `z.im ≠ 0`, `‖Q_G(z)‖ ≤ |z.im|⁻¹`. -/
public theorem cavityAvg_norm_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : RegularGraph n d) {z : ℂ} (hz : z.im ≠ 0) :
    ‖cavityAvg G z‖ ≤ |z.im|⁻¹ := by
  classical
  have hnd_pos : (0 : ℝ) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hn hd
  rw [cavityAvg, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ i j : Fin n,
      ‖if G.1.Adj i j then cavityDiag G z i j else 0‖ ≤
        if G.1.Adj i j then |z.im|⁻¹ else 0 := by
    intro i j
    by_cases hadj : G.1.Adj i j
    · simp only [hadj, ↓reduceIte, cavityDiag]
      have hj : j ∉ ({i} : Finset (Fin n)) := by
        simpa using (G.1.ne_of_adj hadj).symm
      simp only [hj]
      exact hermitianResolvent_entry_norm_le
        (deletedMatrix_isHermitian (scaledAdj_isHermitian d G.1) {i}) hz ⟨j, hj⟩ ⟨j, hj⟩
    · simp [hadj]
  have hsum_le :
      ‖∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0‖ ≤
        ((n * d : ℕ) : ℝ) * |z.im|⁻¹ := by
    calc
      ‖∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0‖
          ≤ ∑ i : Fin n, ‖∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖if G.1.Adj i j then cavityDiag G z i j else 0‖ :=
            Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (if G.1.Adj i j then |z.im|⁻¹ else 0) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = ∑ i : Fin n, (d : ℝ) * |z.im|⁻¹ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_nbr_eq G i]
      _ = ((n * d : ℕ) : ℝ) * |z.im|⁻¹ := by
            simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  calc
    ((n * d : ℕ) : ℝ)⁻¹ *
        ‖∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0‖
        ≤ ((n * d : ℕ) : ℝ)⁻¹ * (((n * d : ℕ) : ℝ) * |z.im|⁻¹) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnd_pos.le)
    _ = |z.im|⁻¹ := by
          rw [← mul_assoc, inv_mul_cancel₀ hnd_pos.ne', one_mul]

/-- Exact vertex-level local cavity defect `ϒ_i(G; z)`. -/
public noncomputable def vertexCavityDefect {n d : ℕ} (G : RegularGraph n d) (z : ℂ)
    (i : Fin n) : ℂ :=
  open Classical in
  (((d : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
    ((∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j - cavityAvg G z else 0)
      + ∑ k : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
          ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
            if G.1.Adj i k.1 ∧ G.1.Adj i j.1 ∧ k ≠ j then
              regDelResolvent G {i} z k j
            else 0)

/-- Exact averaged vertex-level cavity error `E_vert(G; z) = n⁻¹ ∑_i R_{i i} * ϒ_i(G; z)`. -/
public noncomputable def vertexLoopError {n d : ℕ} (G : RegularGraph n d) (z : ℂ) : ℂ :=
  ((n : ℂ))⁻¹ * ∑ i : Fin n, regResolvent G z i i * vertexCavityDefect G z i

private lemma inv_sqrt_sq_complex {d : ℕ} (hd : 2 ≤ d) :
    (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) =
      ((((d : ℝ) - 1 : ℝ) : ℂ))⁻¹ := by
  have hq : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hreal : (Real.sqrt ((d : ℝ) - 1))⁻¹ * (Real.sqrt ((d : ℝ) - 1))⁻¹ = ((d : ℝ) - 1)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt hq.le]
  exact_mod_cast hreal

/-- **Exact Vertex-Level Cavity Self-Consistency Equation:**
    For EVERY `G ∈ 𝒢_{n,d}` (`d ≥ 2`), EVERY vertex `i : Fin n`, and EVERY `z` with `z.im ≠ 0`:
    `R_{i i}(G, z) * (-z - (d / (d - 1)) * Q_G(z) - ϒ_i(G; z)) = 1`. -/
public theorem vertex_cavity_equation {n d : ℕ} (hd : 2 ≤ d) (G : RegularGraph n d)
    {z : ℂ} (hz : z.im ≠ 0) (i : Fin n) :
    regResolvent G z i i *
      (-z - ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * cavityAvg G z - vertexCavityDefect G z i) = 1 := by
  classical
  have hschur := (schur_complement_cavity_identity (scaledAdj_isHermitian d G.1) hz i).1
  have hHii : scaledAdj d G.1 i i = 0 := by
    simp [scaledAdj, adjMatrixComplex]
  have hw2 : (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) =
      ((((d : ℝ) - 1 : ℝ) : ℂ))⁻¹ := inv_sqrt_sq_complex hd
  set qC : ℂ := (((d : ℝ) - 1 : ℝ) : ℂ)
  -- Evaluate the double neighbor sum in Schur's identity.
  have hdouble :
      (∑ k : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
          ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
            scaledAdj d G.1 i k.1 * regDelResolvent G {i} z k j * scaledAdj d G.1 j.1 i)
        = qC⁻¹ *
            ((∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0)
              + ∑ k : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
                  ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
                    if G.1.Adj i k.1 ∧ G.1.Adj i j.1 ∧ k ≠ j then
                      regDelResolvent G {i} z k j
                    else 0) := by
    have hsplit_inner :
        ∀ k : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
          (∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
              scaledAdj d G.1 i k.1 * regDelResolvent G {i} z k j * scaledAdj d G.1 j.1 i)
            = qC⁻¹ *
                ((if G.1.Adj i k.1 then regDelResolvent G {i} z k k else 0)
                  + ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
                      if G.1.Adj i k.1 ∧ G.1.Adj i j.1 ∧ k ≠ j then
                        regDelResolvent G {i} z k j
                      else 0) := by
      intro k
      have hterm : ∀ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
          scaledAdj d G.1 i k.1 * regDelResolvent G {i} z k j * scaledAdj d G.1 j.1 i =
            qC⁻¹ * (if G.1.Adj i k.1 ∧ G.1.Adj i j.1 then regDelResolvent G {i} z k j else 0) := by
        intro j
        simp only [scaledAdj, Matrix.smul_apply, smul_eq_mul, adjMatrixComplex, Matrix.of_apply]
        by_cases hk : G.1.Adj i k.1
        · by_cases hj : G.1.Adj i j.1
          · simp only [hk, hj, hj.symm, and_self, ↓reduceIte, mul_one]
            calc
              (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) * regDelResolvent G {i} z k j *
                  (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ)
                  = ((((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                      (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ)) * regDelResolvent G {i} z k j := by ring
              _ = qC⁻¹ * regDelResolvent G {i} z k j := by rw [hw2]
          · have hj' : ¬ G.1.Adj j.1 i := fun h => hj h.symm
            simp [hk, hj, hj']
        · simp [hk]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hpart :
          ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
              (if G.1.Adj i k.1 ∧ G.1.Adj i j.1 then regDelResolvent G {i} z k j else 0)
            = (if G.1.Adj i k.1 then regDelResolvent G {i} z k k else 0)
              + ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
                  (if G.1.Adj i k.1 ∧ G.1.Adj i j.1 ∧ k ≠ j then
                    regDelResolvent G {i} z k j else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add, and_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hne]
      exact hpart
    simp_rw [hsplit_inner, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    -- Identify the subtype diagonal sum with the full `Fin n` neighbor sum.
    have hdiag_eq :
        ∑ k : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
            (if G.1.Adj i k.1 then regDelResolvent G {i} z k k else 0) =
          ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0 := by
      have hfull :
          ∑ j : Fin n, (if G.1.Adj i j then cavityDiag G z i j else 0) =
            ∑ j ∈ Finset.univ.erase i, (if G.1.Adj i j then cavityDiag G z i j else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp
      rw [hfull]
      by_cases hne_sub : Nonempty {x : Fin n // x ∉ ({i} : Finset (Fin n))}
      · obtain ⟨k0⟩ := hne_sub
        refine Finset.sum_nbij' (fun k => k.1)
          (fun x => if hx : x = i then k0 else ⟨x, by simpa using hx⟩) ?_ ?_ ?_ ?_ ?_
        · intro k _; exact Finset.mem_erase.mpr ⟨by simpa using k.2, Finset.mem_univ _⟩
        · intro x _; exact Finset.mem_univ _
        · intro k _
          have hne : k.1 ≠ i := by simpa using k.2
          split_ifs with hki
          · exact absurd hki hne
          · rfl
        · intro x hx
          have hne : x ≠ i := (Finset.mem_erase.mp hx).1
          split_ifs with hxi
          · exact absurd hxi hne
          · rfl
        · intro k _
          simp [cavityDiag, k.2]
      · have he1 : (Finset.univ : Finset {x : Fin n // x ∉ ({i} : Finset (Fin n))}) = ∅ := by
          ext x; exact False.elim (hne_sub ⟨x⟩)
        have he2 : Finset.univ.erase i = ∅ := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
            not_not]
          by_contra hne; exact hne_sub ⟨⟨x, by simpa using hne⟩⟩
        rw [he1, he2, Finset.sum_empty, Finset.sum_empty]
    exact hdiag_eq
  -- Rewrite the diagonal sum as `d * Q_G + ∑_{j ~ i} (cavityDiag - Q_G)`.
  have hdiag_shift :
      (∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0) =
        (d : ℂ) * cavityAvg G z +
          ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j - cavityAvg G z else 0 := by
    have hconst : (d : ℂ) * cavityAvg G z =
        ∑ j : Fin n, if G.1.Adj i j then cavityAvg G z else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_nbr_eq G i]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : G.1.Adj i j <;> simp [hadj]
  have hcomb :
      (-z - ((d : ℂ) / qC) * cavityAvg G z - vertexCavityDefect G z i) =
        scaledAdj d G.1 i i - z -
          ∑ k : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
            ∑ j : {x : Fin n // x ∉ ({i} : Finset (Fin n))},
              scaledAdj d G.1 i k.1 * regDelResolvent G {i} z k j * scaledAdj d G.1 j.1 i := by
    rw [hHii, hdouble, hdiag_shift, vertexCavityDefect]
    ring
  rw [hcomb]
  exact hschur

/-- **Exact Full-Stieltjes Transfer Identity & Nonvanishing Denominator Bound:**
    For EVERY `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 2`), EVERY `z` with `z.im > 0`, and ANY reference pair
    `(m_sc, m_d)` with `(-z - (d/(d-1)) * m_sc) * m_d = 1` and `0 ≤ m_sc.im`:
    (1) `(-z - (d/(d-1)) * m_sc) * (m_G(z) - m_d) = (d/(d-1)) * (Q_G(z) - m_sc) * m_G(z) + E_vert(G, z)`;
    (2) `z.im ≤ ‖-z - (d/(d-1)) * m_sc‖` (uniformly bounded away from `0` on `ℂ_+`). -/
public theorem stieltjes_cavity_transfer_eq {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (G : RegularGraph n d) {z : ℂ} (hz : 0 < z.im) (m_sc m_d : ℂ)
    (hmd : (-z - ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * m_sc) * m_d = 1)
    (hmsc_im : 0 ≤ m_sc.im) :
    (-z - ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * m_sc) * (regStieltjes G z - m_d) =
      ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * (cavityAvg G z - m_sc) * regStieltjes G z
        + vertexLoopError G z
      ∧ z.im ≤ ‖-z - ((d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)) * m_sc‖ := by
  set α : ℂ := (d : ℂ) / (((d : ℝ) - 1 : ℝ) : ℂ)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have havg : (-z - α * cavityAvg G z) * regStieltjes G z - vertexLoopError G z = 1 := by
    have hsum :
        ∑ i : Fin n,
          regResolvent G z i i * (-z - α * cavityAvg G z - vertexCavityDefect G z i) =
          (n : ℂ) := by
      have : ∀ i : Fin n,
          regResolvent G z i i * (-z - α * cavityAvg G z - vertexCavityDefect G z i) = 1 :=
        fun i => vertex_cavity_equation hd G hz.ne' i
      simp [this]
    have hsplit :
        ∑ i : Fin n,
          regResolvent G z i i * (-z - α * cavityAvg G z - vertexCavityDefect G z i) =
        (-z - α * cavityAvg G z) * (regResolvent G z).trace -
          ∑ i : Fin n, regResolvent G z i i * vertexCavityDefect G z i := by
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit] at hsum
    have hst : regStieltjes G z = ((n : ℂ))⁻¹ * (regResolvent G z).trace := by
      simp [regStieltjes, normalizedStieltjes, regResolvent]
    rw [hst, vertexLoopError]
    have hmul : ((n : ℂ))⁻¹ *
        ((-z - α * cavityAvg G z) * (regResolvent G z).trace -
          ∑ i : Fin n, regResolvent G z i i * vertexCavityDefect G z i) = 1 := by
      rw [hsum, inv_mul_cancel₀ hn_ne]
    linear_combination hmul
  constructor
  · linear_combination havg - hmd
  · have hα_real : α = ((((d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) := by
      simp [α]
    have hα_nn : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hq : 0 < (d : ℝ) - 1 := by linarith
      exact div_nonneg (by positivity) hq.le
    have him : (-z - α * m_sc).im = -z.im - ((d : ℝ) / ((d : ℝ) - 1)) * m_sc.im := by
      rw [hα_real, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    have habs : z.im ≤ |(-z - α * m_sc).im| := by
      rw [him]
      have hneg : -z.im - ((d : ℝ) / ((d : ℝ) - 1)) * m_sc.im ≤ -z.im := by nlinarith
      have hle0 : -z.im - ((d : ℝ) / ((d : ℝ) - 1)) * m_sc.im ≤ 0 := by linarith
      rw [abs_of_nonpos hle0]
      linarith
    exact habs.trans (Complex.abs_im_le_norm _)

/-- Exact directed-edge local cavity defect `ϒ^{(i)}_j(G; z)` obtained by deleting vertex `j`
    from the vertex-deleted matrix `H^{(i)}`. -/
public noncomputable def edgeCavityDefect {n d : ℕ} (G : RegularGraph n d) (z : ℂ)
    (i j : Fin n) : ℂ :=
  open Classical in
  if hj : j ∉ ({i} : Finset (Fin n)) then
    let hHi := deletedMatrix_isHermitian (scaledAdj_isHermitian d G.1) {i}
    let jSub : {x : Fin n // x ∉ ({i} : Finset (Fin n))} := ⟨j, hj⟩
    let hHij := deletedMatrix_isHermitian hHi {jSub}
    let Gij := hermitianResolvent hHij z
    (((d : ℝ) - 1 : ℝ) : ℂ)⁻¹ *
      ((∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
          if G.1.Adj j k.1.1 then Gij k k - cavityAvg G z else 0)
        + ∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
            ∑ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
              if G.1.Adj j k.1.1 ∧ G.1.Adj j l.1.1 ∧ k ≠ l then Gij k l else 0)
  else
    0

/-- Exact global cavity quadratic loop error `E_cav(G; z) = -(n*d)⁻¹ ∑_{i ~ j} R^{(i)}_{j j} ϒ^{(i)}_j`. -/
public noncomputable def cavityLoopError {n d : ℕ} (G : RegularGraph n d) (z : ℂ) : ℂ :=
  open Classical in
  -((((n * d : ℕ) : ℂ))⁻¹ *
    ∑ i : Fin n, ∑ j : Fin n,
      if G.1.Adj i j then cavityDiag G z i j * edgeCavityDefect G z i j else 0)

/-- **Exact Directed-Edge Cavity Equation:**
    For EVERY `G ∈ 𝒢_{n,d}` (`d ≥ 2`), EVERY directed edge `i ~_G j`, and EVERY `z` with `z.im ≠ 0`:
    `R^{(i)}_{j j}(G, z) * (-z - Q_G(z) - ϒ^{(i)}_j(G; z)) = 1`. -/
public theorem directed_edge_cavity_equation {n d : ℕ} (hd : 2 ≤ d) (G : RegularGraph n d)
    {z : ℂ} (hz : z.im ≠ 0) {i j : Fin n} (hadj : G.1.Adj i j) :
    cavityDiag G z i j * (-z - cavityAvg G z - edgeCavityDefect G z i j) = 1 := by
  classical
  have hj : j ∉ ({i} : Finset (Fin n)) := by
    simpa using (G.1.ne_of_adj hadj).symm
  let hHi := deletedMatrix_isHermitian (scaledAdj_isHermitian d G.1) {i}
  let jSub : {x : Fin n // x ∉ ({i} : Finset (Fin n))} := ⟨j, hj⟩
  let hHij := deletedMatrix_isHermitian hHi {jSub}
  let Gij := hermitianResolvent hHij z
  have hschur := (schur_complement_cavity_identity hHi hz jSub).1
  have hHjj : deletedMatrix (scaledAdj d G.1) {i} jSub jSub = 0 := by
    simp [deletedMatrix, scaledAdj, adjMatrixComplex, jSub]
  have hw2 : (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) =
      ((((d : ℝ) - 1 : ℝ) : ℂ))⁻¹ := inv_sqrt_sq_complex hd
  let qC : ℂ := (((d : ℝ) - 1 : ℝ) : ℂ)
  have hq_ne : qC ≠ 0 := by
    have hq_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact Complex.ofReal_ne_zero.mpr hq_pos.ne'
  -- Count the neighbors of `j` in `G \ {i}`: exactly `d - 1`.
  have hcard_j :
      (Finset.univ.filter fun k :
          {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)} =>
          G.1.Adj j k.1.1).card = d - 1 := by
    have hbij :
        (Finset.univ.filter fun k :
            {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)} =>
            G.1.Adj j k.1.1).card =
          ((Finset.univ.filter fun w : Fin n => G.1.Adj j w).erase i).card := by
      refine Finset.card_nbij (fun k => k.1.1) ?_ ?_ ?_
      · intro k hk
        have hk_adj : G.1.Adj j k.1.1 := (Finset.mem_filter.mp hk).2
        exact Finset.mem_erase.mpr
          ⟨by simpa using k.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_adj⟩⟩
      · intro k₁ _ k₂ _ heq
        exact Subtype.ext (Subtype.ext heq)
      · intro w hw
        have hw' := Finset.mem_erase.mp hw
        have hwi : w ∉ ({i} : Finset (Fin n)) := by simpa using hw'.1
        have hw_adj : G.1.Adj j w := (Finset.mem_filter.mp hw'.2).2
        have hwj : (⟨w, hwi⟩ : {y : Fin n // y ∉ ({i} : Finset (Fin n))}) ∉ ({jSub} : Finset _) := by
          simp only [Finset.mem_singleton, Subtype.mk.injEq, jSub]
          exact (G.1.ne_of_adj hw_adj).symm
        exact ⟨⟨⟨w, hwi⟩, hwj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩, rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩),
      card_nbr_eq G j]
  have hcard_cast : ((d - 1 : ℕ) : ℂ) = qC := by
    have h1 : 1 ≤ d := le_trans (by decide) hd
    simp only [qC]
    rw [Nat.cast_sub h1, Nat.cast_one]
    push_cast; rfl
  -- Split Schur's double sum into diagonal + off-diagonal terms.
  have hdouble :
      (∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
          ∑ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
            deletedMatrix (scaledAdj d G.1) {i} jSub k.1 * Gij k l *
              deletedMatrix (scaledAdj d G.1) {i} l.1 jSub)
        = cavityAvg G z + edgeCavityDefect G z i j := by
    have hsplit_inner :
        ∀ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
          (∑ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
              deletedMatrix (scaledAdj d G.1) {i} jSub k.1 * Gij k l *
                deletedMatrix (scaledAdj d G.1) {i} l.1 jSub)
            = qC⁻¹ *
                ((if G.1.Adj j k.1.1 then Gij k k else 0)
                  + ∑ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
                      if G.1.Adj j k.1.1 ∧ G.1.Adj j l.1.1 ∧ k ≠ l then Gij k l else 0) := by
      intro k
      have hterm : ∀ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
          deletedMatrix (scaledAdj d G.1) {i} jSub k.1 * Gij k l *
              deletedMatrix (scaledAdj d G.1) {i} l.1 jSub =
            qC⁻¹ * (if G.1.Adj j k.1.1 ∧ G.1.Adj j l.1.1 then Gij k l else 0) := by
        intro l
        simp only [deletedMatrix, Matrix.of_apply, scaledAdj, Matrix.smul_apply, smul_eq_mul,
          adjMatrixComplex, jSub]
        by_cases hk : G.1.Adj j k.1.1
        · by_cases hl : G.1.Adj j l.1.1
          · simp only [hk, hl, hl.symm, and_self, ↓reduceIte, mul_one]
            calc
              (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) * Gij k l *
                  (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ)
                  = ((((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) *
                      (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ)) * Gij k l := by ring
              _ = qC⁻¹ * Gij k l := by rw [hw2]
          · have hl' : ¬ G.1.Adj l.1.1 j := fun h => hl h.symm
            simp [hk, hl, hl']
        · simp [hk]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add, and_self]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : k ≠ l := (Finset.mem_erase.mp hl).1.symm
      simp [hne]
    simp_rw [hsplit_inner, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hdiag_shift :
        (∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
            if G.1.Adj j k.1.1 then Gij k k else 0) =
          qC * cavityAvg G z +
            ∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
              if G.1.Adj j k.1.1 then Gij k k - cavityAvg G z else 0 := by
      have hconst : qC * cavityAvg G z =
          ∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
            if G.1.Adj j k.1.1 then cavityAvg G z else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_j, hcard_cast]
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : G.1.Adj j k.1.1 <;> simp [hk]
    have hdef_eq : edgeCavityDefect G z i j =
        qC⁻¹ *
          ((∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
              if G.1.Adj j k.1.1 then Gij k k - cavityAvg G z else 0)
            + ∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
                ∑ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
                  if G.1.Adj j k.1.1 ∧ G.1.Adj j l.1.1 ∧ k ≠ l then Gij k l else 0) := by
      unfold edgeCavityDefect
      rw [dite_eq_left_of_eq_true (eq_true hj)]
    rw [hdiag_shift, hdef_eq]
    rw [add_assoc, mul_add, ← mul_assoc, inv_mul_cancel₀ hq_ne, one_mul]
  have hdiag_val : cavityDiag G z i j = hermitianResolvent hHi z jSub jSub := by
    unfold cavityDiag
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    rfl
  rw [hdiag_val]
  have hcomb :
      (-z - cavityAvg G z - edgeCavityDefect G z i j) =
        deletedMatrix (scaledAdj d G.1) {i} jSub jSub - z -
          ∑ k : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
            ∑ l : {x : {y : Fin n // y ∉ ({i} : Finset (Fin n))} // x ∉ ({jSub} : Finset _)},
              deletedMatrix (scaledAdj d G.1) {i} jSub k.1 * Gij k l *
                deletedMatrix (scaledAdj d G.1) {i} l.1 jSub := by
    rw [hHjj, hdouble]; ring
  rw [hcomb]
  exact hschur

/-- **Exact Global Self-Consistent Semicircle/Kesten–McKay Cavity Quadratic Identity:**
    For EVERY `G ∈ 𝒢_{n,d}` (`n ≥ 1, d ≥ 2`) and EVERY `z` with `z.im ≠ 0`:
    `Q_G(z)^2 + z * Q_G(z) + 1 = E_cav(G; z)`. -/
public theorem exact_cavity_quadratic_defect_identity {n d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d)
    (G : RegularGraph n d) {z : ℂ} (hz : z.im ≠ 0) :
    cavityAvg G z ^ 2 + z * cavityAvg G z + 1 = cavityLoopError G z := by
  classical
  have hnd_ne : ((n * d : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hn (lt_of_lt_of_le (by decide) hd)).ne'
  have hedge : ∀ i j : Fin n,
      (if G.1.Adj i j then
          (cavityAvg G z + z) * cavityDiag G z i j + 1 else 0) =
        (if G.1.Adj i j then -(cavityDiag G z i j * edgeCavityDefect G z i j) else 0) := by
    intro i j
    by_cases hadj : G.1.Adj i j
    · simp only [hadj, ↓reduceIte]
      have h := directed_edge_cavity_equation hd G hz hadj
      linear_combination -h
    · simp [hadj]
  have hsum_eq :
      ∑ i : Fin n, ∑ j : Fin n,
          (if G.1.Adj i j then (cavityAvg G z + z) * cavityDiag G z i j + 1 else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          (if G.1.Adj i j then -(cavityDiag G z i j * edgeCavityDefect G z i j) else 0) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hedge i j
  have hcount :
      ∑ i : Fin n, ∑ j : Fin n, (if G.1.Adj i j then (1 : ℂ) else 0) = ((n * d : ℕ) : ℂ) := by
    have hinner : ∀ i : Fin n, ∑ j : Fin n, (if G.1.Adj i j then (1 : ℂ) else 0) = (d : ℂ) := by
      intro i
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_nbr_eq G i]
    simp [hinner, Nat.cast_mul]
  have hlhs :
      (((n * d : ℕ) : ℂ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n,
          (if G.1.Adj i j then (cavityAvg G z + z) * cavityDiag G z i j + 1 else 0) =
        cavityAvg G z ^ 2 + z * cavityAvg G z + 1 := by
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n,
            (if G.1.Adj i j then (cavityAvg G z + z) * cavityDiag G z i j + 1 else 0) =
          (cavityAvg G z + z) *
              (∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0)
            + ∑ i : Fin n, ∑ j : Fin n, (if G.1.Adj i j then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : G.1.Adj i j <;> simp [hadj]
    rw [hsplit, hcount, mul_add, inv_mul_cancel₀ hnd_ne]
    have hQ : cavityAvg G z =
        (((n * d : ℕ) : ℂ))⁻¹ *
          ∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0 := rfl
    calc
      (((n * d : ℕ) : ℂ))⁻¹ *
          ((cavityAvg G z + z) *
            ∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0) + 1
          = (cavityAvg G z + z) *
              ((((n * d : ℕ) : ℂ))⁻¹ *
                ∑ i : Fin n, ∑ j : Fin n, if G.1.Adj i j then cavityDiag G z i j else 0) + 1 := by
            ring
      _ = (cavityAvg G z + z) * cavityAvg G z + 1 := by rw [← hQ]
      _ = cavityAvg G z ^ 2 + z * cavityAvg G z + 1 := by ring
  have hrhs :
      (((n * d : ℕ) : ℂ))⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n,
          (if G.1.Adj i j then -(cavityDiag G z i j * edgeCavityDefect G z i j) else 0) =
        cavityLoopError G z := by
    have hneg :
        ∑ i : Fin n, ∑ j : Fin n,
            (if G.1.Adj i j then -(cavityDiag G z i j * edgeCavityDefect G z i j) else 0) =
          -(∑ i : Fin n, ∑ j : Fin n,
            if G.1.Adj i j then cavityDiag G z i j * edgeCavityDefect G z i j else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hadj : G.1.Adj i j <;> simp [hadj]
    rw [hneg, mul_neg]
    rfl
  calc
    cavityAvg G z ^ 2 + z * cavityAvg G z + 1
        = (((n * d : ℕ) : ℂ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin n,
              (if G.1.Adj i j then (cavityAvg G z + z) * cavityDiag G z i j + 1 else 0) :=
          hlhs.symm
    _ = (((n * d : ℕ) : ℂ))⁻¹ *
            ∑ i : Fin n, ∑ j : Fin n,
              (if G.1.Adj i j then -(cavityDiag G z i j * edgeCavityDefect G z i j) else 0) := by
          rw [hsum_eq]
    _ = cavityLoopError G z := hrhs

end CavitySelfConsistency

section SwitchingIBP

/-- Discrete McKay switching derivative `∂_q F(G) = F(mckaySwitch G q) - F(G)`. -/
public noncomputable def switchDeriv {n d : ℕ} (q : SwitchQuad n)
    (F : RegularGraph n d → ℂ) (G : RegularGraph n d) : ℂ :=
  F (mckaySwitch G q) - F G

/-- **Exact Discrete Switching Leibniz Product Rule:**
    `∂_q(F₁ * F₂)(G) = (∂_q F₁)(G) * F₂(G) + F₁(G) * (∂_q F₂)(G) + (∂_q F₁)(G) * (∂_q F₂)(G)`. -/
public theorem switchDeriv_mul {n d : ℕ} (q : SwitchQuad n)
    (F₁ F₂ : RegularGraph n d → ℂ) (G : RegularGraph n d) :
    switchDeriv q (fun H => F₁ H * F₂ H) G =
      switchDeriv q F₁ G * F₂ G + F₁ G * switchDeriv q F₂ G
        + switchDeriv q F₁ G * switchDeriv q F₂ G := by
  simp only [switchDeriv]
  ring

/-- **Exact Finite-`n` Discrete McKay Switching Integration-by-Parts Identity:**
    For EVERY `n ≥ 1, d ≥ 1`, EVERY ordered vertex pair `(u₁, v₁)`, and EVERY observable
    `F : RegularGraph n d → ℂ`:
    `𝔼_{n,d}[A(G)_{u₁ v₁} F(G)]`
    `= (n*d)⁻¹ ∑_{u₂,v₂} 𝔼_{n,d}[I_{(u₁,u₂,v₁,v₂)}(G) (F(G) + ∂_{(u₁,u₂,v₁,v₂)} F(G))]`
    `+ (n*d)⁻¹ 𝔼_{n,d}[b_G(u₁, v₁) * A(G)_{u₁ v₁} * F(G)]`. -/
public theorem mckay_switching_ibp_exact {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (u₁ v₁ : Fin n) (F : RegularGraph n d → ℂ) :
    uniformRegularExpect (fun G => adjMatrixComplex G.1 u₁ v₁ * F G) =
      (((n * d : ℕ) : ℂ))⁻¹ *
        (∑ u₂ : Fin n, ∑ v₂ : Fin n,
          uniformRegularExpect (fun G =>
            switchInd ⟨u₁, u₂, v₁, v₂⟩ G * (F G + switchDeriv ⟨u₁, u₂, v₁, v₂⟩ F G)))
      + (((n * d : ℕ) : ℂ))⁻¹ *
          uniformRegularExpect (fun G =>
            (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G) := by
  classical
  have hnd_ne : ((n * d : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hn hd).ne'
  -- Step 1: Pointwise partition of `n * d * A(G)_{u₁ v₁}` into admissible switches + boundary defect.
  have hpt : ∀ G : RegularGraph n d,
      ((n * d : ℕ) : ℂ) * (adjMatrixComplex G.1 u₁ v₁ * F G) =
        (∑ u₂ : Fin n, ∑ v₂ : Fin n, switchInd ⟨u₁, v₁, u₂, v₂⟩ G * F G)
          + (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G := by
    intro G
    by_cases hadj : G.1.Adj u₁ v₁
    · have hA : adjMatrixComplex G.1 u₁ v₁ = 1 := by simp [adjMatrixComplex, hadj]
      have hcnt :
          ∑ u₂ : Fin n, ∑ v₂ : Fin n, switchInd ⟨u₁, v₁, u₂, v₂⟩ G =
            (admSwitchCount G u₁ v₁ : ℂ) := by
        have hpair :
            ∑ u₂ : Fin n, ∑ v₂ : Fin n, switchInd ⟨u₁, v₁, u₂, v₂⟩ G =
              ∑ p : Fin n × Fin n, switchInd ⟨u₁, v₁, p.1, p.2⟩ G :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin n => switchInd ⟨u₁, v₁, p.1, p.2⟩ G)).symm
        rw [hpair]
        simp only [switchInd, admSwitchCount, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul, mul_one]
      have hsum_nat := (switching_boundary_defect_bound G hadj).2.1
      have hsum_C : (admSwitchCount G u₁ v₁ : ℂ) + (switchDefect G u₁ v₁ : ℂ) =
          ((n * d : ℕ) : ℂ) := by exact_mod_cast hsum_nat
      have hfactor :
          ∑ u₂ : Fin n, ∑ v₂ : Fin n, switchInd ⟨u₁, v₁, u₂, v₂⟩ G * F G =
            (admSwitchCount G u₁ v₁ : ℂ) * F G := by
        simp_rw [← Finset.sum_mul, hcnt]
      rw [hfactor, hA, one_mul, mul_one, ← add_mul, hsum_C]
    · have hA : adjMatrixComplex G.1 u₁ v₁ = 0 := by simp [adjMatrixComplex, hadj]
      have hzero : ∀ u₂ v₂ : Fin n, switchInd ⟨u₁, v₁, u₂, v₂⟩ G = 0 := by
        intro u₂ v₂
        have hnot : ¬ SwitchAdmissible G.1 ⟨u₁, v₁, u₂, v₂⟩ := fun h => hadj h.2.2.2.2.2.2.1
        simp [switchInd, hnot]
      simp [hA, hzero]
  -- Step 2: Apply `mckaySwitch_fixed_quad_expect_eq` to every `(u₂, v₂)` term.
  have hexch : ∀ u₂ v₂ : Fin n,
      uniformRegularExpect (fun G => switchInd ⟨u₁, v₁, u₂, v₂⟩ G * F G) =
        uniformRegularExpect (fun G =>
          switchInd ⟨u₁, u₂, v₁, v₂⟩ G * (F G + switchDeriv ⟨u₁, u₂, v₁, v₂⟩ F G)) := by
    intro u₂ v₂
    have h := mckaySwitch_fixed_quad_expect_eq (n := n) (d := d) ⟨u₁, v₁, u₂, v₂⟩ F
    refine h.trans ?_
    congr 1; funext G
    simp only [SwitchQuad.partner, switchDeriv, add_sub_cancel]
  -- Step 3: Average `hpt` over `𝒢_{n,d}` and divide by `n * d`.
  have havg_eq :
      ((n * d : ℕ) : ℂ) * uniformRegularExpect (fun G => adjMatrixComplex G.1 u₁ v₁ * F G) =
        (∑ u₂ : Fin n, ∑ v₂ : Fin n,
          uniformRegularExpect (fun G => switchInd ⟨u₁, v₁, u₂, v₂⟩ G * F G))
        + uniformRegularExpect (fun G =>
            (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G) := by
    simp only [uniformRegularExpect]
    calc
      ((n * d : ℕ) : ℂ) *
          (((Fintype.card (RegularGraph n d) : ℂ))⁻¹ *
            ∑ G : RegularGraph n d, adjMatrixComplex G.1 u₁ v₁ * F G)
          = ((Fintype.card (RegularGraph n d) : ℂ))⁻¹ *
              ∑ G : RegularGraph n d, ((n * d : ℕ) : ℂ) * (adjMatrixComplex G.1 u₁ v₁ * F G) := by
            rw [← mul_assoc, mul_comm ((n * d : ℕ) : ℂ), mul_assoc, Finset.mul_sum]
      _ = ((Fintype.card (RegularGraph n d) : ℂ))⁻¹ *
            ∑ G : RegularGraph n d,
              ((∑ u₂ : Fin n, ∑ v₂ : Fin n, switchInd ⟨u₁, v₁, u₂, v₂⟩ G * F G)
                + (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G) := by
            congr 1; exact Finset.sum_congr rfl fun G _ => hpt G
      _ = (∑ u₂ : Fin n, ∑ v₂ : Fin n,
            ((Fintype.card (RegularGraph n d) : ℂ))⁻¹ *
              ∑ G : RegularGraph n d, switchInd ⟨u₁, v₁, u₂, v₂⟩ G * F G)
          + ((Fintype.card (RegularGraph n d) : ℂ))⁻¹ *
              ∑ G : RegularGraph n d,
                (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G := by
            rw [Finset.sum_add_distrib, mul_add]
            congr 1
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm
  simp_rw [hexch] at havg_eq
  calc
    uniformRegularExpect (fun G => adjMatrixComplex G.1 u₁ v₁ * F G)
        = (((n * d : ℕ) : ℂ))⁻¹ *
            (((n * d : ℕ) : ℂ) *
              uniformRegularExpect (fun G => adjMatrixComplex G.1 u₁ v₁ * F G)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnd_ne, one_mul]
    _ = (((n * d : ℕ) : ℂ))⁻¹ *
          ((∑ u₂ : Fin n, ∑ v₂ : Fin n,
              uniformRegularExpect (fun G =>
                switchInd ⟨u₁, u₂, v₁, v₂⟩ G * (F G + switchDeriv ⟨u₁, u₂, v₁, v₂⟩ F G)))
            + uniformRegularExpect (fun G =>
                (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G)) := by
          rw [havg_eq]
    _ = (((n * d : ℕ) : ℂ))⁻¹ *
          (∑ u₂ : Fin n, ∑ v₂ : Fin n,
            uniformRegularExpect (fun G =>
              switchInd ⟨u₁, u₂, v₁, v₂⟩ G * (F G + switchDeriv ⟨u₁, u₂, v₁, v₂⟩ F G)))
        + (((n * d : ℕ) : ℂ))⁻¹ *
            uniformRegularExpect (fun G =>
              (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * F G) := by
          rw [mul_add]

/-- **Exact `2p`-th Moment Switching-IBP Decomposition for Directed-Edge Loop Errors:**
    For ANY `n ≥ 1, d ≥ 1`, ANY moment order `p ≥ 1`, and ANY directed-edge averaged loop error
    `E(G) = (n * d)⁻¹ ∑_{u₁, v₁} A(G)_{u₁ v₁} Φ(u₁, v₁, G)` (in particular `E_cav(G; z)` with
    `Φ(u₁, v₁, G) = -(cavityDiag G z u₁ v₁ * edgeCavityDefect G z u₁ v₁)`), the exact `2p`-th
    moment `𝔼_{n,d}[‖E(G)‖^(2p)]` equals the real part of the switching-IBP expansion over all
    ordered pairs `(u₁, v₁, u₂, v₂)` plus the exact `O(d/n)` switching-boundary defect. -/
public theorem high_moment_switching_ibp_decomp {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (p : ℕ) (hp : 1 ≤ p)
    (Φ : Fin n → Fin n → RegularGraph n d → ℂ)
    (E : RegularGraph n d → ℂ)
    (hE : ∀ G : RegularGraph n d,
      E G = (((n * d : ℕ) : ℂ))⁻¹ *
        ∑ u₁ : Fin n, ∑ v₁ : Fin n, adjMatrixComplex G.1 u₁ v₁ * Φ u₁ v₁ G) :
    let W : RegularGraph n d → ℂ := fun G =>
      starRingEnd ℂ (E G) * ((‖E G‖ ^ (2 * p - 2) : ℝ) : ℂ)
    ((uniformRegularExpectReal (fun G => ‖E G‖ ^ (2 * p)) : ℝ) : ℂ) =
      (((n * d : ℕ) : ℂ))⁻¹ *
        ∑ u₁ : Fin n, ∑ v₁ : Fin n,
          ((((n * d : ℕ) : ℂ))⁻¹ *
            (∑ u₂ : Fin n, ∑ v₂ : Fin n,
              uniformRegularExpect (fun G =>
                switchInd ⟨u₁, u₂, v₁, v₂⟩ G *
                  (Φ u₁ v₁ G * W G +
                    switchDeriv ⟨u₁, u₂, v₁, v₂⟩ (fun H => Φ u₁ v₁ H * W H) G)))
          + (((n * d : ℕ) : ℂ))⁻¹ *
              uniformRegularExpect (fun G =>
                (switchDefect G u₁ v₁ : ℂ) * adjMatrixComplex G.1 u₁ v₁ * (Φ u₁ v₁ G * W G))) := by
  intro W
  have hnorm_pow : ∀ G : RegularGraph n d,
      ((‖E G‖ ^ (2 * p) : ℝ) : ℂ) = E G * W G := by
    intro G
    have h2 : 2 * p = 2 + (2 * p - 2) := by omega
    have hmul : E G * starRingEnd ℂ (E G) = ((‖E G‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      ((‖E G‖ ^ (2 * p) : ℝ) : ℂ)
          = ((‖E G‖ ^ (2 + (2 * p - 2)) : ℝ) : ℂ) := by rw [← h2]
      _ = ((‖E G‖ ^ 2 * ‖E G‖ ^ (2 * p - 2) : ℝ) : ℂ) := by rw [pow_add]
      _ = ((‖E G‖ ^ 2 : ℝ) : ℂ) * ((‖E G‖ ^ (2 * p - 2) : ℝ) : ℂ) := by push_cast; rfl
      _ = (E G * starRingEnd ℂ (E G)) * ((‖E G‖ ^ (2 * p - 2) : ℝ) : ℂ) := by rw [← hmul]
      _ = E G * W G := by simp only [W]; ring
  have hstep1 :
      ((uniformRegularExpectReal (fun G => ‖E G‖ ^ (2 * p)) : ℝ) : ℂ) =
        uniformRegularExpect (fun G => E G * W G) := by
    simp only [uniformRegularExpectReal, uniformRegularExpect]
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    exact Finset.sum_congr rfl fun G _ => hnorm_pow G
  have hstep2 :
      uniformRegularExpect (fun G => E G * W G) =
        (((n * d : ℕ) : ℂ))⁻¹ *
          ∑ u₁ : Fin n, ∑ v₁ : Fin n,
            uniformRegularExpect (fun G => adjMatrixComplex G.1 u₁ v₁ * (Φ u₁ v₁ G * W G)) := by
    simp only [uniformRegularExpect]
    have hre :
        ∑ G : RegularGraph n d, E G * W G =
          (((n * d : ℕ) : ℂ))⁻¹ *
            ∑ u₁ : Fin n, ∑ v₁ : Fin n,
              ∑ G : RegularGraph n d, adjMatrixComplex G.1 u₁ v₁ * (Φ u₁ v₁ G * W G) := by
      calc
        ∑ G : RegularGraph n d, E G * W G
            = ∑ G : RegularGraph n d,
                ((((n * d : ℕ) : ℂ))⁻¹ *
                  ∑ u₁ : Fin n, ∑ v₁ : Fin n, adjMatrixComplex G.1 u₁ v₁ * Φ u₁ v₁ G) * W G := by
              refine Finset.sum_congr rfl fun G _ => by rw [hE G]
        _ = (((n * d : ℕ) : ℂ))⁻¹ *
              ∑ G : RegularGraph n d,
                ∑ u₁ : Fin n, ∑ v₁ : Fin n, adjMatrixComplex G.1 u₁ v₁ * (Φ u₁ v₁ G * W G) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun G _ => ?_
              rw [mul_assoc, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun v₁ _ => by ring
        _ = (((n * d : ℕ) : ℂ))⁻¹ *
              ∑ u₁ : Fin n, ∑ v₁ : Fin n,
                ∑ G : RegularGraph n d, adjMatrixComplex G.1 u₁ v₁ * (Φ u₁ v₁ G * W G) := by
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
    rw [hre]
    rw [← mul_assoc, mul_comm ((Fintype.card (RegularGraph n d) : ℂ))⁻¹, mul_assoc]
    congr 1
    simp_rw [Finset.mul_sum]
  rw [hstep1, hstep2]
  congr 1
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun v₁ _ => ?_
  exact mckay_switching_ibp_exact hn hd u₁ v₁ (fun G => Φ u₁ v₁ G * W G)

end SwitchingIBP

end

end MorpheusSGI21.API
