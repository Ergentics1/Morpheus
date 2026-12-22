-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod

/-!
# Geometric Distribution-Codistribution Duality and Kalman-Brunovsky Correspondence

Universal Mathlib4 `v4.36.0` linear-algebraic and subspace-filtration theorems over `ℝ`
backing Morpheus Paper #20 and extending the merged `google-deepmind/formal-papers` PR `#103`
discharge of Kolar, Schöberl, & Diwold (2021) and Kolar, Diwold, & Schöberl (2023).
-/

namespace MorpheusDTF20

@[expose] public section

/-- Pure term-mode Algorithm 1 LTI pushforward distribution `Δ_k ⊆ ℝ^n`:
    `Δ_0 = ⊥`, `Δ_{k+1} = A(Δ_k) + im(B)`. -/
public def algDelta {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : ℕ → Submodule ℝ (Fin n → ℝ) :=
  Nat.rec ⊥ (fun _ prev =>
    Submodule.map (Matrix.mulVecLin A) prev ⊔ LinearMap.range (Matrix.mulVecLin B))

/-- Lifted state-input distribution `E_k = π_x⁻¹(Δ_k) = Δ_k × ℝ^m ⊆ ℝ^n × ℝ^m`. -/
public def algE {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
  Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) (algDelta A B k)

/-- `k`-step Kalman controllability subspace `⨆_{j < k} im(A^j B) ⊆ ℝ^n`. -/
public def kalmanSubspace {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  ⨆ (j : Fin k), LinearMap.range (Matrix.mulVecLin (A ^ (j : ℕ) * B))

private theorem finrank_state_input (n m : ℕ) :
    Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) = n + m := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Theorem 1 (Distribution-Codistribution Annihilator Duality & Rank-Nullity over `ℝ`):
    For any finite-dimensional state-input space `ℝ^n × ℝ^m`, any linear differential
    `df : ℝ^n × ℝ^m →ₗ[ℝ] ℝ^n`, and any subspace `E ≤ ℝ^n × ℝ^m`:
    (1) `finrank E + finrank (E.dualAnnihilator) = n + m`,
    (2) `finrank E = n + m ↔ E.dualAnnihilator = ⊥`,
    (3) `finrank (ker (df.domRestrict E)) + finrank (E.map df) = finrank E`. -/
public theorem distribution_codistribution_duality
    {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (E : Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))) :
    (Module.finrank ℝ E + Module.finrank ℝ (Submodule.dualAnnihilator E) = n + m)
    ∧ (Module.finrank ℝ E = n + m ↔ Submodule.dualAnnihilator E = ⊥)
    ∧ (Module.finrank ℝ (LinearMap.ker (df.domRestrict E))
        + Module.finrank ℝ (Submodule.map df E) = Module.finrank ℝ E) := by
  have hsum : Module.finrank ℝ E + Module.finrank ℝ (Submodule.dualAnnihilator E) = n + m := by
    rw [Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_state_input]
  refine ⟨hsum, ?_, ?_⟩
  · constructor
    · intro hE
      have hzero : Module.finrank ℝ (Submodule.dualAnnihilator E) = 0 := by omega
      exact (Submodule.finrank_eq_zero).mp hzero
    · intro hbot
      have hzero : Module.finrank ℝ (Submodule.dualAnnihilator E) = 0 := by
        rw [hbot, finrank_bot]
      omega
  · have hrn := LinearMap.finrank_range_add_finrank_ker (df.domRestrict E)
    have hrange : LinearMap.range (df.domRestrict E) = Submodule.map df E := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.domRestrict_apply]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrange] at hrn
    omega

private theorem strict_ascent_chain {n m : ℕ}
    (E : ℕ → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))) (r : ℕ)
    (h_strict : ∀ i, i < r → Module.finrank ℝ (E i) < Module.finrank ℝ (E (i + 1))) :
    Module.finrank ℝ (E 0) + r ≤ Module.finrank ℝ (E r) := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have hprev := ih (fun i hi => h_strict i (Nat.lt_succ_of_lt hi))
    have hstep := h_strict k (Nat.lt_succ_self k)
    omega

/-- Theorem 2 (Sharp Algorithm 1 Termination Horizon `kbar ≤ n + 1` & Submersive Descent):
    For any strictly ascending chain of subspaces `E_0 < E_1 < ... < E_r` in `ℝ^n × ℝ^m`
    with `m ≤ finrank (E 0)`, the chain stabilizes in at most `r ≤ n` strict steps
    (`kbar = r + 1 ≤ n + 1`), and any submersive decomposition `(n₁, n₂, m₁, m₂, μ)` satisfies
    exact total-dimension conservation and strict state descent `n₁ < n`. -/
public theorem algorithm_ascent_termination_and_submersive_drop
    {n m n₁ n₂ m₁ m₂ μ r : ℕ}
    (E : ℕ → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)))
    (h0 : m ≤ Module.finrank ℝ (E 0))
    (h_strict : ∀ i, i < r → Module.finrank ℝ (E i) < Module.finrank ℝ (E (i + 1)))
    (hn : n₁ + n₂ = n)
    (hm : m₁ + m₂ = m)
    (hμ : μ ≤ m₂)
    (hn₂ : 1 ≤ n₂) :
    (r ≤ n)
    ∧ (r + 1 ≤ n + 1)
    ∧ (n₁ + (m₁ + (m₂ - μ)) + (n₂ + μ) = n + m)
    ∧ (n₁ < n) := by
  have hlb := strict_ascent_chain E r h_strict
  have htop : Module.finrank ℝ (E r) ≤ n + m := by
    calc
      Module.finrank ℝ (E r) ≤ Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
        Submodule.finrank_le (E r)
      _ = n + m := finrank_state_input n m
  omega

private theorem map_mulVecLin_pow_mul {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (j : ℕ) :
    Submodule.map (Matrix.mulVecLin A) (LinearMap.range (Matrix.mulVecLin (A ^ j * B)))
      = LinearMap.range (Matrix.mulVecLin (A ^ (j + 1) * B)) := by
  rw [← LinearMap.range_comp]
  congr 1
  ext u i
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, pow_succ', Matrix.mul_assoc,
    Matrix.mulVec_mulVec]

/-- Exact submodule identity: Algorithm 1 pushforward `Δ_k` equals the `k`-step Kalman subspace
    for every linear discrete-time plant `x^+ = A x + B u` over `ℝ`. -/
public theorem algDelta_eq_kalmanSubspace {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    algDelta A B k = kalmanSubspace A B k := by
  induction k with
  | zero =>
    simp only [algDelta, kalmanSubspace]
    exact (iSup_of_empty _).symm
  | succ k ih =>
    change Submodule.map (Matrix.mulVecLin A) (algDelta A B k)
        ⊔ LinearMap.range (Matrix.mulVecLin B) = kalmanSubspace A B (k + 1)
    rw [ih]
    unfold kalmanSubspace
    rw [Submodule.map_iSup]
    simp_rw [map_mulVecLin_pow_mul]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · refine iSup_le fun j => ?_
        exact le_iSup_of_le j.succ (le_refl _)
      · refine le_iSup_of_le (0 : Fin (k + 1)) ?_
        simp only [Fin.val_zero, pow_zero, Matrix.one_mul, le_refl]
    · refine iSup_le fun j => ?_
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.val_zero, pow_zero, Matrix.one_mul]
        exact le_sup_right
      · exact le_trans (le_iSup_of_le i (le_refl _)) le_sup_left

private theorem finrank_algE_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    Module.finrank ℝ (algE A B k) = Module.finrank ℝ (algDelta A B k) + m := by
  unfold algE
  let e : Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) (algDelta A B k)
      ≃ₗ[ℝ] (algDelta A B k) × (Fin m → ℝ) :=
    { toFun := fun z => (⟨z.1.1, z.2⟩, z.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

/-- Theorem 3 (Universal Kalman-Algorithm 1 Correspondence over `ℝ`):
    For EVERY `n, m : ℕ` and EVERY linear discrete-time plant `x^+ = A x + B u` over `ℝ`:
    (1) `algDelta A B k = kalmanSubspace A B k` for every `k : ℕ`,
    (2) `finrank (algE A B k) = finrank (kalmanSubspace A B k) + m`,
    (3) Algorithm 1 full forward-flatness `finrank (algE A B n) = n + m` holds if and only if
        the Kalman controllability subspace has full rank `n`. -/
public theorem kalman_controllability_forward_flat_iff
    {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    (algDelta A B k = kalmanSubspace A B k)
    ∧ (Module.finrank ℝ (algE A B k) = Module.finrank ℝ (kalmanSubspace A B k) + m)
    ∧ (Module.finrank ℝ (algE A B n) = n + m ↔
        Module.finrank ℝ (kalmanSubspace A B n) = n) := by
  have hdk := algDelta_eq_kalmanSubspace A B k
  have hdn := algDelta_eq_kalmanSubspace A B n
  have hfk := finrank_algE_eq A B k
  have hfn := finrank_algE_eq A B n
  rw [hdk] at hfk
  rw [hdn] at hfn
  refine ⟨hdk, hfk, ?_⟩
  rw [hfn]
  constructor <;> intro h <;> omega

/-- Theorem 4 (Highest-Shift Jacobian Rank Conservation — Schrotshamer-Kolar-Schoberl 2026 Prop. 12):
    Whenever the input Jacobian `dfu : ℝ^m →ₗ[ℝ] ℝ^n` is injective (`rank ∂_u f = m`), the
    composite shift Jacobian `dfu ∘ dFu` has identical kernel and identical rank (`finrank range`)
    to `dFu` for EVERY linear map `dFu : ℝ^d →ₗ[ℝ] ℝ^m`. -/
public theorem shift_jacobian_highest_order_rank_eq
    {n m d : ℕ}
    (dfu : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (dFu : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hinj : Function.Injective dfu) :
    (LinearMap.ker (dfu.comp dFu) = LinearMap.ker dFu)
    ∧ (Module.finrank ℝ (LinearMap.range (dfu.comp dFu))
        = Module.finrank ℝ (LinearMap.range dFu)) := by
  have hker : LinearMap.ker (dfu.comp dFu) = LinearMap.ker dFu := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.comp_apply]
    constructor
    · intro h
      exact hinj (by rw [h, map_zero])
    · intro h
      rw [h, map_zero]
  refine ⟨hker, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (dfu.comp dFu)
  have h2 := LinearMap.finrank_range_add_finrank_ker dFu
  rw [hker] at h1
  omega

end

end MorpheusDTF20
