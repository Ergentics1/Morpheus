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

/-- Canonical vertical input distribution `E_0 = ker(π_x) = {0} × ℝ^m ⊆ ℝ^n × ℝ^m`. -/
public def verticalInputSubspace (n m : ℕ) : Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
  LinearMap.ker (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))

/-- Pointwise Algorithm 1 distribution filtration `E_k ⊆ ℝ^n × ℝ^m` generated directly by a
    differential `df : ℝ^n × ℝ^m →ₗ[ℝ] ℝ^n`: `E_0 = ker(π_x)` and `E_{k+1} = π_x⁻¹(df(E_k))`. -/
public def alg1Filtration {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ℕ → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
  Nat.rec (verticalInputSubspace n m) (fun _ prev =>
    Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) (Submodule.map df prev))

/-- Exact step-1 input pushforward rank `r_u(df) = rank(∂_u f) = finrank (im (df ∘ inr))`. -/
public noncomputable def inputPushforwardRank {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.range (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))))

/-- Linearized LTI differential `df(dx, du) = A dx + B du` over `ℝ^n × ℝ^m`. -/
public def ltiDF {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  (Matrix.mulVecLin A).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
    + (Matrix.mulVecLin B).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ))

public theorem finrank_comap_fst_eq {n m : ℕ} (Δ : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) Δ)
      = Module.finrank ℝ Δ + m := by
  let e : Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) Δ
      ≃ₗ[ℝ] Δ × (Fin m → ℝ) :=
    { toFun := fun z => (⟨z.1.1, z.2⟩, z.1.2)
      invFun := fun p => ⟨(p.1.1, p.2), p.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]

public theorem verticalInputSubspace_eq_comap_bot (n m : ℕ) :
    verticalInputSubspace n m
      = Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) ⊥ := by
  ext z
  simp [verticalInputSubspace]

public theorem finrank_verticalInputSubspace (n m : ℕ) :
    Module.finrank ℝ (verticalInputSubspace n m) = m := by
  rw [verticalInputSubspace_eq_comap_bot, finrank_comap_fst_eq, finrank_bot, zero_add]

public theorem alg1Filtration_mono_step {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (k : ℕ) :
    alg1Filtration df k ≤ alg1Filtration df (k + 1) := by
  induction k with
  | zero =>
    change verticalInputSubspace n m ≤
      Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
        (Submodule.map df (verticalInputSubspace n m))
    rw [verticalInputSubspace_eq_comap_bot]
    exact Submodule.comap_mono bot_le
  | succ k ih =>
    change Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
        (Submodule.map df (alg1Filtration df k))
      ≤ Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
        (Submodule.map df (alg1Filtration df (k + 1)))
    exact Submodule.comap_mono (Submodule.map_mono ih)

public theorem alg1Filtration_stable_from {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {k : ℕ}
    (heq : alg1Filtration df k = alg1Filtration df (k + 1)) :
    ∀ j : ℕ, k ≤ j → alg1Filtration df j = alg1Filtration df k := by
  intro j hkj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  clear hkj
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : alg1Filtration df (k + d + 1)
        = Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
            (Submodule.map df (alg1Filtration df (k + d))) := rfl
    rw [hstep, ih]
    exact heq.symm

public theorem strict_ascent_from_base {n m : ℕ}
    (E : ℕ → Submodule ℝ ((Fin n → ℝ) × (Fin m → ℝ))) (b t : ℕ)
    (h_strict : ∀ i, b ≤ i → i < b + t → Module.finrank ℝ (E i) < Module.finrank ℝ (E (i + 1))) :
    Module.finrank ℝ (E b) + t ≤ Module.finrank ℝ (E (b + t)) := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun i hbi hi => h_strict i hbi (Nat.lt_succ_of_lt hi))
    have hstep := h_strict (b + k) (Nat.le_add_right b k) (Nat.lt_succ_self (b + k))
    have hassoc : b + (k + 1) = b + k + 1 := (Nat.add_assoc b k 1).symm
    rw [hassoc]
    omega

/-- Theorem 2 (Constructive Algorithm 1 Filtration Stabilization `k̄ ≤ n` & Submersive Descent):
    For ANY surjective differential `df : ℝ^n × ℝ^m →ₗ[ℝ] ℝ^n` and ANY nontrivial fiber
    subspace `Δ₁ ≠ ⊥` in `ℝ^n`:
    (1) `finrank (alg1Filtration df 0) = m` (proved from `ker fst`, not assumed);
    (2) `alg1Filtration df` is monotone at every step;
    (3) `alg1Filtration df` stabilizes constructively at some `k ≤ n` (`∀ j ≥ k, E j = E k`);
    (4) `finrank (ker df) = m`, `finrank Δ₁.dualAnnihilator < n`,
        `finrank Δ₁.dualAnnihilator + finrank Δ₁ = n`,
        `finrank (comap fst Δ₁) = finrank Δ₁ + m`, and exact total dimension conservation
        with redundant-input kernel `ker (df ∘ inr)`. -/
public theorem algorithm_ascent_termination_and_submersive_drop
    {n m : ℕ}
    (df : (Fin n → ℝ) × (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hsurj : Function.Surjective df)
    (Δ₁ : Submodule ℝ (Fin n → ℝ))
    (hΔ₁ : Δ₁ ≠ ⊥) :
    (Module.finrank ℝ (alg1Filtration df 0) = m)
    ∧ (∀ k : ℕ, alg1Filtration df k ≤ alg1Filtration df (k + 1))
    ∧ (∃ k : ℕ, k ≤ n ∧ alg1Filtration df k = alg1Filtration df (k + 1)
        ∧ ∀ j : ℕ, k ≤ j → alg1Filtration df j = alg1Filtration df k)
    ∧ (Module.finrank ℝ (LinearMap.ker df) = m
        ∧ Module.finrank ℝ (Submodule.dualAnnihilator Δ₁) < n
        ∧ Module.finrank ℝ (Submodule.dualAnnihilator Δ₁) + Module.finrank ℝ Δ₁ = n
        ∧ Module.finrank ℝ (Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)) Δ₁)
            = Module.finrank ℝ Δ₁ + m
        ∧ Module.finrank ℝ (Submodule.dualAnnihilator Δ₁)
            + (m - Module.finrank ℝ (LinearMap.ker (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))))
            + (Module.finrank ℝ Δ₁
                + Module.finrank ℝ (LinearMap.ker (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))))
            = n + m) := by
  have h0 : Module.finrank ℝ (alg1Filtration df 0) = m := finrank_verticalInputSubspace n m
  have hmono : ∀ k : ℕ, alg1Filtration df k ≤ alg1Filtration df (k + 1) :=
    alg1Filtration_mono_step df
  have hstab : ∃ k : ℕ, k ≤ n ∧ alg1Filtration df k = alg1Filtration df (k + 1) := by
    by_contra hnone
    push Not at hnone
    have hlt : ∀ i, 0 ≤ i → i < 0 + (n + 1) →
        Module.finrank ℝ (alg1Filtration df i) < Module.finrank ℝ (alg1Filtration df (i + 1)) := by
      intro i _ hi
      have hne : alg1Filtration df i ≠ alg1Filtration df (i + 1) := hnone i (by omega)
      have hstrict_sub : alg1Filtration df i < alg1Filtration df (i + 1) :=
        lt_of_le_of_ne (hmono i) hne
      exact Submodule.finrank_lt_finrank_of_lt hstrict_sub
    have hlb := strict_ascent_from_base (alg1Filtration df) 0 (n + 1) hlt
    have htop : Module.finrank ℝ (alg1Filtration df (0 + (n + 1))) ≤ n + m := by
      calc
        Module.finrank ℝ (alg1Filtration df (0 + (n + 1)))
            ≤ Module.finrank ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := Submodule.finrank_le _
        _ = n + m := finrank_state_input n m
    omega
  rcases hstab with ⟨k, hkn, hkeq⟩
  have hker_df : Module.finrank ℝ (LinearMap.ker df) = m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker df
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      finrank_state_input] at hrn
    omega
  have hΔ_sum : Module.finrank ℝ Δ₁ + Module.finrank ℝ (Submodule.dualAnnihilator Δ₁) = n := by
    rw [Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fin_fun]
  have hΔ_pos : 1 ≤ Module.finrank ℝ Δ₁ := by
    have hne0 : Module.finrank ℝ Δ₁ ≠ 0 := by
      intro hzero
      exact hΔ₁ ((Submodule.finrank_eq_zero).mp hzero)
    omega
  have hmu_le : Module.finrank ℝ (LinearMap.ker (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)))) ≤ m := by
    calc
      Module.finrank ℝ (LinearMap.ker (df.comp (LinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ))))
          ≤ Module.finrank ℝ (Fin m → ℝ) := Submodule.finrank_le _
      _ = m := Module.finrank_fin_fun ℝ
  refine ⟨h0, hmono, ⟨k, hkn, hkeq, alg1Filtration_stable_from df hkeq⟩,
    ⟨hker_df, by omega, by omega, finrank_comap_fst_eq Δ₁, by omega⟩⟩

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

/-- Exact coincidence of the general differential filtration `alg1Filtration` with the LTI
    Algorithm 1 chain `algE A B` for every linear plant `x^+ = A x + B u`. -/
public theorem alg1Filtration_ltiDF_eq_algE {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (k : ℕ) :
    alg1Filtration (ltiDF A B) k = algE A B k := by
  induction k with
  | zero => exact verticalInputSubspace_eq_comap_bot n m
  | succ k ih =>
    change Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
        (Submodule.map (ltiDF A B) (alg1Filtration (ltiDF A B) k))
      = Submodule.comap (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
          (Submodule.map (Matrix.mulVecLin A) (algDelta A B k) ⊔ LinearMap.range (Matrix.mulVecLin B))
    rw [ih]
    congr 1
    ext y
    simp only [Submodule.mem_map, algE, Submodule.mem_comap, LinearMap.fst_apply, ltiDF,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.snd_apply, Submodule.mem_sup,
      LinearMap.mem_range]
    constructor
    · rintro ⟨⟨x, u⟩, hx, rfl⟩
      exact ⟨Matrix.mulVecLin A x, ⟨x, hx, rfl⟩, Matrix.mulVecLin B u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
      exact ⟨(x, u), hx, rfl⟩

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
