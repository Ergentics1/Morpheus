module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Universal Graded Characteristic Polynomial Law — Zero Index Assumption

Formalizes **Proposition 3.2 (`prop:luts`, Equation `(eq:graded-charpoly)`)** of Paper #15
(*Complete 50/50 Unconditional Zero-GRH Closure of Totally Real Degree-8 Nauru Free-Core Fields*)
directly on Mathlib4's canonical types (`NumberField K`, `𝓞 K`, `Algebra.lmul ℤ (𝓞 K) α`,
`LinearMap.charpoly`, `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `Ideal.absNorm`, `ZMod p`)
with **zero index assumption** (`p ∤ [𝓞 K : ℤ[α]]` is NEVER assumed):

1. **Invariant-Subspace Block-Triangular Factorization (`charpoly_eq_mul_of_invariant`):**
   For any `e`-invariant submodule `W` with `W` and `V ⧸ W` free of finite rank,
   `e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly`.
2. **Finite Field Extension Left-Multiplication Charpoly (`charpoly_lmul_eq_minpoly_pow`):**
   For every finite field extension `L / F` (arbitrary characteristic) and every `a : L`,
   `(Algebra.lmul F L a).charpoly = (minpoly F a) ^ (finrank F L / (minpoly F a).natDegree)`
   with `(minpoly F a).natDegree ∣ finrank F L` and `Irreducible (minpoly F a)`.
3. **Graded Characteristic Polynomial Factorization (`charpoly_map_zmod_eq_prod_prime_factors`):**
   For every `[NumberField K]`, every prime `p`, and every algebraic integer `α : 𝓞 K`,
   filtering each Chinese Remainder component `𝓞 K ⧸ 𝔭 ^ e_𝔭` by `𝔭 ^ k / 𝔭 ^ (k + 1) ≃ₗ 𝓞 K ⧸ 𝔭`
   proves
   `((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) = ∏ 𝔭, (q 𝔭) ^ (e_𝔭 * (f_𝔭 / d_𝔭))`,
   with each `q 𝔭` monic irreducible of degree `d_𝔭 ∣ f_𝔭` and `q 𝔭` vanishing at `c mod p` iff
   `α - c ∈ 𝔭`.
4. **Inert Prime Specialization & Track A Prime-Degree Irreducibility
   (`charpoly_map_zmod_of_inert_prime`, `irreducible_charpoly_mod_of_inert_prime_deg`):**
   If `p` is inert in `𝓞 K`, `f_α mod p = q ^ ([K:ℚ] / deg q)`; if moreover `[K:ℚ]` is prime
   (e.g., `n = 7` for `AGL_3(2)` septic resolvents) and `α ∉ ℤ + p 𝓞 K`, then `f_α mod p` is
   unconditionally irreducible over `ZMod p`.
5. **Track B No-Simple-Root Law (`no_simple_root_charpoly_mod_of_no_unramified_deg_one`):**
   If every prime `𝔭 ∣ p 𝓞 K` satisfies `2 ≤ e_𝔭 * f_𝔭` (e.g., `c_p = 0` at `p ∈ {3, 5, 7}`),
   then every linear factor `(X - C r)` dividing `f_α mod p` divides with multiplicity `≥ 2`.
6. **Universal Zero-Index Norm-Valuation Barrier (`pow_min_inertiaDeg_dvd_charpoly_eval`):**
   If every prime `𝔭 ∣ p 𝓞 K` has `k ≤ f_𝔭`, then `p ∣ f_α(m) → p ^ k ∣ f_α(m)` for every `m : ℤ`
   (yielding `2 ∣ f_α(m) → 128 ∣ f_α(m)` at inert `p = 2` in degree `7` and
   `3 ∣ f_α(m) → 27 ∣ f_α(m)` whenever `c_3 = c_9 = 0`).
-/

@[expose] public section

namespace MorpheusMathlib.GradedCharpoly

open Polynomial Matrix NumberField UniqueFactorizationMonoid
open scoped Classical

-- ============================================================================
-- Section 1. Invariant-Subspace & Product Characteristic Polynomial Lemmas
-- ============================================================================

section InvariantSubspace

open Module.Basis in
/-- Block-triangular factorization of `LinearMap.charpoly` across an invariant submodule. -/
theorem charpoly_eq_mul_of_invariant {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Finite R V] [Module.Free R V]
    (W : Submodule R V) [Module.Free R W] [Module.Finite R W] [Module.Free R (V ⧸ W)]
    (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly := by
  let m := Module.Free.ChooseBasisIndex R W
  let bW : Module.Basis m R W := Module.Free.chooseBasis R W
  let n := Module.Free.ChooseBasisIndex R (V ⧸ W)
  let bQ : Module.Basis n R (V ⧸ W) := Module.Free.chooseBasis R (V ⧸ W)
  let b := sumQuot bW bQ
  let A : Matrix m m R := LinearMap.toMatrix bW bW (e.restrict he)
  let B : Matrix m n R := Matrix.of fun i l ↦
    ((sumQuot bW bQ).repr (e ((sumQuot bW bQ) (Sum.inr l)))) (Sum.inl i)
  let D : Matrix n n R := LinearMap.toMatrix bQ bQ (W.mapQ W e he)
  suffices LinearMap.toMatrix b b e = Matrix.fromBlocks A B 0 D by
    rw [← LinearMap.charpoly_toMatrix e b, this, ← LinearMap.charpoly_toMatrix (e.restrict he) bW,
      ← LinearMap.charpoly_toMatrix (W.mapQ W e he) bQ, Matrix.charpoly_fromBlocks_zero₂₁]
  ext u v
  cases u with
  | inl i =>
    cases v with
    | inl k =>
      simp only [b, sumQuot_inl, Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
      apply sumQuot_repr_inl_of_mem
    | inr l => simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
  | inr j =>
    cases v with
    | inl k =>
      suffices W.mkQ (e (bW k)) = 0 by simp [LinearMap.toMatrix_apply, b, this]
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact he (Submodule.coe_mem (bW k))
    | inr l =>
      simp only [LinearMap.toMatrix_apply, sumQuot_repr_inr,
        Matrix.fromBlocks_apply₂₂, b, D]
      rw [← sumQuot_inr bW bQ l, W.mapQ_apply]
      simp

private def piEndMap {F : Type*} [Field F] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    (f : ∀ i, M i →ₗ[F] M i) : (∀ i, M i) →ₗ[F] (∀ i, M i) where
  toFun v i := f i (v i)
  map_add' u v := by ext i; exact map_add (f i) (u i) (v i)
  map_smul' c v := by ext i; exact map_smul (f i) c (v i)

private lemma charpoly_piEndMap_finset {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    [∀ i, FiniteDimensional F (M i)]
    (f : ∀ i, M i →ₗ[F] M i) (s : Finset ι) :
    (piEndMap (fun i : s => M i.1) (fun i : s => f i.1)).charpoly =
      ∏ i ∈ s, (f i).charpoly := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    let b : Module.Basis Empty F (∀ i : (∅ : Finset ι), M i.1) :=
      Module.Basis.mk (v := Empty.elim) linearIndependent_empty_type (by
        intro v _
        rw [Subsingleton.elim v 0]
        exact Submodule.zero_mem _)
    rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_isEmpty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let e : (∀ i : (insert a s : Finset ι), M i.1) ≃ₗ[F] M a × (∀ i : s, M i.1) :=
      { toFun := fun v => (v ⟨a, Finset.mem_insert_self a s⟩,
          fun i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then cast (congrArg M h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun v => by
          funext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, y⟩ => by
          apply Prod.ext
          · simp
          · funext i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne] }
    have hconj : e.conj (piEndMap (fun i : (insert a s : Finset ι) => M i.1)
          (fun i : (insert a s : Finset ι) => f i.1)) =
        (f a).prodMap (piEndMap (fun i : s => M i.1) (fun i : s => f i.1)) := by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext
      · simp [LinearEquiv.conj_apply, e, piEndMap]
      · funext i
        have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
        simp [LinearEquiv.conj_apply, e, piEndMap, hne]
    rw [← e.charpoly_conj, hconj, LinearMap.charpoly_prodMap]

private lemma charpoly_piEndMap {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module F (M i)]
    [∀ i, FiniteDimensional F (M i)]
    (f : ∀ i, M i →ₗ[F] M i) :
    (piEndMap M f).charpoly = ∏ i : ι, (f i).charpoly := by
  let e : (∀ i : ι, M i) ≃ₗ[F] (∀ i : (Finset.univ : Finset ι), M i.1) :=
    { toFun := fun v i => v i.1
      invFun := fun v i => v ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hconj : e.conj (piEndMap M f) =
      piEndMap (fun i : (Finset.univ : Finset ι) => M i.1) (fun i => f i.1) := by
    apply LinearMap.ext
    intro v
    funext i
    rfl
  rw [← e.charpoly_conj, hconj, charpoly_piEndMap_finset]

end InvariantSubspace

-- ============================================================================
-- Section 2. Left-Multiplication Charpoly on Any Finite Field Extension
-- ============================================================================

section FieldExtension

/-- For every finite field extension `L / F` (arbitrary characteristic) and every `a : L`,
the characteristic polynomial of `x ↦ a * x` is `(minpoly F a) ^ ([L : F] / deg(minpoly F a))`. -/
theorem charpoly_lmul_eq_minpoly_pow {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (a : L) :
    (minpoly F a).Monic ∧
    Irreducible (minpoly F a) ∧
    (minpoly F a).natDegree ∣ Module.finrank F L ∧
    (Algebra.lmul F L a).charpoly =
      (minpoly F a) ^ (Module.finrank F L / (minpoly F a).natDegree) := by
  have ha_int : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  refine ⟨minpoly.monic ha_int, minpoly.irreducible ha_int, ?_, ?_⟩
  · let E := IntermediateField.adjoin F ({a} : Set L)
    have hmul : Module.finrank F E * Module.finrank E L = Module.finrank F L :=
      Module.finrank_mul_finrank F E L
    have hE : Module.finrank F E = (minpoly F a).natDegree :=
      IntermediateField.adjoin.finrank ha_int
    exact ⟨Module.finrank E L, by rw [← hE, hmul]⟩
  · let E := IntermediateField.adjoin F ({a} : Set L)
    let pb := IntermediateField.adjoin.powerBasis ha_int
    have hgen_val : (pb.gen : L) = a := by
      rw [IntermediateField.adjoin.powerBasis_gen ha_int]
      rfl
    have hmin_eq : minpoly F pb.gen = minpoly F a := by
      have h := minpoly.algHom_eq E.val E.val.injective pb.gen
      simpa [hgen_val] using h.symm
    have hchar_E : (Algebra.lmul F E pb.gen).charpoly = minpoly F a := by
      rw [← LinearMap.charpoly_toMatrix (Algebra.lmul F E pb.gen) pb.basis]
      have hmat : LinearMap.toMatrix pb.basis pb.basis (Algebra.lmul F E pb.gen) =
          Algebra.leftMulMatrix pb.basis pb.gen := by
        ext i j
        simp only [LinearMap.toMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul]
        rfl
      rw [hmat, charpoly_leftMulMatrix pb, hmin_eq]
    have hE : Module.finrank F E = (minpoly F a).natDegree :=
      IntermediateField.adjoin.finrank ha_int
    have hmul : (minpoly F a).natDegree * Module.finrank E L = Module.finrank F L := by
      rw [← hE, Module.finrank_mul_finrank F E L]
    have hdeg_pos : 0 < (minpoly F a).natDegree := minpoly.natDegree_pos ha_int
    have hd_eq : Module.finrank F L / (minpoly F a).natDegree = Module.finrank E L := by
      rw [← hmul, Nat.mul_div_cancel_left _ hdeg_pos]
    rw [hd_eq]
    let d := Module.finrank E L
    let bL : Module.Basis (Fin d) E L := Module.finBasis E L
    let e : L ≃ₗ[F] (Fin d → E) := bL.equivFun.restrictScalars F
    have hconj : e.conj (Algebra.lmul F L a) =
        piEndMap (fun _ : Fin d => E) (fun _ : Fin d => Algebra.lmul F E pb.gen) := by
      apply LinearMap.ext
      intro v
      funext i
      change bL.equivFun (a * bL.equivFun.symm v) i = pb.gen * v i
      have hsmul : a * bL.equivFun.symm v = pb.gen • bL.equivFun.symm v := by
        change a * bL.equivFun.symm v = (pb.gen : L) * bL.equivFun.symm v
        rw [hgen_val]
      rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, bL.equivFun.apply_symm_apply]
    rw [← e.charpoly_conj, hconj, charpoly_piEndMap, hchar_E, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

end FieldExtension

-- ============================================================================
-- Section 3. Graded Prime-Power Quotient Filtration on `𝓞 K ⧸ 𝔭 ^ k`
-- ============================================================================

section GradedFiltration

variable {K : Type*} [Field K] [NumberField K]

/-- Canonical `ZMod p`-algebra structure on `𝓞 K ⧸ I` whenever `(p : 𝓞 K) ∈ I`. -/
@[instance_reducible]
private noncomputable def zmodAlgebraOfMem {p : ℕ} (I : Ideal (𝓞 K))
    (hpI : (p : 𝓞 K) ∈ I) : Algebra (ZMod p) (𝓞 K ⧸ I) :=
  have hp0 : ((p : ℕ) : 𝓞 K ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact hpI
  have hdvd : ringChar (𝓞 K ⧸ I) ∣ p := ringChar.dvd hp0
  ZMod.algebra' (𝓞 K ⧸ I) (ringChar (𝓞 K ⧸ I)) hdvd

/-- Any `AddMonoidHom` between `ZMod p`-modules is automatically `ZMod p`-linear. -/
private def addMonoidHomToZModLinearMap {p : ℕ} [NeZero p] {M N : Type*}
    [AddCommGroup M] [Module (ZMod p) M] [AddCommGroup N] [Module (ZMod p) N]
    (f : M →+ N) : M →ₗ[ZMod p] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    simp [Nat.cast_smul_eq_nsmul]

private lemma zsmul_eq_intCast_zmod_smul {p : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (z : ℤ) (x : R) : z • x = (z : ZMod p) • x := by
  rw [zsmul_eq_mul, Algebra.smul_def, map_intCast]

private lemma finiteDimensional_zmod_quotient {p : ℕ} [Fact p.Prime] (I : Ideal (𝓞 K))
    (hpI : (p : 𝓞 K) ∈ I) :
    let _ : Algebra (ZMod p) (𝓞 K ⧸ I) := zmodAlgebraOfMem I hpI
    FiniteDimensional (ZMod p) (𝓞 K ⧸ I) := by
  let _ : Algebra (ZMod p) (𝓞 K ⧸ I) := zmodAlgebraOfMem I hpI
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  refine Module.Finite.of_fg_top ?_
  rw [Submodule.fg_iff_exists_fin_generating_family]
  let n := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  let eIdx := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  refine ⟨n, fun i => Ideal.Quotient.mk I (b (eIdx.symm i)), ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : y = ∑ j, (b.repr y j) • b j := (b.sum_repr y).symm
  rw [hy, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_zsmul, zsmul_eq_intCast_zmod_smul (p := p)]
  have hmem : Ideal.Quotient.mk I (b j) ∈
      Submodule.span (ZMod p) (Set.range fun i => Ideal.Quotient.mk I (b (eIdx.symm i))) :=
    Submodule.subset_span ⟨eIdx j, by simp⟩
  exact Submodule.smul_mem _ _ hmem

/-- Graded filtration lemma: for `𝔭` prime above `p` and `(p : 𝓞 K) ∈ 𝔭 ^ k`,
`(Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭 ^ k) α).charpoly =
 (Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭) α).charpoly ^ k`. -/
private lemma charpoly_lmul_quotient_prime_pow {p : ℕ} [Fact p.Prime]
    (𝔭 : Ideal (𝓞 K)) [h𝔭 : 𝔭.IsPrime] (h𝔭0 : 𝔭 ≠ ⊥) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭)
    (k : ℕ) (hpk : (p : 𝓞 K) ∈ 𝔭 ^ k) (α : 𝓞 K) :
    let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭 ^ k) := zmodAlgebraOfMem (𝔭 ^ k) hpk
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭 ^ k) :=
      finiteDimensional_zmod_quotient (𝔭 ^ k) hpk
    let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭) := zmodAlgebraOfMem 𝔭 hp𝔭
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭) :=
      finiteDimensional_zmod_quotient 𝔭 hp𝔭
    (Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭 ^ k) (Ideal.Quotient.mk (𝔭 ^ k) α)).charpoly =
      (Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭) (Ideal.Quotient.mk 𝔭 α)).charpoly ^ k := by
  let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭) := zmodAlgebraOfMem 𝔭 hp𝔭
  let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭) := finiteDimensional_zmod_quotient 𝔭 hp𝔭
  induction k with
  | zero =>
    dsimp only
    let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭 ^ 0) := zmodAlgebraOfMem (𝔭 ^ 0) hpk
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭 ^ 0) :=
      finiteDimensional_zmod_quotient (𝔭 ^ 0) hpk
    have hsub : Subsingleton (𝓞 K ⧸ 𝔭 ^ 0) :=
      Ideal.Quotient.subsingleton_iff.mpr (by rw [pow_zero, Ideal.one_eq_top])
    let b : Module.Basis Empty (ZMod p) (𝓞 K ⧸ 𝔭 ^ 0) :=
      Module.Basis.mk (v := Empty.elim) linearIndependent_empty_type (by
        intro v _
        rw [Subsingleton.elim v 0]
        exact Submodule.zero_mem _)
    rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly_isEmpty, pow_zero]
  | succ k ih =>
    dsimp only
    let I := 𝔭 ^ (k + 1)
    let J := 𝔭 ^ k
    have hIJ : I ≤ J := Ideal.pow_le_pow_right (Nat.le_succ k)
    have hpk' : (p : 𝓞 K) ∈ J := hIJ hpk
    let _ : Algebra (ZMod p) (𝓞 K ⧸ I) := zmodAlgebraOfMem I hpk
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ I) := finiteDimensional_zmod_quotient I hpk
    let _ : Algebra (ZMod p) (𝓞 K ⧸ J) := zmodAlgebraOfMem J hpk'
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ J) := finiteDimensional_zmod_quotient J hpk'
    let T : (𝓞 K ⧸ I) →ₗ[ZMod p] (𝓞 K ⧸ I) :=
      Algebra.lmul (ZMod p) (𝓞 K ⧸ I) (Ideal.Quotient.mk I α)
    let W_id : Ideal (𝓞 K ⧸ I) := J.map (Ideal.Quotient.mk I)
    let W : Submodule (ZMod p) (𝓞 K ⧸ I) := W_id.restrictScalars (ZMod p)
    have hW : W ≤ W.comap T := by
      intro x hx
      exact W_id.mul_mem_left (Ideal.Quotient.mk I α) hx
    have hsplit : T.charpoly = (T.restrict hW).charpoly * (W.mapQ W T hW).charpoly :=
      charpoly_eq_mul_of_invariant W T hW
    -- Part 1: `(𝓞 K ⧸ I) ⧸ W ≃ₗ[ZMod p] 𝓞 K ⧸ J` intertwining `mapQ` with `lmul α` on `𝓞 K ⧸ J`
    let fRing : (𝓞 K ⧸ I) →+* (𝓞 K ⧸ J) := Ideal.Quotient.factor hIJ
    let fL : (𝓞 K ⧸ I) →ₗ[ZMod p] (𝓞 K ⧸ J) :=
      addMonoidHomToZModLinearMap fRing.toAddMonoidHom
    have hf_surj : Function.Surjective fL := Ideal.Quotient.factor_surjective hIJ
    have hker : LinearMap.ker fL = W := by
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf_mk : fL (Ideal.Quotient.mk I y) = Ideal.Quotient.mk J y :=
        Ideal.Quotient.factor_mk hIJ y
      rw [LinearMap.mem_ker, hf_mk, Ideal.Quotient.eq_zero_iff_mem]
      constructor
      · intro hy
        exact Ideal.mem_map_of_mem _ hy
      · intro hy
        change Ideal.Quotient.mk I y ∈ J.map (Ideal.Quotient.mk I) at hy
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨z, hzJ, hzy⟩ := hy
        have hsub : y - z ∈ I := Ideal.Quotient.eq.mp hzy.symm
        have : y = (y - z) + z := by ring
        rw [this]
        exact J.add_mem (hIJ hsub) hzJ
    let eQ : ((𝓞 K ⧸ I) ⧸ W) ≃ₗ[ZMod p] (𝓞 K ⧸ J) :=
      (Submodule.quotEquivOfEq W (LinearMap.ker fL) hker.symm).trans
        (fL.quotKerEquivOfSurjective hf_surj)
    have heQ_apply : ∀ y : 𝓞 K, eQ (W.mkQ (Ideal.Quotient.mk I y)) = Ideal.Quotient.mk J y :=
      fun _ => rfl
    have hQ_conj : eQ.conj (W.mapQ W T hW) =
        Algebra.lmul (ZMod p) (𝓞 K ⧸ J) (Ideal.Quotient.mk J α) := by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hsymm : eQ.symm (Ideal.Quotient.mk J y) = W.mkQ (Ideal.Quotient.mk I y) := by
        rw [LinearEquiv.symm_apply_eq, heQ_apply]
      change eQ (W.mapQ W T hW (eQ.symm (Ideal.Quotient.mk J y))) =
        Ideal.Quotient.mk J α * Ideal.Quotient.mk J y
      rw [hsymm, Submodule.mkQ_apply, Submodule.mapQ_apply]
      change eQ (W.mkQ (Ideal.Quotient.mk I α * Ideal.Quotient.mk I y)) =
        Ideal.Quotient.mk J α * Ideal.Quotient.mk J y
      rw [← map_mul, heQ_apply, map_mul]
    have hQ_char : (W.mapQ W T hW).charpoly =
        (Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭) (Ideal.Quotient.mk 𝔭 α)).charpoly ^ k := by
      rw [← eQ.charpoly_conj, hQ_conj]
      exact ih hpk'
    -- Part 2: `𝓞 K ⧸ 𝔭 ≃ₗ[ZMod p] W` via multiplication by `a ∈ 𝔭 ^ k \ 𝔭 ^ (k + 1)`
    obtain ⟨a, ha_mem, ha_notMem⟩ :=
      Ideal.exists_mem_pow_notMem_pow_succ 𝔭 h𝔭0 h𝔭.ne_top k
    let mulAdd : 𝓞 K →+ W :=
      { toFun := fun d => ⟨Ideal.Quotient.mk I (a * d),
          Ideal.mem_map_of_mem _ (J.mul_mem_right d ha_mem)⟩
        map_zero' := by ext; simp
        map_add' := fun d₁ d₂ => by ext; simp [mul_add] }
    have hmulAdd_ker : ∀ d ∈ 𝔭, mulAdd d = 0 := by
      intro d hd
      ext
      change Ideal.Quotient.mk I (a * d) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change a * d ∈ 𝔭 ^ (k + 1)
      rw [pow_succ]
      exact Ideal.mul_mem_mul ha_mem hd
    let φAdd : (𝓞 K ⧸ 𝔭) →+ W :=
      QuotientAddGroup.lift 𝔭.toAddSubgroup mulAdd hmulAdd_ker
    let φ : (𝓞 K ⧸ 𝔭) →ₗ[ZMod p] W := addMonoidHomToZModLinearMap φAdd
    have hφ_apply : ∀ d : 𝓞 K,
        (φ (Ideal.Quotient.mk 𝔭 d) : 𝓞 K ⧸ I) = Ideal.Quotient.mk I (a * d) := fun _ => rfl
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hx' : Ideal.Quotient.mk I (a * d) = 0 := by
        simpa [hφ_apply] using congrArg Subtype.val hx
      rw [Ideal.Quotient.eq_zero_iff_mem] at hx'
      have hd : d ∈ 𝔭 := Ideal.mem_prime_of_mul_mem_pow h𝔭0 ha_notMem hx'
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hd
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      change x ∈ J.map (Ideal.Quotient.mk I) at hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨c, hcJ, rfl⟩ := hx
      obtain ⟨d, e, heI, hde⟩ :=
        Ideal.exists_mul_add_mem_pow_succ h𝔭0 a c ha_mem ha_notMem hcJ
      refine ⟨Ideal.Quotient.mk 𝔭 d, ?_⟩
      ext
      rw [hφ_apply, Ideal.Quotient.eq]
      have hsub : a * d - c = -e := by
        rw [← hde]
        ring
      rw [hsub]
      exact I.neg_mem heI
    let eW : (𝓞 K ⧸ 𝔭) ≃ₗ[ZMod p] W := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    have hW_conj : eW.conj (Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭) (Ideal.Quotient.mk 𝔭 α)) =
        T.restrict hW := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hφ_surj ⟨x, hx⟩
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hxy : (⟨x, hx⟩ : W) = eW (Ideal.Quotient.mk 𝔭 d) := hy.symm
      rw [hxy]
      ext
      change (eW (Ideal.Quotient.mk 𝔭 α * eW.symm (eW (Ideal.Quotient.mk 𝔭 d))) : 𝓞 K ⧸ I) =
        Ideal.Quotient.mk I α * (eW (Ideal.Quotient.mk 𝔭 d) : 𝓞 K ⧸ I)
      rw [eW.symm_apply_apply]
      change (φ (Ideal.Quotient.mk 𝔭 α * Ideal.Quotient.mk 𝔭 d) : 𝓞 K ⧸ I) =
        Ideal.Quotient.mk I α * (φ (Ideal.Quotient.mk 𝔭 d) : 𝓞 K ⧸ I)
      rw [← map_mul, hφ_apply, hφ_apply, ← map_mul]
      congr 1
      ring
    have hW_char : (T.restrict hW).charpoly =
        (Algebra.lmul (ZMod p) (𝓞 K ⧸ 𝔭) (Ideal.Quotient.mk 𝔭 α)).charpoly := by
      rw [← hW_conj, eW.charpoly_conj]
    change T.charpoly = _
    rw [hsplit, hW_char, hQ_char, pow_succ']

end GradedFiltration

-- ============================================================================
-- Section 4. Mod-`p` Reduction & Universal Graded Charpoly Factorization
-- ============================================================================

section MainTheorems

variable {K : Type*} [Field K] [NumberField K]

/-- Reducing `(Algebra.lmul ℤ (𝓞 K) α).charpoly` modulo `p` equals the characteristic
polynomial of multiplication by `α` on the finite-dimensional `𝔽_p`-algebra `𝓞 K ⧸ p 𝓞 K`. -/
private lemma charpoly_lmul_map_zmod_eq_quotient {p : ℕ} [Fact p.Prime] (α : 𝓞 K) :
    let I := Ideal.span {(p : 𝓞 K)}
    have hpI : (p : 𝓞 K) ∈ I := Ideal.subset_span (Set.mem_singleton _)
    let _ : Algebra (ZMod p) (𝓞 K ⧸ I) := zmodAlgebraOfMem I hpI
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ I) := finiteDimensional_zmod_quotient I hpI
    ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) =
      (Algebra.lmul (ZMod p) (𝓞 K ⧸ I) (Ideal.Quotient.mk I α)).charpoly := by
  intro I hpI
  dsimp only
  let _ : Algebra (ZMod p) (𝓞 K ⧸ I) := zmodAlgebraOfMem I hpI
  let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ I) := finiteDimensional_zmod_quotient I hpI
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Module.Basis ι ℤ (𝓞 K) := Module.Free.chooseBasis ℤ (𝓞 K)
  have hlin : LinearIndependent (ZMod p) (fun i : ι => Ideal.Quotient.mk I (b i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose gz hgz using fun j => ZMod.intCast_surjective (g j)
    have hsum_mem : (∑ j : ι, gz j • b j) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have hterm : ∀ j : ι, Ideal.Quotient.mk I (gz j • b j) =
          g j • Ideal.Quotient.mk I (b j) := by
        intro j
        rw [map_zsmul, zsmul_eq_intCast_zmod_smul (p := p), hgz j]
      simp_rw [hterm]
      exact hg
    rw [Ideal.mem_span_singleton] at hsum_mem
    obtain ⟨y, hy⟩ := hsum_mem
    have hy' : (∑ j : ι, gz j • b j) = ∑ j : ι, ((p : ℤ) * b.repr y j) • b j := by
      rw [hy]
      have hyb : y = ∑ j : ι, (b.repr y j) • b j := (b.sum_repr y).symm
      conv_lhs => rw [hyb]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    have hcoeff : gz i = (p : ℤ) * b.repr y i := by
      have hzero : ∑ j : ι, (gz j - (p : ℤ) * b.repr y j) • b j = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, hy', sub_self]
      have hdiff := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j => gz j - (p : ℤ) * b.repr y j) hzero i
      exact sub_eq_zero.mp hdiff
    rw [← hgz i, hcoeff, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have hspan : ⊤ ≤ Submodule.span (ZMod p) (Set.range fun i : ι => Ideal.Quotient.mk I (b i)) := by
    intro x _
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y = ∑ j : ι, (b.repr y j) • b j := (b.sum_repr y).symm
    rw [hy, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_zsmul, zsmul_eq_intCast_zmod_smul (p := p)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bMod : Module.Basis ι (ZMod p) (𝓞 K ⧸ I) := Module.Basis.mk hlin hspan
  have hbMod_apply : ∀ i : ι, bMod i = Ideal.Quotient.mk I (b i) := fun i =>
    Module.Basis.mk_apply hlin hspan i
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ (𝓞 K) α) b,
    ← LinearMap.charpoly_toMatrix (Algebra.lmul (ZMod p) (𝓞 K ⧸ I) (Ideal.Quotient.mk I α)) bMod,
    ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
  change (b.repr (α * b j) i : ZMod p) =
    bMod.repr (Ideal.Quotient.mk I α * bMod j) i
  rw [hbMod_apply]
  have hmul_repr : α * b j = ∑ k : ι, (b.repr (α * b j) k) • b k := (b.sum_repr (α * b j)).symm
  have hmod : Ideal.Quotient.mk I α * Ideal.Quotient.mk I (b j) =
      ∑ k : ι, ((b.repr (α * b j) k : ZMod p)) • bMod k := by
    rw [← map_mul]
    conv_lhs => rw [hmul_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, zsmul_eq_intCast_zmod_smul (p := p), hbMod_apply]
  have hsum_eq : ∑ k : ι, (bMod.repr (Ideal.Quotient.mk I α * Ideal.Quotient.mk I (b j)) k -
      (b.repr (α * b j) k : ZMod p)) • bMod k = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, bMod.sum_repr, ← hmod, sub_self]
  have hdiff := Fintype.linearIndependent_iff.mp bMod.linearIndependent _ hsum_eq i
  exact (sub_eq_zero.mp hdiff).symm

/-- For every prime ideal `𝔭 ∣ p 𝓞 K`, `[𝓞 K ⧸ 𝔭 : 𝔽_p] = 𝔭.inertiaDeg ℤ`. -/
private lemma finrank_zmod_quotient_prime {p : ℕ} [hp : Fact p.Prime]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] [𝔭.LiesOver (Ideal.span {(p : ℤ)})]
    (hp𝔭 : (p : 𝓞 K) ∈ 𝔭) :
    let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭) := zmodAlgebraOfMem 𝔭 hp𝔭
    Module.finrank (ZMod p) (𝓞 K ⧸ 𝔭) = 𝔭.inertiaDeg ℤ := by
  let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭) := zmodAlgebraOfMem 𝔭 hp𝔭
  let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭) := finiteDimensional_zmod_quotient 𝔭 hp𝔭
  have h1 : p ^ 𝔭.inertiaDeg ℤ = Ideal.absNorm 𝔭 := Ideal.pow_inertiaDeg p 𝔭
  have h2 : Ideal.absNorm 𝔭 = Nat.card (𝓞 K ⧸ 𝔭) := Ideal.absNorm_eq_natCard 𝔭
  have h3 : Nat.card (𝓞 K ⧸ 𝔭) =
      (Nat.card (ZMod p)) ^ Module.finrank (ZMod p) (𝓞 K ⧸ 𝔭) :=
    Module.natCard_eq_pow_finrank
  have h4 : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hpow : p ^ Module.finrank (ZMod p) (𝓞 K ⧸ 𝔭) = p ^ 𝔭.inertiaDeg ℤ := by
    rw [h1, h2, h3, h4]
  exact Nat.pow_right_injective hp.out.one_lt hpow

/-- **Paper #15, Proposition 3.2 (`prop:luts`, Equation `(eq:graded-charpoly)`) — Zero Index
Assumption:** For every number field `K`, every rational prime `p`, and EVERY algebraic integer
`α : 𝓞 K` (even when `p ∣ [𝓞 K : ℤ[α]]`!), letting `P` be the finite set of prime ideals of `𝓞 K`
dividing `p 𝓞 K`, there exist monic irreducible polynomials `q 𝔭 ∈ (ZMod p)[X]` of degree
`d_𝔭 ∣ f_𝔭` (with `q 𝔭` vanishing at `c mod p` iff `α - c ∈ 𝔭`) such that
`((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) = ∏ 𝔭 ∈ P, (q 𝔭) ^ (e_𝔭 * (f_𝔭 / d_𝔭))`. -/
theorem charpoly_map_zmod_eq_prod_prime_factors
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (α : 𝓞 K) :
    let P : Finset (Ideal (𝓞 K)) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
    ∃ q : Ideal (𝓞 K) → Polynomial (ZMod p),
      (∀ 𝔭 ∈ P,
        (q 𝔭).Monic ∧
        Irreducible (q 𝔭) ∧
        (q 𝔭).natDegree ∣ 𝔭.inertiaDeg ℤ ∧
        (∀ c : ℤ, (q 𝔭).eval (c : ZMod p) = 0 ↔ α - (c : 𝓞 K) ∈ 𝔭)) ∧
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) =
        ∏ 𝔭 ∈ P, (q 𝔭) ^ (𝔭.ramificationIdx ℤ * (𝔭.inertiaDeg ℤ / (q 𝔭).natDegree)) := by
  intro P
  let Ip : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hp_ne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hIp0 : Ip ≠ ⊥ := by simp [Ip, hp_ne]
  have hIp_map : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ip := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hpIp : (p : 𝓞 K) ∈ Ip := Ideal.subset_span (Set.mem_singleton _)
  have hpMax : (Ideal.span {(p : ℤ)}).IsMaximal := by
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    exact ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime).isMaximal
      (by simpa using hprime.ne_zero)
  -- Establish prime/maximal/LiesOver/ramification properties for every `𝔭 ∈ P`
  have hP_prime : ∀ 𝔭 ∈ P, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔭.IsMaximal ∧
      (p : 𝓞 K) ∈ 𝔭 ∧ 𝔭.LiesOver (Ideal.span {(p : ℤ)}) ∧
      (normalizedFactors Ip).count 𝔭 = 𝔭.ramificationIdx ℤ ∧
      (p : 𝓞 K) ∈ 𝔭 ^ 𝔭.ramificationIdx ℤ := by
    intro 𝔭 h𝔭P
    have hmem : 𝔭 ∈ normalizedFactors Ip := Multiset.mem_toFinset.mp h𝔭P
    have hpr : Prime 𝔭 := prime_of_normalized_factor 𝔭 hmem
    have hIsPrime : 𝔭.IsPrime := Ideal.isPrime_of_prime hpr
    have hne : 𝔭 ≠ ⊥ := hpr.ne_zero
    have hMax : 𝔭.IsMaximal := hIsPrime.isMaximal hne
    have hdvd : 𝔭 ∣ Ip := dvd_of_mem_normalizedFactors hmem
    have hle : Ip ≤ 𝔭 := Ideal.le_of_dvd hdvd
    have hpmem : (p : 𝓞 K) ∈ 𝔭 := hle hpIp
    have hover : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := by
      constructor
      have hsub : Ideal.span {(p : ℤ)} ≤ 𝔭.under ℤ := by
        rw [Ideal.span_singleton_le_iff_mem]
        change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ 𝔭
        simpa using hpmem
      have hne_top : 𝔭.under ℤ ≠ ⊤ := by
        intro htop
        have h1 : (1 : ℤ) ∈ 𝔭.under ℤ := htop ▸ Submodule.mem_top
        have : (1 : 𝓞 K) ∈ 𝔭 := by simpa using h1
        exact hIsPrime.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 this isUnit_one)
      exact hpMax.eq_of_le hne_top hsub
    have hram : (normalizedFactors Ip).count 𝔭 = 𝔭.ramificationIdx ℤ := by
      have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
        (p := Ideal.span {(p : ℤ)}) (q := 𝔭) (by rwa [hIp_map])
      rw [hIp_map] at h
      exact h.symm
    have hpow_dvd : 𝔭 ^ 𝔭.ramificationIdx ℤ ∣ Ip := by
      rw [← hram]
      have hle_m : Multiset.replicate ((normalizedFactors Ip).count 𝔭) 𝔭 ≤ normalizedFactors Ip :=
        Multiset.le_iff_count.mpr fun a => by
          by_cases ha : 𝔭 = a
          · subst ha; simp
          · simp [Multiset.count_replicate, ha]
      have hprod_dvd : (Multiset.replicate ((normalizedFactors Ip).count 𝔭) 𝔭).prod ∣
          (normalizedFactors Ip).prod := Multiset.prod_dvd_prod_of_le hle_m
      rwa [Multiset.prod_replicate, Ideal.prod_normalizedFactors_eq_self hIp0] at hprod_dvd
    have hpmem_pow : (p : 𝓞 K) ∈ 𝔭 ^ 𝔭.ramificationIdx ℤ :=
      (Ideal.le_of_dvd hpow_dvd) hpIp
    exact ⟨hIsPrime, hne, hMax, hpmem, hover, hram, hpmem_pow⟩
  -- Define `q 𝔭` as the `ZMod p`-minimal polynomial of `Ideal.Quotient.mk 𝔭 α`
  let q : Ideal (𝓞 K) → Polynomial (ZMod p) := fun 𝔭 =>
    if h : 𝔭 ∈ P then
      letI : Algebra (ZMod p) (𝓞 K ⧸ 𝔭) := zmodAlgebraOfMem 𝔭 (hP_prime 𝔭 h).2.2.2.1
      minpoly (ZMod p) (Ideal.Quotient.mk 𝔭 α)
    else 1
  refine ⟨q, ?_, ?_⟩
  · -- Verify monicity, irreducibility, degree divisibility, and exact root characterization
    intro 𝔭 h𝔭P
    obtain ⟨hIsPrime, _, hMax, hpmem, hover, _, _⟩ := hP_prime 𝔭 h𝔭P
    let _ : 𝔭.IsPrime := hIsPrime
    let _ : 𝔭.IsMaximal := hMax
    let _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := hover
    let _ : Field (𝓞 K ⧸ 𝔭) := Ideal.Quotient.field 𝔭
    let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭) := zmodAlgebraOfMem 𝔭 hpmem
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭) := finiteDimensional_zmod_quotient 𝔭 hpmem
    have hq_def : q 𝔭 = minpoly (ZMod p) (Ideal.Quotient.mk 𝔭 α) := dite_eq_left h𝔭P
    obtain ⟨hmon, hirr, hdvd, _⟩ :=
      charpoly_lmul_eq_minpoly_pow (F := ZMod p) (L := 𝓞 K ⧸ 𝔭) (Ideal.Quotient.mk 𝔭 α)
    have hfin : Module.finrank (ZMod p) (𝓞 K ⧸ 𝔭) = 𝔭.inertiaDeg ℤ :=
      finrank_zmod_quotient_prime 𝔭 hpmem
    rw [hq_def]
    refine ⟨hmon, hirr, hfin ▸ hdvd, ?_⟩
    intro c
    have hcast : algebraMap (ZMod p) (𝓞 K ⧸ 𝔭) (c : ZMod p) =
        Ideal.Quotient.mk 𝔭 (c : 𝓞 K) := by
      rw [map_intCast, map_intCast]
    constructor
    · intro hev
      have hdvd_lin : X - C (c : ZMod p) ∣ minpoly (ZMod p) (Ideal.Quotient.mk 𝔭 α) :=
        Polynomial.dvd_iff_isRoot.mpr hev
      have hlin_irr : Irreducible (X - C (c : ZMod p)) := Polynomial.irreducible_X_sub_C _
      obtain ⟨u, hu⟩ := hdvd_lin
      have hu_unit : IsUnit u := (hirr.isUnit_or_isUnit hu).resolve_left hlin_irr.not_isUnit
      have hu_eq : u = 1 := by
        have hlc := congrArg Polynomial.leadingCoeff hu
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (Polynomial.monic_X_sub_C _).leadingCoeff, one_mul] at hlc
        have hdeg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.leadingCoeff_C] at hlc
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, ← hlc, map_one]
      have hmin_lin : minpoly (ZMod p) (Ideal.Quotient.mk 𝔭 α) = X - C (c : ZMod p) := by
        rw [hu, hu_eq, mul_one]
      have haev : Polynomial.aeval (Ideal.Quotient.mk 𝔭 α) (X - C (c : ZMod p)) = 0 := by
        rw [← hmin_lin]
        exact minpoly.aeval (ZMod p) _
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hcast, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem] at haev
      exact haev
    · intro hmem
      have hmk_eq : Ideal.Quotient.mk 𝔭 α = algebraMap (ZMod p) (𝓞 K ⧸ 𝔭) (c : ZMod p) := by
        rw [hcast, Ideal.Quotient.eq]
        exact hmem
      rw [hmk_eq, minpoly.eq_X_sub_C]
      simp
  · -- Prove the CRT + graded-filtration charpoly product identity
    let _ : Algebra (ZMod p) (𝓞 K ⧸ Ip) := zmodAlgebraOfMem Ip hpIp
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ Ip) := finiteDimensional_zmod_quotient Ip hpIp
    rw [charpoly_lmul_map_zmod_eq_quotient α]
    -- `Ip = ⨅ 𝔭 : P, 𝔭 ^ e_𝔭` with pairwise coprime factors
    have hprod_eq : Ip = ∏ 𝔭 ∈ P, 𝔭 ^ 𝔭.ramificationIdx ℤ := by
      have h1 : (normalizedFactors Ip).prod = Ip := Ideal.prod_normalizedFactors_eq_self hIp0
      rw [← h1, Finset.prod_multiset_count]
      refine Finset.prod_congr rfl fun 𝔭 h𝔭P => ?_
      rw [(hP_prime 𝔭 h𝔭P).2.2.2.2.2.1]
    have hpair_set : (P : Set (Ideal (𝓞 K))).Pairwise
        (Function.onFun IsCoprime (fun 𝔭 => 𝔭 ^ 𝔭.ramificationIdx ℤ)) := by
      intro 𝔭₁ h₁ 𝔭₂ h₂ h12
      have hM₁ : 𝔭₁.IsMaximal := (hP_prime 𝔭₁ h₁).2.2.1
      have hM₂ : 𝔭₂.IsMaximal := (hP_prime 𝔭₂ h₂).2.2.1
      have hcop : IsCoprime 𝔭₁ 𝔭₂ :=
        Ideal.isCoprime_iff_sup_eq.mpr (hM₁.coprime_of_ne hM₂ h12)
      exact (hcop.pow_left).pow_right
    have hpair : Pairwise (Function.onFun IsCoprime
        (fun 𝔭 : P => 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ)) :=
      fun 𝔭₁ 𝔭₂ hne => hpair_set 𝔭₁.2 𝔭₂.2 (fun h => hne (Subtype.ext h))
    have hIp_inf : Ip = ⨅ 𝔭 : P, 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ := by
      rw [hprod_eq, Ideal.prod_eq_iInf_of_pairwise_isCoprime hpair_set, iInf_subtype]
    -- Build the CRT `ZMod p`-linear equivalence
    let _ : ∀ 𝔭 : P, Algebra (ZMod p) (𝓞 K ⧸ 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) :=
      fun 𝔭 => zmodAlgebraOfMem _ (hP_prime 𝔭.1 𝔭.2).2.2.2.2.2.2
    let _ : ∀ 𝔭 : P, FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) :=
      fun 𝔭 => finiteDimensional_zmod_quotient _ (hP_prime 𝔭.1 𝔭.2).2.2.2.2.2.2
    let eRing : (𝓞 K ⧸ Ip) ≃+* (∀ 𝔭 : P, 𝓞 K ⧸ 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) :=
      (Ideal.quotEquivOfEq hIp_inf).trans
        (Ideal.quotientInfRingEquivPiQuotient (fun 𝔭 : P => 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) hpair)
    let eLin : (𝓞 K ⧸ Ip) ≃ₗ[ZMod p] (∀ 𝔭 : P, 𝓞 K ⧸ 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) :=
      { addMonoidHomToZModLinearMap eRing.toAddMonoidHom with
        invFun := eRing.symm
        left_inv := eRing.left_inv
        right_inv := eRing.right_inv }
    have heLin_mk : ∀ x : 𝓞 K, ∀ 𝔭 : P,
        eLin (Ideal.Quotient.mk Ip x) 𝔭 = Ideal.Quotient.mk (𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) x :=
      fun _ _ => rfl
    have hconj : eLin.conj (Algebra.lmul (ZMod p) (𝓞 K ⧸ Ip) (Ideal.Quotient.mk Ip α)) =
        piEndMap (fun 𝔭 : P => 𝓞 K ⧸ 𝔭.1 ^ 𝔭.1.ramificationIdx ℤ)
          (fun 𝔭 : P => Algebra.lmul (ZMod p) _
            (Ideal.Quotient.mk (𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) α)) := by
      apply LinearMap.ext
      intro v
      funext 𝔭
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (eLin.symm v)
      have hv : v = eLin (Ideal.Quotient.mk Ip y) := by
        rw [hy, eLin.apply_symm_apply]
      rw [hv]
      change eLin (Ideal.Quotient.mk Ip α * eLin.symm (eLin (Ideal.Quotient.mk Ip y))) 𝔭 =
        Ideal.Quotient.mk (𝔭.1 ^ 𝔭.1.ramificationIdx ℤ) α * eLin (Ideal.Quotient.mk Ip y) 𝔭
      rw [eLin.symm_apply_apply, ← map_mul, heLin_mk, heLin_mk, map_mul]
    rw [← eLin.charpoly_conj, hconj, charpoly_piEndMap, ← Finset.prod_coe_sort P]
    refine Finset.prod_congr rfl fun 𝔭 _ => ?_
    obtain ⟨hIsPrime, hne, hMax, hpmem, hover, _, hpmem_pow⟩ := hP_prime 𝔭.1 𝔭.2
    let _ : 𝔭.1.IsPrime := hIsPrime
    let _ : 𝔭.1.IsMaximal := hMax
    let _ : 𝔭.1.LiesOver (Ideal.span {(p : ℤ)}) := hover
    let _ : Field (𝓞 K ⧸ 𝔭.1) := Ideal.Quotient.field 𝔭.1
    let _ : Algebra (ZMod p) (𝓞 K ⧸ 𝔭.1) := zmodAlgebraOfMem 𝔭.1 hpmem
    let _ : FiniteDimensional (ZMod p) (𝓞 K ⧸ 𝔭.1) := finiteDimensional_zmod_quotient 𝔭.1 hpmem
    have hpow_char :=
      charpoly_lmul_quotient_prime_pow 𝔭.1 hne hpmem (𝔭.1.ramificationIdx ℤ) hpmem_pow α
    have hfield_char :=
      (charpoly_lmul_eq_minpoly_pow (F := ZMod p) (L := 𝓞 K ⧸ 𝔭.1)
        (Ideal.Quotient.mk 𝔭.1 α)).2.2.2
    have hfin := finrank_zmod_quotient_prime 𝔭.1 hpmem
    have hq_def : q 𝔭.1 = minpoly (ZMod p) (Ideal.Quotient.mk 𝔭.1 α) := dite_eq_left 𝔭.2
    rw [hpow_char, hfield_char, hfin, ← hq_def, ← pow_mul, mul_comm]

-- ============================================================================
-- Section 5. Inert Prime Specialization & Track A Prime-Degree Irreducibility
-- ============================================================================

/-- **Inert Prime Graded Charpoly Law (Zero Index Assumption):** If `p` is inert in `𝓞 K`
(i.e. `Ideal.span {(p : 𝓞 K)}` is prime), then for EVERY `α : 𝓞 K`, `f_α mod p` is a pure
power of a single monic irreducible `q ∈ (ZMod p)[X]` of degree dividing `[K : ℚ]`. -/
theorem charpoly_map_zmod_of_inert_prime
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime]
    (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime) (α : 𝓞 K) :
    ∃ q : Polynomial (ZMod p),
      q.Monic ∧
      Irreducible q ∧
      q.natDegree ∣ Module.finrank ℚ K ∧
      (∀ c : ℤ, q.eval (c : ZMod p) = 0 ↔ (p : 𝓞 K) ∣ α - (c : 𝓞 K)) ∧
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) =
        q ^ (Module.finrank ℚ K / q.natDegree) := by
  let Ip : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hp_ne : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hIp0 : Ip ≠ ⊥ := by simp [Ip, hp_ne]
  have hIp_prime : Prime Ip := Ideal.prime_of_isPrime hIp0 hinert
  have hnf : normalizedFactors Ip = {Ip} := by
    rw [normalizedFactors_irreducible hIp_prime.irreducible, normalize_eq]
  have hP_eq : (normalizedFactors Ip).toFinset = {Ip} := by
    rw [hnf]
    rfl
  obtain ⟨q, hq_props, hprod⟩ := charpoly_map_zmod_eq_prod_prime_factors K p α
  have hIp_mem : Ip ∈ (normalizedFactors Ip).toFinset := by
    rw [hP_eq]; exact Finset.mem_singleton_self Ip
  obtain ⟨hmon, hirr, hdvd, hev⟩ := hq_props Ip hIp_mem
  have hIp_map : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ip := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hpMax : (Ideal.span {(p : ℤ)}).IsMaximal := by
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    exact ((Ideal.span_singleton_prime hpr.ne_zero).mpr hpr).isMaximal
      (by simpa using hpr.ne_zero)
  have hover : Ip.LiesOver (Ideal.span {(p : ℤ)}) := by
    constructor
    have hsub : Ideal.span {(p : ℤ)} ≤ Ip.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ Ip
      simp [Ip]
    have hne_top : Ip.under ℤ ≠ ⊤ := by
      intro htop
      have h1 : (1 : ℤ) ∈ Ip.under ℤ := htop ▸ Submodule.mem_top
      have : (1 : 𝓞 K) ∈ Ip := by simpa using h1
      exact hinert.ne_top (Ideal.eq_top_of_isUnit_mem Ip this isUnit_one)
    exact hpMax.eq_of_le hne_top hsub
  let _ : Ip.IsPrime := hinert
  let _ : Ip.LiesOver (Ideal.span {(p : ℤ)}) := hover
  have hram : Ip.ramificationIdx ℤ = 1 := by
    have h := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (p := Ideal.span {(p : ℤ)}) (q := Ip) (by rwa [hIp_map])
    rw [hIp_map, hnf] at h
    simpa using h
  have hiner : Ip.inertiaDeg ℤ = Module.finrank ℚ K := by
    have h1 : p ^ Ip.inertiaDeg ℤ = Ideal.absNorm Ip := Ideal.pow_inertiaDeg p Ip
    have h2 : Ideal.absNorm Ip = p ^ Module.finrank ℤ (𝓞 K) := Ideal.absNorm_span_natCast p
    have h3 : Module.finrank ℤ (𝓞 K) = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K
    have hpow : p ^ Ip.inertiaDeg ℤ = p ^ Module.finrank ℚ K := by
      rw [h1, h2, h3]
    exact Nat.pow_right_injective hp.out.one_lt hpow
  refine ⟨q Ip, hmon, hirr, hiner ▸ hdvd, ?_, ?_⟩
  · intro c
    rw [hev c, Ideal.mem_span_singleton]
  · rw [hprod, hP_eq, Finset.prod_singleton, hram, one_mul, hiner]

/-- **Track A Prime-Degree Inert Irreducibility (Zero Index Assumption):** If `p` is inert in
`𝓞 K`, `[K : ℚ]` is prime (e.g. `n = 7` for Paper #15's `AGL_3(2)` septic resolvents `F_7`),
and `α ∉ ℤ + p 𝓞 K` (enforced for every Hunter-minimal vector by Pillar 2's
`two_inert_sublattice_contraction`), then `f_α mod p` is unconditionally irreducible over `ZMod p`. -/
theorem irreducible_charpoly_mod_of_inert_prime_deg
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime)
    (hdeg_prime : (Module.finrank ℚ K).Prime)
    (α : 𝓞 K) (hndvd : ∀ c : ℤ, ¬ ((p : 𝓞 K) ∣ α - (c : 𝓞 K))) :
    Irreducible (((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p))) := by
  obtain ⟨q, hmon, hirr, hdvd, hev, hchar⟩ :=
    charpoly_map_zmod_of_inert_prime K p hinert α
  rcases hdeg_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · exfalso
    have hq_lin : q = X + C (q.coeff 0) := by
      have hdeg_le : q.degree ≤ 1 := by
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero, h1]
        exact le_rfl
      have hlin := Polynomial.eq_X_add_C_of_degree_le_one hdeg_le
      have hlc : q.coeff 1 = 1 := by
        rw [← h1]
        exact hmon.leadingCoeff
      simpa [hlc] using hlin
    obtain ⟨c, hc⟩ := ZMod.intCast_surjective (-q.coeff 0)
    have hroot : q.eval (c : ZMod p) = 0 := by
      rw [hq_lin, hc]
      simp
    exact hndvd c ((hev c).mp hroot)
  · rw [hchar, hself, Nat.div_self hdeg_prime.pos, pow_one]
    exact hirr

-- ============================================================================
-- Section 6. Track B No-Simple-Root Law & Universal Norm-Valuation Barrier
-- ============================================================================

private lemma exists_mem_dvd_of_prime_dvd_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    {π : R} (hπ : Prime π) (s : Finset ι) (f : ι → R)
    (hdvd : π ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, π ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact False.elim (hπ.not_isUnit (isUnit_of_dvd_one hdvd))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hπ.dvd_or_dvd hdvd with hfa | hfs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hfs
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- **Track B No-Simple-Root Law (Zero Index Assumption):** If every prime ideal `𝔭 ∣ p 𝓞 K`
satisfies `2 ≤ e_𝔭 * f_𝔭` (in particular whenever `c_p = 0`, as in Paper #15 Proposition 3.2 at
`p ∈ {3, 5, 7}`), then for EVERY `α : 𝓞 K` and EVERY `r : ZMod p`, `(X - C r)` cannot be a simple
root of `f_α mod p`. -/
theorem no_simple_root_charpoly_mod_of_no_unramified_deg_one
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    (hno_deg1 : ∀ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {(p : 𝓞 K)})).toFinset,
      2 ≤ 𝔭.ramificationIdx ℤ * 𝔭.inertiaDeg ℤ)
    (α : 𝓞 K) (r : ZMod p)
    (hroot : (X - C r) ∣
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p))) :
    (X - C r) ^ 2 ∣
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) := by
  obtain ⟨q, hq_props, hprod⟩ := charpoly_map_zmod_eq_prod_prime_factors K p α
  rw [hprod] at hroot ⊢
  have hprime_lin : Prime (X - C r) := (Polynomial.irreducible_X_sub_C r).prime
  obtain ⟨𝔭, h𝔭P, hdvd_pow⟩ := exists_mem_dvd_of_prime_dvd_prod hprime_lin _ _ hroot
  have hdvd_q : (X - C r) ∣ q 𝔭 := hprime_lin.dvd_of_dvd_pow hdvd_pow
  obtain ⟨hmon, hirr, _, _⟩ := hq_props 𝔭 h𝔭P
  obtain ⟨u, hu⟩ := hdvd_q
  have hu_unit : IsUnit u :=
    (hirr.isUnit_or_isUnit hu).resolve_left (Polynomial.irreducible_X_sub_C r).not_isUnit
  have hu_eq : u = 1 := by
    have hlc := congrArg Polynomial.leadingCoeff hu
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul,
      (Polynomial.monic_X_sub_C r).leadingCoeff, one_mul] at hlc
    have hdeg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.leadingCoeff_C] at hlc
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, ← hlc, map_one]
  have hq_eq : q 𝔭 = X - C r := by rw [hu, hu_eq, mul_one]
  have hdeg1 : (q 𝔭).natDegree = 1 := by rw [hq_eq, Polynomial.natDegree_X_sub_C]
  have hexp : 2 ≤ 𝔭.ramificationIdx ℤ * (𝔭.inertiaDeg ℤ / (q 𝔭).natDegree) := by
    rw [hdeg1, Nat.div_one]
    exact hno_deg1 𝔭 h𝔭P
  have hpow2 : (q 𝔭) ^ 2 ∣
      (q 𝔭) ^ (𝔭.ramificationIdx ℤ * (𝔭.inertiaDeg ℤ / (q 𝔭).natDegree)) :=
    pow_dvd_pow (q 𝔭) hexp
  have hpow2' : (X - C r) ^ 2 ∣
      (q 𝔭) ^ (𝔭.ramificationIdx ℤ * (𝔭.inertiaDeg ℤ / (q 𝔭).natDegree)) := by
    rwa [← hq_eq]
  exact dvd_trans hpow2' (Finset.dvd_prod_of_mem _ h𝔭P)

/-- Exact evaluation identity `f_α(m) = (-1)^[K:ℚ] * N_{K/ℚ}(α - m)` for every `α : 𝓞 K`, `m : ℤ`. -/
private lemma charpoly_lmul_eval_eq_sign_norm (α : 𝓞 K) (m : ℤ) :
    ((Algebra.lmul ℤ (𝓞 K) α).charpoly).eval m =
      (-1 : ℤ) ^ Module.finrank ℚ K * Algebra.norm ℤ (α - (m : 𝓞 K)) := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank K]
  rw [← LinearMap.charpoly_toMatrix (Algebra.lmul ℤ (𝓞 K) α) b, Matrix.eval_charpoly]
  have hmat : Matrix.scalar (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) m -
      LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 K) α) =
      -(LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 K) (α - (m : 𝓞 K)))) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply, LinearMap.toMatrix_apply]
    change Matrix.scalar _ m i j - b.repr (α * b j) i = -(b.repr ((α - (m : 𝓞 K)) * b j) i)
    rw [sub_mul, map_sub, Finsupp.sub_apply]
    have hm : (m : 𝓞 K) * b j = m • b j := by rw [zsmul_eq_mul]
    rw [hm, map_zsmul, b.repr_self, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hmat, Matrix.det_neg, hcard]
  congr 1
  rw [Algebra.norm_apply, LinearMap.det_toMatrix b]

/-- **Paper #15, Proposition 3.2 — Universal Zero-Index Norm-Valuation Barrier:**
If every prime ideal `𝔭 ∣ p 𝓞 K` has residue degree `k ≤ 𝔭.inertiaDeg ℤ`, then for EVERY
algebraic integer `α : 𝓞 K` (with zero index assumption!) and EVERY `m : ℤ`,
`p ∣ f_α(m) → p ^ k ∣ f_α(m)`. -/
theorem pow_min_inertiaDeg_dvd_charpoly_eval
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (k : ℕ)
    (hk : ∀ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {(p : 𝓞 K)})).toFinset,
      k ≤ 𝔭.inertiaDeg ℤ)
    (α : 𝓞 K) (m : ℤ)
    (hdvd : (p : ℤ) ∣ ((Algebra.lmul ℤ (𝓞 K) α).charpoly).eval m) :
    (p : ℤ) ^ k ∣ ((Algebra.lmul ℤ (𝓞 K) α).charpoly).eval m := by
  rw [charpoly_lmul_eval_eq_sign_norm α m] at hdvd ⊢
  have hunit : IsUnit ((-1 : ℤ) ^ Module.finrank ℚ K) := (isUnit_one.neg).pow _
  have hdvd_norm : (p : ℤ) ∣ Algebra.norm ℤ (α - (m : 𝓞 K)) :=
    (hunit.dvd_mul_left).mp hdvd
  have hdvd_abs : p ∣ Ideal.absNorm (Ideal.span {α - (m : 𝓞 K)}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natCast_dvd.mp hdvd_norm
  obtain ⟨𝔭, h𝔭Max, h𝔭Under, h𝔭Dvd⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp.out _ hdvd_abs
  have _ : 𝔭.IsMaximal := h𝔭Max
  have _ : 𝔭.IsPrime := h𝔭Max.isPrime
  have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h𝔭Under.symm⟩
  have hp_mem : (p : 𝓞 K) ∈ 𝔭 := by
    have h1 : (p : ℤ) ∈ 𝔭.under ℤ := by
      rw [h𝔭Under]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 K) (p : ℤ) ∈ 𝔭 at h1
    simpa using h1
  have h𝔭_ne : 𝔭 ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int 𝔭
  have h𝔭_prime : Prime 𝔭 := Ideal.prime_of_isPrime h𝔭_ne inferInstance
  have hIp0 : (Ideal.span {(p : 𝓞 K)}) ≠ ⊥ := by
    simp [Nat.cast_ne_zero.mpr hp.out.ne_zero]
  have h𝔭_dvd_Ip : 𝔭 ∣ Ideal.span {(p : 𝓞 K)} :=
    Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
  have h𝔭_mem_P : 𝔭 ∈ (normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset := by
    rw [Multiset.mem_toFinset]
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hIp0 h𝔭_prime.irreducible
        h𝔭_dvd_Ip
    have hq_eq : q = 𝔭 := associated_iff_eq.mp hq_assoc.symm
    rwa [← hq_eq]
  have hk_le : k ≤ 𝔭.inertiaDeg ℤ := hk 𝔭 h𝔭_mem_P
  have hpk_dvd : p ^ k ∣ Ideal.absNorm (Ideal.span {α - (m : 𝓞 K)}) := by
    calc p ^ k ∣ p ^ 𝔭.inertiaDeg ℤ := pow_dvd_pow p hk_le
      _ = Ideal.absNorm 𝔭 := Ideal.pow_inertiaDeg p 𝔭
      _ ∣ Ideal.absNorm (Ideal.span {α - (m : 𝓞 K)}) :=
        Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h𝔭Dvd)
  rw [Ideal.absNorm_span_singleton] at hpk_dvd
  have hpk_norm : (p : ℤ) ^ k ∣ Algebra.norm ℤ (α - (m : 𝓞 K)) := by
    rw [← Int.natCast_pow]
    exact Int.natCast_dvd.mpr hpk_dvd
  exact dvd_mul_of_dvd_right hpk_norm _

end MainTheorems

end MorpheusMathlib.GradedCharpoly
