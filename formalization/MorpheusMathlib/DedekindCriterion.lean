module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Discriminant
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Tactic.NormNum.Prime
public import MorpheusMathlib.HermiteSylvester
public import MorpheusMathlib.DedekindGalois
public import MorpheusMathlib.Paper15HermiteCerts

/-!
# Dedekind's 1878 `p`-Maximality Criterion, Cramer Discriminant–Index, Stickelberger's Theorem & Paper #15 `NumberField` Discriminants (`Tier F1`)

Proves completely end-to-end over Mathlib4 (`v4.36.0`) canonical types
(`NumberField`, `NumberField.IsTotallyReal`, `NumberField.discr`,
`NumberField.RingOfIntegers.exponent`, `AdjoinRoot`, `Algebra.adjoin`):

1. **Totally Real `AdjoinRoot` Bridge (`isTotallyReal_adjoinRoot_iff_splits_real`,
   `isTotallyReal_adjoinRoot_iff_leadingPrincipalMinors_pos`):**
   Connects Phase 1's Sylvester–Hermite real-root criterion directly to Mathlib4's
   `NumberField.IsTotallyReal (AdjoinRoot (f.map (Int.castRingHom ℚ)))`.
2. **Discriminant–Index Theorem via Cramer's Rule (`polyHermiteMatrix_det_eq_sq_mul_discr`):**
   Proves `(polyHermiteMatrix f n).det = k ^ 2 * NumberField.discr (AdjoinRoot fQ)` with
   `exponent θ ∣ k`, `k ∣ (exponent θ) ^ n`, `∀ p prime, p ∣ k ↔ p ∣ exponent θ`, and
   `k = 1 ↔ Algebra.adjoin ℤ {θ} = ⊤`.
3. **Dedekind's 1878 `p`-Maximality Criterion (`not_dvd_exponent_iff_dedekind`):**
   Full `↔` characterization of `¬ p ∣ NumberField.RingOfIntegers.exponent θ` for every
   `[NumberField K]`, every primitive `θ : 𝓞 K`, and every prime `p`.
4. **Stickelberger's Theorem (1897) (`stickelberger_discr_mod_four`):**
   For every `[NumberField K]`, `NumberField.discr K % 4 = 0 ∨ NumberField.discr K % 4 = 1`.
5. **Paper #15 (`PC-VIII`) Headline `NumberField` Certifications:**
   Exact Mathlib4 `IsTotallyReal`, monogenicity / non-maximality, and `NumberField.discr`
   theorems for `Pohst7` (`20,134,393`), `ℚ(ζ_17)^+` (`410,338,673`), `f_29737`
   (`43,330,169,281` + non-embeddability of `Gal` into `AGL_3(2)`), Track-2 global minimum
   Hit #09 (`≥ 3,541,469,468 > D_MAX` via Stickelberger + non-maximal at `p = 2`), and
   Track-2 Hit #10 (`16,601,259,179,648 > D_MAX`, monogenic).
-/

@[expose] public section

namespace MorpheusMathlib.DedekindCriterion

open Polynomial Matrix NumberField NumberField.InfinitePlace NumberField.RingOfIntegers
open scoped Classical

-- ============================================================================
-- Section 1: Totally Real `AdjoinRoot` Bridge (`Tier F1`)
-- ============================================================================

private lemma map_int_eq_map_rat_comp {R : Type*} [CommRing R] [Algebra ℚ R] (f : Polynomial ℤ) :
    f.map (Int.castRingHom R) = (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ R) := by
  rw [Polynomial.map_map]
  exact congrArg (fun φ => f.map φ) (RingHom.ext_int _ _)

/-- **Totally Real `AdjoinRoot` ↔ Real Splitting Equivalence (`Tier F1`):**
For every monic `f ∈ ℤ[X]` whose rational image `fQ` is irreducible over `ℚ`, the number
field `AdjoinRoot fQ` is totally real (`NumberField.IsTotallyReal`) if and only if
`f.map (Int.castRingHom ℝ)` splits into linear factors over `ℝ`. -/
theorem isTotallyReal_adjoinRoot_iff_splits_real
    {f : Polynomial ℤ} (hf_monic : f.Monic)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))] :
    NumberField.IsTotallyReal (AdjoinRoot (f.map (Int.castRingHom ℚ))) ↔
      (f.map (Int.castRingHom ℝ)).Splits := by
  set fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  set K := AdjoinRoot fQ
  have hmapC : f.map (Int.castRingHom ℂ) = fQ.map (algebraMap ℚ ℂ) := map_int_eq_map_rat_comp f
  have hmapRC : f.map (Int.castRingHom ℂ) = (f.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_map]
    exact congrArg (fun φ => f.map φ) (RingHom.ext_int _ _)
  constructor
  · intro hTR
    have hfC_mon : (f.map (Int.castRingHom ℂ)).Monic := hf_monic.map _
    have hfC_splits : (f.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
    have hroot_real : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots, (z.re : ℂ) = z := by
      intro z hz
      have hev : (f.map (Int.castRingHom ℂ)).eval z = 0 :=
        (Polynomial.mem_roots hfC_mon.ne_zero).mp hz
      have hev2 : Polynomial.aeval z fQ = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hmapC]
        exact hev
      let φ : K →ₐ[ℚ] ℂ := AdjoinRoot.liftAlgHom fQ (Algebra.ofId ℚ ℂ) z hev2
      have hreal : ComplexEmbedding.IsReal φ.toRingHom :=
        IsTotallyReal.complexEmbedding_isReal φ.toRingHom
      have hconj := ComplexEmbedding.isReal_iff.mp hreal
      have hzconj : starRingEnd ℂ z = z := by
        have h1 : ComplexEmbedding.conjugate φ.toRingHom (AdjoinRoot.root fQ) =
            φ.toRingHom (AdjoinRoot.root fQ) := by
          rw [hconj]
        have hφz : φ (AdjoinRoot.root fQ) = z :=
          AdjoinRoot.liftAlgHom_root (p := fQ) (Algebra.ofId ℚ ℂ) z hev2
        simpa [ComplexEmbedding.conjugate, hφz] using h1
      have him : z.im = 0 := by
        have := congrArg Complex.im hzconj
        simp at this
        linarith
      exact Complex.ext rfl (by simpa using him.symm)
    have hprodC : f.map (Int.castRingHom ℂ) =
        (((f.map (Int.castRingHom ℂ)).roots.map Complex.re).map fun r => X - C r).prod.map
          (algebraMap ℝ ℂ) := by
      conv_lhs => rw [Polynomial.Splits.eq_prod_roots_of_monic hfC_splits hfC_mon]
      rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun z hz => ?_
      simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [show (algebraMap ℝ ℂ) z.re = (z.re : ℂ) from rfl, hroot_real z hz]
    conv_lhs at hprodC => rw [hmapRC]
    have hprodR : f.map (Int.castRingHom ℝ) =
        (((f.map (Int.castRingHom ℂ)).roots.map Complex.re).map fun r => X - C r).prod :=
      Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective hprodC
    rw [hprodR]
    apply Polynomial.Splits.multisetProd
    intro q hq
    rw [Multiset.mem_map] at hq
    obtain ⟨r, -, rfl⟩ := hq
    exact Polynomial.Splits.X_sub_C r
  · intro hsplitsR
    refine ⟨fun w => ?_⟩
    set φ : K →+* ℂ := w.embedding
    have hφ_rat : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    set z : ℂ := φ (AdjoinRoot.root fQ)
    have hev_z : (f.map (Int.castRingHom ℂ)).eval z = 0 := by
      rw [hmapC, ← Polynomial.eval₂_eq_eval_map, ← hφ_rat, ← Polynomial.hom_eval₂]
      change φ (Polynomial.eval₂ (AdjoinRoot.of fQ) (AdjoinRoot.root fQ) fQ) = 0
      rw [AdjoinRoot.eval₂_root, map_zero]
    have hfR_mon : (f.map (Int.castRingHom ℝ)).Monic := hf_monic.map _
    have hfR_eq := Polynomial.Splits.eq_prod_roots_of_monic hsplitsR hfR_mon
    have hprod_z : ((f.map (Int.castRingHom ℝ)).roots.map fun r : ℝ => z - (r : ℂ)).prod = 0 := by
      have h1 : f.map (Int.castRingHom ℂ) =
          ((f.map (Int.castRingHom ℝ)).roots.map fun r : ℝ => X - C (r : ℂ)).prod := by
        conv_lhs => rw [hmapRC, hfR_eq]
        rw [Polynomial.map_multiset_prod, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun r _ => ?_
        simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rw [h1, Polynomial.eval_multiset_prod, Multiset.map_map] at hev_z
      simpa [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using hev_z
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod_z
    obtain ⟨r, -, hr⟩ := hprod_z
    have hz_eq : z = (r : ℂ) := sub_eq_zero.mp hr
    have hz_conj : starRingEnd ℂ z = z := by rw [hz_eq]; exact Complex.conj_ofReal r
    have hreal_φ : ComplexEmbedding.IsReal φ := by
      rw [ComplexEmbedding.isReal_iff]
      apply AdjoinRoot.ringHom_ext
      · ext q
        have hq : φ (algebraMap ℚ K q) = algebraMap ℚ ℂ q := RingHom.congr_fun hφ_rat q
        change starRingEnd ℂ (φ (algebraMap ℚ K q)) = φ (algebraMap ℚ K q)
        rw [hq]
        exact map_ratCast (starRingEnd ℂ) q
      · simpa [ComplexEmbedding.conjugate, z] using hz_conj
    exact ⟨φ, hreal_φ, InfinitePlace.mk_embedding w⟩

/-- **Totally Real `NumberField` ↔ Sylvester Leading Principal Minors (`Tier F1`):**
For every monic degree-`n` polynomial `f ∈ ℤ[X]` irreducible over `ℚ`, the number field
`AdjoinRoot (f.map (Int.castRingHom ℚ))` is totally real if and only if all `n` leading
principal minors of its integer Hermite matrix `polyHermiteMatrix f n` are strictly positive. -/
theorem isTotallyReal_adjoinRoot_iff_leadingPrincipalMinors_pos {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))] :
    NumberField.IsTotallyReal (AdjoinRoot (f.map (Int.castRingHom ℚ))) ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        0 < ((MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n).submatrix
          (Fin.castLE hm) (Fin.castLE hm)).det := by
  rw [isTotallyReal_adjoinRoot_iff_splits_real hf_monic,
    ← MorpheusMathlib.HermiteSylvester.splits_real_and_separable_iff_leadingPrincipalMinors_pos
      hf_monic hf_deg]
  have hsepQ : (f.map (Int.castRingHom ℚ)).Separable := hf_irred.out.separable
  have hsepR : (f.map (Int.castRingHom ℝ)).Separable := by
    rw [map_int_eq_map_rat_comp f]
    exact hsepQ.map
  exact ⟨fun h => ⟨h, hsepR⟩, fun h => h.1⟩

-- ============================================================================
-- Section 2: Power-Basis Discriminant–Index Theorem via Cramer's Rule (`Tier F1`)
-- ============================================================================

private lemma minpoly_int_adjoinRoot {f : Polynomial ℤ} (hf_monic : f.Monic)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    (θ : 𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))
    (hθ : (θ : AdjoinRoot (f.map (Int.castRingHom ℚ))) =
      AdjoinRoot.root (f.map (Int.castRingHom ℚ))) :
    minpoly ℤ θ = f := by
  set fQ := f.map (Int.castRingHom ℚ)
  set K := AdjoinRoot fQ
  have hf_irred_int : Irreducible f := by
    rw [hf_monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
    exact hf_irred.out
  have haeval_K : Polynomial.aeval (θ : K) f = 0 := by
    rw [hθ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hmap : f.map (algebraMap ℤ K) = fQ.map (algebraMap ℚ K) := by
      rw [Polynomial.map_map]
      exact congrArg (fun φ => f.map φ) (RingHom.ext_int _ _)
    rw [hmap, ← Polynomial.eval₂_eq_eval_map]
    exact AdjoinRoot.eval₂_root fQ
  have haeval_int : Polynomial.aeval θ f = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact haeval_K
  have hdvd : minpoly ℤ θ ∣ f := minpoly.isIntegrallyClosed_dvd θ.isIntegral haeval_int
  have hmin_mon : (minpoly ℤ θ).Monic := minpoly.monic θ.isIntegral
  have hmin_ne_unit : ¬ IsUnit (minpoly ℤ θ) := by
    intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos := minpoly.natDegree_pos θ.isIntegral
    omega
  obtain ⟨u, hu⟩ := hdvd
  rcases hf_irred_int.isUnit_or_isUnit hu with hmu | huu
  · exact absurd hmu hmin_ne_unit
  · have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huu
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hu_deg
    have hlc : (minpoly ℤ θ * C c).leadingCoeff = 1 := hu ▸ hf_monic.leadingCoeff
    rw [Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul, Polynomial.leadingCoeff_C] at hlc
    rw [hlc, map_one, mul_one] at hu
    exact hu.symm

private lemma mem_conductor_int_iff {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (d : ℕ) :
    (d : 𝓞 K) ∈ conductor ℤ θ ↔ NumberField.RingOfIntegers.exponent θ ∣ d := by
  have h1 : ((d : 𝓞 K) ∈ conductor ℤ θ) ↔ ((d : ℤ) ∈ Ideal.under ℤ (conductor ℤ θ)) := by
    simp [Ideal.under, Ideal.mem_comap]
  rw [h1, ← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ θ)),
    Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  rfl

private lemma discr_int_powers_eq_polyHermiteMatrix_det {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    (θ : 𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))
    (hθ : (θ : AdjoinRoot (f.map (Int.castRingHom ℚ))) =
      AdjoinRoot.root (f.map (Int.castRingHom ℚ))) :
    (MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n).det =
      Algebra.discr ℤ (fun j : Fin n => θ ^ j.1) := by
  set fQ := f.map (Int.castRingHom ℚ)
  set K := AdjoinRoot fQ
  have hfQ_deg : fQ.natDegree = n := by
    rw [hf_monic.natDegree_map (Int.castRingHom ℚ), hf_deg]
  let pb := AdjoinRoot.powerBasis hf_irred.out.ne_zero
  have hpb_dim : pb.dim = n := by
    rw [AdjoinRoot.powerBasis_dim, hfQ_deg]
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = pb.dim := by
    rw [AlgHom.card ℚ K ℂ, pb.finrank]
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  have hroots : ∀ k : Fin pb.dim, (f.map (Int.castRingHom ℂ)).eval (e k pb.gen) = 0 := by
    intro k
    rw [map_int_eq_map_rat_comp f, ← Polynomial.eval₂_eq_eval_map]
    have h1 : (e k).toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := (e k).comp_algebraMap
    rw [← h1]
    change Polynomial.eval₂ ((e k).toRingHom.comp (algebraMap ℚ K)) ((e k).toRingHom pb.gen) fQ = 0
    rw [← Polynomial.hom_eval₂]
    change e k (Polynomial.eval₂ (AdjoinRoot.of fQ) (AdjoinRoot.root fQ) fQ) = 0
    rw [AdjoinRoot.eval₂_root, map_zero]
  have hinj : Function.Injective (fun k : Fin pb.dim => e k pb.gen) := by
    intro k1 k2 hk
    apply e.injective
    exact pb.algHom_ext hk
  have hsplit_C : f.map (Int.castRingHom ℂ) = ∏ k : Fin pb.dim, (X - C (e k pb.gen)) := by
    have hmon_prod : (∏ k : Fin pb.dim, (X - C (e k pb.gen))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
    have hmon_fC : (f.map (Int.castRingHom ℂ)).Monic := hf_monic.map _
    have hdeg_prod : (∏ k : Fin pb.dim, (X - C (e k pb.gen))).natDegree = pb.dim := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
      simp
    have hdeg_fC : (f.map (Int.castRingHom ℂ)).natDegree = pb.dim := by
      rw [hf_monic.natDegree_map, hf_deg, hpb_dim]
    have hdvd : (∏ k : Fin pb.dim, (X - C (e k pb.gen))) ∣ f.map (Int.castRingHom ℂ) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact Polynomial.pairwise_coprime_X_sub_C hinj hij
      · intro k _
        exact Polynomial.dvd_iff_isRoot.mpr (hroots k)
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_fC hdvd
      (by rw [hdeg_fC, hdeg_prod])
  have hsplit_n :
      f.map (Int.castRingHom ℂ) = ∏ k : Fin n, (X - C (e (Fin.cast hpb_dim.symm k) pb.gen)) := by
    rw [hsplit_C]
    exact (Equiv.prod_comp (finCongr hpb_dim.symm)
      (fun k => X - C (e k pb.gen))).symm
  have hH_det : ((MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n).det : ℂ) =
      (Matrix.vandermonde (fun k : Fin n => e (Fin.cast hpb_dim.symm k) pb.gen)).det ^ 2 :=
    MorpheusMathlib.HermiteSylvester.polyHermiteMatrix_det_eq_vandermonde_sq hsplit_n
  have hD_pb : (Algebra.discr ℚ pb.basis : ℂ) =
      (Matrix.vandermonde (fun k : Fin pb.dim => e k pb.gen)).det ^ 2 := by
    have h1 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ pb.basis e
    have h2 : Algebra.embeddingsMatrixReindex ℚ ℂ pb.basis e =
        (Matrix.vandermonde fun k : Fin pb.dim => e k pb.gen)ᵀ := by
      ext i j
      simp [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, Matrix.vandermonde_apply,
        pb.basis_eq_pow]
    rw [h2, Matrix.det_transpose] at h1
    simpa using h1
  have hvand_eq :
      (Matrix.vandermonde (fun k : Fin n => e (Fin.cast hpb_dim.symm k) pb.gen)).det ^ 2 =
        (Matrix.vandermonde (fun k : Fin pb.dim => e k pb.gen)).det ^ 2 := by
    have hsub : Matrix.vandermonde (fun k : Fin n => e (Fin.cast hpb_dim.symm k) pb.gen) =
        (Matrix.vandermonde (fun k : Fin pb.dim => e k pb.gen)).submatrix
          (finCongr hpb_dim.symm) (finCongr hpb_dim.symm) := by
      ext i j
      simp [Matrix.vandermonde_apply, finCongr]
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have htrace_eq : ((Algebra.discr ℤ (fun j : Fin n => θ ^ j.1) : ℤ) : ℚ) =
      Algebra.discr ℚ pb.basis := by
    have hpb_reindex : Algebra.discr ℚ pb.basis =
        Algebra.discr ℚ (fun j : Fin n => (θ : K) ^ j.1) := by
      have hfun : (fun j : Fin n => (θ : K) ^ j.1) = pb.basis ∘ (finCongr hpb_dim).symm := by
        ext j
        simp [hθ, pb, finCongr, fQ]
      rw [hfun]
      exact (Algebra.discr_reindex ℚ pb.basis (finCongr hpb_dim)).symm
    rw [hpb_reindex]
    change (Int.castRingHom ℚ) (Algebra.discr ℤ (fun j : Fin n => θ ^ j.1)) =
      Algebra.discr ℚ (fun j : Fin n => (θ : K) ^ j.1)
    rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    have hloc := Algebra.trace_localization (R := ℤ) (Rₘ := ℚ) (S := 𝓞 K) (Sₘ := K)
      (nonZeroDivisors ℤ) (θ ^ i.1 * θ ^ j.1)
    simpa [map_mul, map_pow] using hloc.symm
  apply Int.cast_injective (α := ℂ)
  rw [hH_det, hvand_eq, ← hD_pb]
  have hcast : ((Algebra.discr ℤ (fun j : Fin n => θ ^ j.1) : ℤ) : ℂ) =
      (((Algebra.discr ℤ (fun j : Fin n => θ ^ j.1) : ℤ) : ℚ) : ℂ) := by norm_cast
  rw [hcast, htrace_eq]

/-- **Discriminant–Index Theorem via Cramer's Rule (`Tier F1`):**
For every monic degree-`n` polynomial `f ∈ ℤ[X]` irreducible over `ℚ` and integral root
`θ : 𝓞 (AdjoinRoot fQ)`, there exists a positive index `k : ℕ` such that
`(polyHermiteMatrix f n).det = k ^ 2 * NumberField.discr (AdjoinRoot fQ)`,
`exponent θ ∣ k`, `k ∣ (exponent θ) ^ n`, `∀ p prime, p ∣ k ↔ p ∣ exponent θ`, and
`k = 1 ↔ Algebra.adjoin ℤ {θ} = ⊤`. -/
theorem polyHermiteMatrix_det_eq_sq_mul_discr {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    (θ : 𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))
    (hθ : (θ : AdjoinRoot (f.map (Int.castRingHom ℚ))) =
      AdjoinRoot.root (f.map (Int.castRingHom ℚ))) :
    ∃ k : ℕ,
      0 < k ∧
      (MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n).det =
        (k : ℤ) ^ 2 * NumberField.discr (AdjoinRoot (f.map (Int.castRingHom ℚ))) ∧
      NumberField.RingOfIntegers.exponent θ ∣ k ∧
      k ∣ (NumberField.RingOfIntegers.exponent θ) ^ n ∧
      (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ NumberField.RingOfIntegers.exponent θ)) ∧
      (k = 1 ↔ Algebra.adjoin ℤ ({θ} : Set (𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))) = ⊤) := by
  set fQ := f.map (Int.castRingHom ℚ)
  set K := AdjoinRoot fQ
  have hfinrank : Module.finrank ℚ K = n := by
    let pb := AdjoinRoot.powerBasis hf_irred.out.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_monic.natDegree_map (Int.castRingHom ℚ), hf_deg]
  let b0 := RingOfIntegers.basis K
  have hcard_b : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = n := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, hfinrank]
  let b : Module.Basis (Fin n) ℤ (𝓞 K) := b0.reindex (Fintype.equivFinOfCardEq hcard_b)
  let v : Fin n → 𝓞 K := fun j => θ ^ j.1
  let P : Matrix (Fin n) (Fin n) ℤ := b.toMatrix v
  have hdiscr_v : Algebra.discr ℤ v = P.det ^ 2 * NumberField.discr K := by
    rw [← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul, NumberField.discr_eq_discr K b]
  have hH_eq : (MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n).det =
      (P.det.natAbs : ℤ) ^ 2 * NumberField.discr K := by
    rw [discr_int_powers_eq_polyHermiteMatrix_det hf_monic hf_deg θ hθ, hdiscr_v,
      Int.natAbs_sq]
  have hPdet_ne : P.det ≠ 0 := by
    intro h0
    have hdiscr0 : Algebra.discr ℤ v = 0 := by rw [hdiscr_v, h0]; simp
    let hpb := AdjoinRoot.powerBasis hf_irred.out.ne_zero
    have hdiscrQ_ne : Algebra.discr ℚ hpb.basis ≠ 0 :=
      Algebra.discr_not_zero_of_basis ℚ hpb.basis
    have hpb_dim : hpb.dim = n := by
      rw [AdjoinRoot.powerBasis_dim, hf_monic.natDegree_map (Int.castRingHom ℚ), hf_deg]
    have hdiscrQ_eq : ((Algebra.discr ℤ v : ℤ) : ℚ) = Algebra.discr ℚ hpb.basis := by
      have hfun : (fun j : Fin n => (θ : K) ^ j.1) = hpb.basis ∘ (finCongr hpb_dim).symm := by
        ext j
        simp [hθ, hpb, finCongr, fQ]
      have hre : Algebra.discr ℚ hpb.basis = Algebra.discr ℚ (fun j : Fin n => (θ : K) ^ j.1) := by
        rw [hfun]
        exact (Algebra.discr_reindex ℚ hpb.basis (finCongr hpb_dim)).symm
      rw [hre]
      change (Int.castRingHom ℚ) (Algebra.discr ℤ v) =
        Algebra.discr ℚ (fun j : Fin n => (θ : K) ^ j.1)
      rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, v]
      have hloc := Algebra.trace_localization (R := ℤ) (Rₘ := ℚ) (S := 𝓞 K) (Sₘ := K)
        (nonZeroDivisors ℤ) (θ ^ i.1 * θ ^ j.1)
      simpa [map_mul, map_pow] using hloc.symm
    rw [hdiscr0, Int.cast_zero] at hdiscrQ_eq
    exact hdiscrQ_ne hdiscrQ_eq.symm
  set k : ℕ := P.det.natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr hPdet_ne
  -- Step 1 (Cramer): `P.det • b i = ∑ j, P.adjugate j i • v j ∈ Algebra.adjoin ℤ {θ}` ⇒ `exponent θ ∣ k`
  have hP_mul_adj : P * P.adjugate = P.det • (1 : Matrix (Fin n) (Fin n) ℤ) :=
    Matrix.mul_adjugate P
  have hdet_smul_b : ∀ i : Fin n, P.det • b i ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
    intro i
    have hsum : P.det • b i = ∑ j : Fin n, P.adjugate j i • v j := by
      have hv_exp : ∀ j : Fin n, v j = ∑ l : Fin n, P l j • b l := fun j =>
        (b.sum_toMatrix_smul_self v j).symm
      calc
        P.det • b i
            = ∑ l : Fin n, (P.det • (1 : Matrix (Fin n) (Fin n) ℤ)) l i • b l := by
                simp [Matrix.one_apply]
        _ = ∑ l : Fin n, (P * P.adjugate) l i • b l := by rw [hP_mul_adj]
        _ = ∑ l : Fin n, (∑ j : Fin n, P l j * P.adjugate j i) • b l := by
              simp [Matrix.mul_apply]
        _ = ∑ j : Fin n, P.adjugate j i • (∑ l : Fin n, P l j • b l) := by
              simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
              rw [smul_comm]
        _ = ∑ j : Fin n, P.adjugate j i • v j := by simp_rw [← hv_exp]
    rw [hsum]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.zsmul_mem _ ?_ _
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ θ) j.1
  have hexp_dvd_k : NumberField.RingOfIntegers.exponent θ ∣ k := by
    rw [← mem_conductor_int_iff, mem_conductor_iff]
    intro x
    have hx_b : x = ∑ i : Fin n, b.repr x i • b i := (b.sum_repr x).symm
    have hPdet_x : P.det • x ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      rw [hx_b, Finset.smul_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [smul_comm]
      exact Subalgebra.zsmul_mem _ (hdet_smul_b i) _
    rcases Int.natAbs_eq P.det with hpos | hneg
    · have : (k : 𝓞 K) * x = P.det • x := by
        rw [zsmul_eq_mul, hpos]; simp [k]
      rw [this]; exact hPdet_x
    · have : (k : 𝓞 K) * x = -(P.det • x) := by
        rw [zsmul_eq_mul, hneg]; simp [k]
      rw [this]; exact Subalgebra.neg_mem _ hPdet_x
  -- Step 2 (Converse Cramer): `(exponent θ : 𝓞 K) ∈ conductor ℤ θ` ⇒ `∃ Q, P * Q = e • 1` ⇒ `k ∣ e ^ n`
  set e : ℕ := NumberField.RingOfIntegers.exponent θ
  have he_cond : (e : 𝓞 K) ∈ conductor ℤ θ := (mem_conductor_int_iff θ e).mpr (dvd_refl e)
  have hmin_f : minpoly ℤ θ = f := minpoly_int_adjoinRoot hf_monic θ hθ
  have hadj_span : ∀ y ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)),
      ∃ c : Fin n → ℤ, y = ∑ j : Fin n, c j • v j := by
    intro y hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨r, rfl⟩ := hy
    set q := r %ₘ f
    have hrem : Polynomial.aeval θ q = Polynomial.aeval θ r := by
      have hdiv := Polynomial.modByMonic_add_div r f
      have hf0 : Polynomial.aeval θ f = 0 :=
        (congrArg (Polynomial.aeval θ) hmin_f).symm.trans (minpoly.aeval ℤ θ)
      have := congrArg (Polynomial.aeval θ) hdiv
      simp only [map_add, map_mul, hf0, zero_mul, add_zero] at this
      exact this
    refine ⟨fun j => q.coeff j.1, ?_⟩
    change Polynomial.aeval θ r = ∑ j : Fin n, q.coeff j.1 • v j
    rw [← hrem]
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt : q.natDegree < n := by
        rw [← hf_deg]
        exact Polynomial.natDegree_lt_natDegree hq0 (Polynomial.degree_modByMonic_lt r hf_monic)
      rw [Polynomial.aeval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
  have hQ_ex : ∀ i : Fin n, ∃ c : Fin n → ℤ, (e : ℤ) • b i = ∑ j : Fin n, c j • v j := by
    intro i
    have hmem : (e : ℤ) • b i ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      have := (mem_conductor_iff.mp he_cond) (b i)
      simpa [zsmul_eq_mul] using this
    exact hadj_span _ hmem
  let Q : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j i => Classical.choose (hQ_ex i) j
  have hPQ : P * Q = (e : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext l i
    have hv_exp : ∀ j : Fin n, v j = ∑ l' : Fin n, P l' j • b l' := fun j =>
      (b.sum_toMatrix_smul_self v j).symm
    have h1 : (e : ℤ) • b i = ∑ l' : Fin n, (P * Q) l' i • b l' := by
      have hQi : (e : ℤ) • b i = ∑ j : Fin n, Q j i • v j := Classical.choose_spec (hQ_ex i)
      calc
        (e : ℤ) • b i = ∑ j : Fin n, Q j i • v j := hQi
        _ = ∑ j : Fin n, Q j i • (∑ l' : Fin n, P l' j • b l') := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hv_exp j]
        _ = ∑ l' : Fin n, (∑ j : Fin n, P l' j * Q j i) • b l' := by
              simp_rw [Finset.smul_sum, Finset.sum_smul, mul_smul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun j _ => ?_
              rw [smul_comm]
        _ = ∑ l' : Fin n, (P * Q) l' i • b l' := by simp [Matrix.mul_apply]
    have h2 : (e : ℤ) • b i =
        ∑ l' : Fin n, ((e : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) l' i • b l' := by
      simp [Matrix.one_apply]
    have hrepr := congrArg (fun x => b.repr x l) (h1.symm.trans h2)
    simp only [map_sum, map_zsmul, b.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrepr
    exact hrepr
  have hk_dvd_en : k ∣ e ^ n := by
    have hdet := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
    have hdvd_int : P.det ∣ (e : ℤ) ^ n := ⟨Q.det, hdet.symm⟩
    have hdvd_nat := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa [k] using hdvd_nat
  have hprime_iff : ∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ e) := by
    intro p hp
    constructor
    · intro hpk
      exact hp.dvd_of_dvd_pow (dvd_trans hpk hk_dvd_en)
    · intro hpe
      exact dvd_trans hpe hexp_dvd_k
  have hk_one_iff : k = 1 ↔ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ := by
    rw [← NumberField.RingOfIntegers.exponent_eq_one_iff]
    constructor
    · intro hk1
      rw [hk1] at hexp_dvd_k
      exact Nat.eq_one_of_dvd_one hexp_dvd_k
    · intro he1
      change e = 1 at he1
      rw [he1, one_pow] at hk_dvd_en
      exact Nat.eq_one_of_dvd_one hk_dvd_en
  exact ⟨k, hk_pos, hH_eq, hexp_dvd_k, hk_dvd_en, hprime_iff, hk_one_iff⟩

-- ============================================================================
-- Section 3: Dedekind's 1878 `p`-Maximality Criterion (`Tier F1`, `↔`)
-- ============================================================================

private lemma lift_poly_zmod (p : ℕ) (q : Polynomial (ZMod p)) :
    ∃ Q : Polynomial ℤ, Q.map (Int.castRingHom (ZMod p)) = q := by
  have hsurj : Function.Surjective (Int.castRingHom (ZMod p)) := ZMod.intCast_surjective
  exact Polynomial.map_surjective _ hsurj q

private lemma eq_add_C_mul_of_map_zmod_eq {p : ℕ} {a b : Polynomial ℤ}
    (h : a.map (Int.castRingHom (ZMod p)) = b.map (Int.castRingHom (ZMod p))) :
    ∃ s : Polynomial ℤ, a = b + C (p : ℤ) * s := by
  have hcoeff : ∀ i : ℕ, (p : ℤ) ∣ (a - b).coeff i := by
    intro i
    have hi := congrArg (fun q => q.coeff i) h
    simp only [Polynomial.coeff_map, Int.coe_castRingHom] at hi
    rw [Polynomial.coeff_sub, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact hi
  refine ⟨∑ i ∈ (a - b).support, C (((a - b).coeff i) / (p : ℤ)) * X ^ i, ?_⟩
  ext i
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have hsum :
      (∑ j ∈ (a - b).support, (C (((a - b).coeff j) / (p : ℤ)) * X ^ j : Polynomial ℤ)).coeff i =
        ∑ j ∈ (a - b).support, (C (((a - b).coeff j) / (p : ℤ)) * X ^ j : Polynomial ℤ).coeff i :=
    map_sum (Polynomial.lcoeff ℤ i) _ _
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · rw [Int.mul_ediv_cancel' (hcoeff i), Polynomial.coeff_sub]
    ring
  · have h0 : (a - b).coeff i = 0 := Polynomial.notMem_support_iff.mp hi
    rw [Polynomial.coeff_sub, sub_eq_zero] at h0
    simp [h0]

/-- **Dedekind's 1878 `p`-Maximality Criterion (`Tier F1`, full `↔`):**
For every number field `K`, every primitive integral generator `θ : 𝓞 K` with
`(minpoly ℤ θ).natDegree = Module.finrank ℚ K`, every prime `p`, and every decomposition
`minpoly ℤ θ = g * h + C p * m` in `ℤ[X]` where `g mod p` is squarefree and every
irreducible divisor of `h mod p` divides `g mod p`:
`¬ p ∣ NumberField.RingOfIntegers.exponent θ` if and only if
`g mod p`, `h mod p`, and `m mod p` generate the unit ideal in `(ZMod p)[X]`. -/
theorem not_dvd_exponent_iff_dedekind
    {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hprim : (minpoly ℤ θ).natDegree = Module.finrank ℚ K)
    {p : ℕ} [hp : Fact p.Prime] {g h m : Polynomial ℤ}
    (hsplit : minpoly ℤ θ = g * h + C (p : ℤ) * m)
    (hg_sqf : Squarefree (g.map (Int.castRingHom (ZMod p))))
    (hh_rad : ∀ π : Polynomial (ZMod p), Irreducible π →
      π ∣ h.map (Int.castRingHom (ZMod p)) → π ∣ g.map (Int.castRingHom (ZMod p))) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ ↔
      ∃ u v w : Polynomial (ZMod p),
        u * g.map (Int.castRingHom (ZMod p)) +
          v * h.map (Int.castRingHom (ZMod p)) +
          w * m.map (Int.castRingHom (ZMod p)) = 1 := by
  set f : Polynomial ℤ := minpoly ℤ θ
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set fP : Polynomial (ZMod p) := f.map φ
  set gP : Polynomial (ZMod p) := g.map φ
  set hP : Polynomial (ZMod p) := h.map φ
  set mP : Polynomial (ZMod p) := m.map φ
  have hf_mon : f.Monic := minpoly.monic θ.isIntegral
  have hfP_eq : fP = gP * hP := by
    have h1 := congrArg (Polynomial.map φ) hsplit
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at h1
    have hp0 : φ (p : ℤ) = 0 := by simp [φ]
    simpa [fP, gP, hP, hp0] using h1
  have hfP_ne : fP ≠ 0 := (hf_mon.map φ).ne_zero
  have hgP_ne : gP ≠ 0 := left_ne_zero_of_mul (hfP_eq ▸ hfP_ne)
  have hhP_ne : hP ≠ 0 := right_ne_zero_of_mul (hfP_eq ▸ hfP_ne)
  have hexp_pos : 0 < NumberField.RingOfIntegers.exponent θ := by
    have hK_adjoin : IntermediateField.adjoin ℚ ({(θ : K)} : Set K) = ⊤ := by
      apply IntermediateField.toSubalgebra_injective
      apply Subalgebra.toSubmodule_injective
      apply Submodule.eq_top_of_finrank_eq
      change Module.finrank ℚ (IntermediateField.adjoin ℚ ({(θ : K)} : Set K)) = Module.finrank ℚ K
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ (θ : K)),
        minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ.isIntegral,
        (minpoly.monic θ.isIntegral).natDegree_map, hprim]
    -- Every basis element of `𝓞 K` is a `ℚ`-polynomial in `θ`; clear denominators to get a nonzero conductor element
    let b := RingOfIntegers.basis K
    have hb_den : ∀ i, ∃ d : ℕ, 0 < d ∧ (d : 𝓞 K) * b i ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      intro i
      have hmem : (b i : K) ∈ (IntermediateField.adjoin ℚ ({(θ : K)} : Set K)).toSubalgebra := by
        rw [hK_adjoin]; trivial
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite ℚ (θ : K)),
        Algebra.adjoin_singleton_eq_range_aeval] at hmem
      obtain ⟨r, hr⟩ := hmem
      let D : ℕ := ∏ j ∈ r.support, (r.coeff j).den
      have hD_pos : 0 < D := Finset.prod_pos fun j _ => (r.coeff j).pos
      have hDr : ∃ rZ : Polynomial ℤ, (D : ℚ) • r = rZ.map (Int.castRingHom ℚ) := by
        refine ⟨∑ j ∈ r.support, C ((D : ℤ) / ((r.coeff j).den : ℤ) * (r.coeff j).num) * X ^ j, ?_⟩
        ext j
        have hsmul : ((D : ℚ) • r).coeff j = (D : ℚ) * r.coeff j := by simp
        rw [hsmul, Polynomial.coeff_map, Int.coe_castRingHom]
        have hsum :
            (∑ k ∈ r.support,
              (C ((D : ℤ) / ((r.coeff k).den : ℤ) * (r.coeff k).num) * X ^ k : Polynomial ℤ)).coeff j =
            ∑ k ∈ r.support,
              (C ((D : ℤ) / ((r.coeff k).den : ℤ) * (r.coeff k).num) * X ^ k : Polynomial ℤ).coeff j :=
          map_sum (Polynomial.lcoeff ℤ j) _ _
        rw [hsum]
        simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq]
        split_ifs with hj
        · have hdvd : ((r.coeff j).den : ℤ) ∣ (D : ℤ) := by
            exact_mod_cast Finset.dvd_prod_of_mem (fun k => (r.coeff k).den) hj
          obtain ⟨q, hq⟩ := hdvd
          have hdenZ0 : ((r.coeff j).den : ℤ) ≠ 0 := by exact_mod_cast (r.coeff j).den_nz
          have hden0 : ((r.coeff j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r.coeff j).den_nz
          rw [hq, Int.mul_ediv_cancel_left _ hdenZ0]
          have hDq : (D : ℚ) = ((r.coeff j).den : ℚ) * (q : ℚ) := by exact_mod_cast hq
          have hrat : r.coeff j = ((r.coeff j).num : ℚ) / ((r.coeff j).den : ℚ) :=
            (Rat.num_div_den (r.coeff j)).symm
          calc
            (D : ℚ) * r.coeff j
                = (((r.coeff j).den : ℚ) * (q : ℚ)) * (((r.coeff j).num : ℚ) / ((r.coeff j).den : ℚ)) :=
                    congrArg₂ (· * ·) hDq hrat
            _ = (q : ℚ) * ((r.coeff j).num : ℚ) * (((r.coeff j).den : ℚ) / ((r.coeff j).den : ℚ)) := by
                    ring
            _ = (q : ℚ) * ((r.coeff j).num : ℚ) := by rw [div_self hden0, mul_one]
            _ = ((q * (r.coeff j).num : ℤ) : ℚ) := by push_cast; rfl
        · have h0 : r.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
          simp [h0]
      obtain ⟨rZ, hrZ⟩ := hDr
      refine ⟨D, hD_pos, ?_⟩
      have heq_K : ((D : 𝓞 K) * b i : K) = (Polynomial.aeval θ rZ : K) := by
        have hr' : Polynomial.aeval (θ : K) r = (b i : K) := hr
        push_cast
        change (D : K) * (b i : K) = algebraMap (𝓞 K) K (Polynomial.aeval θ rZ)
        rw [← hr', ← Polynomial.aeval_algebraMap_apply]
        have h1 : rZ.map (algebraMap ℤ K) = (rZ.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) := by
          rw [Polynomial.map_map]; exact congrArg (fun ψ => rZ.map ψ) (RingHom.ext_int _ _)
        conv_rhs =>
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h1, ← hrZ,
            Polynomial.map_smul, Polynomial.eval_smul,
            ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        simp
      have heq_O : (D : 𝓞 K) * b i = Polynomial.aeval θ rZ :=
        FaithfulSMul.algebraMap_injective (𝓞 K) K heq_K
      rw [heq_O]
      exact Polynomial.aeval_mem_adjoin_singleton ℤ θ
    let Dtot : ℕ := ∏ i : Module.Free.ChooseBasisIndex ℤ (𝓞 K), Classical.choose (hb_den i)
    have hDtot_pos : 0 < Dtot := Finset.prod_pos fun i _ => (Classical.choose_spec (hb_den i)).1
    have hDtot_cond : (Dtot : 𝓞 K) ∈ conductor ℤ θ := by
      rw [mem_conductor_iff]
      intro x
      rw [← b.sum_repr x, Finset.mul_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      have hdvd_i : Classical.choose (hb_den i) ∣ Dtot :=
        Finset.dvd_prod_of_mem (fun j => Classical.choose (hb_den j)) (Finset.mem_univ i)
      obtain ⟨q, hq⟩ := hdvd_i
      have hmul : (Dtot : 𝓞 K) * (b.repr x i • b i) =
          (b.repr x i * (q : ℤ)) • (((Classical.choose (hb_den i) : ℕ) : 𝓞 K) * b i) := by
        rw [hq]; push_cast; simp [zsmul_eq_mul]; ring
      rw [hmul]
      exact Subalgebra.zsmul_mem _ (Classical.choose_spec (hb_den i)).2 _
    have hexp_dvd : NumberField.RingOfIntegers.exponent θ ∣ Dtot :=
      (mem_conductor_int_iff θ Dtot).mp hDtot_cond
    exact Nat.pos_of_dvd_of_pos hexp_dvd hDtot_pos
  have hp_ne_O : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  constructor
  · -- Direction (⇒): contrapositive — if `u*gP + v*hP + w*mP = 1` has no solution, then `p ∣ exponent θ`
    intro hndvd
    by_contra hnobez
    let I : Ideal (Polynomial (ZMod p)) := Ideal.span {gP, hP, mP}
    have hI_ne_top : I ≠ ⊤ := by
      intro htop
      have h1 : (1 : Polynomial (ZMod p)) ∈ I := htop ▸ Submodule.mem_top
      rw [Ideal.mem_span_insert] at h1
      obtain ⟨u, y, hy, h1eq⟩ := h1
      rw [Ideal.mem_span_pair] at hy
      obtain ⟨v, w, rfl⟩ := hy
      exact hnobez ⟨u, v, w, by simpa [smul_eq_mul, add_assoc] using h1eq.symm⟩
    obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_ne_top
    obtain ⟨π, hM_eq⟩ := Submodule.IsPrincipal.principal M
    change M = Ideal.span {π} at hM_eq
    have hπ_ne0 : π ≠ 0 := by
      intro h0
      have hgM : gP ∈ M := hIM (Ideal.subset_span (by simp))
      rw [hM_eq, h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hgM
      exact hgP_ne hgM
    have hπ_prime : Prime π := by
      rw [← Ideal.span_singleton_prime hπ_ne0, ← hM_eq]
      exact hM_max.isPrime
    have hπ_irred : Irreducible π := hπ_prime.irreducible
    have hπ_g : π ∣ gP := by
      have hgM : gP ∈ M := hIM (Ideal.subset_span (by simp))
      rwa [hM_eq, Ideal.mem_span_singleton] at hgM
    have hπ_h : π ∣ hP := by
      have hhM : hP ∈ M := hIM (Ideal.subset_span (by simp))
      rwa [hM_eq, Ideal.mem_span_singleton] at hhM
    have hπ_m : π ∣ mP := by
      have hmM : mP ∈ M := hIM (Ideal.subset_span (by simp))
      rwa [hM_eq, Ideal.mem_span_singleton] at hmM
    obtain ⟨g1P, hg1P⟩ := hπ_g
    obtain ⟨h1P, hh1P⟩ := hπ_h
    obtain ⟨m1P, hm1P⟩ := hπ_m
    obtain ⟨PiLift, hPiLift⟩ := lift_poly_zmod p π
    obtain ⟨g1, hg1⟩ := lift_poly_zmod p g1P
    obtain ⟨h1, hh1⟩ := lift_poly_zmod p h1P
    obtain ⟨m1, hm1⟩ := lift_poly_zmod p m1P
    obtain ⟨z1, hz1⟩ := eq_add_C_mul_of_map_zmod_eq (p := p) (a := g) (b := PiLift * g1) (by
      rw [Polynomial.map_mul, hPiLift, hg1, ← hg1P])
    obtain ⟨z2, hz2⟩ := eq_add_C_mul_of_map_zmod_eq (p := p) (a := h) (b := PiLift * h1) (by
      rw [Polynomial.map_mul, hPiLift, hh1, ← hh1P])
    obtain ⟨z3, hz3⟩ := eq_add_C_mul_of_map_zmod_eq (p := p) (a := m) (b := PiLift * m1) (by
      rw [Polynomial.map_mul, hPiLift, hm1, ← hm1P])
    -- Construct the non-`ℤ[θ]` algebraic integer `x = (g * h1)(θ) / p ∈ K`
    set xK : K := (Polynomial.aeval (θ : K) (g * h1)) / (p : K)
    have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hpxK : (p : K) * xK = Polynomial.aeval (θ : K) (g * h1) := mul_div_cancel₀ _ hpK_ne
    have hθf_K : Polynomial.aeval (θ : K) f = 0 := by
      have h0 : algebraMap (𝓞 K) K (Polynomial.aeval θ f) = 0 := by
        rw [minpoly.aeval ℤ θ, map_zero]
      rw [← Polynomial.aeval_algebraMap_apply] at h0
      exact h0
    have hxPi : xK * Polynomial.aeval (θ : K) PiLift = -Polynomial.aeval (θ : K) (m + g * z2) := by
      apply mul_left_cancel₀ hpK_ne
      calc
        (p : K) * (xK * Polynomial.aeval (θ : K) PiLift)
            = ((p : K) * xK) * Polynomial.aeval (θ : K) PiLift := by ring
        _ = Polynomial.aeval (θ : K) (g * (PiLift * h1)) := by
              rw [hpxK]; simp [mul_comm, mul_left_comm]
        _ = Polynomial.aeval (θ : K) (g * (h - C (p : ℤ) * z2)) := by
              congr 1; congr 1; rw [hz2]; ring
        _ = Polynomial.aeval (θ : K) (f - C (p : ℤ) * (m + g * z2)) := by
              congr 1; rw [hsplit]; ring
        _ = (p : K) * (-Polynomial.aeval (θ : K) (m + g * z2)) := by
              simp only [map_sub, map_mul, Polynomial.aeval_C, hθf_K, zero_sub]
              push_cast; ring
    -- Show `xK` satisfies a monic quadratic equation over `Algebra.adjoin ℤ {θ}` ⇒ `IsIntegral ℤ xK`
    set B1 : Polynomial ℤ := m1 + g1 * z2 - z1 * h1
    set B0 : Polynomial ℤ := (z3 + z1 * z2) * g1 * h1 - z1 * h1 * (m1 + g1 * z2)
    have hquad : xK ^ 2 + Polynomial.aeval (θ : K) B1 * xK + Polynomial.aeval (θ : K) B0 = 0 := by
      apply mul_left_cancel₀ hpK_ne
      rw [mul_zero]
      have hmg : m + g * z2 = PiLift * (m1 + g1 * z2) + C (p : ℤ) * (z3 + z1 * z2) := by
        rw [hz3, hz1]; ring
      have hPigh : PiLift * g1 * h1 = g * h1 - C (p : ℤ) * (z1 * h1) := by
        rw [hz1]; ring
      have hstep : (p : K) * xK ^ 2 =
          (xK * Polynomial.aeval (θ : K) PiLift) * Polynomial.aeval (θ : K) (g1 * h1) +
            (p : K) * xK * Polynomial.aeval (θ : K) (z1 * h1) := by
        calc
          (p : K) * xK ^ 2 = xK * ((p : K) * xK) := by ring
          _ = xK * Polynomial.aeval (θ : K) (g * h1) := by rw [hpxK]
          _ = xK * Polynomial.aeval (θ : K) ((PiLift * g1 + C (p : ℤ) * z1) * h1) := by rw [hz1]
          _ = (xK * Polynomial.aeval (θ : K) PiLift) * Polynomial.aeval (θ : K) (g1 * h1) +
                (p : K) * xK * Polynomial.aeval (θ : K) (z1 * h1) := by
                simp only [add_mul, mul_assoc, map_add, map_mul, Polynomial.aeval_C]
                push_cast; ring
      have hstep2 : (xK * Polynomial.aeval (θ : K) PiLift) * Polynomial.aeval (θ : K) (g1 * h1) =
          -(Polynomial.aeval (θ : K) (PiLift * g1 * h1) * Polynomial.aeval (θ : K) (m1 + g1 * z2) +
            (p : K) * Polynomial.aeval (θ : K) ((z3 + z1 * z2) * g1 * h1)) := by
        rw [hxPi, hmg]
        simp only [map_add, map_mul, Polynomial.aeval_C]
        push_cast; ring
      have hstep3 : Polynomial.aeval (θ : K) (PiLift * g1 * h1) =
          (p : K) * (xK - Polynomial.aeval (θ : K) (z1 * h1)) := by
        rw [hPigh]
        simp only [map_sub, map_mul, Polynomial.aeval_C, ← hpxK]
        push_cast; ring
      rw [hstep3] at hstep2
      rw [hstep2] at hstep
      have hB1 : Polynomial.aeval (θ : K) B1 =
          Polynomial.aeval (θ : K) (m1 + g1 * z2) - Polynomial.aeval (θ : K) (z1 * h1) := by
        simp [B1]
      have hB0 : Polynomial.aeval (θ : K) B0 =
          Polynomial.aeval (θ : K) ((z3 + z1 * z2) * g1 * h1) -
            Polynomial.aeval (θ : K) (z1 * h1) * Polynomial.aeval (θ : K) (m1 + g1 * z2) := by
        simp [B0]
      rw [hB1, hB0]
      linear_combination hstep
    have hx_int : IsIntegral ℤ xK := by
      have h1 : IsIntegral (𝓞 K) xK := by
        refine ⟨X ^ 2 + (C (Polynomial.aeval θ B1) * X + C (Polynomial.aeval θ B0)), ?_, ?_⟩
        · exact (Polynomial.monic_X_pow 2).add_of_left
            (by
              have hdeg : (C (Polynomial.aeval θ B1) * X + C (Polynomial.aeval θ B0)).degree <
                  (X ^ 2 : Polynomial (𝓞 K)).degree := by
                calc
                  (C (Polynomial.aeval θ B1) * X + C (Polynomial.aeval θ B0)).degree
                      ≤ max (C (Polynomial.aeval θ B1) * X).degree (C (Polynomial.aeval θ B0)).degree :=
                        Polynomial.degree_add_le _ _
                  _ ≤ max (0 + 1) 0 := by
                        refine max_le_max ?_ Polynomial.degree_C_le
                        exact (Polynomial.degree_mul_le _ _).trans
                          (add_le_add Polynomial.degree_C_le (by simp))
                  _ < 2 := by decide
                  _ = (X ^ 2 : Polynomial (𝓞 K)).degree := by simp
              exact hdeg)
        · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
            Polynomial.eval₂_C, Polynomial.eval₂_X, ← add_assoc]
          simpa [Polynomial.aeval_algebraMap_apply] using hquad
      exact isIntegral_trans xK h1
    let xO : 𝓞 K := ⟨xK, hx_int⟩
    have hpxO : (p : 𝓞 K) * xO = Polynomial.aeval θ (g * h1) := by
      apply FaithfulSMul.algebraMap_injective (𝓞 K) K
      rw [map_mul, map_natCast, ← Polynomial.aeval_algebraMap_apply]
      exact hpxK
    -- Show `xO ∈ Algebra.adjoin ℤ {θ}` using `Nat.Coprime p (exponent θ)`, then derive contradiction
    have hcop : Nat.Coprime p (NumberField.RingOfIntegers.exponent θ) :=
      hp.out.coprime_iff_not_dvd.mpr hndvd
    have hbez := Nat.gcd_eq_gcd_ab p (NumberField.RingOfIntegers.exponent θ)
    rw [hcop.gcd_eq_one] at hbez
    have hxO_mem : xO ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      have h1 : xO = (Nat.gcdA p (NumberField.RingOfIntegers.exponent θ)) • ((p : 𝓞 K) * xO) +
          (Nat.gcdB p (NumberField.RingOfIntegers.exponent θ)) •
            (((NumberField.RingOfIntegers.exponent θ : ℕ) : 𝓞 K) * xO) := by
        have hcast := congrArg (fun z : ℤ => (z : 𝓞 K) * xO) hbez
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
        rw [zsmul_eq_mul, zsmul_eq_mul]
        linear_combination hcast
      rw [h1]
      refine Subalgebra.add_mem _ (Subalgebra.zsmul_mem _ ?_ _) (Subalgebra.zsmul_mem _ ?_ _)
      · rw [hpxO]; exact Polynomial.aeval_mem_adjoin_singleton ℤ θ
      · exact mem_conductor_iff.mp
          ((mem_conductor_int_iff θ (NumberField.RingOfIntegers.exponent θ)).mpr (dvd_refl _)) xO
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hxO_mem
    obtain ⟨r, hr⟩ := hxO_mem
    have hr' : Polynomial.aeval θ r = xO := hr
    have haeval0 : Polynomial.aeval θ (g * h1 - C (p : ℤ) * r) = 0 := by
      simp [hr', ← hpxO]
    have hdvd_f : f ∣ g * h1 - C (p : ℤ) * r := minpoly.isIntegrallyClosed_dvd θ.isIntegral haeval0
    have hdvd_fP : fP ∣ gP * h1P := by
      have hmap := Polynomial.map_dvd φ hdvd_f
      have hp0 : φ (p : ℤ) = 0 := by simp [φ]
      simpa [fP, gP, φ, hh1, hp0] using hmap
    rw [hfP_eq] at hdvd_fP
    have hdvd_h : hP ∣ h1P := (mul_dvd_mul_iff_left hgP_ne).mp hdvd_fP
    have hh1P_ne : h1P ≠ 0 := right_ne_zero_of_mul (hh1P ▸ hhP_ne)
    have hdeg_le : hP.natDegree ≤ h1P.natDegree := Polynomial.natDegree_le_of_dvd hdvd_h hh1P_ne
    have hπ_deg : 1 ≤ π.natDegree := by
      by_contra hlt
      have h0 : π.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
      have hc : c ≠ 0 := fun hc0 => hπ_irred.ne_zero (by rw [hc0, map_zero])
      exact hπ_irred.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
    have hdeg_hP : hP.natDegree = π.natDegree + h1P.natDegree := by
      rw [hh1P, Polynomial.natDegree_mul hπ_irred.ne_zero hh1P_ne]
    omega
  · -- Direction (⇐): if `u*gP + v*hP + w*mP = 1`, then `¬ p ∣ exponent θ`
    rintro ⟨u, v, w, huvw⟩ hdvd_exp
    obtain ⟨d', hd'⟩ := hdvd_exp
    have hd'_pos : 0 < d' := by
      by_contra h0
      have : d' = 0 := by omega
      rw [this, mul_zero] at hd'
      omega
    have hd'_lt : d' < NumberField.RingOfIntegers.exponent θ := by
      rw [hd']
      have hp1 : 1 < p := hp.out.one_lt
      nlinarith
    have hd'_nmem : ¬ ((d' : 𝓞 K) ∈ conductor ℤ θ) := by
      rw [mem_conductor_int_iff]
      intro hdvd
      have := Nat.le_of_dvd hd'_pos hdvd
      omega
    rw [mem_conductor_iff] at hd'_nmem
    push Not at hd'_nmem
    obtain ⟨z, hz_nmem⟩ := hd'_nmem
    set x : 𝓞 K := (d' : 𝓞 K) * z
    have hpx_mem : (p : 𝓞 K) * x ∈ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      have h1 : (p : 𝓞 K) * x = ((NumberField.RingOfIntegers.exponent θ : ℕ) : 𝓞 K) * z := by
        rw [hd']; push_cast; ring
      rw [h1]
      exact mem_conductor_iff.mp
        ((mem_conductor_int_iff θ (NumberField.RingOfIntegers.exponent θ)).mpr (dvd_refl _)) z
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hpx_mem
    obtain ⟨r, hr⟩ := hpx_mem
    -- `x` is integral over `ℤ` ⇒ `fP ∣ rP ^ deg` ⇒ `gP ∣ rP` (since `gP` is squarefree)
    have hmin_x := minpoly.monic x.isIntegral
    set dx : ℕ := (minpoly ℤ x).natDegree
    have hdx_pos : 0 < dx := minpoly.natDegree_pos x.isIntegral
    have hpoly_x : ∃ S : Polynomial ℤ, Polynomial.aeval θ (r ^ dx + C (p : ℤ) * S) = 0 := by
      set P := minpoly ℤ x
      refine ⟨∑ i ∈ Finset.range dx,
          C (P.coeff i * (p : ℤ) ^ (dx - 1 - i)) * r ^ i, ?_⟩
      have hP_eval : Polynomial.aeval x P = 0 := minpoly.aeval ℤ x
      have hP_exp : x ^ dx + ∑ i ∈ Finset.range dx, (P.coeff i) • x ^ i = 0 := by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
          show P.coeff dx = 1 from hmin_x.coeff_natDegree, one_smul, add_comm] at hP_eval
        exact hP_eval
      have hmul := congrArg (fun y => (p : 𝓞 K) ^ dx * y) hP_exp
      rw [mul_zero, mul_add, ← mul_pow, ← hr, Finset.mul_sum] at hmul
      simp only [map_add, map_pow, map_mul, Polynomial.aeval_C, map_sum]
      rw [← hmul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < dx := Finset.mem_range.mp hi
      have hsplit_pow : (p : 𝓞 K) ^ dx = (p : 𝓞 K) * (p : 𝓞 K) ^ (dx - 1 - i) * (p : 𝓞 K) ^ i := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      have hr' : Polynomial.aeval θ r = (p : 𝓞 K) * x := hr
      rw [hsplit_pow, zsmul_eq_mul, hr', mul_pow]
      simp only [eq_intCast, Int.cast_natCast]
      ring
    obtain ⟨S, hS⟩ := hpoly_x
    have hf_dvd_rpow : f ∣ r ^ dx + C (p : ℤ) * S := minpoly.isIntegrallyClosed_dvd θ.isIntegral hS
    have hfP_dvd_rpow : fP ∣ (r.map φ) ^ dx := by
      have hmap := Polynomial.map_dvd φ hf_dvd_rpow
      have hp0 : φ (p : ℤ) = 0 := by simp [φ]
      simpa [fP, hp0] using hmap
    have hgP_dvd_rP : gP ∣ r.map φ :=
      (hg_sqf.dvd_pow_iff_dvd hdx_pos.ne').mp (dvd_trans (hfP_eq ▸ dvd_mul_right gP hP) hfP_dvd_rpow)
    obtain ⟨qP, hqP⟩ := hgP_dvd_rP
    obtain ⟨q, hq⟩ := lift_poly_zmod p qP
    obtain ⟨s, hs⟩ := eq_add_C_mul_of_map_zmod_eq (p := p) (a := r) (b := g * q) (by
      rw [Polynomial.map_mul, hq, ← hqP])
    -- Replace `x` by `x' = x - aeval θ s`
    set x' : 𝓞 K := x - Polynomial.aeval θ s
    have hx'_nmem : x' ∉ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) := by
      intro hmem
      have h1 : x = x' + Polynomial.aeval θ s := by simp [x']
      rw [h1] at hz_nmem
      exact hz_nmem (Subalgebra.add_mem _ hmem (Polynomial.aeval_mem_adjoin_singleton ℤ θ))
    have hpx' : (p : 𝓞 K) * x' = Polynomial.aeval θ (g * q) := by
      have h1 : (p : 𝓞 K) * x = Polynomial.aeval θ (g * q) + (p : 𝓞 K) * Polynomial.aeval θ s := by
        have hr' : Polynomial.aeval θ r = (p : 𝓞 K) * x := hr
        rw [← hr', hs, map_add]
        congr 1
        simp
      have h2 : (p : 𝓞 K) * x' = (p : 𝓞 K) * x - (p : 𝓞 K) * Polynomial.aeval θ s := by
        simp [x', mul_sub]
      rw [h2, h1, add_sub_cancel_right]
    have hhP_ndvd_qP : ¬ hP ∣ qP := by
      intro hdvd
      obtain ⟨tP, htP⟩ := hdvd
      obtain ⟨t, ht⟩ := lift_poly_zmod p tP
      obtain ⟨s2, hs2⟩ := eq_add_C_mul_of_map_zmod_eq (p := p) (a := q) (b := h * t) (by
        rw [Polynomial.map_mul, hq, ht, ← htP])
      have hcalc : (p : 𝓞 K) * x' = (p : 𝓞 K) * Polynomial.aeval θ (g * s2 - m * t) := by
        rw [hpx', hs2]
        have hgh : g * (h * t + C (p : ℤ) * s2) = f * t + C (p : ℤ) * (g * s2 - m * t) := by
          rw [hsplit]; ring
        rw [hgh]
        simp only [map_add, map_mul, Polynomial.aeval_C, show Polynomial.aeval θ f = 0 from minpoly.aeval ℤ θ,
          zero_mul, zero_add]
        simp
      have hx'_eq : x' = Polynomial.aeval θ (g * s2 - m * t) := mul_left_cancel₀ hp_ne_O hcalc
      exact hx'_nmem (hx'_eq ▸ Polynomial.aeval_mem_adjoin_singleton ℤ θ)
    -- Pick an irreducible `π` whose multiplicity in `hP` strictly exceeds its multiplicity in `qP`
    have hqP_ne : qP ≠ 0 := fun h0 => hhP_ndvd_qP (h0 ▸ dvd_zero hP)
    have hex_pi : ∃ π : Polynomial (ZMod p),
        Irreducible π ∧
        ∃ a : ℕ,
          (∃ q'P : Polynomial (ZMod p), qP = π ^ a * q'P ∧ ¬ π ∣ q'P) ∧
          (∃ tP : Polynomial (ZMod p), hP = π ^ (a + 1) * tP) := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hhP_ne hqP_ne,
        Multiset.le_iff_count] at hhP_ndvd_qP
      push Not at hhP_ndvd_qP
      obtain ⟨π, hπ_lt⟩ := hhP_ndvd_qP
      have hπ_mem : π ∈ UniqueFactorizationMonoid.normalizedFactors hP :=
        Multiset.count_pos.mp (Nat.zero_le _ |>.trans_lt hπ_lt)
      have hπ_irred : Irreducible π :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor π hπ_mem
      set a := Multiset.count π (UniqueFactorizationMonoid.normalizedFactors qP)
      have hπ_norm : normalize π = π :=
        UniqueFactorizationMonoid.normalize_normalized_factor π hπ_mem
      have ha_eq : emultiplicity π qP = a := by
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hπ_irred hqP_ne,
          hπ_norm]
      have hb_eq : emultiplicity π hP =
          (Multiset.count π (UniqueFactorizationMonoid.normalizedFactors hP) : ℕ) := by
        rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hπ_irred hhP_ne,
          hπ_norm]
      have hq_dvd : π ^ a ∣ qP := pow_dvd_iff_le_emultiplicity.mpr (by rw [ha_eq])
      have hq_ndvd : ¬ π ^ (a + 1) ∣ qP := by
        rw [pow_dvd_iff_le_emultiplicity, ha_eq]
        exact_mod_cast Nat.not_succ_le_self a
      have hh_dvd : π ^ (a + 1) ∣ hP := by
        rw [pow_dvd_iff_le_emultiplicity, hb_eq]
        exact_mod_cast hπ_lt
      obtain ⟨q'P, hq'P⟩ := hq_dvd
      obtain ⟨tP, htP⟩ := hh_dvd
      have hπ_ndvd_q' : ¬ π ∣ q'P := by
        intro hd
        obtain ⟨c, rfl⟩ := hd
        exact hq_ndvd ⟨c, by rw [hq'P, pow_succ]; ring⟩
      exact ⟨π, hπ_irred, a, ⟨q'P, hq'P, hπ_ndvd_q'⟩, ⟨tP, htP⟩⟩
    obtain ⟨π, hπ_irred, a, ⟨q'P, hq'P, hπ_ndvd_q'⟩, ⟨tP, htP⟩⟩ := hex_pi
    have hπ_h : π ∣ hP := dvd_trans (dvd_pow_self π (Nat.succ_ne_zero a)) ⟨tP, htP⟩
    have hπ_g : π ∣ gP := hh_rad π hπ_irred hπ_h
    have hq_rel : qP * tP * π = hP * q'P := by
      rw [hq'P, htP, pow_succ]
      ring
    obtain ⟨PiLift, hPiLift⟩ := lift_poly_zmod p π
    obtain ⟨q', hq'⟩ := lift_poly_zmod p q'P
    obtain ⟨t, ht⟩ := lift_poly_zmod p tP
    obtain ⟨wZ, hwZ⟩ := eq_add_C_mul_of_map_zmod_eq (p := p) (a := q * t * PiLift) (b := h * q') (by
      simp only [Polynomial.map_mul, hq, ht, hPiLift, hq', hq_rel, hP, φ])
    -- Set `y := x' * aeval θ t ∈ 𝓞 K`: then `y * aeval θ PiLift = aeval θ (g * wZ - m * q')`
    set y : 𝓞 K := x' * Polynomial.aeval θ t
    have hyPi : y * Polynomial.aeval θ PiLift = Polynomial.aeval θ (g * wZ - m * q') := by
      apply mul_left_cancel₀ hp_ne_O
      calc
        (p : 𝓞 K) * (y * Polynomial.aeval θ PiLift)
            = ((p : 𝓞 K) * x') * Polynomial.aeval θ (t * PiLift) := by simp [y]; ring
        _ = Polynomial.aeval θ (g * (q * t * PiLift)) := by rw [hpx']; simp [mul_assoc]
        _ = Polynomial.aeval θ (g * (h * q' + C (p : ℤ) * wZ)) := by rw [hwZ]
        _ = Polynomial.aeval θ (f * q' + C (p : ℤ) * (g * wZ - m * q')) := by
              congr 1; rw [hsplit]; ring
        _ = (p : 𝓞 K) * Polynomial.aeval θ (g * wZ - m * q') := by
              simp only [map_add, map_mul, Polynomial.aeval_C,
                show Polynomial.aeval θ f = 0 from minpoly.aeval ℤ θ, zero_mul, zero_add]
              simp
    -- Plug `y` into its monic minimal polynomial over `ℤ`, multiplied by `(aeval θ PiLift)^dy`
    have hmin_y := minpoly.monic y.isIntegral
    set dy : ℕ := (minpoly ℤ y).natDegree
    have hdy_pos : 0 < dy := minpoly.natDegree_pos y.isIntegral
    have hpoly_y : ∃ T : Polynomial ℤ,
        Polynomial.aeval θ ((g * wZ - m * q') ^ dy + PiLift * T) = 0 := by
      set Py := minpoly ℤ y
      refine ⟨∑ i ∈ Finset.range dy,
          C (Py.coeff i) * PiLift ^ (dy - 1 - i) * (g * wZ - m * q') ^ i, ?_⟩
      have hPy_eval : Polynomial.aeval y Py = 0 := minpoly.aeval ℤ y
      have hPy_exp : y ^ dy + ∑ i ∈ Finset.range dy, (Py.coeff i) • y ^ i = 0 := by
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
          show Py.coeff dy = 1 from hmin_y.coeff_natDegree, one_smul, add_comm] at hPy_eval
        exact hPy_eval
      have hmul := congrArg (fun z => (Polynomial.aeval θ PiLift) ^ dy * z) hPy_exp
      rw [mul_zero, mul_add, ← mul_pow, mul_comm (Polynomial.aeval θ PiLift) y, hyPi, Finset.mul_sum] at hmul
      simp only [map_add, map_pow, map_mul, Polynomial.aeval_C, map_sum]
      rw [← hmul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < dy := Finset.mem_range.mp hi
      have hsplit_pow : (Polynomial.aeval θ PiLift) ^ dy =
          Polynomial.aeval θ PiLift * (Polynomial.aeval θ PiLift) ^ (dy - 1 - i) *
            (Polynomial.aeval θ PiLift) ^ i := by
        rw [← pow_succ', ← pow_add]
        congr 1; omega
      rw [hsplit_pow, zsmul_eq_mul, ← hyPi, mul_pow]
      simp only [eq_intCast]
      ring
    obtain ⟨T, hT⟩ := hpoly_y
    have hf_dvd_y : f ∣ (g * wZ - m * q') ^ dy + PiLift * T :=
      minpoly.isIntegrallyClosed_dvd θ.isIntegral hT
    have hπ_dvd_y : π ∣ (gP * wZ.map φ - mP * q'P) ^ dy + π * T.map φ := by
      have h1 : π ∣ fP := dvd_trans hπ_g (hfP_eq ▸ dvd_mul_right gP hP)
      have h2 := Polynomial.map_dvd φ hf_dvd_y
      simpa [fP, gP, mP, φ, hq', hPiLift] using dvd_trans h1 h2
    have hπ_dvd_pow : π ∣ (gP * wZ.map φ - mP * q'P) ^ dy :=
      (dvd_add_left (dvd_mul_right π (T.map φ))).mp hπ_dvd_y
    have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ_irred
    have hπ_dvd_diff : π ∣ gP * wZ.map φ - mP * q'P := hπ_prime.dvd_of_dvd_pow hπ_dvd_pow
    have hπ_dvd_mq : π ∣ mP * q'P := by
      have h1 := dvd_sub (dvd_mul_of_dvd_left hπ_g (wZ.map φ)) hπ_dvd_diff
      simpa using h1
    have hπ_m : π ∣ mP := (hπ_prime.dvd_or_dvd hπ_dvd_mq).resolve_right hπ_ndvd_q'
    have hπ_one : π ∣ (1 : Polynomial (ZMod p)) := by
      rw [← huvw]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_right hπ_g u) (dvd_mul_of_dvd_right hπ_h v))
        (dvd_mul_of_dvd_right hπ_m w)
    exact hπ_irred.not_isUnit (isUnit_of_dvd_one hπ_one)

-- ============================================================================
-- Section 4: Stickelberger's Theorem (1897) (`Tier F1`)
-- ============================================================================

/-- **Stickelberger's Theorem (1897) (`Tier F1`):**
For every number field `K`, the absolute discriminant satisfies
`NumberField.discr K % 4 = 0 ∨ NumberField.discr K % 4 = 1`. -/
theorem stickelberger_discr_mod_four (K : Type*) [Field K] [NumberField K] :
    NumberField.discr K % 4 = 0 ∨ NumberField.discr K % 4 = 1 := by
  let E := AlgebraicClosure K
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ K E
  have : Normal ℚ E :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let L := IntermediateField.normalClosure ℚ K E
  have : IsGalois ℚ L := IsGalois.normalClosure_of_isSeparable ℚ K E
  have : FiniteDimensional ℚ L := normalClosure.is_finiteDimensional ℚ K E
  let b := RingOfIntegers.basis K
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hcard : Fintype.card (K →ₐ[ℚ] E) = Fintype.card ι := by
    rw [AlgHom.card ℚ K E, ← RingOfIntegers.rank K, Module.finrank_eq_card_chooseBasisIndex]
  let eE : ι ≃ (K →ₐ[ℚ] E) := (Fintype.equivOfCardEq hcard).symm
  -- Lift every embedding `eE i : K →ₐ[ℚ] E` into the finite Galois normal closure `L`
  let eL : ι → (K →ₐ[ℚ] L) := fun i =>
    (normalClosure.algHomEquiv (F := ℚ) (K := K) (L := E)).symm (eE i)
  have heL_val : ∀ (i : ι) (x : K), (eL i x : E) = eE i x := fun _ _ => rfl
  let M_L : Matrix ι ι L := Matrix.of fun i j => eL j (b i : K)
  let evenPerms : Finset (Equiv.Perm ι) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = 1
  let oddPerms : Finset (Equiv.Perm ι) := Finset.univ.filter fun σ => Equiv.Perm.sign σ = -1
  set P : L := ∑ σ ∈ evenPerms, ∏ i : ι, M_L (σ i) i
  set N : L := ∑ σ ∈ oddPerms, ∏ i : ι, M_L (σ i) i
  have hdet_eq : M_L.det = P - N := by
    rw [Matrix.det_apply]
    have hpart : (Finset.univ : Finset (Equiv.Perm ι)) = evenPerms ∪ oddPerms := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, evenPerms, oddPerms]
      exact iff_of_true trivial (Int.units_eq_one_or (Equiv.Perm.sign σ))
    have hdisj : Disjoint evenPerms oddPerms := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      rw [h1] at h2
      exact absurd h2 (by decide)
    rw [hpart, Finset.sum_union hdisj, sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      have hs : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp hσ).2
      simp [hs]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hs : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp hσ).2
      simp [hs]
  -- Every `τ ∈ Gal(L / ℚ)` permutes the embeddings `eL` by some `π ∈ Equiv.Perm ι`,
  -- leaving `{P, N}` invariant (fixing both if `sign π = 1`, swapping them if `sign π = -1`)
  have hgal_action : ∀ τ : L ≃ₐ[ℚ] L,
      (τ P = P ∧ τ N = N) ∨ (τ P = N ∧ τ N = P) := by
    intro τ
    let act : ι → ι := fun i => eE.symm (L.val.comp (τ.toAlgHom.comp (eL i)))
    have hact_spec : ∀ (i : ι) (x : K), τ (eL i x) = eL (act i) x := by
      intro i x
      apply Subtype.ext
      change (L.val.comp (τ.toAlgHom.comp (eL i))) x = eE (act i) x
      simp [act]
    have hact_inj : Function.Injective act := by
      intro i j hij
      apply eE.injective
      ext x
      have h1 : τ (eL i x) = τ (eL j x) := by rw [hact_spec, hact_spec, hij]
      have h2 : eL i x = eL j x := τ.injective h1
      exact congrArg Subtype.val h2
    let π : Equiv.Perm ι := Equiv.ofBijective act (Finite.injective_iff_bijective.mp hact_inj)
    have hτ_term : ∀ σ : Equiv.Perm ι,
        τ (∏ i : ι, M_L (σ i) i) = ∏ j : ι, M_L ((σ * π⁻¹) j) j := by
      intro σ
      rw [map_prod]
      calc
        ∏ i : ι, τ (eL i (b (σ i) : K))
            = ∏ i : ι, eL (π i) (b (σ i) : K) := by
                refine Finset.prod_congr rfl fun i _ => hact_spec i _
        _ = ∏ j : ι, eL j (b (σ (π⁻¹ j)) : K) := by
              refine Fintype.prod_equiv π _ _ fun i => ?_
              simp
        _ = ∏ j : ι, M_L ((σ * π⁻¹) j) j := rfl
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ1 | hπm1
    · left
      have hsign_inv : Equiv.Perm.sign π⁻¹ = 1 := by rw [map_inv, hπ1, inv_one]
      constructor
      · rw [map_sum]
        refine Finset.sum_bij (fun σ _ => σ * π⁻¹) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hsign_inv, mul_one,
            evenPerms] at hσ ⊢
          exact hσ
        · intro σ1 _ σ2 _ h; exact mul_right_cancel h
        · intro σ hσ
          refine ⟨σ * π, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hπ1, mul_one,
            evenPerms] at hσ ⊢
          exact hσ
        · intro σ _; exact hτ_term σ
      · rw [map_sum]
        refine Finset.sum_bij (fun σ _ => σ * π⁻¹) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hsign_inv, mul_one,
            oddPerms] at hσ ⊢
          exact hσ
        · intro σ1 _ σ2 _ h; exact mul_right_cancel h
        · intro σ hσ
          refine ⟨σ * π, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hπ1, mul_one,
            oddPerms] at hσ ⊢
          exact hσ
        · intro σ _; exact hτ_term σ
    · right
      have hsign_inv : Equiv.Perm.sign π⁻¹ = -1 := by rw [map_inv, hπm1]; decide
      constructor
      · rw [map_sum]
        refine Finset.sum_bij (fun σ _ => σ * π⁻¹) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hsign_inv,
            evenPerms, oddPerms] at hσ ⊢
          rw [hσ, one_mul]
        · intro σ1 _ σ2 _ h; exact mul_right_cancel h
        · intro σ hσ
          refine ⟨σ * π, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hπm1,
            evenPerms, oddPerms] at hσ ⊢
          rw [hσ]; decide
        · intro σ _; exact hτ_term σ
      · rw [map_sum]
        refine Finset.sum_bij (fun σ _ => σ * π⁻¹) ?_ ?_ ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hsign_inv,
            evenPerms, oddPerms] at hσ ⊢
          rw [hσ]; decide
        · intro σ1 _ σ2 _ h; exact mul_right_cancel h
        · intro σ hσ
          refine ⟨σ * π, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hπm1,
            evenPerms, oddPerms] at hσ ⊢
          rw [hσ, one_mul]
        · intro σ _; exact hτ_term σ
  have hsum_fixed : ∀ τ : L ≃ₐ[ℚ] L, τ (P + N) = P + N := by
    intro τ
    rw [map_add]
    rcases hgal_action τ with ⟨hP, hN⟩ | ⟨hP, hN⟩
    · rw [hP, hN]
    · rw [hP, hN, add_comm]
  have hprod_fixed : ∀ τ : L ≃ₐ[ℚ] L, τ (P * N) = P * N := by
    intro τ
    rw [map_mul]
    rcases hgal_action τ with ⟨hP, hN⟩ | ⟨hP, hN⟩
    · rw [hP, hN]
    · rw [hP, hN, mul_comm]
  obtain ⟨q1, hq1⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (P + N)).mpr hsum_fixed)
  obtain ⟨q2, hq2⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed (P * N)).mpr hprod_fixed)
  -- Both `P` and `N` are integral over `ℤ`, hence `q1, q2 ∈ ℚ` are integral over `ℤ` ⇒ in `ℤ`
  have hM_int : ∀ i j : ι, IsIntegral ℤ (M_L i j) := fun i j =>
    ((b i).2).map ((eL j).restrictScalars ℤ)
  have hP_int : IsIntegral ℤ P :=
    IsIntegral.sum _ fun σ _ => IsIntegral.prod _ fun i _ => hM_int (σ i) i
  have hN_int : IsIntegral ℤ N :=
    IsIntegral.sum _ fun σ _ => IsIntegral.prod _ fun i _ => hM_int (σ i) i
  have hq1_int : IsIntegral ℤ q1 := by
    rw [← isIntegral_algebraMap_iff (B := L), hq1]
    exact hP_int.add hN_int
  have hq2_int : IsIntegral ℤ q2 := by
    rw [← isIntegral_algebraMap_iff (B := L), hq2]
    exact hP_int.mul hN_int
  obtain ⟨s, hs⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq1_int
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq2_int
  -- Compare `discr K = (det M_L)^2 = (P - N)^2 = (P + N)^2 - 4 P N = s^2 - 4 t` in `E`
  have hdiscr_E : ((NumberField.discr K : ℤ) : E) = ((s ^ 2 - 4 * t : ℤ) : E) := by
    have h1 : (NumberField.discr K : ℚ) = Algebra.discr ℚ (integralBasis K) :=
      NumberField.coe_discr K
    have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ E (integralBasis K) eE
    have hM_eq : M_L.map L.val = Algebra.embeddingsMatrixReindex ℚ E (integralBasis K) eE := by
      ext i j
      simp [M_L, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix, heL_val,
        integralBasis_apply, b]
    have hdet_E : (M_L.det : E) = (Algebra.embeddingsMatrixReindex ℚ E (integralBasis K) eE).det := by
      rw [← hM_eq]
      exact RingHom.map_det L.val.toRingHom M_L
    have hcast_discr : ((NumberField.discr K : ℤ) : E) = algebraMap ℚ E (NumberField.discr K : ℚ) := by
      simp
    rw [hcast_discr, h1, h2, ← hdet_E, hdet_eq]
    have halg : (P - N) ^ 2 = (P + N) ^ 2 - 4 * (P * N) := by ring
    have hPN_s : ((P + N : L) : E) = (s : E) := by
      rw [← hq1, ← hs]
      simp
    have hPN_t : ((P * N : L) : E) = (t : E) := by
      rw [← hq2, ← ht]
      simp
    calc
      ((P - N : L) : E) ^ 2 = (((P - N) ^ 2 : L) : E) := by simp
      _ = (((P + N) ^ 2 - 4 * (P * N) : L) : E) := by rw [halg]
      _ = ((P + N : L) : E) ^ 2 - 4 * ((P * N : L) : E) :=
            (map_sub L.val _ _).trans (by rw [map_pow, map_mul, map_ofNat]; rfl)
      _ = (s : E) ^ 2 - 4 * (t : E) := by rw [hPN_s, hPN_t]
      _ = ((s ^ 2 - 4 * t : ℤ) : E) := by push_cast; ring
  have hdiscr_eq : NumberField.discr K = s ^ 2 - 4 * t := Int.cast_injective hdiscr_E
  have hsq : s ^ 2 - 4 * t = 4 * ((s / 4) * (4 * (s / 4) + 2 * (s % 4)) - t) + (s % 4) ^ 2 := by
    have hs4 : s = 4 * (s / 4) + s % 4 := by omega
    conv_lhs => rw [hs4]
    ring
  rw [hdiscr_eq, hsq]
  have hlt : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hlt with h | h | h | h <;> rw [h] <;> omega

-- ============================================================================
-- Section 5: Pure-Kernel `decide` Dedekind & Lucas Certifiers (`0 native_decide`)
-- ============================================================================

/-- Convert a little-endian integer coefficient list `[a_0, a_1, ...]` to `Polynomial ℤ`. -/
noncomputable def listToIntPoly : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: as => C a + X * listToIntPoly as

/-- Structural-recursion integer list addition. -/
def addIntList : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys' => (x + y) :: addIntList xs ys'

/-- Structural-recursion integer list scalar multiplication. -/
def scaleIntList (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: scaleIntList c xs

/-- Structural-recursion integer list polynomial multiplication. -/
def mulIntList : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => addIntList (scaleIntList x ys) (0 :: mulIntList xs ys)

/-- Single-argument zero check for `List ℤ`. -/
def allZeroInt : List ℤ → Bool
  | [] => true
  | x :: xs => (x == 0) && allZeroInt xs

/-- Structural equality of `List ℤ` polynomials (ignoring trailing zeros). -/
def eqIntList : List ℤ → List ℤ → Bool
  | [], ys => allZeroInt ys
  | x :: xs, ys =>
    match ys with
    | [] => (x == 0) && allZeroInt xs
    | y :: ys' => (x == y) && eqIntList xs ys'

/-- Formal derivative of a `List ℕ` polynomial mod `p` (shifted by index `k`). -/
def derivModListAux (p : ℕ) (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => ((a * k) % p) :: derivModListAux p (k + 1) as

/-- Formal derivative of a `List ℕ` polynomial mod `p`. -/
def derivModList (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | _ :: as => derivModListAux p 1 as

/-- Natural-number polynomial exponentiation in `List ℕ` mod `p`. -/
def powZModList (p : ℕ) (g : List ℕ) : ℕ → List ℕ
  | 0 => [1 % p]
  | k + 1 => MorpheusMathlib.DedekindGalois.mulZModList p g (powZModList p g k)

/-- Convert `List ℤ` to `List ℕ` reduced mod `p` (`Int.toNat (x % p)`). -/
def intListMod (p : ℕ) : List ℤ → List ℕ
  | [] => []
  | x :: xs => (x % (p : ℤ)).toNat :: intListMod p xs

/-- Pure-kernel `Bool` verifier for Dedekind's 1878 `p`-maximality certificate:
checks (1) `f = g * h + p * m` in `ℤ[X]`, (2) `ug * g + vg * deriv(g) ≡ 1 (mod p)`
(proving `Squarefree g_bar`), (3) `h * qpow ≡ g ^ N (mod p)` (proving `rad(h_bar) ∣ g_bar`),
and (4) `u * g + v * h + w * m ≡ 1 (mod p)`. -/
def checkDedekindMaximal (p N : ℕ) (fl gl hl ml : List ℤ)
    (ug vg qpow u v w : List ℕ) : Bool :=
  let gN := intListMod p gl
  let hN := intListMod p hl
  let mN := intListMod p ml
  let c1 := eqIntList fl (addIntList (mulIntList gl hl) (scaleIntList (p : ℤ) ml))
  let c2 := MorpheusMathlib.DedekindGalois.eqZModList p
    (MorpheusMathlib.DedekindGalois.addZModList p
      (MorpheusMathlib.DedekindGalois.mulZModList p ug gN)
      (MorpheusMathlib.DedekindGalois.mulZModList p vg (derivModList p gN))) [1]
  let c3 := MorpheusMathlib.DedekindGalois.eqZModList p
    (MorpheusMathlib.DedekindGalois.mulZModList p hN qpow)
    (powZModList p gN N)
  let c4 := MorpheusMathlib.DedekindGalois.eqZModList p
    (MorpheusMathlib.DedekindGalois.addZModList p
      (MorpheusMathlib.DedekindGalois.addZModList p
        (MorpheusMathlib.DedekindGalois.mulZModList p u gN)
        (MorpheusMathlib.DedekindGalois.mulZModList p v hN))
      (MorpheusMathlib.DedekindGalois.mulZModList p w mN)) [1]
  c1 && c2 && c3 && c4

private lemma listToIntPoly_add (xs ys : List ℤ) :
    listToIntPoly (addIntList xs ys) = listToIntPoly xs + listToIntPoly ys := by
  induction xs generalizing ys with
  | nil => simp [addIntList, listToIntPoly]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addIntList, listToIntPoly]
    | cons y ys' =>
      simp only [addIntList, listToIntPoly, ih, map_add]
      ring

private lemma listToIntPoly_scale (c : ℤ) (xs : List ℤ) :
    listToIntPoly (scaleIntList c xs) = C c * listToIntPoly xs := by
  induction xs with
  | nil => simp [scaleIntList, listToIntPoly]
  | cons x xs ih =>
    simp only [scaleIntList, listToIntPoly, ih, map_mul]
    ring

private lemma listToIntPoly_mul (xs ys : List ℤ) :
    listToIntPoly (mulIntList xs ys) = listToIntPoly xs * listToIntPoly ys := by
  induction xs with
  | nil => simp [mulIntList, listToIntPoly]
  | cons x xs ih =>
    simp only [mulIntList, listToIntPoly_add, listToIntPoly_scale, listToIntPoly, ih, map_zero,
      zero_add]
    ring

private lemma listToIntPoly_eq_zero_of_allZeroInt {xs : List ℤ} (h : allZeroInt xs = true) :
    listToIntPoly xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [allZeroInt, Bool.and_eq_true, beq_iff_eq] at h
    simp [listToIntPoly, h.1, ih h.2]

private lemma listToIntPoly_eq_of_eqIntList {xs ys : List ℤ} (h : eqIntList xs ys = true) :
    listToIntPoly xs = listToIntPoly ys := by
  induction xs generalizing ys with
  | nil =>
    simp only [eqIntList] at h
    rw [listToIntPoly, listToIntPoly_eq_zero_of_allZeroInt h]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [eqIntList, Bool.and_eq_true, beq_iff_eq] at h
      simp [listToIntPoly, h.1, listToIntPoly_eq_zero_of_allZeroInt h.2]
    | cons y ys' =>
      simp only [eqIntList, Bool.and_eq_true, beq_iff_eq] at h
      simp [listToIntPoly, h.1, ih h.2]

private lemma listToZModPoly_intListMod (p : ℕ) [hp : Fact p.Prime] (xs : List ℤ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p (intListMod p xs) =
      (listToIntPoly xs).map (Int.castRingHom (ZMod p)) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.out.pos
  induction xs with
  | nil => simp [intListMod, listToIntPoly, MorpheusMathlib.DedekindGalois.listToZModPoly]
  | cons x xs ih =>
    simp only [intListMod, listToIntPoly, MorpheusMathlib.DedekindGalois.listToZModPoly,
      Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ih,
      Int.coe_castRingHom]
    congr 2
    have hnn : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x hp_pos.ne'
    have hcast : (((x % (p : ℤ)).toNat : ℤ) : ZMod p) = (x : ZMod p) := by
      rw [Int.toNat_of_nonneg hnn]
      exact ZMod.intCast_mod x p
    simpa only [Int.cast_natCast] using hcast

private lemma listToZModPoly_derivAux (p k : ℕ) (xs : List ℕ) :
    X ^ k * MorpheusMathlib.DedekindGalois.listToZModPoly p (derivModListAux p (k + 1) xs) =
      Polynomial.derivative (X ^ (k + 1) * MorpheusMathlib.DedekindGalois.listToZModPoly p xs) := by
  induction xs generalizing k with
  | nil => simp [derivModListAux, MorpheusMathlib.DedekindGalois.listToZModPoly]
  | cons a as ih =>
    simp only [derivModListAux, MorpheusMathlib.DedekindGalois.listToZModPoly,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    have h1 := ih (k + 1)
    have hmod : (((a * (k + 1)) % p : ℕ) : ZMod p) = (a : ZMod p) * ((k + 1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod]; push_cast; ring
    rw [hmod, mul_add, ← mul_assoc]
    have hleft : X ^ k * C ((a : ZMod p) * ((k + 1 : ℕ) : ZMod p)) =
        C ((k + 1 : ℕ) : ZMod p) * X ^ k * C (a : ZMod p) := by
      simp [map_mul]; ring
    rw [hleft]
    have hright : X ^ k * X *
        MorpheusMathlib.DedekindGalois.listToZModPoly p (derivModListAux p (k + 2) as) =
        Polynomial.derivative (X ^ (k + 2) *
          MorpheusMathlib.DedekindGalois.listToZModPoly p as) := by
      rw [← h1]; ring
    rw [hright, Polynomial.derivative_mul, Polynomial.derivative_X_pow]
    have hcast : ((k + 2 : ℕ) : ZMod p) = ((k + 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
    rw [hcast, show k + 2 - 1 = k + 1 from rfl]
    simp only [map_add, map_one, Polynomial.derivative_X, one_mul]
    ring

private lemma listToZModPoly_deriv (p : ℕ) (xs : List ℕ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p (derivModList p xs) =
      Polynomial.derivative (MorpheusMathlib.DedekindGalois.listToZModPoly p xs) := by
  cases xs with
  | nil => simp [derivModList, MorpheusMathlib.DedekindGalois.listToZModPoly]
  | cons a as =>
    simp only [derivModList, MorpheusMathlib.DedekindGalois.listToZModPoly,
      Polynomial.derivative_add, Polynomial.derivative_C, zero_add]
    have h1 := listToZModPoly_derivAux p 0 as
    simpa using h1

private lemma local_listToZModPoly_eq_zero_of_allZeroMod (p : ℕ) (l : List ℕ)
    (h : MorpheusMathlib.DedekindGalois.allZeroMod p l = true) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [MorpheusMathlib.DedekindGalois.allZeroMod, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : ZMod p) = 0 := by rw [← ZMod.natCast_mod, h.1, Nat.cast_zero]
    simp [MorpheusMathlib.DedekindGalois.listToZModPoly, hx, ih h.2]

private lemma local_listToZModPoly_eq_of_eqZModList {p : ℕ} {a b : List ℕ}
    (h : MorpheusMathlib.DedekindGalois.eqZModList p a b = true) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p a =
      MorpheusMathlib.DedekindGalois.listToZModPoly p b := by
  induction a generalizing b with
  | nil => exact (local_listToZModPoly_eq_zero_of_allZeroMod p b h).symm
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [MorpheusMathlib.DedekindGalois.eqZModList, Bool.and_eq_true, beq_iff_eq] at h
      have hx : (x : ZMod p) = 0 := by rw [← ZMod.natCast_mod, h.1, Nat.cast_zero]
      simp [MorpheusMathlib.DedekindGalois.listToZModPoly, hx,
        local_listToZModPoly_eq_zero_of_allZeroMod p xs h.2]
    | cons y ys =>
      simp only [MorpheusMathlib.DedekindGalois.eqZModList, Bool.and_eq_true, beq_iff_eq] at h
      have hxy : (x : ZMod p) = (y : ZMod p) := by
        rw [← ZMod.natCast_mod x p, ← ZMod.natCast_mod y p, h.1]
      simp only [MorpheusMathlib.DedekindGalois.listToZModPoly, hxy, ih h.2]

private lemma local_listToZModPoly_map_mod (p : ℕ) (l : List ℕ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p (l.map (· % p)) =
      MorpheusMathlib.DedekindGalois.listToZModPoly p l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, MorpheusMathlib.DedekindGalois.listToZModPoly, ih]
    congr 1; rw [ZMod.natCast_mod]

private lemma local_listToZModPoly_add (p : ℕ) (a b : List ℕ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p
        (MorpheusMathlib.DedekindGalois.addZModList p a b) =
      MorpheusMathlib.DedekindGalois.listToZModPoly p a +
        MorpheusMathlib.DedekindGalois.listToZModPoly p b := by
  induction a generalizing b with
  | nil =>
    simp [MorpheusMathlib.DedekindGalois.addZModList, MorpheusMathlib.DedekindGalois.listToZModPoly,
      local_listToZModPoly_map_mod]
  | cons x xs ih =>
    cases b with
    | nil =>
      simp [MorpheusMathlib.DedekindGalois.addZModList,
        MorpheusMathlib.DedekindGalois.listToZModPoly, local_listToZModPoly_map_mod]
    | cons y ys =>
      simp only [MorpheusMathlib.DedekindGalois.addZModList,
        MorpheusMathlib.DedekindGalois.listToZModPoly, ih, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

private lemma local_listToZModPoly_scale (p c : ℕ) (l : List ℕ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p
        (MorpheusMathlib.DedekindGalois.scaleZModList p c l) =
      C (c : ZMod p) * MorpheusMathlib.DedekindGalois.listToZModPoly p l := by
  induction l with
  | nil =>
    simp [MorpheusMathlib.DedekindGalois.scaleZModList,
      MorpheusMathlib.DedekindGalois.listToZModPoly]
  | cons a t ih =>
    simp only [MorpheusMathlib.DedekindGalois.scaleZModList, List.map_cons,
      MorpheusMathlib.DedekindGalois.listToZModPoly] at ih ⊢
    rw [ih, ZMod.natCast_mod, Nat.cast_mul, map_mul]; ring

private lemma local_listToZModPoly_mul (p : ℕ) (a b : List ℕ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p
        (MorpheusMathlib.DedekindGalois.mulZModList p a b) =
      MorpheusMathlib.DedekindGalois.listToZModPoly p a *
        MorpheusMathlib.DedekindGalois.listToZModPoly p b := by
  induction a with
  | nil =>
    simp [MorpheusMathlib.DedekindGalois.mulZModList, MorpheusMathlib.DedekindGalois.listToZModPoly]
  | cons x xs ih =>
    simp only [MorpheusMathlib.DedekindGalois.mulZModList, local_listToZModPoly_add,
      local_listToZModPoly_scale, MorpheusMathlib.DedekindGalois.listToZModPoly, ih, Nat.cast_zero,
      map_zero, zero_add]
    ring

private lemma listToZModPoly_pow (p : ℕ) (g : List ℕ) (N : ℕ) :
    MorpheusMathlib.DedekindGalois.listToZModPoly p (powZModList p g N) =
      (MorpheusMathlib.DedekindGalois.listToZModPoly p g) ^ N := by
  induction N with
  | zero =>
    simp [powZModList, MorpheusMathlib.DedekindGalois.listToZModPoly, ZMod.natCast_mod]
  | succ k ih =>
    simp only [powZModList, local_listToZModPoly_mul, ih, pow_succ']

/-- **Sound Pure-Kernel `decide` Certifier for Dedekind's 1878 `p`-Maximality Criterion:**
Discharges `¬ p ∣ NumberField.RingOfIntegers.exponent θ` directly from `checkDedekindMaximal = true`. -/
theorem not_dvd_exponent_of_checkDedekind
    {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (hprim : (minpoly ℤ θ).natDegree = Module.finrank ℚ K)
    {p N : ℕ} [hp : Fact p.Prime] {fl gl hl ml : List ℤ}
    {ug vg qpow u v w : List ℕ}
    (hmin : minpoly ℤ θ = listToIntPoly fl)
    (hchk : checkDedekindMaximal p N fl gl hl ml ug vg qpow u v w = true) :
    ¬ p ∣ NumberField.RingOfIntegers.exponent θ := by
  simp only [checkDedekindMaximal, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩
  have hsplit : minpoly ℤ θ =
      listToIntPoly gl * listToIntPoly hl + C (p : ℤ) * listToIntPoly ml := by
    rw [hmin, listToIntPoly_eq_of_eqIntList hc1, listToIntPoly_add, listToIntPoly_mul,
      listToIntPoly_scale]
  have hg_sqf : Squarefree ((listToIntPoly gl).map (Int.castRingHom (ZMod p))) := by
    apply Polynomial.Separable.squarefree
    rw [Polynomial.separable_def']
    refine ⟨MorpheusMathlib.DedekindGalois.listToZModPoly p ug,
      MorpheusMathlib.DedekindGalois.listToZModPoly p vg, ?_⟩
    have h1 := local_listToZModPoly_eq_of_eqZModList hc2
    simp only [local_listToZModPoly_add, local_listToZModPoly_mul, listToZModPoly_deriv,
      listToZModPoly_intListMod] at h1
    have h2 : MorpheusMathlib.DedekindGalois.listToZModPoly p [1] = 1 := by
      simp [MorpheusMathlib.DedekindGalois.listToZModPoly]
    rw [h2] at h1
    exact h1
  have hh_rad : ∀ π : Polynomial (ZMod p), Irreducible π →
      π ∣ (listToIntPoly hl).map (Int.castRingHom (ZMod p)) →
      π ∣ (listToIntPoly gl).map (Int.castRingHom (ZMod p)) := by
    intro π hπ hd
    have h1 := local_listToZModPoly_eq_of_eqZModList hc3
    simp only [local_listToZModPoly_mul, listToZModPoly_pow,
      listToZModPoly_intListMod] at h1
    have hd_pow : π ∣ ((listToIntPoly gl).map (Int.castRingHom (ZMod p))) ^ N :=
      dvd_trans hd ⟨MorpheusMathlib.DedekindGalois.listToZModPoly p qpow, h1.symm⟩
    exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_of_dvd_pow hd_pow
  refine (not_dvd_exponent_iff_dedekind θ hprim hsplit hg_sqf hh_rad).mpr ?_
  refine ⟨MorpheusMathlib.DedekindGalois.listToZModPoly p u,
    MorpheusMathlib.DedekindGalois.listToZModPoly p v,
    MorpheusMathlib.DedekindGalois.listToZModPoly p w, ?_⟩
  have h1 := local_listToZModPoly_eq_of_eqZModList hc4
  simp only [local_listToZModPoly_add, local_listToZModPoly_mul,
    listToZModPoly_intListMod] at h1
  have h2 : MorpheusMathlib.DedekindGalois.listToZModPoly p [1] = 1 := by
    simp [MorpheusMathlib.DedekindGalois.listToZModPoly]
  rw [h2] at h1
  exact h1

/-- Structural-recursion binary exponentiation `a ^ e mod m` on `ℕ` (pure-kernel `decide` compatible). -/
def natPowModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | _, _, 0, m => 1 % m
  | fuel + 1, a, e' + 1, m =>
    let half := natPowModFuel fuel a ((e' + 1) / 2) m
    let sq := (half * half) % m
    if (e' + 1) % 2 = 0 then sq else (sq * a) % m

private lemma natPowModFuel_lt (fuel a e m : ℕ) (hm : 0 < m) :
    natPowModFuel fuel a e m < m := by
  induction fuel generalizing e with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel ih =>
    cases e with
    | zero => exact Nat.mod_lt _ hm
    | succ e' =>
      simp only [natPowModFuel]
      split_ifs <;> exact Nat.mod_lt _ hm

private lemma natPowModFuel_cast (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    ((natPowModFuel fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have h0 : e = 0 := by omega
    subst h0
    simp [natPowModFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    cases e with
    | zero => simp [natPowModFuel, ZMod.natCast_mod]
    | succ e' =>
      have hhalf_lt : (e' + 1) / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      have hhalf := ih ((e' + 1) / 2) hhalf_lt
      simp only [natPowModFuel]
      split_ifs with hmod
      · rw [ZMod.natCast_mod, Nat.cast_mul, hhalf, ← pow_add]
        congr 1; omega
      · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hhalf, ← pow_add,
          ← pow_succ]
        congr 1; omega

private lemma zmod_ne_one_of_natPowModFuel {fuel a e m : ℕ} (hm : 1 < m)
    (he : e < 2 ^ fuel) (hne : (natPowModFuel fuel a e m == 1) = false) :
    (a : ZMod m) ^ e ≠ 1 := by
  rw [← natPowModFuel_cast fuel a e m he]
  intro heq
  have hlt : natPowModFuel fuel a e m < m := natPowModFuel_lt fuel a e m (by omega)
  have h1 : (natPowModFuel fuel a e m : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using heq
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm] at h1
  simp [h1] at hne

private lemma prime_283583 : Nat.Prime 283583 := by
  refine lucas_primality 283583 (5 : ZMod 283583) ?_ ?_
  · change ((5 : ℕ) : ZMod 283583) ^ 283582 = 1
    rw [← natPowModFuel_cast 24 5 283582 283583 (by decide)]
    exact congrArg Nat.cast (by decide : natPowModFuel 24 5 283582 283583 = 1)
  · intro q hq hd
    change q ∣ 283582 at hd
    have hfac : 283582 = 2 * 13 * 13 * 839 := by norm_num
    rw [hfac] at hd
    have hq_cases : q = 2 ∨ q = 13 ∨ q = 839 := by
      have h1 := hq.dvd_mul.mp hd
      rcases h1 with h1 | h839
      · have h2 := hq.dvd_mul.mp h1
        rcases h2 with h2 | h13
        · have h3 := hq.dvd_mul.mp h2
          rcases h3 with h2' | h13'
          · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2'
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13'
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h839
    rcases hq_cases with rfl | rfl | rfl
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)

private lemma prime_5301601 : Nat.Prime 5301601 := by
  refine lucas_primality 5301601 (11 : ZMod 5301601) ?_ ?_
  · change ((11 : ℕ) : ZMod 5301601) ^ 5301600 = 1
    rw [← natPowModFuel_cast 24 11 5301600 5301601 (by decide)]
    exact congrArg Nat.cast (by decide : natPowModFuel 24 11 5301600 5301601 = 1)
  · intro q hq hd
    change q ∣ 5301600 at hd
    have hfac : 5301600 = 2 ^ 5 * 3 * 5 ^ 2 * 47 ^ 2 := by norm_num
    rw [hfac] at hd
    have hq_cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 47 := by
      rcases hq.dvd_mul.mp hd with h1 | h47
      · rcases hq.dvd_mul.mp h1 with h2 | h5
        · rcases hq.dvd_mul.mp h2 with h2p | h3
          · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h2p)
          · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h5)
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h47)
    rcases hq_cases with rfl | rfl | rfl | rfl
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)
    · exact zmod_ne_one_of_natPowModFuel (fuel := 24) (by decide) (by decide) (by decide)

-- ============================================================================
-- Section 6: Headline Paper #15 (`PC-VIII`) `NumberField` Certifications (`Tier F1`)
-- ============================================================================

private lemma discr_eq_of_prime_sq_check {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    (D : ℤ) (hdet : (MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n).det = D)
    (hcheck : ∀ (θ : 𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ)))),
      (θ : AdjoinRoot (f.map (Int.castRingHom ℚ))) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) →
      ∀ p : ℕ, p.Prime → (p : ℤ) ^ 2 ∣ D → ¬ p ∣ NumberField.RingOfIntegers.exponent θ) :
    NumberField.discr (AdjoinRoot (f.map (Int.castRingHom ℚ))) = D ∧
    ∃ (θ : 𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ)))),
      (θ : AdjoinRoot (f.map (Int.castRingHom ℚ))) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
      Algebra.adjoin ℤ ({θ} : Set (𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))) = ⊤ := by
  set fQ := f.map (Int.castRingHom ℚ)
  set K := AdjoinRoot fQ
  have hθ_int : IsIntegral ℤ (AdjoinRoot.root fQ) := by
    refine ⟨f, hf_monic, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    have hmap : f.map (algebraMap ℤ K) = fQ.map (algebraMap ℚ K) := by
      rw [Polynomial.map_map]; exact congrArg (fun ψ => f.map ψ) (RingHom.ext_int _ _)
    rw [hmap, ← Polynomial.eval₂_eq_eval_map]
    exact AdjoinRoot.eval₂_root fQ
  let θ0 : 𝓞 K := ⟨AdjoinRoot.root fQ, hθ_int⟩
  have hmain : ∀ (θ : 𝓞 K) (hθ : (θ : K) = AdjoinRoot.root fQ),
      NumberField.discr K = D ∧ Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ := by
    intro θ hθ
    obtain ⟨k, hk_pos, hD_eq, -, -, hprime_iff, hk1_iff⟩ :=
      polyHermiteMatrix_det_eq_sq_mul_discr hf_monic hf_deg θ hθ
    have hk1 : k = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hne
      have hp_sq : (p : ℤ) ^ 2 ∣ D := by
        rw [← hdet, hD_eq]
        obtain ⟨c, hc⟩ := hpk
        refine ⟨(c : ℤ) ^ 2 * NumberField.discr K, ?_⟩
        rw [hc]; push_cast; ring
      exact hcheck θ hθ p hp hp_sq ((hprime_iff p hp).mp hpk)
    rw [hk1] at hD_eq hk1_iff
    simp only [Nat.cast_one, one_pow, one_mul, hdet] at hD_eq
    exact ⟨hD_eq.symm, hk1_iff.mp rfl⟩
  exact ⟨(hmain θ0 rfl).1, ⟨θ0, rfl, (hmain θ0 rfl).2⟩⟩

private lemma monic_of_deg_and_lc {f : Polynomial ℤ} {d : ℕ}
    (hdeg : f.natDegree = d) (hlc : f.coeff d = 1) : f.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hlc]

instance instFact_pohst7 :
    Fact (Irreducible (MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.map (Int.castRingHom ℚ))) :=
  ⟨MorpheusMathlib.DedekindGalois.pohst7_irreducible_rat⟩

instance instFact_q17 :
    Fact (Irreducible (MorpheusMathlib.Paper15HermiteCerts.q17Poly.map (Int.castRingHom ℚ))) :=
  ⟨MorpheusMathlib.DedekindGalois.q17_irreducible_rat⟩

instance instFact_f29737 :
    Fact (Irreducible (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ))) :=
  ⟨MorpheusMathlib.DedekindGalois.f29737_irreducible_rat⟩

instance instFact_track2Hit09 :
    Fact (Irreducible (MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.map (Int.castRingHom ℚ))) :=
  ⟨MorpheusMathlib.DedekindGalois.track2Hit09_irreducible_rat⟩

instance instFact_track2Hit10 :
    Fact (Irreducible (MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.map (Int.castRingHom ℚ))) :=
  ⟨MorpheusMathlib.DedekindGalois.track2Hit10_irreducible_rat⟩

/-- **Paper #15 (`PC-VIII`) Positive Control `Pohst7` Exact `NumberField` Certification:**
`K = ℚ[X]/(pohst7)` is totally real, monogenic (`𝓞 K = ℤ[θ]`), and has exact Mathlib4
discriminant `NumberField.discr K = 20,134,393` (`= 71 · 283,583`, squarefree). -/
theorem pohst7_numberField_cert :
    let f := MorpheusMathlib.Paper15HermiteCerts.pohst7Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    NumberField.IsTotallyReal K ∧
    NumberField.discr K = 20134393 ∧
    ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
      Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ := by
  have hdeg : MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.natDegree = 7 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.pohst7Poly; compute_degree!
  have hmon : MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.Monic :=
    monic_of_deg_and_lc hdeg (by unfold MorpheusMathlib.Paper15HermiteCerts.pohst7Poly; compute_degree!)
  have hcert := MorpheusMathlib.Paper15HermiteCerts.pohst7_totallyReal_and_disc
  have hTR : NumberField.IsTotallyReal _ :=
    (isTotallyReal_adjoinRoot_iff_splits_real hmon).mpr hcert.1.1
  have hD := discr_eq_of_prime_sq_check hmon hdeg 20134393 hcert.2 fun _ _ p hp hp_sq _ => by
    have hnat : p ^ 2 ∣ 20134393 := by exact_mod_cast hp_sq
    have hfac : 20134393 = 71 * 283583 := by norm_num
    rw [hfac] at hnat
    have hp_dvd : p ∣ 71 * 283583 := dvd_trans (dvd_pow_self p (by decide)) hnat
    rcases hp.dvd_mul.mp hp_dvd with h71 | h283
    · have hp71 : p = 71 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h71
      subst hp71
      have hno : ¬ 71 ^ 2 ∣ 71 * 283583 := by decide
      exact hno hnat
    · have hp283 : p = 283583 := (Nat.prime_dvd_prime_iff_eq hp prime_283583).mp h283
      subst hp283
      have hno : ¬ 283583 ^ 2 ∣ 71 * 283583 := by decide
      exact hno hnat
  exact ⟨hTR, hD.1, hD.2⟩

/-- **Paper #15 (`PC-VIII`) Cyclotomic Positive Control `ℚ(ζ_17)^+` Exact `NumberField` Certification:**
`K = ℚ[X]/(q17)` is totally real, monogenic (`𝓞 K = ℤ[θ]`, certified via Dedekind at `p = 17`),
and has exact Mathlib4 discriminant `NumberField.discr K = 410,338,673` (`= 17^7`). -/
theorem q17_numberField_cert :
    let f := MorpheusMathlib.Paper15HermiteCerts.q17Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    NumberField.IsTotallyReal K ∧
    NumberField.discr K = 410338673 ∧
    ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
      Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ := by
  have hdeg : MorpheusMathlib.Paper15HermiteCerts.q17Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.q17Poly; compute_degree!
  have hmon : MorpheusMathlib.Paper15HermiteCerts.q17Poly.Monic :=
    monic_of_deg_and_lc hdeg (by unfold MorpheusMathlib.Paper15HermiteCerts.q17Poly; compute_degree!)
  have hcert := MorpheusMathlib.Paper15HermiteCerts.q17_totallyReal_and_disc
  have hTR : NumberField.IsTotallyReal _ :=
    (isTotallyReal_adjoinRoot_iff_splits_real hmon).mpr hcert.1.1
  have hfl : MorpheusMathlib.Paper15HermiteCerts.q17Poly =
      listToIntPoly [1, -4, -10, 10, 15, -6, -7, 1, 1] := by
    unfold MorpheusMathlib.Paper15HermiteCerts.q17Poly
    simp only [listToIntPoly, map_neg, map_one, map_ofNat]; ring
  have hD := discr_eq_of_prime_sq_check hmon hdeg 410338673 hcert.2 fun θ hθ p hp hp_sq => by
    have hnat : p ^ 2 ∣ 410338673 := by exact_mod_cast hp_sq
    have hfac : 410338673 = 17 ^ 7 := by norm_num
    rw [hfac] at hnat
    have hp17 : p = 17 :=
      (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        (hp.dvd_of_dvd_pow (dvd_trans (dvd_pow_self p (by decide)) hnat))
    subst hp17
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    have hmin : minpoly ℤ θ = listToIntPoly [1, -4, -10, 10, 15, -6, -7, 1, 1] := by
      rw [minpoly_int_adjoinRoot hmon θ hθ, hfl]
    have hprim : (minpoly ℤ θ).natDegree =
        Module.finrank ℚ (AdjoinRoot (MorpheusMathlib.Paper15HermiteCerts.q17Poly.map (Int.castRingHom ℚ))) := by
      rw [minpoly_int_adjoinRoot hmon θ hθ, hdeg]
      let pb := AdjoinRoot.powerBasis MorpheusMathlib.DedekindGalois.q17_irreducible_rat.ne_zero
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmon.natDegree_map (Int.castRingHom ℚ), hdeg]
    exact not_dvd_exponent_of_checkDedekind θ hprim (p := 17) (N := 7)
      (fl := [1, -4, -10, 10, 15, -6, -7, 1, 1])
      (gl := [15, 1])
      (hl := [8, 6, 8, 16, 9, 16, 3, 1])
      (ml := [-7, -6, -8, -14, -8, -15, -4, -1])
      (ug := [0]) (vg := [1]) (qpow := [1])
      (u := [13, 12, 2, 11, 10, 6, 1]) (v := [0]) (w := [1])
      hmin (by decide)
  exact ⟨hTR, hD.1, hD.2⟩

/-- **Paper #15 (`PC-VIII`, Theorem 4.1) Sole Survivor `f_29737` Complete `NumberField` Certification:**
`K = ℚ[X]/(f_29737)` is totally real, monogenic (`𝓞 K = ℤ[θ]`, certified via Dedekind at all
three prime factors `p ∈ {7, 131, 227}`), has exact Mathlib4 discriminant
`NumberField.discr K = 43,330,169,281` (`= 7^2 · 131^2 · 227^2`), AND its Galois group
`Gal(f_29737 / ℚ)` admits NO injective group homomorphism into `AGL_3(2)`. -/
theorem f29737_numberField_cert :
    let f := MorpheusMathlib.Paper15HermiteCerts.f29737Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    NumberField.IsTotallyReal K ∧
    NumberField.discr K = 43330169281 ∧
    (∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
      Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤) ∧
    (∀ φ : (f.map (Int.castRingHom ℚ)).Gal →*
      ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)), ¬ Function.Injective φ) := by
  have hdeg : MorpheusMathlib.Paper15HermiteCerts.f29737Poly.natDegree = 7 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly; compute_degree!
  have hmon : MorpheusMathlib.Paper15HermiteCerts.f29737Poly.Monic :=
    monic_of_deg_and_lc hdeg (by unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly; compute_degree!)
  have hcert := MorpheusMathlib.Paper15HermiteCerts.f29737_totallyReal_and_disc
  have hTR : NumberField.IsTotallyReal _ :=
    (isTotallyReal_adjoinRoot_iff_splits_real hmon).mpr hcert.1.1
  have hfl : MorpheusMathlib.Paper15HermiteCerts.f29737Poly =
      listToIntPoly [-11, -29, 2, 49, 18, -15, -2, 1] := by
    unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly
    simp only [listToIntPoly, map_neg, map_one, map_ofNat]; ring
  have hD := discr_eq_of_prime_sq_check hmon hdeg 43330169281 hcert.2 fun θ hθ p hp hp_sq => by
    have hnat : p ^ 2 ∣ 43330169281 := by exact_mod_cast hp_sq
    have hfac : 43330169281 = 7 ^ 2 * 131 ^ 2 * 227 ^ 2 := by norm_num
    rw [hfac] at hnat
    have hp_dvd : p ∣ 7 ^ 2 * 131 ^ 2 * 227 ^ 2 := dvd_trans (dvd_pow_self p (by decide)) hnat
    have hmin : minpoly ℤ θ = listToIntPoly [-11, -29, 2, 49, 18, -15, -2, 1] := by
      rw [minpoly_int_adjoinRoot hmon θ hθ, hfl]
    have hprim : (minpoly ℤ θ).natDegree =
        Module.finrank ℚ (AdjoinRoot (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ))) := by
      rw [minpoly_int_adjoinRoot hmon θ hθ, hdeg]
      let pb := AdjoinRoot.powerBasis MorpheusMathlib.DedekindGalois.f29737_irreducible_rat.ne_zero
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmon.natDegree_map (Int.castRingHom ℚ), hdeg]
    have hp_cases : p = 7 ∨ p = 131 ∨ p = 227 := by
      rcases hp.dvd_mul.mp hp_dvd with h1 | h227
      · rcases hp.dvd_mul.mp h1 with h7 | h131
        · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h7)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h131)
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h227)
    rcases hp_cases with rfl | rfl | rfl
    · have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
      exact not_dvd_exponent_of_checkDedekind θ hprim (p := 7) (N := 1)
        (fl := [-11, -29, 2, 49, 18, -15, -2, 1])
        (gl := [4, 3, 0, 3, 1, 1]) (hl := [6, 4, 1]) (ml := [-5, -9, -2, 4, 0, -4, -1])
        (ug := [1, 0, 0, 2]) (vg := [6, 6, 3, 3, 1]) (qpow := [3, 2, 4, 1])
        (u := [0]) (v := [2, 2, 3, 2, 5, 2]) (w := [5, 2])
        hmin (by decide)
    · have : Fact (Nat.Prime 131) := ⟨by norm_num⟩
      exact not_dvd_exponent_of_checkDedekind θ hprim (p := 131) (N := 1)
        (fl := [-11, -29, 2, 49, 18, -15, -2, 1])
        (gl := [66, 94, 16, 68, 112, 1]) (hl := [109, 17, 1]) (ml := [-55, -87, -26, -59, -102, -16, -1])
        (ug := [81, 35, 41, 32]) (vg := [17, 28, 7, 79, 46]) (qpow := [128, 47, 95, 1])
        (u := [0]) (v := [97, 105, 60, 13, 90, 26]) (w := [116, 26])
        hmin (by decide)
    · have : Fact (Nat.Prime 227) := ⟨by norm_num⟩
      exact not_dvd_exponent_of_checkDedekind θ hprim (p := 227) (N := 2)
        (fl := [-11, -29, 2, 49, 18, -15, -2, 1])
        (gl := [45, 160, 57, 80, 162, 1]) (hl := [141, 63, 1]) (ml := [-28, -112, -80, -66, -123, -46, -1])
        (ug := [54, 189, 102, 163]) (vg := [165, 208, 20, 131, 149])
        (qpow := [53, 6, 136, 52, 23, 44, 59, 34, 1])
        (u := [214, 9, 81, 88, 147, 198]) (v := [134, 85, 192, 65, 3, 197, 207, 0, 29]) (w := [135])
        hmin (by decide)
  exact ⟨hTR, hD.1, hD.2, MorpheusMathlib.DedekindGalois.f29737_gal_not_injective_AGL3_2⟩

/-- **Paper #15 (`PC-VIII`, Theorem 5.1) Track-2 Global Minimum Hit #09 `NumberField` Certification:**
For `K = ℚ[X]/(track2Hit09)` (polynomial discriminant `2^14 · 167 · 5,301,601`), proves directly
in Mathlib4: (1) `IsTotallyReal K`, (2) `2 ∣ exponent θ` (non-maximal `ℤ[θ]` via the converse
direction of Dedekind's 1878 criterion at `p = 2`), and (3) via Discriminant–Index +
Stickelberger's theorem (`167 · 5,301,601 ≡ 3 mod 4`), `NumberField.discr K ≥ 3,541,469,468 > 890,007,374 = D_MAX`! -/
theorem track2Hit09_numberField_cert :
    let f := MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    NumberField.IsTotallyReal K ∧
    3541469468 ≤ NumberField.discr K ∧
    890007374 < NumberField.discr K ∧
    ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
      2 ∣ NumberField.RingOfIntegers.exponent θ := by
  have hdeg : MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly; compute_degree!
  have hmon : MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.Monic :=
    monic_of_deg_and_lc hdeg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly; compute_degree!)
  have hcert := MorpheusMathlib.Paper15HermiteCerts.track2Hit09_totallyReal_and_disc
  have hTR : NumberField.IsTotallyReal _ :=
    (isTotallyReal_adjoinRoot_iff_splits_real hmon).mpr hcert.1.1
  set fQ := MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.map (Int.castRingHom ℚ)
  set K := AdjoinRoot fQ
  have hθ_int : IsIntegral ℤ (AdjoinRoot.root fQ) := by
    refine ⟨MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly, hmon, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    have hmap : MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.map (algebraMap ℤ K) =
        fQ.map (algebraMap ℚ K) := by
      rw [Polynomial.map_map]
      exact congrArg (fun ψ => MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.map ψ)
        (RingHom.ext_int _ _)
    rw [hmap, ← Polynomial.eval₂_eq_eval_map]
    exact AdjoinRoot.eval₂_root fQ
  let θ0 : 𝓞 K := ⟨AdjoinRoot.root fQ, hθ_int⟩
  -- Part A: `3,541,469,468 ≤ NumberField.discr K` via Discriminant–Index + Stickelberger
  have hdiscr_lb : 3541469468 ≤ NumberField.discr K := by
    obtain ⟨k, hk_pos, hD_eq, -, -, -, -⟩ :=
      polyHermiteMatrix_det_eq_sq_mul_discr hmon hdeg θ0 rfl
    rw [hcert.2] at hD_eq
    have hd_pos : 0 < NumberField.discr K := by
      have hk2_pos : (0 : ℤ) < (k : ℤ) ^ 2 := pow_pos (Int.natCast_pos.mpr hk_pos) 2
      nlinarith
    set d : ℕ := (NumberField.discr K).toNat
    have hd_cast : (d : ℤ) = NumberField.discr K := Int.toNat_of_nonneg hd_pos.le
    have hnat_eq : 14505858940928 = k ^ 2 * d := by
      have : (14505858940928 : ℤ) = ((k ^ 2 * d : ℕ) : ℤ) := by
        rw [hD_eq, ← hd_cast]; push_cast; ring
      exact_mod_cast this
    -- Since `167` and `5,301,601` are distinct primes dividing `14,505,858,940,928 = 2^14 * 167 * 5301601`
    -- to the first power only, neither can divide `k`, so both divide `d`!
    have h167_ndvd_k : ¬ 167 ∣ k := by
      intro hd
      have hsq : 167 ^ 2 ∣ 14505858940928 := by
        rw [hnat_eq]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) d
      have hno : ¬ 167 ^ 2 ∣ 14505858940928 := by decide
      exact hno hsq
    have h53_ndvd_k : ¬ 5301601 ∣ k := by
      intro hd
      have hsq : 5301601 ^ 2 ∣ 14505858940928 := by
        rw [hnat_eq]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) d
      have hno : ¬ 5301601 ^ 2 ∣ 14505858940928 := by decide
      exact hno hsq
    have h167_d : 167 ∣ d := by
      have hdiv : 167 ∣ k ^ 2 * d := by rw [← hnat_eq]; norm_num
      have hcop : Nat.Coprime 167 (k ^ 2) :=
        ((by norm_num : Nat.Prime 167).coprime_iff_not_dvd.mpr h167_ndvd_k).pow_right 2
      exact hcop.dvd_of_dvd_mul_left hdiv
    have h53_d : 5301601 ∣ d := by
      have hdiv : 5301601 ∣ k ^ 2 * d := by rw [← hnat_eq]; norm_num
      have hcop : Nat.Coprime 5301601 (k ^ 2) :=
        (prime_5301601.coprime_iff_not_dvd.mpr h53_ndvd_k).pow_right 2
      exact hcop.dvd_of_dvd_mul_left hdiv
    have hodd_d : 885367367 ∣ d := by
      have hcop : Nat.Coprime 167 5301601 := by decide
      have hmul := hcop.mul_dvd_of_dvd_of_dvd h167_d h53_d
      simpa using hmul
    obtain ⟨m, hm⟩ := hodd_d
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this, mul_zero] at hm
      omega
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      rw [hm1, mul_one] at hm
      have hstick := stickelberger_discr_mod_four K
      rw [← hd_cast, hm] at hstick
      norm_num at hstick
    have hm_ne2 : m ≠ 2 := by
      intro hm2
      rw [hm2] at hm
      have hstick := stickelberger_discr_mod_four K
      rw [← hd_cast, hm] at hstick
      norm_num at hstick
    have hm_ne3 : m ≠ 3 := by
      intro hm3
      rw [hm3] at hm
      have h2 : 3 ∣ 14505858940928 := by
        rw [hnat_eq, hm]; exact dvd_mul_of_dvd_right (dvd_mul_left 3 _) _
      norm_num at h2
    have hm_ge4 : 4 ≤ m := by omega
    rw [← hd_cast, hm]
    have : 4 * 885367367 ≤ 885367367 * m := by nlinarith
    omega
  -- Part B: `2 ∣ exponent θ` via converse of Dedekind's 1878 criterion at `p = 2`
  have h2_dvd : ∀ θ : 𝓞 K, (θ : K) = AdjoinRoot.root fQ →
      2 ∣ NumberField.RingOfIntegers.exponent θ := by
    intro θ hθ
    have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hmin : minpoly ℤ θ = MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly :=
      minpoly_int_adjoinRoot hmon θ hθ
    have hprim : (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
      rw [hmin, hdeg]
      let pb := AdjoinRoot.powerBasis MorpheusMathlib.DedekindGalois.track2Hit09_irreducible_rat.ne_zero
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmon.natDegree_map (Int.castRingHom ℚ), hdeg]
    set g : Polynomial ℤ := listToIntPoly [0, 1, 1]
    set h : Polynomial ℤ := listToIntPoly [0, 0, 1, 0, 0, 0, 1]
    set m : Polynomial ℤ := listToIntPoly [4, 8, -19, -14, 18, 6, -6, -1]
    have hsplit : minpoly ℤ θ = g * h + C (2 : ℤ) * m := by
      rw [hmin]
      unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly
      simp only [g, h, m, listToIntPoly, map_neg, map_zero, map_one, map_ofNat]
      ring
    have hg2 : g.map (Int.castRingHom (ZMod 2)) = X + X ^ 2 := by
      simp [g, listToIntPoly]; ring
    have hh2 : h.map (Int.castRingHom (ZMod 2)) = X ^ 2 + X ^ 6 := by
      simp [h, listToIntPoly]; ring
    have hg_sqf : Squarefree (g.map (Int.castRingHom (ZMod 2))) := by
      apply Polynomial.Separable.squarefree
      rw [Polynomial.separable_def']
      refine ⟨0, 1, ?_⟩
      have hderiv : Polynomial.derivative (g.map (Int.castRingHom (ZMod 2))) = 1 := by
        rw [hg2, Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_X_pow]
        simp [show (2 : ZMod 2) = 0 from rfl]
      rw [hderiv]; ring
    have hh_rad : ∀ π : Polynomial (ZMod 2), Irreducible π →
        π ∣ h.map (Int.castRingHom (ZMod 2)) → π ∣ g.map (Int.castRingHom (ZMod 2)) := by
      intro π hπ hd
      have hpow : h.map (Int.castRingHom (ZMod 2)) * X ^ 2 =
          (g.map (Int.castRingHom (ZMod 2))) ^ 4 := by
        rw [hh2, hg2]
        have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
          rw [← map_ofNat C 2]; simp [show (2 : ZMod 2) = 0 from rfl]
        linear_combination (-2 * X ^ 7 - 3 * X ^ 6 - 2 * X ^ 5) * h2
      have hd4 : π ∣ (g.map (Int.castRingHom (ZMod 2))) ^ 4 :=
        dvd_trans hd ⟨X ^ 2, hpow.symm⟩
      exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_of_dvd_pow hd4
    by_contra hndvd
    obtain ⟨u, v, w, huvw⟩ := (not_dvd_exponent_iff_dedekind θ hprim hsplit hg_sqf hh_rad).mp hndvd
    have hev0 := congrArg (Polynomial.eval (0 : ZMod 2)) huvw
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one] at hev0
    have hg0 : (g.map (Int.castRingHom (ZMod 2))).eval 0 = 0 := by
      simp [hg2]
    have hh0 : (h.map (Int.castRingHom (ZMod 2))).eval 0 = 0 := by
      simp [hh2]
    have hm0 : (m.map (Int.castRingHom (ZMod 2))).eval 0 = 0 := by
      have h4 : (4 : ZMod 2) = 0 := rfl
      simp [m, listToIntPoly, h4]
    rw [hg0, hh0, hm0] at hev0
    simp at hev0
  exact ⟨hTR, hdiscr_lb, by dsimp only [K, fQ] at hdiscr_lb; omega, ⟨θ0, rfl, h2_dvd θ0 rfl⟩⟩

/-- **Paper #15 (`PC-VIII`, Theorem 5.1) Track-2 Hit #10 Exact `NumberField` Certification:**
`K = ℚ[X]/(track2Hit10)` is totally real, monogenic (`𝓞 K = ℤ[θ]`, certified via Dedekind at all
three squared prime factors `p ∈ {2, 11, 137}`), and has exact Mathlib4 discriminant
`NumberField.discr K = 16,601,259,179,648 > 890,007,374 = D_MAX`. -/
theorem track2Hit10_numberField_cert :
    let f := MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    NumberField.IsTotallyReal K ∧
    NumberField.discr K = 16601259179648 ∧
    890007374 < NumberField.discr K ∧
    ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
      Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ := by
  have hdeg : MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly; compute_degree!
  have hmon : MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.Monic :=
    monic_of_deg_and_lc hdeg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly; compute_degree!)
  have hcert := MorpheusMathlib.Paper15HermiteCerts.track2Hit10_totallyReal_and_disc
  have hTR : NumberField.IsTotallyReal _ :=
    (isTotallyReal_adjoinRoot_iff_splits_real hmon).mpr hcert.1.1
  have hfl : MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly =
      listToIntPoly [1, -5, -23, 2, 34, 4, -11, -1, 1] := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly
    simp only [listToIntPoly, map_neg, map_one, map_ofNat]; ring
  have hD := discr_eq_of_prime_sq_check hmon hdeg 16601259179648 hcert.2 fun θ hθ p hp hp_sq => by
    have hnat : p ^ 2 ∣ 16601259179648 := by exact_mod_cast hp_sq
    have hfac : 16601259179648 = 2 ^ 7 * 11 ^ 2 * 13 * 23 * 137 ^ 2 * 191 := by norm_num
    rw [hfac] at hnat
    have hp_dvd : p ∣ 2 ^ 7 * 11 ^ 2 * 13 * 23 * 137 ^ 2 * 191 :=
      dvd_trans (dvd_pow_self p (by decide)) hnat
    have hmin : minpoly ℤ θ = listToIntPoly [1, -5, -23, 2, 34, 4, -11, -1, 1] := by
      rw [minpoly_int_adjoinRoot hmon θ hθ, hfl]
    have hprim : (minpoly ℤ θ).natDegree =
        Module.finrank ℚ (AdjoinRoot (MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.map (Int.castRingHom ℚ))) := by
      rw [minpoly_int_adjoinRoot hmon θ hθ, hdeg]
      let pb := AdjoinRoot.powerBasis MorpheusMathlib.DedekindGalois.track2Hit10_irreducible_rat.ne_zero
      rw [pb.finrank, AdjoinRoot.powerBasis_dim, hmon.natDegree_map (Int.castRingHom ℚ), hdeg]
    have hp_cases : p = 2 ∨ p = 11 ∨ p = 137 := by
      rcases hp.dvd_mul.mp hp_dvd with h1 | h191
      · rcases hp.dvd_mul.mp h1 with h2 | h137
        · rcases hp.dvd_mul.mp h2 with h3 | h23
          · rcases hp.dvd_mul.mp h3 with h4 | h13
            · rcases hp.dvd_mul.mp h4 with h2p | h11
              · left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h2p)
              · right; left; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h11)
            · have hp13 : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h13
              subst hp13; norm_num at hnat
          · have hp23 : p = 23 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h23
            subst hp23; norm_num at hnat
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h137)
      · have hp191 : p = 191 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h191
        subst hp191; norm_num at hnat
    rcases hp_cases with rfl | rfl | rfl
    · have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      exact not_dvd_exponent_of_checkDedekind θ hprim (p := 2) (N := 2)
        (fl := [1, -5, -23, 2, 34, 4, -11, -1, 1])
        (gl := [1, 0, 0, 1]) (hl := [1, 1, 1, 1, 1, 1]) (ml := [0, -3, -12, 0, 16, 1, -6, -1])
        (ug := [1]) (vg := [0, 1]) (qpow := [1, 1])
        (u := [1, 0, 1, 1, 0, 1]) (v := [0]) (w := [0, 1])
        hmin (by decide)
    · have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
      exact not_dvd_exponent_of_checkDedekind θ hprim (p := 11) (N := 1)
        (fl := [1, -5, -23, 2, 34, 4, -11, -1, 1])
        (gl := [1, 10, 5, 1, 0, 3, 1]) (hl := [1, 7, 1]) (ml := [0, -2, -9, -4, 2, 0, -3, -1])
        (ug := [1, 4, 10, 6]) (vg := [0, 3, 8, 7, 10]) (qpow := [1, 3, 5, 7, 1])
        (u := [0]) (v := [1, 8, 9, 10, 2, 5, 2]) (w := [2, 2])
        hmin (by decide)
    · have : Fact (Nat.Prime 137) := ⟨by norm_num⟩
      exact not_dvd_exponent_of_checkDedekind θ hprim (p := 137) (N := 1)
        (fl := [1, -5, -23, 2, 34, 4, -11, -1, 1])
        (gl := [12, 47, 79, 16, 105, 73, 1]) (hl := [80, 63, 1])
        (ml := [-7, -33, -68, -46, -69, -91, -35, -1])
        (ug := [103, 7, 4, 27, 30]) (vg := [67, 46, 68, 129, 26, 132])
        (qpow := [7, 67, 80, 10, 1])
        (u := [0]) (v := [34, 10, 36, 68, 100, 26, 43]) (w := [134, 43])
        hmin (by decide)
  exact ⟨hTR, hD.1, by rw [hD.1]; omega, hD.2⟩

end MorpheusMathlib.DedekindCriterion

end
