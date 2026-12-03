module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Hunter–Minkowski Geometry of Numbers on Totally Real Number Fields

Proves **Hunter's Theorem (1957)** and the **Unconditional Minkowski–Hunter Ball Theorem**
directly on Mathlib4's canonical types (`NumberField K`, `NumberField.IsTotallyReal K`,
`NumberField.RingOfIntegers`, `NumberField.discr K`, `ZLattice.covolume`,
`EuclideanSpace ℝ (Fin d)`):

1. **Canonical Centered Minkowski Energy (`t2NormField`, `t2CentField`):**
   Proves `∑ w, (mixedEmbedding K x).1 w = (Algebra.trace ℚ K x : ℝ)`, exact
   variance decomposition `t2CentField K x = t2NormField K x - Tr(x)^2 / n`,
   integer-shift & sign invariance, and the exact `2`-inert sublattice contraction
   `t2CentField K (c + 2 * β) = 4 * t2CentField K β` on `𝓞 K`.
2. **Minkowski's Ball Hermite Bound (`minkowski_isHermiteBound`):**
   Every discrete full-rank `ℤ`-lattice `Λ ⊂ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`)
   contains a nonzero vector `v ∈ Λ` with
   `‖v‖^2 ≤ (4 / (√π^d / Γ(d/2 + 1))^(2/d)) * (ZLattice.covolume Λ)^(2/d)`.
3. **Primitive-Unit Integral Basis & Projected Lattice Covolume:**
   Splits `0 → ℤ·1 → 𝓞 K → 𝓞 K / ℤ·1 → 0` via PID torsion-free freeness to build a
   `ℤ`-basis `(1, ω_1, ..., ω_{n-1})` of `𝓞 K`, proving that the orthogonal projection
   `π(𝓞 K) ⊂ 1^⊥ ≅ EuclideanSpace ℝ (Fin (n - 1))` is a discrete full-rank `ℤ`-lattice
   of exact covolume `√(|NumberField.discr K| / n)`.
4. **Hunter's Theorem (1957) (`hunter_theorem_of_hermiteBound`) & Unconditional Corollary
   (`hunter_minkowski_totallyReal`):**
   For every totally real number field `K` of degree `n ≥ 2` and any Hermite bound
   `IsHermiteBound (n - 1) γ` (in particular, unconditionally for the Minkowski ball
   constant), there exists a non-rational algebraic integer `α : 𝓞 K` (`∀ m : ℤ, α ≠ m`)
   satisfying `0 ≤ Algebra.trace ℤ (𝓞 K) α ≤ ⌊n / 2⌋`,
   `t2CentField K α ≤ γ * (|NumberField.discr K| / n)^(1 / (n - 1))`, and
   `t2NormField K α ≤ Tr(α)^2 / n + γ * (|NumberField.discr K| / n)^(1 / (n - 1))`.
5. **Paper #15 (`PC-VIII`) `E_6`/`E_7` Degree-7 and Degree-8 Corollaries:**
   Specializes `hunter_theorem_of_hermiteBound` directly to `n = 7` (`E_6`: `γ_6 = (64/3)^(1/6)`)
   and `n = 8` (`E_7`: `γ_7 = 64^(1/7)`) for `|NumberField.discr K| ≤ 890,007,374`,
   yielding `t2CentField K α < 262 / 7` (`n = 7`) and `t2CentField K α < 205 / 8` (`n = 8`).
-/

@[expose] public section

namespace MorpheusMathlib.HunterMinkowski

open scoped BigOperators Real NNReal ENNReal Classical
open Module MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

-- ============================================================================
-- 1. Canonical Centered Minkowski Energy & Trace Identities on Totally Real Fields
-- ============================================================================

section Energy

variable (K : Type*) [Field K] [NumberField K]

/-- Euclidean `T_2` norm squared `∑_σ σ(x)^2` across all real infinite places of `K`. -/
noncomputable def t2NormField (x : K) : ℝ :=
  ∑ w : {w : InfinitePlace K // IsReal w}, ((mixedEmbedding K x).1 w) ^ 2

/-- Centered Minkowski energy `T_2^cent(x) = ∑_σ (σ(x) - Tr_{K/ℚ}(x) / n)^2` on `K`. -/
noncomputable def t2CentField (x : K) : ℝ :=
  ∑ w : {w : InfinitePlace K // IsReal w},
    ((mixedEmbedding K x).1 w - (Algebra.trace ℚ K x : ℝ) / (finrank ℚ K : ℝ)) ^ 2

/-- Adding any rational integer `m : ℤ` preserves `t2CentField`. -/
theorem t2CentField_add_intCast (x : K) (m : ℤ) :
    t2CentField K (x + (m : K)) = t2CentField K x := by
  unfold t2CentField
  have hn_ne : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt Module.finrank_pos)
  have htr : Algebra.trace ℚ K (x + (m : K)) = Algebra.trace ℚ K x + (finrank ℚ K : ℚ) * (m : ℚ) := by
    rw [map_add]
    congr 1
    have hm : (m : K) = algebraMap ℚ K (m : ℚ) := by simp
    rw [hm, Algebra.trace_algebraMap, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : (mixedEmbedding K (x + (m : K))).1 w = (mixedEmbedding K x).1 w + (m : ℝ) := by
    simp [map_add]
  rw [hw, htr]
  push_cast
  congr 1
  field_simp [hn_ne]
  ring

/-- Negation preserves `t2CentField`. -/
theorem t2CentField_neg (x : K) : t2CentField K (-x) = t2CentField K x := by
  unfold t2CentField
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : (mixedEmbedding K (-x)).1 w = -(mixedEmbedding K x).1 w := by simp
  have htr : (Algebra.trace ℚ K (-x) : ℝ) = -(Algebra.trace ℚ K x : ℝ) := by simp
  rw [hw, htr]
  ring

/-- Every rational integer `m : ℤ` has zero centered Minkowski energy. -/
theorem t2CentField_intCast_eq_zero (m : ℤ) : t2CentField K (m : K) = 0 := by
  have h := t2CentField_add_intCast K 0 m
  simpa [t2CentField] using h

/-- Exact `2`-inert sublattice contraction on `𝓞 K`: if `α = c + 2 * β` with `c : ℤ` and
`β : 𝓞 K`, then `t2CentField K α = 4 * t2CentField K β` (and `β` is non-rational whenever `α` is). -/
theorem two_inert_sublattice_contraction (c : ℤ) (β : 𝓞 K) :
    t2CentField K (((c : 𝓞 K) + 2 * β : 𝓞 K) : K) = 4 * t2CentField K (β : K) ∧
    ((∀ m : ℤ, ((c : 𝓞 K) + 2 * β) ≠ (m : 𝓞 K)) → ∀ m : ℤ, β ≠ (m : 𝓞 K)) := by
  constructor
  · have hcast : (((c : 𝓞 K) + 2 * β : 𝓞 K) : K) = 2 * (β : K) + (c : K) := by
      change algebraMap (𝓞 K) K ((c : 𝓞 K) + 2 * β) = 2 * (β : K) + (c : K)
      rw [map_add, map_mul, map_intCast, map_ofNat]
      ring
    rw [hcast, t2CentField_add_intCast]
    unfold t2CentField
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : (mixedEmbedding K (2 * (β : K))).1 w = 2 * (mixedEmbedding K (β : K)).1 w := by
      rw [mixedEmbedding_apply_isReal, mixedEmbedding_apply_isReal, map_mul, map_ofNat]
    have htr : (Algebra.trace ℚ K (2 * (β : K)) : ℝ) = 2 * (Algebra.trace ℚ K (β : K) : ℝ) := by
      have : (2 * (β : K)) = (2 : ℚ) • (β : K) := by simp [Algebra.smul_def]
      rw [this, map_smul, smul_eq_mul]
      push_cast; ring
    rw [hw, htr]
    ring
  · intro hα m hβ
    apply hα (c + 2 * m)
    rw [hβ]
    push_cast; ring

variable [IsTotallyReal K]

/-- Bijection between all complex embeddings `K →+* ℂ` and real infinite places of a totally real
number field `K`. -/
noncomputable def equivRealPlacesOfTotallyReal :
    (K →+* ℂ) ≃ {w : InfinitePlace K // IsReal w} :=
  (Equiv.subtypeUnivEquiv (fun φ => IsTotallyReal.complexEmbedding_isReal φ)).symm.trans
    InfinitePlace.mkReal

/-- For a totally real number field `K`, the sum of the real embeddings equals `Algebra.trace ℚ K`. -/
theorem sum_realEmbedding_eq_trace (x : K) :
    ∑ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K x).1 w =
      (Algebra.trace ℚ K x : ℝ) := by
  have hC :
      ((∑ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K x).1 w : ℝ) : ℂ) =
        ((Algebra.trace ℚ K x : ℚ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have htr : ((Algebra.trace ℚ K x : ℚ) : ℂ) = ∑ σ : K →ₐ[ℚ] ℂ, σ x := by
      simpa using (trace_eq_sum_embeddings (K := ℚ) (L := K) ℂ (x := x))
    rw [htr]
    let e₁ : (K →ₐ[ℚ] ℂ) ≃ (K →+* ℂ) := (RingHom.equivRatAlgHom K ℂ).symm
    let e : (K →ₐ[ℚ] ℂ) ≃ {w : InfinitePlace K // IsReal w} :=
      e₁.trans (equivRealPlacesOfTotallyReal K)
    rw [← Equiv.sum_comp e (fun w => ((mixedEmbedding K x).1 w : ℂ))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [mixedEmbedding_apply_isReal, embedding_of_isReal_apply]
    have hmk : (e σ).val = InfinitePlace.mk (e₁ σ) := rfl
    have hreal : ComplexEmbedding.IsReal (e₁ σ) := IsTotallyReal.complexEmbedding_isReal (e₁ σ)
    have hemb : InfinitePlace.embedding (e σ).val = e₁ σ := by
      have h1 : InfinitePlace.mk (InfinitePlace.embedding (e σ).val) = InfinitePlace.mk (e₁ σ) := by
        rw [InfinitePlace.mk_embedding, hmk]
      rcases (InfinitePlace.mk_eq_iff).mp h1 with h | h
      · exact h
      · have hconj :
            ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (InfinitePlace.embedding (e σ).val)) =
              ComplexEmbedding.conjugate (e₁ σ) := congrArg ComplexEmbedding.conjugate h
        rw [ComplexEmbedding.involutive_conjugate K (InfinitePlace.embedding (e σ).val),
          ComplexEmbedding.isReal_iff.mp hreal] at hconj
        exact hconj
    simp [hemb, e₁]
  exact Complex.ofReal_injective (by simpa using hC)

/-- Exact variance identity `T_2^cent(x) = T_2(x) - Tr(x)^2 / n` on any totally real `NumberField`. -/
theorem t2CentField_eq_t2NormField_sub (x : K) :
    t2CentField K x =
      t2NormField K x - (Algebra.trace ℚ K x : ℝ) ^ 2 / (finrank ℚ K : ℝ) := by
  unfold t2CentField t2NormField
  set n : ℝ := (finrank ℚ K : ℝ)
  set S : ℝ := (Algebra.trace ℚ K x : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  have hcard : (Fintype.card {w : InfinitePlace K // IsReal w} : ℝ) = n := by
    have hnr : nrRealPlaces K = finrank ℚ K := (IsTotallyReal.finrank K).symm
    change (nrRealPlaces K : ℝ) = (finrank ℚ K : ℝ)
    rw [hnr]
  have hsum : ∑ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K x).1 w = S :=
    sum_realEmbedding_eq_trace K x
  calc
    ∑ w : {w : InfinitePlace K // IsReal w}, ((mixedEmbedding K x).1 w - S / n) ^ 2
      = ∑ w : {w : InfinitePlace K // IsReal w},
          (((mixedEmbedding K x).1 w) ^ 2 - 2 * (S / n) * (mixedEmbedding K x).1 w + (S / n) ^ 2) := by
        refine Finset.sum_congr rfl fun w _ => ?_; ring
    _ = (∑ w : {w : InfinitePlace K // IsReal w}, ((mixedEmbedding K x).1 w) ^ 2)
        - 2 * (S / n) * (∑ w : {w : InfinitePlace K // IsReal w}, (mixedEmbedding K x).1 w)
        + ∑ _w : {w : InfinitePlace K // IsReal w}, (S / n) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ w : {w : InfinitePlace K // IsReal w}, ((mixedEmbedding K x).1 w) ^ 2)
        - 2 * (S / n) * S + n * (S / n) ^ 2 := by
        rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    _ = (∑ w : {w : InfinitePlace K // IsReal w}, ((mixedEmbedding K x).1 w) ^ 2) - S ^ 2 / n := by
        field_simp [hn_ne]; ring

end Energy

-- ============================================================================
-- 2. Hermite Lattice Constant & Unconditional Minkowski Ball Theorem
-- ============================================================================

/-- Unit `d`-dimensional Euclidean ball volume `ω_d = π^(d/2) / Γ(d/2 + 1)`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hG : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Unconditional Minkowski-ball Hermite constant `γ_Mink(d) = 4 / ω_d^(2/d)`. -/
noncomputable def minkowskiHermiteConst (d : ℕ) : ℝ :=
  (4 : ℝ) / (unitBallVolume d) ^ ((2 : ℝ) / (d : ℝ))

theorem minkowskiHermiteConst_pos (d : ℕ) : 0 < minkowskiHermiteConst d := by
  unfold minkowskiHermiteConst
  have hω : 0 < unitBallVolume d := unitBallVolume_pos d
  positivity

/-- Canonical Hermite constant bound for `d`-dimensional discrete full-rank `ℤ`-lattices in
`EuclideanSpace ℝ (Fin d)`: every such lattice `Λ` contains a nonzero vector `v ∈ Λ` with
`‖v‖^2 ≤ γ * (ZLattice.covolume Λ)^(2/d)`. -/
def IsHermiteBound (d : ℕ) (γ : ℝ) : Prop :=
  ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ γ * (ZLattice.covolume Λ) ^ ((2 : ℝ) / (d : ℝ))

/-- **Minkowski's Ball Theorem (Unconditional `IsHermiteBound`)**: for every dimension `d ≥ 1`,
every discrete full-rank `ℤ`-lattice `Λ ⊂ EuclideanSpace ℝ (Fin d)` contains a nonzero vector
`v ∈ Λ` with `‖v‖^2 ≤ (4 / ω_d^(2/d)) * (ZLattice.covolume Λ)^(2/d)`. -/
theorem minkowski_isHermiteBound (d : ℕ) (hd : 1 ≤ d) :
    IsHermiteBound d (minkowskiHermiteConst d) := by
  intro Λ _ _
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]; omega
    exact Module.nontrivial_of_finrank_pos this
  have hcov_pos : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  set Q : ℝ := ZLattice.covolume Λ volume / unitBallVolume d
  have hQ_pos : 0 < Q := div_pos hcov_pos hω_pos
  set R : ℝ := (2 : ℝ) * Q ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := by positivity
  let bΛ := Module.Free.chooseBasis ℤ Λ
  have hfund := ZLattice.isAddFundamentalDomain bΛ volume
  have hcov_eq :
      volume (ZSpan.fundamentalDomain (bΛ.ofZLatticeBasis ℝ Λ)) =
        ENNReal.ofReal (ZLattice.covolume Λ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume hfund, measureReal_def,
      ENNReal.ofReal_toReal]
    exact ne_of_lt (ZSpan.fundamentalDomain_isBounded _).measure_lt_top
  have hvol_ball :
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) =
        ENNReal.ofReal (ZLattice.covolume Λ) * (2 : ℝ≥0∞) ^ d := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
    change (ENNReal.ofReal R) ^ d * ENNReal.ofReal (unitBallVolume d) = _
    rw [← ENNReal.ofReal_pow hR_pos.le, ← ENNReal.ofReal_mul (pow_nonneg hR_pos.le d)]
    have h2 : (2 : ℝ≥0∞) ^ d = ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    rw [h2, ← ENNReal.ofReal_mul hcov_pos.le]
    congr 1
    have hQpow : (Q ^ ((1 : ℝ) / (d : ℝ))) ^ d = Q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ_pos.le, one_div_mul_cancel hd_ne, Real.rpow_one]
    have hRp : R ^ d = (2 : ℝ) ^ d * Q := by
      dsimp only [R]
      rw [mul_pow, hQpow]
    rw [hRp]
    dsimp only [Q]
    field_simp [ne_of_gt hω_pos]
  have hMink :
      volume (ZSpan.fundamentalDomain (bΛ.ofZLatticeBasis ℝ Λ)) *
        2 ^ finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
    rw [finrank_euclideanSpace_fin, hcov_eq, hvol_ball]
  have : Countable Λ.toAddSubgroup := by
    change Countable Λ
    exact Countable.of_equiv _ bΛ.repr.symm.toEquiv
  have : DiscreteTopology Λ.toAddSubgroup := inferInstance
  obtain ⟨⟨v, hv⟩, hne, hmem⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      (L := Λ.toAddSubgroup) hfund
      (fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      hMink
  refine ⟨v, hv, ?_, ?_⟩
  · intro hv0
    exact hne (Subtype.ext hv0)
  · rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hsq : ‖v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg v]
    refine hsq.trans_eq ?_
    dsimp only [R, Q, minkowskiHermiteConst]
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      ← Real.rpow_natCast (_ ^ ((1 : ℝ) / (d : ℝ))),
      ← Real.rpow_mul (by positivity),
      show ((1 : ℝ) / (d : ℝ)) * (2 : ℕ) = (2 : ℝ) / (d : ℝ) by push_cast; ring,
      Real.div_rpow hcov_pos.le hω_pos.le]
    ring

-- ============================================================================
-- 3. Primitive-Unit Integral Basis & Projected Lattice Covolume
-- ============================================================================

section ProjectedLattice

variable (K : Type*) [Field K] [NumberField K]

/-- Every number field `K` of degree `n` admits an integral `ℤ`-basis
`b : Basis (Fin n) ℤ (𝓞 K)` with `b ⟨0, _⟩ = 1`. -/
theorem exists_integralBasis_zero_eq_one (hn : 1 ≤ finrank ℚ K) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K), b ⟨0, by omega⟩ = 1 := by
  let Z1 : Submodule ℤ (𝓞 K) := Submodule.span ℤ {(1 : 𝓞 K)}
  have htf : Module.IsTorsionFree ℤ (𝓞 K ⧸ Z1) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c q hcq
    rcases eq_or_ne c 0 with rfl | hc
    · left; rfl
    · right
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Z1 q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hcq
      rw [Submodule.mem_span_singleton] at hcq
      obtain ⟨k, hk⟩ := hcq
      have hK : (c : K) * (x : K) = (k : K) := by
        have h1 := congrArg (algebraMap (𝓞 K) K) hk
        simp only [zsmul_eq_mul, map_mul, map_intCast, mul_one] at h1
        exact h1.symm
      have hcK : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc
      have hx_rat : (x : K) = algebraMap ℚ K ((k : ℚ) / (c : ℚ)) := by
        rw [map_div₀, map_intCast, map_intCast, eq_div_iff hcK, mul_comm]
        exact hK
      have hint_rat : IsIntegral ℤ ((k : ℚ) / (c : ℚ)) := by
        have hx_int : IsIntegral ℤ (x : K) := x.2
        rw [hx_rat] at hx_int
        exact isIntegral_algebraMap_iff.mp hx_int
      obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
      have hxm : x = (m : 𝓞 K) := by
        apply Subtype.ext
        change (x : K) = ((m : 𝓞 K) : K)
        rw [hx_rat, ← hm]
        simp
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
      exact ⟨m, by rw [hxm]; simp⟩
  have : Module.IsTorsionFree ℤ (𝓞 K ⧸ Z1) := htf
  have : Module.Free ℤ (𝓞 K ⧸ Z1) := Module.free_of_finite_type_torsion_free'
  have : Module.Projective ℤ (𝓞 K ⧸ Z1) := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property Z1.mkQ LinearMap.id
    (Submodule.Quotient.mk_surjective Z1)
  let f : ℤ × (𝓞 K ⧸ Z1) →ₗ[ℤ] 𝓞 K :=
    LinearMap.coprod (LinearMap.toSpanSingleton ℤ (𝓞 K) (1 : 𝓞 K)) s
  have hf_bij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨a, q⟩ h
      simp only [LinearMap.mem_ker, f, LinearMap.coprod_apply,
        LinearMap.toSpanSingleton_apply] at h
      have hq : q = 0 := by
        have hmk := congrArg Z1.mkQ h
        rw [map_add, map_zero] at hmk
        have ha0 : Z1.mkQ (a • (1 : 𝓞 K)) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem Z1 a (Submodule.subset_span (Set.mem_singleton 1))
        have hsq : Z1.mkQ (s q) = q := LinearMap.congr_fun hs q
        rw [ha0, zero_add, hsq] at hmk
        exact hmk
      subst hq
      simp only [map_zero, add_zero, zsmul_eq_mul, mul_one] at h
      have ha : a = 0 := Int.cast_eq_zero.mp h
      exact Prod.ext ha rfl
    · intro x
      have hsq : Z1.mkQ (s (Z1.mkQ x)) = Z1.mkQ x := LinearMap.congr_fun hs (Z1.mkQ x)
      have hx : x - s (Z1.mkQ x) ∈ Z1 := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hsq, sub_self]
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨a, ha⟩ := hx
      refine ⟨(a, Z1.mkQ x), ?_⟩
      simp only [f, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
      rw [ha, sub_add_cancel]
  let e : (ℤ × (𝓞 K ⧸ Z1)) ≃ₗ[ℤ] 𝓞 K := LinearEquiv.ofBijective f hf_bij
  let bQ := Module.Free.chooseBasis ℤ (𝓞 K ⧸ Z1)
  let bProd : Basis (Unit ⊕ Module.Free.ChooseBasisIndex ℤ (𝓞 K ⧸ Z1)) ℤ (ℤ × (𝓞 K ⧸ Z1)) :=
    (Basis.singleton Unit ℤ).prod bQ
  let bO := bProd.map e
  have hcard_idx :
      Fintype.card (Unit ⊕ Module.Free.ChooseBasisIndex ℤ (𝓞 K ⧸ Z1)) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis bO, RingOfIntegers.rank K]
  have hcard_Q : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K ⧸ Z1)) = finrank ℚ K - 1 := by
    rw [Fintype.card_sum, Fintype.card_unit] at hcard_idx
    omega
  let eQ : Fin (finrank ℚ K - 1) ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K ⧸ Z1) :=
    (Fintype.equivFinOfCardEq hcard_Q).symm
  let n : ℕ := finrank ℚ K
  let eFin0 : Unit ⊕ Module.Free.ChooseBasisIndex ℤ (𝓞 K ⧸ Z1) ≃ Fin n :=
    { toFun := fun
        | Sum.inl () => ⟨0, by omega⟩
        | Sum.inr j => ⟨(eQ.symm j).1 + 1, by have := (eQ.symm j).isLt; omega⟩
      invFun := fun i =>
        if h : i.1 = 0 then Sum.inl ()
        else Sum.inr (eQ ⟨i.1 - 1, by have := i.isLt; omega⟩)
      left_inv := fun
        | Sum.inl () => by simp
        | Sum.inr j => by simp
      right_inv := fun i => by
        by_cases h : i.1 = 0
        · simp [h, Fin.ext_iff]
        · simp [h, Fin.ext_iff]
          omega }
  refine ⟨bO.reindex eFin0, ?_⟩
  rw [Basis.reindex_apply]
  have hsymm0 : eFin0.symm ⟨0, by omega⟩ = Sum.inl () := by
    dsimp [eFin0]
  rw [hsymm0]
  change e (bProd (Sum.inl ())) = 1
  have hbProd0 : bProd (Sum.inl ()) = ((1 : ℤ), (0 : 𝓞 K ⧸ Z1)) := by
    simp [bProd]
  rw [hbProd0]
  change f (1, 0) = 1
  simp [f]

variable [IsTotallyReal K]

/-- Orthonormal basis of `EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}` indexed by
`Fin (finrank ℚ K)` whose `0`-th basis vector is the normalized all-ones vector
`e_0 = (1 / √n) • (1, ..., 1)`. -/
theorem exists_diag_orthonormalBasis (hn : 1 ≤ finrank ℚ K) :
    ∃ b : OrthonormalBasis (Fin (finrank ℚ K)) ℝ
      (EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}),
      b ⟨0, by omega⟩ =
        WithLp.toLp 2 (fun _ : {w : InfinitePlace K // IsReal w} =>
          (1 : ℝ) / Real.sqrt (finrank ℚ K : ℝ)) := by
  set n : ℕ := finrank ℚ K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let e0 : EuclideanSpace ℝ {w : InfinitePlace K // IsReal w} :=
    WithLp.toLp 2 (fun _ => (1 : ℝ) / Real.sqrt (n : ℝ))
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hcard : (Fintype.card {w : InfinitePlace K // IsReal w} : ℝ) = (n : ℝ) := by
      have hnr : nrRealPlaces K = n := (IsTotallyReal.finrank K).symm
      change (nrRealPlaces K : ℝ) = (n : ℝ)
      rw [hnr]
    have hsum :
        ∑ w : {w : InfinitePlace K // IsReal w}, ‖e0 w‖ ^ 2 = 1 := by
      simp only [e0, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
        Real.sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      exact mul_inv_cancel₀ (ne_of_gt hn_pos)
    rw [hsum, Real.sqrt_one]
  let idx0 : Fin n := ⟨0, by omega⟩
  let v : Fin n → EuclideanSpace ℝ {w : InfinitePlace K // IsReal w} := fun _ => e0
  have hortho : Orthonormal ℝ (({idx0} : Set (Fin n)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    simp only [Set.domRestrict_apply, v, hi, hj, ↓reduceIte,
      real_inner_self_eq_norm_sq, he0_norm, one_pow]
  have hcard_dim :
      finrank ℝ (EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    change nrRealPlaces K = n
    exact (IsTotallyReal.finrank K).symm
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard_dim
  exact ⟨b, hb idx0 (Set.mem_singleton idx0)⟩

/-- Helper: volume of the standard unit cube `ZSpan.fundamentalDomain (EuclideanSpace.basisFun ...)`
in `EuclideanSpace ℝ (Fin d)` equals `1`. -/
private lemma volume_fundamentalDomain_euclidean_std (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) = 1 := by
  rw [measureReal_def]
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hpre :
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis =
          ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d)) := by
    ext x
    simp [ZSpan.mem_fundamentalDomain]
  have h1 :
      volume (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin d) ℝ).toBasis) =
        volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin d))) := by
    rw [← hpre, hmp.measure_preimage
      (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet]
  rw [h1, ZSpan.volume_fundamentalDomain]
  have hdet : (Matrix.of (Pi.basisFun ℝ (Fin d))).det = 1 := by
    have hmat : Matrix.of (Pi.basisFun ℝ (Fin d)) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      simp [Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one]
  rw [hdet]
  simp

/-- **Hunter's Theorem (1957) on Totally Real Number Fields (Parameterized by `IsHermiteBound`)**:
For EVERY totally real number field `K` of degree `n = finrank ℚ K ≥ 2` and ANY Hermite lattice
bound `IsHermiteBound (n - 1) γ`, there exists a non-rational algebraic integer `α : 𝓞 K`
(`∀ m : ℤ, α ≠ m`) with canonical Hunter trace `0 ≤ Algebra.trace ℤ (𝓞 K) α ≤ ⌊n / 2⌋`,
centered Minkowski energy
`t2CentField K (α : K) ≤ γ * (|NumberField.discr K| / n)^(1 / (n - 1))`,
and total `T_2`-norm
`t2NormField K (α : K) ≤ Tr(α)^2 / n + γ * (|NumberField.discr K| / n)^(1 / (n - 1))`. -/
theorem hunter_theorem_of_hermiteBound (hn : 2 ≤ finrank ℚ K) {γ : ℝ}
    (hγ : IsHermiteBound (finrank ℚ K - 1) γ) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ ((finrank ℚ K / 2 : ℕ) : ℤ) ∧
      t2CentField K (α : K) ≤
        γ * ((|NumberField.discr K| : ℝ) / (finrank ℚ K : ℝ)) ^
          ((1 : ℝ) / ((finrank ℚ K - 1 : ℕ) : ℝ)) ∧
      t2NormField K (α : K) ≤
        ((Algebra.trace ℤ (𝓞 K) α : ℝ) ^ 2) / (finrank ℚ K : ℝ) +
          γ * ((|NumberField.discr K| : ℝ) / (finrank ℚ K : ℝ)) ^
            ((1 : ℝ) / ((finrank ℚ K - 1 : ℕ) : ℝ)) := by
  set n : ℕ := finrank ℚ K
  set m : ℕ := n - 1
  have hm_pos : 1 ≤ m := by omega
  have hsucc : m + 1 = n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  obtain ⟨bO, hbO0⟩ := exists_integralBasis_zero_eq_one K (by omega)
  obtain ⟨eO, heO0⟩ := exists_diag_orthonormalBasis K (by omega)
  let embedEuc : K →ₗ[ℚ] EuclideanSpace ℝ {w : InfinitePlace K // IsReal w} :=
    { toFun := fun x => WithLp.toLp 2 (mixedEmbedding K x).1
      map_add' := fun x y => by ext w; simp
      map_smul' := fun q x => by
        ext w
        simp [Algebra.smul_def] }
  let Φ : 𝓞 K →ₗ[ℤ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun a => eO.repr (embedEuc (a : K))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by
        change eO.repr (embedEuc (algebraMap (𝓞 K) K (c • a))) = c • eO.repr (embedEuc (a : K))
        have hcoe : algebraMap (𝓞 K) K (c • a) = (c : ℚ) • (a : K) := by
          rw [zsmul_eq_mul, map_mul, map_intCast, Algebra.smul_def]
          simp
        rw [hcoe, map_smul]
        change eO.repr ((c : ℝ) • embedEuc (a : K)) = c • eO.repr (embedEuc (a : K))
        rw [map_smul, Int.cast_smul_eq_zsmul] }
  have hΦ0 : ∀ a : 𝓞 K, Φ a ⟨0, by omega⟩ = (Algebra.trace ℚ K (a : K) : ℝ) / Real.sqrt (n : ℝ) := by
    intro a
    change (eO.repr (embedEuc (a : K))) ⟨0, by omega⟩ = _
    rw [OrthonormalBasis.repr_apply_apply, heO0, PiLp.inner_apply]
    simp only [embedEuc, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
      RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_mul, sum_realEmbedding_eq_trace K (a : K)]
    ring
  let projTail : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin m => v ⟨j.1 + 1, by omega⟩)
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c v => by ext j; simp }
  have hπ_norm_sq : ∀ a : 𝓞 K, ‖projTail (Φ a)‖ ^ 2 = t2CentField K (a : K) := by
    intro a
    have hparseval : ‖Φ a‖ ^ 2 = t2NormField K (a : K) := by
      change ‖eO.repr (embedEuc (a : K))‖ ^ 2 = _
      rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
      unfold t2NormField
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [embedEuc]
    have hsplit : ‖Φ a‖ ^ 2 = (Φ a ⟨0, by omega⟩) ^ 2 + ‖projTail (Φ a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, projTail, LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.toLp_apply]
      let eFin : Fin (m + 1) ≃ Fin n := finCongr hsucc
      rw [← Equiv.sum_comp eFin (fun i => (Φ a i) ^ 2), Fin.sum_univ_succ]
      congr 1
    rw [t2CentField_eq_t2NormField_sub, ← hparseval, hsplit, hΦ0, div_pow,
      Real.sq_sqrt hn_pos.le]
    ring
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Φ (bO j) i
  have hM_det : |M.det| = Real.sqrt (|NumberField.discr K| : ℝ) := by
    have hEmptyC : IsEmpty {w : InfinitePlace K // IsComplex w} := by
      rw [isEmpty_subtype]
      intro w
      exact not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal w)
    have hvol_C : volume (Set.univ : Set ({w : InfinitePlace K // IsComplex w} → ℂ)) = 1 := by
      change (Measure.pi fun _ : {w : InfinitePlace K // IsComplex w} => (volume : Measure ℂ)) Set.univ = 1
      rw [Measure.pi_univ]
      exact Finset.prod_eq_one fun x _ => (hEmptyC.false x).elim
    let _ : Unique ({w : InfinitePlace K // IsComplex w} → ℂ) := Pi.uniqueOfIsEmpty _
    let fstEquiv : mixedSpace K ≃ₗ[ℝ] ({w : InfinitePlace K // IsReal w} → ℝ) :=
      LinearEquiv.prodUnique
    let Ψ_lin : mixedSpace K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      fstEquiv.trans
        ((WithLp.linearEquiv 2 ℝ ({w : InfinitePlace K // IsReal w} → ℝ)).symm.trans
          eO.repr.toLinearEquiv)
    let Ψ : mixedSpace K ≃L[ℝ] EuclideanSpace ℝ (Fin n) := Ψ_lin.toContinuousLinearEquiv
    let Ψ_me : mixedSpace K ≃ᵐ EuclideanSpace ℝ (Fin n) := Ψ.toHomeomorph.toMeasurableEquiv
    have hΨ_mp : MeasurePreserving Ψ_me volume volume := by
      have h1 : MeasurePreserving (Prod.fst : mixedSpace K → ({w : InfinitePlace K // IsReal w} → ℝ))
          volume volume := by
        constructor
        · exact measurable_fst
        · rw [Measure.volume_eq_prod, Measure.map_fst_prod, hvol_C, one_smul]
      have h2 : MeasurePreserving (WithLp.toLp 2 : ({w : InfinitePlace K // IsReal w} → ℝ) →
          EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}) volume volume :=
        PiLp.volume_preserving_toLp {w : InfinitePlace K // IsReal w}
      have h3 : MeasurePreserving eO.repr volume volume := eO.repr.measurePreserving
      have hcomp := (h3.comp h2).comp h1
      have hfun : (Ψ_me : mixedSpace K → EuclideanSpace ℝ (Fin n)) =
          (eO.repr ∘ WithLp.toLp 2) ∘ Prod.fst := by
        funext x
        rfl
      rw [hfun]
      exact hcomp
    let embO : 𝓞 K ≃ₗ[ℤ] mixedEmbedding.integerLattice K :=
      LinearEquiv.ofBijective
        ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap.rangeRestrict
        ⟨fun a b h => by
            have h1 := congrArg Subtype.val h
            exact Subtype.ext (mixedEmbedding_injective K h1),
          LinearMap.surjective_rangeRestrict _⟩
    let bLat : Basis (Fin n) ℤ (mixedEmbedding.integerLattice K) := bO.map embO
    let Λ_full : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
      ZLattice.comap ℝ (mixedEmbedding.integerLattice K) Ψ.symm.toLinearMap
    have : DiscreteTopology Λ_full := inferInstance
    have : IsZLattice ℝ Λ_full := inferInstance
    have hcov_full : ZLattice.covolume Λ_full = Real.sqrt (|NumberField.discr K| : ℝ) := by
      have hΨ_symm_mp : MeasurePreserving Ψ.symm volume volume := hΨ_mp.symm
      rw [ZLattice.covolume_comap (mixedEmbedding.integerLattice K) volume (μ := volume)
        (e := Ψ.symm) hΨ_symm_mp, mixedEmbedding.covolume_integerLattice,
        IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul]
    let bFull : Basis (Fin n) ℤ Λ_full :=
      bLat.ofZLatticeComap ℝ (mixedEmbedding.integerLattice K) Ψ.symm.toLinearEquiv
    have hbFull_val : ∀ j : Fin n, ((bFull j : Λ_full) : EuclideanSpace ℝ (Fin n)) = Φ (bO j) := by
      intro j
      change Ψ.symm.symm (bLat j : mixedSpace K) = Φ (bO j)
      rw [ContinuousLinearEquiv.symm_symm]
      rfl
    let bStd : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    rw [← hcov_full, ZLattice.covolume_eq_det_mul_measureReal Λ_full volume bFull bStd,
      volume_fundamentalDomain_euclidean_std n, mul_one]
    congr 1
  have hM_col0 : ∀ i : Fin n, M i ⟨0, by omega⟩ = if i.1 = 0 then Real.sqrt (n : ℝ) else 0 := by
    intro i
    change Φ (bO ⟨0, by omega⟩) i = _
    rw [hbO0]
    have h1 : embedEuc ((1 : 𝓞 K) : K) = Real.sqrt (n : ℝ) • eO ⟨0, by omega⟩ := by
      ext w
      simp only [embedEuc, LinearMap.coe_mk, AddHom.coe_mk, heO0, PiLp.smul_apply,
        smul_eq_mul, one_div]
      rw [show ((1 : 𝓞 K) : K) = (1 : K) from map_one _, map_one]
      change 1 = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹
      exact (mul_inv_cancel₀ (ne_of_gt hsqrt_n_pos)).symm
    change (eO.repr (embedEuc ((1 : 𝓞 K) : K))) i = _
    rw [h1, map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self]
    have hsing : (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) i =
        if i.1 = 0 then 1 else 0 := by
      simp only [EuclideanSpace.single]
      by_cases hi : i.1 = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        simp [hi0]
      · have hi0 : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
        simp [hi, hi0]
    rw [hsing]
    split_ifs <;> ring
  let B : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j => projTail (Φ (bO ⟨j.1 + 1, by omega⟩)) i
  have hM_det_eq : M.det = Real.sqrt (n : ℝ) * B.det := by
    let eFin : Fin (m + 1) ≃ Fin n := finCongr hsucc
    let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := M.submatrix eFin eFin
    have hdet' : M'.det = M.det := Matrix.det_submatrix_equiv_self eFin M
    rw [← hdet', Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have hrest :
        ∑ i : Fin m,
          (-1 : ℝ) ^ (i.succ : ℕ) * M' i.succ 0 * (M'.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : M' i.succ 0 = 0 := by
        change M (eFin i.succ) (eFin 0) = 0
        have he0 : eFin 0 = ⟨0, by omega⟩ := Fin.ext rfl
        rw [he0, hM_col0]
        simp [eFin]
      rw [h0, mul_zero, zero_mul]
    rw [hrest, add_zero]
    have h00 : M' 0 0 = Real.sqrt (n : ℝ) := by
      change M (eFin 0) (eFin 0) = _
      have he0 : eFin 0 = ⟨0, by omega⟩ := Fin.ext rfl
      rw [he0, hM_col0]
      simp
    have hsub : M'.submatrix (Fin.succAbove 0) Fin.succ = B := by
      ext i j
      rfl
    rw [h00, hsub]
    simp
  have hB_det_abs : |B.det| = Real.sqrt ((|NumberField.discr K| : ℝ) / (n : ℝ)) := by
    have h1 : |M.det| = Real.sqrt (n : ℝ) * |B.det| := by
      rw [hM_det_eq, abs_mul, abs_of_pos hsqrt_n_pos]
    rw [hM_det] at h1
    rw [Real.sqrt_div (by positivity), eq_div_iff (ne_of_gt hsqrt_n_pos), mul_comm]
    exact h1.symm
  have hB_det_ne : B.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hB_det_abs
    have hdiscr_pos : (0 : ℝ) < (|NumberField.discr K| : ℝ) :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hpos : 0 < Real.sqrt ((|NumberField.discr K| : ℝ) / (n : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hdiscr_pos hn_pos)
    linarith
  let bStdM : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let cols : Fin m → EuclideanSpace ℝ (Fin m) := fun j => projTail (Φ (bO ⟨j.1 + 1, by omega⟩))
  have hcols_indep : LinearIndependent ℝ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : B.mulVec c = 0 := by
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hc) i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.of_apply]
      have hcomm :
          ∑ j : Fin m, (projTail (Φ (bO ⟨j.1 + 1, by omega⟩))).ofLp i * c j =
            ∑ j : Fin m, c j * (projTail (Φ (bO ⟨j.1 + 1, by omega⟩))).ofLp i :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]
      simpa [cols, Finset.sum_apply, Pi.smul_apply] using hi
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hB_det_ne hmul
    intro j
    exact congrFun hc0 j
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
  let bProj : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank hcols_indep (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hbProj_apply : ∀ j : Fin m, bProj j = cols j := fun j => by
    simp [bProj]
  let Λ_proj : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℤ (Set.range bProj)
  have : DiscreteTopology Λ_proj := inferInstance
  have : IsZLattice ℝ Λ_proj := inferInstance
  have hcov_proj : ZLattice.covolume Λ_proj = Real.sqrt ((|NumberField.discr K| : ℝ) / (n : ℝ)) := by
    have hfund := ZSpan.isAddFundamentalDomain bProj volume
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ_proj volume hfund,
      ZSpan.measureReal_fundamentalDomain bProj volume bStdM,
      volume_fundamentalDomain_euclidean_std m, mul_one, Basis.det_apply]
    have hmat : bStdM.toMatrix bProj = B := by
      ext i j
      simp [bStdM, Basis.toMatrix_apply, hbProj_apply, cols, B]
    rw [hmat, hB_det_abs]
  obtain ⟨v, hv_mem, hv_ne, hv_bd⟩ := hγ Λ_proj
  rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  let α₀ : 𝓞 K := ∑ j : Fin m, c j • bO ⟨j.1 + 1, by omega⟩
  have hπα₀ : projTail (Φ α₀) = v := by
    rw [← hc]
    simp only [α₀, map_sum, map_zsmul, hbProj_apply, cols]
  have hα₀_not_int : ∀ k : ℤ, α₀ ≠ (k : 𝓞 K) := by
    intro k hk
    have h0 : t2CentField K (α₀ : K) = 0 := by
      rw [hk]; simpa using t2CentField_intCast_eq_zero K k
    rw [← hπ_norm_sq α₀, hπα₀] at h0
    exact hv_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hα₀_bd :
      t2CentField K (α₀ : K) ≤
        γ * ((|NumberField.discr K| : ℝ) / (n : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) := by
    rw [← hπ_norm_sq α₀, hπα₀]
    refine hv_bd.trans_eq ?_
    rw [hcov_proj]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  set t₀ : ℤ := Algebra.trace ℤ (𝓞 K) α₀
  set q : ℤ := t₀ / (n : ℤ)
  set r : ℤ := t₀ % (n : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg t₀ (by omega)
  have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos t₀ (by omega)
  have ht₀_eq : t₀ = (n : ℤ) * q + r := (Int.mul_ediv_add_emod t₀ (n : ℤ)).symm
  have htr_shift : ∀ (k : ℤ),
      Algebra.trace ℤ (𝓞 K) (α₀ - (k : 𝓞 K)) = t₀ - (n : ℤ) * k := by
    intro k
    have h1 : (Algebra.trace ℤ (𝓞 K) (α₀ - (k : 𝓞 K)) : ℚ) = ((t₀ - (n : ℤ) * k : ℤ) : ℚ) := by
      rw [Algebra.coe_trace_int]
      have hsub : ((α₀ - (k : 𝓞 K) : 𝓞 K) : K) = (α₀ : K) - (k : K) := by
        change algebraMap (𝓞 K) K (α₀ - (k : 𝓞 K)) = (α₀ : K) - (k : K)
        rw [map_sub, map_intCast]
      rw [hsub, map_sub, ← Algebra.coe_trace_int]
      have hk : ((k : ℤ) : K) = algebraMap ℚ K (k : ℚ) := by simp
      rw [hk, Algebra.trace_algebraMap, nsmul_eq_mul]
      push_cast; rfl
    exact_mod_cast h1
  by_cases hr_half : r ≤ ((n / 2 : ℕ) : ℤ)
  · let α : 𝓞 K := α₀ - (q : 𝓞 K)
    have hα_tr : Algebra.trace ℤ (𝓞 K) α = r := by
      rw [htr_shift q, ht₀_eq]; ring
    have hα_cent : t2CentField K (α : K) = t2CentField K (α₀ : K) := by
      have : (α : K) = (α₀ : K) + ((-q : ℤ) : K) := by
        change algebraMap (𝓞 K) K (α₀ - (q : 𝓞 K)) = (α₀ : K) + ((-q : ℤ) : K)
        rw [map_sub, map_intCast, Int.cast_neg]
        ring
      rw [this, t2CentField_add_intCast]
    refine ⟨α, fun k hk => hα₀_not_int (k + q) (by dsimp only [α] at hk; push_cast; linear_combination hk),
      hα_tr ▸ hr_nonneg, hα_tr ▸ hr_half, hα_cent ▸ hα₀_bd, ?_⟩
    have htr_coe : (Algebra.trace ℚ K (α : K) : ℝ) = (Algebra.trace ℤ (𝓞 K) α : ℝ) := by
      have := Algebra.coe_trace_int (K := K) (x := α)
      exact_mod_cast this.symm
    have hvar := t2CentField_eq_t2NormField_sub K (α : K)
    rw [htr_coe] at hvar
    linarith [hα_cent ▸ hα₀_bd]
  · let α : 𝓞 K := - (α₀ - ((q + 1 : ℤ) : 𝓞 K))
    have hα_tr : Algebra.trace ℤ (𝓞 K) α = (n : ℤ) - r := by
      dsimp only [α]
      rw [map_neg, htr_shift (q + 1), ht₀_eq]
      ring
    have hα_cent : t2CentField K (α : K) = t2CentField K (α₀ : K) := by
      have : (α : K) = -((α₀ : K) + ((-(q + 1) : ℤ) : K)) := by
        change algebraMap (𝓞 K) K (-(α₀ - ((q + 1 : ℤ) : 𝓞 K))) =
          -((α₀ : K) + ((-(q + 1) : ℤ) : K))
        rw [map_neg, map_sub, map_intCast, Int.cast_neg]
        ring
      rw [this, t2CentField_neg, t2CentField_add_intCast]
    have hnr_nonneg : 0 ≤ (n : ℤ) - r := by omega
    have hnr_half : (n : ℤ) - r ≤ ((n / 2 : ℕ) : ℤ) := by omega
    refine ⟨α, fun k hk => hα₀_not_int (q + 1 - k) (by
        dsimp only [α] at hk
        push_cast at hk ⊢
        linear_combination -hk),
      hα_tr ▸ hnr_nonneg, hα_tr ▸ hnr_half, hα_cent ▸ hα₀_bd, ?_⟩
    have htr_coe : (Algebra.trace ℚ K (α : K) : ℝ) = (Algebra.trace ℤ (𝓞 K) α : ℝ) := by
      have := Algebra.coe_trace_int (K := K) (x := α)
      exact_mod_cast this.symm
    have hvar := t2CentField_eq_t2NormField_sub K (α : K)
    rw [htr_coe] at hvar
    linarith [hα_cent ▸ hα₀_bd]

/-- **Unconditional Minkowski–Hunter Theorem on All Totally Real Number Fields**:
With ZERO external lattice constants, every totally real number field `K` of degree
`n = finrank ℚ K ≥ 2` contains a non-rational algebraic integer `α : 𝓞 K` with
`0 ≤ Tr(α) ≤ ⌊n / 2⌋` and explicit centered Minkowski energy bound
`t2CentField K α ≤ minkowskiHermiteConst (n - 1) * (|discr K| / n)^(1 / (n - 1))`. -/
theorem hunter_minkowski_totallyReal (hn : 2 ≤ finrank ℚ K) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ ((finrank ℚ K / 2 : ℕ) : ℤ) ∧
      t2CentField K (α : K) ≤
        minkowskiHermiteConst (finrank ℚ K - 1) *
          ((|NumberField.discr K| : ℝ) / (finrank ℚ K : ℝ)) ^
            ((1 : ℝ) / ((finrank ℚ K - 1 : ℕ) : ℝ)) ∧
      t2NormField K (α : K) ≤
        ((Algebra.trace ℤ (𝓞 K) α : ℝ) ^ 2) / (finrank ℚ K : ℝ) +
          minkowskiHermiteConst (finrank ℚ K - 1) *
            ((|NumberField.discr K| : ℝ) / (finrank ℚ K : ℝ)) ^
              ((1 : ℝ) / ((finrank ℚ K - 1 : ℕ) : ℝ)) :=
  hunter_theorem_of_hermiteBound K hn (minkowski_isHermiteBound (finrank ℚ K - 1) (by omega))

-- ============================================================================
-- 4. Paper #15 (`PC-VIII`) Exact Degree-7 (`E_6`) & Degree-8 (`E_7`) Corollaries
-- ============================================================================

/-- Paper #15 (`PC-VIII`, Track A `thm:slicing`): For every totally real degree-7 number field `K`
with `|discr K| ≤ 890,007,374`, given the classical `E_6` Hermite constant `γ_6 = (64 / 3)^(1/6)`,
there exists `α ∈ 𝓞 K \ ℤ` with `0 ≤ Tr(α) ≤ 3` and `t2CentField K α < 262 / 7`. -/
theorem paper15_deg7_e6_hunter_ceiling
    (hdeg : finrank ℚ K = 7)
    (hdiscr : |NumberField.discr K| ≤ 890007374)
    (hE6 : IsHermiteBound 6 (((64 : ℝ) / 3) ^ ((1 : ℝ) / 6))) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ 3 ∧
      t2CentField K (α : K) < (262 : ℝ) / 7 := by
  have hE6' : IsHermiteBound (finrank ℚ K - 1) (((64 : ℝ) / 3) ^ ((1 : ℝ) / 6)) := by
    simpa [hdeg] using hE6
  obtain ⟨α, hα_ne, htr0, htr3, hcent, _⟩ := hunter_theorem_of_hermiteBound K (by omega) hE6'
  refine ⟨α, hα_ne, htr0, by simpa [hdeg] using htr3, ?_⟩
  rw [hdeg] at hcent
  norm_num at hcent
  have hd_le : (|NumberField.discr K| : ℝ) ≤ (890007374 : ℝ) := by exact_mod_cast hdiscr
  have hpow_le :
      ((|NumberField.discr K| : ℝ) / 7) ^ ((1 : ℝ) / 6) ≤
        ((890007374 : ℝ) / 7) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hmul_le :
      ((64 : ℝ) / 3) ^ ((1 : ℝ) / 6) * ((|NumberField.discr K| : ℝ) / 7) ^ ((1 : ℝ) / 6) ≤
        ((64 : ℝ) * 890007374 / 21) ^ ((1 : ℝ) / 6) := by
    calc
      ((64 : ℝ) / 3) ^ ((1 : ℝ) / 6) * ((|NumberField.discr K| : ℝ) / 7) ^ ((1 : ℝ) / 6)
        ≤ ((64 : ℝ) / 3) ^ ((1 : ℝ) / 6) * ((890007374 : ℝ) / 7) ^ ((1 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((64 : ℝ) / 3 * ((890007374 : ℝ) / 7)) ^ ((1 : ℝ) / 6) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = ((64 : ℝ) * 890007374 / 21) ^ ((1 : ℝ) / 6) := by ring_nf
  have hstrict : ((64 : ℝ) * 890007374 / 21) ^ ((1 : ℝ) / 6) < (262 : ℝ) / 7 := by
    rw [show (262 : ℝ) / 7 = (((262 : ℝ) / 7) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by positivity)
  linarith

/-- Paper #15 (`PC-VIII`, Track B `thm:slicing`): For every totally real degree-8 number field `K`
with `|discr K| ≤ 890,007,374`, given the classical `E_7` Hermite constant `γ_7 = 64^(1/7)`,
there exists `α ∈ 𝓞 K \ ℤ` with `0 ≤ Tr(α) ≤ 4` and `t2CentField K α < 205 / 8`. -/
theorem paper15_deg8_e7_hunter_ceiling
    (hdeg : finrank ℚ K = 8)
    (hdiscr : |NumberField.discr K| ≤ 890007374)
    (hE7 : IsHermiteBound 7 ((64 : ℝ) ^ ((1 : ℝ) / 7))) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ 4 ∧
      t2CentField K (α : K) < (205 : ℝ) / 8 := by
  have hE7' : IsHermiteBound (finrank ℚ K - 1) ((64 : ℝ) ^ ((1 : ℝ) / 7)) := by
    simpa [hdeg] using hE7
  obtain ⟨α, hα_ne, htr0, htr4, hcent, _⟩ := hunter_theorem_of_hermiteBound K (by omega) hE7'
  refine ⟨α, hα_ne, htr0, by simpa [hdeg] using htr4, ?_⟩
  rw [hdeg] at hcent
  norm_num at hcent
  have hd_le : (|NumberField.discr K| : ℝ) ≤ (890007374 : ℝ) := by exact_mod_cast hdiscr
  have hpow_le :
      ((|NumberField.discr K| : ℝ) / 8) ^ ((1 : ℝ) / 7) ≤
        ((890007374 : ℝ) / 8) ^ ((1 : ℝ) / 7) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hmul_le :
      (64 : ℝ) ^ ((1 : ℝ) / 7) * ((|NumberField.discr K| : ℝ) / 8) ^ ((1 : ℝ) / 7) ≤
        ((8 : ℝ) * 890007374) ^ ((1 : ℝ) / 7) := by
    calc
      (64 : ℝ) ^ ((1 : ℝ) / 7) * ((|NumberField.discr K| : ℝ) / 8) ^ ((1 : ℝ) / 7)
        ≤ (64 : ℝ) ^ ((1 : ℝ) / 7) * ((890007374 : ℝ) / 8) ^ ((1 : ℝ) / 7) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((64 : ℝ) * ((890007374 : ℝ) / 8)) ^ ((1 : ℝ) / 7) :=
          (Real.mul_rpow (by positivity) (by positivity)).symm
      _ = ((8 : ℝ) * 890007374) ^ ((1 : ℝ) / 7) := by ring_nf
  have hstrict : ((8 : ℝ) * 890007374) ^ ((1 : ℝ) / 7) < (205 : ℝ) / 8 := by
    rw [show (205 : ℝ) / 8 = (((205 : ℝ) / 8) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by positivity)
  linarith

end ProjectedLattice

end MorpheusMathlib.HunterMinkowski

end
