module

public import MorpheusMathlib.DedekindCriterion
public import MorpheusMathlib.DedekindGalois
public import MorpheusMathlib.GradedCharpoly
public import MorpheusMathlib.GroupOrders
public import MorpheusMathlib.HermiteSylvester
public import MorpheusMathlib.HunterMinkowski
public import MorpheusMathlib.Paper15HermiteCerts
public import MorpheusMathlib.Paper15PC8

/-!
# Palomar Proved Solution — Paper #15 (`PC-VIII`, `hexagon:2612.00249v1`)

Discharges all `81/81` theorems advertised in `Challenge.lean` by delegating to
`MorpheusMathlib.HermiteSylvester`, `MorpheusMathlib.HunterMinkowski`,
`MorpheusMathlib.DedekindGalois`, `MorpheusMathlib.DedekindCriterion`,
`MorpheusMathlib.GradedCharpoly`, `MorpheusMathlib.GroupOrders`,
`MorpheusMathlib.Paper15HermiteCerts`, and `MorpheusMathlib.Paper15PC8`, using only
`[propext, Quot.sound, Classical.choice]` with zero `sorry`, zero `sorryAx`, and zero
`Lean.ofReduceBool`.
-/

@[expose] public section

namespace MorpheusPaper15

open Matrix Polynomial NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical

def D_MAX : ℕ := 890007374

def D_MIN_R7 : ℕ := 883114509

def D_MIN_PC7 : ℕ := 883130516

noncomputable def t2Cent {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2

def ghostA8Shadow (u : ℝ) : ℝ := u ^ 4 - 12 * u ^ 3 + 18 * u ^ 2 + 1

def polyEsymmCoeff (f : Polynomial ℤ) (n j : ℕ) : ℤ :=
  if j ≤ n then (-1 : ℤ) ^ j * f.coeff (n - j) else 0

def newtonPowerSum (f : Polynomial ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => (n : ℤ)
  | k + 1 =>
    (-1 : ℤ) ^ (k + 2) * (k + 1 : ℤ) * polyEsymmCoeff f n (k + 1) -
      ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (j + 1) * polyEsymmCoeff f n (j + 1) * newtonPowerSum f n (k - j)

def polyHermiteMatrix (f : Polynomial ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => newtonPowerSum f n (i.1 + j.1)

noncomputable def t2NormField (K : Type*) [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ w : {w : InfinitePlace K // IsReal w}, ((mixedEmbedding K x).1 w) ^ 2

noncomputable def t2CentField (K : Type*) [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ w : {w : InfinitePlace K // IsReal w},
    ((mixedEmbedding K x).1 w - (Algebra.trace ℚ K x : ℝ) / (Module.finrank ℚ K : ℝ)) ^ 2

noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

noncomputable def minkowskiHermiteConst (d : ℕ) : ℝ :=
  (4 : ℝ) / (unitBallVolume d) ^ ((2 : ℝ) / (d : ℝ))

def IsHermiteBound (d : ℕ) (γ : ℝ) : Prop :=
  ∀ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    ∃ v ∈ Λ, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ γ * (ZLattice.covolume Λ) ^ ((2 : ℝ) / (d : ℝ))

private lemma polyEsymmCoeff_eq (f : Polynomial ℤ) (n j : ℕ) :
    polyEsymmCoeff f n j = MorpheusMathlib.HermiteSylvester.polyEsymmCoeff f n j :=
  rfl

private lemma newtonPowerSum_eq (f : Polynomial ℤ) (n : ℕ) :
    ∀ m : ℕ, newtonPowerSum f n m = MorpheusMathlib.HermiteSylvester.newtonPowerSum f n m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp [newtonPowerSum, MorpheusMathlib.HermiteSylvester.newtonPowerSum]
    | succ k =>
      simp only [newtonPowerSum, MorpheusMathlib.HermiteSylvester.newtonPowerSum,
        polyEsymmCoeff_eq]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [ih (k - j) (by omega)]

private lemma polyHermiteMatrix_eq (f : Polynomial ℤ) (n : ℕ) :
    polyHermiteMatrix f n = MorpheusMathlib.HermiteSylvester.polyHermiteMatrix f n := by
  ext i j
  exact newtonPowerSum_eq f n (i.1 + j.1)

-- ============================================================================
-- A. Sylvester's Criterion & Hermite's Real-Root Theorem (1856) (`Tier F1`)
-- ============================================================================

theorem posDef_iff_leadingPrincipalMinors_pos {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    M.PosDef ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        0 < (M.submatrix (Fin.castLE hm) (Fin.castLE hm)).det :=
  MorpheusMathlib.HermiteSylvester.posDef_iff_leadingPrincipalMinors_pos M hM

theorem newtonPowerSum_eq_sum_pow {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) :
    ∀ m : ℕ, (newtonPowerSum f n m : R) = ∑ k : Fin n, (x k) ^ m := fun m => by
  rw [newtonPowerSum_eq]
  exact MorpheusMathlib.HermiteSylvester.newtonPowerSum_eq_sum_pow hsplit m

theorem polyHermiteMatrix_map_eq_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) :
    (polyHermiteMatrix f n).map (Int.castRingHom R) =
      (Matrix.vandermonde x)ᵀ * Matrix.vandermonde x := by
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.HermiteSylvester.polyHermiteMatrix_map_eq_vandermonde hsplit

theorem polyHermiteMatrix_det_eq_vandermonde_sq {R : Type*} [CommRing R] {n : ℕ}
    {f : Polynomial ℤ} {x : Fin n → R}
    (hsplit : f.map (Int.castRingHom R) = ∏ k : Fin n, (X - C (x k))) :
    ((polyHermiteMatrix f n).det : R) = (Matrix.vandermonde x).det ^ 2 := by
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.HermiteSylvester.polyHermiteMatrix_det_eq_vandermonde_sq hsplit

theorem splits_real_and_separable_iff_hermiteMatrix_posDef {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ↔
      ((polyHermiteMatrix f n).map (Int.castRingHom ℝ)).PosDef := by
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.HermiteSylvester.splits_real_and_separable_iff_hermiteMatrix_posDef
    hf_monic hf_deg

theorem splits_real_and_separable_iff_leadingPrincipalMinors_pos {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        0 < ((polyHermiteMatrix f n).submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.HermiteSylvester.splits_real_and_separable_iff_leadingPrincipalMinors_pos
    hf_monic hf_deg

-- ============================================================================
-- A2. Hunter–Minkowski Geometry of Numbers on Totally Real `NumberField`s (`Tier F1`)
-- ============================================================================

theorem minkowski_isHermiteBound (d : ℕ) (hd : 1 ≤ d) :
    IsHermiteBound d (minkowskiHermiteConst d) :=
  MorpheusMathlib.HunterMinkowski.minkowski_isHermiteBound d hd

theorem exists_integralBasis_zero_eq_one (K : Type*) [Field K] [NumberField K]
    (hn : 1 ≤ Module.finrank ℚ K) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K), b ⟨0, hn⟩ = 1 :=
  MorpheusMathlib.HunterMinkowski.exists_integralBasis_zero_eq_one K hn

theorem hunter_theorem_of_hermiteBound (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hn : 2 ≤ Module.finrank ℚ K) {γ : ℝ}
    (hγ : IsHermiteBound (Module.finrank ℚ K - 1) γ) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ ((Module.finrank ℚ K / 2 : ℕ) : ℤ) ∧
      t2CentField K (α : K) ≤
        γ * ((|NumberField.discr K| : ℝ) / (Module.finrank ℚ K : ℝ)) ^
          ((1 : ℝ) / ((Module.finrank ℚ K - 1 : ℕ) : ℝ)) ∧
      t2NormField K (α : K) ≤
        ((Algebra.trace ℤ (𝓞 K) α : ℝ) ^ 2) / (Module.finrank ℚ K : ℝ) +
          γ * ((|NumberField.discr K| : ℝ) / (Module.finrank ℚ K : ℝ)) ^
            ((1 : ℝ) / ((Module.finrank ℚ K - 1 : ℕ) : ℝ)) :=
  MorpheusMathlib.HunterMinkowski.hunter_theorem_of_hermiteBound K hn hγ

theorem hunter_minkowski_totallyReal (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hn : 2 ≤ Module.finrank ℚ K) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ ((Module.finrank ℚ K / 2 : ℕ) : ℤ) ∧
      t2CentField K (α : K) ≤
        minkowskiHermiteConst (Module.finrank ℚ K - 1) *
          ((|NumberField.discr K| : ℝ) / (Module.finrank ℚ K : ℝ)) ^
            ((1 : ℝ) / ((Module.finrank ℚ K - 1 : ℕ) : ℝ)) ∧
      t2NormField K (α : K) ≤
        ((Algebra.trace ℤ (𝓞 K) α : ℝ) ^ 2) / (Module.finrank ℚ K : ℝ) +
          minkowskiHermiteConst (Module.finrank ℚ K - 1) *
            ((|NumberField.discr K| : ℝ) / (Module.finrank ℚ K : ℝ)) ^
              ((1 : ℝ) / ((Module.finrank ℚ K - 1 : ℕ) : ℝ)) :=
  MorpheusMathlib.HunterMinkowski.hunter_minkowski_totallyReal K hn

theorem two_inert_sublattice_contraction (K : Type*) [Field K] [NumberField K]
    (c : ℤ) (β : 𝓞 K) :
    t2CentField K (((c : 𝓞 K) + 2 * β : 𝓞 K) : K) = 4 * t2CentField K (β : K) ∧
    ((∀ m : ℤ, ((c : 𝓞 K) + 2 * β) ≠ (m : 𝓞 K)) → ∀ m : ℤ, β ≠ (m : 𝓞 K)) :=
  MorpheusMathlib.HunterMinkowski.two_inert_sublattice_contraction K c β

theorem paper15_deg7_e6_hunter_ceiling (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 7)
    (hdiscr : |NumberField.discr K| ≤ 890007374)
    (hE6 : IsHermiteBound 6 (((64 : ℝ) / 3) ^ ((1 : ℝ) / 6))) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ 3 ∧
      t2CentField K (α : K) < (262 : ℝ) / 7 :=
  MorpheusMathlib.HunterMinkowski.paper15_deg7_e6_hunter_ceiling K hdeg hdiscr hE6

theorem paper15_deg8_e7_hunter_ceiling (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hdeg : Module.finrank ℚ K = 8)
    (hdiscr : |NumberField.discr K| ≤ 890007374)
    (hE7 : IsHermiteBound 7 ((64 : ℝ) ^ ((1 : ℝ) / 7))) :
    ∃ α : 𝓞 K,
      (∀ m : ℤ, α ≠ (m : 𝓞 K)) ∧
      0 ≤ Algebra.trace ℤ (𝓞 K) α ∧
      Algebra.trace ℤ (𝓞 K) α ≤ 4 ∧
      t2CentField K (α : K) < (205 : ℝ) / 8 :=
  MorpheusMathlib.HunterMinkowski.paper15_deg8_e7_hunter_ceiling K hdeg hdiscr hE7

-- ============================================================================
-- A3. Dedekind–Frobenius Galois Divisibility, Rabin Irreducibility & Even-Octic Imprimitivity (`Tier F1`)
-- ============================================================================

noncomputable def f29737Poly : Polynomial ℤ :=
  X ^ 7 - C 2 * X ^ 6 - C 15 * X ^ 5 + C 18 * X ^ 4 + C 49 * X ^ 3 +
    C 2 * X ^ 2 - C 29 * X - C 11

noncomputable def pohst7Poly : Polynomial ℤ :=
  X ^ 7 - X ^ 6 - C 6 * X ^ 5 + C 4 * X ^ 4 + C 10 * X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 1

noncomputable def q17Poly : Polynomial ℤ :=
  X ^ 8 + X ^ 7 - C 7 * X ^ 6 - C 6 * X ^ 5 + C 15 * X ^ 4 + C 10 * X ^ 3 - C 10 * X ^ 2 - C 4 * X + C 1

noncomputable def track2Hit09Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 12 * X ^ 6 + C 12 * X ^ 5 + C 37 * X ^ 4 - C 27 * X ^ 3 - C 38 * X ^ 2 + C 16 * X + C 8

noncomputable def track2Hit10Poly : Polynomial ℤ :=
  X ^ 8 - X ^ 7 - C 11 * X ^ 6 + C 4 * X ^ 5 + C 34 * X ^ 4 + C 2 * X ^ 3 - C 23 * X ^ 2 - C 5 * X + C 1

theorem exists_gal_dvd_orderOf_of_irreducible_dvd_mod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    (hdvd : g ∣ f.map (Int.castRingHom (ZMod p))) :
    ∃ σ : (f.map (Int.castRingHom ℚ)).Gal, g.natDegree ∣ orderOf σ :=
  MorpheusMathlib.DedekindGalois.exists_gal_dvd_orderOf_of_irreducible_dvd_mod hf hg hdvd

theorem natDegree_dvd_card_gal_of_irreducible_dvd_mod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    (hdvd : g ∣ f.map (Int.castRingHom (ZMod p))) :
    g.natDegree ∣ Nat.card (f.map (Int.castRingHom ℚ)).Gal :=
  MorpheusMathlib.DedekindGalois.natDegree_dvd_card_gal_of_irreducible_dvd_mod hf hg hdvd

theorem not_injective_gal_of_irreducible_dvd_mod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    (hdvd : g ∣ f.map (Int.castRingHom (ZMod p)))
    {H : Type*} [Group H] (hH : ¬ (g.natDegree ∣ Nat.card H))
    (φ : (f.map (Int.castRingHom ℚ)).Gal →* H) :
    ¬ Function.Injective φ :=
  MorpheusMathlib.DedekindGalois.not_injective_gal_of_irreducible_dvd_mod hf hg hdvd hH φ

theorem irreducible_of_rabin_witness {p : ℕ} [Fact p.Prime]
    {f : Polynomial (ZMod p)} (hf_monic : f.Monic) (hf_deg : 1 ≤ f.natDegree)
    (hfull : f ∣ X ^ (p ^ f.natDegree) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ f.natDegree →
      IsCoprime f (X ^ (p ^ (f.natDegree / q)) - X)) :
    Irreducible f :=
  MorpheusMathlib.DedekindGalois.irreducible_of_rabin_witness hf_monic hf_deg hfull hcop

theorem irreducible_map_rat_of_irreducible_map_zmod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    (hirred : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) :=
  MorpheusMathlib.DedekindGalois.irreducible_map_rat_of_irreducible_map_zmod hf hirred

theorem f29737_irreducible_rat :
    Irreducible (f29737Poly.map (Int.castRingHom ℚ)) :=
  MorpheusMathlib.DedekindGalois.f29737_irreducible_rat

theorem pohst7_irreducible_rat :
    Irreducible (pohst7Poly.map (Int.castRingHom ℚ)) :=
  MorpheusMathlib.DedekindGalois.pohst7_irreducible_rat

theorem q17_irreducible_rat :
    Irreducible (q17Poly.map (Int.castRingHom ℚ)) :=
  MorpheusMathlib.DedekindGalois.q17_irreducible_rat

theorem track2Hit09_irreducible_rat :
    Irreducible (track2Hit09Poly.map (Int.castRingHom ℚ)) :=
  MorpheusMathlib.DedekindGalois.track2Hit09_irreducible_rat

theorem track2Hit10_irreducible_rat :
    Irreducible (track2Hit10Poly.map (Int.castRingHom ℚ)) :=
  MorpheusMathlib.DedekindGalois.track2Hit10_irreducible_rat

theorem f29737_five_dvd_card_gal :
    5 ∣ Nat.card (f29737Poly.map (Int.castRingHom ℚ)).Gal :=
  MorpheusMathlib.DedekindGalois.f29737_five_dvd_card_gal

theorem f29737_gal_not_injective_GL3_ZMod2
    (φ : (f29737Poly.map (Int.castRingHom ℚ)).Gal →* GL (Fin 3) (ZMod 2)) :
    ¬ Function.Injective φ :=
  MorpheusMathlib.DedekindGalois.f29737_gal_not_injective_GL3_ZMod2 φ

theorem f29737_gal_not_injective_AGL3_2
    (φ : (f29737Poly.map (Int.castRingHom ℚ)).Gal →*
      ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))) :
    ¬ Function.Injective φ :=
  MorpheusMathlib.DedekindGalois.f29737_gal_not_injective_AGL3_2 φ

theorem even_poly_proper_subfield (q : Polynomial ℚ) (hq_deg : 2 ≤ q.natDegree)
    [Fact (Irreducible (q.comp (X ^ 2)))] :
    let K := AdjoinRoot (q.comp (X ^ 2))
    let E : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ {(AdjoinRoot.root (q.comp (X ^ 2))) ^ 2}
    Module.finrank ℚ E = q.natDegree ∧
    Module.finrank E K = 2 ∧
    (⊥ : IntermediateField ℚ K) < E ∧
    E < ⊤ :=
  MorpheusMathlib.DedekindGalois.even_poly_proper_subfield q hq_deg

theorem even_octic_proper_quartic_subfield (q : Polynomial ℚ) (hq_deg : q.natDegree = 4)
    [Fact (Irreducible (q.comp (X ^ 2)))] :
    let K := AdjoinRoot (q.comp (X ^ 2))
    let E : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ {(AdjoinRoot.root (q.comp (X ^ 2))) ^ 2}
    Module.finrank ℚ E = 4 ∧
    Module.finrank E K = 2 ∧
    (⊥ : IntermediateField ℚ K) < E ∧
    E < ⊤ :=
  MorpheusMathlib.DedekindGalois.even_octic_proper_quartic_subfield q hq_deg

-- ============================================================================
-- A4. Dedekind's 1878 `p`-Maximality, Cramer Discriminant–Index, Stickelberger & `NumberField.discr` (`Tier F1`)
-- ============================================================================

theorem isTotallyReal_adjoinRoot_iff_splits_real
    {f : Polynomial ℤ} (hf_monic : f.Monic)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))] :
    NumberField.IsTotallyReal (AdjoinRoot (f.map (Int.castRingHom ℚ))) ↔
      (f.map (Int.castRingHom ℝ)).Splits :=
  MorpheusMathlib.DedekindCriterion.isTotallyReal_adjoinRoot_iff_splits_real hf_monic

theorem isTotallyReal_adjoinRoot_iff_leadingPrincipalMinors_pos {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))] :
    NumberField.IsTotallyReal (AdjoinRoot (f.map (Int.castRingHom ℚ))) ↔
      ∀ (m : ℕ) (hm : m ≤ n),
        0 < ((polyHermiteMatrix f n).submatrix (Fin.castLE hm) (Fin.castLE hm)).det := by
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.DedekindCriterion.isTotallyReal_adjoinRoot_iff_leadingPrincipalMinors_pos
    hf_monic hf_deg

theorem polyHermiteMatrix_det_eq_sq_mul_discr {n : ℕ}
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : f.natDegree = n)
    [hf_irred : Fact (Irreducible (f.map (Int.castRingHom ℚ)))]
    (θ : 𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))
    (hθ : (θ : AdjoinRoot (f.map (Int.castRingHom ℚ))) =
      AdjoinRoot.root (f.map (Int.castRingHom ℚ))) :
    ∃ k : ℕ,
      0 < k ∧
      (polyHermiteMatrix f n).det =
        (k : ℤ) ^ 2 * NumberField.discr (AdjoinRoot (f.map (Int.castRingHom ℚ))) ∧
      NumberField.RingOfIntegers.exponent θ ∣ k ∧
      k ∣ (NumberField.RingOfIntegers.exponent θ) ^ n ∧
      (∀ p : ℕ, p.Prime → (p ∣ k ↔ p ∣ NumberField.RingOfIntegers.exponent θ)) ∧
      (k = 1 ↔ Algebra.adjoin ℤ ({θ} : Set (𝓞 (AdjoinRoot (f.map (Int.castRingHom ℚ))))) = ⊤) := by
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.DedekindCriterion.polyHermiteMatrix_det_eq_sq_mul_discr
    hf_monic hf_deg θ hθ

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
          w * m.map (Int.castRingHom (ZMod p)) = 1 :=
  MorpheusMathlib.DedekindCriterion.not_dvd_exponent_iff_dedekind θ hprim hsplit hg_sqf hh_rad

theorem stickelberger_discr_mod_four (K : Type*) [Field K] [NumberField K] :
    NumberField.discr K % 4 = 0 ∨ NumberField.discr K % 4 = 1 :=
  MorpheusMathlib.DedekindCriterion.stickelberger_discr_mod_four K

theorem pohst7_numberField_cert :
    let f := pohst7Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    ∀ [Fact (Irreducible (f.map (Int.castRingHom ℚ)))],
      NumberField.IsTotallyReal K ∧
      NumberField.discr K = 20134393 ∧
      ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
        Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ :=
  ⟨MorpheusMathlib.DedekindGalois.pohst7_irreducible_rat,
    fun [_] => MorpheusMathlib.DedekindCriterion.pohst7_numberField_cert⟩

theorem q17_numberField_cert :
    let f := q17Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    ∀ [Fact (Irreducible (f.map (Int.castRingHom ℚ)))],
      NumberField.IsTotallyReal K ∧
      NumberField.discr K = 410338673 ∧
      ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
        Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ :=
  ⟨MorpheusMathlib.DedekindGalois.q17_irreducible_rat,
    fun [_] => MorpheusMathlib.DedekindCriterion.q17_numberField_cert⟩

theorem f29737_numberField_cert :
    let f := f29737Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    ∀ [Fact (Irreducible (f.map (Int.castRingHom ℚ)))],
      NumberField.IsTotallyReal K ∧
      NumberField.discr K = 43330169281 ∧
      (∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
        Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤) ∧
      (∀ φ : (f.map (Int.castRingHom ℚ)).Gal →*
        ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)), ¬ Function.Injective φ) :=
  ⟨MorpheusMathlib.DedekindGalois.f29737_irreducible_rat,
    fun [_] => MorpheusMathlib.DedekindCriterion.f29737_numberField_cert⟩

theorem track2Hit09_numberField_cert :
    let f := track2Hit09Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    ∀ [Fact (Irreducible (f.map (Int.castRingHom ℚ)))],
      NumberField.IsTotallyReal K ∧
      3541469468 ≤ NumberField.discr K ∧
      890007374 < NumberField.discr K ∧
      ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
        2 ∣ NumberField.RingOfIntegers.exponent θ :=
  ⟨MorpheusMathlib.DedekindGalois.track2Hit09_irreducible_rat,
    fun [_] => MorpheusMathlib.DedekindCriterion.track2Hit09_numberField_cert⟩

theorem track2Hit10_numberField_cert :
    let f := track2Hit10Poly
    let K := AdjoinRoot (f.map (Int.castRingHom ℚ))
    Irreducible (f.map (Int.castRingHom ℚ)) ∧
    ∀ [Fact (Irreducible (f.map (Int.castRingHom ℚ)))],
      NumberField.IsTotallyReal K ∧
      NumberField.discr K = 16601259179648 ∧
      890007374 < NumberField.discr K ∧
      ∃ θ : 𝓞 K, (θ : K) = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ∧
        Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) = ⊤ :=
  ⟨MorpheusMathlib.DedekindGalois.track2Hit10_irreducible_rat,
    fun [_] => MorpheusMathlib.DedekindCriterion.track2Hit10_numberField_cert⟩

-- ============================================================================
-- A5. Universal Graded Characteristic Polynomial Law — Zero Index Assumption
--     (Paper #15, Proposition 3.2 `prop:luts`)
-- ============================================================================

theorem charpoly_eq_mul_of_invariant {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.Finite R V] [Module.Free R V]
    (W : Submodule R V) [Module.Free R W] [Module.Finite R W] [Module.Free R (V ⧸ W)]
    (e : V →ₗ[R] V) (he : W ≤ W.comap e) :
    e.charpoly = (e.restrict he).charpoly * (W.mapQ W e he).charpoly :=
  MorpheusMathlib.GradedCharpoly.charpoly_eq_mul_of_invariant W e he

theorem charpoly_lmul_eq_minpoly_pow {F L : Type*} [Field F] [Field L]
    [Algebra F L] [FiniteDimensional F L] (a : L) :
    (minpoly F a).Monic ∧
    Irreducible (minpoly F a) ∧
    (minpoly F a).natDegree ∣ Module.finrank F L ∧
    (Algebra.lmul F L a).charpoly =
      (minpoly F a) ^ (Module.finrank F L / (minpoly F a).natDegree) :=
  MorpheusMathlib.GradedCharpoly.charpoly_lmul_eq_minpoly_pow a

theorem charpoly_map_zmod_eq_prod_prime_factors
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (α : 𝓞 K) :
    let P : Finset (Ideal (𝓞 K)) :=
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
    ∃ q : Ideal (𝓞 K) → Polynomial (ZMod p),
      (∀ 𝔭 ∈ P,
        (q 𝔭).Monic ∧
        Irreducible (q 𝔭) ∧
        (q 𝔭).natDegree ∣ 𝔭.inertiaDeg ℤ ∧
        (∀ c : ℤ, (q 𝔭).eval (c : ZMod p) = 0 ↔ α - (c : 𝓞 K) ∈ 𝔭)) ∧
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) =
        ∏ 𝔭 ∈ P, (q 𝔭) ^ (𝔭.ramificationIdx ℤ * (𝔭.inertiaDeg ℤ / (q 𝔭).natDegree)) :=
  MorpheusMathlib.GradedCharpoly.charpoly_map_zmod_eq_prod_prime_factors K p α

theorem charpoly_map_zmod_of_inert_prime
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime) (α : 𝓞 K) :
    ∃ q : Polynomial (ZMod p),
      q.Monic ∧
      Irreducible q ∧
      q.natDegree ∣ Module.finrank ℚ K ∧
      (∀ c : ℤ, q.eval (c : ZMod p) = 0 ↔ (p : 𝓞 K) ∣ α - (c : 𝓞 K)) ∧
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) =
        q ^ (Module.finrank ℚ K / q.natDegree) :=
  MorpheusMathlib.GradedCharpoly.charpoly_map_zmod_of_inert_prime K p hinert α

theorem irreducible_charpoly_mod_of_inert_prime_deg
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime]
    (hinert : (Ideal.span {(p : 𝓞 K)}).IsPrime)
    (hdeg_prime : (Module.finrank ℚ K).Prime)
    (α : 𝓞 K) (hndvd : ∀ c : ℤ, ¬ ((p : 𝓞 K) ∣ α - (c : 𝓞 K))) :
    Irreducible (((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p))) :=
  MorpheusMathlib.GradedCharpoly.irreducible_charpoly_mod_of_inert_prime_deg
    K p hinert hdeg_prime α hndvd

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
      ((Algebra.lmul ℤ (𝓞 K) α).charpoly).map (Int.castRingHom (ZMod p)) :=
  MorpheusMathlib.GradedCharpoly.no_simple_root_charpoly_mod_of_no_unramified_deg_one
    K p hno_deg1 α r hroot

theorem pow_min_inertiaDeg_dvd_charpoly_eval
    (K : Type*) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (k : ℕ)
    (hk : ∀ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {(p : 𝓞 K)})).toFinset,
      k ≤ 𝔭.inertiaDeg ℤ)
    (α : 𝓞 K) (m : ℤ)
    (hdvd : (p : ℤ) ∣ ((Algebra.lmul ℤ (𝓞 K) α).charpoly).eval m) :
    (p : ℤ) ^ k ∣ ((Algebra.lmul ℤ (𝓞 K) α).charpoly).eval m :=
  MorpheusMathlib.GradedCharpoly.pow_min_inertiaDeg_dvd_charpoly_eval K p k hk α m hdvd

-- ============================================================================
-- B. Canonical Mathlib4 Finite Group Orders (`GL_3(𝔽_2)`, `AGL_3(2)`)
-- ============================================================================

theorem card_GL3_ZMod2 : Nat.card (GL (Fin 3) (ZMod 2)) = 168 :=
  MorpheusMathlib.GroupOrders.card_GL3_ZMod2

theorem card_AGL3_2 :
    Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) = 1344 :=
  MorpheusMathlib.GroupOrders.card_AGL3_2

theorem not_five_dvd_card_GL3_ZMod2 : ¬ (5 ∣ Nat.card (GL (Fin 3) (ZMod 2))) :=
  MorpheusMathlib.GroupOrders.not_five_dvd_card_GL3_ZMod2

theorem not_five_dvd_card_AGL3_2 :
    ¬ (5 ∣ Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))) :=
  MorpheusMathlib.GroupOrders.not_five_dvd_card_AGL3_2

-- ============================================================================
-- C. Paper #15 (`PC-VIII`) Hermite–Sylvester Total-Reality & Ghost Certifications
-- ============================================================================

theorem neg_m51_ghost8_not_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 - X ^ 7 - C 11 * X ^ 6 + C 8 * X ^ 5 + C 36 * X ^ 4 -
        C 5 * X ^ 3 - C 43 * X ^ 2 - C 20 * X - C 2
    ¬ ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 883515116 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.ghost8_not_totallyReal_and_disc

theorem neg_m51_ghost15_not_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 - C 2 * X ^ 7 - C 9 * X ^ 6 + C 7 * X ^ 5 + C 23 * X ^ 4 -
        C 11 * X ^ 2 - C 4 * X - C 1
    ¬ ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 470096045201 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.ghost15_not_totallyReal_and_disc

theorem neg_m51_ghostA8_not_totallyReal :
    let f : Polynomial ℤ := X ^ 8 - C 12 * X ^ 6 + C 18 * X ^ 4 + C 1
    ¬ ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 931427428335616 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.ghostA8_not_totallyReal_and_disc

theorem neg_m52_trapFP_not_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 - C 4 * X ^ 7 - C 8 * X ^ 6 + C 42 * X ^ 5 + C 3 * X ^ 4 -
        C 127 * X ^ 3 + C 73 * X ^ 2 + C 91 * X - C 70
    ¬ ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = -12133916763248063 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.negM52TrapFP_not_totallyReal_and_disc

theorem neg_m52_trapFR_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 + X ^ 7 - C 14 * X ^ 6 - C 10 * X ^ 5 + C 45 * X ^ 4 +
        C 21 * X ^ 3 - C 46 * X ^ 2 - C 8 * X + C 11
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 13929177795947729 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.negM52TrapFR_totallyReal_and_disc

theorem pohst7_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 7 - X ^ 6 - C 6 * X ^ 5 + C 4 * X ^ 4 + C 10 * X ^ 3 - C 4 * X ^ 2 - C 4 * X + C 1
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 7).det = 20134393 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.pohst7_totallyReal_and_disc

theorem q17_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 + X ^ 7 - C 7 * X ^ 6 - C 6 * X ^ 5 + C 15 * X ^ 4 +
        C 10 * X ^ 3 - C 10 * X ^ 2 - C 4 * X + C 1
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 410338673 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.q17_totallyReal_and_disc

theorem f29737_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 7 - C 2 * X ^ 6 - C 15 * X ^ 5 + C 18 * X ^ 4 + C 49 * X ^ 3 +
        C 2 * X ^ 2 - C 29 * X - C 11
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 7).det = 43330169281 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.f29737_totallyReal_and_disc

theorem track1_hit1_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 - X ^ 7 - C 11 * X ^ 6 + C 4 * X ^ 5 + C 28 * X ^ 4 -
        C 7 * X ^ 3 - C 13 * X ^ 2 + C 2 * X + C 1
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 227062598912 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.track1Hit1_totallyReal_and_disc

theorem track2_hit09_global_min_totallyReal :
    let f : Polynomial ℤ :=
      X ^ 8 - X ^ 7 - C 12 * X ^ 6 + C 12 * X ^ 5 + C 37 * X ^ 4 -
        C 27 * X ^ 3 - C 38 * X ^ 2 + C 16 * X + C 8
    ((f.map (Int.castRingHom ℝ)).Splits ∧ (f.map (Int.castRingHom ℝ)).Separable) ∧
    (polyHermiteMatrix f 8).det = 14505858940928 := by
  dsimp only
  rw [polyHermiteMatrix_eq]
  exact MorpheusMathlib.Paper15HermiteCerts.track2Hit09_totallyReal_and_disc

-- ============================================================================
-- D. Paper #15 (`PC-VIII`) Real-Analytic, Polynomial, Prime & Corridor Theorems
-- ============================================================================

-- 1. Centered Minkowski Energy & Real-Analytic Hunter–Schur Laws (`thm:slicing`)

theorem t2Cent_eq_sum_sq_sub {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    t2Cent x = (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2 / (n : ℝ) :=
  MorpheusMathlib.Paper15PC8.t2Cent_eq_sum_sq_sub hn x

theorem t2Cent_translate_invariant {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (k : ℝ) :
    t2Cent (fun i => x i + k) = t2Cent x :=
  MorpheusMathlib.Paper15PC8.t2Cent_translate_invariant hn x k

theorem t2Cent_neg_invariant {n : ℕ} (x : Fin n → ℝ) :
    t2Cent (fun i => -x i) = t2Cent x :=
  MorpheusMathlib.Paper15PC8.t2Cent_neg_invariant x

theorem universal_laguerre_samuelson_real {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (hsum : ∑ i : Fin n, y i = 0) (j : Fin n) :
    (n : ℝ) * (y j) ^ 2 ≤ ((n : ℝ) - 1) * ∑ i : Fin n, (y i) ^ 2 :=
  MorpheusMathlib.Paper15PC8.universal_laguerre_samuelson_real hn y hsum j

theorem universal_hankel_psd_real {n : ℕ} (y : Fin n → ℝ)
    (hsum : ∑ i : Fin n, y i = 0) :
    let S2 : ℝ := ∑ i : Fin n, (y i) ^ 2
    let S3 : ℝ := ∑ i : Fin n, (y i) ^ 3
    let S4 : ℝ := ∑ i : Fin n, (y i) ^ 4
    0 ≤ (n : ℝ) * S2 * ((n : ℝ) * S2 * S4 - (n : ℝ) * S3 ^ 2 - S2 ^ 3) :=
  MorpheusMathlib.Paper15PC8.universal_hankel_psd_real y hsum

theorem deg8_amgm_constant_term_real (x : Fin 8 → ℝ) :
    |∏ i : Fin 8, x i| ≤ ((∑ i : Fin 8, (x i) ^ 2) / 8) ^ 4 :=
  MorpheusMathlib.Paper15PC8.deg8_amgm_constant_term_real x

theorem e6_e7_real_hunter_ceilings :
    (64 * (D_MAX : ℝ) / 21) ^ ((1 : ℝ) / 6) < (262 : ℝ) / 7 ∧
    (8 * (D_MAX : ℝ)) ^ ((1 : ℝ) / 7) < (205 : ℝ) / 8 ∧
    (8 * (D_MAX : ℝ)) ^ ((1 : ℝ) / 7) < (207 : ℝ) / 8 :=
  MorpheusMathlib.Paper15PC8.e6_e7_real_hunter_ceilings

-- 2. Zero-Index Tables & Real 2-Inert Scaling (`prop:luts`)

theorem two_inert_scaling_real {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (c : ℝ) :
    t2Cent (fun i => c + 2 * y i) = 4 * t2Cent y :=
  MorpheusMathlib.Paper15PC8.two_inert_scaling_real hn y c

theorem no_int_div_of_no_zmod_root (p : ℕ) (f : Polynomial ℤ)
    (hno : ∀ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0) (n : ℤ) :
    ¬ ((p : ℤ) ∣ f.eval n) :=
  MorpheusMathlib.Paper15PC8.no_int_div_of_no_zmod_root p f hno n

-- 3. Literal Real-Analytic Zero-Transcendental Euler Bound (`lem:euler`)

theorem algebraic_euler_bound_real (p : ℕ) (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) < 1 - (2 : ℝ) / (3 * (p : ℝ) ^ 2) :=
  MorpheusMathlib.Paper15PC8.algebraic_euler_bound_real p hp

-- 4. Track A Degree-7 `E_6` Polynomial & Prime Rigidity (`thm:agl3`)

theorem not_irreducible_of_mul_pos_deg {g h : Polynomial ℤ}
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) :
    ¬ Irreducible (g * h) :=
  MorpheusMathlib.Paper15PC8.not_irreducible_of_mul_pos_deg hg hh

theorem deg7_hit2_not_irreducible :
    ¬ Irreducible
      ((X ^ 7 - X ^ 6 - 16 * X ^ 5 + 15 * X ^ 4 + 60 * X ^ 3 - 52 * X ^ 2 - 38 * X + C 7) :
        Polynomial ℤ) :=
  MorpheusMathlib.Paper15PC8.deg7_hit2_not_irreducible

theorem deg7_hit6_not_irreducible :
    ¬ Irreducible
      ((X ^ 7 - 3 * X ^ 6 - 12 * X ^ 5 + 38 * X ^ 4 - 4 * X ^ 3 - 31 * X ^ 2 + 6 * X + C 4) :
        Polynomial ℤ) :=
  MorpheusMathlib.Paper15PC8.deg7_hit6_not_irreducible

theorem deg7_f29737_mod13_and_a7_obstruction :
    ((X ^ 7 - 2 * X ^ 6 - 15 * X ^ 5 + 18 * X ^ 4 + 49 * X ^ 3 + 2 * X ^ 2 - 29 * X - C 11 :
        Polynomial ℤ).map (Int.castRingHom (ZMod 13))) =
      (X - C 1) * (X - C 4) * (X ^ 5 + 3 * X ^ 4 + 9 * X ^ 3 + 12 * X ^ 2 + 8 * X + C 7) ∧
    ¬ (5 ∣ Nat.card (GL (Fin 3) (ZMod 2))) ∧
    (5 ∣ Fintype.card (alternatingGroup (Fin 7))) :=
  MorpheusMathlib.Paper15PC8.deg7_f29737_mod13_and_a7_obstruction

theorem m13_nat_prime_and_semiprime_rigidity :
    Nat.Prime 29723 ∧ Nat.Prime 29741 ∧ Nat.Prime 29753 ∧
    Nat.Prime 29759 ∧ Nat.Prime 29761 ∧ Nat.Prime 29789 ∧
    (29719 = 113 * 263 ∧ Nat.Prime 113 ∧ Nat.Prime 263) ∧
    (29737 = 131 * 227 ∧ Nat.Prime 131 ∧ Nat.Prime 227) ∧
    (29747 = 151 * 197 ∧ Nat.Prime 151 ∧ Nat.Prime 197) ∧
    (29749 = 71 * 419 ∧ Nat.Prime 71 ∧ Nat.Prime 419) ∧
    (29773 = 19 * 1567 ∧ Nat.Prime 19 ∧ Nat.Prime 1567) ∧
    (29779 = 97 * 307 ∧ Nat.Prime 97 ∧ Nat.Prime 307) ∧
    (29797 = 83 * 359 ∧ Nat.Prime 83 ∧ Nat.Prime 359) ∧
    1567 ^ 2 < 20134393 :=
  MorpheusMathlib.Paper15PC8.m13_nat_prime_and_semiprime_rigidity

-- 5. Track B Degree-8 `E_7` Closure & Even-Octic Symmetry (`thm:complete-50of50`, `cor:pure-arith`)

theorem sq115_hit4_not_irreducible :
    ¬ Irreducible
      ((X ^ 8 - 2 * X ^ 7 - 11 * X ^ 6 + 16 * X ^ 5 + 30 * X ^ 4 - 34 * X ^ 3 - 11 * X ^ 2 +
        8 * X + C 1) : Polynomial ℤ) :=
  MorpheusMathlib.Paper15PC8.sq115_hit4_not_irreducible

theorem even_octic_comp_symm {R : Type*} [CommRing R] (q : Polynomial R) (r : R) :
    (q.comp (X ^ 2)).eval (-r) = (q.comp (X ^ 2)).eval r :=
  MorpheusMathlib.Paper15PC8.even_octic_comp_symm q r

theorem track1_and_track2_round2_gap_ratios :
    (14165877872 : ℝ) / (D_MAX : ℝ) > 15.91 ∧
    (56547121408 : ℝ) / (D_MAX : ℝ) > 63.53 ∧
    (43330169281 : ℝ) / (D_MAX : ℝ) > 48.68 :=
  MorpheusMathlib.Paper15PC8.track1_and_track2_round2_gap_ratios

-- 6. Direct Real-Analytic Vieta Refutation of `ghostA8` (`thm:neg-m51-m52`)

theorem neg_m51_ghostA8_shadow_pos_le_three_halves (u : ℝ) (hu : u ≤ 3 / 2) :
    1 ≤ ghostA8Shadow u :=
  MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_shadow_pos_le_three_halves u hu

theorem neg_m51_ghostA8_shadow_at_most_two_real_roots (u1 u2 u3 : ℝ)
    (h12 : u1 < u2) (h23 : u2 < u3)
    (hz1 : ghostA8Shadow u1 = 0) (hz2 : ghostA8Shadow u2 = 0) (hz3 : ghostA8Shadow u3 = 0) :
    False :=
  MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_shadow_at_most_two_real_roots u1 u2 u3 h12 h23 hz1 hz2 hz3

theorem neg_m51_ghostA8_not_five_distinct_real_roots (x1 x2 x3 x4 x5 : ℝ)
    (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (hz1 : ghostA8Shadow (x1 ^ 2) = 0) (hz2 : ghostA8Shadow (x2 ^ 2) = 0)
    (hz3 : ghostA8Shadow (x3 ^ 2) = 0) (hz4 : ghostA8Shadow (x4 ^ 2) = 0)
    (hz5 : ghostA8Shadow (x5 ^ 2) = 0) :
    False :=
  MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_not_five_distinct_real_roots
    x1 x2 x3 x4 x5 h12 h23 h34 h45 hz1 hz2 hz3 hz4 hz5

-- 7. Canonical Mathlib4 Group Orders & Corridor Inequalities (`thm:grand`)

theorem canonical_group_orders_and_corridor_bounds :
    Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    Nat.card ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2)) = 1344 ∧
    Fintype.card (alternatingGroup (Fin 8)) = 20160 ∧
    Fintype.card (Equiv.Perm (Fin 8)) = 40320 ∧
    D_MIN_R7 < D_MIN_PC7 ∧
    D_MIN_PC7 < D_MAX ∧
    D_MAX < 14165877872 ∧
    (14165877872 : ℕ) < 43330169281 ∧
    (43330169281 : ℕ) < 56547121408 :=
  MorpheusMathlib.Paper15PC8.canonical_group_orders_and_corridor_bounds

end MorpheusPaper15

end
