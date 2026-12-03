module

public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralDomain
public import MorpheusMathlib.GroupOrders
public import MorpheusMathlib.Paper15HermiteCerts

/-!
# Universal Dedekind–Frobenius Mod-`p` Galois Divisibility, Rabin Irreducibility & Even-Octic Imprimitivity (`Tier F1`)

Proves end-to-end over Mathlib4 (`v4.36.0`) canonical types (`Polynomial.Gal`, `ZMod p`,
`AdjoinRoot`, `IntermediateField`, `GL (Fin 3) (ZMod 2)`, `AffineEquiv`):

1. **Universal Dedekind–Frobenius Mod-`p` Galois Divisibility (1880):**
   For every monic `f : Polynomial ℤ`, prime `p`, and irreducible factor
   `g ∣ f.map (Int.castRingHom (ZMod p))`, there exists `σ : (f.map (Int.castRingHom ℚ)).Gal`
   with `g.natDegree ∣ orderOf σ`, hence `g.natDegree ∣ Nat.card (f.map (Int.castRingHom ℚ)).Gal`,
   forbidding any injective group homomorphism `f_Q.Gal →* H` whenever `¬ (g.natDegree ∣ Nat.card H)`.
2. **Universal Rabin Mod-`p` Irreducibility, Pure-Kernel Witnessed Addition-Chain Certifier & Gauss Lift:**
   Proves Rabin's irreducibility criterion over `Polynomial (ZMod p)`, verifies a zero-division
   structural-`List ℕ` witnessed multiplication-chain `decide` engine (zero `native_decide`),
   and lifts `Irreducible (f.map (ZMod p))` to `Irreducible (f.map ℚ)` via Gauss's Lemma.
3. **Paper #15 (`PC-VIII`) Galois Obstruction for `f_29737` & Headline Irreducibility:**
   Proves `Irreducible q5_mod13`, `Irreducible (f29737Poly.map ℚ)`,
   `5 ∣ Nat.card (f29737Poly.map ℚ).Gal`, and non-existence of any injective group homomorphism
   `(f29737Poly.map ℚ).Gal →* GL (Fin 3) (ZMod 2)` or `→* AGL_3(2)`, alongside irreducibility
   over `ℚ` of `pohst7`, `q17`, `track1Hit1`, `track2Hit09`, and `track2Hit10`.
4. **Universal Even-Polynomial Imprimitivity (`even_poly_proper_subfield`):**
   Every irreducible `q(X^2) ∈ ℚ[X]` (`deg q ≥ 2`) generates an imprimitive field `K` with a
   strict intermediate subfield `E = ℚ(α^2)` of degree `[E : ℚ] = deg q` and `[K : E] = 2`.
-/

@[expose] public section

namespace MorpheusMathlib.DedekindGalois

open Polynomial NumberField
open scoped Classical

-- ============================================================================
-- Section 1: Arithmetic & Finite-Field Frobenius Divisibility
-- ============================================================================

/-- If `p ≥ 2`, `d ≥ 1`, and `(p ^ d - 1) ∣ (p ^ m - 1)`, then `d ∣ m`. -/
theorem dvd_of_pow_sub_one_dvd_pow_sub_one {p d m : ℕ} (hp : 2 ≤ p) (hd : 1 ≤ d)
    (hdvd : p ^ d - 1 ∣ p ^ m - 1) : d ∣ m := by
  have hp1 : 1 ≤ p := by omega
  have hmod : ∀ a b : ℕ, (p ^ d - 1) ∣ (p ^ (d * a + b) - p ^ b) := by
    intro a b
    induction a with
    | zero => simp
    | succ a ih =>
      have h1 : p ^ (d * (a + 1) + b) = p ^ d * p ^ (d * a + b) := by
        rw [mul_add, mul_one, add_right_comm, add_comm (d * a + b) d, pow_add]
      have h2 : p ^ d * p ^ (d * a + b) - p ^ b =
          (p ^ d - 1) * p ^ (d * a + b) + (p ^ (d * a + b) - p ^ b) := by
        have hpd : 1 ≤ p ^ d := Nat.one_le_pow d p hp1
        have hle : p ^ b ≤ p ^ (d * a + b) :=
          Nat.pow_le_pow_right hp1 (Nat.le_add_left b (d * a))
        zify [hpd, hle,
          show p ^ b ≤ p ^ d * p ^ (d * a + b) from
            le_trans hle (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity)))]
        ring
      rw [h1, h2]
      exact dvd_add (dvd_mul_right _ _) ih
  set q := m / d
  set r := m % d
  have hdm : d * q + r = m := Nat.div_add_mod m d
  have hstep : (p ^ d - 1) ∣ (p ^ m - p ^ r) := by
    rw [← hdm]; exact hmod q r
  have hrm : p ^ r ≤ p ^ m := Nat.pow_le_pow_right hp1 (by rw [← hdm]; exact Nat.le_add_left r _)
  have h1r : 1 ≤ p ^ r := Nat.one_le_pow r p hp1
  have hdiff : (p ^ m - 1) - (p ^ m - p ^ r) = p ^ r - 1 := by omega
  have hr_dvd : (p ^ d - 1) ∣ (p ^ r - 1) := by
    rw [← hdiff]
    exact Nat.dvd_sub hdvd hstep
  have hr_lt : r < d := Nat.mod_lt m (by omega)
  have hpr_lt : p ^ r < p ^ d := Nat.pow_lt_pow_right hp hr_lt
  have hpr_sub_lt : p ^ r - 1 < p ^ d - 1 := by
    have : 1 ≤ p ^ d := Nat.one_le_pow d p hp1
    omega
  have hpr_eq : p ^ r - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hr_dvd hpr_sub_lt
  have hr_zero : r = 0 := by
    by_contra hr0
    have h1 : 2 ≤ p ^ r :=
      le_trans hp (by simpa using Nat.pow_le_pow_right hp1 (Nat.pos_of_ne_zero hr0))
    omega
  exact Nat.dvd_of_mod_eq_zero hr_zero

/-- If `g ∈ (ZMod p)[X]` is irreducible and splits a root into a `ZMod p`-algebra field `k`
where every element satisfies `y ^ (p ^ m) = y`, then `g.natDegree ∣ m`. -/
theorem natDegree_dvd_of_pow_eq_self {p : ℕ} [hp : Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    {k : Type*} [Field k] [Algebra (ZMod p) k]
    {γ : k} (hγ : aeval γ g = 0)
    {m : ℕ} (hpow : ∀ y : k, y ^ (p ^ m) = y) :
    g.natDegree ∣ m := by
  by_cases hm0 : m = 0
  · rw [hm0]; exact dvd_zero _
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  have hgdeg : 1 ≤ g.natDegree := by
    by_contra h
    have h0 : g.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
    have hc : c ≠ 0 := fun hc0 => hg0 (by rw [hc0, map_zero])
    exact hg.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  let F := AdjoinRoot g
  let φ : F →ₐ[ZMod p] k := AdjoinRoot.liftAlgHom g (Algebra.ofId (ZMod p) k) γ hγ
  have hφ_inj : Function.Injective φ := φ.toRingHom.injective
  have hF_pow : ∀ x : F, x ^ (p ^ m) = x := by
    intro x
    apply hφ_inj
    rw [map_pow]
    exact hpow (φ x)
  let pb := AdjoinRoot.powerBasis hg0
  have : Module.Finite (ZMod p) F := pb.finite
  have : Finite F := Module.finite_of_finite (ZMod p)
  have hF_card : Nat.card F = p ^ g.natDegree := by
    have hdim : Module.finrank (ZMod p) F = g.natDegree := by
      rw [pb.finrank, AdjoinRoot.powerBasis_dim]
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_eq_fintype_card,
      ZMod.card p, hdim]
  have hU_card : Nat.card Fˣ = p ^ g.natDegree - 1 := by
    rw [Nat.card_units, hF_card]
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hu_pow : u ^ (p ^ m - 1) = 1 := by
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp.out.pos
    apply Units.ext
    have hmul : (u : F) * (u : F) ^ (p ^ m - 1) = (u : F) := by
      rw [← pow_succ', Nat.sub_add_cancel h1]
      exact hF_pow (u : F)
    have hmul' : (u : F) * ((u ^ (p ^ m - 1) : Fˣ) : F) = (u : F) * 1 := by
      simpa using hmul
    exact mul_left_cancel₀ u.ne_zero hmul'
  have hdvd_ord : orderOf u ∣ (p ^ m - 1) := orderOf_dvd_of_pow_eq_one hu_pow
  rw [hu, hU_card] at hdvd_ord
  exact dvd_of_pow_sub_one_dvd_pow_sub_one hp.out.two_le hgdeg hdvd_ord

-- ============================================================================
-- Section 2: Universal Dedekind–Frobenius Mod-`p` Galois Divisibility (1880)
-- ============================================================================

/-- **Dedekind–Frobenius Mod-`p` Galois Element Theorem (1880):**
For every monic `f ∈ ℤ[X]`, prime `p`, and irreducible factor `g ∣ f mod p` in `(ZMod p)[X]`,
there exists an element `σ ∈ (f.map (Int.castRingHom ℚ)).Gal` whose order is divisible by
`g.natDegree` (zero separability or unramifiedness hypothesis mod `p` required). -/
theorem exists_gal_dvd_orderOf_of_irreducible_dvd_mod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [hp : Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    (hdvd : g ∣ f.map (Int.castRingHom (ZMod p))) :
    ∃ σ : (f.map (Int.castRingHom ℚ)).Gal, g.natDegree ∣ orderOf σ := by
  set fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  let L := fQ.SplittingField
  have : NumberField L := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective }
  have : IsGalois ℚ L := {}
  let B := 𝓞 L
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_prime : P.IsPrime := by
    rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨Q, -, hQ_prime, hQ_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := B) P ⊥ (by simp)
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    have hp_mem : (p : ℤ) ∈ P := Ideal.subset_span (Set.mem_singleton _)
    rw [← hQ_over, hbot] at hp_mem
    have : (algebraMap ℤ B) (p : ℤ) = 0 := by simpa using hp_mem
    have hp0 : (p : ℤ) = 0 := FaithfulSMul.algebraMap_injective ℤ B (by simpa using this)
    exact hp.out.ne_zero (Int.natCast_eq_zero.mp hp0)
  have : Finite (B ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQ_ne_bot
  have : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (B ⧸ Q))
  let _ : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let _ : MulSemiringAction (L ≃ₐ[ℚ] L) B := IsIntegralClosure.MulSemiringAction ℤ ℚ L B
  have : SMulCommClass (L ≃ₐ[ℚ] L) ℤ B :=
    ⟨fun σ r x => by
      change (galRestrict ℤ ℚ L B σ) (r • x) = r • (galRestrict ℤ ℚ L B σ) x
      exact map_zsmul _ _ _⟩
  have : Algebra.IsInvariant ℤ B (L ≃ₐ[ℚ] L) := Algebra.isInvariant_of_isGalois ℤ ℚ L B
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hunder : Q.under ℤ = P := hQ_over
  have hcardP : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hunder]
    have e : (ℤ ⧸ P) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card p]
  have hmk_frob : ∀ x : B, (Ideal.Quotient.mk Q (σ • x)) = (Ideal.Quotient.mk Q x) ^ p := by
    intro x
    have hx := hσ.mk_apply x
    rw [hcardP] at hx
    exact hx
  have hmk_pow : ∀ (n : ℕ) (x : B),
      Ideal.Quotient.mk Q ((σ ^ n) • x) = (Ideal.Quotient.mk Q x) ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', mul_smul, hmk_frob, ih, ← pow_mul, ← pow_succ]
  have hQ_pow : ∀ y : B ⧸ Q, y ^ (p ^ orderOf σ) = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 := hmk_pow (orderOf σ) x
    rw [pow_orderOf_eq_one, one_smul] at h1
    exact h1.symm
  have hcharQ : CharP (B ⧸ Q) p := by
    refine ⟨fun n => ?_⟩
    have h1 : ((n : B ⧸ Q) = 0) ↔ ((n : ℤ) ∈ Q.under ℤ) := by
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      simp
    rw [h1, hunder, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
  let _ : Algebra (ZMod p) (B ⧸ Q) := (ZMod.castHom (dvd_refl p) (B ⧸ Q)).toAlgebra
  have hfQ_splits : (fQ.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits fQ
  have hmap_int_L : f.map (algebraMap ℤ L) = fQ.map (algebraMap ℚ L) := by
    rw [Polynomial.map_map]
    exact congrArg (fun φ => f.map φ) (RingHom.ext_int _ _)
  have hroots_B : ∀ r ∈ (fQ.map (algebraMap ℚ L)).roots, ∃ b : 𝓞 L, algebraMap (𝓞 L) L b = r := by
    intro r hr
    have hne : fQ.map (algebraMap ℚ L) ≠ 0 :=
      ((hf.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).ne_zero
    have hev : (fQ.map (algebraMap ℚ L)).eval r = 0 := (Polynomial.mem_roots hne).mp hr
    have hint : IsIntegral ℤ r := ⟨f, hf, by rw [Polynomial.eval₂_eq_eval_map, hmap_int_L]; exact hev⟩
    exact IsIntegralClosure.isIntegral_iff.mp hint
  let rootsB : Multiset (𝓞 L) :=
    (fQ.map (algebraMap ℚ L)).roots.pmap (fun r hr => Classical.choose (hroots_B r hr))
      (fun r hr => hr)
  have hrootsB_map : rootsB.map (algebraMap (𝓞 L) L) = (fQ.map (algebraMap ℚ L)).roots := by
    dsimp only [rootsB]
    rw [Multiset.pmap_eq_map_attach, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val (fQ.map (algebraMap ℚ L)).roots]
    exact Multiset.map_congr rfl fun x _ => Classical.choose_spec (hroots_B x.1 x.2)
  have hfB_eq : f.map (algebraMap ℤ (𝓞 L)) = (rootsB.map fun b => X - C b).prod := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L) (FaithfulSMul.algebraMap_injective (𝓞 L) L)
    rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
    have h1 : (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ L := RingHom.ext_int _ _
    rw [h1, hmap_int_L]
    have hmonL : (fQ.map (algebraMap ℚ L)).Monic :=
      (hf.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)
    rw [Polynomial.Splits.eq_prod_roots_of_monic hfQ_splits hmonL, ← hrootsB_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hcomp_hom :
      (Ideal.Quotient.mk Q).comp (algebraMap ℤ B) =
        (algebraMap (ZMod p) (B ⧸ Q)).comp (Int.castRingHom (ZMod p)) := RingHom.ext_int _ _
  have hfQ_mod_splits :
      ((f.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) (B ⧸ Q))).Splits := by
    rw [Polynomial.map_map, ← hcomp_hom, ← Polynomial.map_map, hfB_eq,
      Polynomial.map_multiset_prod, Multiset.map_map]
    apply Polynomial.Splits.multisetProd
    intro q hq
    rw [Multiset.mem_map] at hq
    obtain ⟨b, -, rfl⟩ := hq
    simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact Polynomial.Splits.X_sub_C _
  have hg_splits : (g.map (algebraMap (ZMod p) (B ⧸ Q))).Splits :=
    Polynomial.Splits.of_dvd hfQ_mod_splits
      (((hf.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) (B ⧸ Q))).ne_zero)
      (Polynomial.map_dvd (algebraMap (ZMod p) (B ⧸ Q)) hdvd)
  have hg_deg_pos : 0 < (g.map (algebraMap (ZMod p) (B ⧸ Q))).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) (B ⧸ Q)).injective]
    by_contra h
    have h0 : g.natDegree = 0 := by omega
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0
    have hc : c ≠ 0 := fun hc0 => hg.ne_zero (by rw [hc0, map_zero])
    exact hg.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))
  have hg_roots_card :
      (g.map (algebraMap (ZMod p) (B ⧸ Q))).roots.card =
        (g.map (algebraMap (ZMod p) (B ⧸ Q))).natDegree :=
    hg_splits.natDegree_eq_card_roots.symm
  have hg_roots_ne : (g.map (algebraMap (ZMod p) (B ⧸ Q))).roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hg_roots_card
    omega
  obtain ⟨γ, hγ_mem⟩ := Multiset.exists_mem_of_ne_zero hg_roots_ne
  have hg_map_ne : g.map (algebraMap (ZMod p) (B ⧸ Q)) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hg_deg_pos
    omega
  have hγ : (g.map (algebraMap (ZMod p) (B ⧸ Q))).eval γ = 0 :=
    (Polynomial.mem_roots hg_map_ne).mp hγ_mem
  have hγ' : aeval γ g = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hγ
  exact ⟨σ, natDegree_dvd_of_pow_eq_self hg hγ' hQ_pow⟩

/-- **Dedekind–Frobenius Mod-`p` Galois Group Order Divisibility (1880):**
For every monic `f ∈ ℤ[X]`, prime `p`, and irreducible factor `g ∣ f mod p`,
`g.natDegree ∣ Nat.card (f.map (Int.castRingHom ℚ)).Gal`. -/
theorem natDegree_dvd_card_gal_of_irreducible_dvd_mod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    (hdvd : g ∣ f.map (Int.castRingHom (ZMod p))) :
    g.natDegree ∣ Nat.card (f.map (Int.castRingHom ℚ)).Gal := by
  obtain ⟨σ, hσ⟩ := exists_gal_dvd_orderOf_of_irreducible_dvd_mod hf hg hdvd
  exact dvd_trans hσ (orderOf_dvd_natCard σ)

/-- **Universal Galois Non-Embeddability Criterion:**
If `g ∣ f mod p` is irreducible and `¬ (g.natDegree ∣ Nat.card H)` for a group `H`,
then there is NO injective group homomorphism `(f.map (Int.castRingHom ℚ)).Gal →* H`. -/
theorem not_injective_gal_of_irreducible_dvd_mod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    {g : Polynomial (ZMod p)} (hg : Irreducible g)
    (hdvd : g ∣ f.map (Int.castRingHom (ZMod p)))
    {H : Type*} [Group H] (hH : ¬ (g.natDegree ∣ Nat.card H))
    (φ : (f.map (Int.castRingHom ℚ)).Gal →* H) :
    ¬ Function.Injective φ := by
  intro hinj
  obtain ⟨σ, hσ⟩ := exists_gal_dvd_orderOf_of_irreducible_dvd_mod hf hg hdvd
  have hord : orderOf (φ σ) = orderOf σ := orderOf_injective φ hinj σ
  exact hH (dvd_trans hσ (hord ▸ orderOf_dvd_natCard (φ σ)))

-- ============================================================================
-- Section 3: Universal Rabin Mod-`p` Irreducibility, Witnessed-Chain Certifier & Gauss Lift
-- ============================================================================

/-- **Rabin's Irreducibility Criterion (1980) over `ZMod p`:**
A monic polynomial `f ∈ (ZMod p)[X]` of degree `d ≥ 1` is irreducible if
`f ∣ X ^ (p ^ d) - X` and for every prime divisor `q ∣ d`,
`IsCoprime f (X ^ (p ^ (d / q)) - X)`. -/
theorem irreducible_of_rabin_witness {p : ℕ} [hp : Fact p.Prime]
    {f : Polynomial (ZMod p)} (hf_monic : f.Monic) (hf_deg : 1 ≤ f.natDegree)
    (hfull : f ∣ X ^ (p ^ f.natDegree) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ f.natDegree →
      IsCoprime f (X ^ (p ^ (f.natDegree / q)) - X)) :
    Irreducible f := by
  have hf0 : f ≠ 0 := hf_monic.ne_zero
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg_irred, hg_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_not_unit hf0
  have : Fact (Irreducible g) := ⟨hg_irred⟩
  have hg0 : g ≠ 0 := hg_irred.ne_zero
  let F := AdjoinRoot g
  let α : F := AdjoinRoot.root g
  have hα_g : aeval α g = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root g
  have hα_f : aeval α f = 0 := by
    obtain ⟨h, rfl⟩ := hg_dvd
    simp [map_mul, hα_g]
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hα_frob : α ^ (p ^ f.natDegree) = α := by
    obtain ⟨h, hh⟩ := hfull
    have h0 : aeval α ((X ^ (p ^ f.natDegree) - X) : Polynomial (ZMod p)) = 0 := by
      rw [hh, map_mul, hα_f, zero_mul]
    simp only [map_sub, map_pow, aeval_X] at h0
    exact sub_eq_zero.mp h0
  have hF_pow : ∀ y : F, y ^ (p ^ f.natDegree) = y := by
    intro y
    obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective y
    induction r using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rw [map_add, add_pow_char_pow, ih1, ih2]
    | monomial n a =>
      have hmk : AdjoinRoot.mk g (Polynomial.monomial n a) =
          (algebraMap (ZMod p) F a) * α ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, mul_pow, ← map_pow, ZMod.pow_card_pow, ← pow_mul, mul_comm n, pow_mul, hα_frob]
  have hdeg_dvd : g.natDegree ∣ f.natDegree :=
    natDegree_dvd_of_pow_eq_self hg_irred hα_g hF_pow
  have hdeg_le : g.natDegree ≤ f.natDegree := Nat.le_of_dvd (by omega) hdeg_dvd
  have hdeg_eq : g.natDegree = f.natDegree := by
    by_contra hne
    have hlt : g.natDegree < f.natDegree := lt_of_le_of_ne hdeg_le hne
    have hg_pos : 0 < g.natDegree := by
      by_contra h0
      have h0' : g.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0'
      exact hg_irred.not_isUnit (Polynomial.isUnit_C.mpr
        (isUnit_iff_ne_zero.mpr (fun hc => hg0 (by rw [hc, map_zero]))))
    set k := f.natDegree / g.natDegree
    have hk_gt : 1 < k := by
      have hmul : g.natDegree * k = f.natDegree := Nat.mul_div_cancel' hdeg_dvd
      nlinarith
    obtain ⟨q, hq_prime, hq_dvd_k⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hq_dvd_d : q ∣ f.natDegree := dvd_trans hq_dvd_k (Nat.div_dvd_of_dvd hdeg_dvd)
    have hg_dvd_dq : g.natDegree ∣ f.natDegree / q := by
      obtain ⟨t, ht⟩ := hq_dvd_k
      have hmul : g.natDegree * (q * t) = f.natDegree := by
        rw [← ht]; exact Nat.mul_div_cancel' hdeg_dvd
      refine ⟨t, ?_⟩
      have hq_pos : 0 < q := hq_prime.pos
      have : f.natDegree = q * (g.natDegree * t) := by linarith
      rw [this, Nat.mul_div_cancel_left _ hq_pos]
    let pb := AdjoinRoot.powerBasis hg0
    have : Module.Finite (ZMod p) F := pb.finite
    have : Finite F := Module.finite_of_finite (ZMod p)
    have : Fintype F := Fintype.ofFinite F
    have hF_card : Fintype.card F = p ^ g.natDegree := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p) (V := F),
        Nat.card_eq_fintype_card, ZMod.card p, pb.finrank, AdjoinRoot.powerBasis_dim]
    have hα_base : α ^ (p ^ g.natDegree) = α := by
      rw [← hF_card]; exact FiniteField.pow_card α
    have hα_dq : α ^ (p ^ (f.natDegree / q)) = α := by
      obtain ⟨s, hs⟩ := hg_dvd_dq
      rw [hs]
      clear hs
      induction s with
      | zero => simp
      | succ s ih =>
        rw [mul_add, mul_one, pow_add, pow_mul, ih, hα_base]
    have hα_sub : aeval α ((X ^ (p ^ (f.natDegree / q)) - X) : Polynomial (ZMod p)) = 0 := by
      simp [map_sub, map_pow, hα_dq]
    obtain ⟨u, v, huv⟩ := hcop q hq_prime hq_dvd_d
    have h1 : aeval α (u * f + v * (X ^ (p ^ (f.natDegree / q)) - X)) =
        aeval α (1 : Polynomial (ZMod p)) := congrArg (aeval α) huv
    simp only [map_add, map_mul, hα_f, hα_sub, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  obtain ⟨u, hu⟩ := hg_dvd
  have hu0 : u ≠ 0 := fun h0 => hf0 (by rw [hu, h0, mul_zero])
  have hu_deg : u.natDegree = 0 := by
    have h := Polynomial.natDegree_mul hg0 hu0
    rw [← hu, hdeg_eq] at h
    omega
  obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hu_deg
  have hc0 : c ≠ 0 := fun hc => hu0 (by rw [hc, map_zero])
  have hu_unit : IsUnit (C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  rw [hu]
  refine ⟨fun h => hg_irred.not_isUnit (isUnit_of_mul_isUnit_left h), fun a b hab => ?_⟩
  obtain ⟨uinv, huinv⟩ := hu_unit
  have hab' : g = a * (b * ((uinv⁻¹ : (Polynomial (ZMod p))ˣ) : Polynomial (ZMod p))) := by
    have h1 := congrArg (· * ((uinv⁻¹ : (Polynomial (ZMod p))ˣ) : Polynomial (ZMod p))) hab
    have hinv : C c * ((uinv⁻¹ : (Polynomial (ZMod p))ˣ) : Polynomial (ZMod p)) = 1 := by
      rw [← huinv]; exact Units.mul_inv uinv
    simpa only [mul_assoc, hinv, mul_one] using h1
  rcases hg_irred.isUnit_or_isUnit hab' with ha | hbu
  · exact Or.inl ha
  · exact Or.inr (isUnit_of_mul_isUnit_left hbu)

-- ----------------------------------------------------------------------------
-- Pure-kernel zero-division witnessed multiplication-chain Rabin certifier
-- ----------------------------------------------------------------------------

/-- Convert ascending `List ℕ` into `Polynomial (ZMod p)`. -/
noncomputable def listToZModPoly (p : ℕ) : List ℕ → Polynomial (ZMod p)
  | [] => 0
  | a :: t => C (a : ZMod p) + X * listToZModPoly p t

def allZeroMod (p : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (x % p == 0) && allZeroMod p xs

def eqZModList (p : ℕ) : List ℕ → List ℕ → Bool
  | [], b => allZeroMod p b
  | x :: xs, [] => (x % p == 0) && allZeroMod p xs
  | x :: xs, y :: ys => (x % p == y % p) && eqZModList p xs ys

def addZModList (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (· % p)
  | a, [] => a.map (· % p)
  | x :: xs, y :: ys => ((x + y) % p) :: addZModList p xs ys

def subZModList (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map fun y => (p - y % p) % p
  | a, [] => a.map (· % p)
  | x :: xs, y :: ys => ((x % p + p - y % p) % p) :: subZModList p xs ys

def scaleZModList (p c : ℕ) (l : List ℕ) : List ℕ :=
  l.map fun x => (c * x) % p

def mulZModList (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: xs, b => addZModList p (scaleZModList p a b) (0 :: mulZModList p xs b)

def listGetOpt {α : Type*} : List α → ℕ → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

/-- Execute a witnessed multiplication chain `a * b ≡ q * f + r (mod p)` starting from `env`. -/
def runMulChainZMod (p : ℕ) (f : List ℕ) :
    List (ℕ × ℕ × List ℕ × List ℕ) → List (ℕ × List ℕ) → Option (List (ℕ × List ℕ))
  | [], env => some env
  | (i, j, q, r) :: rest, env =>
    match listGetOpt env i, listGetOpt env j with
    | some (ei, a), some (ej, b) =>
      match eqZModList p (mulZModList p a b) (addZModList p (mulZModList p q f) r) with
      | true => runMulChainZMod p f rest ((ei + ej, r) :: env)
      | false => none
    | _, _ => none

/-- Pure-kernel zero-division Rabin irreducibility checker using a witnessed addition chain
and Bézout certificates `(q, s, t)` for every prime divisor `q ∣ d`. -/
def checkRabinChainZMod (p : ℕ) (f : List ℕ)
    (steps : List (ℕ × ℕ × List ℕ × List ℕ))
    (wits : List (ℕ × List ℕ × List ℕ)) : Bool :=
  let d := f.length - 1
  match runMulChainZMod p f steps [(1, [0, 1])] with
  | none => false
  | some env =>
    env.any (fun (e, r) => (e == p ^ d) && eqZModList p r [0, 1]) &&
    wits.all fun (q, s, t) =>
      env.any fun (e, r) =>
        (e == p ^ (d / q)) &&
          eqZModList p
            (addZModList p (mulZModList p s f) (mulZModList p t (subZModList p r [0, 1])))
            [1]

-- Soundness proofs for the witnessed addition-chain certifier

private lemma listToZModPoly_eq_zero_of_allZeroMod (p : ℕ) (l : List ℕ)
    (h : allZeroMod p l = true) : listToZModPoly p l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [allZeroMod, Bool.and_eq_true, beq_iff_eq] at h
    have hx : (x : ZMod p) = 0 := by
      rw [← ZMod.natCast_mod, h.1, Nat.cast_zero]
    simp [listToZModPoly, hx, ih h.2]

private lemma listToZModPoly_eq_of_eqZModList (p : ℕ) (a b : List ℕ)
    (h : eqZModList p a b = true) : listToZModPoly p a = listToZModPoly p b := by
  induction a generalizing b with
  | nil =>
    exact (listToZModPoly_eq_zero_of_allZeroMod p b h).symm
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [eqZModList, Bool.and_eq_true, beq_iff_eq] at h
      have hx : (x : ZMod p) = 0 := by
        rw [← ZMod.natCast_mod, h.1, Nat.cast_zero]
      simp [listToZModPoly, hx, listToZModPoly_eq_zero_of_allZeroMod p xs h.2]
    | cons y ys =>
      simp only [eqZModList, Bool.and_eq_true, beq_iff_eq] at h
      have hxy : (x : ZMod p) = (y : ZMod p) := by
        rw [← ZMod.natCast_mod x p, ← ZMod.natCast_mod y p, h.1]
      simp only [listToZModPoly, hxy, ih ys h.2]

private lemma listToZModPoly_map_mod (p : ℕ) (l : List ℕ) :
    listToZModPoly p (l.map (· % p)) = listToZModPoly p l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, listToZModPoly, ih]
    congr 1
    rw [ZMod.natCast_mod]

private lemma listToZModPoly_add (p : ℕ) (a b : List ℕ) :
    listToZModPoly p (addZModList p a b) = listToZModPoly p a + listToZModPoly p b := by
  induction a generalizing b with
  | nil => simp [addZModList, listToZModPoly, listToZModPoly_map_mod]
  | cons x xs ih =>
    cases b with
    | nil => simp [addZModList, listToZModPoly, listToZModPoly_map_mod]
    | cons y ys =>
      simp only [addZModList, listToZModPoly, ih, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

private lemma listToZModPoly_sub (p : ℕ) (hp : 0 < p) (a b : List ℕ) :
    listToZModPoly p (subZModList p a b) = listToZModPoly p a - listToZModPoly p b := by
  induction a generalizing b with
  | nil =>
    simp only [subZModList, listToZModPoly, zero_sub]
    induction b with
    | nil => simp [listToZModPoly]
    | cons y ys ihb =>
      simp only [List.map_cons, listToZModPoly, ihb, ZMod.natCast_mod]
      have hy : y % p ≤ p := le_of_lt (Nat.mod_lt y hp)
      have hcast : ((p - y % p : ℕ) : ZMod p) = -((y : ZMod p)) := by
        rw [Nat.cast_sub hy, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      rw [hcast, map_neg]
      ring
  | cons x xs ih =>
    cases b with
    | nil => simp [subZModList, listToZModPoly, listToZModPoly_map_mod]
    | cons y ys =>
      simp only [subZModList, listToZModPoly, ih, ZMod.natCast_mod]
      have hy : y % p ≤ x % p + p := le_trans (le_of_lt (Nat.mod_lt y hp)) (Nat.le_add_left _ _)
      have hcast : ((x % p + p - y % p : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
        rw [Nat.cast_sub hy, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
          ZMod.natCast_mod]
      rw [hcast, map_sub]
      ring

private lemma listToZModPoly_scale (p c : ℕ) (l : List ℕ) :
    listToZModPoly p (scaleZModList p c l) = C (c : ZMod p) * listToZModPoly p l := by
  induction l with
  | nil => simp [scaleZModList, listToZModPoly]
  | cons a t ih =>
    simp only [scaleZModList, List.map_cons, listToZModPoly] at ih ⊢
    rw [ih, ZMod.natCast_mod, Nat.cast_mul, map_mul]
    ring

private lemma listToZModPoly_mul (p : ℕ) (a b : List ℕ) :
    listToZModPoly p (mulZModList p a b) = listToZModPoly p a * listToZModPoly p b := by
  induction a with
  | nil => simp [mulZModList, listToZModPoly]
  | cons x xs ih =>
    simp only [mulZModList, listToZModPoly_add, listToZModPoly_scale, listToZModPoly, ih,
      Nat.cast_zero, map_zero, zero_add]
    ring

private lemma dvd_sub_mul {R : Type*} [CommRing R] {m a a' b b' : R}
    (ha : m ∣ a - a') (hb : m ∣ b - b') : m ∣ a * b - a' * b' := by
  have h : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

private lemma mem_of_listGetOpt {α : Type*} :
    ∀ (l : List α) (n : ℕ) (x : α), listGetOpt l n = some x → x ∈ l
  | [], _, _, h => by simp [listGetOpt] at h
  | y :: _, 0, x, h => by simp [listGetOpt] at h; subst h; exact List.mem_cons_self
  | _ :: ys, n + 1, x, h => List.mem_cons_of_mem _ (mem_of_listGetOpt ys n x h)

private lemma runMulChainZMod_sound (p : ℕ) (fl : List ℕ)
    (steps : List (ℕ × ℕ × List ℕ × List ℕ)) (env env' : List (ℕ × List ℕ))
    (hvalid : ∀ entry ∈ env, listToZModPoly p fl ∣ X ^ entry.1 - listToZModPoly p entry.2)
    (hrun : runMulChainZMod p fl steps env = some env') :
    ∀ entry ∈ env', listToZModPoly p fl ∣ X ^ entry.1 - listToZModPoly p entry.2 := by
  induction steps generalizing env with
  | nil =>
    simp only [runMulChainZMod, Option.some.injEq] at hrun
    subst hrun
    exact hvalid
  | cons step rest ih =>
    rcases step with ⟨i, j, q, r⟩
    simp only [runMulChainZMod] at hrun
    cases hi : listGetOpt env i with
    | none => simp [hi] at hrun
    | some pi =>
      cases hj : listGetOpt env j with
      | none => simp [hi, hj] at hrun
      | some pj =>
        rcases pi with ⟨ei, a⟩
        rcases pj with ⟨ej, b⟩
        simp only [hi, hj] at hrun
        cases heq : eqZModList p (mulZModList p a b) (addZModList p (mulZModList p q fl) r) with
        | false => simp [heq] at hrun
        | true =>
          simp only [heq] at hrun
          refine ih ((ei + ej, r) :: env) ?_ hrun
          intro entry hmem
          rcases List.mem_cons.mp hmem with rfl | htail
          · have ha_mem : (ei, a) ∈ env := mem_of_listGetOpt env i (ei, a) hi
            have hb_mem : (ej, b) ∈ env := mem_of_listGetOpt env j (ej, b) hj
            have ha := hvalid (ei, a) ha_mem
            have hb := hvalid (ej, b) hb_mem
            have hpoly := listToZModPoly_eq_of_eqZModList p _ _ heq
            rw [listToZModPoly_mul, listToZModPoly_add, listToZModPoly_mul] at hpoly
            have hstep : listToZModPoly p fl ∣
                listToZModPoly p a * listToZModPoly p b - listToZModPoly p r :=
              ⟨listToZModPoly p q, by linear_combination hpoly⟩
            have hmul := dvd_sub_mul ha hb
            have hcomb : X ^ (ei + ej) - listToZModPoly p r =
                (X ^ ei * X ^ ej - listToZModPoly p a * listToZModPoly p b) +
                (listToZModPoly p a * listToZModPoly p b - listToZModPoly p r) := by
              rw [pow_add]; ring
            rw [hcomb]
            exact dvd_add hmul hstep
          · exact hvalid entry htail

/-- Soundness theorem for the zero-division witnessed-chain `checkRabinChainZMod` certifier. -/
theorem irreducible_of_checkRabinChainZMod {p : ℕ} [hp : Fact p.Prime]
    {fl : List ℕ} {steps : List (ℕ × ℕ × List ℕ × List ℕ)}
    {wits : List (ℕ × List ℕ × List ℕ)}
    (hf_monic : (listToZModPoly p fl).Monic)
    (hf_deg : (listToZModPoly p fl).natDegree = fl.length - 1)
    (hd_pos : 1 ≤ fl.length - 1)
    (hwits_cover : ∀ q : ℕ, q.Prime → q ∣ fl.length - 1 →
      ∃ s t, (q, s, t) ∈ wits)
    (hcheck : checkRabinChainZMod p fl steps wits = true) :
    Irreducible (listToZModPoly p fl) := by
  simp only [checkRabinChainZMod] at hcheck
  cases hrun : runMulChainZMod p fl steps [(1, [0, 1])] with
  | none => simp [hrun] at hcheck
  | some env =>
    simp only [hrun, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨e0, r0⟩, hr0_mem, he0_eq, hr0_eq⟩, hall⟩ := hcheck
    set f := listToZModPoly p fl
    have hX : listToZModPoly p [0, 1] = (X : Polynomial (ZMod p)) := by simp [listToZModPoly]
    have hvalid_init : ∀ entry ∈ ([(1, [0, 1])] : List (ℕ × List ℕ)),
        f ∣ X ^ entry.1 - listToZModPoly p entry.2 := by
      intro entry hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [hX]
    have hvalid := runMulChainZMod_sound p fl steps _ env hvalid_init hrun
    have hfull : f ∣ X ^ (p ^ f.natDegree) - X := by
      have h := hvalid (e0, r0) hr0_mem
      rw [he0_eq, listToZModPoly_eq_of_eqZModList p r0 [0, 1] hr0_eq, hX] at h
      rw [hf_deg]
      exact h
    refine irreducible_of_rabin_witness hf_monic (by omega) hfull fun q hq_prime hq_dvd => ?_
    rw [hf_deg] at hq_dvd ⊢
    obtain ⟨s, t, hmem⟩ := hwits_cover q hq_prime hq_dvd
    obtain ⟨⟨em, rm⟩, hrm_mem, hem_eq, hbez_eq⟩ := hall (q, s, t) hmem
    have hpoly := listToZModPoly_eq_of_eqZModList p _ _ hbez_eq
    rw [listToZModPoly_add, listToZModPoly_mul, listToZModPoly_mul,
      listToZModPoly_sub p hp.out.pos, hX] at hpoly
    have h1 : listToZModPoly p [1] = (1 : Polynomial (ZMod p)) := by simp [listToZModPoly]
    rw [h1] at hpoly
    obtain ⟨w, hw⟩ := hvalid (em, rm) hrm_mem
    rw [hem_eq] at hw
    refine ⟨listToZModPoly p s - listToZModPoly p t * w, listToZModPoly p t, ?_⟩
    have hrel : X ^ (p ^ ((fl.length - 1) / q)) - X =
        (listToZModPoly p rm - X) + f * w := by
      linear_combination hw
    rw [hrel]
    linear_combination hpoly

/-- **Universal Gauss Lift from `ZMod p` to `ℚ`:**
If `f ∈ ℤ[X]` is monic and its reduction modulo a prime `p` is irreducible in `(ZMod p)[X]`,
then `f.map (Int.castRingHom ℚ)` is irreducible in `ℚ[X]`. -/
theorem irreducible_map_rat_of_irreducible_map_zmod
    {f : Polynomial ℤ} (hf : f.Monic) {p : ℕ} [Fact p.Prime]
    (hirred : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
    ← Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ) hf]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hirred.not_isUnit (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
  · intro a b hab
    have hmon_ab : (a * b).Monic := hab ▸ hf
    have ha_lc : IsUnit a.leadingCoeff := by
      have hmul : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, hmon_ab.leadingCoeff]
      exact IsUnit.of_mul_eq_one b.leadingCoeff hmul
    have hb_lc : IsUnit b.leadingCoeff := by
      have hmul : b.leadingCoeff * a.leadingCoeff = 1 := by
        rw [mul_comm, ← Polynomial.leadingCoeff_mul, hmon_ab.leadingCoeff]
      exact IsUnit.of_mul_eq_one a.leadingCoeff hmul
    have hmap : f.map (Int.castRingHom (ZMod p)) =
        a.map (Int.castRingHom (ZMod p)) * b.map (Int.castRingHom (ZMod p)) := by
      rw [hab, Polynomial.map_mul]
    have ha_deg : (a.map (Int.castRingHom (ZMod p))).natDegree = a.natDegree :=
      Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ ha_lc
    have hb_deg : (b.map (Int.castRingHom (ZMod p))).natDegree = b.natDegree :=
      Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ hb_lc
    rcases hirred.isUnit_or_isUnit hmap with hau | hbu
    · left
      have ha0 : a.natDegree = 0 := by
        rw [← ha_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hau
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp ha0
      rw [Polynomial.leadingCoeff_C] at ha_lc
      exact Polynomial.isUnit_C.mpr ha_lc
    · right
      have hb0 : b.natDegree = 0 := by
        rw [← hb_deg]; exact Polynomial.natDegree_eq_zero_of_isUnit hbu
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hb0
      rw [Polynomial.leadingCoeff_C] at hb_lc
      exact Polynomial.isUnit_C.mpr hb_lc

-- ============================================================================
-- Section 4: Paper #15 (`PC-VIII`) Galois Obstruction & Irreducibility Certificates
-- ============================================================================

private lemma monic_of_natDegree_and_coeff {R : Type*} [Semiring R] {f : Polynomial R} {d : ℕ}
    (hd : f.natDegree = d) (hc : f.coeff d = 1) : f.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]

private lemma prime_dvd_five {q : ℕ} (hq : q.Prime) (hd : q ∣ 5) : q = 5 := by
  have hle : q ≤ 5 := Nat.le_of_dvd (by decide) hd
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first | rfl | exact absurd hd (by decide)

private lemma prime_dvd_seven {q : ℕ} (hq : q.Prime) (hd : q ∣ 7) : q = 7 := by
  have hle : q ≤ 7 := Nat.le_of_dvd (by decide) hd
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first | rfl | exact absurd hd (by decide)

private lemma prime_dvd_eight {q : ℕ} (hq : q.Prime) (hd : q ∣ 8) : q = 2 := by
  have hle : q ≤ 8 := Nat.le_of_dvd (by decide) hd
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first | rfl | exact absurd hd (by decide) | exact absurd hq (by decide)

private lemma listToZModPoly_eq_map_int_deg7 (p : ℕ)
    (a0 a1 a2 a3 a4 a5 a6 : ℤ) (b0 b1 b2 b3 b4 b5 b6 : ℕ)
    (h0 : (a0 : ZMod p) = b0) (h1 : (a1 : ZMod p) = b1) (h2 : (a2 : ZMod p) = b2)
    (h3 : (a3 : ZMod p) = b3) (h4 : (a4 : ZMod p) = b4) (h5 : (a5 : ZMod p) = b5)
    (h6 : (a6 : ZMod p) = b6) :
    listToZModPoly p [b0, b1, b2, b3, b4, b5, b6, 1] =
      (X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
        C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).map (Int.castRingHom (ZMod p)) := by
  simp only [listToZModPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, h0, h1, h2, h3, h4, h5, h6,
    Nat.cast_one, map_one]
  ring

private lemma listToZModPoly_eq_map_int_deg8 (p : ℕ)
    (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ)
    (h0 : (a0 : ZMod p) = b0) (h1 : (a1 : ZMod p) = b1) (h2 : (a2 : ZMod p) = b2)
    (h3 : (a3 : ZMod p) = b3) (h4 : (a4 : ZMod p) = b4) (h5 : (a5 : ZMod p) = b5)
    (h6 : (a6 : ZMod p) = b6) (h7 : (a7 : ZMod p) = b7) :
    listToZModPoly p [b0, b1, b2, b3, b4, b5, b6, b7, 1] =
      (X ^ 8 + C a7 * X ^ 7 + C a6 * X ^ 6 + C a5 * X ^ 5 + C a4 * X ^ 4 +
        C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).map (Int.castRingHom (ZMod p)) := by
  simp only [listToZModPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, h0, h1, h2, h3, h4, h5, h6, h7,
    Nat.cast_one, map_one]
  ring

def q5Mod13Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 1]),
  (0, 0, [2, 0, 10, 1], [12, 10, 10, 12, 9]),
  (0, 1, [11, 0, 11, 9], [1, 3, 12, 10, 9]),
  (0, 4, [9], [2, 7, 12, 9, 9]),
  (0, 0, [3, 6, 10, 3], [9, 1, 8, 4, 8]),
  (0, 0, [10, 4, 2, 12], [11, 1, 5, 6, 4]),
  (0, 0, [2, 10, 0, 3], [3, 1, 7, 9, 5]),
  (0, 1, [10, 0, 6, 7], [2, 12, 9, 7, 11]),
  (0, 4, [6, 11, 8, 8], [1, 4, 1, 11, 2]),
  (0, 0, [9, 6, 6, 4], [3, 11, 2, 9, 12]),
  (0, 0, [6, 1, 5, 1], [6, 11, 5, 11, 10]),
  (0, 0, [10, 3, 11, 9], [5, 5, 12, 4, 9]),
  (0, 1, [10, 0, 12, 12], [12, 5, 0, 5, 6]),
  (0, 4, [10, 2, 1, 12], [7, 11, 6, 1, 1]),
  (0, 0, [10, 7, 12, 1], [5, 12, 10, 12, 9]),
  (0, 0, [10, 1, 12, 3], [7, 7, 6, 11, 11]),
  (0, 0, [3, 8, 9, 4], [2, 5, 9, 2, 6]),
  (0, 1, [12, 10, 7, 1], [8, 0, 6, 7, 8]),
  (0, 4, [8, 3, 4, 8], [0, 3, 7, 5, 1]),
  (0, 0, [0, 9, 7, 1], [0, 2, 5, 1, 10]),
  (0, 0, [12, 2, 6, 9], [7, 7, 10, 11]),
  (0, 0, [0, 4], [10, 5, 1, 12, 10]),
  (0, 1, [12, 6, 6], [12, 6, 12, 10, 5]),
  (0, 4, [0, 5, 7, 5], [0, 1])
]

def f29737Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 1]),
  (0, 0, [0, 1], [0, 1, 1, 0, 1, 0, 1]),
  (0, 0, [0, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1]),
  (0, 0, [0, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 1]),
  (0, 0, [0, 1, 0, 1], [0, 1, 1, 1, 1]),
  (0, 0, [0, 1], [0, 1])
]

def pohst7Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 1]),
  (0, 0, [1, 1], [1, 1, 0, 0, 0, 0, 1]),
  (0, 0, [1, 1, 1, 1, 1, 1], [0, 1, 0, 1, 1, 1, 1]),
  (0, 0, [1, 1, 0, 0, 1, 1], [1, 1, 1, 0, 1, 1]),
  (0, 0, [0, 0, 1, 1], [1, 0, 0, 1, 1]),
  (0, 0, [1, 1], [0, 1])
]

def q17Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 1, [], [0, 0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 0, 0, 1]),
  (0, 1, [2, 1], [1, 1, 0, 2, 2, 0, 2, 2]),
  (0, 0, [2, 0, 0, 2, 1, 1, 1], [2, 1]),
  (0, 1, [2], [0, 2, 0, 2, 0, 2, 0, 1]),
  (0, 0, [1, 1, 0, 2, 0, 2, 1], [2, 0, 0, 1]),
  (0, 1, [1, 2, 1], [2, 0, 2, 0, 1]),
  (0, 0, [1], [0, 1, 0, 2, 2, 0, 2, 2]),
  (0, 1, [0, 0, 0, 2], [0, 2, 0, 1, 0, 1]),
  (0, 0, [1, 2, 1], [2, 2, 0, 2, 0, 2, 0, 1]),
  (0, 1, [2, 0, 2, 2, 1], [1, 0, 1]),
  (0, 0, [], [1, 0, 2, 0, 1]),
  (0, 1, [], [1, 0, 0, 0, 0, 0, 1]),
  (0, 0, [2, 0, 2, 2, 1], [2, 2, 0, 1, 0, 1]),
  (0, 1, [2, 0, 2, 1], [0, 1])
]

def track2Hit09Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 1, [], [0, 0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 0, 0, 1]),
  (0, 1, [1, 1], [1, 0, 1, 2, 2, 2, 0, 1]),
  (0, 0, [1, 1, 1, 0, 2, 1, 1], [2, 0, 1, 2, 2, 0, 2, 1]),
  (0, 1, [1, 0, 2, 1, 2, 0, 1], [0, 2, 1, 2, 2, 2, 1]),
  (0, 0, [2, 1, 1, 2, 1], [2, 2, 2, 1, 2, 2, 2, 1]),
  (0, 1, [1, 2, 1, 1, 2, 1], [1, 2, 1, 2, 2, 1, 2, 2]),
  (0, 0, [0, 1, 0, 2, 2, 0, 1], [1, 2, 2, 0, 1, 0, 0, 1]),
  (0, 1, [0, 1, 2, 0, 2, 1, 2], [1, 2, 2, 2, 0, 0, 0, 2]),
  (0, 0, [0, 0, 2, 1, 1, 1, 1], [1, 1, 1, 2, 1, 1, 1, 1]),
  (0, 1, [2, 2, 0, 2, 0, 1, 2], [0, 0, 1, 2, 2, 0, 1]),
  (0, 0, [2, 0, 2, 1, 1], [2, 1, 0, 2, 0, 2, 2]),
  (0, 1, [1, 0, 2, 1, 2], [1, 2, 0, 1, 1, 1, 2, 1]),
  (0, 0, [1, 0, 2, 2, 2, 2, 1], [2, 0, 2, 2, 0, 1, 1, 2]),
  (0, 1, [1, 1, 0, 2, 0, 1, 2], [0, 1])
]

def track2Hit10Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 1, [], [0, 0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 0, 0, 1]),
  (0, 1, [1, 1], [2, 1, 1, 0, 0, 1, 1]),
  (0, 0, [0, 2, 0, 0, 1], [1, 2, 0, 0, 2, 1]),
  (0, 1, [0, 2, 1, 1], [2, 0, 0, 1, 1, 0, 1, 2]),
  (0, 0, [2, 0, 1, 0, 2, 2, 1], [2, 1, 0, 2, 2, 1, 0, 1]),
  (0, 1, [0, 1, 0, 1, 0, 0, 2], [1, 1, 2, 1, 1, 1, 2, 1]),
  (0, 0, [1, 2, 1, 1, 1, 2, 1], [0, 2, 1, 0, 0, 2, 1, 1]),
  (0, 1, [2, 1, 0, 0, 2, 1, 1], [1, 2, 0, 0, 1, 2, 2]),
  (0, 0, [0, 1, 1, 0, 1], [1, 0, 2, 1, 1, 1, 0, 1]),
  (0, 1, [2, 0, 0, 2, 1, 2], [2, 0, 0, 2, 2, 1, 0, 2]),
  (0, 0, [2, 0, 1, 1, 1, 1, 1], [2, 1, 0, 2, 0, 0, 2]),
  (0, 1, [2, 2, 2, 2, 1, 1], [2, 1, 0, 1, 1, 1, 0, 1]),
  (0, 0, [2, 2, 1, 2, 2, 1, 1], [2, 0, 2, 1, 1, 1, 2]),
  (0, 1, [1, 0, 0, 1, 0, 2], [0, 1])
]

def track1Hit1Steps : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (0, 0, [], [0, 0, 1]),
  (0, 1, [], [0, 0, 0, 1]),
  (0, 0, [], [0, 0, 0, 0, 0, 0, 1]),
  (0, 1, [1, 1], [2, 0, 2, 2, 0, 1, 1]),
  (0, 0, [1, 0, 0, 0, 1], [0, 1, 0, 0, 2, 0, 2]),
  (0, 1, [1, 1, 1, 1, 2], [2, 2, 1, 1, 0, 2, 0, 2]),
  (0, 0, [2, 0, 1, 0, 2, 1, 1], [2, 1, 0, 2, 2, 1, 2, 2]),
  (0, 1, [0, 1, 1, 0, 1, 2, 1], [1, 2, 1, 0, 1, 2, 0, 2]),
  (0, 0, [1, 0, 1, 1, 2, 1, 1], [0, 2, 0, 2, 2, 1, 2, 2]),
  (0, 1, [1, 0, 0, 2, 1, 2, 1], [2, 0, 2, 0, 0, 0, 1]),
  (0, 0, [0, 1, 0, 1, 1], [1, 2, 0, 0, 2, 1, 2, 2]),
  (0, 1, [0, 0, 2, 0, 1, 2], [2, 1, 0, 0, 2, 0, 1]),
  (0, 0, [0, 2, 1, 1, 1], [1, 2, 2, 2, 2, 2, 0, 2]),
  (0, 1, [1, 0, 1, 0, 2, 2], [1, 0, 0, 2, 0, 1, 0, 2]),
  (0, 0, [0, 2, 2, 2, 1, 1, 1], [1, 1, 0, 0, 2, 1, 0, 1]),
  (0, 1, [1, 1, 2, 0, 0, 2, 2], [0, 1])
]

/-- The degree-5 factor `q5_mod13 = X^5 + 3 X^4 + 9 X^3 + 12 X^2 + 8 X + 7` of
`f_29737 mod 13` is irreducible in `(ZMod 13)[X]`. -/
theorem q5_mod13_irreducible :
    Irreducible
      ((X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7) :
        Polynomial (ZMod 13)) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have heq : listToZModPoly 13 [7, 8, 12, 9, 3, 1] =
      (X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7 :
        Polynomial (ZMod 13)) := by
    simp only [listToZModPoly, Nat.cast_ofNat, Nat.cast_one, map_one]
    ring
  rw [← heq]
  have hdeg : (listToZModPoly 13 [7, 8, 12, 9, 3, 1]).natDegree = 5 := by
    rw [heq]; compute_degree!
  have hmon : (listToZModPoly 13 [7, 8, 12, 9, 3, 1]).Monic :=
    monic_of_natDegree_and_coeff hdeg (by rw [heq]; compute_degree!)
  refine irreducible_of_checkRabinChainZMod (p := 13) (fl := [7, 8, 12, 9, 3, 1])
    (steps := q5Mod13Steps) (wits := [(5, [9, 6, 8, 10], [8, 10, 11, 7, 9])])
    hmon hdeg (by decide) ?_ (by decide)
  intro q hq hd
  have hq5 := prime_dvd_five hq hd
  subst hq5
  exact ⟨[9, 6, 8, 10], [8, 10, 11, 7, 9], by simp⟩

/-- `f_29737` is irreducible over `ℚ` (certified via Rabin irreducibility mod `2` + Gauss lift). -/
theorem f29737_irreducible_rat :
    Irreducible (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hf_std : MorpheusMathlib.Paper15HermiteCerts.f29737Poly =
      X ^ 7 + C (-2) * X ^ 6 + C (-15) * X ^ 5 + C 18 * X ^ 4 +
        C 49 * X ^ 3 + C 2 * X ^ 2 + C (-29) * X + C (-11) := by
    unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly
    simp only [map_neg, map_ofNat]
    ring
  have hf_deg : MorpheusMathlib.Paper15HermiteCerts.f29737Poly.natDegree = 7 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly; compute_degree!
  have hf_mon : MorpheusMathlib.Paper15HermiteCerts.f29737Poly.Monic :=
    monic_of_natDegree_and_coeff hf_deg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly; compute_degree!)
  refine irreducible_map_rat_of_irreducible_map_zmod hf_mon (p := 2) ?_
  have heq : listToZModPoly 2 [1, 1, 0, 1, 0, 1, 0, 1] =
      MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom (ZMod 2)) := by
    rw [hf_std]
    exact listToZModPoly_eq_map_int_deg7 2 (-11) (-29) 2 49 18 (-15) (-2) 1 1 0 1 0 1 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← heq]
  have hmon2 : (listToZModPoly 2 [1, 1, 0, 1, 0, 1, 0, 1]).Monic := by
    rw [heq]; exact hf_mon.map _
  have hdeg2 : (listToZModPoly 2 [1, 1, 0, 1, 0, 1, 0, 1]).natDegree = 7 := by
    rw [heq, Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (by simp [hf_mon.leadingCoeff]),
      hf_deg]
  refine irreducible_of_checkRabinChainZMod (p := 2) (fl := [1, 1, 0, 1, 0, 1, 0, 1])
    (steps := f29737Steps) (wits := [(7, [1], [1, 1, 0, 0, 1, 1])])
    hmon2 hdeg2 (by decide) ?_ (by decide)
  intro q hq hd
  have hq7 := prime_dvd_seven hq hd
  subst hq7
  exact ⟨[1], [1, 1, 0, 0, 1, 1], by simp⟩

/-- `f_29737` factors mod `13` with the irreducible quintic `q5_mod13` as a divisor. -/
theorem f29737_mod13_dvd_q5 :
    ((X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7) :
      Polynomial (ZMod 13)) ∣
      MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom (ZMod 13)) := by
  refine ⟨(X - C 1) * (X - C 4), ?_⟩
  unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom]
  have h1 : ((X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7) *
      ((X - C 1) * (X - C 4)) : Polynomial (ZMod 13)) =
      X ^ 7 - C 2 * X ^ 6 - C 15 * X ^ 5 + C 18 * X ^ 4 + C 49 * X ^ 3 +
        C 2 * X ^ 2 - C 29 * X - C 11 := by
    have c1 : (C (1 : ZMod 13)) = 1 := map_one _
    have c2 : (C (2 : ZMod 13)) = 2 := map_ofNat _ 2
    have c3 : (C (3 : ZMod 13)) = 3 := map_ofNat _ 3
    have c4 : (C (4 : ZMod 13)) = 4 := map_ofNat _ 4
    have c7 : (C (7 : ZMod 13)) = 7 := map_ofNat _ 7
    have c8 : (C (8 : ZMod 13)) = 8 := map_ofNat _ 8
    have c9 : (C (9 : ZMod 13)) = 9 := map_ofNat _ 9
    have c11 : (C (11 : ZMod 13)) = 11 := map_ofNat _ 11
    have c12 : (C (12 : ZMod 13)) = 12 := map_ofNat _ 12
    have c15 : (C (15 : ZMod 13)) = 15 := map_ofNat _ 15
    have c18 : (C (18 : ZMod 13)) = 18 := map_ofNat _ 18
    have c29 : (C (29 : ZMod 13)) = 29 := map_ofNat _ 29
    have c49 : (C (49 : ZMod 13)) = 49 := map_ofNat _ 49
    rw [c1, c2, c3, c4, c7, c8, c9, c11, c12, c15, c18, c29, c49]
    have h13 : (13 : Polynomial (ZMod 13)) = 0 := by
      rw [← map_ofNat C 13]; simp [show (13 : ZMod 13) = 0 from rfl]
    linear_combination
      (X ^ 5 - 3 * X ^ 4 - 5 * X ^ 3 + X ^ 2 + 2 * X + 3) * h13
  simpa only [Int.cast_ofNat] using h1.symm

private lemma f29737Poly_monic : MorpheusMathlib.Paper15HermiteCerts.f29737Poly.Monic :=
  monic_of_natDegree_and_coeff (d := 7)
    (by unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly; compute_degree!)
    (by unfold MorpheusMathlib.Paper15HermiteCerts.f29737Poly; compute_degree!)

/-- `f_29737`'s Galois group contains an element `σ` with `5 ∣ orderOf σ`. -/
theorem f29737_exists_gal_five_dvd_orderOf :
    ∃ σ : (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ)).Gal,
      5 ∣ orderOf σ := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hdeg : ((X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7 :
      Polynomial (ZMod 13))).natDegree = 5 := by compute_degree!
  rw [← hdeg]
  exact exists_gal_dvd_orderOf_of_irreducible_dvd_mod f29737Poly_monic q5_mod13_irreducible
    f29737_mod13_dvd_q5

/-- `5 ∣ Nat.card (f29737Poly.map (Int.castRingHom ℚ)).Gal`. -/
theorem f29737_five_dvd_card_gal :
    5 ∣ Nat.card (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ)).Gal := by
  obtain ⟨σ, hσ⟩ := f29737_exists_gal_five_dvd_orderOf
  exact dvd_trans hσ (orderOf_dvd_natCard σ)

/-- **Paper #15 (`PC-VIII`, Theorem 4.1) Exact Galois Obstruction:**
There is NO injective group homomorphism from `Gal(f_29737 / ℚ)` into `GL_3(𝔽_2)`. -/
theorem f29737_gal_not_injective_GL3_ZMod2
    (φ : (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ)).Gal →*
      GL (Fin 3) (ZMod 2)) :
    ¬ Function.Injective φ := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hdeg : ((X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7 :
      Polynomial (ZMod 13))).natDegree = 5 := by compute_degree!
  exact not_injective_gal_of_irreducible_dvd_mod f29737Poly_monic q5_mod13_irreducible
    f29737_mod13_dvd_q5
    (by rw [hdeg]; exact MorpheusMathlib.GroupOrders.not_five_dvd_card_GL3_ZMod2) φ

/-- **Paper #15 (`PC-VIII`, Theorem 4.1) Exact `AGL_3(2)` Galois Obstruction:**
There is NO injective group homomorphism from `Gal(f_29737 / ℚ)` into `AGL_3(2)`. -/
theorem f29737_gal_not_injective_AGL3_2
    (φ : (MorpheusMathlib.Paper15HermiteCerts.f29737Poly.map (Int.castRingHom ℚ)).Gal →*
      ((Fin 3 → ZMod 2) ≃ᵃ[ZMod 2] (Fin 3 → ZMod 2))) :
    ¬ Function.Injective φ := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hdeg : ((X ^ 5 + C 3 * X ^ 4 + C 9 * X ^ 3 + C 12 * X ^ 2 + C 8 * X + C 7 :
      Polynomial (ZMod 13))).natDegree = 5 := by compute_degree!
  exact not_injective_gal_of_irreducible_dvd_mod f29737Poly_monic q5_mod13_irreducible
    f29737_mod13_dvd_q5
    (by rw [hdeg]; exact MorpheusMathlib.GroupOrders.not_five_dvd_card_AGL3_2) φ

/-- `Pohst7` is irreducible over `ℚ` (via Rabin mod `2` + Gauss lift). -/
theorem pohst7_irreducible_rat :
    Irreducible (MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hf_std : MorpheusMathlib.Paper15HermiteCerts.pohst7Poly =
      X ^ 7 + C (-1) * X ^ 6 + C (-6) * X ^ 5 + C 4 * X ^ 4 +
        C 10 * X ^ 3 + C (-4) * X ^ 2 + C (-4) * X + C 1 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.pohst7Poly
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hf_deg : MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.natDegree = 7 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.pohst7Poly; compute_degree!
  have hf_mon : MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.Monic :=
    monic_of_natDegree_and_coeff hf_deg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.pohst7Poly; compute_degree!)
  refine irreducible_map_rat_of_irreducible_map_zmod hf_mon (p := 2) ?_
  have heq : listToZModPoly 2 [1, 0, 0, 0, 0, 0, 1, 1] =
      MorpheusMathlib.Paper15HermiteCerts.pohst7Poly.map (Int.castRingHom (ZMod 2)) := by
    rw [hf_std]
    exact listToZModPoly_eq_map_int_deg7 2 1 (-4) (-4) 10 4 (-6) (-1) 1 0 0 0 0 0 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← heq]
  have hmon2 : (listToZModPoly 2 [1, 0, 0, 0, 0, 0, 1, 1]).Monic := by
    rw [heq]; exact hf_mon.map _
  have hdeg2 : (listToZModPoly 2 [1, 0, 0, 0, 0, 0, 1, 1]).natDegree = 7 := by
    rw [heq, Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (by simp [hf_mon.leadingCoeff]),
      hf_deg]
  refine irreducible_of_checkRabinChainZMod (p := 2) (fl := [1, 0, 0, 0, 0, 0, 1, 1])
    (steps := pohst7Steps) (wits := [(7, [1], [0, 0, 0, 0, 0, 1])])
    hmon2 hdeg2 (by decide) ?_ (by decide)
  intro q hq hd
  have hq7 := prime_dvd_seven hq hd
  subst hq7
  exact ⟨[1], [0, 0, 0, 0, 0, 1], by simp⟩

/-- `ℚ(ζ_17)^+` minimal polynomial `q17Poly` is irreducible over `ℚ` (via Rabin mod `3` + Gauss lift). -/
theorem q17_irreducible_rat :
    Irreducible (MorpheusMathlib.Paper15HermiteCerts.q17Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf_std : MorpheusMathlib.Paper15HermiteCerts.q17Poly =
      X ^ 8 + C 1 * X ^ 7 + C (-7) * X ^ 6 + C (-6) * X ^ 5 + C 15 * X ^ 4 +
        C 10 * X ^ 3 + C (-10) * X ^ 2 + C (-4) * X + C 1 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.q17Poly
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hf_deg : MorpheusMathlib.Paper15HermiteCerts.q17Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.q17Poly; compute_degree!
  have hf_mon : MorpheusMathlib.Paper15HermiteCerts.q17Poly.Monic :=
    monic_of_natDegree_and_coeff hf_deg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.q17Poly; compute_degree!)
  refine irreducible_map_rat_of_irreducible_map_zmod hf_mon (p := 3) ?_
  have heq : listToZModPoly 3 [1, 2, 2, 1, 0, 0, 2, 1, 1] =
      MorpheusMathlib.Paper15HermiteCerts.q17Poly.map (Int.castRingHom (ZMod 3)) := by
    rw [hf_std]
    exact listToZModPoly_eq_map_int_deg8 3 1 (-4) (-10) 10 15 (-6) (-7) 1 1 2 2 1 0 0 2 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← heq]
  have hmon3 : (listToZModPoly 3 [1, 2, 2, 1, 0, 0, 2, 1, 1]).Monic := by
    rw [heq]; exact hf_mon.map _
  have hdeg3 : (listToZModPoly 3 [1, 2, 2, 1, 0, 0, 2, 1, 1]).natDegree = 8 := by
    rw [heq, Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (by simp [hf_mon.leadingCoeff]),
      hf_deg]
  refine irreducible_of_checkRabinChainZMod (p := 3) (fl := [1, 2, 2, 1, 0, 0, 2, 1, 1])
    (steps := q17Steps) (wits := [(2, [1, 1, 2], [0, 0, 0, 1, 1, 0, 1])])
    hmon3 hdeg3 (by decide) ?_ (by decide)
  intro q hq hd
  have hq2 := prime_dvd_eight hq hd
  subst hq2
  exact ⟨[1, 1, 2], [0, 0, 0, 1, 1, 0, 1], by simp⟩

/-- Track-2 global minimum octic `track2Hit09Poly` is irreducible over `ℚ` (via Rabin mod `3`). -/
theorem track2Hit09_irreducible_rat :
    Irreducible (MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf_std : MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly =
      X ^ 8 + C (-1) * X ^ 7 + C (-12) * X ^ 6 + C 12 * X ^ 5 + C 37 * X ^ 4 +
        C (-27) * X ^ 3 + C (-38) * X ^ 2 + C 16 * X + C 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hf_deg : MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly; compute_degree!
  have hf_mon : MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.Monic :=
    monic_of_natDegree_and_coeff hf_deg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly; compute_degree!)
  refine irreducible_map_rat_of_irreducible_map_zmod hf_mon (p := 3) ?_
  have heq : listToZModPoly 3 [2, 1, 1, 0, 1, 0, 0, 2, 1] =
      MorpheusMathlib.Paper15HermiteCerts.track2Hit09Poly.map (Int.castRingHom (ZMod 3)) := by
    rw [hf_std]
    exact listToZModPoly_eq_map_int_deg8 3 8 16 (-38) (-27) 37 12 (-12) (-1) 2 1 1 0 1 0 0 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← heq]
  have hmon3 : (listToZModPoly 3 [2, 1, 1, 0, 1, 0, 0, 2, 1]).Monic := by
    rw [heq]; exact hf_mon.map _
  have hdeg3 : (listToZModPoly 3 [2, 1, 1, 0, 1, 0, 0, 2, 1]).natDegree = 8 := by
    rw [heq, Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (by simp [hf_mon.leadingCoeff]),
      hf_deg]
  refine irreducible_of_checkRabinChainZMod (p := 3) (fl := [2, 1, 1, 0, 1, 0, 0, 2, 1])
    (steps := track2Hit09Steps) (wits := [(2, [2, 1, 2, 1, 0, 1, 1], [0, 2, 0, 2, 1, 1, 2, 1])])
    hmon3 hdeg3 (by decide) ?_ (by decide)
  intro q hq hd
  have hq2 := prime_dvd_eight hq hd
  subst hq2
  exact ⟨[2, 1, 2, 1, 0, 1, 1], [0, 2, 0, 2, 1, 1, 2, 1], by simp⟩

/-- Track-2 octic `track2Hit10Poly` is irreducible over `ℚ` (via Rabin mod `3`). -/
theorem track2Hit10_irreducible_rat :
    Irreducible (MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf_std : MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly =
      X ^ 8 + C (-1) * X ^ 7 + C (-11) * X ^ 6 + C 4 * X ^ 5 + C 34 * X ^ 4 +
        C 2 * X ^ 3 + C (-23) * X ^ 2 + C (-5) * X + C 1 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hf_deg : MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly; compute_degree!
  have hf_mon : MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.Monic :=
    monic_of_natDegree_and_coeff hf_deg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly; compute_degree!)
  refine irreducible_map_rat_of_irreducible_map_zmod hf_mon (p := 3) ?_
  have heq : listToZModPoly 3 [1, 1, 1, 2, 1, 1, 1, 2, 1] =
      MorpheusMathlib.Paper15HermiteCerts.track2Hit10Poly.map (Int.castRingHom (ZMod 3)) := by
    rw [hf_std]
    exact listToZModPoly_eq_map_int_deg8 3 1 (-5) (-23) 2 34 4 (-11) (-1) 1 1 1 2 1 1 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← heq]
  have hmon3 : (listToZModPoly 3 [1, 1, 1, 2, 1, 1, 1, 2, 1]).Monic := by
    rw [heq]; exact hf_mon.map _
  have hdeg3 : (listToZModPoly 3 [1, 1, 1, 2, 1, 1, 1, 2, 1]).natDegree = 8 := by
    rw [heq, Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (by simp [hf_mon.leadingCoeff]),
      hf_deg]
  refine irreducible_of_checkRabinChainZMod (p := 3) (fl := [1, 1, 1, 2, 1, 1, 1, 2, 1])
    (steps := track2Hit10Steps) (wits := [(2, [2, 1, 0, 2, 2, 0, 1], [2, 0, 2, 0, 1, 1, 0, 2])])
    hmon3 hdeg3 (by decide) ?_ (by decide)
  intro q hq hd
  have hq2 := prime_dvd_eight hq hd
  subst hq2
  exact ⟨[2, 1, 0, 2, 2, 0, 1], [2, 0, 2, 0, 1, 1, 0, 2], by simp⟩

/-- Track-1 octic `track1Hit1Poly` is irreducible over `ℚ` (via Rabin mod `3`). -/
theorem track1Hit1_irreducible_rat :
    Irreducible (MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hf_std : MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly =
      X ^ 8 + C (-1) * X ^ 7 + C (-11) * X ^ 6 + C 4 * X ^ 5 + C 28 * X ^ 4 +
        C (-7) * X ^ 3 + C (-13) * X ^ 2 + C 2 * X + C 1 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hf_deg : MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly.natDegree = 8 := by
    unfold MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly; compute_degree!
  have hf_mon : MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly.Monic :=
    monic_of_natDegree_and_coeff hf_deg
      (by unfold MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly; compute_degree!)
  refine irreducible_map_rat_of_irreducible_map_zmod hf_mon (p := 3) ?_
  have heq : listToZModPoly 3 [1, 2, 2, 2, 1, 1, 1, 2, 1] =
      MorpheusMathlib.Paper15HermiteCerts.track1Hit1Poly.map (Int.castRingHom (ZMod 3)) := by
    rw [hf_std]
    exact listToZModPoly_eq_map_int_deg8 3 1 2 (-13) (-7) 28 4 (-11) (-1) 1 2 2 2 1 1 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← heq]
  have hmon3 : (listToZModPoly 3 [1, 2, 2, 2, 1, 1, 1, 2, 1]).Monic := by
    rw [heq]; exact hf_mon.map _
  have hdeg3 : (listToZModPoly 3 [1, 2, 2, 2, 1, 1, 1, 2, 1]).natDegree = 8 := by
    rw [heq, Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ (by simp [hf_mon.leadingCoeff]),
      hf_deg]
  refine irreducible_of_checkRabinChainZMod (p := 3) (fl := [1, 2, 2, 2, 1, 1, 1, 2, 1])
    (steps := track1Hit1Steps) (wits := [(2, [1, 0, 0, 1, 1, 2], [0, 1, 0, 2, 0, 2, 2])])
    hmon3 hdeg3 (by decide) ?_ (by decide)
  intro q hq hd
  have hq2 := prime_dvd_eight hq hd
  subst hq2
  exact ⟨[1, 0, 0, 1, 1, 2], [0, 1, 0, 2, 0, 2, 2], by simp⟩

-- ============================================================================
-- Section 5: Universal Even-Polynomial Imprimitivity (`SQ115` Quartic Subfield)
-- ============================================================================

/-- **Universal Even-Polynomial Imprimitivity Theorem (`Tier F1`):**
For any polynomial `q ∈ ℚ[X]` of degree `d ≥ 2` such that `f = q(X^2)` is irreducible over `ℚ`,
the number field `K = AdjoinRoot f` is **imprimitive**: the subfield `E = ℚ(α^2)` satisfies
`[E : ℚ] = d`, `[K : E] = 2`, and `⊥ < E < ⊤` in `IntermediateField ℚ K`. -/
theorem even_poly_proper_subfield (q : Polynomial ℚ) (hq_deg : 2 ≤ q.natDegree)
    [hf_irred : Fact (Irreducible (q.comp (X ^ 2)))] :
    let K := AdjoinRoot (q.comp (X ^ 2))
    let E : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ {(AdjoinRoot.root (q.comp (X ^ 2))) ^ 2}
    Module.finrank ℚ E = q.natDegree ∧
    Module.finrank E K = 2 ∧
    (⊥ : IntermediateField ℚ K) < E ∧
    E < ⊤ := by
  set f : Polynomial ℚ := q.comp (X ^ 2)
  let K := AdjoinRoot f
  let α : K := AdjoinRoot.root f
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {α ^ 2}
  have hf0 : f ≠ 0 := hf_irred.out.ne_zero
  have hq0 : q ≠ 0 := fun h0 => hf0 (by simp [f, h0])
  have hf_deg : f.natDegree = 2 * q.natDegree := by
    simp only [f, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    ring
  let pb := AdjoinRoot.powerBasis hf0
  have hK_dim : Module.finrank ℚ K = 2 * q.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg]
  have : FiniteDimensional ℚ K := pb.finite
  have hα2_int : IsIntegral ℚ (α ^ 2) := IsIntegral.of_finite ℚ (α ^ 2)
  have hq_eval : aeval (α ^ 2) q = 0 := by
    have hcomp : aeval α f = aeval (α ^ 2) q := by simp [f, Polynomial.aeval_comp]
    rw [← hcomp, Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root f
  have hq_irred : Irreducible q := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      have hf_fac : f = a.comp (X ^ 2) * b.comp (X ^ 2) := by
        simp [f, hab, Polynomial.mul_comp]
      rcases hf_irred.out.isUnit_or_isUnit hf_fac with hau | hbu
      · left
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hau
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg0
        have ha0 : a.natDegree = 0 := by omega
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp ha0
        have hc0 : c ≠ 0 := fun hc => hq0 (by rw [hab, hc, map_zero, zero_mul])
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
      · right
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hbu
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg0
        have hb0 : b.natDegree = 0 := by omega
        obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hb0
        have hc0 : c ≠ 0 := fun hc => hq0 (by rw [hab, hc, map_zero, mul_zero])
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  have hmin_deg : (minpoly ℚ (α ^ 2)).natDegree = q.natDegree := by
    have hdvd : minpoly ℚ (α ^ 2) ∣ q := minpoly.dvd ℚ (α ^ 2) hq_eval
    have hmin_irred : Irreducible (minpoly ℚ (α ^ 2)) := minpoly.irreducible hα2_int
    obtain ⟨u, hu⟩ := hdvd
    rcases hq_irred.isUnit_or_isUnit hu with hminu | huu
    · exact absurd hminu hmin_irred.not_isUnit
    · have hu0 : u ≠ 0 := huu.ne_zero
      have hu_deg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit huu
      rw [hu, Polynomial.natDegree_mul hmin_irred.ne_zero hu0, hu_deg, add_zero]
  have hE_dim : Module.finrank ℚ E = q.natDegree := by
    rw [IntermediateField.adjoin.finrank hα2_int, hmin_deg]
  have hKE_dim : Module.finrank E K = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ E K
    rw [hE_dim, hK_dim] at hmul
    have hq_pos : 0 < q.natDegree := by omega
    nlinarith
  have hbot_lt : (⊥ : IntermediateField ℚ K) < E := by
    refine lt_of_le_of_ne bot_le ?_
    intro heq
    have h1 : Module.finrank ℚ (⊥ : IntermediateField ℚ K) = 1 := IntermediateField.finrank_bot
    rw [heq, hE_dim] at h1
    omega
  have hlt_top : E < ⊤ := by
    refine lt_of_le_of_ne le_top ?_
    intro heq
    have htop : Module.finrank ℚ (⊤ : IntermediateField ℚ K) = Module.finrank ℚ K :=
      LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← heq, hE_dim, hK_dim] at htop
    omega
  exact ⟨hE_dim, hKE_dim, hbot_lt, hlt_top⟩

/-- **Paper #15 (`PC-VIII`, Theorem 5.1 `SQ115`) Even-Octic Proper Quartic Subfield Theorem:**
Every irreducible even octic `f = q(X^2) ∈ ℚ[X]` (`deg q = 4`) generates an imprimitive
octic number field `K` containing a proper quartic subfield `E = ℚ(α^2)` (`[E : ℚ] = 4`,
`[K : E] = 2`, `⊥ < E < ⊤`). -/
theorem even_octic_proper_quartic_subfield (q : Polynomial ℚ) (hq_deg : q.natDegree = 4)
    [Fact (Irreducible (q.comp (X ^ 2)))] :
    let K := AdjoinRoot (q.comp (X ^ 2))
    let E : IntermediateField ℚ K :=
      IntermediateField.adjoin ℚ {(AdjoinRoot.root (q.comp (X ^ 2))) ^ 2}
    Module.finrank ℚ E = 4 ∧
    Module.finrank E K = 2 ∧
    (⊥ : IntermediateField ℚ K) < E ∧
    E < ⊤ := by
  simpa [hq_deg] using even_poly_proper_subfield q (by omega)

end MorpheusMathlib.DedekindGalois

end
