-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-!
# Uniform Random `d`-Regular Graph Ensemble & Exact McKay Switching Involution (`M-R1`)

First-principles Mathlib4 `v4.36.0` foundation (`MorpheusSGI21.API.RegularEnsemble`) for
Paper `#21` Open Problem 3 (`OF-1` Milestone `M-R1`):

1. **Exact Finite Uniform Ensemble `(𝒢_{n,d}, ℙ_{n,d})`:**
   - `RegularGraph n d`: subtype of `SimpleGraph (Fin n)` with `(G.neighborSet v).ncard = d` for all `v`.
   - Discrete `MeasurableSpace` (`⊤`) and exact uniform probability measure `uniformRegularMeasure n d`
     with `IsProbabilityMeasure`, exact finite-sum `lintegral`, and unconditional `AEMeasurable`
     for every observable (discharging `hE_meas` in `LoopHierarchy` without extra hypotheses).
2. **Exact 2-Edge McKay Switching Involution (`mckaySwitch`):**
   - `SwitchQuad n` (`u₁, v₁, u₂, v₂`) with involutive partner `q.partner = (u₁, u₂, v₁, v₂)`.
   - `SwitchAdmissible G q` and total regular-graph switching operator `mckaySwitch`.
   - Proofs of degree preservation (`mckaySwitch_regular`), admissibility preservation,
     exact involution `mckaySwitch (mckaySwitch G q) q.partner = G`, exact fixed-quadruple
     exchange identity `∑_G I_q(G) φ(G) = ∑_G I_{q.partner}(G) φ(mckaySwitch G q.partner)`,
     and exact total switching invariance over `uniformRegularMeasure`.
3. **Exact Simple-Graph Switching-Boundary Defect Bound (`O(d/n)`):**
   - For EVERY `G ∈ 𝒢_{n,d}` and EVERY directed edge `(u₁, v₁)` of `G`, the number of forbidden
     ordered edges `(u₂, v₂)` satisfies `0 ≤ switchDefect G u₁ v₁ ≤ 2 d^2 + 4 d`, giving the
     exact finite-`n` defect fraction `switchDefect G u₁ v₁ / (n * d) ≤ (2 d + 4) / n`.
4. **Scaled Hermitian Adjacency & Rank-`≤ 4` Switching Perturbation:**
   - `adjMatrixComplex G`, `scaledAdj d G = (√(d-1))⁻¹ • A(G)` (both `IsHermitian`), and exact
     8-entry switching difference `adjMatrixComplex (mckaySwitch G q).1 - adjMatrixComplex G.1 = switchPerturbation q`.
5. **Non-Vacuous Concrete Witnesses:**
   - `k4Regular : RegularGraph 4 3`, `k33Regular : RegularGraph 6 3`, and explicit McKay 2-edge
     switching transforming `K_{3,3}` into the triangular prism `K_3 □ K_2` (`2 ≤ |𝒢_{6,3}|`).
-/

namespace MorpheusSGI21.API

@[expose] public section

open Matrix MeasureTheory
open scoped ENNReal

section EnsembleDef

/-- Exact finite ensemble `𝒢_{n,d}` of `d`-regular simple graphs on `Fin n`, defined via
    `Set.ncard` to avoid `DecidableRel` instance diamonds. -/
public abbrev RegularGraph (n d : ℕ) : Type :=
  { G : SimpleGraph (Fin n) // ∀ v : Fin n, (G.neighborSet v).ncard = d }

public noncomputable instance instFintypeRegularGraph (n d : ℕ) : Fintype (RegularGraph n d) := by
  classical
  infer_instance

public noncomputable instance instDecidableEqRegularGraph (n d : ℕ) :
    DecidableEq (RegularGraph n d) := by
  classical
  infer_instance

public instance instMeasurableSpaceRegularGraph (n d : ℕ) :
    MeasurableSpace (RegularGraph n d) :=
  ⊤

public instance instDiscreteMeasurableSpaceRegularGraph (n d : ℕ) :
    DiscreteMeasurableSpace (RegularGraph n d) :=
  ⟨fun _ => trivial⟩

/-- Uniform probability measure `ℙ_{n,d}` on the finite `d`-regular ensemble `𝒢_{n,d}`. -/
public noncomputable def uniformRegularMeasure (n d : ℕ) : Measure (RegularGraph n d) :=
  ((Fintype.card (RegularGraph n d) : ℝ≥0∞))⁻¹ • Measure.count

/-- Exact measure of any subset `S ⊆ 𝒢_{n,d}` under `ℙ_{n,d}`. -/
public lemma uniformRegularMeasure_apply (n d : ℕ) (S : Set (RegularGraph n d)) :
    uniformRegularMeasure n d S =
      ((Fintype.card (RegularGraph n d) : ℝ≥0∞))⁻¹ * Measure.count S := rfl

/-- `ℙ_{n,d}` is a bona fide `MeasureTheory.IsProbabilityMeasure` whenever `𝒢_{n,d}` is nonempty. -/
public noncomputable instance instIsProbabilityMeasureUniformRegular (n d : ℕ)
    [Nonempty (RegularGraph n d)] :
    IsProbabilityMeasure (uniformRegularMeasure n d) := by
  constructor
  rw [uniformRegularMeasure_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  have hpos : 0 < Fintype.card (RegularGraph n d) := Fintype.card_pos
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Exact finite-sum Lebesgue integral over `uniformRegularMeasure n d`. -/
public theorem lintegral_uniformRegularMeasure (n d : ℕ) (f : RegularGraph n d → ℝ≥0∞) :
    ∫⁻ G, f G ∂(uniformRegularMeasure n d) =
      ((Fintype.card (RegularGraph n d) : ℝ≥0∞))⁻¹ * ∑ G : RegularGraph n d, f G := by
  rw [uniformRegularMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

/-- Every observable on the finite discrete ensemble `𝒢_{n,d}` is automatically `AEMeasurable`
    (discharging `hE_meas` in `LoopHierarchy` unconditionally). -/
public lemma aemeasurable_uniformRegularMeasure {α : Type*} [MeasurableSpace α]
    (n d : ℕ) (f : RegularGraph n d → α) :
    AEMeasurable f (uniformRegularMeasure n d) :=
  (measurable_of_countable f).aemeasurable

/-- Exact finite-sum complex expectation `𝔼_{n,d}[f]` on `𝒢_{n,d}`. -/
public noncomputable def uniformRegularExpect {n d : ℕ} (f : RegularGraph n d → ℂ) : ℂ :=
  ((Fintype.card (RegularGraph n d) : ℂ))⁻¹ * ∑ G : RegularGraph n d, f G

/-- Exact finite-sum real expectation `𝔼_{n,d}[f]` on `𝒢_{n,d}`. -/
public noncomputable def uniformRegularExpectReal {n d : ℕ} (f : RegularGraph n d → ℝ) : ℝ :=
  ((Fintype.card (RegularGraph n d) : ℝ))⁻¹ * ∑ G : RegularGraph n d, f G

/-- Exact bridge between `lintegral` of `ENNReal.ofReal (f G)` and `uniformRegularExpectReal f`
    for nonnegative observables on `𝒢_{n,d}`. -/
public theorem lintegral_ofReal_eq_uniformRegularExpectReal (n d : ℕ)
    (f : RegularGraph n d → ℝ) (hf : ∀ G, 0 ≤ f G) :
    ∫⁻ G, ENNReal.ofReal (f G) ∂(uniformRegularMeasure n d) =
      ENNReal.ofReal (uniformRegularExpectReal f) := by
  rw [lintegral_uniformRegularMeasure, uniformRegularExpectReal]
  have hsum : ∑ G : RegularGraph n d, ENNReal.ofReal (f G) =
      ENNReal.ofReal (∑ G : RegularGraph n d, f G) :=
    (ENNReal.ofReal_sum_of_nonneg (fun G _ => hf G)).symm
  rw [hsum]
  by_cases hcard : Fintype.card (RegularGraph n d) = 0
  · have : IsEmpty (RegularGraph n d) := Fintype.card_eq_zero_iff.mp hcard
    simp
  · have hpos : (0 : ℝ) < (Fintype.card (RegularGraph n d) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hinv : ((Fintype.card (RegularGraph n d) : ℝ≥0∞))⁻¹ =
        ENNReal.ofReal ((Fintype.card (RegularGraph n d) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
    rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]

end EnsembleDef

section McKaySwitching

/-- Ordered quadruple `q = (u₁, v₁, u₂, v₂)` of vertices specifying a McKay 2-edge switching
    replacing `{u₁, v₁}, {u₂, v₂}` by `{u₁, u₂}, {v₁, v₂}`. -/
public structure SwitchQuad (n : ℕ) where
  u₁ : Fin n
  v₁ : Fin n
  u₂ : Fin n
  v₂ : Fin n
deriving DecidableEq

/-- Partner quadruple `q.partner = (u₁, u₂, v₁, v₂)` reversing the McKay 2-edge switching. -/
public def SwitchQuad.partner {n : ℕ} (q : SwitchQuad n) : SwitchQuad n :=
  ⟨q.u₁, q.u₂, q.v₁, q.v₂⟩

@[simp]
public lemma SwitchQuad.partner_partner {n : ℕ} (q : SwitchQuad n) :
    q.partner.partner = q := rfl

public instance instFintypeSwitchQuad (n : ℕ) : Fintype (SwitchQuad n) :=
  Fintype.ofEquiv (Fin n × Fin n × Fin n × Fin n)
    { toFun := fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩
      invFun := fun q => (q.u₁, q.v₁, q.u₂, q.v₂)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- Undirected unordered pair predicate `{x, y} = {a, b}`. -/
public def isPair {α : Type*} (a b x y : α) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

public lemma isPair_symm {α : Type*} {a b x y : α} (h : isPair a b x y) : isPair a b y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

/-- Exact simple-graph McKay 2-edge switching admissibility condition on `(G, q)`:
    all four vertices are pairwise distinct, `{u₁, v₁}` and `{u₂, v₂}` are present in `G`,
    and neither cross-edge `{u₁, u₂}` nor `{v₁, v₂}` is present in `G`. -/
public def SwitchAdmissible {n : ℕ} (G : SimpleGraph (Fin n)) (q : SwitchQuad n) : Prop :=
  q.u₁ ≠ q.v₁ ∧ q.u₁ ≠ q.u₂ ∧ q.u₁ ≠ q.v₂ ∧ q.v₁ ≠ q.u₂ ∧ q.v₁ ≠ q.v₂ ∧ q.u₂ ≠ q.v₂
    ∧ G.Adj q.u₁ q.v₁ ∧ G.Adj q.u₂ q.v₂ ∧ ¬ G.Adj q.u₁ q.u₂ ∧ ¬ G.Adj q.v₁ q.v₂

/-- Total McKay 2-edge switched `SimpleGraph (Fin n)` replacing `{u₁, v₁}, {u₂, v₂}` by
    `{u₁, u₂}, {v₁, v₂}` (guarded by `x ≠ y` so looplessness holds unconditionally). -/
public def mckaySwitchGraph {n : ℕ} (G : SimpleGraph (Fin n)) (q : SwitchQuad n) :
    SimpleGraph (Fin n) where
  Adj x y :=
    (G.Adj x y ∧ ¬ isPair q.u₁ q.v₁ x y ∧ ¬ isPair q.u₂ q.v₂ x y)
      ∨ ((isPair q.u₁ q.u₂ x y ∨ isPair q.v₁ q.v₂ x y) ∧ x ≠ y)
  symm := ⟨by
    intro x y h
    rcases h with ⟨hadj, h1, h2⟩ | ⟨hp, hne⟩
    · exact Or.inl ⟨hadj.symm, fun h => h1 (isPair_symm h), fun h => h2 (isPair_symm h)⟩
    · refine Or.inr ⟨?_, hne.symm⟩
      rcases hp with hp | hp
      · exact Or.inl (isPair_symm hp)
      · exact Or.inr (isPair_symm hp)⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨hadj, _, _⟩ | ⟨_, hne⟩
    · exact G.ne_of_adj hadj rfl
    · exact hne rfl⟩

public lemma mckaySwitchGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (q : SwitchQuad n)
    (x y : Fin n) :
    (mckaySwitchGraph G q).Adj x y ↔
      (G.Adj x y ∧ ¬ isPair q.u₁ q.v₁ x y ∧ ¬ isPair q.u₂ q.v₂ x y)
        ∨ ((isPair q.u₁ q.u₂ x y ∨ isPair q.v₁ q.v₂ x y) ∧ x ≠ y) := Iff.rfl

private lemma ncard_insert_erase {α : Type*} [Finite α] (S : Set α) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S \ {a})).ncard = S.ncard := by
  have hb' : b ∉ S \ {a} := fun h => hb h.1
  have hfin : (S \ {a}).Finite := Set.toFinite _
  have hfinS : S.Finite := Set.toFinite _
  rw [Set.ncard_insert_of_notMem hb' hfin, Set.ncard_sdiff_singleton_of_mem ha]
  have hpos : 1 ≤ S.ncard := Nat.succ_le_of_lt ((Set.ncard_pos hfinS).mpr ⟨a, ha⟩)
  omega

/-- Admissibility is preserved under McKay 2-edge switching with partner `q.partner`. -/
public theorem mckaySwitchGraph_admissible {n : ℕ} {G : SimpleGraph (Fin n)} {q : SwitchQuad n}
    (hq : SwitchAdmissible G q) :
    SwitchAdmissible (mckaySwitchGraph G q) q.partner := by
  rcases hq with ⟨h12, h13, h14, h23, h24, h34, e12, e34, ne13, ne24⟩
  refine ⟨h13, h12, h14, h23.symm, h34, h24, ?_, ?_, ?_, ?_⟩
  · exact Or.inr ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), h13⟩
  · exact Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), h24⟩
  · intro h
    rw [mckaySwitchGraph_adj] at h
    rcases h with ⟨_, hnot, _⟩ | ⟨((⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)), _⟩
    · exact hnot (Or.inl ⟨rfl, rfl⟩)
    · exact h23 h2
    · exact h13 h1
    · exact h12 h1
    · exact h14 h1
  · intro h
    rw [mckaySwitchGraph_adj] at h
    rcases h with ⟨_, _, hnot⟩ | ⟨((⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)), _⟩
    · exact hnot (Or.inl ⟨rfl, rfl⟩)
    · exact h13 h1.symm
    · exact h14 h2.symm
    · exact h23 h1.symm
    · exact h34 h1

/-- Exact involution property on `SimpleGraph (Fin n)` for admissible McKay 2-edge switchings. -/
public theorem mckaySwitchGraph_involutive {n : ℕ} {G : SimpleGraph (Fin n)} {q : SwitchQuad n}
    (hq : SwitchAdmissible G q) :
    mckaySwitchGraph (mckaySwitchGraph G q) q.partner = G := by
  rcases hq with ⟨h12, h13, h14, h23, h24, h34, e12, e34, ne13, ne24⟩
  ext x y
  simp only [mckaySwitchGraph_adj, SwitchQuad.partner, isPair]
  constructor
  · rintro (⟨⟨hadj, _, _⟩ | ⟨hp, _⟩, hnot1, hnot2⟩ | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
    · exact hadj
    · rcases hp with hp | hp
      · exact False.elim (hnot1 hp)
      · exact False.elim (hnot2 hp)
    · exact e12
    · exact e12.symm
    · exact e34
    · exact e34.symm
  · intro hadj
    by_cases hxy1 : (x = q.u₁ ∧ y = q.v₁) ∨ (x = q.v₁ ∧ y = q.u₁)
    · exact Or.inr ⟨Or.inl hxy1, G.ne_of_adj hadj⟩
    · by_cases hxy2 : (x = q.u₂ ∧ y = q.v₂) ∨ (x = q.v₂ ∧ y = q.u₂)
      · exact Or.inr ⟨Or.inr hxy2, G.ne_of_adj hadj⟩
      · refine Or.inl ⟨Or.inl ⟨hadj, hxy1, hxy2⟩, ?_, ?_⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ne13 hadj
          · exact ne13 hadj.symm
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ne24 hadj
          · exact ne24 hadj.symm

/-- Exact vertex-degree preservation under admissible McKay 2-edge switching. -/
public theorem mckaySwitchGraph_regular {n d : ℕ} {G : SimpleGraph (Fin n)} {q : SwitchQuad n}
    (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = d) (hq : SwitchAdmissible G q) :
    ∀ v : Fin n, ((mckaySwitchGraph G q).neighborSet v).ncard = d := by
  rcases hq with ⟨h12, h13, h14, h23, h24, h34, e12, e34, ne13, ne24⟩
  intro v
  by_cases hv1 : v = q.u₁
  · subst hv1
    have hset : (mckaySwitchGraph G q).neighborSet q.u₁ =
        insert q.u₂ (G.neighborSet q.u₁ \ {q.v₁}) := by
      ext w
      rw [SimpleGraph.mem_neighborSet, mckaySwitchGraph_adj, Set.mem_insert_iff,
        Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hadj, hnot1, _⟩ | ⟨((⟨_, rfl⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩)), _⟩)
        · exact Or.inr ⟨hadj, fun hw => hnot1 (Or.inl ⟨rfl, hw⟩)⟩
        · exact Or.inl rfl
        · exact False.elim (h13 h')
        · exact False.elim (h12 h')
        · exact False.elim (h14 h')
      · rintro (rfl | ⟨hadj, hne⟩)
        · exact Or.inr ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), h13⟩
        · refine Or.inl ⟨hadj, ?_, ?_⟩
          · rintro (⟨_, hw⟩ | ⟨h', _⟩)
            · exact hne hw
            · exact h12 h'
          · rintro (⟨h', _⟩ | ⟨h', _⟩)
            · exact h13 h'
            · exact h14 h'
    rw [hset, ncard_insert_erase (G.neighborSet q.u₁) e12 ne13, hreg q.u₁]
  · by_cases hv2 : v = q.v₁
    · subst hv2
      have hset : (mckaySwitchGraph G q).neighborSet q.v₁ =
          insert q.v₂ (G.neighborSet q.v₁ \ {q.u₁}) := by
        ext w
        rw [SimpleGraph.mem_neighborSet, mckaySwitchGraph_adj, Set.mem_insert_iff,
          Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hadj, hnot1, _⟩ | ⟨((⟨h', _⟩ | ⟨h', _⟩) | (⟨_, rfl⟩ | ⟨h', _⟩)), _⟩)
          · exact Or.inr ⟨hadj, fun hw => hnot1 (Or.inr ⟨rfl, hw⟩)⟩
          · exact False.elim (h12 h'.symm)
          · exact False.elim (h23 h')
          · exact Or.inl rfl
          · exact False.elim (h24 h')
        · rintro (rfl | ⟨hadj, hne⟩)
          · exact Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), h24⟩
          · refine Or.inl ⟨hadj, ?_, ?_⟩
            · rintro (⟨h', _⟩ | ⟨_, hw⟩)
              · exact h12 h'.symm
              · exact hne hw
            · rintro (⟨h', _⟩ | ⟨h', _⟩)
              · exact h23 h'
              · exact h24 h'
      rw [hset, ncard_insert_erase (G.neighborSet q.v₁) e12.symm ne24, hreg q.v₁]
    · by_cases hv3 : v = q.u₂
      · subst hv3
        have hset : (mckaySwitchGraph G q).neighborSet q.u₂ =
            insert q.u₁ (G.neighborSet q.u₂ \ {q.v₂}) := by
          ext w
          rw [SimpleGraph.mem_neighborSet, mckaySwitchGraph_adj, Set.mem_insert_iff,
            Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
          constructor
          · rintro (⟨hadj, _, hnot2⟩ | ⟨((⟨h', _⟩ | ⟨_, rfl⟩) | (⟨h', _⟩ | ⟨h', _⟩)), _⟩)
            · exact Or.inr ⟨hadj, fun hw => hnot2 (Or.inl ⟨rfl, hw⟩)⟩
            · exact False.elim (h13 h'.symm)
            · exact Or.inl rfl
            · exact False.elim (h23 h'.symm)
            · exact False.elim (h34 h')
          · rintro (rfl | ⟨hadj, hne⟩)
            · exact Or.inr ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), h13.symm⟩
            · refine Or.inl ⟨hadj, ?_, ?_⟩
              · rintro (⟨h', _⟩ | ⟨h', _⟩)
                · exact h13 h'.symm
                · exact h23 h'.symm
              · rintro (⟨_, hw⟩ | ⟨h', _⟩)
                · exact hne hw
                · exact h34 h'
        rw [hset, ncard_insert_erase (G.neighborSet q.u₂) e34 (fun h => ne13 h.symm), hreg q.u₂]
      · by_cases hv4 : v = q.v₂
        · subst hv4
          have hset : (mckaySwitchGraph G q).neighborSet q.v₂ =
              insert q.v₁ (G.neighborSet q.v₂ \ {q.u₂}) := by
            ext w
            rw [SimpleGraph.mem_neighborSet, mckaySwitchGraph_adj, Set.mem_insert_iff,
              Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
            constructor
            · rintro (⟨hadj, _, hnot2⟩ | ⟨((⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨_, rfl⟩)), _⟩)
              · exact Or.inr ⟨hadj, fun hw => hnot2 (Or.inr ⟨rfl, hw⟩)⟩
              · exact False.elim (h14 h'.symm)
              · exact False.elim (h34 h'.symm)
              · exact False.elim (h24 h'.symm)
              · exact Or.inl rfl
            · rintro (rfl | ⟨hadj, hne⟩)
              · exact Or.inr ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), h24.symm⟩
              · refine Or.inl ⟨hadj, ?_, ?_⟩
                · rintro (⟨h', _⟩ | ⟨h', _⟩)
                  · exact h14 h'.symm
                  · exact h24 h'.symm
                · rintro (⟨h', _⟩ | ⟨_, hw⟩)
                  · exact h34 h'.symm
                  · exact hne hw
          rw [hset, ncard_insert_erase (G.neighborSet q.v₂) e34.symm (fun h => ne24 h.symm),
            hreg q.v₂]
        · have hset : (mckaySwitchGraph G q).neighborSet v = G.neighborSet v := by
            ext w
            rw [SimpleGraph.mem_neighborSet, mckaySwitchGraph_adj, SimpleGraph.mem_neighborSet]
            constructor
            · rintro (⟨hadj, _, _⟩ | ⟨((⟨h', _⟩ | ⟨h', _⟩) | (⟨h', _⟩ | ⟨h', _⟩)), _⟩)
              · exact hadj
              · exact False.elim (hv1 h')
              · exact False.elim (hv3 h')
              · exact False.elim (hv2 h')
              · exact False.elim (hv4 h')
            · intro hadj
              refine Or.inl ⟨hadj, ?_, ?_⟩
              · rintro (⟨h', _⟩ | ⟨h', _⟩)
                · exact hv1 h'
                · exact hv2 h'
              · rintro (⟨h', _⟩ | ⟨h', _⟩)
                · exact hv3 h'
                · exact hv4 h'
          rw [hset, hreg v]

/-- Total McKay 2-edge switching operator on `RegularGraph n d`: performs the exact 2-edge switch
    when `SwitchAdmissible G.1 q` holds and acts as the identity otherwise. -/
public noncomputable def mckaySwitch {n d : ℕ} (G : RegularGraph n d) (q : SwitchQuad n) :
    RegularGraph n d :=
  open Classical in
  if hq : SwitchAdmissible G.1 q then
    ⟨mckaySwitchGraph G.1 q, mckaySwitchGraph_regular G.2 hq⟩
  else
    G

public lemma mckaySwitch_val_of_admissible {n d : ℕ} {G : RegularGraph n d} {q : SwitchQuad n}
    (hq : SwitchAdmissible G.1 q) :
    (mckaySwitch G q).1 = mckaySwitchGraph G.1 q := by
  classical
  simp [mckaySwitch, hq]

public theorem mckaySwitch_admissible {n d : ℕ} {G : RegularGraph n d} {q : SwitchQuad n}
    (hq : SwitchAdmissible G.1 q) :
    SwitchAdmissible (mckaySwitch G q).1 q.partner := by
  rw [mckaySwitch_val_of_admissible hq]
  exact mckaySwitchGraph_admissible hq

public theorem mckaySwitch_involutive {n d : ℕ} {G : RegularGraph n d} {q : SwitchQuad n}
    (hq : SwitchAdmissible G.1 q) :
    mckaySwitch (mckaySwitch G q) q.partner = G := by
  apply Subtype.ext
  rw [mckaySwitch_val_of_admissible (mckaySwitch_admissible hq),
    mckaySwitch_val_of_admissible hq]
  exact mckaySwitchGraph_involutive hq

/-- Indicator `I_q(G) ∈ {0, 1} ⊂ ℂ` of McKay switching admissibility for quadruple `q`. -/
public noncomputable def switchInd {n d : ℕ} (q : SwitchQuad n) (G : RegularGraph n d) : ℂ :=
  open Classical in
  if SwitchAdmissible G.1 q then 1 else 0

/-- **Exact Fixed-Quadruple McKay Switching Exchange Identity (Sum Form):**
    For EVERY `n, d`, EVERY fixed quadruple `q : SwitchQuad n`, and EVERY observable
    `φ : RegularGraph n d → ℂ`,
    `∑_G I_q(G) φ(G) = ∑_G I_{q.partner}(G) φ(mckaySwitch G q.partner)`. -/
public theorem mckaySwitch_fixed_quad_sum_eq {n d : ℕ} (q : SwitchQuad n)
    (φ : RegularGraph n d → ℂ) :
    ∑ G : RegularGraph n d, switchInd q G * φ G =
      ∑ G : RegularGraph n d, switchInd q.partner G * φ (mckaySwitch G q.partner) := by
  classical
  have hlhs : ∑ G : RegularGraph n d, switchInd q G * φ G =
      ∑ G ∈ Finset.univ.filter (fun G : RegularGraph n d => SwitchAdmissible G.1 q), φ G := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp only [switchInd]
    split_ifs <;> simp
  have hrhs : ∑ G : RegularGraph n d, switchInd q.partner G * φ (mckaySwitch G q.partner) =
      ∑ G ∈ Finset.univ.filter (fun G : RegularGraph n d => SwitchAdmissible G.1 q.partner),
        φ (mckaySwitch G q.partner) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => ?_
    simp only [switchInd]
    split_ifs <;> simp
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun G => mckaySwitch G q) (fun G => mckaySwitch G q.partner)
    ?_ ?_ ?_ ?_ ?_
  · intro G hG
    rw [Finset.mem_filter] at hG ⊢
    exact ⟨Finset.mem_univ _, mckaySwitch_admissible hG.2⟩
  · intro G hG
    rw [Finset.mem_filter] at hG ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [SwitchQuad.partner_partner] using mckaySwitch_admissible hG.2
  · intro G hG
    rw [Finset.mem_filter] at hG
    exact mckaySwitch_involutive hG.2
  · intro G hG
    rw [Finset.mem_filter] at hG
    simpa [SwitchQuad.partner_partner] using mckaySwitch_involutive hG.2
  · intro G hG
    rw [Finset.mem_filter] at hG
    rw [mckaySwitch_involutive hG.2]

/-- **Exact Fixed-Quadruple McKay Switching Exchange Identity (Uniform Expectation Form):**
    `𝔼_{n,d}[I_q(G) φ(G)] = 𝔼_{n,d}[I_{q.partner}(G) φ(mckaySwitch G q.partner)]`. -/
public theorem mckaySwitch_fixed_quad_expect_eq {n d : ℕ} (q : SwitchQuad n)
    (φ : RegularGraph n d → ℂ) :
    uniformRegularExpect (fun G => switchInd q G * φ G) =
      uniformRegularExpect (fun G => switchInd q.partner G * φ (mckaySwitch G q.partner)) := by
  rw [uniformRegularExpect, uniformRegularExpect, mckaySwitch_fixed_quad_sum_eq]

/-- **Total McKay Switching Invariance on `𝒢_{n,d}`:**
    For ANY bivariate functional `F : RegularGraph n d → SwitchQuad n → ℂ`,
    `𝔼_{n,d}[∑_q I_q(G) F(G, q)] = 𝔼_{n,d}[∑_q I_q(G) F(mckaySwitch G q, q.partner)]`. -/
public theorem mckaySwitch_total_invariance {n d : ℕ}
    (F : RegularGraph n d → SwitchQuad n → ℂ) :
    uniformRegularExpect (fun G => ∑ q : SwitchQuad n, switchInd q G * F G q) =
      uniformRegularExpect (fun G => ∑ q : SwitchQuad n,
        switchInd q G * F (mckaySwitch G q) q.partner) := by
  simp only [uniformRegularExpect]
  congr 1
  calc
    ∑ G : RegularGraph n d, ∑ q : SwitchQuad n, switchInd q G * F G q
        = ∑ q : SwitchQuad n, ∑ G : RegularGraph n d, switchInd q G * F G q :=
          Finset.sum_comm
    _ = ∑ q : SwitchQuad n, ∑ G : RegularGraph n d,
          switchInd q.partner G * F (mckaySwitch G q.partner) q := by
          refine Finset.sum_congr rfl fun q _ => mckaySwitch_fixed_quad_sum_eq q (fun G => F G q)
    _ = ∑ q : SwitchQuad n, ∑ G : RegularGraph n d,
          switchInd q G * F (mckaySwitch G q) q.partner := by
          refine Finset.sum_nbij' SwitchQuad.partner SwitchQuad.partner
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
            (fun q _ => q.partner_partner) (fun q _ => q.partner_partner) ?_
          intro q _
          simp only [SwitchQuad.partner_partner]
    _ = ∑ G : RegularGraph n d, ∑ q : SwitchQuad n,
          switchInd q G * F (mckaySwitch G q) q.partner :=
          Finset.sum_comm

end McKaySwitching

section SwitchingDefect

/-- Number of ordered directed edges `(u₂, v₂)` in `G` forming a switch-admissible quadruple
    `(u₁, v₁, u₂, v₂)` with a fixed directed edge `(u₁, v₁)`. -/
public noncomputable def admSwitchCount {n d : ℕ} (G : RegularGraph n d) (u₁ v₁ : Fin n) : ℕ :=
  open Classical in
  (Finset.univ.filter fun p : Fin n × Fin n =>
    SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩).card

/-- Simple-graph switching-boundary defect `b_G(u₁, v₁) = n * d - admSwitchCount G u₁ v₁`. -/
public noncomputable def switchDefect {n d : ℕ} (G : RegularGraph n d) (u₁ v₁ : Fin n) : ℕ :=
  n * d - admSwitchCount G u₁ v₁

private lemma card_filter_adj_eq {n d : ℕ} (G : RegularGraph n d) (u : Fin n) :
    open Classical in
    (Finset.univ.filter (fun v : Fin n => G.1.Adj u v)).card = d := by
  classical
  have hset : (G.1.neighborSet u).toFinset = Finset.univ.filter (fun v : Fin n => G.1.Adj u v) := by
    ext v; simp [SimpleGraph.mem_neighborSet]
  rw [← hset, ← Set.ncard_eq_toFinset_card']
  exact G.2 u

private lemma card_directedEdges_eq {n d : ℕ} (G : RegularGraph n d) :
    open Classical in
    (Finset.univ.filter fun p : Fin n × Fin n => G.1.Adj p.1 p.2).card = n * d := by
  classical
  let f : (Σ _ : Fin n, Fin n) ↪ Fin n × Fin n :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; subst h1; subst h2; rfl⟩
  have hpart :
      Finset.univ.filter (fun p : Fin n × Fin n => G.1.Adj p.1 p.2) =
        (Finset.univ.sigma (fun u : Fin n => Finset.univ.filter (fun v : Fin n => G.1.Adj u v))).map f := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Sigma.exists]
    constructor
    · intro h; exact ⟨u, v, h, rfl⟩
    · rintro ⟨a, b, hab, heq⟩
      have h1 : a = u := congrArg Prod.fst heq
      have h2 : b = v := congrArg Prod.snd heq
      subst h1; subst h2; exact hab
  rw [hpart, Finset.card_map, Finset.card_sigma]
  simp [card_filter_adj_eq G]

private lemma card_edges_from_subset_le {n d : ℕ} (G : RegularGraph n d) (S : Finset (Fin n)) :
    open Classical in
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ S ∧ G.1.Adj p.1 p.2).card ≤ S.card * d := by
  classical
  let f : (Σ _ : Fin n, Fin n) ↪ Fin n × Fin n :=
    ⟨fun x => (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h => by injection h with h1 h2; subst h1; subst h2; rfl⟩
  have hsub :
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ G.1.Adj p.1 p.2) =
        (S.sigma (fun u => Finset.univ.filter (fun v : Fin n => G.1.Adj u v))).map f := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
      Sigma.exists]
    constructor
    · intro h; exact ⟨u, v, h, rfl⟩
    · rintro ⟨a, b, hab, heq⟩
      have h1 : a = u := congrArg Prod.fst heq
      have h2 : b = v := congrArg Prod.snd heq
      subst h1; subst h2; exact hab
  rw [hsub, Finset.card_map, Finset.card_sigma]
  simp [card_filter_adj_eq G]

private lemma card_edges_to_subset_le {n d : ℕ} (G : RegularGraph n d) (S : Finset (Fin n)) :
    open Classical in
    (Finset.univ.filter fun p : Fin n × Fin n => p.2 ∈ S ∧ G.1.Adj p.1 p.2).card ≤ S.card * d := by
  classical
  have hswap :
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 ∈ S ∧ G.1.Adj p.1 p.2).card =
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ S ∧ G.1.Adj p.1 p.2).card := by
    refine Finset.card_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.symm⟩
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.symm⟩
  rw [hswap]
  exact card_edges_from_subset_le G S

/-- **Exact Finite-`n` Simple-Graph Switching-Boundary Defect Bound (Lemma 2.1 Core):**
    For EVERY `G ∈ 𝒢_{n,d}` and EVERY directed edge `u₁ ~ v₁` of `G`:
    (1) `admSwitchCount G u₁ v₁ ≤ n * d` and `admSwitchCount G u₁ v₁ + switchDefect G u₁ v₁ = n * d`;
    (2) `switchDefect G u₁ v₁ ≤ 2 * d ^ 2 + 4 * d`;
    (3) For `n ≥ 1, d ≥ 1`, the defect fraction satisfies
        `(switchDefect G u₁ v₁ : ℝ) / (n * d) ≤ (2 * d + 4) / n`. -/
public theorem switching_boundary_defect_bound {n d : ℕ} (G : RegularGraph n d)
    {u₁ v₁ : Fin n} (hadj : G.1.Adj u₁ v₁) :
    admSwitchCount G u₁ v₁ ≤ n * d
      ∧ admSwitchCount G u₁ v₁ + switchDefect G u₁ v₁ = n * d
      ∧ switchDefect G u₁ v₁ ≤ 2 * d ^ 2 + 4 * d
      ∧ (1 ≤ n → 1 ≤ d →
          (switchDefect G u₁ v₁ : ℝ) / ((n : ℝ) * (d : ℝ)) ≤ (2 * (d : ℝ) + 4) / (n : ℝ)) := by
  classical
  set E : Finset (Fin n × Fin n) := Finset.univ.filter fun p => G.1.Adj p.1 p.2
  set A : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => SwitchAdmissible G.1 ⟨u₁, v₁, p.1, p.2⟩
  have hEcard : E.card = n * d := card_directedEdges_eq G
  have hAsub : A ⊆ E := by
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rcases h with ⟨_, _, _, _, _, _, _, he2, _, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩
  have hAle : admSwitchCount G u₁ v₁ ≤ n * d := by
    show A.card ≤ n * d
    rw [← hEcard]
    exact Finset.card_le_card hAsub
  have hsum : admSwitchCount G u₁ v₁ + switchDefect G u₁ v₁ = n * d := by
    simp only [switchDefect]; omega
  set S_end : Finset (Fin n) := {u₁, v₁}
  set S_nu : Finset (Fin n) := Finset.univ.filter fun w => G.1.Adj u₁ w
  set S_nv : Finset (Fin n) := Finset.univ.filter fun w => G.1.Adj v₁ w
  set B1 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ∈ S_end ∧ G.1.Adj p.1 p.2
  set B2 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 ∈ S_end ∧ G.1.Adj p.1 p.2
  set B3 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ∈ S_nu ∧ G.1.Adj p.1 p.2
  set B4 : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.2 ∈ S_nv ∧ G.1.Adj p.1 p.2
  have hdiff_sub : E \ A ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro p hp
    rcases p with ⟨u₂, v₂⟩
    have hmemE : G.1.Adj u₂ v₂ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hnotA : ¬ SwitchAdmissible G.1 ⟨u₁, v₁, u₂, v₂⟩ := fun h =>
      (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h12 : u₁ ≠ v₁ := G.1.ne_of_adj hadj
    have h34 : u₂ ≠ v₂ := G.1.ne_of_adj hmemE
    by_cases h1 : u₂ ∈ S_end
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hmemE⟩)))
    · by_cases h2 : v₂ ∈ S_end
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hmemE⟩)))
      · by_cases h3 : G.1.Adj u₁ u₂
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩, hmemE⟩))
        · by_cases h4 : G.1.Adj v₁ v₂
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩, hmemE⟩)
          · exfalso
            simp only [S_end, Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
            exact hnotA ⟨h12, Ne.symm h1.1, Ne.symm h2.1, Ne.symm h1.2, Ne.symm h2.2,
              h34, hadj, hmemE, h3, h4⟩
  have hSend_card : S_end.card ≤ 2 := Finset.card_le_two
  have hB1 : B1.card ≤ 2 * d := (card_edges_from_subset_le G S_end).trans (Nat.mul_le_mul_right d hSend_card)
  have hB2 : B2.card ≤ 2 * d := (card_edges_to_subset_le G S_end).trans (Nat.mul_le_mul_right d hSend_card)
  have hB3 : B3.card ≤ d * d := by
    have := card_edges_from_subset_le G S_nu
    rwa [card_filter_adj_eq G u₁] at this
  have hB4 : B4.card ≤ d * d := by
    have := card_edges_to_subset_le G S_nv
    rwa [card_filter_adj_eq G v₁] at this
  have hdef_le : switchDefect G u₁ v₁ ≤ 2 * d ^ 2 + 4 * d := by
    have hcard_sdiff : (E \ A).card = switchDefect G u₁ v₁ := by
      rw [Finset.card_sdiff_of_subset hAsub, hEcard]; rfl
    rw [← hcard_sdiff]
    calc
      (E \ A).card ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card := Finset.card_le_card hdiff_sub
      _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card := Finset.card_union_le _ _
      _ ≤ (B1 ∪ B2).card + B3.card + B4.card := by linarith [Finset.card_union_le (B1 ∪ B2) B3]
      _ ≤ B1.card + B2.card + B3.card + B4.card := by linarith [Finset.card_union_le B1 B2]
      _ ≤ 2 * d + 2 * d + d * d + d * d := by omega
      _ = 2 * d ^ 2 + 4 * d := by ring
  refine ⟨hAle, hsum, hdef_le, ?_⟩
  intro hn hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcast : (switchDefect G u₁ v₁ : ℝ) ≤ 2 * (d : ℝ) ^ 2 + 4 * (d : ℝ) := by
    exact_mod_cast hdef_le
  rw [div_le_div_iff₀ (by positivity) hn_pos]
  nlinarith

end SwitchingDefect

section AdjacencyAndPerturbation

/-- Complex adjacency matrix `A(G) : Matrix (Fin n) (Fin n) ℂ` of a `SimpleGraph (Fin n)`. -/
public noncomputable def adjMatrixComplex {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  open Classical in
  Matrix.of fun i j => if G.Adj i j then 1 else 0

/-- Scaled adjacency matrix `H(G) = (√(d - 1))⁻¹ • A(G)` (spectral bulk `[-2, 2]` for `d ≥ 2`). -/
public noncomputable def scaledAdj {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  (((Real.sqrt ((d : ℝ) - 1))⁻¹ : ℝ) : ℂ) • adjMatrixComplex G

public lemma adjMatrixComplex_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjMatrixComplex G).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, adjMatrixComplex, Matrix.of_apply]
  by_cases h : G.Adj j i
  · simp [h, h.symm]
  · have h' : ¬ G.Adj i j := fun hji => h hji.symm
    simp [h, h']

public lemma scaledAdj_isHermitian {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) :
    (scaledAdj d G).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, scaledAdj, Matrix.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hA := congrFun (congrFun (adjMatrixComplex_isHermitian G) i) j
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hA
  rw [hA, mul_comm]

/-- Exact rank-`≤ 4` (8-entry) adjacency perturbation matrix `Δ_q = A(T_q(G)) - A(G)` of a
    McKay 2-edge switching `q = (u₁, v₁, u₂, v₂)`. -/
public noncomputable def switchPerturbation {n : ℕ} (q : SwitchQuad n) :
    Matrix (Fin n) (Fin n) ℂ :=
  open Classical in
  Matrix.of fun i j =>
    (if isPair q.u₁ q.u₂ i j ∨ isPair q.v₁ q.v₂ i j then 1 else 0)
      - (if isPair q.u₁ q.v₁ i j ∨ isPair q.u₂ q.v₂ i j then 1 else 0)

/-- Exact matrix difference identity for every admissible McKay 2-edge switching:
    `A(mckaySwitch G q) - A(G) = switchPerturbation q`, with `tr(Δ_q) = 0`. -/
public theorem adjMatrixComplex_switch_sub_eq {n d : ℕ} {G : RegularGraph n d} {q : SwitchQuad n}
    (hq : SwitchAdmissible G.1 q) :
    adjMatrixComplex (mckaySwitch G q).1 - adjMatrixComplex G.1 = switchPerturbation q
      ∧ (switchPerturbation q).trace = 0 := by
  classical
  have hsw : (mckaySwitch G q).1 = mckaySwitchGraph G.1 q := mckaySwitch_val_of_admissible hq
  rcases hq with ⟨h12, h13, h14, h23, h24, h34, e12, e34, ne13, ne24⟩
  constructor
  · ext i j
    simp only [Matrix.sub_apply, adjMatrixComplex, switchPerturbation, Matrix.of_apply,
      hsw, mckaySwitchGraph_adj]
    by_cases hp1 : isPair q.u₁ q.v₁ i j
    · have hadj : G.1.Adj i j := by
        rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact e12
        · exact e12.symm
      have hnot_add : ¬ (isPair q.u₁ q.u₂ i j ∨ isPair q.v₁ q.v₂ i j) := by
        rcases hp1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rintro ((⟨h', h''⟩ | ⟨h', h''⟩) | (⟨h', h''⟩ | ⟨h', h''⟩))
        · exact h23 h''
        · exact h13 h'
        · exact h12 h'
        · exact h14 h'
        · exact h12 h'.symm
        · exact h23 h'
        · exact h14 h''
        · exact h24 h'
      simp [hadj, hp1, hnot_add]
    · by_cases hp2 : isPair q.u₂ q.v₂ i j
      · have hadj : G.1.Adj i j := by
          rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact e34
          · exact e34.symm
        have hnot_add : ¬ (isPair q.u₁ q.u₂ i j ∨ isPair q.v₁ q.v₂ i j) := by
          rcases hp2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rintro ((⟨h', h''⟩ | ⟨h', h''⟩) | (⟨h', h''⟩ | ⟨h', h''⟩))
          · exact h13 h'.symm
          · exact h14 h''.symm
          · exact h23 h'.symm
          · exact h34 h'
          · exact h14 h'.symm
          · exact h34 h'.symm
          · exact h24 h'.symm
          · exact h23 h''.symm
        simp [hadj, hp2, hnot_add]
      · by_cases hadd : isPair q.u₁ q.u₂ i j ∨ isPair q.v₁ q.v₂ i j
        · have hnot_old : ¬ G.1.Adj i j := by
            rcases hadd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ne13
            · exact fun h => ne13 h.symm
            · exact ne24
            · exact fun h => ne24 h.symm
          have hne : i ≠ j := by
            rcases hadd with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact h13
            · exact h13.symm
            · exact h24
            · exact h24.symm
          simp [hp1, hp2, hadd, hnot_old, hne]
        · by_cases hadj : G.1.Adj i j <;> simp [hp1, hp2, hadd, hadj]
  · simp only [Matrix.trace, Matrix.diag, switchPerturbation, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hno1 : ¬ (isPair q.u₁ q.u₂ i i ∨ isPair q.v₁ q.v₂ i i) := by
      rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩))
      · exact h13 h
      · exact h13.symm h
      · exact h24 h
      · exact h24.symm h
    have hno2 : ¬ (isPair q.u₁ q.v₁ i i ∨ isPair q.u₂ q.v₂ i i) := by
      rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | (⟨rfl, h⟩ | ⟨rfl, h⟩))
      · exact h12 h
      · exact h12.symm h
      · exact h34 h
      · exact h34.symm h
    simp [hno1, hno2]

end AdjacencyAndPerturbation

section ConcreteWitnesses

/-- Concrete witness `K_4 ∈ 𝒢_{4,3}` (unique `3`-regular graph on `4` vertices). -/
public def k4Regular : RegularGraph 4 3 :=
  ⟨⊤, by
    intro v
    have hset : ((⊤ : SimpleGraph (Fin 4)).neighborSet v).toFinset =
        Finset.univ.filter (fun w : Fin 4 => w ≠ v) := by
      ext w; simp [ne_comm]
    rw [Set.ncard_eq_toFinset_card', hset]
    fin_cases v <;> decide⟩

/-- Concrete witness `K_{3,3} ∈ 𝒢_{6,3}` (`i.1 % 2 ≠ j.1 % 2`). -/
public def k33Graph : SimpleGraph (Fin 6) where
  Adj i j := i.1 % 2 ≠ j.1 % 2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

public lemma k33Graph_adj (i j : Fin 6) : k33Graph.Adj i j ↔ i.1 % 2 ≠ j.1 % 2 := Iff.rfl

public noncomputable def k33Regular : RegularGraph 6 3 :=
  ⟨k33Graph, by
    classical
    intro v
    have hset : (k33Graph.neighborSet v).toFinset =
        Finset.univ.filter (fun w : Fin 6 => v.1 % 2 ≠ w.1 % 2) := by
      ext w; simp [k33Graph_adj]
    rw [Set.ncard_eq_toFinset_card', hset]
    fin_cases v <;> decide⟩

/-- Explicit McKay 2-edge switching quadruple `(0, 1, 2, 3)` transforming `K_{3,3}` into
    the triangular prism `K_3 □ K_2` inside `𝒢_{6,3}`. -/
public def k33SwitchQuad : SwitchQuad 6 := ⟨0, 1, 2, 3⟩

/-- **Non-Vacuous Concrete Ensemble & Nontrivial Switching Witness:**
    (1) `𝒢_{4,3}` and `𝒢_{6,3}` are nonempty (`K_4` and `K_{3,3}`);
    (2) `q = (0, 1, 2, 3)` is switch-admissible in `K_{3,3}`;
    (3) `mckaySwitch K_{3,3} q ≠ K_{3,3}` (produces the triangular prism with triangle `{0,2,5}`),
        while switching back by `q.partner` restores `K_{3,3}`;
    (4) `2 ≤ |𝒢_{6,3}|`. -/
public theorem regularEnsemble_concrete_witnesses :
    Nonempty (RegularGraph 4 3)
      ∧ Nonempty (RegularGraph 6 3)
      ∧ SwitchAdmissible k33Regular.1 k33SwitchQuad
      ∧ mckaySwitch k33Regular k33SwitchQuad ≠ k33Regular
      ∧ mckaySwitch (mckaySwitch k33Regular k33SwitchQuad) k33SwitchQuad.partner = k33Regular
      ∧ 2 ≤ Fintype.card (RegularGraph 6 3) := by
  have hadm : SwitchAdmissible k33Regular.1 k33SwitchQuad := by
    change (0 : Fin 6) ≠ 1 ∧ (0 : Fin 6) ≠ 2 ∧ (0 : Fin 6) ≠ 3 ∧ (1 : Fin 6) ≠ 2
      ∧ (1 : Fin 6) ≠ 3 ∧ (2 : Fin 6) ≠ 3
      ∧ k33Graph.Adj 0 1 ∧ k33Graph.Adj 2 3 ∧ ¬ k33Graph.Adj 0 2 ∧ ¬ k33Graph.Adj 1 3
    simp only [k33Graph_adj]
    decide
  have hne : mckaySwitch k33Regular k33SwitchQuad ≠ k33Regular := by
    intro heq
    have hsw : (mckaySwitch k33Regular k33SwitchQuad).1 =
        mckaySwitchGraph k33Regular.1 k33SwitchQuad := mckaySwitch_val_of_admissible hadm
    have hadj_sw : (mckaySwitch k33Regular k33SwitchQuad).1.Adj 0 2 := by
      rw [hsw, mckaySwitchGraph_adj]
      exact Or.inr ⟨Or.inl (Or.inl ⟨rfl, rfl⟩), by decide⟩
    rw [heq] at hadj_sw
    have hno : ¬ k33Graph.Adj 0 2 := by
      rw [k33Graph_adj]; decide
    exact hno hadj_sw
  have hcard : 2 ≤ Fintype.card (RegularGraph 6 3) := by
    classical
    have h2 : ({k33Regular, mckaySwitch k33Regular k33SwitchQuad} : Finset (RegularGraph 6 3)).card = 2 :=
      Finset.card_pair hne.symm
    rw [← h2]
    exact Finset.card_le_univ _
  exact ⟨⟨k4Regular⟩, ⟨k33Regular⟩, hadm, hne, mckaySwitch_involutive hadm, hcard⟩

end ConcreteWitnesses

end

end MorpheusSGI21.API
