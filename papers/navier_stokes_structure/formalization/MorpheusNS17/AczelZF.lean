module

public import Mathlib.SetTheory.ZFC.Basic

/-!
# Morpheus Paper #17 — Choice-Free Aczel ZF Strong Collection & Choice Hierarchy (`MorpheusNS17.AczelZF`)

Proves Theorem 8.2 (`NEG-NS8`) directly over Mathlib4's canonical `PSet.{0}` and
`ZFSet.{0}` (`Mathlib.SetTheory.ZFC.Basic`) strictly WITHOUT `Classical.choice`
(kernel axioms strictly `[propext, Quot.sound]`):
- Aczel (1978) MLTT witness-family Strong Collection on `ZFSet.{0}`, isolated choice
  hierarchy `AC → DC → AC_ω → AC_fin`, and unconditional ZF-only Finite Choice.
- Choice-free Bounded Collection / Separation given an explicit bounding stage
  `S : PSet.{0}`, plus the explicit rank-1 non-collapse witness `V₁ ∉ Y`.
-/

@[expose] public section

namespace MorpheusNS17

/-- Unordered pair pre-set `{a, b}` in canonical Mathlib4 `PSet.{0}`. -/
def psetPair (a b : PSet.{0}) : PSet.{0} :=
  PSet.mk Bool (fun t => if t then a else b)

/-- Canonical finite von Neumann stage `V_n` as a pre-set (`V_0 = ∅`, `V_{n+1} = {V_n}`). -/
def vnStage : Nat → PSet.{0}
  | 0     => PSet.empty
  | n + 1 => psetPair (vnStage n) (vnStage n)

/-- Isolated type-theoretic Axiom of Choice in `Prop`. -/
def TypeAxiomOfChoice : Prop :=
  ∀ (I : Type 0) (A : I → Type 0), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

/-- Isolated Dependent Choice in `Prop`. -/
def TypeDependentChoice : Prop :=
  ∀ (X : Type 0) (R : X → X → Prop),
    (∀ x, ∃ y, R x y) → ∀ x0 : X, ∃ s : Nat → X, s 0 = x0 ∧ ∀ n, R (s n) (s (n + 1))

/-- Isolated Countable Choice in `Prop`. -/
def TypeCountableChoice : Prop :=
  ∀ (A : Nat → Type 0), (∀ n, Nonempty (A n)) → Nonempty (∀ n, A n)

/-- Isolated Finite Choice in `Prop`. -/
def TypeFiniteChoice : Prop :=
  ∀ (n : Nat) (A : Fin n → Type 0), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

/-- Unconditional ZF-only Finite Choice by structural induction on `n` (zero `Classical.choice`). -/
theorem zf_finite_choice_unconditional : TypeFiniteChoice := by
  intro n
  induction n with
  | zero =>
    intro A _
    exact ⟨fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro A hA
    rcases hA ⟨0, Nat.zero_lt_succ k⟩ with ⟨a0⟩
    rcases ih (fun j => A j.succ) (fun j => hA j.succ) with ⟨f⟩
    refine ⟨fun i => ?_⟩
    cases i with
    | mk val isLt =>
      cases val with
      | zero => exact a0
      | succ m => exact f ⟨m, Nat.lt_of_succ_lt_succ isLt⟩

/-- 17. Choice-free Aczel MLTT witness-family Strong Collection directly on canonical Mathlib4
`PSet.{0}`/`ZFSet.{0}`, isolated choice hierarchy `AC → DC → AC_ω → AC_fin`, and unconditional
ZF-only Finite Choice (Theorem 8.2(1a,2), strictly zero `Classical.choice`). -/
theorem aczel_zf_mltt_strong_collection_and_choice_hierarchy
    (R : ZFSet.{0} → ZFSet.{0} → Prop) (x : PSet.{0}) (g : x.Type → PSet.{0})
    (hg : ∀ a : x.Type, R (ZFSet.mk (x.Func a)) (ZFSet.mk (g a))) :
    (∃ Y : ZFSet.{0},
      (∀ u : ZFSet.{0}, u ∈ ZFSet.mk x → ∃ v : ZFSet.{0}, v ∈ Y ∧ R u v) ∧
      (∀ v : ZFSet.{0}, v ∈ Y → ∃ u : ZFSet.{0}, u ∈ ZFSet.mk x ∧ R u v)) ∧
    (TypeAxiomOfChoice → TypeDependentChoice) ∧
    (TypeDependentChoice → TypeCountableChoice) ∧
    (TypeCountableChoice → TypeFiniteChoice) ∧
    TypeFiniteChoice := by
  refine ⟨?_, ?_, ?_, ?_, zf_finite_choice_unconditional⟩
  · refine ⟨ZFSet.mk (PSet.mk x.Type g), ?_, ?_⟩
    · intro u hu
      refine Quotient.inductionOn u (fun u' hu' => ?_) hu
      rcases hu' with ⟨a, ha⟩
      have heq : ZFSet.mk (x.Func a) = ⟦u'⟧ := Quotient.sound ha.symm
      exact ⟨ZFSet.mk (g a), ⟨a, PSet.Equiv.refl (g a)⟩, heq ▸ hg a⟩
    · intro v hv
      refine Quotient.inductionOn v (fun v' hv' => ?_) hv
      rcases hv' with ⟨a, ha⟩
      have heq : ZFSet.mk (g a) = ⟦v'⟧ := Quotient.sound ha.symm
      exact ⟨ZFSet.mk (x.Func a), ⟨a, PSet.Equiv.refl (x.Func a)⟩, heq ▸ hg a⟩
  · intro hAC X Rel htot x0
    have hfib : ∀ z : X, Nonempty { y : X // Rel z y } := fun z =>
      let ⟨y, hy⟩ := htot z; ⟨⟨y, hy⟩⟩
    rcases hAC X (fun z => { y : X // Rel z y }) hfib with ⟨sel⟩
    let seq : Nat → X := fun n => Nat.rec x0 (fun _ acc => (sel acc).1) n
    exact ⟨seq, rfl, fun n => (sel (seq n)).2⟩
  · intro hDC A hA
    let St := Σ n : Nat, (i : Nat) → i < n → A i
    let step : St → St → Prop := fun p q =>
      ∃ hq : q.1 = p.1 + 1, ∀ (i : Nat) (hi : i < p.1),
        q.2 i (hq ▸ Nat.lt_trans hi (Nat.lt_succ_self p.1)) = p.2 i hi
    have htot : ∀ p : St, ∃ q : St, step p q := by
      intro ⟨n, f⟩
      rcases hA n with ⟨an⟩
      let nextF : (i : Nat) → i < n + 1 → A i := fun i hi =>
        if h : i < n then f i h
        else
          have heq : n = i := Nat.le_antisymm (Nat.le_of_not_lt h) (Nat.le_of_lt_succ hi)
          heq ▸ an
      refine ⟨⟨n + 1, nextF⟩, rfl, fun i hi => ?_⟩
      change (if h : i < n then f i h else _) = f i hi
      exact dite_eq_left_of_eq_true (eq_true hi)
    rcases hDC St step htot ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩ with ⟨s, hs0, hstep⟩
    have hlen : ∀ n : Nat, (s n).1 = n := by
      intro n
      induction n with
      | zero => exact congrArg Sigma.fst hs0
      | succ k ih =>
        rcases hstep k with ⟨hq, _⟩
        rw [hq, ih]
    refine ⟨fun n => ?_⟩
    have hlt : n < (s (n + 1)).1 := by rw [hlen (n + 1)]; exact Nat.lt_succ_self n
    exact (s (n + 1)).2 n hlt
  · intro _
    exact zf_finite_choice_unconditional

/-- 18. Choice-free Bounded Collection / Separation on canonical Mathlib4 `PSet.{0}`/`ZFSet.{0}`
given any bounding stage `S : PSet.{0}`, plus the explicit rank-1 non-collapse witness
showing `Y = {∅}` satisfies `V₁ ∉ Y` (Theorem 8.2(1b), `NEG-NS8`, zero `Classical.choice`). -/
theorem aczel_zf_bounded_collection_separation_and_v1_noncollapse
    (R : ZFSet.{0} → ZFSet.{0} → Prop) (x S : PSet.{0})
    (hS : ∀ u : ZFSet.{0}, u ∈ ZFSet.mk x → ∃ v : ZFSet.{0}, v ∈ ZFSet.mk S ∧ R u v) :
    (∃ Y : ZFSet.{0},
      (∀ u : ZFSet.{0}, u ∈ ZFSet.mk x → ∃ v : ZFSet.{0}, v ∈ Y ∧ R u v) ∧
      (∀ v : ZFSet.{0}, v ∈ Y → ∃ u : ZFSet.{0}, u ∈ ZFSet.mk x ∧ R u v)) ∧
    (let xEmpty : PSet.{0} := psetPair PSet.empty PSet.empty
     let Rtop : ZFSet.{0} → ZFSet.{0} → Prop := fun _ _ => True
     ∃ Y : ZFSet.{0},
       (∀ u : ZFSet.{0}, u ∈ ZFSet.mk xEmpty → ∃ v : ZFSet.{0}, v ∈ Y ∧ Rtop u v) ∧
       (∀ v : ZFSet.{0}, v ∈ Y → ∃ u : ZFSet.{0}, u ∈ ZFSet.mk xEmpty ∧ Rtop u v) ∧
       (∀ v : ZFSet.{0}, v ∈ Y ↔ v = ZFSet.mk PSet.empty) ∧
       ZFSet.mk (vnStage 1) ∉ Y) := by
  constructor
  · let idx := { b : S.Type // ∃ u : ZFSet.{0}, u ∈ ZFSet.mk x ∧ R u (ZFSet.mk (S.Func b)) }
    let Yp : PSet.{0} := PSet.mk idx (fun b => S.Func b.1)
    refine ⟨ZFSet.mk Yp, ?_, ?_⟩
    · intro u hu
      rcases hS u hu with ⟨v, hvS, hR⟩
      refine Quotient.inductionOn v (fun v' hv' hR' => ?_) hvS hR
      rcases hv' with ⟨b, hb⟩
      have heq : ⟦v'⟧ = ZFSet.mk (S.Func b) := Quotient.sound hb
      have hRb : R u (ZFSet.mk (S.Func b)) := heq ▸ hR'
      exact ⟨ZFSet.mk (S.Func b), ⟨⟨b, ⟨u, hu, hRb⟩⟩, PSet.Equiv.refl _⟩, hRb⟩
    · intro v hv
      refine Quotient.inductionOn v (fun v' hv' => ?_) hv
      rcases hv' with ⟨⟨b, ⟨u, hu, hRb⟩⟩, hb⟩
      have heq : ZFSet.mk (S.Func b) = ⟦v'⟧ := Quotient.sound hb.symm
      exact ⟨u, hu, heq ▸ hRb⟩
  · dsimp only
    let Y : ZFSet.{0} := ZFSet.mk (psetPair PSet.empty PSet.empty)
    refine ⟨Y, ?_, ?_, ?_, ?_⟩
    · intro u _
      exact ⟨ZFSet.mk PSet.empty, ⟨true, PSet.Equiv.refl _⟩, trivial⟩
    · intro v _
      exact ⟨ZFSet.mk PSet.empty, ⟨true, PSet.Equiv.refl _⟩, trivial⟩
    · intro v
      refine Quotient.inductionOn v (fun v' => ?_)
      constructor
      · rintro ⟨b, hb⟩
        cases b <;> exact Quotient.sound hb
      · intro hveq
        have heqv : PSet.Equiv v' PSet.empty := Quotient.exact hveq
        exact ⟨true, heqv⟩
    · intro hmem
      rcases hmem with ⟨b, hb⟩
      have hne : PSet.Equiv (vnStage 1) PSet.empty := by
        cases b <;> exact hb
      rcases (PSet.equiv_iff.mp hne).1 true with ⟨e, _⟩
      exact PEmpty.elim e

end MorpheusNS17
