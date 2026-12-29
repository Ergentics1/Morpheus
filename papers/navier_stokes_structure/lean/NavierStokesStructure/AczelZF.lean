/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Paper #17 Foundational Calibration: Choice-Free Aczel ZF Strong Collection & Choice Hierarchy (§8.2)

Constructs Aczel's well-founded pre-set universe `PSet` and its extensional
quotient `ZFSet` strictly without `Classical.choice` (`[propext, Quot.sound]`
only), proving:
  - Theorem 15 (`nsA213`): Aczel (1978) MLTT witness-family Strong Collection,
    isolated choice hierarchy `AC -> DC -> AC_omega -> AC_fin`, and unconditional
    ZF-only Finite Choice (`NEG-NS1` repair).
  - Theorem 16 (`nsA232`, hypothesis-scoped per `NEG-NS9`): Choice-free Bounded
    Collection / Separation given a bounding stage `S : PSet`, plus the explicit
    rank-1 non-collapse witness `xEmpty = {empty}, Rtop = True` yielding `Y = {empty}`
    with `V_1 ∉ Y`.
-/

@[expose] public section

namespace NavierStokesStructure

inductive PSet : Type 1 where
  | mk : (α : Type 0) → (α → PSet) → PSet

def PSet.dom : PSet → Type 0
  | .mk α _ => α

def PSet.elem : (x : PSet) → x.dom → PSet
  | .mk _ f => f

def PSet.empty : PSet := .mk PEmpty (fun e => nomatch e)

def PSet.pair (a b : PSet) : PSet :=
  .mk Bool (fun t => if t then a else b)

def vnStage : Nat → PSet
  | 0     => PSet.empty
  | n + 1 => PSet.pair (vnStage n) (vnStage n)

def PSet.Equiv : PSet → PSet → Prop
  | .mk _ f, .mk _ g =>
    (∀ a, ∃ b, PSet.Equiv (f a) (g b)) ∧ (∀ b, ∃ a, PSet.Equiv (f a) (g b))

theorem PSet.Equiv.refl : ∀ x : PSet, PSet.Equiv x x
  | .mk _ f => ⟨fun a => ⟨a, refl (f a)⟩, fun b => ⟨b, refl (f b)⟩⟩

theorem PSet.Equiv.symm : ∀ {x y : PSet}, PSet.Equiv x y → PSet.Equiv y x
  | .mk _ _, .mk _ _, ⟨h1, h2⟩ =>
    ⟨fun b => let ⟨a, h⟩ := h2 b; ⟨a, symm h⟩,
     fun a => let ⟨b, h⟩ := h1 a; ⟨b, symm h⟩⟩

theorem PSet.Equiv.trans : ∀ {x y z : PSet}, PSet.Equiv x y → PSet.Equiv y z → PSet.Equiv x z
  | .mk _ _, .mk _ _, .mk _ _, ⟨h1, h2⟩, ⟨h3, h4⟩ =>
    ⟨fun a => let ⟨b, hab⟩ := h1 a; let ⟨c, hbc⟩ := h3 b; ⟨c, trans hab hbc⟩,
     fun c => let ⟨b, hbc⟩ := h4 c; let ⟨a, hab⟩ := h2 b; ⟨a, trans hab hbc⟩⟩

instance : Setoid PSet where
  r := PSet.Equiv
  iseqv := ⟨PSet.Equiv.refl, PSet.Equiv.symm, PSet.Equiv.trans⟩

abbrev ZFSet : Type 1 := Quotient (inferInstance : Setoid PSet)
abbrev ZFSet.mk (x : PSet) : ZFSet := Quotient.mk _ x

def PSet.Mem (u x : PSet) : Prop := ∃ a : x.dom, PSet.Equiv u (x.elem a)

theorem PSet.Mem.congr {u u' x x' : PSet} (hu : PSet.Equiv u u') (hx : PSet.Equiv x x') :
    PSet.Mem u x ↔ PSet.Mem u' x' := by
  cases x with | mk α f => cases x' with | mk β g =>
  rcases hx with ⟨h1, h2⟩
  constructor
  · rintro ⟨a, ha⟩
    rcases h1 a with ⟨b, hb⟩
    exact ⟨b, hu.symm.trans (ha.trans hb)⟩
  · rintro ⟨b, hb⟩
    rcases h2 b with ⟨a, ha⟩
    exact ⟨a, hu.trans (hb.trans ha.symm)⟩

def ZFSet.Mem : ZFSet → ZFSet → Prop :=
  Quotient.lift₂ PSet.Mem (fun _ _ _ _ hu hx => propext (PSet.Mem.congr hu hx))

-- Isolated choice principles in Prop (zero use of Lean's Classical.choice)
def TypeAxiomOfChoice : Prop :=
  ∀ (I : Type 0) (A : I → Type 0), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

def TypeDependentChoice : Prop :=
  ∀ (X : Type 0) (R : X → X → Prop),
    (∀ x, ∃ y, R x y) → ∀ x0 : X, ∃ s : Nat → X, s 0 = x0 ∧ ∀ n, R (s n) (s (n + 1))

def TypeCountableChoice : Prop :=
  ∀ (A : Nat → Type 0), (∀ n, Nonempty (A n)) → Nonempty (∀ n, A n)

def TypeFiniteChoice : Prop :=
  ∀ (n : Nat) (A : Fin n → Type 0), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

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

/-- Theorem 15 (Thm 8.2(1a,2,3) / `nsA213`): Choice-free Aczel MLTT witness-family
Strong Collection, choice implication chain `AC -> DC -> AC_omega -> AC_fin`,
and unconditional ZF-only Finite Choice. -/
theorem ns_aczel_mltt_strong_collection_and_choice_hierarchy :
    (∀ (R : ZFSet → ZFSet → Prop) (x : PSet) (g : x.dom → PSet),
      (∀ a : x.dom, R (ZFSet.mk (x.elem a)) (ZFSet.mk (g a))) →
      ∃ Y : ZFSet,
        (∀ u : ZFSet, ZFSet.Mem u (ZFSet.mk x) → ∃ v : ZFSet, ZFSet.Mem v Y ∧ R u v) ∧
        (∀ v : ZFSet, ZFSet.Mem v Y → ∃ u : ZFSet, ZFSet.Mem u (ZFSet.mk x) ∧ R u v)) ∧
    (TypeAxiomOfChoice → TypeDependentChoice) ∧
    (TypeDependentChoice → TypeCountableChoice) ∧
    (TypeCountableChoice → TypeFiniteChoice) ∧
    TypeFiniteChoice := by
  refine ⟨?_, ?_, ?_, ?_, zf_finite_choice_unconditional⟩
  · intro R x g hg
    refine ⟨ZFSet.mk (.mk x.dom g), ?_, ?_⟩
    · intro u hu
      refine Quotient.inductionOn u (fun u' hu' => ?_) hu
      rcases hu' with ⟨a, ha⟩
      have heq : ZFSet.mk (x.elem a) = Quotient.mk _ u' := Quotient.sound ha.symm
      exact ⟨ZFSet.mk (g a), ⟨a, PSet.Equiv.refl (g a)⟩, heq ▸ hg a⟩
    · intro v hv
      refine Quotient.inductionOn v (fun v' hv' => ?_) hv
      rcases hv' with ⟨a, ha⟩
      have heq : ZFSet.mk (g a) = Quotient.mk _ v' := Quotient.sound ha.symm
      exact ⟨ZFSet.mk (x.elem a), ⟨a, PSet.Equiv.refl (x.elem a)⟩, heq ▸ hg a⟩
  · intro hAC X R htot x0
    have hfib : ∀ x : X, Nonempty { y : X // R x y } := fun x =>
      let ⟨y, hy⟩ := htot x; ⟨⟨y, hy⟩⟩
    rcases hAC X (fun x => { y : X // R x y }) hfib with ⟨sel⟩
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
      let g : (i : Nat) → i < n + 1 → A i := fun i hi =>
        if h : i < n then f i h
        else
          have heq : n = i := by omega
          heq ▸ an
      refine ⟨⟨n + 1, g⟩, rfl, fun i hi => ?_⟩
      simp only [g, hi, ↓reduceDIte]
    rcases hDC St step htot ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩ with ⟨s, hs0, hstep⟩
    have hlen : ∀ n : Nat, (s n).1 = n := by
      intro n
      induction n with
      | zero => rw [hs0]
      | succ k ih =>
        rcases hstep k with ⟨hq, _⟩
        rw [hq, ih]
    refine ⟨fun n => ?_⟩
    have hlt : n < (s (n + 1)).1 := by rw [hlen (n + 1)]; exact Nat.lt_succ_self n
    exact (s (n + 1)).2 n hlt
  · intro _
    exact zf_finite_choice_unconditional

/-- Theorem 16 (Thm 8.2(1b) / `nsA232`, hypothesis-scoped per `NEG-NS9`):
Choice-free Bounded Collection / Separation given a bounding stage `S : PSet`,
plus the explicit rank-1 non-collapse witness on `xEmpty = {empty}, Rtop = True`
showing `Y = {empty}` and `V_1 ∉ Y`. -/
theorem ns_aczel_bounded_collection_separation_and_v1_noncollapse :
    (∀ (R : ZFSet → ZFSet → Prop) (x S : PSet),
      (∀ u : ZFSet, ZFSet.Mem u (ZFSet.mk x) →
        ∃ v : ZFSet, ZFSet.Mem v (ZFSet.mk S) ∧ R u v) →
      ∃ Y : ZFSet,
        (∀ u : ZFSet, ZFSet.Mem u (ZFSet.mk x) → ∃ v : ZFSet, ZFSet.Mem v Y ∧ R u v) ∧
        (∀ v : ZFSet, ZFSet.Mem v Y → ∃ u : ZFSet, ZFSet.Mem u (ZFSet.mk x) ∧ R u v)) ∧
    (let xEmpty : PSet := PSet.pair PSet.empty PSet.empty
     let Rtop : ZFSet → ZFSet → Prop := fun _ _ => True
     ∃ Y : ZFSet,
       (∀ u : ZFSet, ZFSet.Mem u (ZFSet.mk xEmpty) → ∃ v : ZFSet, ZFSet.Mem v Y ∧ Rtop u v) ∧
       (∀ v : ZFSet, ZFSet.Mem v Y → ∃ u : ZFSet, ZFSet.Mem u (ZFSet.mk xEmpty) ∧ Rtop u v) ∧
       (∀ v : ZFSet, ZFSet.Mem v Y ↔ v = ZFSet.mk PSet.empty) ∧
       ¬ ZFSet.Mem (ZFSet.mk (vnStage 1)) Y) := by
  constructor
  · intro R x S hS
    let idx := { b : S.dom // ∃ u : ZFSet, ZFSet.Mem u (ZFSet.mk x) ∧ R u (ZFSet.mk (S.elem b)) }
    let Yp : PSet := .mk idx (fun b => S.elem b.1)
    refine ⟨ZFSet.mk Yp, ?_, ?_⟩
    · intro u hu
      rcases hS u hu with ⟨v, hvS, hR⟩
      refine Quotient.inductionOn v (fun v' hv' hR' => ?_) hvS hR
      rcases hv' with ⟨b, hb⟩
      have heq : Quotient.mk _ v' = ZFSet.mk (S.elem b) := Quotient.sound hb
      have hRb : R u (ZFSet.mk (S.elem b)) := heq ▸ hR'
      exact ⟨ZFSet.mk (S.elem b), ⟨⟨b, ⟨u, hu, hRb⟩⟩, PSet.Equiv.refl _⟩, hRb⟩
    · intro v hv
      refine Quotient.inductionOn v (fun v' hv' => ?_) hv
      rcases hv' with ⟨⟨b, ⟨u, hu, hRb⟩⟩, hb⟩
      have heq : ZFSet.mk (S.elem b) = Quotient.mk _ v' := Quotient.sound hb.symm
      exact ⟨u, hu, heq ▸ hRb⟩
  · dsimp only
    let Y : ZFSet := ZFSet.mk (PSet.pair PSet.empty PSet.empty)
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
      -- vnStage 1 = {empty} is nonempty (index true), whereas empty has PEmpty domain
      have hne : PSet.Equiv (vnStage 1) PSet.empty := by
        cases b <;> exact hb
      rcases hne with ⟨h1, _⟩
      rcases h1 true with ⟨e, _⟩
      exact nomatch e

end NavierStokesStructure
