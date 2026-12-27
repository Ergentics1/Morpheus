-- Copyright (c) 2026 Ergentics LLC. All rights reserved.
-- Author: Ashton Wilson (Ergentics, LLC)
-- Released under Apache License 2.0 as described in the file LICENSE-APACHE.
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Tactic
public import MorpheusCD19.Edition8Realizability

/-!
# Edition-8 Tier-`V1` Repaired Li–Ning Families (`MorpheusCD19.Edition8LiNingFamilies`)

Closes December 27, 2026 moderation point `MC-3` (repaired Theorem 7) directly at Tier `V1` over
Mathlib4 `SimpleGraph`, `SimpleGraph.Connected`, `SimpleGraph.induce`, and `SimpleGraph.Walk.IsPath`:

1. **Arbitrary-Order Odd-`k` Multi-Lobe Family `M(r, m)` (`multiLobeLiNingGraph r m`):**
   `r ≥ 1, m ≥ 2, k = 2m + 1 < n = 2 + 2rm` (`2`-connected, `r*m = (n-2)/2` hubs of degree
   `2m + 1`, universal max `(0, 1)`-path length `≤ 2m`).
2. **Even-`k ≥ 6` Unit-Slack Family `E_m = K_{m-1} ∨ (K_2 ⊔ m K_1)` (`evenLiNingGraph m`):**
   `m ≥ 3, k = 2m, n = 2m + 1` (`2`-connected, `m - 1 = (n - 1)/2 - 1` hubs of degree `2m`,
   universal max `(x, y)`-path length `≤ 2m - 1`).
3. **Minimal `2`-Connected `k = 4` Unit-Slack Witness `E_2^*` (`evenK4LiNingGraph`):**
   `n = 5`, edges `{01, 02, 03, 04, 13, 23, 34}`, terminals `x = 3, y = 4` (`2`-connected,
   `1 = (5 - 1)/2 - 1` hub of degree `4`, exact max `(3, 4)`-path length `= 3`).
-/

@[expose] public section

namespace MorpheusCD19

open scoped BigOperators

/-! ### Standalone Canonical Graph Definitions (Byte-Identical with `Challenge.lean`) -/

/-- Repaired arbitrary-order `r`-lobe Li–Ning sharpness family `M(r, m)` on
`Fin (2 + r * (2 * m))` (`r ≥ 1, m ≥ 2`, odd `k = 2 * m + 1 < n`). Vertices `0, 1` are
non-adjacent terminals; each lobe `ℓ ∈ {0, …, r - 1}` consists of an `m`-clique hub
`(v - 2) % (2 * m) < m` joined to `{0, 1}` and to `m` private leaves `m ≤ (v - 2) % (2 * m)`. -/
def multiLobeLiNingGraph (r m : ℕ) : SimpleGraph (Fin (2 + r * (2 * m))) where
  Adj a b :=
    a ≠ b ∧
    ((a.val < 2 ∧ 2 ≤ b.val ∧ (b.val - 2) % (2 * m) < m) ∨
     (b.val < 2 ∧ 2 ≤ a.val ∧ (a.val - 2) % (2 * m) < m) ∨
     (2 ≤ a.val ∧ 2 ≤ b.val ∧ (a.val - 2) / (2 * m) = (b.val - 2) / (2 * m) ∧
       ((a.val - 2) % (2 * m) < m ∨ (b.val - 2) % (2 * m) < m)))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun h1 => Or.inr (Or.inl h1))
        (fun h2 => Or.elim h2
          (fun h2a => Or.inl h2a)
          (fun h2b => Or.inr (Or.inr
            (And.intro h2b.2.1 (And.intro h2b.1 (And.intro (Eq.symm h2b.2.2.1) (Or.symm h2b.2.2.2)))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance multiLobeLiNingGraphDecidable (r m : ℕ) :
    DecidableRel (multiLobeLiNingGraph r m).Adj :=
  fun _ _ => instDecidableAnd

/-- Even-`k` (`k = 2 * m ≥ 6`, `m ≥ 3`) unit-slack Li–Ning sharpness family
`E_m = K_{m - 1} ∨ (K_2 ⊔ m K_1)` on `Fin (2 * m + 1)`. Vertices `< m - 1` form the
universal hub `K_{m - 1}`; `{m - 1, m}` form the single `K_2` edge; vertices `≥ m + 1`
form the independent set `m K_1` containing non-adjacent terminals `x, y`. -/
def evenLiNingGraph (m : ℕ) : SimpleGraph (Fin (2 * m + 1)) where
  Adj a b :=
    a ≠ b ∧
    (a.val < m - 1 ∨ b.val < m - 1 ∨
      (a.val = m - 1 ∧ b.val = m) ∨ (a.val = m ∧ b.val = m - 1))
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun ha => Or.inr (Or.inl ha))
        (fun h2 => Or.elim h2
          (fun hb => Or.inl hb)
          (fun h3 => Or.inr (Or.inr
            (Or.elim h3
              (fun p => Or.inr (And.intro p.2 p.1))
              (fun p => Or.inl (And.intro p.2 p.1))))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance evenLiNingGraphDecidable (m : ℕ) :
    DecidableRel (evenLiNingGraph m).Adj :=
  fun _ _ => instDecidableAnd

/-- Minimal `2`-connected `k = 4` unit-slack Li–Ning witness `E_2^*` on `Fin 5`
with terminals `x = 3, y = 4` and edges `{01, 02, 03, 04, 13, 23, 34}` (degrees `[4, 2, 2, 4, 2]`). -/
def evenK4LiNingGraph : SimpleGraph (Fin 5) where
  Adj a b :=
    a ≠ b ∧
    (a.val = 0 ∨ b.val = 0 ∨ a.val = 3 ∨ b.val = 3)
  symm := Std.Symm.mk (fun _ _ h =>
    And.intro (Ne.symm h.1)
      (Or.elim h.2
        (fun ha => Or.inr (Or.inl ha))
        (fun h2 => Or.elim h2
          (fun hb => Or.inl hb)
          (fun h3 => Or.inr (Or.inr (Or.symm h3))))))
  loopless := Std.Irrefl.mk (fun _ h => h.1 rfl)

instance evenK4LiNingGraphDecidable : DecidableRel evenK4LiNingGraph.Adj :=
  fun _ _ => instDecidableAnd

/-! ### Auxiliary Counting & Path-Bound Lemmas -/

private theorem path_indep_count_le_hub_add_one_local {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath)
    (I : V → Prop) [DecidablePred I]
    (hindep : ∀ a b : V, G.Adj a b → I a → ¬ I b) :
    (p.support.toFinset.filter I).card ≤ (p.support.toFinset.filter (fun v => ¬ I v)).card + 1 := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  let T : Finset (Fin p.support.length) :=
    Finset.univ.filter (fun i : Fin p.support.length => i.val < p.length ∧ I (p.support.get i))
  have hcard_I : (p.support.toFinset.filter I).card ≤ T.card + 1 := by
    let allI : Finset (Fin p.support.length) :=
      Finset.univ.filter (fun i : Fin p.support.length => I (p.support.get i))
    have hallI_eq : allI.card = (p.support.toFinset.filter I).card := by
      refine Finset.card_bij (fun i _ => p.support.get i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem p.support i),
          (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ hij; exact (List.nodup_iff_injective_get.mp hnodup) hij
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv'.1)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv'.2⟩, rfl⟩
    rw [← hallI_eq]
    have hsub : allI ⊆ insert ⟨p.length, by omega⟩ T := by
      intro i hi
      rw [Finset.mem_insert]
      by_cases hlt : i.val < p.length
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, (Finset.mem_filter.mp hi).2⟩)
      · left; exact Fin.ext (by dsimp only; have := i.isLt; omega)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hT_le : T.card ≤ (p.support.toFinset.filter (fun v => ¬ I v)).card := by
    let g : Fin p.support.length → V := fun i =>
      if h : i.val + 1 < p.support.length then p.support.get ⟨i.val + 1, h⟩ else y
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      have h1 : i.val + 1 < p.support.length := by omega
      rw [show g i = p.support.get ⟨i.val + 1, h1⟩ from dite_eq_left h1]
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem p.support ⟨i.val + 1, h1⟩), ?_⟩
      have hadj : G.Adj (p.support.get i) (p.support.get ⟨i.val + 1, h1⟩) := by
        have h0 : p.support.get i = p.getVert i.val :=
          (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
        have h2 : p.support.get ⟨i.val + 1, h1⟩ = p.getVert (i.val + 1) :=
          (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
        rw [h0, h2]; exact SimpleGraph.Walk.adj_getVert_succ p hi'.1
      exact hindep _ _ hadj hi'.2
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have hi1 : i.val + 1 < p.support.length := by omega
      have hj1 : j.val + 1 < p.support.length := by omega
      rw [show g i = p.support.get ⟨i.val + 1, hi1⟩ from dite_eq_left hi1,
        show g j = p.support.get ⟨j.val + 1, hj1⟩ from dite_eq_left hj1] at hij
      have hidx := (List.nodup_iff_injective_get.mp hnodup) hij
      have hval := congrArg Fin.val hidx
      exact Fin.ext (by dsimp only at hval; omega)
  omega

private lemma lobe_div_lt (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (v : Fin (2 + r * (2 * m))) : (v.val - 2) / (2 * m) < r := by
  have hpos : 0 < (2 * m) * r := Nat.mul_pos (by omega) (by omega)
  have hc : r * (2 * m) = (2 * m) * r := Nat.mul_comm r (2 * m)
  have hv := v.isLt
  have hlt : v.val - 2 < (2 * m) * r := by omega
  exact Nat.div_lt_of_lt_mul hlt

private theorem multiLobe_hub_card (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m) :
    (Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
      2 ≤ v.val ∧ (v.val - 2) % (2 * m) < m)).card = r * m := by
  let S := Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
    2 ≤ v.val ∧ (v.val - 2) % (2 * m) < m)
  have hbij : S.card = (Finset.univ : Finset (Fin r × Fin m)).card := by
    refine Finset.card_bij
      (fun (v : Fin (2 + r * (2 * m))) (hv : v ∈ S) =>
        let hv' := (Finset.mem_filter.mp hv).2
        (⟨(v.val - 2) / (2 * m), lobe_div_lt r m hr hm v⟩,
         ⟨(v.val - 2) % (2 * m), hv'.2⟩)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hq : (x.val - 2) / (2 * m) = (y.val - 2) / (2 * m) :=
        congrArg (fun p : Fin r × Fin m => p.1.val) h
      have hr' : (x.val - 2) % (2 * m) = (y.val - 2) % (2 * m) :=
        congrArg (fun p : Fin r × Fin m => p.2.val) h
      have hx_dm := Nat.div_add_mod (x.val - 2) (2 * m)
      have hy_dm := Nat.div_add_mod (y.val - 2) (2 * m)
      rw [hq, hr'] at hx_dm
      exact Fin.ext (by omega)
    · rintro ⟨ℓ, j⟩ _
      have hlt : 2 + ℓ.val * (2 * m) + j.val < 2 + r * (2 * m) := by
        have h1 : (ℓ.val + 1) * (2 * m) ≤ r * (2 * m) := Nat.mul_le_mul_right (2 * m) (by omega)
        have h2 : ℓ.val * (2 * m) + 2 * m = (ℓ.val + 1) * (2 * m) := by ring
        omega
      refine ⟨⟨2 + ℓ.val * (2 * m) + j.val, hlt⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        dsimp only
        have hs : 2 + ℓ.val * (2 * m) + j.val - 2 = j.val + ℓ.val * (2 * m) := by omega
        rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        exact j.isLt
      · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only
        · have hs : 2 + ℓ.val * (2 * m) + j.val - 2 = j.val + ℓ.val * (2 * m) := by omega
          rw [hs, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · have hs : 2 + ℓ.val * (2 * m) + j.val - 2 = j.val + ℓ.val * (2 * m) := by omega
          rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem multiLobe_single_lobe_hub_card (r m : ℕ) (hm : 2 ≤ m) (ℓ : ℕ) (hℓ : ℓ < r) :
    (Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
      2 ≤ v.val ∧ (v.val - 2) / (2 * m) = ℓ ∧ (v.val - 2) % (2 * m) < m)).card = m := by
  let S := Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
    2 ≤ v.val ∧ (v.val - 2) / (2 * m) = ℓ ∧ (v.val - 2) % (2 * m) < m)
  have hbij : S.card = (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun (v : Fin (2 + r * (2 * m))) (hv : v ∈ S) =>
        ⟨(v.val - 2) % (2 * m), (Finset.mem_filter.mp hv).2.2.2⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hr' : (x.val - 2) % (2 * m) = (y.val - 2) % (2 * m) := congrArg Fin.val h
      have hq : (x.val - 2) / (2 * m) = (y.val - 2) / (2 * m) := hx'.2.1.trans hy'.2.1.symm
      have hx_dm := Nat.div_add_mod (x.val - 2) (2 * m)
      have hy_dm := Nat.div_add_mod (y.val - 2) (2 * m)
      rw [hq, hr'] at hx_dm
      exact Fin.ext (by omega)
    · intro j _
      have hlt : 2 + ℓ * (2 * m) + j.val < 2 + r * (2 * m) := by
        have h1 : (ℓ + 1) * (2 * m) ≤ r * (2 * m) := Nat.mul_le_mul_right (2 * m) (by omega)
        have h2 : ℓ * (2 * m) + 2 * m = (ℓ + 1) * (2 * m) := by ring
        omega
      refine ⟨⟨2 + ℓ * (2 * m) + j.val, hlt⟩, ?_, Fin.ext ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_, ?_⟩
        · dsimp only
          have hs : 2 + ℓ * (2 * m) + j.val - 2 = j.val + ℓ * (2 * m) := by omega
          rw [hs, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · dsimp only
          have hs : 2 + ℓ * (2 * m) + j.val - 2 = j.val + ℓ * (2 * m) := by omega
          rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          exact j.isLt
      · dsimp only
        have hs : 2 + ℓ * (2 * m) + j.val - 2 = j.val + ℓ * (2 * m) := by omega
        rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hbij, Finset.card_fin]

private theorem multiLobe_single_lobe_card (r m : ℕ) (hm : 2 ≤ m) (ℓ : ℕ) (hℓ : ℓ < r) :
    (Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
      2 ≤ v.val ∧ (v.val - 2) / (2 * m) = ℓ)).card = 2 * m := by
  let S := Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
    2 ≤ v.val ∧ (v.val - 2) / (2 * m) = ℓ)
  have hbij : S.card = (Finset.univ : Finset (Fin (2 * m))).card := by
    refine Finset.card_bij
      (fun (v : Fin (2 + r * (2 * m))) _ => ⟨(v.val - 2) % (2 * m), Nat.mod_lt _ (by omega)⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hr' : (x.val - 2) % (2 * m) = (y.val - 2) % (2 * m) := congrArg Fin.val h
      have hq : (x.val - 2) / (2 * m) = (y.val - 2) / (2 * m) := hx'.2.trans hy'.2.symm
      have hx_dm := Nat.div_add_mod (x.val - 2) (2 * m)
      have hy_dm := Nat.div_add_mod (y.val - 2) (2 * m)
      rw [hq, hr'] at hx_dm
      exact Fin.ext (by omega)
    · intro j _
      have hlt : 2 + ℓ * (2 * m) + j.val < 2 + r * (2 * m) := by
        have h1 : (ℓ + 1) * (2 * m) ≤ r * (2 * m) := Nat.mul_le_mul_right (2 * m) (by omega)
        have h2 : ℓ * (2 * m) + 2 * m = (ℓ + 1) * (2 * m) := by ring
        omega
      refine ⟨⟨2 + ℓ * (2 * m) + j.val, hlt⟩, ?_, Fin.ext ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        dsimp only
        have hs : 2 + ℓ * (2 * m) + j.val - 2 = j.val + ℓ * (2 * m) := by omega
        rw [hs, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      · dsimp only
        have hs : 2 + ℓ * (2 * m) + j.val - 2 = j.val + ℓ * (2 * m) := by omega
        rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  rw [hbij, Finset.card_fin]

private theorem multiLobe_path_le_2m (r m : ℕ) (hr : 1 ≤ r) (hm : 2 ≤ m)
    (p : (multiLobeLiNingGraph r m).Walk ⟨0, by nlinarith⟩ ⟨1, by nlinarith⟩) (hp : p.IsPath) :
    p.length ≤ 2 * m := by
  have h0N : 0 < 2 + r * (2 * m) := by nlinarith
  have h1N : 1 < 2 + r * (2 * m) := by nlinarith
  cases p with
  | @cons _ b _ h0b rest =>
    have hnodup : ((⟨0, h0N⟩ : Fin (2 + r * (2 * m))) :: rest.support).Nodup := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons] at hnd
      exact hnd
    have h0_not : (⟨0, h0N⟩ : Fin (2 + r * (2 * m))) ∉ rest.support := (List.nodup_cons.mp hnodup).1
    have hrest_path : rest.IsPath := hp.of_cons
    have hb_ge2 : 2 ≤ b.val := by
      rcases h0b.2 with h1 | h2 | h3
      · exact h1.2.1
      · exfalso; have := h2.2.1; dsimp only at this; omega
      · exfalso; have := h3.1; dsimp only at this; omega
    set ℓ := (b.val - 2) / (2 * m)
    have hℓ_lt : ℓ < r := lobe_div_lt r m hr hm b
    have hstay_aux : ∀ {u w_end : Fin (2 + r * (2 * m))} (q : (multiLobeLiNingGraph r m).Walk u w_end),
        w_end = ⟨1, h1N⟩ → q.IsPath → (⟨0, h0N⟩ : Fin (2 + r * (2 * m))) ∉ q.support →
        (2 ≤ u.val ∧ (u.val - 2) / (2 * m) = ℓ) →
        ∀ w ∈ q.support, w.val = 1 ∨ (2 ≤ w.val ∧ (w.val - 2) / (2 * m) = ℓ) := by
      intro u w_end q
      induction q with
      | nil =>
        intro hend _ _ hu
        exfalso; have := hu.1; subst hend; dsimp only at this; omega
      | @cons a b' c hab' rest' ih' =>
        intro hend hq hq0 hu w hw
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw_rest
        · exact Or.inr hu
        · have hb'0 : b'.val ≠ 0 := by
            intro h0
            apply hq0
            have : b' = ⟨0, h0N⟩ := Fin.ext h0
            rw [SimpleGraph.Walk.support_cons, List.mem_cons]
            exact Or.inr (this ▸ SimpleGraph.Walk.start_mem_support rest')
          by_cases hb'1 : b'.val = 1
          · have hb'eq : b' = c := by rw [hend]; exact Fin.ext hb'1
            subst hb'eq
            have hnil : rest' = SimpleGraph.Walk.nil := by
              cases rest' with
              | nil => rfl
              | cons _ rest'' =>
                have hm1 : b' ∈ rest''.support := SimpleGraph.Walk.end_mem_support rest''
                have hnd := hq.of_cons.support_nodup
                rw [SimpleGraph.Walk.support_cons] at hnd
                exact absurd hm1 (List.nodup_cons.mp hnd).1
            subst hnil
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw_rest
            exact Or.inl (by rw [hw_rest, hb'1])
          · have hb'_lobe : 2 ≤ b'.val ∧ (b'.val - 2) / (2 * m) = ℓ := by
              rcases hab'.2 with h1 | h2 | h3
              · omega
              · omega
              · exact ⟨h3.2.1, h3.2.2.1.symm.trans hu.2⟩
            exact ih' hend hq.of_cons
              (fun h => hq0 (SimpleGraph.Walk.support_cons hab' rest' ▸ List.mem_cons_of_mem a h))
              hb'_lobe w hw_rest
    have hstay_rest := hstay_aux rest rfl hrest_path h0_not ⟨hb_ge2, rfl⟩
    let isHub : Fin (2 + r * (2 * m)) → Prop := fun v => 2 ≤ v.val ∧ (v.val - 2) % (2 * m) < m
    have hindep : ∀ x y : Fin (2 + r * (2 * m)),
        (multiLobeLiNingGraph r m).Adj x y → ¬ isHub x → ¬ ¬ isHub y := by
      intro x y hxy hx hy
      dsimp only [isHub] at hx hy
      rcases hxy.2 with h1 | h2 | h3
      · exact hy h1.2
      · exact hx h2.2
      · rcases h3.2.2.2 with hxl | hyl
        · exact hx ⟨h3.1, hxl⟩
        · exact hy ⟨h3.2.1, hyl⟩
    have hle := path_indep_count_le_hub_add_one_local
      (SimpleGraph.Walk.cons h0b rest) hp (fun v => ¬ isHub v) hindep
    have hhub_sub : (SimpleGraph.Walk.cons h0b rest).support.toFinset.filter (fun v => ¬ ¬ isHub v) ⊆
        Finset.univ.filter (fun v : Fin (2 + r * (2 * m)) =>
          2 ≤ v.val ∧ (v.val - 2) / (2 * m) = ℓ ∧ (v.val - 2) % (2 * m) < m) := by
      intro v hv
      have hv' := Finset.mem_filter.mp hv
      have hhub : isHub v := not_not.mp hv'.2
      have hmem := List.mem_toFinset.mp hv'.1
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmr
      · exfalso; have := hhub.1; dsimp only at this; omega
      · rcases hstay_rest v hmr with hv1 | ⟨_, hvℓ⟩
        · exfalso; have := hhub.1; omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hhub.1, hvℓ, hhub.2⟩
    have hhub_le : ((SimpleGraph.Walk.cons h0b rest).support.toFinset.filter (fun v => ¬ ¬ isHub v)).card ≤ m :=
      le_trans (Finset.card_le_card hhub_sub) (le_of_eq (multiLobe_single_lobe_hub_card r m hm ℓ hℓ_lt))
    have hsplit : ((SimpleGraph.Walk.cons h0b rest).support.toFinset.filter (fun v => ¬ isHub v)).card +
        ((SimpleGraph.Walk.cons h0b rest).support.toFinset.filter (fun v => ¬ ¬ isHub v)).card =
        (SimpleGraph.Walk.cons h0b rest).support.toFinset.card :=
      Finset.card_filter_add_card_filter_not _
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support] at hsplit
    omega

private theorem evenLiNing_path_le_2m_sub_1 (m : ℕ) (hm : 3 ≤ m)
    (x y : Fin (2 * m + 1)) (p : (evenLiNingGraph m).Walk x y) (hp : p.IsPath) :
    p.length ≤ 2 * m - 1 := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hlen : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  let I : Fin (2 * m + 1) → Prop := fun v => m - 1 ≤ v.val
  let T : Finset (Fin p.support.length) :=
    Finset.univ.filter (fun i : Fin p.support.length => i.val < p.length ∧ I (p.support.get i))
  let T_hub : Finset (Fin p.support.length) :=
    T.filter (fun i => ¬ I (p.support.get ⟨min (i.val + 1) p.length, by omega⟩))
  let T_k2 : Finset (Fin p.support.length) :=
    T.filter (fun i => I (p.support.get ⟨min (i.val + 1) p.length, by omega⟩))
  have hT_split : T.card = T_hub.card + T_k2.card := by
    have h := (Finset.card_filter_add_card_filter_not (s := T)
      (p := fun i : Fin p.support.length => ¬ I (p.support.get ⟨min (i.val + 1) p.length, by omega⟩))).symm
    simpa [T_hub, T_k2, not_not] using h
  have hcard_I : (p.support.toFinset.filter I).card ≤ T.card + 1 := by
    let allI : Finset (Fin p.support.length) :=
      Finset.univ.filter (fun i : Fin p.support.length => I (p.support.get i))
    have hallI_eq : allI.card = (p.support.toFinset.filter I).card := by
      refine Finset.card_bij (fun i _ => p.support.get i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem p.support i),
          (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ hij; exact (List.nodup_iff_injective_get.mp hnodup) hij
      · intro v hv
        have hv' := Finset.mem_filter.mp hv
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv'.1)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv'.2⟩, rfl⟩
    rw [← hallI_eq]
    have hsub : allI ⊆ insert ⟨p.length, by omega⟩ T := by
      intro i hi
      rw [Finset.mem_insert]
      by_cases hlt : i.val < p.length
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt, (Finset.mem_filter.mp hi).2⟩)
      · left; exact Fin.ext (by dsimp only; have := i.isLt; omega)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hThub_le : T_hub.card ≤ (p.support.toFinset.filter (fun v => ¬ I v)).card := by
    let g : Fin p.support.length → Fin (2 * m + 1) :=
      fun i => p.support.get ⟨min (i.val + 1) p.length, by omega⟩
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · intro i hi
      have hi2 := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.get_mem p.support _), hi2.2⟩
    · intro i hi j hj hij
      have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1
      have hj1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.1
      have hidx := (List.nodup_iff_injective_get.mp hnodup) hij
      have hval := congrArg Fin.val hidx
      dsimp only at hval
      exact Fin.ext (by omega)
  have hTk2_le : T_k2.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    have hiT := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have hjT := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hiN := (Finset.mem_filter.mp hi).2
    have hjN := (Finset.mem_filter.mp hj).2
    have hadj_i : (evenLiNingGraph m).Adj (p.support.get i) (p.support.get ⟨i.val + 1, by omega⟩) := by
      have h0 : p.support.get i = p.getVert i.val :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
      have h1 : p.support.get ⟨i.val + 1, by omega⟩ = p.getVert (i.val + 1) :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
      rw [h0, h1]; exact SimpleGraph.Walk.adj_getVert_succ p hiT.1
    have hadj_j : (evenLiNingGraph m).Adj (p.support.get j) (p.support.get ⟨j.val + 1, by omega⟩) := by
      have h0 : p.support.get j = p.getVert j.val :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
      have h1 : p.support.get ⟨j.val + 1, by omega⟩ = p.getVert (j.val + 1) :=
        (SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)).symm
      rw [h0, h1]; exact SimpleGraph.Walk.adj_getVert_succ p hjT.1
    have hiN' : m - 1 ≤ (p.support.get ⟨i.val + 1, by omega⟩).val := by
      have heq : (⟨min (i.val + 1) p.length, by omega⟩ : Fin p.support.length) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at hiN
    have hjN' : m - 1 ≤ (p.support.get ⟨j.val + 1, by omega⟩).val := by
      have heq : (⟨min (j.val + 1) p.length, by omega⟩ : Fin p.support.length) = ⟨j.val + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [heq] at hjN
    have hi_pair : ((p.support.get i).val = m - 1 ∧ (p.support.get ⟨i.val + 1, by omega⟩).val = m) ∨
        ((p.support.get i).val = m ∧ (p.support.get ⟨i.val + 1, by omega⟩).val = m - 1) := by
      rcases hadj_i.2 with h1 | h2 | h3 | h4
      · exfalso; exact absurd h1 (by have := hiT.2; dsimp only [I] at this; omega)
      · exfalso; omega
      · exact Or.inl h3
      · exact Or.inr h4
    have hj_pair : ((p.support.get j).val = m - 1 ∧ (p.support.get ⟨j.val + 1, by omega⟩).val = m) ∨
        ((p.support.get j).val = m ∧ (p.support.get ⟨j.val + 1, by omega⟩).val = m - 1) := by
      rcases hadj_j.2 with h1 | h2 | h3 | h4
      · exfalso; exact absurd h1 (by have := hjT.2; dsimp only [I] at this; omega)
      · exfalso; omega
      · exact Or.inl h3
      · exact Or.inr h4
    have hinj := List.nodup_iff_injective_get.mp hnodup
    rcases hi_pair with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hj_pair with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
    · exact hinj (Fin.ext (hi1.trans hj1.symm))
    · have h1 := hinj (Fin.ext (hi1.trans hj2.symm))
      have h2 := hinj (Fin.ext (hi2.trans hj1.symm))
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2; omega
    · have h1 := hinj (Fin.ext (hi1.trans hj2.symm))
      have h2 := hinj (Fin.ext (hi2.trans hj1.symm))
      have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      dsimp only at hv1 hv2; omega
    · exact hinj (Fin.ext (hi1.trans hj1.symm))
  have hhub_card : (Finset.univ.filter (fun v : Fin (2 * m + 1) => v.val < m - 1)).card = m - 1 := by
    refine (Finset.card_bij
      (fun (w : Fin (2 * m + 1)) (hw : w ∈ Finset.univ.filter (fun v : Fin (2 * m + 1) => v.val < m - 1)) =>
        (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin (m - 1))) ?_ ?_ ?_).trans (Finset.card_fin (m - 1))
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
  have hhub_le : (p.support.toFinset.filter (fun v => ¬ I v)).card ≤ m - 1 := by
    have hsub : p.support.toFinset.filter (fun v => ¬ I v) ⊆
        Finset.univ.filter (fun v : Fin (2 * m + 1) => v.val < m - 1) := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        by have := (Finset.mem_filter.mp hv).2; dsimp only [I] at this; omega⟩
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hhub_card)
  have hsplit : (p.support.toFinset.filter I).card +
      (p.support.toFinset.filter (fun v => ¬ I v)).card = p.support.toFinset.card :=
    Finset.card_filter_add_card_filter_not _
  rw [List.toFinset_card_of_nodup hnodup, hlen] at hsplit
  omega

private lemma e2star_no_len4_mid (v1 v2 v3 : Fin 5)
    (h1 : v1 ≠ 3) (h2 : v2 ≠ 3) (h3 : v3 ≠ 3)
    (h4 : v1 ≠ 4) (h5 : v2 ≠ 4) (h6 : v3 ≠ 4)
    (h7 : v1 ≠ v2) (h8 : v2 ≠ v3) (h9 : v1 ≠ v3)
    (e1 : evenK4LiNingGraph.Adj v1 v2)
    (e2 : evenK4LiNingGraph.Adj v2 v3)
    (e3 : evenK4LiNingGraph.Adj v3 4) : False := by
  revert v1 v2 v3 h1 h2 h3 h4 h5 h6 h7 h8 h9 e1 e2 e3
  decide

/-! ### Main Theorem 18 (`MC-3`, Repaired Theorem 7) -/

/-- Theorem 18 (`MC-3`, repaired Theorem 7): Complete Tier-`V1` `SimpleGraph` verification of all
three repaired Li–Ning (2021) Theorem 1.1 sharpness families (`M(r, m)`, `E_m`, `E_2^*`). -/
theorem li_ning_multilobe_and_even_k_sharpness_families :
    (∀ (r m : ℕ) (_hr : 1 ≤ r) (_hm : 2 ≤ m),
      let G := multiLobeLiNingGraph r m
      2 * m + 1 < 2 + r * (2 * m) ∧
      (∀ z : Fin (2 + r * (2 * m)), (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Connected) ∧
      (∀ v : Fin (2 + r * (2 * m)),
        (v.val < 2 → G.degree v = r * m) ∧
        (2 ≤ v.val ∧ (v.val - 2) % (2 * m) < m → G.degree v = 2 * m + 1) ∧
        (2 ≤ v.val ∧ m ≤ (v.val - 2) % (2 * m) → G.degree v = m)) ∧
      (∀ x y : Fin (2 + r * (2 * m)), x.val = 0 → y.val = 1 →
        (Finset.univ.filter (fun z : Fin (2 + r * (2 * m)) =>
          z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z)).card = r * m ∧
        (∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m))) ∧
    (∀ (m : ℕ) (_hm : 3 ≤ m),
      let G := evenLiNingGraph m
      (∀ z : Fin (2 * m + 1), (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Connected) ∧
      (∀ v : Fin (2 * m + 1),
        (v.val < m - 1 → G.degree v = 2 * m) ∧
        ((v.val = m - 1 ∨ v.val = m) → G.degree v = m) ∧
        (m + 1 ≤ v.val → G.degree v = m - 1)) ∧
      (∀ x y : Fin (2 * m + 1), x.val = m + 1 → y.val = m + 2 →
        (Finset.univ.filter (fun z : Fin (2 * m + 1) =>
          z ≠ x ∧ z ≠ y ∧ 2 * m ≤ G.degree z)).card = m - 1 ∧
        (∀ p : G.Walk x y, p.IsPath → p.length ≤ 2 * m - 1))) ∧
    ((∀ z : Fin 5, (evenK4LiNingGraph.induce {v : Fin 5 | v ≠ z}).Connected) ∧
     (Finset.univ.filter (fun z : Fin 5 =>
       z ≠ 3 ∧ z ≠ 4 ∧ 4 ≤ evenK4LiNingGraph.degree z)).card = 1 ∧
     (∃ p : evenK4LiNingGraph.Walk 3 4, p.IsPath ∧ p.length = 3) ∧
     (∀ p : evenK4LiNingGraph.Walk 3 4, p.IsPath → p.length ≤ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: M(r, m)
    intro r m hr hm
    let G := multiLobeLiNingGraph r m
    let x : Fin (2 + r * (2 * m)) := ⟨0, by nlinarith⟩
    let y : Fin (2 + r * (2 * m)) := ⟨1, by nlinarith⟩
    have hfeas : 2 * m + 1 < 2 + r * (2 * m) := by nlinarith
    have h2conn : ∀ z : Fin (2 + r * (2 * m)),
        (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Connected := by
      intro z
      let term : Fin (2 + r * (2 * m)) :=
        if z.val = 0 then ⟨1, by nlinarith⟩ else ⟨0, by nlinarith⟩
      have hterm_ne : term ≠ z := by
        dsimp only [term]; split_ifs with h
        · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have hterm_lt2 : term.val < 2 := by dsimp only [term]; split_ifs <;> dsimp only <;> omega
      have : Nonempty {v : Fin (2 + r * (2 * m)) | v ≠ z} := ⟨⟨term, hterm_ne⟩⟩
      have hreach_term : ∀ a : {v : Fin (2 + r * (2 * m)) | v ≠ z},
          (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Reachable a ⟨term, hterm_ne⟩ := by
        intro ⟨a, ha⟩
        by_cases ha_eq : a = term
        · have : (⟨a, ha⟩ : {v : Fin (2 + r * (2 * m)) | v ≠ z}) = ⟨term, hterm_ne⟩ := Subtype.ext ha_eq
          rw [this]
        · by_cases ha2 : a.val < 2
          · let h0 : Fin (2 + r * (2 * m)) :=
              if z.val = 2 then ⟨3, by nlinarith⟩ else ⟨2, by nlinarith⟩
            have hh0_ne : h0 ≠ z := by
              dsimp only [h0]; split_ifs with hz2
              · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
            have hh0_hub : 2 ≤ h0.val ∧ (h0.val - 2) % (2 * m) < m := by
              dsimp only [h0]; split_ifs
              · refine ⟨by dsimp only; omega, ?_⟩
                dsimp only; rw [show 3 - 2 = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
              · refine ⟨by dsimp only; omega, ?_⟩
                dsimp only; rw [show 2 - 2 = 0 from rfl, Nat.zero_mod]; omega
            have ha_h0_g : G.Adj a h0 :=
              ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl ⟨ha2, hh0_hub⟩⟩
            have hh0_t_g : G.Adj h0 term :=
              ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr (Or.inl ⟨hterm_lt2, hh0_hub⟩)⟩
            have ha_h0 : (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Adj ⟨a, ha⟩ ⟨h0, hh0_ne⟩ := ha_h0_g
            have hh0_t : (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Adj ⟨h0, hh0_ne⟩ ⟨term, hterm_ne⟩ := hh0_t_g
            exact ha_h0.reachable.trans hh0_t.reachable
          · by_cases ha_hub : (a.val - 2) % (2 * m) < m
            · have ha_t_g : G.Adj a term :=
                ⟨ha_eq, Or.inr (Or.inl ⟨hterm_lt2, by omega, ha_hub⟩)⟩
              have ha_t : (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Adj ⟨a, ha⟩ ⟨term, hterm_ne⟩ := ha_t_g
              exact ha_t.reachable
            · set ℓ := (a.val - 2) / (2 * m)
              have hℓ_lt : ℓ < r := lobe_div_lt r m hr hm a
              have hbase0 : 2 + ℓ * (2 * m) < 2 + r * (2 * m) := by
                have h1 : (ℓ + 1) * (2 * m) ≤ r * (2 * m) := Nat.mul_le_mul_right (2 * m) (by omega)
                have h2 : ℓ * (2 * m) + 2 * m = (ℓ + 1) * (2 * m) := by ring
                omega
              have hbase1 : 2 + ℓ * (2 * m) + 1 < 2 + r * (2 * m) := by
                have h1 : (ℓ + 1) * (2 * m) ≤ r * (2 * m) := Nat.mul_le_mul_right (2 * m) (by omega)
                have h2 : ℓ * (2 * m) + 2 * m = (ℓ + 1) * (2 * m) := by ring
                omega
              let hℓ : Fin (2 + r * (2 * m)) :=
                if z.val = 2 + ℓ * (2 * m) then ⟨2 + ℓ * (2 * m) + 1, hbase1⟩
                else ⟨2 + ℓ * (2 * m), hbase0⟩
              have hh_ne : hℓ ≠ z := by
                dsimp only [hℓ]; split_ifs with hz
                · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
                · intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
              have hh_lobe : 2 ≤ hℓ.val ∧ (hℓ.val - 2) / (2 * m) = ℓ ∧ (hℓ.val - 2) % (2 * m) < m := by
                dsimp only [hℓ]; split_ifs
                · have hs : 2 + ℓ * (2 * m) + 1 - 2 = 1 + ℓ * (2 * m) := by omega
                  refine ⟨by dsimp only; omega, ?_, ?_⟩ <;> dsimp only
                  · rw [hs, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
                  · rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
                · have hs : 2 + ℓ * (2 * m) - 2 = 0 + ℓ * (2 * m) := by omega
                  refine ⟨by dsimp only; omega, ?_, ?_⟩ <;> dsimp only
                  · rw [hs, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
                  · rw [hs, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
              have ha_hh_g : G.Adj a hℓ :=
                ⟨fun heq => by rw [heq] at ha_hub; exact ha_hub hh_lobe.2.2,
                  Or.inr (Or.inr ⟨by omega, hh_lobe.1, hh_lobe.2.1.symm, Or.inr hh_lobe.2.2⟩)⟩
              have hh_t_g : G.Adj hℓ term :=
                ⟨fun heq => by have := congrArg Fin.val heq; omega,
                  Or.inr (Or.inl ⟨hterm_lt2, hh_lobe.1, hh_lobe.2.2⟩)⟩
              have ha_hh : (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Adj ⟨a, ha⟩ ⟨hℓ, hh_ne⟩ := ha_hh_g
              have hh_t : (G.induce {v : Fin (2 + r * (2 * m)) | v ≠ z}).Adj ⟨hℓ, hh_ne⟩ ⟨term, hterm_ne⟩ := hh_t_g
              exact ha_hh.reachable.trans hh_t.reachable
      exact ⟨fun a b => (hreach_term a).trans (hreach_term b).symm⟩
    have hdeg : ∀ v : Fin (2 + r * (2 * m)),
        (v.val < 2 → G.degree v = r * m) ∧
        (2 ≤ v.val ∧ (v.val - 2) % (2 * m) < m → G.degree v = 2 * m + 1) ∧
        (2 ≤ v.val ∧ m ≤ (v.val - 2) % (2 * m) → G.degree v = m) := by
      intro v
      refine ⟨?_, ?_, ?_⟩
      · intro hv
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : G.neighborFinset v = Finset.univ.filter (fun w : Fin (2 + r * (2 * m)) =>
            2 ≤ w.val ∧ (w.val - 2) % (2 * m) < m) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [G, multiLobeLiNingGraph]
          constructor
          · rintro ⟨_, h1 | h2 | h3⟩
            · exact h1.2
            · omega
            · omega
          · intro hw
            exact ⟨fun h => by subst h; omega, Or.inl ⟨hv, hw⟩⟩
        rw [hnb, multiLobe_hub_card r m hr hm]
      · rintro ⟨hv2, hvh⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        set ℓ := (v.val - 2) / (2 * m)
        have hℓ_lt : ℓ < r := lobe_div_lt r m hr hm v
        let L := Finset.univ.filter (fun w : Fin (2 + r * (2 * m)) =>
          2 ≤ w.val ∧ (w.val - 2) / (2 * m) = ℓ)
        have hnb : G.neighborFinset v = insert x (insert y (L.erase v)) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            L, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [G, multiLobeLiNingGraph, x, y]
          constructor
          · rintro ⟨hne, h1 | h2 | h3⟩
            · omega
            · by_cases hw0 : w.val = 0
              · exact Or.inl (Fin.ext hw0)
              · exact Or.inr (Or.inl (Fin.ext (by dsimp only; omega)))
            · exact Or.inr (Or.inr ⟨hne.symm, h3.2.1, h3.2.2.1.symm⟩)
          · rintro (rfl | rfl | ⟨hne, hw2, hwℓ⟩)
            · exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                Or.inr (Or.inl ⟨by dsimp only; omega, hv2, hvh⟩)⟩
            · exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                Or.inr (Or.inl ⟨by dsimp only; omega, hv2, hvh⟩)⟩
            · exact ⟨hne.symm, Or.inr (Or.inr ⟨hv2, hw2, hwℓ.symm, Or.inl hvh⟩)⟩
        have hv_mem : v ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2, rfl⟩
        have hy_not : y ∉ L.erase v := by
          simp only [Finset.mem_erase, L, Finset.mem_filter, Finset.mem_univ, true_and, y]; omega
        have hx_not : x ∉ insert y (L.erase v) := by
          simp only [Finset.mem_insert, Finset.mem_erase, L, Finset.mem_filter, Finset.mem_univ,
            true_and, x, y, not_or]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega, by omega⟩
        rw [hnb, Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
          Finset.card_erase_of_mem hv_mem, multiLobe_single_lobe_card r m hm ℓ hℓ_lt]
        omega
      · rintro ⟨hv2, hvl⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        set ℓ := (v.val - 2) / (2 * m)
        have hℓ_lt : ℓ < r := lobe_div_lt r m hr hm v
        have hnb : G.neighborFinset v = Finset.univ.filter (fun w : Fin (2 + r * (2 * m)) =>
            2 ≤ w.val ∧ (w.val - 2) / (2 * m) = ℓ ∧ (w.val - 2) % (2 * m) < m) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [G, multiLobeLiNingGraph]
          constructor
          · rintro ⟨_, h1 | h2 | h3⟩
            · omega
            · omega
            · rcases h3.2.2.2 with hvh | hwh
              · omega
              · exact ⟨h3.2.1, h3.2.2.1.symm, hwh⟩
          · rintro ⟨hw2, hwℓ, hwh⟩
            exact ⟨fun h => by subst h; omega, Or.inr (Or.inr ⟨hv2, hw2, hwℓ.symm, Or.inr hwh⟩)⟩
        rw [hnb, multiLobe_single_lobe_hub_card r m hm ℓ hℓ_lt]
    have hcount : (Finset.univ.filter (fun z : Fin (2 + r * (2 * m)) =>
        z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z)).card = r * m := by
      have hfeq : (Finset.univ.filter (fun z : Fin (2 + r * (2 * m)) =>
          z ≠ x ∧ z ≠ y ∧ 2 * m + 1 ≤ G.degree z)) =
          Finset.univ.filter (fun z : Fin (2 + r * (2 * m)) =>
            2 ≤ z.val ∧ (z.val - 2) % (2 * m) < m) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzx, hzy, hdz⟩
          have hz2 : 2 ≤ z.val := by
            by_contra hlt
            by_cases hz0 : z.val = 0
            · exact hzx (Fin.ext (by dsimp only [x]; omega))
            · exact hzy (Fin.ext (by dsimp only [y]; omega))
          refine ⟨hz2, ?_⟩
          by_contra hge
          have hd := (hdeg z).2.2 ⟨hz2, by omega⟩
          omega
        · rintro ⟨hz2, hzh⟩
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp only [x] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only [y] at this; omega, ?_⟩
          rw [(hdeg z).2.1 ⟨hz2, hzh⟩]
      rw [hfeq, multiLobe_hub_card r m hr hm]
    refine ⟨hfeas, h2conn, hdeg, fun x' y' hx' hy' => ?_⟩
    have hx_eq : x' = x := Fin.ext hx'
    have hy_eq : y' = y := Fin.ext hy'
    subst hx_eq; subst hy_eq
    exact ⟨hcount, multiLobe_path_le_2m r m hr hm⟩
  · -- Part 2: E_m (even k = 2*m >= 6)
    intro m hm
    let G := evenLiNingGraph m
    let x : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
    let y : Fin (2 * m + 1) := ⟨m + 2, by omega⟩
    have h2conn : ∀ z : Fin (2 * m + 1), (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Connected := by
      intro z
      let hub : Fin (2 * m + 1) := if z.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hhub_ne : hub ≠ z := by
        dsimp only [hub]; split_ifs with hz0
        · intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hhub_lt : hub.val < m - 1 := by dsimp only [hub]; split_ifs <;> dsimp only <;> omega
      have : Nonempty {v : Fin (2 * m + 1) | v ≠ z} := ⟨⟨hub, hhub_ne⟩⟩
      refine ⟨fun a b => ?_⟩
      have ha : (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Reachable a ⟨hub, hhub_ne⟩ := by
        by_cases h : a = ⟨hub, hhub_ne⟩
        · rw [h]
        · have hadj : (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Adj a ⟨hub, hhub_ne⟩ :=
            ⟨fun heq => h (Subtype.ext heq), Or.inr (Or.inl hhub_lt)⟩
          exact hadj.reachable
      have hb : (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Reachable ⟨hub, hhub_ne⟩ b := by
        by_cases h : ⟨hub, hhub_ne⟩ = b
        · rw [h]
        · have hadj : (G.induce {v : Fin (2 * m + 1) | v ≠ z}).Adj ⟨hub, hhub_ne⟩ b :=
            ⟨fun heq => h (Subtype.ext heq), Or.inl hhub_lt⟩
          exact hadj.reachable
      exact ha.trans hb
    have hhub_card : (Finset.univ.filter (fun w : Fin (2 * m + 1) => w.val < m - 1)).card = m - 1 := by
      refine (Finset.card_bij
        (fun (w : Fin (2 * m + 1)) (hw : w ∈ Finset.univ.filter (fun v : Fin (2 * m + 1) => v.val < m - 1)) =>
          (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin (m - 1))) ?_ ?_ ?_).trans (Finset.card_fin (m - 1))
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
    have hdeg : ∀ v : Fin (2 * m + 1),
        (v.val < m - 1 → G.degree v = 2 * m) ∧
        ((v.val = m - 1 ∨ v.val = m) → G.degree v = m) ∧
        (m + 1 ≤ v.val → G.degree v = m - 1) := by
      intro v
      refine ⟨?_, ?_, ?_⟩
      · intro hv
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : G.neighborFinset v = Finset.univ.erase v := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
          dsimp only [G, evenLiNingGraph]
          exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hv⟩⟩
        rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]; omega
      · intro hv
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let partner : Fin (2 * m + 1) := if v.val = m - 1 then ⟨m, by omega⟩ else ⟨m - 1, by omega⟩
        let H := Finset.univ.filter (fun w : Fin (2 * m + 1) => w.val < m - 1)
        have hnb : G.neighborFinset v = insert partner H := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, H, Finset.mem_filter,
            Finset.mem_univ, true_and]
          dsimp only [G, evenLiNingGraph, partner]
          rcases hv with hv1 | hv2
          · rw [ite_eq_left hv1]
            constructor
            · rintro ⟨_, h1 | h2 | h3 | h4⟩
              · omega
              · exact Or.inr h2
              · exact Or.inl (Fin.ext h3.2)
              · omega
            · rintro (rfl | hw)
              · exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                  Or.inr (Or.inr (Or.inl ⟨hv1, rfl⟩))⟩
              · exact ⟨fun h => by subst h; omega, Or.inr (Or.inl hw)⟩
          · rw [ite_eq_right (by omega : v.val ≠ m - 1)]
            constructor
            · rintro ⟨_, h1 | h2 | h3 | h4⟩
              · omega
              · exact Or.inr h2
              · omega
              · exact Or.inl (Fin.ext h4.2)
            · rintro (rfl | hw)
              · exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
                  Or.inr (Or.inr (Or.inr ⟨hv2, rfl⟩))⟩
              · exact ⟨fun h => by subst h; omega, Or.inr (Or.inl hw)⟩
        have hp_not : partner ∉ H := by
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, partner]
          split_ifs <;> dsimp only <;> omega
        rw [hnb, Finset.card_insert_of_notMem hp_not, hhub_card]; omega
      · intro hv
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : G.neighborFinset v = Finset.univ.filter (fun w : Fin (2 * m + 1) => w.val < m - 1) := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [G, evenLiNingGraph]
          constructor
          · rintro ⟨_, h1 | h2 | h3 | h4⟩
            · omega
            · exact h2
            · omega
            · omega
          · intro hw; exact ⟨fun h => by subst h; omega, Or.inr (Or.inl hw)⟩
        rw [hnb, hhub_card]
    have hcount : (Finset.univ.filter (fun z : Fin (2 * m + 1) =>
        z ≠ x ∧ z ≠ y ∧ 2 * m ≤ G.degree z)).card = m - 1 := by
      have hfeq : (Finset.univ.filter (fun z : Fin (2 * m + 1) =>
          z ≠ x ∧ z ≠ y ∧ 2 * m ≤ G.degree z)) =
          Finset.univ.filter (fun z : Fin (2 * m + 1) => z.val < m - 1) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hdz⟩
          by_contra hge
          by_cases hk2 : z.val = m - 1 ∨ z.val = m
          · have := (hdeg z).2.1 hk2; omega
          · have := (hdeg z).2.2 (by omega); omega
        · intro hz
          refine ⟨fun h => by have := congrArg Fin.val h; dsimp only [x] at this; omega,
            fun h => by have := congrArg Fin.val h; dsimp only [y] at this; omega, ?_⟩
          rw [(hdeg z).1 hz]
      rw [hfeq, hhub_card]
    refine ⟨h2conn, hdeg, fun x' y' hx' hy' => ?_⟩
    have hx_eq : x' = x := Fin.ext hx'
    have hy_eq : y' = y := Fin.ext hy'
    subst hx_eq; subst hy_eq
    exact ⟨hcount, evenLiNing_path_le_2m_sub_1 m hm x y⟩
  · -- Part 3: E_2^* (even k = 4 on Fin 5)
    have h2conn : ∀ z : Fin 5, (evenK4LiNingGraph.induce {v : Fin 5 | v ≠ z}).Connected :=
      fin5_2conn_from_bfs evenK4LiNingGraph (by decide)
    have hex3 : ∃ p : evenK4LiNingGraph.Walk 3 4, p.IsPath ∧ p.length = 3 := by
      let p : evenK4LiNingGraph.Walk 3 4 :=
        SimpleGraph.Walk.cons (by decide : evenK4LiNingGraph.Adj 3 1) <|
        SimpleGraph.Walk.cons (by decide : evenK4LiNingGraph.Adj 1 0) <|
        SimpleGraph.Walk.cons (by decide : evenK4LiNingGraph.Adj 0 4) SimpleGraph.Walk.nil
      exact ⟨p, SimpleGraph.Walk.IsPath.mk' (by decide), rfl⟩
    have hle3 : ∀ p : evenK4LiNingGraph.Walk 3 4, p.IsPath → p.length ≤ 3 := by
      intro p hp
      have hcard_p : p.support.toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
      by_contra hgt
      have h5 : p.support.toFinset.card = 5 := by
        have hle5 : p.support.toFinset.card ≤ 5 := by
          simpa using Finset.card_le_univ p.support.toFinset
        omega
      have hplen : p.length = 4 := by omega
      have hlen5 : p.support.length = 5 := by rw [SimpleGraph.Walk.length_support]; omega
      have h0 : p.getVert 0 = 3 := SimpleGraph.Walk.getVert_zero p
      have h4 : p.getVert 4 = 4 := by
        have h := SimpleGraph.Walk.getVert_length p
        rw [hplen] at h
        exact h
      have h12 : evenK4LiNingGraph.Adj (p.getVert 1) (p.getVert 2) :=
        SimpleGraph.Walk.adj_getVert_succ p (by omega)
      have h23 : evenK4LiNingGraph.Adj (p.getVert 2) (p.getVert 3) :=
        SimpleGraph.Walk.adj_getVert_succ p (by omega)
      have h34_raw : evenK4LiNingGraph.Adj (p.getVert 3) (p.getVert 4) :=
        SimpleGraph.Walk.adj_getVert_succ p (by omega)
      have h34 : evenK4LiNingGraph.Adj (p.getVert 3) 4 := by
        have hstep := h34_raw
        generalize hw : p.getVert 4 = w at hstep h4
        subst h4
        exact hstep
      have hget_ne : ∀ i j : ℕ, i < 5 → j < 5 → i ≠ j → p.getVert i ≠ p.getVert j := by
        intro i j hi hj hij heq
        have hsi : p.getVert i = p.support.get ⟨i, by omega⟩ :=
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
        have hsj : p.getVert j = p.support.get ⟨j, by omega⟩ :=
          SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)
        rw [hsi, hsj] at heq
        have hidx := (List.nodup_iff_injective_get.mp hp.support_nodup) heq
        have hval := congrArg Fin.val hidx
        exact hij hval
      exact e2star_no_len4_mid (p.getVert 1) (p.getVert 2) (p.getVert 3)
        (fun h => hget_ne 1 0 (by omega) (by omega) (by omega) (h.trans h0.symm))
        (fun h => hget_ne 2 0 (by omega) (by omega) (by omega) (h.trans h0.symm))
        (fun h => hget_ne 3 0 (by omega) (by omega) (by omega) (h.trans h0.symm))
        (fun h => hget_ne 1 4 (by omega) (by omega) (by omega) (h.trans h4.symm))
        (fun h => hget_ne 2 4 (by omega) (by omega) (by omega) (h.trans h4.symm))
        (fun h => hget_ne 3 4 (by omega) (by omega) (by omega) (h.trans h4.symm))
        (hget_ne 1 2 (by omega) (by omega) (by omega))
        (hget_ne 2 3 (by omega) (by omega) (by omega))
        (hget_ne 1 3 (by omega) (by omega) (by omega))
        h12 h23 h34
    exact ⟨h2conn, by decide, hex3, hle3⟩

end MorpheusCD19
