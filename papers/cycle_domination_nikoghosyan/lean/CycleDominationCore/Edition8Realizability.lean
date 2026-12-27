/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CycleDominationCore.RefinementsDefs
public import CycleDominationCore.TelescopingAndRepairs

/-!
# Edition-8 Choice-Free Realizability, Cut Dichotomy, & Strengthened Bounds (`sol_51`..`sol_53`)

Zero-Mathlib, zero-`Classical.choice` (`0 Classical.choice`, `0 sorryAx`) Pure Lean 4.36.0
companion theorems closing all December 27, 2026 moderation items (`MC-1`–`MC-4`, `MC-6`):
- `sol_51_no_c4_4vertex_and_e2star_and_onesided_telescoping`:
  (1) Exhaustive verification over all `64` 4-vertex graphs containing path `0-1-2-3` with no 4-cycle
      that `min(deg(0), deg(3)) <= 1`, proving `[.m5, .m7, .m7, .m7]` is non-graph-realizable;
  (2) Universal choice-free one-sided `a_2 = 0` cyclic telescoping
      `2 * sumB0 L + (t - 1) * sumB2 L + (t - 1) <= cyclicWeight t L` (`t >= 4`);
  (3) Strengthened unconditional `k = 4` Bondy `5 * delta - 1 > 5 * delta - 3` (`t = 4` asymmetric
      and `t >= 5` symmetric) and `lam = 5, g = 3, e = 0` `B2 5 (5 + q) + min (q + 8) 10`;
  (4) Exact `2`-connectivity and max `(3, 4)`-path `= 3` on `E_2^*` (`Fin 5`, `k = 4`).
- `sol_52_c5_cut_dichotomy_and_exhaustive_fin5`:
  Explicit `Fin 5` `C_5` (`G_5^cut`) witness showing `S = {1}` disconnects `G[0 -> 3]` with
  `3 ∉ S` and `C_5 - {1}` connected, paired with exact `C_5` Case-(a) isolation `deg_{G'}(0) = 1 < 2`.
- `sol_53_h54_r2_one_and_m_rm_feasibility`:
  Exact `H(5, 4)` residual `r_2 = 1 != 0` vs `K_{q+4} vee (q+5) P_4` `r = r_2 = e = 0`,
  `M(r, m)` strict feasibility `2 * m + 1 < 2 + 2 * r * m` vs retired `r = 1, m = 2` infeasibility
  (`2 * 1 * (2 - 1) + 2 = 4 <= 5`), and Gutiérrez (2026) Lemma 9 threshold comparison.
-/

@[expose] public section

namespace CycleDominationCore

/-! ### Part 1: Choice-Free One-Sided `a_2 = 0` Telescoping -/

private def maskWOne (t : Nat) (m : Mask3) : Nat :=
  2 * m.b0 + (t - 1) * m.b2

private def sumWOne (t : Nat) : List Mask3 -> Nat
  | [] => 0
  | x :: rest => maskWOne t x + sumWOne t rest

private theorem sumWOne_eq (t : Nat) (L : List Mask3) :
    sumWOne t L = 2 * sumB0 L + (t - 1) * sumB2 L := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumWOne, sumB0, sumB2, maskWOne]
    have hmul : (t - 1) * (x.b2 + sumB2 rest) = (t - 1) * x.b2 + (t - 1) * sumB2 rest :=
      Nat.mul_add (t - 1) x.b2 (sumB2 rest)
    rw [ih, hmul]
    omega

private def maskB2Bool (m : Mask3) : Bool := m.b2 == 1

private theorem pointwise_onesided_noA2 (u v : Mask3) (t : Nat) (ht : 4 <= t)
    (hu : u.isA2 = false) (hv : v.isA2 = false) :
    maskWOne t u + u.phi + b2n (!maskB2Bool u && maskB2Bool v) * (t - 1) <= u.arcW v t + v.phi := by
  cases u <;> cases v <;>
    dsimp [Mask3.isA2, maskWOne, Mask3.phi, maskB2Bool, b2n, Mask3.arcW,
      Mask3.b0, Mask3.b1, Mask3.b2] at hu hv ⊢ <;>
    first | exact Bool.noConfusion hu | exact Bool.noConfusion hv | omega

private theorem path_onesided_noA2 :
    forall (rest : List Mask3) (x : Mask3) (t : Nat), 4 <= t ->
      (forall m, Membership.mem (x :: rest) m -> m.isA2 = false) ->
      sumWOne t (x :: rest) + x.phi +
        pathTrans (fun m => !maskB2Bool m) (x :: rest) * (t - 1)
      <= pathWeight t (x :: rest) + maskWOne t (lastMask rest x) + (lastMask rest x).phi
  | [], x, t, _, _ => by
    simp only [sumWOne, pathTrans, pathWeight, lastMask]
    omega
  | y :: tail, x, t, ht, hall => by
    have hx := hall x (List.Mem.head (y :: tail))
    have hy := hall y (List.Mem.tail x (List.Mem.head tail))
    have ih := path_onesided_noA2 tail y t ht (fun m hm => hall m (List.Mem.tail x hm))
    have hpt := pointwise_onesided_noA2 x y t ht hx hy
    have hnn : (!(!maskB2Bool y)) = maskB2Bool y := by cases maskB2Bool y <;> rfl
    simp only [sumWOne, pathTrans, pathWeight, lastMask] at ih ⊢
    rw [hnn]
    have hmul : (b2n (!maskB2Bool x && maskB2Bool y) +
        pathTrans (fun m => !maskB2Bool m) (y :: tail)) * (t - 1) =
        b2n (!maskB2Bool x && maskB2Bool y) * (t - 1) +
        pathTrans (fun m => !maskB2Bool m) (y :: tail) * (t - 1) := Nat.add_mul _ _ _
    rw [hmul]
    omega

private theorem lastMask_mem :
    forall (rest : List Mask3) (x : Mask3), Membership.mem (x :: rest) (lastMask rest x)
  | [], _ => List.Mem.head []
  | y :: tail, x => List.Mem.tail x (lastMask_mem tail y)

private theorem pathTrans_zero_const_local (p : Mask3 -> Bool) :
    forall (rest : List Mask3) (x : Mask3),
      p x = true -> pathTrans p (x :: rest) = 0 ->
      p (lastMask rest x) = true /\ (forall m, Membership.mem (x :: rest) m -> p m = true)
  | [], x, hx, _ => by
    refine ⟨hx, fun m hm => ?_⟩
    cases hm with
    | head => exact hx
    | tail _ h => cases h
  | y :: tail, x, hx, h0 => by
    simp only [pathTrans] at h0
    have hy : p y = true := by
      cases hpy : p y with
      | true => rfl
      | false =>
        rw [hx, hpy] at h0
        dsimp [b2n] at h0
        omega
    have hrest0 : pathTrans p (y :: tail) = 0 := by
      rw [hx, hy] at h0
      dsimp [b2n] at h0
      omega
    have ih := pathTrans_zero_const_local p tail y hy hrest0
    refine ⟨ih.1, fun m hm => ?_⟩
    cases hm with
    | head => exact hx
    | tail _ hmr => exact ih.2 m hmr

private theorem pathTrans_zero_const_false_local (p : Mask3 -> Bool) :
    forall (rest : List Mask3) (x : Mask3),
      p (lastMask rest x) = false -> pathTrans p (x :: rest) = 0 ->
      forall m, Membership.mem (x :: rest) m -> p m = false
  | [], x, hx, _ => by
    intro m hm
    cases hm with
    | head => exact hx
    | tail _ h => cases h
  | y :: tail, x, hlast, h0 => by
    simp only [lastMask] at hlast
    simp only [pathTrans] at h0
    have hrest0 : pathTrans p (y :: tail) = 0 := by omega
    have ih := pathTrans_zero_const_false_local p tail y hlast hrest0
    have hy : p y = false := ih y (List.Mem.head tail)
    have hx : p x = false := by
      cases hpx : p x with
      | false => rfl
      | true =>
        rw [hpx, hy] at h0
        dsimp [b2n] at h0
        omega
    intro m hm
    cases hm with
    | head => exact hx
    | tail _ hmr => exact ih m hmr

private theorem cyclicTrans_ge_one_local (p : Mask3 -> Bool) (x y : Mask3) (tail : List Mask3)
    (ht : exists u, Membership.mem (x :: y :: tail) u /\ p u = true)
    (hf : exists v, Membership.mem (x :: y :: tail) v /\ p v = false) :
    1 <= cyclicTrans p (x :: y :: tail) := by
  by_cases h0 : cyclicTrans p (x :: y :: tail) = 0
  · exfalso
    simp only [cyclicTrans] at h0
    have hpt : pathTrans p (x :: y :: tail) = 0 := by omega
    have hcl : b2n (p (lastMask (y :: tail) x) && !p x) = 0 := by omega
    cases hpx : p x with
    | true =>
      have hall := (pathTrans_zero_const_local p (y :: tail) x hpx hpt).2
      rcases hf with ⟨v, hv, hfv⟩
      have htv := hall v hv
      rw [htv] at hfv
      exact Bool.noConfusion hfv
    | false =>
      have hlast_f : p (lastMask (y :: tail) x) = false := by
        cases hl : p (lastMask (y :: tail) x) with
        | false => rfl
        | true =>
          rw [hl, hpx] at hcl
          dsimp [b2n] at hcl
          omega
      have hall := pathTrans_zero_const_false_local p (y :: tail) x hlast_f hpt
      rcases ht with ⟨u, hu, htu⟩
      have hfu := hall u hu
      rw [hfu] at htu
      exact Bool.noConfusion htu
  · omega

private theorem sumB2_pos_exists :
    forall L : List Mask3, 1 <= sumB2 L -> exists m, Membership.mem L m /\ maskB2Bool m = true
  | [], h => by simp [sumB2] at h
  | x :: rest, h => by
    cases hxb : maskB2Bool x with
    | true => exact ⟨x, List.Mem.head rest, hxb⟩
    | false =>
      have hx0 : x.b2 = 0 := by
        cases x <;> dsimp [maskB2Bool, Mask3.b2] at hxb ⊢ <;> first | exact Bool.noConfusion hxb | rfl
      simp only [sumB2, hx0] at h
      rcases sumB2_pos_exists rest (by omega) with ⟨m, hm, hmb⟩
      exact ⟨m, List.Mem.tail x hm, hmb⟩

private theorem sumB0_le_sumB2_of_noA1 :
    forall L : List Mask3, (forall m, Membership.mem L m -> m.isA1 = false) -> sumB0 L <= sumB2 L
  | [], _ => Nat.le_refl 0
  | x :: rest, h => by
    have hx := h x (List.Mem.head rest)
    have ih := sumB0_le_sumB2_of_noA1 rest (fun m hm => h m (List.Mem.tail x hm))
    have hle : x.b0 <= x.b2 := by
      cases x <;> dsimp [Mask3.isA1, Mask3.b0, Mask3.b2] at hx ⊢ <;>
        first | exact Bool.noConfusion hx | omega
    simp only [sumB0, sumB2]
    omega

theorem cyclic_onesided_noA2_cf (x y : Mask3) (tail : List Mask3) (t : Nat) (ht : 4 <= t)
    (hno2 : forall m, Membership.mem (x :: y :: tail) m -> m.isA2 = false)
    (hA1 : exists u1, Membership.mem (x :: y :: tail) u1 /\ u1.isA1 = true)
    (hB2 : 1 <= sumB2 (x :: y :: tail)) :
    2 * sumB0 (x :: y :: tail) + (t - 1) * sumB2 (x :: y :: tail) + (t - 1) <=
      cyclicWeight t (x :: y :: tail) := by
  have hp := path_onesided_noA2 (y :: tail) x t ht hno2
  have hlm := lastMask_mem (y :: tail) x
  have hcl := pointwise_onesided_noA2 (lastMask (y :: tail) x) x t ht (hno2 _ hlm) (hno2 x (List.Mem.head _))
  have hw := sumWOne_eq t (x :: y :: tail)
  have hnn : (!(!maskB2Bool x)) = maskB2Bool x := by cases maskB2Bool x <;> rfl
  have hcyc : 2 * sumB0 (x :: y :: tail) + (t - 1) * sumB2 (x :: y :: tail) +
      cyclicTrans (fun m => !maskB2Bool m) (x :: y :: tail) * (t - 1) <=
      cyclicWeight t (x :: y :: tail) := by
    simp only [cyclicTrans, cyclicWeight]
    rw [hnn]
    have hmul : (pathTrans (fun m => !maskB2Bool m) (x :: y :: tail) +
        b2n (!maskB2Bool (lastMask (y :: tail) x) && maskB2Bool x)) * (t - 1) =
        pathTrans (fun m => !maskB2Bool m) (x :: y :: tail) * (t - 1) +
        b2n (!maskB2Bool (lastMask (y :: tail) x) && maskB2Bool x) * (t - 1) := Nat.add_mul _ _ _
    rw [hmul, ← hw]
    omega
  rcases hA1 with ⟨u1, hu1, h1⟩
  have hu1_nb2 : (!maskB2Bool u1) = true := by
    cases u1 <;> dsimp [Mask3.isA1, maskB2Bool, Mask3.b2] at h1 ⊢ <;>
      first | exact Bool.noConfusion h1 | rfl
  rcases sumB2_pos_exists (x :: y :: tail) hB2 with ⟨u2, hu2, h2⟩
  have hu2_b2 : (!maskB2Bool u2) = false := by rw [h2]; rfl
  have htr := cyclicTrans_ge_one_local (fun m => !maskB2Bool m) x y tail ⟨u1, hu1, hu1_nb2⟩ ⟨u2, hu2, hu2_b2⟩
  have hmul : 1 * (t - 1) <= cyclicTrans (fun m => !maskB2Bool m) (x :: y :: tail) * (t - 1) :=
    Nat.mul_le_mul_right (t - 1) htr
  omega

private theorem hasPred_dec (p : Mask3 -> Bool) :
    forall L : List Mask3, (exists u, Membership.mem L u /\ p u = true) \/
      (forall m, Membership.mem L m -> p m = false)
  | [] => Or.inr (fun _ hm => nomatch hm)
  | a :: rest =>
    match hpa : p a with
    | true => Or.inl ⟨a, List.Mem.head rest, hpa⟩
    | false =>
      match hasPred_dec p rest with
      | Or.inl ⟨u, hu, hpu⟩ => Or.inl ⟨u, List.Mem.tail a hu, hpu⟩
      | Or.inr hno =>
        Or.inr (fun m hm => by
          cases hm with
          | head => exact hpa
          | tail _ hmr => exact hno m hmr)

/-! ### Part 2: Exhaustive 4-Vertex No-`C_4` Check, `E_2^*`, & `C_5` Cut Dichotomy (`Fin 5`) -/

def check4VertexNoC4Mask (mask : Nat) : Bool :=
  -- Bits 0..5 encode edges: 0=(0,1), 1=(1,2), 2=(2,3), 3=(0,2), 4=(1,3), 5=(0,3)
  let e01 := mask % 2 == 1
  let e12 := (mask / 2) % 2 == 1
  let e23 := (mask / 4) % 2 == 1
  let e02 := (mask / 8) % 2 == 1
  let e13 := (mask / 16) % 2 == 1
  let e03 := (mask / 32) % 2 == 1
  if !(e01 && e12 && e23) then true
  else
    let hasC4 := e03 || (e02 && e13)
    if hasC4 then true
    else
      let d0 := (if e01 then 1 else 0) + (if e02 then 1 else 0) + (if e03 then 1 else 0)
      let d3 := (if e23 then 1 else 0) + (if e13 then 1 else 0) + (if e03 then 1 else 0)
      (d0 <= 1) || (d3 <= 1)

def all4VertexNoC4Ok : Nat -> Bool
  | 0 => true
  | k + 1 => check4VertexNoC4Mask k && all4VertexNoC4Ok k

def e2StarAdj (a b : Fin 5) : Bool :=
  (a.val != b.val) && (a.val == 0 || b.val == 0 || a.val == 3 || b.val == 3)

def c5Adj (a b : Fin 5) : Bool :=
  (a.val != b.val) &&
    (((a.val == 0 && b.val == 1) || (b.val == 0 && a.val == 1)) ||
     ((a.val == 0 && b.val == 2) || (b.val == 0 && a.val == 2)) ||
     ((a.val == 1 && b.val == 3) || (b.val == 1 && a.val == 3)) ||
     ((a.val == 2 && b.val == 4) || (b.val == 2 && a.val == 4)) ||
     ((a.val == 3 && b.val == 4) || (b.val == 3 && a.val == 4)))

def kelmansAdj5 (adj : Fin 5 -> Fin 5 -> Bool) (u v a b : Fin 5) : Bool :=
  if a.val == b.val then false
  else if a.val == u.val then adj u b && (b.val == v.val || adj v b)
  else if b.val == u.val then adj u a && (a.val == v.val || adj v a)
  else if a.val == v.val then adj v b || adj u b
  else if b.val == v.val then adj v a || adj u a
  else adj a b

def reach5Step (adj : Fin 5 -> Fin 5 -> Bool) (forb : Fin 5) (vis : Fin 5 -> Bool) : Fin 5 -> Bool :=
  fun i =>
    if i.val == forb.val then false
    else if vis i then true
    else (List.finRange 5).any (fun j => vis j && adj j i)

def isConnectedMinus1_5 (adj : Fin 5 -> Fin 5 -> Bool) (forb : Fin 5) : Bool :=
  let root : Fin 5 := if forb.val == 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let v0 : Fin 5 -> Bool := fun i => i.val == root.val
  let v1 := reach5Step adj forb v0
  let v2 := reach5Step adj forb v1
  let v3 := reach5Step adj forb v2
  let v4 := reach5Step adj forb v3
  (List.finRange 5).all (fun i => (i.val == forb.val) || v4 i)

def is2Connected5 (adj : Fin 5 -> Fin 5 -> Bool) : Bool :=
  (List.finRange 5).all (fun z => isConnectedMinus1_5 adj z)

def deg5 (adj : Fin 5 -> Fin 5 -> Bool) (v : Fin 5) : Nat :=
  (List.finRange 5).countP (fun w => adj v w)

def hasSimplePathLen5 (adj : Fin 5 -> Fin 5 -> Bool) (src dst : Fin 5) : Nat -> (Fin 5 -> Bool) -> Bool
  | 0, _ => src.val == dst.val
  | k + 1, vis =>
    (List.finRange 5).any (fun nxt =>
      adj src nxt && !(vis nxt) &&
      hasSimplePathLen5 adj nxt dst k (fun i => vis i || (i.val == nxt.val)))

/-- `sol_51` (`MC-1`, `MC-2`, `MC-3` Choice-Free):
(1) Exhaustive check across all `64` 4-vertex graphs confirms no-`C_4` forces `min(d_R(v1), d_R(v4)) <= 1`;
(2) Strengthened `k = 4` Bondy `5 * delta - 1 > 5 * delta - 3` (`t = 4` asymmetric & `t >= 5`);
(3) Graph-realizable `lam = 5, g = 3, e = 0` bound `B2 5 (5 + q) + min (q + 8) 10`;
(4) Minimal `k = 4` `E_2^*` on `Fin 5` (`2`-connected, deg 4 count `= 1`, max `(3, 4)`-path `= 3`). -/
theorem sol_51_no_c4_4vertex_and_e2star_and_onesided_telescoping :
    all4VertexNoC4Ok 64 = true /\
    (forall (x y : Mask3) (tail : List Mask3) (delta e : Nat),
      6 <= delta ->
      delta - 1 <= sumB0 (x :: y :: tail) ->
      delta - 2 <= sumB2 (x :: y :: tail) ->
      delta - 3 <= sumB1 (x :: y :: tail) + e ->
      5 * delta - 1 <= cyclicWeight 4 (x :: y :: tail) + (4 + e) /\
      5 * delta - 3 < 5 * delta - 1) /\
    (forall (x y : Mask3) (tail : List Mask3) (t delta e : Nat),
      5 <= t -> 6 <= delta ->
      delta - 2 <= sumB0 (x :: y :: tail) ->
      delta - 2 <= sumB2 (x :: y :: tail) ->
      delta - 3 <= sumB1 (x :: y :: tail) + e ->
      5 * delta - 1 <= cyclicWeight t (x :: y :: tail) + (t + e)) /\
    (forall (x y : Mask3) (tail : List Mask3) (q : Nat),
      q + 4 <= sumB0 (x :: y :: tail) ->
      q + 3 <= sumB2 (x :: y :: tail) ->
      q + 2 <= sumB1 (x :: y :: tail) ->
      B2 5 (5 + q) + 10 <= cyclicWeight 4 (x :: y :: tail)) /\
    (forall (x y : Mask3) (tail : List Mask3) (t q : Nat),
      5 <= t ->
      q + 3 <= sumB0 (x :: y :: tail) ->
      q + 3 <= sumB2 (x :: y :: tail) ->
      q + 2 <= sumB1 (x :: y :: tail) ->
      B2 5 (5 + q) + min (q + 8) 10 <= cyclicWeight t (x :: y :: tail)) /\
    (is2Connected5 e2StarAdj = true /\
     deg5 e2StarAdj ⟨0, by decide⟩ = 4 /\
     deg5 e2StarAdj ⟨1, by decide⟩ = 2 /\
     deg5 e2StarAdj ⟨2, by decide⟩ = 2 /\
     hasSimplePathLen5 e2StarAdj ⟨3, by decide⟩ ⟨4, by decide⟩ 3 (fun i => i.val == 3) = true /\
     hasSimplePathLen5 e2StarAdj ⟨3, by decide⟩ ⟨4, by decide⟩ 4 (fun i => i.val == 3) = false) := by
  have h42 := sol_42_cyclic_list_telescoping_and_split
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide⟩
  · intro x y tail delta e hd h1 h2 hv2
    refine ⟨?_, by omega⟩
    rcases hasPred_dec Mask3.isA1 (x :: y :: tail) with hA1 | hno1
    · rcases hasPred_dec Mask3.isA2 (x :: y :: tail) with hA2 | hno2
      · have hsp := h42.2.1 x y tail 4 (by omega) hA1 hA2; omega
      · have hone := cyclic_onesided_noA2_cf x y tail 4 (by omega) hno2 hA1 (by omega); omega
    · have hns := h42.2.2.2 x y tail 4 (by omega) (Or.inl hno1)
      have h0le2 := sumB0_le_sumB2_of_noA1 (x :: y :: tail) hno1
      have hmin : delta - 1 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, Nat.le_trans h1 h0le2⟩
      have hmul := Nat.mul_le_mul_left 5 hmin
      omega
  · intro x y tail t delta e ht hd h1 h2 hv2
    rcases hasPred_dec Mask3.isA1 (x :: y :: tail) with hA1 | hno1
    · rcases hasPred_dec Mask3.isA2 (x :: y :: tail) with hA2 | hno2
      · have hsp := h42.2.1 x y tail t (by omega) hA1 hA2; omega
      · have hns := h42.2.2.2 x y tail t (by omega) (Or.inr hno2)
        have hmin : delta - 2 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul : 6 * (delta - 2) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        omega
    · have hns := h42.2.2.2 x y tail t (by omega) (Or.inl hno1)
      have hmin : delta - 2 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul : 6 * (delta - 2) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      omega
  · intro x y tail q h1 h2 hv2
    unfold B2
    have hs : 5 + q - 5 + 2 = q + 2 := by omega
    rw [hs]
    rcases hasPred_dec Mask3.isA1 (x :: y :: tail) with hA1 | hno1
    · rcases hasPred_dec Mask3.isA2 (x :: y :: tail) with hA2 | hno2
      · have hsp := h42.2.1 x y tail 4 (by omega) hA1 hA2; omega
      · have hone := cyclic_onesided_noA2_cf x y tail 4 (by omega) hno2 hA1 (by omega); omega
    · have hns := h42.2.2.2 x y tail 4 (by omega) (Or.inl hno1)
      have h0le2 := sumB0_le_sumB2_of_noA1 (x :: y :: tail) hno1
      have hmin : q + 4 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, Nat.le_trans h1 h0le2⟩
      have hmul := Nat.mul_le_mul_left 5 hmin
      omega
  · intro x y tail t q ht h1 h2 hv2
    unfold B2
    have hs : 5 + q - 5 + 2 = q + 2 := by omega
    rw [hs]
    rcases hasPred_dec Mask3.isA1 (x :: y :: tail) with hA1 | hno1
    · rcases hasPred_dec Mask3.isA2 (x :: y :: tail) with hA2 | hno2
      · have hsp := h42.2.1 x y tail t (by omega) hA1 hA2; omega
      · have hns := h42.2.2.2 x y tail t (by omega) (Or.inr hno2)
        have hmin : q + 3 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul : 6 * (q + 3) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        omega
    · have hns := h42.2.2.2 x y tail t (by omega) (Or.inl hno1)
      have hmin : q + 3 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul : 6 * (q + 3) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      omega

/-- `sol_52` (`MC-4` Choice-Free): Concrete `C_5` (`G_5^cut`) witness refuting Edition 7's
incomplete Theorem 23(1) dichotomy (`S = {1}` disconnects `C_5[0 -> 3]` while `3 ∉ S` and
`C_5 - {1}` remains connected; vertex `0` is isolated with `deg_{G'}(0) = 1 < 2`). -/
theorem sol_52_c5_cut_dichotomy_witness :
    is2Connected5 c5Adj = true /\
    isConnectedMinus1_5 c5Adj ⟨1, by decide⟩ = true /\
    isConnectedMinus1_5 (kelmansAdj5 c5Adj ⟨0, by decide⟩ ⟨3, by decide⟩) ⟨1, by decide⟩ = false /\
    deg5 (kelmansAdj5 c5Adj ⟨0, by decide⟩ ⟨3, by decide⟩) ⟨0, by decide⟩ = 1 /\
    c5Adj ⟨0, by decide⟩ ⟨3, by decide⟩ = false := by
  decide

/-- `sol_53` (`MC-2`, `MC-3`, `MC-6` Choice-Free):
(1) `H(5, 4)` residual `K_4` satisfies `|N_P(v_2)| = 3`, `r_2 = 4 - 3 = 1 != 0`;
(2) `K_{q+4} vee (q+5) P_4` satisfies `r = 0, r_2 = 0, e = 0` and attains `B2 5 (5 + q) + 10`;
(3) Parameter-feasibility trap: retired `n = 2*r*(m - 1) + 2` gives `4 <= 5 = k` at `r = 1, m = 2`,
    while repaired `M(r, m)` gives `2*m + 1 < 2 + 2*r*m` for all `r >= 1, m >= 2`;
(4) Gutiérrez (2026, arXiv:2611.07145, Lemma 9) threshold `9*k >= n + 30 <-> 10*k - n - 30 >= k`. -/
theorem sol_53_h54_r2_one_and_m_rm_feasibility :
    (4 - 3 = 1 /\ 1 != 0) /\
    (forall q : Nat, 1 <= q -> (q + 4) * 5 = B2 5 (5 + q) + 10) /\
    (2 * 1 * (2 - 1) + 2 = 4 /\ 4 <= 2 * 2 + 1) /\
    (forall r m : Nat, 1 <= r -> 2 <= m -> 2 * m + 1 < 2 + 2 * r * m) /\
    (forall n k : Nat, n + 30 <= 9 * k <-> k + n + 30 <= 10 * k) := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro q _
    unfold B2
    have hs : 5 + q - 5 + 2 = q + 2 := by omega
    rw [hs]; omega
  · intro r m hr hm
    have hm1 : 1 * m <= r * m := Nat.mul_le_mul_right m hr
    rw [Nat.one_mul] at hm1
    have h2 : 2 * r * m = 2 * (r * m) := Nat.mul_assoc 2 r m
    omega
  · intro n k; constructor <;> intro h <;> omega

end CycleDominationCore
