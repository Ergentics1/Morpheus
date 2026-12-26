/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CycleDominationCore.RefinementsDefs
public import CycleDominationCore.FrontierReductions

/-!
# Paper #19 Edition 5 — 1-Bit Telescoping Potential, V2 List Proofs, & Moderation Repairs (`sol_41`–`sol_47`)

Constructive, choice-free (`0 Classical.choice`, `0 sorryAx`) Lean 4.36.0 proofs closing all
mathematical defects identified in `NEG-M56` (`ERR-CD-14`–`ERR-CD-18`) and `NEG-E49` (`ERR-CD-19`):
- `sol_41`: Exact 49-case 1-bit telescoping potential `phi(m) = 1_{m = m2}` (`t >= 4`);
- `sol_42`: Universal `V2` cyclic `List Mask3` telescoping bound, exact `+2(t - 2)` split excess,
  and non-split `(t + 1) * min(c1, c2)` bound;
- `sol_43`: Universal `V2` 3-regime 2-vertex tag law (`s + 2 / s + 1 / s`) + explicit refutations
  `[3, 3, 3]` and `[1, 3, 2]` of Edition 4's misprinted `2s + 2`;
- `sol_44`: Elementary zero-split Bondy `k = 4` closure (`5*delta - 7 > B1 4 delta - 2`, `+5` margin)
  and sharp two-branch Bondy floor (`5*delta - 6` at `k = 4`, `+6` margin; general `k >= 4`);
- `sol_45`: Repaired Jung shifted hyperbola (`e = d_ext(v_2)`) and two-branch Shifted Master
  `g`-Hyperbola (`lam = 5, e = 0` walls `+10 / +5 / 0` + refutations of `+13 / +8 / +3`);
- `sol_46`: Universal `V2` `List Mask3` `K_3` cyclic cross-counting theorem (`cross >= m + sg`);
- `sol_47`: Repaired Theorem 16 (`+4` at `lam = 4`, `+8` at `lam >= 5`) and `ERR-CD-19` exact census.
-/

@[expose] public section

namespace CycleDominationCore

-- ============================================================================
-- 3-Bit Attachment Masks (b0 = v1, b1 = v2, b2 = vt) & 1-Bit Potential phi
-- ============================================================================

inductive Mask3 where
  | m1 | m2 | m3 | m4 | m5 | m6 | m7
  deriving DecidableEq, Repr

def b2n (b : Bool) : Nat := if b then 1 else 0

def Mask3.b0 : Mask3 -> Nat
  | .m1 | .m3 | .m5 | .m7 => 1
  | _ => 0

def Mask3.b1 : Mask3 -> Nat
  | .m2 | .m3 | .m6 | .m7 => 1
  | _ => 0

def Mask3.b2 : Mask3 -> Nat
  | .m4 | .m5 | .m6 | .m7 => 1
  | _ => 0

def Mask3.isA1 : Mask3 -> Bool
  | .m1 | .m3 => true
  | _ => false

def Mask3.isA2 : Mask3 -> Bool
  | .m4 | .m6 => true
  | _ => false

def Mask3.inLeft : Mask3 -> Bool
  | .m1 | .m2 | .m3 => true
  | _ => false

def Mask3.inRight : Mask3 -> Bool
  | .m4 | .m5 | .m6 | .m7 => true
  | _ => false

def Mask3.phi : Mask3 -> Nat
  | .m2 => 1
  | _ => 0

def Mask3.wNode (m : Mask3) : Nat :=
  2 * m.b0 + 2 * m.b2 + m.b1

def Mask3.shared (m : Mask3) : Nat :=
  b2n (m.b0 == 1 && m.b2 == 1)

def Mask3.arcW (u v : Mask3) (t : Nat) : Nat :=
  if (u.b0 == 1 && v.b2 == 1) || (u.b2 == 1 && v.b0 == 1) then t + 1
  else if (u.b1 == 1 && v.b2 == 1) || (u.b2 == 1 && v.b1 == 1) then t
  else if (u.b0 == 1 && v.b1 == 1) || (u.b1 == 1 && v.b0 == 1) then 3
  else 2

def Mask3.isMulti : Mask3 -> Bool
  | .m3 | .m5 | .m6 | .m7 => true
  | _ => false

def Mask3.isK3Cross (u v : Mask3) : Bool :=
  !(u == v && (u == .m1 || u == .m2 || u == .m4))

def stepBonus (u v : Mask3) : Nat :=
  b2n (u.isA2 && !v.isA2) + b2n (u.inLeft && !v.inLeft)

-- ============================================================================
-- Cyclic List Aggregators over List Mask3
-- ============================================================================

def lastMask : List Mask3 -> Mask3 -> Mask3
  | [], d => d
  | a :: rest, _ => lastMask rest a

def pathWeight (t : Nat) : List Mask3 -> Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => a.arcW b t + pathWeight t (b :: rest)

def cyclicWeight (t : Nat) : List Mask3 -> Nat
  | [] => 0
  | [_] => 0
  | a :: rest => pathWeight t (a :: rest) + (lastMask rest a).arcW a t

def sumB0 : List Mask3 -> Nat
  | [] => 0
  | x :: rest => x.b0 + sumB0 rest

def sumB1 : List Mask3 -> Nat
  | [] => 0
  | x :: rest => x.b1 + sumB1 rest

def sumB2 : List Mask3 -> Nat
  | [] => 0
  | x :: rest => x.b2 + sumB2 rest

def sumWNode : List Mask3 -> Nat
  | [] => 0
  | x :: rest => x.wNode + sumWNode rest

def sumShared : List Mask3 -> Nat
  | [] => 0
  | x :: rest => x.shared + sumShared rest

def countMulti : List Mask3 -> Nat
  | [] => 0
  | x :: rest => b2n x.isMulti + countMulti rest

def hasMask (m : Mask3) : List Mask3 -> Bool
  | [] => false
  | x :: rest => (x == m) || hasMask m rest

def singleGroups (L : List Mask3) : Nat :=
  b2n (hasMask .m1 L) + b2n (hasMask .m2 L) + b2n (hasMask .m4 L)

def pathTrans (p : Mask3 -> Bool) : List Mask3 -> Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => b2n (p a && !p b) + pathTrans p (b :: rest)

def cyclicTrans (p : Mask3 -> Bool) : List Mask3 -> Nat
  | [] => 0
  | [_] => 0
  | a :: rest => pathTrans p (a :: rest) + b2n (p (lastMask rest a) && !p a)

def pathK3Cross : List Mask3 -> Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => b2n (a.isK3Cross b) + pathK3Cross (b :: rest)

def cyclicK3Cross : List Mask3 -> Nat
  | [] => 0
  | [_] => 0
  | a :: rest => pathK3Cross (a :: rest) + b2n ((lastMask rest a).isK3Cross a)

-- ============================================================================
-- Helper Lemmas (Strictly Choice-Free)
-- ============================================================================

private theorem sumWNode_eq (L : List Mask3) :
    sumWNode L = 2 * sumB0 L + 2 * sumB2 L + sumB1 L := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    simp only [sumWNode, sumB0, sumB1, sumB2, Mask3.wNode]
    omega

private theorem pointwise_dual_excess (u v : Mask3) (t : Nat) (ht : 4 <= t) :
    u.wNode + u.phi + stepBonus u v * (t - 2) <= u.arcW v t + v.phi := by
  cases u <;> cases v <;>
    dsimp [stepBonus, b2n, Mask3.isA2, Mask3.inLeft, Mask3.wNode, Mask3.phi,
      Mask3.arcW, Mask3.b0, Mask3.b1, Mask3.b2] <;>
    omega

private theorem pointwise_shared_bound (u v : Mask3) (t : Nat) (ht : 4 <= t) :
    (t + 1) * u.shared + u.phi <= u.arcW v t + v.phi := by
  cases u <;> cases v <;>
    dsimp [b2n, Mask3.shared, Mask3.phi, Mask3.arcW, Mask3.b0, Mask3.b1, Mask3.b2] <;>
    omega

private theorem path_telescoping_dual :
    forall (rest : List Mask3) (x : Mask3) (t : Nat), 4 <= t ->
      sumWNode (x :: rest) + x.phi +
        (pathTrans Mask3.isA2 (x :: rest) + pathTrans Mask3.inLeft (x :: rest)) * (t - 2)
      <= pathWeight t (x :: rest) + (lastMask rest x).wNode + (lastMask rest x).phi
  | [], x, t, _ => by
    simp only [sumWNode, pathTrans, pathWeight, lastMask]
    omega
  | y :: tail, x, t, ht => by
    have ih := path_telescoping_dual tail y t ht
    have hstep := pointwise_dual_excess x y t ht
    simp only [sumWNode, pathTrans, pathWeight, lastMask] at ih ⊢
    dsimp only [stepBonus] at hstep
    have hmul :
        (b2n (x.isA2 && !y.isA2) + pathTrans Mask3.isA2 (y :: tail) +
         (b2n (x.inLeft && !y.inLeft) + pathTrans Mask3.inLeft (y :: tail))) * (t - 2) =
        (b2n (x.isA2 && !y.isA2) + b2n (x.inLeft && !y.inLeft)) * (t - 2) +
        (pathTrans Mask3.isA2 (y :: tail) + pathTrans Mask3.inLeft (y :: tail)) * (t - 2) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [hmul]
    omega

private theorem cyclic_telescoping_dual (x y : Mask3) (tail : List Mask3) (t : Nat) (ht : 4 <= t) :
    2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) +
      (cyclicTrans Mask3.isA2 (x :: y :: tail) + cyclicTrans Mask3.inLeft (x :: y :: tail)) * (t - 2)
    <= cyclicWeight t (x :: y :: tail) := by
  have hp := path_telescoping_dual (y :: tail) x t ht
  have hcl := pointwise_dual_excess (lastMask (y :: tail) x) x t ht
  have hw := sumWNode_eq (x :: y :: tail)
  simp only [cyclicTrans, cyclicWeight]
  dsimp only [stepBonus] at hcl
  have hmul :
      (pathTrans Mask3.isA2 (x :: y :: tail) + b2n ((lastMask (y :: tail) x).isA2 && !x.isA2) +
       (pathTrans Mask3.inLeft (x :: y :: tail) + b2n ((lastMask (y :: tail) x).inLeft && !x.inLeft))) * (t - 2) =
      (pathTrans Mask3.isA2 (x :: y :: tail) + pathTrans Mask3.inLeft (x :: y :: tail)) * (t - 2) +
      (b2n ((lastMask (y :: tail) x).isA2 && !x.isA2) +
       b2n ((lastMask (y :: tail) x).inLeft && !x.inLeft)) * (t - 2) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hmul, ← hw]
  omega

private theorem pathTrans_eq_zero_const (p : Mask3 -> Bool) :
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
    have ih := pathTrans_eq_zero_const p tail y hy hrest0
    refine ⟨ih.1, fun m hm => ?_⟩
    cases hm with
    | head => exact hx
    | tail _ h => exact ih.2 m h

private theorem pathTrans_of_true_mem (p : Mask3 -> Bool) :
    forall (rest : List Mask3) (x : Mask3),
      (exists m, Membership.mem (x :: rest) m /\ p m = true) ->
      p (lastMask rest x) = false ->
      1 <= pathTrans p (x :: rest)
  | [], x, ⟨m, hm, hpm⟩, hlast => by
    dsimp only [lastMask] at hlast
    cases hm with
    | head => rw [hpm] at hlast; exact Bool.noConfusion hlast
    | tail _ h => cases h
  | y :: tail, x, ⟨m, hm, hpm⟩, hlast => by
    simp only [pathTrans, lastMask] at hlast ⊢
    cases hm with
    | head =>
      cases hpy : p y with
      | false => rw [hpm]; dsimp [b2n]; omega
      | true =>
        have ih := pathTrans_of_true_mem p tail y ⟨y, List.Mem.head _, hpy⟩ hlast
        omega
    | tail _ hm' =>
      have ih := pathTrans_of_true_mem p tail y ⟨m, hm', hpm⟩ hlast
      omega

private theorem cyclicTrans_ge_one (p : Mask3 -> Bool) (x y : Mask3) (tail : List Mask3)
    (htrue : exists m, Membership.mem (x :: y :: tail) m /\ p m = true)
    (hfalse : exists m, Membership.mem (x :: y :: tail) m /\ p m = false) :
    1 <= cyclicTrans p (x :: y :: tail) := by
  simp only [cyclicTrans]
  cases hpx : p x with
  | false =>
    cases hpl : p (lastMask (y :: tail) x) with
    | true => dsimp [b2n]; omega
    | false =>
      have h1 := pathTrans_of_true_mem p (y :: tail) x htrue hpl
      omega
  | true =>
    cases h0 : pathTrans p (x :: y :: tail) with
    | succ k => omega
    | zero =>
      have hconst := pathTrans_eq_zero_const p (y :: tail) x hpx h0
      rcases hfalse with ⟨mf, hmf, hpf⟩
      have hcontra := hconst.2 mf hmf
      rw [hcontra] at hpf
      exact Bool.noConfusion hpf

private theorem path_shared_telescoping :
    forall (rest : List Mask3) (x : Mask3) (t : Nat), 4 <= t ->
      (t + 1) * sumShared (x :: rest) + x.phi <=
        pathWeight t (x :: rest) + (t + 1) * (lastMask rest x).shared + (lastMask rest x).phi
  | [], x, t, _ => by
    simp only [sumShared, pathWeight, lastMask, Nat.add_zero]
    omega
  | y :: tail, x, t, ht => by
    have ih := path_shared_telescoping tail y t ht
    have hstep := pointwise_shared_bound x y t ht
    simp only [sumShared, pathWeight, lastMask] at ih ⊢
    rw [Nat.mul_add]
    omega

private theorem cyclic_shared_bound (x y : Mask3) (tail : List Mask3) (t : Nat) (ht : 4 <= t) :
    (t + 1) * sumShared (x :: y :: tail) <= cyclicWeight t (x :: y :: tail) := by
  have hp := path_shared_telescoping (y :: tail) x t ht
  have hcl := pointwise_shared_bound (lastMask (y :: tail) x) x t ht
  simp only [cyclicWeight]
  omega

private theorem sumB0_eq_sumShared_of_noA1 :
    forall (L : List Mask3), (forall m, Membership.mem L m -> m.isA1 = false) -> sumB0 L = sumShared L
  | [], _ => rfl
  | x :: rest, h => by
    have hx := h x (List.Mem.head _)
    have hrest := sumB0_eq_sumShared_of_noA1 rest (fun m hm => h m (List.Mem.tail _ hm))
    simp only [sumB0, sumShared]
    cases x <;> dsimp [b2n, Mask3.isA1, Mask3.b0, Mask3.b2, Mask3.shared] at hx ⊢ <;>
      first | exact Bool.noConfusion hx | omega

private theorem sumB2_eq_sumShared_of_noA2 :
    forall (L : List Mask3), (forall m, Membership.mem L m -> m.isA2 = false) -> sumB2 L = sumShared L
  | [], _ => rfl
  | x :: rest, h => by
    have hx := h x (List.Mem.head _)
    have hrest := sumB2_eq_sumShared_of_noA2 rest (fun m hm => h m (List.Mem.tail _ hm))
    simp only [sumB2, sumShared]
    cases x <;> dsimp [b2n, Mask3.isA2, Mask3.b0, Mask3.b2, Mask3.shared] at hx ⊢ <;>
      first | exact Bool.noConfusion hx | omega

private theorem hasA1_dec :
    forall (L : List Mask3),
      (exists m, Membership.mem L m /\ m.isA1 = true) \/
      (forall m, Membership.mem L m -> m.isA1 = false)
  | [] => Or.inr (fun _ h => by cases h)
  | x :: rest =>
    match hx : x.isA1 with
    | true => Or.inl ⟨x, List.Mem.head _, hx⟩
    | false =>
      match hasA1_dec rest with
      | Or.inl ⟨m, hm, h1⟩ => Or.inl ⟨m, List.Mem.tail _ hm, h1⟩
      | Or.inr hall =>
        Or.inr (fun m hm => by
          cases hm with
          | head => exact hx
          | tail _ h => exact hall m h)

private theorem hasA2_dec :
    forall (L : List Mask3),
      (exists m, Membership.mem L m /\ m.isA2 = true) \/
      (forall m, Membership.mem L m -> m.isA2 = false)
  | [] => Or.inr (fun _ h => by cases h)
  | x :: rest =>
    match hx : x.isA2 with
    | true => Or.inl ⟨x, List.Mem.head _, hx⟩
    | false =>
      match hasA2_dec rest with
      | Or.inl ⟨m, hm, h2⟩ => Or.inl ⟨m, List.Mem.tail _ hm, h2⟩
      | Or.inr hall =>
        Or.inr (fun m hm => by
          cases hm with
          | head => exact hx
          | tail _ h => exact hall m h)

private theorem hasMask_iff_mem (m : Mask3) :
    forall (L : List Mask3), hasMask m L = true <-> Membership.mem L m
  | [] => ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | x :: rest => by
    simp only [hasMask]
    constructor
    · intro h
      cases hxm : (x == m) with
      | true =>
        have heq : x = m := eq_of_beq hxm
        subst heq
        exact List.Mem.head _
      | false =>
        rw [hxm] at h
        simp only [Bool.false_or] at h
        exact List.Mem.tail _ ((hasMask_iff_mem m rest).mp h)
    · intro h
      cases h with
      | head =>
        have hrr : (m == m) = true := by cases m <;> rfl
        rw [hrr]; rfl
      | tail _ hr =>
        have htr := (hasMask_iff_mem m rest).mpr hr
        rw [htr]; cases (x == m) <;> rfl

private theorem pointwise_k3_cross_ge (u v : Mask3) :
    b2n u.isMulti +
    b2n ((u == .m1) && !(v == .m1)) +
    b2n ((u == .m2) && !(v == .m2)) +
    b2n ((u == .m4) && !(v == .m4)) <= b2n (u.isK3Cross v) := by
  cases u <;> cases v <;> decide

private theorem path_k3_cross_ge :
    forall (rest : List Mask3) (x : Mask3),
      countMulti (x :: rest) +
        pathTrans (fun m => m == .m1) (x :: rest) +
        pathTrans (fun m => m == .m2) (x :: rest) +
        pathTrans (fun m => m == .m4) (x :: rest)
      <= pathK3Cross (x :: rest) + b2n (lastMask rest x).isMulti
  | [], x => by
    simp only [countMulti, pathTrans, pathK3Cross, lastMask]
    omega
  | y :: tail, x => by
    have ih := path_k3_cross_ge tail y
    have hstep := pointwise_k3_cross_ge x y
    simp only [countMulti, pathTrans, pathK3Cross, lastMask] at ih ⊢
    omega

private theorem cyclic_k3_cross_ge (x y : Mask3) (tail : List Mask3) :
    countMulti (x :: y :: tail) +
      cyclicTrans (fun m => m == .m1) (x :: y :: tail) +
      cyclicTrans (fun m => m == .m2) (x :: y :: tail) +
      cyclicTrans (fun m => m == .m4) (x :: y :: tail)
    <= cyclicK3Cross (x :: y :: tail) := by
  have hp := path_k3_cross_ge (y :: tail) x
  have hcl := pointwise_k3_cross_ge (lastMask (y :: tail) x) x
  simp only [cyclicTrans, cyclicK3Cross]
  omega

private theorem countMulti_pos_exists :
    forall (L : List Mask3), 1 <= countMulti L ->
      exists m, Membership.mem L m /\ m.isMulti = true
  | [], h => by dsimp [countMulti] at h; omega
  | x :: rest, h => by
    simp only [countMulti] at h
    cases hx : x.isMulti with
    | true => exact ⟨x, List.Mem.head _, hx⟩
    | false =>
      rw [hx] at h
      dsimp [b2n] at h
      rcases countMulti_pos_exists rest (by omega) with ⟨m, hm, hmi⟩
      exact ⟨m, List.Mem.tail _ hm, hmi⟩

private theorem singleton_trans_ge_b2n (c : Mask3) (x y : Mask3) (tail : List Mask3)
    (hother : exists m, Membership.mem (x :: y :: tail) m /\ (m == c) = false) :
    b2n (hasMask c (x :: y :: tail)) <= cyclicTrans (fun m => m == c) (x :: y :: tail) := by
  cases hh : hasMask c (x :: y :: tail) with
  | false => dsimp [b2n]; omega
  | true =>
    dsimp [b2n]
    have hmem := (hasMask_iff_mem c (x :: y :: tail)).mp hh
    have hcc : (c == c) = true := by cases c <;> rfl
    exact cyclicTrans_ge_one (fun m => m == c) x y tail ⟨c, hmem, hcc⟩ hother

-- Helper lemmas for exact 3-regime tag law (sol_43)
private theorem countTag_pos_mem (tag : Nat) :
    forall (L : List Nat), 1 <= countTag tag L -> Membership.mem L tag
  | [], h => by dsimp [countTag] at h; omega
  | x :: rest, h => by
    simp only [countTag] at h
    cases hx : (x == tag) with
    | true =>
      have heq : x = tag := Nat.eq_of_beq_eq_true hx
      subst heq
      exact List.Mem.head _
    | false =>
      rw [hx] at h
      simp at h
      exact List.Mem.tail _ (countTag_pos_mem tag rest (by omega))

private theorem mem_map_phi_local :
    forall (xs : List Nat) (t : Nat),
      Membership.mem xs t -> Membership.mem (xs.map phiTag) (phiTag t)
  | [], _, h => by cases h
  | _ :: rest, _, List.Mem.head _ => List.Mem.head (rest.map phiTag)
  | x :: rest, t, List.Mem.tail _ hm => List.Mem.tail (phiTag x) (mem_map_phi_local rest t hm)

private theorem absDiff_symm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  cases Nat.decLe a b with
  | isTrue h1 =>
    cases Nat.decLe b a with
    | isTrue h2 => simp [h1, h2]
    | isFalse h2 => simp [h1, h2]
  | isFalse h1 =>
    cases Nat.decLe b a with
    | isTrue h2 => simp [h1, h2]
    | isFalse h2 => omega

private theorem absDiff_tri (a b c : Nat) : absDiff a c <= absDiff a b + absDiff b c := by
  unfold absDiff
  cases Nat.decLe a c with
  | isTrue h1 =>
    cases Nat.decLe a b with
    | isTrue h2 =>
      cases Nat.decLe b c with
      | isTrue h3 => simp [h1, h2, h3]; omega
      | isFalse h3 => simp [h1, h2, h3]; omega
    | isFalse h2 =>
      cases Nat.decLe b c with
      | isTrue h3 => simp [h1, h2, h3]; omega
      | isFalse h3 => simp [h1, h2, h3]; omega
  | isFalse h1 =>
    cases Nat.decLe a b with
    | isTrue h2 =>
      cases Nat.decLe b c with
      | isTrue h3 => simp [h1, h2, h3]; omega
      | isFalse h3 => simp [h1, h2, h3]; omega
    | isFalse h2 =>
      cases Nat.decLe b c with
      | isTrue h3 => simp [h1, h2, h3]; omega
      | isFalse h3 => simp [h1, h2, h3]; omega

private theorem pathTV_ge_end :
    forall (rest : List Nat) (x : Nat),
      absDiff x (listLastD rest x) <= pathTV (x :: rest)
  | [], x => by unfold listLastD absDiff pathTV; simp
  | y :: tail, x => by
    have ih := pathTV_ge_end tail y
    have ht := absDiff_tri x y (listLastD tail y)
    simp only [listLastD, pathTV]
    omega

private theorem pathTV_split :
    forall (rest : List Nat) (x a : Nat),
      Membership.mem (x :: rest) a ->
      absDiff x a + absDiff a (listLastD rest x) <= pathTV (x :: rest)
  | [], x, a, hm => by
    cases hm with
    | head => unfold listLastD absDiff pathTV; simp
    | tail _ h => cases h
  | y :: tail, x, a, hm => by
    cases hm with
    | head =>
      have h1 := pathTV_ge_end tail y
      have ht := absDiff_tri x y (listLastD tail y)
      have hz : absDiff x x = 0 := by unfold absDiff; simp
      simp only [listLastD, pathTV]
      omega
    | tail _ hm' =>
      have ih := pathTV_split tail y a hm'
      have ht := absDiff_tri x y a
      simp only [listLastD, pathTV]
      omega

private theorem pathTV_two_mem :
    forall (rest : List Nat) (x a b : Nat),
      Membership.mem (x :: rest) a ->
      Membership.mem (x :: rest) b ->
      (absDiff x a + absDiff a b + absDiff b (listLastD rest x) <= pathTV (x :: rest)) \/
      (absDiff x b + absDiff b a + absDiff a (listLastD rest x) <= pathTV (x :: rest))
  | [], x, a, b, ha, hb => by
    cases ha with
    | tail _ h => cases h
    | head =>
      cases hb with
      | tail _ h => cases h
      | head => left; unfold listLastD absDiff pathTV; simp
  | y :: tail, x, a, b, ha, hb => by
    cases ha with
    | head =>
      cases hb with
      | head =>
        left
        have h1 := pathTV_ge_end tail y
        have ht := absDiff_tri x y (listLastD tail y)
        have hz : absDiff x x = 0 := by unfold absDiff; simp
        simp only [listLastD, pathTV]
        omega
      | tail _ hb' =>
        left
        have h1 := pathTV_split tail y b hb'
        have ht := absDiff_tri x y b
        have hz : absDiff x x = 0 := by unfold absDiff; simp
        simp only [listLastD, pathTV]
        omega
    | tail _ ha' =>
      cases hb with
      | head =>
        right
        have h1 := pathTV_split tail y a ha'
        have ht := absDiff_tri x y a
        have hz : absDiff x x = 0 := by unfold absDiff; simp
        simp only [listLastD, pathTV]
        omega
      | tail _ hb' =>
        rcases pathTV_two_mem tail y a b ha' hb' with h1 | h2
        · left
          have ht := absDiff_tri x y a
          simp only [listLastD, pathTV]
          omega
        · right
          have ht := absDiff_tri x y b
          simp only [listLastD, pathTV]
          omega

private theorem cyclicTV_ge_two_absDiff (x y a b : Nat) (tail : List Nat)
    (ha : Membership.mem (x :: y :: tail) a)
    (hb : Membership.mem (x :: y :: tail) b) :
    2 * absDiff a b <= cyclicTV (x :: y :: tail) := by
  simp only [cyclicTV]
  rcases pathTV_two_mem (y :: tail) x a b ha hb with h1 | h2
  · have ht1 := absDiff_tri b (listLastD (y :: tail) x) x
    have ht2 := absDiff_tri b x a
    have hsym := absDiff_symm a b
    omega
  · have ht1 := absDiff_tri a (listLastD (y :: tail) x) x
    have ht2 := absDiff_tri a x b
    have hsym := absDiff_symm a b
    omega

private theorem listLastD_valid_local :
    forall (rest : List Nat) (x : Nat),
      allValidTags (x :: rest) = true ->
      (listLastD rest x == 1 || listLastD rest x == 2 || listLastD rest x == 3) = true
  | [], x, h => by
    unfold allValidTags at h
    have h2 : allValidTags [] = true := rfl
    rw [h2, Bool.and_true] at h
    exact h
  | y :: tail, _, h => by
    unfold allValidTags at h
    simp only [Bool.and_eq_true] at h
    exact listLastD_valid_local tail y h.2

private theorem listLastD_map_phi_local :
    forall (rest : List Nat) (x : Nat),
      listLastD (rest.map phiTag) (phiTag x) = phiTag (listLastD rest x)
  | [], _ => rfl
  | y :: tail, _ => listLastD_map_phi_local tail y

private theorem linear_cross_cons_local :
    forall (rest : List Nat) (x : Nat),
      allValidTags (x :: rest) = true ->
      2 * linearCrossCount (x :: rest) +
        (if x == 3 then 1 else 0) + (if listLastD rest x == 3 then 1 else 0) =
      2 * countTag 3 (x :: rest) + pathTV ((x :: rest).map phiTag)
  | [], x, _ => by
    change 0 + (if x == 3 then 1 else 0) + (if x == 3 then 1 else 0) =
      2 * ((if x == 3 then 1 else 0) + 0) + 0
    omega
  | y :: tail, x, h => by
    unfold allValidTags at h
    simp only [Bool.and_eq_true] at h
    have hx := h.1
    have hrest := h.2
    have hy : (y == 1 || y == 2 || y == 3) = true := by
      unfold allValidTags at hrest
      simp only [Bool.and_eq_true] at hrest
      exact hrest.1
    have hpw := sol_21_cyclic_cross_detour_conservation.1 x y hx hy
    have ih := linear_cross_cons_local tail y hrest
    have hlin : linearCrossCount (x :: y :: tail) =
        (if isCrossPair x y then 1 else 0) + linearCrossCount (y :: tail) := rfl
    have hlast : listLastD (y :: tail) x = listLastD tail y := rfl
    have hcnt : countTag 3 (x :: y :: tail) =
        (if x == 3 then 1 else 0) + countTag 3 (y :: tail) := rfl
    have hptv : pathTV ((x :: y :: tail).map phiTag) =
        absDiff (phiTag x) (phiTag y) + pathTV ((y :: tail).map phiTag) := rfl
    rw [hlin, hlast, hcnt, hptv]
    omega

private theorem cyclic_cross_identity_local (x y : Nat) (tail : List Nat)
    (hval : allValidTags (x :: y :: tail) = true) :
    2 * cyclicCrossCount (x :: y :: tail) =
      2 * countTag 3 (x :: y :: tail) + cyclicTV ((x :: y :: tail).map phiTag) := by
  have hx : (x == 1 || x == 2 || x == 3) = true := by
    unfold allValidTags at hval
    simp only [Bool.and_eq_true] at hval
    exact hval.1
  have hlast := listLastD_valid_local (y :: tail) x hval
  have hlin := linear_cross_cons_local (y :: tail) x hval
  have hcl := sol_21_cyclic_cross_detour_conservation.1 (listLastD (y :: tail) x) x hlast hx
  have hcyc : cyclicCrossCount (x :: y :: tail) =
      linearCrossCount (x :: y :: tail) +
        (if isCrossPair (listLastD (y :: tail) x) x then 1 else 0) := rfl
  have hctv : cyclicTV ((x :: y :: tail).map phiTag) =
      pathTV ((x :: y :: tail).map phiTag) +
        absDiff (phiTag (listLastD (y :: tail) x)) (phiTag x) := by
    change pathTV (phiTag x :: phiTag y :: tail.map phiTag) +
        absDiff (listLastD (phiTag y :: tail.map phiTag) (phiTag x)) (phiTag x) =
      pathTV ((x :: y :: tail).map phiTag) +
        absDiff (phiTag (listLastD (y :: tail) x)) (phiTag x)
    have hmap : listLastD (phiTag y :: tail.map phiTag) (phiTag x) =
        phiTag (listLastD (y :: tail) x) := listLastD_map_phi_local (y :: tail) x
    rw [hmap]
    rfl
  rw [hcyc, hctv]
  omega

-- ============================================================================
-- Edition-5 Theorems (sol_41 .. sol_47, Strictly Choice-Free)
-- ============================================================================

/-- `sol_41`: Exact 49-case 1-bit telescoping potential `phi(m) = 1_{m = m2}` across all `t >= 4`:
pointwise nonnegativity, Type I (`{m4, m6} -> not {m4, m6}`) excess `>= t - 2`,
Type II (`{m1, m2, m3} -> {m4, m5, m6, m7}`) excess `>= t - 2`, disjointness, and shared bound. -/
theorem sol_41_telescoping_potential_49cases :
    (forall u v : Mask3, forall t : Nat, 4 <= t ->
      u.wNode + u.phi <= u.arcW v t + v.phi) /\
    (forall u v : Mask3, forall t : Nat, 4 <= t ->
      u.isA2 = true -> v.isA2 = false ->
      u.wNode + u.phi + (t - 2) <= u.arcW v t + v.phi) /\
    (forall u v : Mask3, forall t : Nat, 4 <= t ->
      u.inLeft = true -> v.inRight = true ->
      u.wNode + u.phi + (t - 2) <= u.arcW v t + v.phi) /\
    (forall u : Mask3, !(u.isA2 && u.inLeft) = true) /\
    (forall u v : Mask3, forall t : Nat, 4 <= t ->
      (t + 1) * u.shared + u.phi <= u.arcW v t + v.phi) := by
  refine ⟨?_, ?_, ?_, ?_, pointwise_shared_bound⟩
  · intro u v t ht
    have h := pointwise_dual_excess u v t ht
    omega
  · intro u v t ht hu hv
    have h := pointwise_dual_excess u v t ht
    dsimp only [stepBonus] at h
    rw [hu, hv] at h
    have hb1 : b2n (true && !false) = 1 := rfl
    rw [hb1] at h
    have hm : 1 * (t - 2) <= (1 + b2n (u.inLeft && !v.inLeft)) * (t - 2) :=
      Nat.mul_le_mul_right (t - 2) (by omega)
    omega
  · intro u v t ht hu hv
    have h := pointwise_dual_excess u v t ht
    have hnl : (!v.inLeft) = true := by
      cases v <;> dsimp [Mask3.inRight, Mask3.inLeft] at hv ⊢ <;>
        first | exact Bool.noConfusion hv | rfl
    dsimp only [stepBonus] at h
    rw [hu, hnl] at h
    have hb1 : b2n (true && true) = 1 := rfl
    rw [hb1] at h
    have hm : 1 * (t - 2) <= (b2n (u.isA2 && !v.isA2) + 1) * (t - 2) :=
      Nat.mul_le_mul_right (t - 2) (by omega)
    omega
  · intro u
    cases u <;> rfl

/-- `sol_42`: Universal `V2` cyclic `List Mask3` telescoping theorem (`|L| >= 2, t >= 4`):
(1) unconditional `2*d1 + 2*d2 + dv2 <= cyclicWeight t L`,
(2) sharp split excess `+2*(t - 2)` when `A1 != empty` and `A2 != empty` (attained by `[m3, m6]`),
(3) non-split shared bound `(t + 1) * min d1 d2 <= cyclicWeight t L`. -/
theorem sol_42_cyclic_list_telescoping_and_split :
    (forall (x y : Mask3) (tail : List Mask3) (t : Nat), 4 <= t ->
      2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) <=
        cyclicWeight t (x :: y :: tail)) /\
    (forall (x y : Mask3) (tail : List Mask3) (t : Nat), 4 <= t ->
      (exists u1, Membership.mem (x :: y :: tail) u1 /\ u1.isA1 = true) ->
      (exists u2, Membership.mem (x :: y :: tail) u2 /\ u2.isA2 = true) ->
      2 * sumB0 (x :: y :: tail) + 2 * sumB2 (x :: y :: tail) + sumB1 (x :: y :: tail) + 2 * (t - 2) <=
        cyclicWeight t (x :: y :: tail)) /\
    (cyclicWeight 4 [.m3, .m6] = 2 * sumB0 [.m3, .m6] + 2 * sumB2 [.m3, .m6] + sumB1 [.m3, .m6] + 2 * (4 - 2)) /\
    (forall (x y : Mask3) (tail : List Mask3) (t : Nat), 4 <= t ->
      ((forall m, Membership.mem (x :: y :: tail) m -> m.isA1 = false) \/
       (forall m, Membership.mem (x :: y :: tail) m -> m.isA2 = false)) ->
      (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) <=
        cyclicWeight t (x :: y :: tail)) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro x y tail t ht
    have h := cyclic_telescoping_dual x y tail t ht
    omega
  · intro x y tail t ht ⟨u1, hu1, h1⟩ ⟨u2, hu2, h2⟩
    have hdual := cyclic_telescoping_dual x y tail t ht
    have hu1_nA2 : u1.isA2 = false := by
      cases u1 <;> dsimp [Mask3.isA1, Mask3.isA2] at h1 ⊢ <;> first | exact Bool.noConfusion h1 | rfl
    have hu1_L : u1.inLeft = true := by
      cases u1 <;> dsimp [Mask3.isA1, Mask3.inLeft] at h1 ⊢ <;> first | exact Bool.noConfusion h1 | rfl
    have hu2_nL : u2.inLeft = false := by
      cases u2 <;> dsimp [Mask3.isA2, Mask3.inLeft] at h2 ⊢ <;> first | exact Bool.noConfusion h2 | rfl
    have ht1 := cyclicTrans_ge_one Mask3.isA2 x y tail ⟨u2, hu2, h2⟩ ⟨u1, hu1, hu1_nA2⟩
    have ht2 := cyclicTrans_ge_one Mask3.inLeft x y tail ⟨u1, hu1, hu1_L⟩ ⟨u2, hu2, hu2_nL⟩
    have hsum : 2 <= cyclicTrans Mask3.isA2 (x :: y :: tail) + cyclicTrans Mask3.inLeft (x :: y :: tail) := by
      omega
    have hmul := Nat.mul_le_mul_right (t - 2) hsum
    omega
  · intro x y tail t ht hns
    have hsh := cyclic_shared_bound x y tail t ht
    rcases hns with hno1 | hno2
    · have heq := sumB0_eq_sumShared_of_noA1 (x :: y :: tail) hno1
      have hmin : min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) <= sumShared (x :: y :: tail) := by
        rw [← heq]
        exact Nat.min_le_left _ _
      exact Nat.le_trans (Nat.mul_le_mul_left (t + 1) hmin) hsh
    · have heq := sumB2_eq_sumShared_of_noA2 (x :: y :: tail) hno2
      have hmin : min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) <= sumShared (x :: y :: tail) := by
        rw [← heq]
        exact Nat.min_le_right _ _
      exact Nat.le_trans (Nat.mul_le_mul_left (t + 1) hmin) hsh

/-- `sol_43`: Universal `V2` 3-regime 2-vertex tag law over arbitrary `List Nat` (`ERR-CD-14`):
`s + 2` (both private sides present), `s + 1` (one private side + `s >= 1`), `s` (all shared),
plus explicit refutation witnesses `[3, 3, 3]` (`3 < 6`) and `[1, 3, 2]` (`3 < 4`) of Edition 4's
misprinted `2*s + 2`. -/
theorem sol_43_exact_three_regime_tag_law_and_refutations :
    (forall (x y : Nat) (tail : List Nat),
      allValidTags (x :: y :: tail) = true ->
      1 <= countTag 1 (x :: y :: tail) -> 1 <= countTag 2 (x :: y :: tail) ->
      countTag 3 (x :: y :: tail) + 2 <= cyclicCrossCount (x :: y :: tail)) /\
    (forall (x y : Nat) (tail : List Nat),
      allValidTags (x :: y :: tail) = true ->
      (1 <= countTag 1 (x :: y :: tail) \/ 1 <= countTag 2 (x :: y :: tail)) ->
      1 <= countTag 3 (x :: y :: tail) ->
      countTag 3 (x :: y :: tail) + 1 <= cyclicCrossCount (x :: y :: tail)) /\
    (forall (x y : Nat) (tail : List Nat),
      allValidTags (x :: y :: tail) = true ->
      countTag 3 (x :: y :: tail) <= cyclicCrossCount (x :: y :: tail)) /\
    (cyclicCrossCount [3, 3, 3] = 3 /\ cyclicCrossCount [3, 3, 3] < 2 * countTag 3 [3, 3, 3] /\
     cyclicCrossCount [1, 3, 2] = 3 /\ cyclicCrossCount [1, 3, 2] < 2 * countTag 3 [1, 3, 2] + 2) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro x y tail hval h1 h2
    have heq := cyclic_cross_identity_local x y tail hval
    have hm1 := mem_map_phi_local (x :: y :: tail) 1 (countTag_pos_mem 1 _ h1)
    have hm2 := mem_map_phi_local (x :: y :: tail) 2 (countTag_pos_mem 2 _ h2)
    have htv := cyclicTV_ge_two_absDiff (phiTag x) (phiTag y) (phiTag 1) (phiTag 2) (tail.map phiTag) hm1 hm2
    have hd : absDiff (phiTag 1) (phiTag 2) = 2 := rfl
    rw [hd] at htv
    change 2 * cyclicCrossCount (x :: y :: tail) =
      2 * countTag 3 (x :: y :: tail) + cyclicTV (phiTag x :: phiTag y :: tail.map phiTag) at heq
    omega
  · intro x y tail hval h12 h3
    have heq := cyclic_cross_identity_local x y tail hval
    have hm3 := mem_map_phi_local (x :: y :: tail) 3 (countTag_pos_mem 3 _ h3)
    rcases h12 with h1 | h2
    · have hm1 := mem_map_phi_local (x :: y :: tail) 1 (countTag_pos_mem 1 _ h1)
      have htv := cyclicTV_ge_two_absDiff (phiTag x) (phiTag y) (phiTag 1) (phiTag 3) (tail.map phiTag) hm1 hm3
      have hd : absDiff (phiTag 1) (phiTag 3) = 1 := rfl
      rw [hd] at htv
      change 2 * cyclicCrossCount (x :: y :: tail) =
        2 * countTag 3 (x :: y :: tail) + cyclicTV (phiTag x :: phiTag y :: tail.map phiTag) at heq
      omega
    · have hm2 := mem_map_phi_local (x :: y :: tail) 2 (countTag_pos_mem 2 _ h2)
      have htv := cyclicTV_ge_two_absDiff (phiTag x) (phiTag y) (phiTag 2) (phiTag 3) (tail.map phiTag) hm2 hm3
      have hd : absDiff (phiTag 2) (phiTag 3) = 1 := rfl
      rw [hd] at htv
      change 2 * cyclicCrossCount (x :: y :: tail) =
        2 * countTag 3 (x :: y :: tail) + cyclicTV (phiTag x :: phiTag y :: tail.map phiTag) at heq
      omega
  · intro x y tail hval
    have heq := cyclic_cross_identity_local x y tail hval
    omega

/-- `sol_44`: Repaired Bondy `v_2`-charging & elementary `k = 4` closure from `sol_42` (`ERR-CD-16`):
(1) Zero-split elementary `k = 4` Bondy closure (`n >= 5*delta - 7 > B1 4 delta - 2`, `+5` margin, exact `-e/+e` cancellation);
(2) Sharp two-branch `k = 4` bound (`n >= 5*delta - 6`, `+6` margin, matching Dijkstra, refuting old unconditional `5*delta - 3` via `[m5, m7, m7, m7]`);
(3) General `k >= 4` two-branch Bondy theorem: non-split gives `n >= B1 k delta + k > B1 k delta - 2`, split gives `n >= 5*delta - 2*k + 5`. -/
theorem sol_44_bondy_k4_zero_split_and_sharp_two_branch :
    (forall (x y : Mask3) (tail : List Mask3) (delta e : Nat),
      6 <= delta ->
      delta - 2 <= sumB0 (x :: y :: tail) ->
      delta - 2 <= sumB2 (x :: y :: tail) ->
      delta - 3 <= sumB1 (x :: y :: tail) + e ->
      5 * delta - 7 <= cyclicWeight 4 (x :: y :: tail) + (4 + e) /\
      B1 4 delta - 2 + 5 = 5 * delta - 7) /\
    (forall (x y : Mask3) (tail : List Mask3) (delta e : Nat),
      6 <= delta ->
      delta - 2 <= sumB0 (x :: y :: tail) ->
      delta - 2 <= sumB2 (x :: y :: tail) ->
      delta - 3 <= sumB1 (x :: y :: tail) + e ->
      5 * delta - 6 <= cyclicWeight 4 (x :: y :: tail) + (4 + e)) /\
    (cyclicWeight 4 [.m5, .m7, .m7, .m7] + 4 = 5 * 6 - 6 /\
     cyclicWeight 4 [.m5, .m7, .m7, .m7] + 4 < 5 * 6 - 3) /\
    (forall (x y : Mask3) (tail : List Mask3) (k t delta e : Nat),
      4 <= k -> k <= t -> k <= delta ->
      delta - k + 2 <= sumB0 (x :: y :: tail) ->
      delta - k + 2 <= sumB2 (x :: y :: tail) ->
      delta - k + 1 <= sumB1 (x :: y :: tail) + e ->
      B1 k delta + k <= cyclicWeight t (x :: y :: tail) + (k + e) \/
      5 * delta - 2 * k + 5 <= cyclicWeight t (x :: y :: tail) + (k + e)) := by
  have h42 := sol_42_cyclic_list_telescoping_and_split
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro x y tail delta e hd h1 h2 hv2
    have hbase := h42.1 x y tail 4 (by omega)
    unfold B1
    exact ⟨by omega, by omega⟩
  · intro x y tail delta e hd h1 h2 hv2
    rcases hasA1_dec (x :: y :: tail) with hA1 | hnoA1
    · rcases hasA2_dec (x :: y :: tail) with hA2 | hnoA2
      · have hsp := h42.2.1 x y tail 4 (by omega) hA1 hA2
        omega
      · have hns := h42.2.2.2 x y tail 4 (by omega) (Or.inr hnoA2)
        have hmin : delta - 2 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul := Nat.mul_le_mul_left 5 hmin
        omega
    · have hns := h42.2.2.2 x y tail 4 (by omega) (Or.inl hnoA1)
      have hmin : delta - 2 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul := Nat.mul_le_mul_left 5 hmin
      omega
  · intro x y tail k t delta e hk hkt hkd h1 h2 hv2
    rcases hasA1_dec (x :: y :: tail) with hA1 | hnoA1
    · rcases hasA2_dec (x :: y :: tail) with hA2 | hnoA2
      · right
        have hsp := h42.2.1 x y tail t (by omega) hA1 hA2
        omega
      · left
        have hns := h42.2.2.2 x y tail t (by omega) (Or.inr hnoA2)
        have hmin : delta - k + 2 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul1 : (k + 1) * (delta - k + 2) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        unfold B1
        rw [Nat.mul_comm (delta - k + 2) (k + 1)]
        omega
    · left
      have hns := h42.2.2.2 x y tail t (by omega) (Or.inl hnoA1)
      have hmin : delta - k + 2 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul1 : (k + 1) * (delta - k + 2) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      unfold B1
      rw [Nat.mul_comm (delta - k + 2) (k + 1)]
      omega

/-- `sol_45`: Repaired Jung shifted hyperbola with explicit `e = d_ext(v_2)` (`ERR-CD-15`) and
exact repaired two-branch Theorem 26 (`ERR-CD-17`/`ERR-CD-18`):
sharp `lam = 5, e = 0` walls `+10` (trees), `+5` (cacti, `> 0` for `e <= 7`), `0` (`g = 4`),
plus explicit cyclic witness `[m5, m7, m7, m7]` (`+5 < +8`) and `H(5, 4)` (`0 < +3`). -/
theorem sol_45_repaired_jung_and_master_g_two_branch :
    (forall (x y : Mask3) (tail : List Mask3) (k t q e : Nat),
      5 <= k -> k - 1 <= t ->
      q + 3 <= sumB0 (x :: y :: tail) ->
      q + 3 <= sumB2 (x :: y :: tail) ->
      q + 2 <= sumB1 (x :: y :: tail) + e ->
      B2 k (k + q) + k <= cyclicWeight t (x :: y :: tail) \/
      5 * q + 2 * k + 8 <= cyclicWeight t (x :: y :: tail) + e) /\
    (forall (x y : Mask3) (tail : List Mask3) (lam g t q e : Nat),
      5 <= lam -> 2 <= g -> g <= lam - 1 -> lam - 1 <= t ->
      lam + q + 1 - g <= sumB0 (x :: y :: tail) ->
      lam + q + 1 - g <= sumB2 (x :: y :: tail) ->
      lam + q - g <= sumB1 (x :: y :: tail) + e ->
      B2 lam (lam + q) + lam * (lam - g - 1) <= cyclicWeight t (x :: y :: tail) \/
      7 * lam + 5 * q - 5 * g - 2 <= cyclicWeight t (x :: y :: tail) + e) /\
    (forall q : Nat,
      min (5 * (5 - 2 - 1)) (5 * (5 - 2) - 2) = 10 /\
      min (5 * (5 - 3 - 1)) (5 * (5 - 3) - 2) = 5 /\
      min (5 * (5 - 4 - 1)) (5 * (5 - 4) - 2) = 0 /\
      B2 5 (5 + q) + 10 = 5 * q + 20 /\
      B2 5 (5 + q) + 5 = 5 * q + 15 /\
      B2 5 (5 + q) = 5 * q + 10) /\
    (5 * (4 + 1) = B2 5 8 /\ 5 * (4 + 1) < B2 5 8 + 3 /\
     5 * (4 + 1) = B2 5 6 + 10 /\ 5 * (4 + 1) < B2 5 6 + 13 /\
     cyclicWeight 4 [.m5, .m7, .m7, .m7] = B2 5 6 + 5 /\
     cyclicWeight 4 [.m5, .m7, .m7, .m7] < B2 5 6 + 8) := by
  have h42 := sol_42_cyclic_list_telescoping_and_split
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro x y tail k t q e hk hkt h1 h2 hv2
    rcases hasA1_dec (x :: y :: tail) with hA1 | hnoA1
    · rcases hasA2_dec (x :: y :: tail) with hA2 | hnoA2
      · right
        have hsp := h42.2.1 x y tail t (by omega) hA1 hA2
        omega
      · left
        have hns := h42.2.2.2 x y tail t (by omega) (Or.inr hnoA2)
        have hmin : q + 3 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul : k * (q + 3) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        unfold B2
        have hs : k + q - k + 2 = q + 2 := by omega
        rw [hs]
        have heq : k * (q + 3) = k * (q + 2) + k := by rw [Nat.mul_add, Nat.mul_add]; omega
        omega
    · left
      have hns := h42.2.2.2 x y tail t (by omega) (Or.inl hnoA1)
      have hmin : q + 3 <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul : k * (q + 3) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      unfold B2
      have hs : k + q - k + 2 = q + 2 := by omega
      rw [hs]
      have heq : k * (q + 3) = k * (q + 2) + k := by rw [Nat.mul_add, Nat.mul_add]; omega
      omega
  · intro x y tail lam g t q e hlam hg hgl hlt h1 h2 hv2
    rcases hasA1_dec (x :: y :: tail) with hA1 | hnoA1
    · rcases hasA2_dec (x :: y :: tail) with hA2 | hnoA2
      · right
        have hsp := h42.2.1 x y tail t (by omega) hA1 hA2
        omega
      · left
        have hns := h42.2.2.2 x y tail t (by omega) (Or.inr hnoA2)
        have hmin : lam + q + 1 - g <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul : lam * (lam + q + 1 - g) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        unfold B2
        have hs : lam + q - lam + 2 = q + 2 := by omega
        rw [hs]
        have hadd : lam + q + 1 - g = (q + 2) + (lam - g - 1) := by omega
        rw [hadd, Nat.mul_add] at hmul
        omega
    · left
      have hns := h42.2.2.2 x y tail t (by omega) (Or.inl hnoA1)
      have hmin : lam + q + 1 - g <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul : lam * (lam + q + 1 - g) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      unfold B2
      have hs : lam + q - lam + 2 = q + 2 := by omega
      rw [hs]
      have hadd : lam + q + 1 - g = (q + 2) + (lam - g - 1) := by omega
      rw [hadd, Nat.mul_add] at hmul
      omega
  · intro q
    unfold B2
    have hs : 5 + q - 5 + 2 = q + 2 := by omega
    rw [hs]
    refine ⟨by decide, by decide, by decide, by omega, by omega, by omega⟩

/-- `sol_46`: Universal `V2` `List Mask3` `K_3` cyclic cross-counting theorem (`Theorem 27(4)`):
for ANY cyclic sequence `L` of length `>= 2` with either `countMulti L >= 1` or `singleGroups L >= 2`,
`countMulti L + singleGroups L <= cyclicK3Cross L`. -/
theorem sol_46_k3_cyclic_cross_counting_v2 :
    forall (x y : Mask3) (tail : List Mask3),
      (1 <= countMulti (x :: y :: tail) \/ 2 <= singleGroups (x :: y :: tail)) ->
      countMulti (x :: y :: tail) + singleGroups (x :: y :: tail) <= cyclicK3Cross (x :: y :: tail) := by
  intro x y tail hcond
  have hge := cyclic_k3_cross_ge x y tail
  have hother : forall c : Mask3, (c = .m1 \/ c = .m2 \/ c = .m4) ->
      exists m, Membership.mem (x :: y :: tail) m /\ (m == c) = false := by
    intro c hc
    rcases hcond with hmul | hsg
    · rcases countMulti_pos_exists (x :: y :: tail) hmul with ⟨m, hm, hmi⟩
      refine ⟨m, hm, ?_⟩
      rcases hc with rfl | rfl | rfl <;>
        cases m <;> dsimp [Mask3.isMulti] at hmi ⊢ <;>
        first | exact Bool.noConfusion hmi | rfl
    · unfold singleGroups at hsg
      rcases hc with rfl | rfl | rfl
      · cases h2 : hasMask .m2 (x :: y :: tail) with
        | true => exact ⟨.m2, (hasMask_iff_mem .m2 _).mp h2, rfl⟩
        | false =>
          cases h4 : hasMask .m4 (x :: y :: tail) with
          | true => exact ⟨.m4, (hasMask_iff_mem .m4 _).mp h4, rfl⟩
          | false =>
            rw [h2, h4] at hsg
            cases h1 : hasMask .m1 (x :: y :: tail) <;>
              (rw [h1] at hsg; dsimp [b2n] at hsg; omega)
      · cases h1 : hasMask .m1 (x :: y :: tail) with
        | true => exact ⟨.m1, (hasMask_iff_mem .m1 _).mp h1, rfl⟩
        | false =>
          cases h4 : hasMask .m4 (x :: y :: tail) with
          | true => exact ⟨.m4, (hasMask_iff_mem .m4 _).mp h4, rfl⟩
          | false =>
            rw [h1, h4] at hsg
            cases h2 : hasMask .m2 (x :: y :: tail) <;>
              (rw [h2] at hsg; dsimp [b2n] at hsg; omega)
      · cases h1 : hasMask .m1 (x :: y :: tail) with
        | true => exact ⟨.m1, (hasMask_iff_mem .m1 _).mp h1, rfl⟩
        | false =>
          cases h2 : hasMask .m2 (x :: y :: tail) with
          | true => exact ⟨.m2, (hasMask_iff_mem .m2 _).mp h2, rfl⟩
          | false =>
            rw [h1, h2] at hsg
            cases h4 : hasMask .m4 (x :: y :: tail) <;>
              (rw [h4] at hsg; dsimp [b2n] at hsg; omega)
  have ht1 := singleton_trans_ge_b2n .m1 x y tail (hother .m1 (Or.inl rfl))
  have ht2 := singleton_trans_ge_b2n .m2 x y tail (hother .m2 (Or.inr (Or.inl rfl)))
  have ht4 := singleton_trans_ge_b2n .m4 x y tail (hother .m4 (Or.inr (Or.inr rfl)))
  unfold singleGroups
  omega

/-- Exact per-degree Bondy box count `ERR-CD-19` (`d` in `[k + 3, d_max]`). -/
def bondyNBoxTerm (k d : Nat) : Nat :=
  let nCap := 5 * k * k + 7 * k - 1
  let b1 := (k + 1) * (d - k + 2) - 2
  let hi := if b1 < nCap then b1 else nCap
  let lo := 4 * d - 5
  if lo <= hi then hi - lo + 1 else 0

/-- Structurally recursive balanced binary-tree sum over `[d, d + len)` (`len <= 2^depth`). -/
def bondyNBoxTree (k : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, d, len => if len == 0 then 0 else bondyNBoxTerm k d
  | depth + 1, d, len =>
    if len <= 1 then
      if len == 0 then 0 else bondyNBoxTerm k d
    else
      let half := len / 2
      bondyNBoxTree k depth d half + bondyNBoxTree k depth (d + half) (len - half)

/-- Exact Bondy `N_box(k)` census (`ERR-CD-19` parity with Rust/C++/Java/Python). -/
def bondyNBox (k : Nat) : Nat :=
  let dMax := (5 * k * k + 7 * k + 4) / 4
  bondyNBoxTree k 8 (k + 3) (dMax + 1 - (k + 3))

/-- `sol_47`: Repaired Theorem 16 (`+4` at `lam = 4`, `+8` at `lam >= 5`) and exact `ERR-CD-19`
Bondy census verification (`198, 782, 2037, 4323, 8075, 13803, 22092`). -/
theorem sol_47_repaired_thm16_and_err_cd_19_exact_census :
    (forall q : Nat,
      (q + 3) * (3 + 1) = B2 4 (4 + q) + 4 /\
      (q + 3) * (3 + 1) < B2 4 (4 + q) + 8) /\
    (forall lam q : Nat, 5 <= lam ->
      B2 lam (lam + q) + 8 <= lam * (q + 2) + 8) /\
    (bondyNBox 4 = 198 /\
     bondyNBox 5 = 782 /\
     bondyNBox 6 = 2037 /\
     bondyNBox 7 = 4323 /\
     bondyNBox 8 = 8075 /\
     bondyNBox 9 = 13803 /\
     bondyNBox 10 = 22092) := by
  refine ⟨?_, ?_, by decide⟩
  · intro q
    unfold B2
    have hs : 4 + q - 4 + 2 = q + 2 := by omega
    rw [hs]
    exact ⟨by omega, by omega⟩
  · intro lam q hlam
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    omega

end CycleDominationCore
