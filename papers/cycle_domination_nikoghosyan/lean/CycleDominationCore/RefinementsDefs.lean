/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-!
# Paper #19 Pure-Init Choice-Free Definitions & Shared Helpers

Shared definitions for the Edition-4 Cycle Domination, Kelmans Path Lifting,
Full-Domain Sharpness, and Open-Frontier Closed-Form Reductions suite (`sol_01`–`sol_40`),
repairing `ERR-CD-06` (canonical `module` + `Ergentics LLC` Apache-2.0 headers) and
providing kernel-computable witnesses on `Fin 5`, `Fin 6`, `Fin 8`, and `Fin 12`
with strictly `0 Classical.choice`, `0 sorryAx`, and `0 Lean.ofReduceBool`.
-/

@[expose] public section

namespace CycleDominationCore

-- ============================================================================
-- Core Polynomials, Dual Involutions & Simple-Graph Path Definitions
-- ============================================================================

def B1 (lam delta : Nat) : Nat := (delta - lam + 2) * (lam + 1)
def B2 (lam delta : Nat) : Nat := lam * (delta - lam + 2)
def mu1 (lam delta : Nat) : Nat := delta - lam + 1
def mu2 (lam delta : Nat) : Nat := delta - lam + 2

def absDiff (a b : Nat) : Nat := if a <= b then b - a else a - b

def isPrivU {V : Type} [DecidableEq V] (adj : V -> V -> Bool) (u v w : V) : Bool :=
  adj u w && !(adj v w) && !(decide (w = v))

def kelmansAdj {V : Type} [DecidableEq V] (adj : V -> V -> Bool) (u v a b : V) : Bool :=
  if a = u && isPrivU adj u v b then false
  else if b = u && isPrivU adj u v a then false
  else if a = v && isPrivU adj u v b then true
  else if b = v && isPrivU adj u v a then true
  else adj a b

def IsWalk {V : Type} (adj : V -> V -> Bool) : List V -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => adj a b = true /\ IsWalk adj (b :: rest)

def IsNodup {V : Type} : List V -> Prop
  | [] => True
  | a :: rest => (Not (Membership.mem rest a)) /\ IsNodup rest

def IsSimplePath {V : Type} (adj : V -> V -> Bool) (x y : V) (p : List V) : Prop :=
  p.head? = some x /\ p.getLast? = some y /\ IsWalk adj p /\ IsNodup p

-- ============================================================================
-- Finite Witness Graphs: Fin 5 (G_5^cut), Fin 6 (G_6), Fin 8 (G_8^bridge), Fin 12 (G_12^dbl)
-- ============================================================================

def g6Adj (a b : Fin 6) : Bool :=
  let pair (p q : Nat) : Bool := (a.val == p && b.val == q) || (a.val == q && b.val == p)
  pair 0 5 || pair 5 3 || pair 3 0 || pair 0 2 || pair 2 4 || pair 4 1 || pair 5 1

def f0 : Fin 6 := Fin.mk 0 (by omega)
def f1 : Fin 6 := Fin.mk 1 (by omega)
def f2 : Fin 6 := Fin.mk 2 (by omega)
def f3 : Fin 6 := Fin.mk 3 (by omega)
def f4 : Fin 6 := Fin.mk 4 (by omega)
def f5 : Fin 6 := Fin.mk 5 (by omega)

def hasPathOfLenAux (adj : Fin 6 -> Fin 6 -> Bool) (target : Fin 6)
    (cur : Fin 6) (vis : Fin 6 -> Bool) (remEdges : Nat) : Bool :=
  match remEdges with
  | 0 => cur.val == target.val
  | k + 1 =>
    let step (nxt : Fin 6) : Bool :=
      if adj cur nxt && !(vis nxt) then
        hasPathOfLenAux adj target nxt (fun z => if z.val == nxt.val then true else vis z) k
      else false
    step f0 || step f1 || step f2 || step f3 || step f4 || step f5

def hasSimplePathLen6 (adj : Fin 6 -> Fin 6 -> Bool) (x y : Fin 6) (len : Nat) : Bool :=
  hasPathOfLenAux adj y x (fun z => z.val == x.val) len

def stepReach6 (adj : Fin 6 -> Fin 6 -> Bool) (ban : Fin 6) (reach : Fin 6 -> Bool) : Fin 6 -> Bool :=
  fun v =>
    if v.val == ban.val then false
    else if reach v then true
    else
      (reach f0 && adj f0 v) || (reach f1 && adj f1 v) || (reach f2 && adj f2 v) ||
      (reach f3 && adj f3 v) || (reach f4 && adj f4 v) || (reach f5 && adj f5 v)

def isConnectedWithout6 (adj : Fin 6 -> Fin 6 -> Bool) (ban : Fin 6) : Bool :=
  let start : Fin 6 := if ban.val == 0 then f1 else f0
  let r0 : Fin 6 -> Bool := fun z => z.val == start.val
  let r1 := stepReach6 adj ban r0
  let r2 := stepReach6 adj ban r1
  let r3 := stepReach6 adj ban r2
  let r4 := stepReach6 adj ban r3
  let r5 := stepReach6 adj ban r4
  let ok (z : Fin 6) : Bool := (z.val == ban.val) || r5 z
  ok f0 && ok f1 && ok f2 && ok f3 && ok f4 && ok f5

def is2Connected6 (adj : Fin 6 -> Fin 6 -> Bool) : Bool :=
  isConnectedWithout6 adj f0 && isConnectedWithout6 adj f1 &&
  isConnectedWithout6 adj f2 && isConnectedWithout6 adj f3 &&
  isConnectedWithout6 adj f4 && isConnectedWithout6 adj f5

def listLastD : List Nat -> Nat -> Nat
  | [], d => d
  | a :: rest, _ => listLastD rest a

def pathTV : List Nat -> Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => absDiff a b + pathTV (b :: rest)

def cyclicTV : List Nat -> Nat
  | [] => 0
  | [_] => 0
  | a :: rest => pathTV (a :: rest) + absDiff (listLastD rest a) a

def sumOneTo : Nat -> Nat
  | 0 => 0
  | m + 1 => sumOneTo m + (m + 1)

def sumArith4 (r : Nat) : Nat -> Nat
  | 0 => 0
  | m + 1 => sumArith4 r m + (r + 1 + 4 * m)

def phiTag (x : Nat) : Nat :=
  if x == 1 then 0
  else if x == 3 then 1
  else 2

def isCrossPair (x y : Nat) : Bool :=
  ((x == 1 || x == 3) && (y == 2 || y == 3)) ||
  ((x == 2 || x == 3) && (y == 1 || y == 3))

def linearCrossCount : List Nat -> Nat
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if isCrossPair x y then 1 else 0) + linearCrossCount (y :: rest)

def cyclicCrossCount : List Nat -> Nat
  | [] => 0
  | [_] => 0
  | x :: rest =>
    linearCrossCount (x :: rest) + (if isCrossPair (listLastD rest x) x then 1 else 0)

def countTag (tag : Nat) : List Nat -> Nat
  | [] => 0
  | x :: rest => (if x == tag then 1 else 0) + countTag tag rest

def allValidTags : List Nat -> Bool
  | [] => true
  | x :: rest => (x == 1 || x == 2 || x == 3) && allValidTags rest

def k0 : Fin 5 := Fin.mk 0 (by omega)
def k1 : Fin 5 := Fin.mk 1 (by omega)
def k2 : Fin 5 := Fin.mk 2 (by omega)
def k3 : Fin 5 := Fin.mk 3 (by omega)
def k4 : Fin 5 := Fin.mk 4 (by omega)

def g5cutAdj (a b : Fin 5) : Bool :=
  match a.val, b.val with
  | 0, 1 | 1, 0 => true
  | 0, 2 | 2, 0 => true
  | 1, 2 | 2, 1 => true
  | 0, 3 | 3, 0 => true
  | 3, 4 | 4, 3 => true
  | 4, 1 | 1, 4 => true
  | _, _ => false

def e0 : Fin 8 := Fin.mk 0 (by omega)
def e1 : Fin 8 := Fin.mk 1 (by omega)
def e2 : Fin 8 := Fin.mk 2 (by omega)
def e3 : Fin 8 := Fin.mk 3 (by omega)
def e4 : Fin 8 := Fin.mk 4 (by omega)
def e5 : Fin 8 := Fin.mk 5 (by omega)
def e6 : Fin 8 := Fin.mk 6 (by omega)
def e7 : Fin 8 := Fin.mk 7 (by omega)

def g8bridgeAdj (a b : Fin 8) : Bool :=
  let pair (p q : Nat) : Bool := (a.val == p && b.val == q) || (a.val == q && b.val == p)
  pair 0 1 || pair 0 2 || pair 2 3 || pair 3 4 || pair 4 1 ||
  pair 0 5 || pair 5 6 || pair 6 7 || pair 7 1 || pair 3 6 ||
  pair 0 3 || pair 1 3

def stepReach8 (adj : Fin 8 -> Fin 8 -> Bool) (ban : Fin 8) (reach : Fin 8 -> Bool) : Fin 8 -> Bool :=
  fun v =>
    if v.val == ban.val then false
    else if reach v then true
    else
      (reach e0 && adj e0 v) || (reach e1 && adj e1 v) || (reach e2 && adj e2 v) ||
      (reach e3 && adj e3 v) || (reach e4 && adj e4 v) || (reach e5 && adj e5 v) ||
      (reach e6 && adj e6 v) || (reach e7 && adj e7 v)

def isConnectedWithout8 (adj : Fin 8 -> Fin 8 -> Bool) (ban : Fin 8) : Bool :=
  let start : Fin 8 := if ban.val == 0 then e1 else e0
  let r0 : Fin 8 -> Bool := fun z => z.val == start.val
  let r1 := stepReach8 adj ban r0
  let r2 := stepReach8 adj ban r1
  let r3 := stepReach8 adj ban r2
  let r4 := stepReach8 adj ban r3
  let r5 := stepReach8 adj ban r4
  let r6 := stepReach8 adj ban r5
  let r7 := stepReach8 adj ban r6
  let ok (z : Fin 8) : Bool := (z.val == ban.val) || r7 z
  ok e0 && ok e1 && ok e2 && ok e3 && ok e4 && ok e5 && ok e6 && ok e7

def is2Connected8 (adj : Fin 8 -> Fin 8 -> Bool) : Bool :=
  isConnectedWithout8 adj e0 && isConnectedWithout8 adj e1 &&
  isConnectedWithout8 adj e2 && isConnectedWithout8 adj e3 &&
  isConnectedWithout8 adj e4 && isConnectedWithout8 adj e5 &&
  isConnectedWithout8 adj e6 && isConnectedWithout8 adj e7

def hasCycleFrom8Aux (adj : Fin 8 -> Fin 8 -> Bool) (start cur : Fin 8)
    (vis : Fin 8 -> Bool) (remSteps : Nat) : Bool :=
  match remSteps with
  | 0 => adj cur start
  | k + 1 =>
    let step (nxt : Fin 8) : Bool :=
      if start.val < nxt.val && adj cur nxt && !(vis nxt) then
        hasCycleFrom8Aux adj start nxt (fun z => if z.val == nxt.val then true else vis z) k
      else false
    step e0 || step e1 || step e2 || step e3 || step e4 || step e5 || step e6 || step e7

def hasCycleLen8 (adj : Fin 8 -> Fin 8 -> Bool) (len : Nat) : Bool :=
  match len with
  | 0 | 1 | 2 => false
  | m + 1 =>
    let check (s : Fin 8) : Bool :=
      hasCycleFrom8Aux adj s s (fun z => z.val == s.val) m
    check e0 || check e1 || check e2 || check e3 || check e4 || check e5

-- ============================================================================
-- Edition-4 (H6-H10) Definitions: Iterated Kelmans Floor & Fin 12 G_12^dbl
-- ============================================================================

def kelmansIterFloor (c m : Nat) : Nat :=
  (c - 2 + (2 ^ m - 1)) / (2 ^ m) + 2

def kelmansIterRec : Nat -> Nat -> Nat
  | c, 0 => c
  | c, m + 1 => (kelmansIterRec c m + 1) / 2 + 1

def d0  : Fin 12 := Fin.mk 0  (by omega)
def d1  : Fin 12 := Fin.mk 1  (by omega)
def d2  : Fin 12 := Fin.mk 2  (by omega)
def d3  : Fin 12 := Fin.mk 3  (by omega)
def d4  : Fin 12 := Fin.mk 4  (by omega)
def d5  : Fin 12 := Fin.mk 5  (by omega)
def d6  : Fin 12 := Fin.mk 6  (by omega)
def d7  : Fin 12 := Fin.mk 7  (by omega)
def d8  : Fin 12 := Fin.mk 8  (by omega)
def d9  : Fin 12 := Fin.mk 9  (by omega)
def d10 : Fin 12 := Fin.mk 10 (by omega)
def d11 : Fin 12 := Fin.mk 11 (by omega)

def allFin12 : List (Fin 12) := [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]

/-- 2-step safe Kelmans decay witness `G_12^dbl`: 12-cycle + chords `{0-6, 3-9, 0-3, 6-3, 6-9}`. -/
def g12DblAdj (a b : Fin 12) : Bool :=
  let pair (p q : Nat) : Bool := (a.val == p && b.val == q) || (a.val == q && b.val == p)
  pair 0 1 || pair 1 2 || pair 2 3 || pair 3 4 || pair 4 5 || pair 5 6 ||
  pair 6 7 || pair 7 8 || pair 8 9 || pair 9 10 || pair 10 11 || pair 11 0 ||
  pair 0 6 || pair 3 9 || pair 0 3 || pair 6 3 || pair 6 9

def g12DblStep1 (a b : Fin 12) : Bool := kelmansAdj g12DblAdj d0 d6 a b
def g12DblStep2 (a b : Fin 12) : Bool := kelmansAdj g12DblStep1 d3 d9 a b

def deg12 (adj : Fin 12 -> Fin 12 -> Bool) (v : Fin 12) : Nat :=
  allFin12.foldl (fun acc w => acc + if adj v w then 1 else 0) 0

def quadPot12 (adj : Fin 12 -> Fin 12 -> Bool) : Nat :=
  allFin12.foldl (fun acc v => let d := deg12 adj v; acc + d * d) 0

def stepReach12 (adj : Fin 12 -> Fin 12 -> Bool) (ban : Fin 12) (reach : Fin 12 -> Bool) :
    Fin 12 -> Bool :=
  fun v =>
    if v.val == ban.val then false
    else if reach v then true
    else allFin12.any (fun w => reach w && adj w v)

def isConnectedWithout12 (adj : Fin 12 -> Fin 12 -> Bool) (ban : Fin 12) : Bool :=
  let start : Fin 12 := if ban.val == 0 then d1 else d0
  let rec iter : Nat -> (Fin 12 -> Bool) -> (Fin 12 -> Bool)
    | 0, r => r
    | n + 1, r => iter n (stepReach12 adj ban r)
  let rf := iter 11 (fun z => z.val == start.val)
  allFin12.all (fun z => (z.val == ban.val) || rf z)

def is2Connected12 (adj : Fin 12 -> Fin 12 -> Bool) : Bool :=
  allFin12.all (isConnectedWithout12 adj)

/-- Six-component partition of `G_12^dbl'' \ {6, 9}` (every component has `<= 2` vertices). -/
def g12SepComp (v : Fin 12) : Nat :=
  match v.val with
  | 0 => 0
  | 3 => 1
  | 1 | 2 => 2
  | 4 | 5 => 3
  | 7 | 8 => 4
  | 10 | 11 => 5
  | _ => 6

def g12CompSize (cid : Nat) : Nat :=
  allFin12.foldl (fun acc v => acc + if g12SepComp v == cid then 1 else 0) 0

def g12SepIsolated : Bool :=
  allFin12.all fun u =>
    allFin12.all fun v =>
      if u.val == 6 || u.val == 9 || v.val == 6 || v.val == 9 then true
      else if g12DblStep2 u v then g12SepComp u == g12SepComp v
      else true

-- ============================================================================
-- Shared Pure-Init Choice-Free Arithmetic & Decidable Helpers
-- ============================================================================

theorem dec_split {P : Prop} [Decidable P] : P \/ ¬P :=
  match inferInstanceAs (Decidable P) with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

theorem two_mul_sumOneTo : forall m : Nat, 2 * sumOneTo m = m * (m + 1)
  | 0 => rfl
  | m + 1 => by
    have hstep : sumOneTo (m + 1) = sumOneTo m + (m + 1) := rfl
    have ih := two_mul_sumOneTo m
    rw [hstep, Nat.mul_add, ih]
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
      rw [Nat.mul_add (m + 1) m 2, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
    rw [h1]

theorem sumArith4_closed :
    forall (M r : Nat), 1 <= M -> sumArith4 r M = M * (2 * M + r - 1)
  | 0, _, h => by omega
  | 1, r, _ => by
    have hstep : sumArith4 r 1 = 0 + (r + 1 + 4 * 0) := rfl
    rw [hstep, Nat.one_mul]
    omega
  | m + 2, r, _ => by
    have ih := sumArith4_closed (m + 1) r (by omega)
    have hstep : sumArith4 r (m + 2) = sumArith4 r (m + 1) + (r + 1 + 4 * (m + 1)) := rfl
    rw [hstep, ih]
    have h1 : 2 * (m + 1) + r - 1 = 2 * m + r + 1 := by omega
    have h2 : 2 * (m + 2) + r - 1 = 2 * m + r + 3 := by omega
    rw [h1, h2]
    have hexp1 : (m + 1) * (2 * m + r + 1) = (m + 1) * (2 * m + r) + (m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have hexp2 : (m + 2) * (2 * m + r + 3) =
        (m + 1) * (2 * m + r) + 3 * (m + 1) + (2 * m + r) + 3 := by
      have hm2 : m + 2 = (m + 1) + 1 := rfl
      have hr3 : 2 * m + r + 3 = (2 * m + r) + 3 := rfl
      rw [hm2, hr3, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm (m + 1) 3]
      omega
    rw [hexp1, hexp2]
    omega

theorem le_of_mul_le_pos_left {c a b : Nat} (hc : 0 < c) (hle : c * a <= c * b) :
    a <= b :=
  match Nat.decLt b a with
  | isTrue hlt => False.elim (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left hlt hc) hle)
  | isFalse hnot => Nat.not_lt.mp hnot

theorem lt_of_mul_lt_pos_right {a b c : Nat} (hlt : a * c < b * c) :
    a < b :=
  match Nat.decLt a b with
  | isTrue hok => hok
  | isFalse hnot =>
    have hge : b <= a := Nat.not_lt.mp hnot
    False.elim (Nat.not_le_of_gt hlt (Nat.mul_le_mul_right c hge))

theorem lt_of_mul_lt_pos_left {k a b : Nat} (h : k * a < k * b) : a < b :=
  match Nat.decLt a b with
  | isTrue hlt => hlt
  | isFalse hnot =>
      have hge : b <= a := Nat.le_of_not_lt hnot
      have hmul : k * b <= k * a := Nat.mul_le_mul_left k hge
      absurd h (Nat.not_lt_of_ge hmul)

end CycleDominationCore
