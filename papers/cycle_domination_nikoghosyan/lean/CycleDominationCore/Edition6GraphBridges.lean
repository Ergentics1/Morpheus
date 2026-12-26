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
# Edition-6 Choice-Free Graph Bridges, UD1/UD4 Repairs, & UD3 Refutation (`sol_48`..`sol_50`)

Zero-Mathlib, zero-`Classical.choice` (`0 Classical.choice`, `0 sorryAx`) Pure Lean 4.36.0
companion theorems closing all Edition-6 zero-trust audit items:
- `sol_48_c6_nonadj_kelmans_and_ed5_neg_control`: Minimal `2`-connected `6`-cycle `C_6`
  (`0-1-2-3-4-5-0`, non-adjacent pair `(2, 5)`, `tau: 24 -> 32`, longest `(0, 3)`-path
  strictly `3 -> 4`) plus negative control on Edition 5's misprinted `8`-edge graph
  (`ed5OldG6Adj`, pre-shift `(0, 3)`-path of length `4`).
- `sol_49_exact_ud4_master_g_and_discrepancy`: Exact `Nat` and `Int` Master `g`-Hyperbola
  `+4*r` and `+4*r + r2` laws, exact `(lam - 8) * r` and `(lam - 9) * r` discrepancy
  identities, plus exact `369` (`r = 0`) and `1,944` (`r = 2`) census counts.
- `sol_50_k3_two_vertex_cut_refutation_and_4k_floor`: Universal `K_3` 2-vertex cut
  connectivity bound (`4 * k <= 2 * (r1 + r2 + r3 + m) + 2 * (m + sg)`) plus explicit
  refutation of the non-`5`-connected `[1, 1, 7, 6, 6]` `4k - 2` witness (`|N_C({y,z})| + 1 = 4 < 5`).
-/

@[expose] public section

namespace CycleDominationCore

def c6Adj (a b : Fin 6) : Bool :=
  (a.val != b.val) && (((a.val + 1) % 6 == b.val) || ((b.val + 1) % 6 == a.val))

def ed5OldG6Adj (a b : Fin 6) : Bool :=
  let pair (p q : Nat) : Bool := (a.val == p && b.val == q) || (a.val == q && b.val == p)
  pair 0 4 || pair 0 2 || pair 0 5 || pair 3 4 || pair 3 1 || pair 2 4 || pair 5 1 || pair 4 1

def deg6 (adj : Fin 6 -> Fin 6 -> Bool) (v : Fin 6) : Nat :=
  (if adj v f0 then 1 else 0) + (if adj v f1 then 1 else 0) +
  (if adj v f2 then 1 else 0) + (if adj v f3 then 1 else 0) +
  (if adj v f4 then 1 else 0) + (if adj v f5 then 1 else 0)

def tau6 (adj : Fin 6 -> Fin 6 -> Bool) : Nat :=
  let d0 := deg6 adj f0
  let d1 := deg6 adj f1
  let d2 := deg6 adj f2
  let d3 := deg6 adj f3
  let d4 := deg6 adj f4
  let d5 := deg6 adj f5
  d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5

/-- Theorem `sol_48` (`UD1` / `ERR-CD-20`): Minimal `2`-connected `C_6` non-adjacent Kelmans
refutation (`3 -> 4`, `tau: 24 -> 32`) plus negative control on Edition 5's `8`-edge misprint. -/
theorem sol_48_c6_nonadj_kelmans_and_ed5_neg_control :
    c6Adj f2 f5 = false /\
    is2Connected6 c6Adj = true /\
    tau6 c6Adj = 24 /\
    tau6 (kelmansAdj c6Adj f2 f5) = 32 /\
    hasSimplePathLen6 c6Adj f0 f3 3 = true /\
    hasSimplePathLen6 c6Adj f0 f3 4 = false /\
    hasSimplePathLen6 c6Adj f0 f3 5 = false /\
    hasSimplePathLen6 (kelmansAdj c6Adj f2 f5) f0 f3 4 = true /\
    hasSimplePathLen6 ed5OldG6Adj f0 f3 4 = true := by
  decide

def masterGR0Row (lam g : Nat) : Nat :=
  min 12 ((4 * (lam - g) - 1) / (lam - 4))

def sumMasterGR0Lam (lam : Nat) : Nat -> Nat -> Nat
  | 0, acc => acc
  | rem + 1, acc => sumMasterGR0Lam lam rem (acc + masterGR0Row lam (2 + rem))

def countMasterGR0Aux : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | lamRem + 1, lam, acc =>
      countMasterGR0Aux lamRem (lam + 1) (acc + sumMasterGR0Lam lam (lam - 2) 0)

def countMasterGR2DiffAux : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | lamRem + 1, lam, acc =>
      let add := if lam != 8 then 12 * (lam - 2) else 0
      countMasterGR2DiffAux lamRem (lam + 1) (acc + add)

private theorem listPredDec (p : Mask3 -> Bool) :
    forall L : List Mask3, (exists u, u ∈ L /\ p u = true) \/ (forall m, m ∈ L -> p m = false)
  | [] => Or.inr (fun _ hm => nomatch hm)
  | a :: rest =>
      match hpa : p a with
      | true => Or.inl ⟨a, List.Mem.head rest, hpa⟩
      | false =>
          match listPredDec p rest with
          | Or.inl ⟨u, hu, hpu⟩ => Or.inl ⟨u, List.Mem.tail a hu, hpu⟩
          | Or.inr hno =>
              Or.inr (fun m hm => by
                cases hm with
                | head => exact hpa
                | tail _ hmr => exact hno m hmr)

/-- Theorem `sol_49` (`UD4` / `ERR-CD-21`, `ERR-CD-22`): Exact Master `g`-Hyperbola `+4*r` and
`+4*r + r2` laws, exact `(lam - 8) * r` and `(lam - 9) * r` discrepancy identities over `Int`,
and choice-free `V2` telescoping with explicit `r, r2` plus exact `369` / `1,944` census counts. -/
theorem sol_49_exact_ud4_master_g_and_discrepancy :
    (forall lam g q r : Int,
      (6 * lam + 4 * q - 4 * g + 4 * r) - lam * (q + 2) =
        4 * (lam - g) + 4 * r - (lam - 4) * q /\
      (4 * (lam - g) - (lam - 4) * (q - r)) - (4 * (lam - g) + 4 * r - (lam - 4) * q) =
        (lam - 8) * r) /\
    (forall lam g q r r2 e : Int,
      (7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 - e) - lam * (q + 2) =
        5 * (lam - g) - 2 + 4 * r + r2 - (lam - 5) * q - e /\
      (5 * (lam - g) - 2 - (lam - 5) * (q - r)) - (5 * (lam - g) - 2 + 4 * r - (lam - 5) * q) =
        (lam - 9) * r) /\
    (forall (x y : Mask3) (tail : List Mask3) (lam g t q r r2 e : Nat),
      5 <= lam -> 2 <= g -> g <= lam - 1 -> lam - 1 <= t ->
      lam + q + 1 - g + r <= sumB0 (x :: y :: tail) ->
      lam + q + 1 - g + r <= sumB2 (x :: y :: tail) ->
      lam + q - g + r2 <= sumB1 (x :: y :: tail) + e ->
      lam * (q + 2) + lam * (lam - g - 1 + r) <= cyclicWeight t (x :: y :: tail) \/
      7 * lam + 5 * q - 5 * g - 2 + 4 * r + r2 <= cyclicWeight t (x :: y :: tail) + e) /\
    (countMasterGR0Aux 16 5 0 = 369 /\ countMasterGR2DiffAux 16 5 0 = 1944) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro lam g q r
    have h1 : lam * (q + 2) = lam * q + 2 * lam := by
      rw [Int.mul_add, Int.mul_comm lam 2]
    have h2 : (lam - 4) * q = lam * q - 4 * q := by
      rw [Int.sub_mul]
    have h3 : (lam - 4) * (q - r) = lam * q - lam * r - 4 * q + 4 * r := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h4 : (lam - 8) * r = lam * r - 8 * r := by
      rw [Int.sub_mul]
    constructor <;> omega
  · intro lam g q r r2 e
    have h1 : lam * (q + 2) = lam * q + 2 * lam := by
      rw [Int.mul_add, Int.mul_comm lam 2]
    have h2 : (lam - 5) * q = lam * q - 5 * q := by
      rw [Int.sub_mul]
    have h3 : (lam - 5) * (q - r) = lam * q - lam * r - 5 * q + 5 * r := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h4 : (lam - 9) * r = lam * r - 9 * r := by
      rw [Int.sub_mul]
    constructor <;> omega
  · intro x y tail lam g t q r r2 e hlam hg hgl hlt h1 h2 hv2
    have ht4 : 4 <= t := by omega
    rcases listPredDec Mask3.isA1 (x :: y :: tail) with hA1 | hno1
    · rcases listPredDec Mask3.isA2 (x :: y :: tail) with hA2 | hno2
      · right
        have hsp := sol_42_cyclic_list_telescoping_and_split.2.1 x y tail t ht4 hA1 hA2
        omega
      · left
        have hns := sol_42_cyclic_list_telescoping_and_split.2.2.2 x y tail t ht4 (Or.inr hno2)
        have hmin : lam + q + 1 - g + r <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.le_min.mpr ⟨h1, h2⟩
        have hmul : lam * (lam + q + 1 - g + r) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
          Nat.mul_le_mul (by omega) hmin
        have hadd : lam + q + 1 - g + r = (q + 2) + (lam - g - 1 + r) := by omega
        rw [hadd, Nat.mul_add] at hmul
        omega
    · left
      have hns := sol_42_cyclic_list_telescoping_and_split.2.2.2 x y tail t ht4 (Or.inl hno1)
      have hmin : lam + q + 1 - g + r <= min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.le_min.mpr ⟨h1, h2⟩
      have hmul : lam * (lam + q + 1 - g + r) <= (t + 1) * min (sumB0 (x :: y :: tail)) (sumB2 (x :: y :: tail)) :=
        Nat.mul_le_mul (by omega) hmin
      have hadd : lam + q + 1 - g + r = (q + 2) + (lam - g - 1 + r) := by omega
      rw [hadd, Nat.mul_add] at hmul
      omega

/-- Theorem `sol_50` (`UD3` Refutation): Exact `K_3` 2-vertex cut connectivity law forcing `4 * k <= c`
for all `k >= 2`, together with explicit proof that `[1, 1, 7, 6, 6]` at `k = 5` (`r1 = 2, r2 = r3 = 0, m = 3`)
has 2-vertex separator size `|N_C({y, z})| + 1 = 4 < 5` violating `5`-connectivity. -/
theorem sol_50_k3_two_vertex_cut_refutation_and_4k_floor :
    (forall k r1 r2 r3 m : Nat,
      k <= r1 + r2 + r3 + m ->
      k <= r1 + m + 2 -> k <= r2 + m + 2 -> k <= r3 + m + 2 ->
      k <= r1 + r2 + m + 1 -> k <= r1 + r3 + m + 1 -> k <= r2 + r3 + m + 1 ->
      let sg := (if 0 < r1 then 1 else 0) + (if 0 < r2 then 1 else 0) + (if 0 < r3 then 1 else 0)
      4 * k <= 2 * (r1 + r2 + r3 + m) + 2 * (m + sg)) /\
    (let k := 5
     let r1 := 2
     let r2 := 0
     let r3 := 0
     let m := 3
     let cutYZ := r2 + r3 + m + 1
     cutYZ = 4 /\ cutYZ < k /\ 2 * (r1 + r2 + r3 + m) + 2 * (m + 1) = 4 * k - 2) := by
  refine ⟨?_, by decide⟩
  intro k r1 r2 r3 m hall h1 h2 h3 h12 h13 h23
  dsimp only
  split <;> split <;> split <;> omega

end CycleDominationCore
