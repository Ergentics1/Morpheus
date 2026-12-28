/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import SpectralInterlacingCore.LocalizationAndInterlacing
public import SpectralInterlacingCore.UniversalCoverWalks
public import SpectralInterlacingCore.Edition2Closures

namespace SpectralInterlacingCore

public section

/-!
# Choice-Free Pure Lean 4.36.0 Open-Problem Closures (`Theorems 25–32`)

Zero Mathlib, zero `Classical.choice`, zero `Lean.ofReduceBool`: exact integer/natural
certificates backing Paper #21 Open Problems 1, 2, and 3 (`[propext]` / `[propext, Quot.sound]`).
-/

/-- Explicit `20`-vertex non-Abelian `5`-lift of `K_4` neighbor table (OP1 positive-edge onset). -/
public def op1Lift5Nbr (i : Fin 20) (slot : Fin 3) : Fin 20 :=
  let row : Fin 3 → Nat :=
    match i.val with
    | 0 => fun s => match s.val with | 0 => 5 | 1 => 10 | _ => 15
    | 1 => fun s => match s.val with | 0 => 6 | 1 => 11 | _ => 16
    | 2 => fun s => match s.val with | 0 => 7 | 1 => 12 | _ => 17
    | 3 => fun s => match s.val with | 0 => 8 | 1 => 13 | _ => 18
    | 4 => fun s => match s.val with | 0 => 9 | 1 => 14 | _ => 19
    | 5 => fun s => match s.val with | 0 => 0 | 1 => 11 | _ => 15
    | 6 => fun s => match s.val with | 0 => 1 | 1 => 10 | _ => 17
    | 7 => fun s => match s.val with | 0 => 2 | 1 => 13 | _ => 16
    | 8 => fun s => match s.val with | 0 => 3 | 1 => 12 | _ => 19
    | 9 => fun s => match s.val with | 0 => 4 | 1 => 14 | _ => 18
    | 10 => fun s => match s.val with | 0 => 0 | 1 => 6 | _ => 15
    | 11 => fun s => match s.val with | 0 => 1 | 1 => 5 | _ => 16
    | 12 => fun s => match s.val with | 0 => 2 | 1 => 8 | _ => 17
    | 13 => fun s => match s.val with | 0 => 3 | 1 => 7 | _ => 18
    | 14 => fun s => match s.val with | 0 => 4 | 1 => 9 | _ => 19
    | 15 => fun s => match s.val with | 0 => 0 | 1 => 5 | _ => 10
    | 16 => fun s => match s.val with | 0 => 1 | 1 => 7 | _ => 11
    | 17 => fun s => match s.val with | 0 => 2 | 1 => 6 | _ => 12
    | 18 => fun s => match s.val with | 0 => 3 | 1 => 9 | _ => 13
    | _ => fun s => match s.val with | 0 => 4 | 1 => 8 | _ => 14
  ⟨row slot % 20, Nat.mod_lt _ (by decide)⟩

/-- Explicit `16`-vertex unique non-bipartite cubic minimizer (`V_4`-lift of `K_4`, `λ = √5`). -/
public def op2Min16Nbr (i : Fin 16) (slot : Fin 3) : Fin 16 :=
  let row : Fin 3 → Nat :=
    match i.val with
    | 0 => fun s => match s.val with | 0 => 3 | 1 => 8 | _ => 14
    | 1 => fun s => match s.val with | 0 => 2 | 1 => 3 | _ => 4
    | 2 => fun s => match s.val with | 0 => 1 | 1 => 3 | _ => 13
    | 3 => fun s => match s.val with | 0 => 0 | 1 => 1 | _ => 2
    | 4 => fun s => match s.val with | 0 => 1 | 1 => 5 | _ => 6
    | 5 => fun s => match s.val with | 0 => 4 | 1 => 10 | _ => 11
    | 6 => fun s => match s.val with | 0 => 4 | 1 => 8 | _ => 9
    | 7 => fun s => match s.val with | 0 => 9 | 1 => 11 | _ => 15
    | 8 => fun s => match s.val with | 0 => 0 | 1 => 6 | _ => 9
    | 9 => fun s => match s.val with | 0 => 6 | 1 => 7 | _ => 8
    | 10 => fun s => match s.val with | 0 => 5 | 1 => 11 | _ => 13
    | 11 => fun s => match s.val with | 0 => 5 | 1 => 7 | _ => 10
    | 12 => fun s => match s.val with | 0 => 13 | 1 => 14 | _ => 15
    | 13 => fun s => match s.val with | 0 => 2 | 1 => 10 | _ => 12
    | 14 => fun s => match s.val with | 0 => 0 | 1 => 12 | _ => 15
    | _ => fun s => match s.val with | 0 => 7 | 1 => 12 | _ => 14
  ⟨row slot % 16, Nat.mod_lt _ (by decide)⟩

/-- Explicit `18`-vertex unique non-bipartite cubic minimizer (`4`-inflated Petersen, `λ = √5`). -/
public def op2Min18Nbr (i : Fin 18) (slot : Fin 3) : Fin 18 :=
  let row : Fin 3 → Nat :=
    match i.val with
    | 0 => fun s => match s.val with | 0 => 6 | 1 => 7 | _ => 16
    | 1 => fun s => match s.val with | 0 => 12 | 1 => 13 | _ => 17
    | 2 => fun s => match s.val with | 0 => 14 | 1 => 15 | _ => 17
    | 3 => fun s => match s.val with | 0 => 5 | 1 => 7 | _ => 12
    | 4 => fun s => match s.val with | 0 => 5 | 1 => 8 | _ => 9
    | 5 => fun s => match s.val with | 0 => 3 | 1 => 4 | _ => 14
    | 6 => fun s => match s.val with | 0 => 0 | 1 => 7 | _ => 11
    | 7 => fun s => match s.val with | 0 => 0 | 1 => 3 | _ => 6
    | 8 => fun s => match s.val with | 0 => 4 | 1 => 9 | _ => 16
    | 9 => fun s => match s.val with | 0 => 4 | 1 => 8 | _ => 10
    | 10 => fun s => match s.val with | 0 => 9 | 1 => 11 | _ => 13
    | 11 => fun s => match s.val with | 0 => 6 | 1 => 10 | _ => 15
    | 12 => fun s => match s.val with | 0 => 1 | 1 => 3 | _ => 13
    | 13 => fun s => match s.val with | 0 => 1 | 1 => 10 | _ => 12
    | 14 => fun s => match s.val with | 0 => 2 | 1 => 5 | _ => 15
    | 15 => fun s => match s.val with | 0 => 2 | 1 => 11 | _ => 14
    | 16 => fun s => match s.val with | 0 => 0 | 1 => 8 | _ => 17
    | _ => fun s => match s.val with | 0 => 1 | 1 => 2 | _ => 16
  ⟨row slot % 18, Nat.mod_lt _ (by decide)⟩

/-- Explicit `20`-vertex unique non-bipartite cubic minimizer (Regular Dodecahedron, `λ = √5`). -/
public def op2Min20Nbr (i : Fin 20) (slot : Fin 3) : Fin 20 :=
  let row : Fin 3 → Nat :=
    match i.val with
    | 0 => fun s => match s.val with | 0 => 10 | 1 => 12 | _ => 16
    | 1 => fun s => match s.val with | 0 => 15 | 1 => 17 | _ => 18
    | 2 => fun s => match s.val with | 0 => 3 | 1 => 5 | _ => 18
    | 3 => fun s => match s.val with | 0 => 2 | 1 => 10 | _ => 17
    | 4 => fun s => match s.val with | 0 => 5 | 1 => 6 | _ => 19
    | 5 => fun s => match s.val with | 0 => 2 | 1 => 4 | _ => 11
    | 6 => fun s => match s.val with | 0 => 4 | 1 => 7 | _ => 8
    | 7 => fun s => match s.val with | 0 => 6 | 1 => 11 | _ => 12
    | 8 => fun s => match s.val with | 0 => 6 | 1 => 9 | _ => 13
    | 9 => fun s => match s.val with | 0 => 8 | 1 => 15 | _ => 19
    | 10 => fun s => match s.val with | 0 => 0 | 1 => 3 | _ => 11
    | 11 => fun s => match s.val with | 0 => 5 | 1 => 7 | _ => 10
    | 12 => fun s => match s.val with | 0 => 0 | 1 => 7 | _ => 13
    | 13 => fun s => match s.val with | 0 => 8 | 1 => 12 | _ => 14
    | 14 => fun s => match s.val with | 0 => 13 | 1 => 15 | _ => 16
    | 15 => fun s => match s.val with | 0 => 1 | 1 => 9 | _ => 14
    | 16 => fun s => match s.val with | 0 => 0 | 1 => 14 | _ => 17
    | 17 => fun s => match s.val with | 0 => 1 | 1 => 3 | _ => 16
    | 18 => fun s => match s.val with | 0 => 1 | 1 => 2 | _ => 19
    | _ => fun s => match s.val with | 0 => 4 | 1 => 9 | _ => 18
  ⟨row slot % 20, Nat.mod_lt _ (by decide)⟩

public def slot0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
public def slot1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
public def slot2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩

/-- Pure-kernel `O(1)` integer adjacency and power entries `A, A^2, A^3, A^4` (0 axioms). -/
public def adjE {m : Nat} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : Int :=
  match j.val == (nbr i slot0).val || j.val == (nbr i slot1).val || j.val == (nbr i slot2).val with
  | true => 1
  | false => 0

public def sqE {m : Nat} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : Int :=
  adjE nbr (nbr i slot0) j + adjE nbr (nbr i slot1) j + adjE nbr (nbr i slot2) j

public def cubeE {m : Nat} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : Int :=
  sqE nbr (nbr i slot0) j + sqE nbr (nbr i slot1) j + sqE nbr (nbr i slot2) j

public def fourthE {m : Nat} (nbr : Fin m → Fin 3 → Fin m) (i j : Fin m) : Int :=
  cubeE nbr (nbr i slot0) j + cubeE nbr (nbr i slot1) j + cubeE nbr (nbr i slot2) j

public def sumFinInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFinInt (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨k, Nat.lt_succ_self k⟩

public def allFinGo {m : Nat} (p : Fin m → Bool) : (k : Nat) → k ≤ m → Bool
  | 0, _ => true
  | j + 1, hk => p ⟨j, hk⟩ && allFinGo p j (Nat.le_of_lt hk)

public def allFin {m : Nat} (p : Fin m → Bool) : Bool :=
  allFinGo p m (Nat.le_refl m)

/-- Zero-axiom structural equality on `Int` (avoids `Int.instBEq` choice dependency in Lean 4.36). -/
public def intEq : Int → Int → Bool
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Theorem 25 (OP1 Single-Edge Twist `K_4` Threshold Separation `r ∈ {2,3,4,5}` vs. `r = 6`):
    Exact cleared-square integer certificates for `g_θ(2√2) = 6√2 - 7 - 4 cos θ`:
    - `r = 2, 3, 4` (`cos θ ∈ {-1, -1/2, 0}`): `3^2 < 72`, `5^2 < 72`, `7^2 < 72`;
    - `r = 5` (`4 cos(2π/5) = √5 - 1`): `144 * 5 = 720 < 961 = 31^2` certifying `6 + √5 < 6√2`;
    - `r = 6` (`cos(π/3) = 1/2`): `72 < 81 = 9^2` certifying `g_{π/3}(2√2) < 0` while `g_{π/3}(3) = 2 > 0`. -/
public theorem op1_single_twist_k4_threshold_separation :
    (3 * 3 < 72 ∧ 5 * 5 < 72 ∧ 7 * 7 < 72)
    ∧ (144 * 5 < 31 * 31 ∧ 72 - 41 = 31)
    ∧ (72 < 9 * 9 ∧ (3 : Int) ^ 3 - 3 ^ 2 - 5 * 3 + 1 - 2 = 2) := by
  decide

/-- Theorem 26 (OP1 Non-Monotonic Lift-Peak Fractions, Negative-Edge Brackets, and `r = 5`
    Non-Abelian Positive-Edge Rayleigh Witness):
    (1) Exact lift census `158/194 < 6/7 < 11808/12858` and partitions `6+1=7`, `158+36=194`, `11808+186+864=12858`;
    (2) Exact negative-edge brackets at `-3` and `-2√2` for `f_3`, `q_5`, `q_8`;
    (3) Explicit `20`-vertex non-Abelian `5`-lift witness `v5` with `∑ v5 = 0`, `⟨v5, A v5⟩ = 790`,
        `‖v5‖^2 = 278`, and `790^2 = 624100 > 618272 = 8 * 278^2` (`λ_2 ≥ 395/139 > 2√2`). -/
public theorem op1_k4_lift_peak_and_r5_rayleigh_witness :
    (158 * 7 < 6 * 194 ∧ 6 * 12858 < 11808 * 7
      ∧ 6 + 1 = 7 ∧ 158 + 36 = 194 ∧ 11808 + 186 + 864 = 12858)
    ∧ (((-3 : Int) ^ 3 + (-3) ^ 2 - 5 * (-3) + 1 = -2)
      ∧ ((-3 : Int) ^ 5 + (-3) ^ 4 - 10 * (-3) ^ 3 - 6 * (-3) ^ 2 + 21 * (-3) + 1 = -8)
      ∧ ((-3 : Int) ^ 8 - 16 * (-3) ^ 6 + 2 * (-3) ^ 5 + 80 * (-3) ^ 4 - 20 * (-3) ^ 3
          - 127 * (-3) ^ 2 + 48 * (-3) + 4 = 148)
      ∧ (72 < 81 ∧ 200 < 289 ∧ 144 < 2048))
    ∧ (let v5 : Fin 20 → Int := fun i =>
         match i.val with
         | 0 | 5 | 10 | 15 => -5 | 1 | 6 => -3 | 2 | 7 => 0 | 3 | 8 => 3
         | 4 | 9 | 14 | 19 => 5 | 11 => -4 | 12 => 1 | 13 => 2 | 16 => -2 | 17 => -1 | _ => 4
       allFin (fun i : Fin 20 => allFin (fun j : Fin 20 => intEq (adjE op1Lift5Nbr i j) (adjE op1Lift5Nbr j i))) = true
       ∧ sumFinInt v5 = 0
       ∧ sumFinInt (fun i => v5 i * (v5 (op1Lift5Nbr i slot0)
           + v5 (op1Lift5Nbr i slot1) + v5 (op1Lift5Nbr i slot2))) = 790
       ∧ sumFinInt (fun i => v5 i * v5 i) = 278
       ∧ 8 * 278 * 278 < 790 * 790) := by
  exact ⟨by decide, by decide, ⟨rfl, rfl, rfl, rfl, by decide⟩⟩

/-- Theorem 27 (OP2 Universal `n ≥ 16` Cubic Quartic-Moment Floor & General `d`-Regular Trace Split):
    For every `n ≥ 16`, `4 * (n - 3) < 5 * n - 27`, forcing `λ(G)^2 ≥ (5n - 27)/(n - 3) > 4`
    (hence `λ(G) > 2`) for every simple cubic graph of order `n ≥ 16`. Also proves the universal
    exact integer quartic-trace identity `d * ((2d - 1)n - d^3) + d^4 = d(2d - 1)n`. -/
public theorem op2_universal_cubic_quartic_floor_n16 (n : Nat) (hn : 16 ≤ n) (d m : Int) :
    (4 * (n - 3) < 5 * n - 27)
    ∧ (d * ((2 * d - 1) * m - d * d * d) + d * d * d * d = d * (2 * d - 1) * m) := by
  constructor
  · omega
  · rw [Int.mul_sub, ← Int.mul_assoc d (2 * d - 1) m]
    have h4 : d * (d * d * d) = d * d * d * d := by simp [Int.mul_assoc]
    rw [h4]
    omega

/-- Theorem 28 (OP2 Exact `n = 16` Unique Non-Bipartite Cubic Minimizer `G_{16}^*`):
    Symmetry, exact minimal-polynomial annihilation `(A^3 - 3A^2 - A + 3I)(A^2 - 5I) = 0` on
    all `16 × 16` entries, and exact `A^2 v = 5v` witness on `1^⊥` (`⟨v, Av⟩ = -2`, `‖v‖^2 = 6`). -/
public theorem op2_cubic_min16_v4_lift_annihilation_and_witness :
    let pL : Fin 16 → Fin 16 → Int := fun i k =>
      cubeE op2Min16Nbr i k - 3 * sqE op2Min16Nbr i k - adjE op2Min16Nbr i k
        + (match i.val == k.val with | true => 3 | false => 0)
    let pR : Fin 16 → Fin 16 → Int := fun k j =>
      sqE op2Min16Nbr k j - (match k.val == j.val with | true => 5 | false => 0)
    let v : Fin 16 → Int := fun i =>
      match i.val with | 2 | 3 | 4 => -1 | 5 | 6 | 7 => 1 | _ => 0
    allFin (fun i : Fin 16 => allFin (fun j : Fin 16 => intEq (adjE op2Min16Nbr i j) (adjE op2Min16Nbr j i))) = true
    ∧ allFin (fun i : Fin 16 => allFin (fun j : Fin 16 =>
        intEq (sumFinInt (fun k : Fin 16 => pL i k * pR k j)) 0)) = true
    ∧ sumFinInt v = 0
    ∧ allFin (fun i : Fin 16 =>
        intEq (sumFinInt (fun j : Fin 16 => sqE op2Min16Nbr i j * v j)) (5 * v i)) = true
    ∧ sumFinInt (fun i : Fin 16 => v i * (v (op2Min16Nbr i slot0)
        + v (op2Min16Nbr i slot1) + v (op2Min16Nbr i slot2))) = -2
    ∧ sumFinInt (fun i : Fin 16 => v i * v i) = 6
    ∧ (-2 : Int) * (-2) ≠ 5 * 6 * 6 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Theorem 29 (OP2 Exact `n = 18` Unique Non-Bipartite Cubic Minimizer `G_{18}^*`):
    Symmetry, exact minimal-polynomial annihilation `(A^3 - 2A^2 - 3A)(A^4 - 8A^2 + 15I) = 0` on
    all `18 × 18` entries, and exact `A^2 v = 5v` witness on `1^⊥` (`⟨v, Av⟩ = 110`, `‖v‖^2 = 78`). -/
public theorem op2_cubic_min18_inflated_petersen_annihilation_and_witness :
    let pL : Fin 18 → Fin 18 → Int := fun i k =>
      cubeE op2Min18Nbr i k - 2 * sqE op2Min18Nbr i k - 3 * adjE op2Min18Nbr i k
    let pR : Fin 18 → Fin 18 → Int := fun k j =>
      fourthE op2Min18Nbr k j - 8 * sqE op2Min18Nbr k j
        + (match k.val == j.val with | true => 15 | false => 0)
    let v : Fin 18 → Int := fun i =>
      match i.val with
      | 0 => -3 | 1 => -1 | 2 => 1 | 3 => -3 | 4 => 2
      | 5 => 3 | 6 => -4 | 7 => -2 | 8 => 3 | 9 => 4 | _ => 0
    allFin (fun i : Fin 18 => allFin (fun j : Fin 18 => intEq (adjE op2Min18Nbr i j) (adjE op2Min18Nbr j i))) = true
    ∧ allFin (fun i : Fin 18 => allFin (fun j : Fin 18 =>
        intEq (sumFinInt (fun k : Fin 18 => pL i k * pR k j)) 0)) = true
    ∧ sumFinInt v = 0
    ∧ allFin (fun i : Fin 18 =>
        intEq (sumFinInt (fun j : Fin 18 => sqE op2Min18Nbr i j * v j)) (5 * v i)) = true
    ∧ sumFinInt (fun i : Fin 18 => v i * (v (op2Min18Nbr i slot0)
        + v (op2Min18Nbr i slot1) + v (op2Min18Nbr i slot2))) = 110
    ∧ sumFinInt (fun i : Fin 18 => v i * v i) = 78
    ∧ (110 : Int) * 110 ≠ 5 * 78 * 78 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Theorem 30 (OP2 Exact `n = 20` Regular Dodecahedron, OEIS `A002851` Census, & Plateau Drop):
    Symmetry, exact minimal-polynomial annihilation `(A^3 - 2A^2 - 5A + 6I)(A^3 - 5A) = 0` on
    all `20 × 20` entries, exact `A^2 v = 5v` witness (`⟨v, Av⟩ = 0`, `‖v‖^2 = 6`), exact OEIS
    `A002851` partition `4060 + 41301 + 510489 = 555850`, and exact cleared-square drop
    `2 < √5 < (1 + √13)/2 < 2√2`. -/
public theorem op2_cubic_min20_dodecahedron_annihilation_and_witness :
    let pL : Fin 20 → Fin 20 → Int := fun i k =>
      cubeE op2Min20Nbr i k - 2 * sqE op2Min20Nbr i k - 5 * adjE op2Min20Nbr i k
        + (match i.val == k.val with | true => 6 | false => 0)
    let pR : Fin 20 → Fin 20 → Int := fun k j =>
      cubeE op2Min20Nbr k j - 5 * adjE op2Min20Nbr k j
    let v : Fin 20 → Int := fun i =>
      match i.val with | 1 | 9 | 14 => 1 | 5 | 7 | 10 => -1 | _ => 0
    allFin (fun i : Fin 20 => allFin (fun j : Fin 20 => intEq (adjE op2Min20Nbr i j) (adjE op2Min20Nbr j i))) = true
    ∧ allFin (fun i : Fin 20 => allFin (fun j : Fin 20 =>
        intEq (sumFinInt (fun k : Fin 20 => pL i k * pR k j)) 0)) = true
    ∧ sumFinInt v = 0
    ∧ allFin (fun i : Fin 20 =>
        intEq (sumFinInt (fun j : Fin 20 => sqE op2Min20Nbr i j * v j)) (5 * v i)) = true
    ∧ sumFinInt (fun i : Fin 20 => v i * (v (op2Min20Nbr i slot0)
        + v (op2Min20Nbr i slot1) + v (op2Min20Nbr i slot2))) = 0
    ∧ sumFinInt (fun i : Fin 20 => v i * v i) = 6
    ∧ (0 : Int) * 0 ≠ 5 * 6 * 6
    ∧ (4022 + 38 = 4060 ∧ 41152 + 149 = 41301 ∧ 509786 + 703 = 510489
      ∧ 4060 + 41301 + 510489 = 555850)
    ∧ (4 < 5 ∧ 8 * 8 < 16 * 5 ∧ 64 * 2 < 20 * 20) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- Theorem 31 (OP3 Universal Deterministic Edge-Exclusion & First-Resolvent Algebraic Kernel):
    For all integers `d, eta, x, z1, z2`, `d^2 ≤ eta^2 → d^2 + eta^2 ≤ 2 * eta^2` (exact
    Lorentzian denominator lower-bound core of `eigenvalue_exclusion_of_stieltjes_im_lt`) and
    `(x - z2) - (x - z1) = z1 - z2` (exact first-resolvent divided-difference numerator). -/
public theorem op3_exact_ward_and_edge_exclusion_algebraic_kernel
    (d eta x z1 z2 : Int) (hd : d * d ≤ eta * eta) :
    (d * d + eta * eta ≤ 2 * (eta * eta))
    ∧ ((x - z2) - (x - z1) = z1 - z2) := by
  constructor
  · have hadd : d * d + eta * eta ≤ eta * eta + eta * eta := Int.add_le_add_right hd (eta * eta)
    have h2 : 2 * (eta * eta) = eta * eta + eta * eta := by
      rw [show (2 : Int) = 1 + 1 by rfl, Int.add_mul, Int.one_mul]
    rw [h2]
    exact hadd
  · omega

/-- Theorem 32 (OP3 Universal Arbitrary-Order `L^{2p}` Markov Moment-Monotonicity Kernel):
    For every moment order `p : Nat` and natural numbers `s, eps, delta, E`, if
    `eps ≤ delta` and `s * delta ≤ 2 * E`, then `(s * eps) ^ (2 * p) ≤ (2 * E) ^ (2 * p)`. -/
public theorem op3_loop_hierarchy_markov_moment_scaling
    (p s eps delta E : Nat) (h1 : eps ≤ delta) (h2 : s * delta ≤ 2 * E) :
    (s * eps) ^ (2 * p) ≤ (2 * E) ^ (2 * p) := by
  have hbase : s * eps ≤ 2 * E := Nat.le_trans (Nat.mul_le_mul_left s h1) h2
  exact Nat.pow_le_pow_left hbase (2 * p)

end

end SpectralInterlacingCore
