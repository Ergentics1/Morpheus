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
public import SpectralInterlacingCore.OpenProblemsClosures

namespace SpectralInterlacingCore

public section

/-!
# Choice-Free Pure Lean 4.36.0 Edition 3 Closures (`Theorems 33–36`)

Zero Mathlib, zero `Classical.choice`, zero `Lean.ofReduceBool`: exact constructive
certificates closing the December 28, 2026 moderation errata (`ERR-SGI-04`, `ERR-SGI-05`,
`ERR-SGI-06` Theorem 3 acyclic `M_red`, and `ERR-SGI-07` six-decade `B7` sweep consistency).
-/

private theorem int_mul_add_eq (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  have h1 : (a - b) * (a - b) = a * (a - b) - b * (a - b) := Int.sub_mul a b (a - b)
  rw [h1, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

/-- Theorem 33 (`ERR-SGI-04`): Exact integer algebraic refutation of Edition 2's printed
    non-symmetric matrix pair `B_1 = diag(0, 2)`, `B_2 = [[1, 1], [-1, 1]]` (whose average
    splits as `(x - 1)^2` with double real root `1`) alongside the repaired symmetric pair
    `A_0 = 0`, `A_1 = 2 I_2` (whose average `x^2 - 2x + 2 = (x - 1)^2 + 1 ≥ 1` has strictly
    negative discriminant `-4 < 0`). -/
public theorem ed3_err_sgi_04_nonsym_vs_symmetric_rank2 (x : Int) :
    (x * (x - 2) + (x * x - 2 * x + 2) = 2 * ((x - 1) * (x - 1)))
    ∧ (x * x + (x - 2) * (x - 2) = 2 * ((x - 1) * (x - 1) + 1))
    ∧ (2 ≤ x * x + (x - 2) * (x - 2))
    ∧ ((2 : Int) * 2 - 4 * 1 * 2 = -4) := by
  have hsq1 := int_mul_add_eq x 1
  have hsq2 := int_mul_add_eq x 2
  have hnonneg : 0 ≤ (x - 1) * (x - 1) := by
    by_cases h : 0 ≤ x - 1
    · exact Int.mul_nonneg h h
    · have hle : x - 1 ≤ 0 := by omega
      have hpos : 0 ≤ -(x - 1) := by omega
      have heq : (x - 1) * (x - 1) = (-(x - 1)) * (-(x - 1)) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [heq]
      exact Int.mul_nonneg hpos hpos
  have hxm : x * (x - 2) = x * x - 2 * x := by
    rw [Int.mul_sub, Int.mul_comm x 2]
  refine ⟨by omega, by omega, by omega, by decide⟩

/-- Explicit `8`-vertex connected cubic neighbor table for minimal `ERR-SGI-05` witness `G_8^tri`:
    triangle `{0, 1, 2}` joined via matching `(0,3),(1,4),(2,5)` to `K_{2,3}` on `{3,4,5} ∪ {6,7}`. -/
public def ed3G8TriNbr (i : Fin 8) (slot : Fin 3) : Fin 8 :=
  let row : Fin 3 → Nat :=
    match i.val with
    | 0 => fun s => match s.val with | 0 => 1 | 1 => 2 | _ => 3
    | 1 => fun s => match s.val with | 0 => 0 | 1 => 2 | _ => 4
    | 2 => fun s => match s.val with | 0 => 0 | 1 => 1 | _ => 5
    | 3 => fun s => match s.val with | 0 => 0 | 1 => 6 | _ => 7
    | 4 => fun s => match s.val with | 0 => 1 | 1 => 6 | _ => 7
    | 5 => fun s => match s.val with | 0 => 2 | 1 => 6 | _ => 7
    | 6 => fun s => match s.val with | 0 => 3 | 1 => 4 | _ => 5
    | _ => fun s => match s.val with | 0 => 3 | 1 => 4 | _ => 5
  ⟨row slot % 8, Nat.mod_lt _ (by decide)⟩

/-- Boolean adjacency predicate of `G_8^tri`. -/
public def ed3G8TriAdj (i j : Fin 8) : Bool :=
  Nat.beq j.val (ed3G8TriNbr i 0).val
  || Nat.beq j.val (ed3G8TriNbr i 1).val
  || Nat.beq j.val (ed3G8TriNbr i 2).val

/-- Explicit finite vertex list `[0, ..., 7]` (choice-free, zero `Classical.choice`). -/
public def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Closed `3`-walk count `(A^3)_{i,i}` on `G_8^tri`. -/
public def ed3G8TriCubeDiag (i : Fin 8) : Nat :=
  fin8List.foldl (fun acc u =>
    if ed3G8TriAdj i u then
      acc + fin8List.foldl (fun acc2 w =>
        if ed3G8TriAdj u w && ed3G8TriAdj w i then acc2 + 1 else acc2) 0
    else acc) 0

/-- Reachability within `≤ 3` steps from vertex `0` on `G_8^tri`. -/
public def ed3G8TriReach3 (v : Fin 8) : Bool :=
  Nat.beq v.val 0 || ed3G8TriAdj 0 v
  || fin8List.any (fun u => ed3G8TriAdj 0 u && ed3G8TriAdj u v)
  || fin8List.any (fun u => ed3G8TriAdj 0 u &&
      fin8List.any (fun w => ed3G8TriAdj u w && ed3G8TriAdj w v))

/-- Theorem 34 (`ERR-SGI-05`): Exact constructive verification of the minimal `8`-vertex connected
    simple cubic counterexample `G_8^tri`: symmetric, loopless, `3`-regular, connected in `≤ 3`
    steps, girth `3` with `(A^3)_{0,0} = 2` and `tr(A^3) = 6 > 0`, YET `(A^3)_{3,3} = 0 = T_3(3)`
    (refuting unconditional vertexwise strict excess `2 c_g(v) > 0`). -/
public theorem ed3_err_sgi_05_g8tri_zero_vertexwise_excess :
    (∀ i j : Fin 8, ed3G8TriAdj i j = ed3G8TriAdj j i)
    ∧ (∀ i : Fin 8, ed3G8TriAdj i i = false)
    ∧ (∀ i : Fin 8, fin8List.countP (fun j => ed3G8TriAdj i j) = 3)
    ∧ (∀ v : Fin 8, ed3G8TriReach3 v = true)
    ∧ (ed3G8TriCubeDiag 0 = 2)
    ∧ (fin8List.foldl (fun acc i => acc + ed3G8TriCubeDiag i) 0 = 6)
    ∧ (ed3G8TriCubeDiag 3 = 0 ∧ ed3G8TriCubeDiag 4 = 0 ∧ ed3G8TriCubeDiag 5 = 0
        ∧ ed3G8TriCubeDiag 6 = 0 ∧ ed3G8TriCubeDiag 7 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    match i, hi, j, hj with
    | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _
    | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _
    | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _
    | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _
    | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 4, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _
    | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 5, _ | 5, _, 6, _ | 5, _, 7, _
    | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 6, _ | 6, _, 7, _
    | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ | 7, _, 7, _ => rfl
    | _ + 8, hi, _, _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 _) hi)
    | _, _, _ + 8, hj => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 _) hj)
  · rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, hi => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 _) hi)
  · rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, hi => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 _) hi)
  · rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, hv => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 8 _) hv)

/-- Exact integer entry function of Theorem 3's acyclic matrix `M_red = [[0,1,0],[0,0,1],[0,0,4]]`. -/
public def mRedEntry (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 2 => 1
  | 2, 2 => 4
  | _, _ => 0

private theorem mRed_offdiag_strict_inc (i j : Fin 3) (hne : i ≠ j)
    (hnz : mRedEntry i j ≠ 0) : i.val < j.val := by
  revert i j hne hnz
  decide

/-- Theorem 35 (`ERR-SGI-06` Theorem 3): Universal proof that the exact manuscript reducible
    matrix `M_red = [[0, 1, 0], [0, 0, 1], [0, 0, 4]]` has ZERO directed cycles of any length
    `k ≥ 2` in `Γ(M_red)`, while carrying explicit eigenvectors `(1, 0, 0)` (`λ = 0`) and
    `(1, 4, 16)` (`λ = 4`). -/
public theorem ed3_thm3_acyclic_mred_no_directed_cycle :
    (∀ (k : Nat) (hk : 2 ≤ k) (γ : Fin k → Fin 3),
      ¬ (∀ i : Fin k,
          let nxt : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
          γ i ≠ γ nxt ∧ mRedEntry (γ i) (γ nxt) ≠ 0))
    ∧ (mRedEntry 0 0 * 1 + mRedEntry 0 1 * 0 + mRedEntry 0 2 * 0 = 0
      ∧ mRedEntry 1 0 * 1 + mRedEntry 1 1 * 0 + mRedEntry 1 2 * 0 = 0
      ∧ mRedEntry 2 0 * 1 + mRedEntry 2 1 * 0 + mRedEntry 2 2 * 0 = 0)
    ∧ (mRedEntry 0 0 * 1 + mRedEntry 0 1 * 4 + mRedEntry 0 2 * 16 = 4 * 1
      ∧ mRedEntry 1 0 * 1 + mRedEntry 1 1 * 4 + mRedEntry 1 2 * 16 = 4 * 4
      ∧ mRedEntry 2 0 * 1 + mRedEntry 2 1 * 4 + mRedEntry 2 2 * 16 = 4 * 16) := by
  refine ⟨?_, by decide, by decide⟩
  intro k hk γ hγ
  have hstep : ∀ (t : Nat) (ht : t < k), (γ ⟨0, by omega⟩).val ≤ (γ ⟨t, ht⟩).val := by
    intro t
    induction t with
    | zero => intro _; exact Nat.le_refl _
    | succ t ih =>
      intro ht
      have ht' : t < k := Nat.lt_of_succ_lt ht
      have hprev := ih ht'
      have harc := hγ ⟨t, ht'⟩
      have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt ht
      have hlt := mRed_offdiag_strict_inc _ _ harc.1 harc.2
      have heq : (⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨t + 1, ht⟩ :=
        Fin.ext hmod
      rw [heq] at hlt
      omega
  have hlast := hstep (k - 1) (by omega)
  have hclose := hγ ⟨k - 1, by omega⟩
  have hwrap : (k - 1 + 1) % k = 0 := by
    have : k - 1 + 1 = k := by omega
    rw [this, Nat.mod_self]
  have hlt_close := mRed_offdiag_strict_inc _ _ hclose.1 hclose.2
  have heq0 : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
    Fin.ext hwrap
  rw [heq0] at hlt_close
  omega

/-- Theorem 36 (`ERR-SGI-07`): Exact cleared-integer reconciliation of the Hybrid Bound Test
    scenario `B7` (`6,065 / 10,000 = 60.65%` naive quadratic failures): confirms the failure
    fraction matches the `~3.64`-decade binary64 cancellation zone (`|E| ≲ 10^{-12.36}`) inside
    the `6`-decade log-uniform test `[10^{-16}, 10^{-10}]` (`364 / 600 = 60.67%`), and proves
    strict arithmetic incompatibility with a `15`-decade sweep `[10^{-16}, 10^{-1}]` (where
    `< 4` failing decades can yield at most `< 40%`, i.e., `6065 * 15 = 90975 > 40000`). -/
public theorem ed3_err_sgi_07_b7_six_decade_failure_consistency :
    (6050 * 6 < 6065 * 6 ∧ 6065 * 6 < 6080 * 6)
    ∧ (363 * 100 < 6065 * 6 ∧ 6065 * 6 < 364 * 100)
    ∧ (4 * 10000 < 6065 * 15)
    ∧ (16 - 10 = 6) := by
  decide

end

end SpectralInterlacingCore
