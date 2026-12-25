/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CycleDominationCore.RefinementsDefs
public import CycleDominationCore.RefinementsCore

/-!
# Paper #19 Frontier Reductions (`sol_17`–`sol_30`)

Constructive, choice-free (`0 Classical.choice`, `0 sorryAx`) proofs of closed-form Bondy
censuses, 3-tag cyclic cross-detour conservation (`sol_21`), **repaired `ERR-CD-07`
heterogeneous hub-cut rigidity (`sol_23`)**, Smith intersection bounds, Bondy–Jung coupling,
Jung crossing-deficit barriers, `r`-dependent `PD_lam \ CD_lam` hyperbolas, and `G_5^cut`.
-/

@[expose] public section

namespace CycleDominationCore

/-- `sol_17`: Universal Bondy crossover `delta_* = 6k - 1` and closed-form left census. -/
theorem sol_17_bondy_crossover_and_left_census :
    (forall k : Nat, 4 <= k ->
      B1 k (6 * k - 1) - 2 = 5 * k * k + 6 * k - 1 /\
      B1 k (6 * k - 1) - 2 < 5 * k * k + 7 * k - 1 /\
      5 * k * k + 7 * k - 1 < B1 k (6 * k) - 2) /\
    (forall k delta : Nat, 4 <= k -> k + 2 <= delta ->
      (B1 k delta - 2) + 1 - (4 * delta - 5) = (k - 3) * (delta - (k + 2))) /\
    (forall m : Nat, 2 * sumOneTo m = m * (m + 1)) /\
    (forall k : Nat, 4 <= k ->
      2 * ((k - 3) * sumOneTo (5 * k - 3)) = (k - 3) * (5 * k - 3) * (5 * k - 2)) := by
  refine ⟨?_, ?_, two_mul_sumOneTo, ?_⟩
  · intro k hk
    unfold B1
    have hs1 : 6 * k - 1 - k + 2 = 5 * k + 1 := by omega
    have hs2 : 6 * k - k + 2 = 5 * k + 2 := by omega
    rw [hs1, hs2]
    have he1 : (5 * k + 1) * (k + 1) = 5 * k * k + 6 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have he2 : (5 * k + 2) * (k + 1) = 5 * k * k + 7 * k + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    rw [he1, he2]
    refine ⟨by omega, by omega, by omega⟩
  · intro k delta hk hkd
    unfold B1
    have hs : delta - k + 2 = (delta - (k + 2)) + 4 := by omega
    rw [hs, Nat.add_mul]
    have hd : delta = (delta - (k + 2)) + (k + 2) := by omega
    let j := delta - (k + 2)
    change (j * (k + 1) + 4 * (k + 1) - 2) + 1 - (4 * delta - 5) = (k - 3) * j
    have h4d : 4 * delta = 4 * j + 4 * k + 8 := by
      rw [hd, Nat.mul_add]
      omega
    have hjk : j * (k + 1) = j * (k - 3) + 4 * j := by
      have hk1 : k + 1 = (k - 3) + 4 := by omega
      rw [hk1, Nat.mul_add, Nat.mul_comm j 4]
    rw [h4d, hjk, Nat.mul_comm (k - 3) j]
    omega
  · intro k hk
    have hsum := two_mul_sumOneTo (5 * k - 3)
    have hsub : 5 * k - 3 + 1 = 5 * k - 2 := by omega
    rw [hsub] at hsum
    calc
      2 * ((k - 3) * sumOneTo (5 * k - 3))
          = (k - 3) * (2 * sumOneTo (5 * k - 3)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm 2 (k - 3), Nat.mul_assoc]
      _ = (k - 3) * ((5 * k - 3) * (5 * k - 2)) := by rw [hsum]
      _ = (k - 3) * (5 * k - 3) * (5 * k - 2) := (Nat.mul_assoc _ _ _).symm

/-- `sol_18`: Closed-form right census (incl. exact `N_box(6) = 2037` repairing `ERR-CD-13`)
and exact `(5*mu1 + 2)(mu1 + 1)` strip factorization. -/
theorem sol_18_bondy_right_census_and_strip_factorization :
    (forall M r : Nat, 1 <= M -> sumArith4 r M = M * (2 * M + r - 1)) /\
    ((4 - 3) * sumOneTo (5 * 4 - 3) + sumArith4 0 5 = 198 /\
     (5 - 3) * sumOneTo (5 * 5 - 3) + sumArith4 0 12 = 782 /\
     (6 - 3) * sumOneTo (5 * 6 - 3) + sumArith4 2 21 = 2037) /\
    (forall m : Nat, 5 * m * m + 7 * m + 2 = (5 * m + 2) * (m + 1)) /\
    (forall k m : Nat, 1 <= m ->
      (5 * m * m + 7 * m + 2 <= (m + 1) * (k + 1) <-> 5 * m + 1 <= k)) := by
  refine ⟨sumArith4_closed, by decide, ?_, ?_⟩
  · intro m
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  · intro k m hm
    have hfac : 5 * m * m + 7 * m + 2 = (m + 1) * (5 * m + 2) := by
      rw [Nat.mul_comm (m + 1) (5 * m + 2), Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
    rw [hfac]
    constructor
    · intro hle
      have hcancel : 5 * m + 2 <= k + 1 := le_of_mul_le_pos_left (by omega) hle
      omega
    · intro hle
      exact Nat.mul_le_mul_left (m + 1) (by omega)

/-- `sol_19`: Universal two-endpoint crossing-arc sum and strict Jung surplus (`+6`). -/
theorem sol_19_two_endpoint_crossing_arc_discharge :
    forall k q rCap U b t cycLen : Nat,
      7 <= k -> k - 1 <= t -> rCap <= q + 1 ->
      2 * q + 6 - rCap <= U -> q + 2 <= b -> b <= U ->
      b * (t + 1) + 2 * (U - b) <= cycLen ->
      b * (t + 1) + 2 * (U - b) = 2 * U + b * (t - 1) /\
      B2 k (k + q) + 6 <= cycLen := by
  intro k q rCap U b t cycLen hk ht hrc hU hbLo hbHi hcyc
  have hid : b * (t + 1) + 2 * (U - b) = 2 * U + b * (t - 1) := by
    have ht1 : t + 1 = (t - 1) + 2 := by omega
    rw [ht1, Nat.mul_add, Nat.mul_comm b 2]
    have h2b : 2 * b + 2 * (U - b) = 2 * U := by
      rw [← Nat.mul_add]
      have : b + (U - b) = U := by omega
      rw [this]
    omega
  refine ⟨hid, ?_⟩
  rw [hid] at hcyc
  unfold B2
  have hsub : k + q - k + 2 = q + 2 := by omega
  rw [hsub]
  have hbt : (q + 2) * (k - 2) <= b * (t - 1) := Nat.mul_le_mul hbLo (by omega)
  have h2U : 4 * q + 12 - 2 * rCap <= 2 * U := by omega
  have hexp : (q + 2) * (k - 2) = k * (q + 2) - 2 * (q + 2) := by
    have hk2 : k = (k - 2) + 2 := by omega
    have : k * (q + 2) = (q + 2) * (k - 2) + 2 * (q + 2) := by
      conv => lhs; rw [hk2]
      rw [Nat.add_mul, Nat.mul_comm (k - 2) (q + 2)]
    omega
  have hB2Pos : 2 * (q + 2) <= k * (q + 2) := Nat.mul_le_mul_right (q + 2) (by omega)
  omega

/-- `sol_20`: Shared-neighbor private-split supersaturation (`+lambda`). -/
theorem sol_20_shared_neighbor_arc_split_supersaturation :
    forall lam q t cycLen : Nat,
      1 <= lam -> lam - 1 <= t ->
      (q + 1) * (t + 1) + 2 * (t + 1) <= cycLen ->
      B2 lam (lam + q) + lam <= cycLen := by
  intro lam q t cycLen hlam ht hcyc
  unfold B2
  have hsub : lam + q - lam + 2 = q + 2 := by omega
  rw [hsub]
  have h1 : (q + 1) * lam <= (q + 1) * (t + 1) := Nat.mul_le_mul_left (q + 1) (by omega)
  have h2 : 2 * lam <= 2 * (t + 1) := Nat.mul_le_mul_left 2 (by omega)
  have h3 : lam * (q + 2) + lam = (q + 1) * lam + 2 * lam := by
    rw [Nat.mul_comm lam (q + 2)]
    have hq2 : q + 2 = (q + 1) + 1 := by omega
    rw [hq2, Nat.add_mul, Nat.one_mul]
    omega
  omega

private theorem validTag_cases (x : Nat) (h : (x == 1 || x == 2 || x == 3) = true) :
    x = 1 \/ x = 2 \/ x = 3 := by
  cases h1 : (x == 1) with
  | true => exact Or.inl (Nat.eq_of_beq_eq_true h1)
  | false =>
    rw [h1] at h
    cases h2 : (x == 2) with
    | true => exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h2))
    | false =>
      rw [h2] at h
      cases h3 : (x == 3) with
      | true => exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true h3))
      | false => rw [h3] at h; cases h

private theorem pointwise_cross_conservation (x y : Nat)
    (hx : (x == 1 || x == 2 || x == 3) = true)
    (hy : (y == 1 || y == 2 || y == 3) = true) :
    2 * (if isCrossPair x y then 1 else 0) =
      (if x == 3 then 1 else 0) + (if y == 3 then 1 else 0) + absDiff (phiTag x) (phiTag y) := by
  rcases validTag_cases x hx with rfl | rfl | rfl <;>
  rcases validTag_cases y hy with rfl | rfl | rfl <;>
  rfl

private theorem listLastD_valid :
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
    exact listLastD_valid tail y h.2

private theorem listLastD_map_phi :
    forall (rest : List Nat) (x : Nat),
      listLastD (rest.map phiTag) (phiTag x) = phiTag (listLastD rest x)
  | [], _ => rfl
  | y :: tail, _ => listLastD_map_phi tail y

private theorem linear_cross_conservation :
    forall (rest : List Nat) (x : Nat),
      allValidTags (x :: rest) = true ->
      2 * linearCrossCount (x :: rest) +
        (if x == 3 then 1 else 0) + (if listLastD rest x == 3 then 1 else 0) =
      2 * countTag 3 (x :: rest) + pathTV ((x :: rest).map phiTag)
  | [], x, _ => by
    have h1 : linearCrossCount [x] = 0 := rfl
    have h2 : listLastD [] x = x := rfl
    have h3 : countTag 3 [x] = (if x == 3 then 1 else 0) := by
      change (if x == 3 then 1 else 0) + 0 = (if x == 3 then 1 else 0)
      omega
    have h4 : pathTV ([x].map phiTag) = 0 := rfl
    rw [h1, h2, h3, h4]
    omega
  | y :: tail, x, h => by
    have hx : (x == 1 || x == 2 || x == 3) = true := by
      unfold allValidTags at h
      simp only [Bool.and_eq_true] at h
      exact h.1
    have hrest : allValidTags (y :: tail) = true := by
      unfold allValidTags at h
      simp only [Bool.and_eq_true] at h
      exact h.2
    have hy : (y == 1 || y == 2 || y == 3) = true := by
      unfold allValidTags at hrest
      simp only [Bool.and_eq_true] at hrest
      exact hrest.1
    have hpw := pointwise_cross_conservation x y hx hy
    have ih := linear_cross_conservation tail y hrest
    have hlin : linearCrossCount (x :: y :: tail) =
        (if isCrossPair x y then 1 else 0) + linearCrossCount (y :: tail) := rfl
    have hlast : listLastD (y :: tail) x = listLastD tail y := rfl
    have hcnt : countTag 3 (x :: y :: tail) =
        (if x == 3 then 1 else 0) + countTag 3 (y :: tail) := rfl
    have hptv : pathTV ((x :: y :: tail).map phiTag) =
        absDiff (phiTag x) (phiTag y) + pathTV ((y :: tail).map phiTag) := rfl
    rw [hlin, hlast, hcnt, hptv]
    omega

private theorem mem_map_phi :
    forall (xs : List Nat) (t : Nat),
      Membership.mem xs t -> Membership.mem (xs.map phiTag) (phiTag t)
  | [], _, h => by cases h
  | _ :: rest, _, List.Mem.head _ => List.Mem.head (rest.map phiTag)
  | x :: rest, t, List.Mem.tail _ hm => List.Mem.tail (phiTag x) (mem_map_phi rest t hm)

/-- `sol_21`: Exact pointwise and cyclic conservation law `2*b = 2*|S| + cyclicTV(phi) => b >= |S| + 2`. -/
theorem sol_21_cyclic_cross_detour_conservation :
    (forall x y : Nat,
      (x == 1 || x == 2 || x == 3) = true ->
      (y == 1 || y == 2 || y == 3) = true ->
      2 * (if isCrossPair x y then 1 else 0) =
        (if x == 3 then 1 else 0) + (if y == 3 then 1 else 0) + absDiff (phiTag x) (phiTag y)) /\
    (forall (a b : Nat) (xs : List Nat),
      allValidTags (a :: b :: xs) = true ->
      Membership.mem (a :: b :: xs) 1 ->
      Membership.mem (a :: b :: xs) 2 ->
      countTag 3 (a :: b :: xs) + 2 <= cyclicCrossCount (a :: b :: xs)) := by
  refine ⟨pointwise_cross_conservation, ?_⟩
  intro a b xs hval hm1 hm2
  have ha : (a == 1 || a == 2 || a == 3) = true := by
    unfold allValidTags at hval
    simp only [Bool.and_eq_true] at hval
    exact hval.1
  have hlastVal : (listLastD (b :: xs) a == 1 || listLastD (b :: xs) a == 2 ||
      listLastD (b :: xs) a == 3) = true := listLastD_valid (b :: xs) a hval
  have hlin := linear_cross_conservation (b :: xs) a hval
  have hclose := pointwise_cross_conservation (listLastD (b :: xs) a) a hlastVal ha
  have hcyc : cyclicCrossCount (a :: b :: xs) =
      linearCrossCount (a :: b :: xs) +
        (if isCrossPair (listLastD (b :: xs) a) a then 1 else 0) := rfl
  have hctv : cyclicTV ((a :: b :: xs).map phiTag) =
      pathTV ((a :: b :: xs).map phiTag) +
        absDiff (phiTag (listLastD (b :: xs) a)) (phiTag a) := by
    change pathTV (phiTag a :: phiTag b :: xs.map phiTag) +
        absDiff (listLastD (phiTag b :: xs.map phiTag) (phiTag a)) (phiTag a) =
      pathTV ((a :: b :: xs).map phiTag) +
        absDiff (phiTag (listLastD (b :: xs) a)) (phiTag a)
    have hml : listLastD (phiTag b :: xs.map phiTag) (phiTag a) =
        phiTag (listLastD (b :: xs) a) := listLastD_map_phi (b :: xs) a
    rw [hml]
    rfl
  have htot : 2 * cyclicCrossCount (a :: b :: xs) =
      2 * countTag 3 (a :: b :: xs) + cyclicTV ((a :: b :: xs).map phiTag) := by
    rw [hcyc, hctv]
    omega
  have hmPhi1 : Membership.mem (phiTag a :: phiTag b :: xs.map phiTag) (phiTag 1) :=
    mem_map_phi (a :: b :: xs) 1 hm1
  have hmPhi2 : Membership.mem (phiTag a :: phiTag b :: xs.map phiTag) (phiTag 2) :=
    mem_map_phi (a :: b :: xs) 2 hm2
  have htv4 : 2 * absDiff (phiTag 1) (phiTag 2) <=
      cyclicTV (phiTag a :: phiTag b :: xs.map phiTag) :=
    sol_12_open_prob2_cyclic_tv_obstruction.1 (phiTag a) (phiTag b) (xs.map phiTag)
      (phiTag 1) (phiTag 2) hmPhi1 hmPhi2
  have hdiff2 : absDiff (phiTag 1) (phiTag 2) = 2 := rfl
  rw [hdiff2] at htv4
  change 2 * 2 <= cyclicTV ((a :: b :: xs).map phiTag) at htv4
  omega

/-- `sol_22`: Strict `PD_lambda \ CD_lambda` supersaturation at `lambda = 4` and `(lambda - 4)*q < 8`. -/
theorem sol_22_open_prob3_pd_cd_supersaturation :
    (forall cBar pBar : Nat,
      (cBar = 0 -> pBar = 0 -> pBar <= cBar) /\
      (cBar = 1 -> pBar <= 1 -> pBar <= cBar)) /\
    (forall lam q rCap : Nat, 4 <= lam -> rCap <= q + 1 ->
      2 * (2 * q + 6 - rCap) + (rCap + 2) * (lam - 2) =
        2 * lam + 4 * q + 8 + rCap * (lam - 4)) /\
    (forall q : Nat, B2 4 (4 + q) + 8 = 2 * 4 + 4 * q + 8) /\
    (forall lam q : Nat, 4 <= lam ->
      (B2 lam (lam + q) < 2 * lam + 4 * q + 8 <-> (lam - 4) * q < 8)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro cBar pBar
    exact ⟨fun hc hp => by omega, fun hc hp => by omega⟩
  · intro lam q rCap hlam hrc
    have h1 : 2 * (2 * q + 6 - rCap) = 4 * q + 12 - 2 * rCap := by omega
    have h2 : (rCap + 2) * (lam - 2) = rCap * (lam - 4) + 2 * rCap + 2 * lam - 4 := by
      have hl2 : lam - 2 = (lam - 4) + 2 := by omega
      rw [hl2, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [h1, h2]
    omega
  · intro q
    unfold B2
    have hs : 4 + q - 4 + 2 = q + 2 := by omega
    rw [hs]
    omega
  · intro lam q hlam
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hexp : lam * (q + 2) = (lam - 4) * q + 4 * q + 2 * lam := by
      have hl4 : lam = (lam - 4) + 4 := by omega
      conv => lhs; rw [hl4]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hexp]
    constructor <;> (intro h; omega)

/-- `sol_23` (`ERR-CD-07` strengthened): Universal heterogeneous hub-cut rigidity
proving full `lam - 2 <= q /\ 2 <= q /\ lam - 1 <= cBarR`. -/
theorem sol_23_heterogeneous_hub_cut_rigidity :
    forall lam q cycLen dR cBarR : Nat,
      4 <= lam ->
      lam * lam <= cycLen ->
      cycLen = B2 lam (lam + q) ->
      q <= dR ->
      dR + 1 <= cBarR ->
      lam - 2 <= q /\ 2 <= q /\ lam - 1 <= cBarR := by
  intro lam q cycLen dR cBarR hlam hsq heq hdR hcR
  unfold B2 at heq
  have hs : lam + q - lam + 2 = q + 2 := by omega
  rw [hs] at heq
  have hle : lam * lam <= lam * (q + 2) := by omega
  have hq : lam <= q + 2 := le_of_mul_le_pos_left (by omega) hle
  exact ⟨by omega, by omega, by omega⟩

/-- `sol_24`: Sharp longest-cycle intersection lower bound and Smith-threshold discharge. -/
theorem sol_24_open_prob4_longest_cycle_intersection :
    (forall c s t : Nat, c - s <= s * t -> c <= s * (t + 1)) /\
    (forall k a : Nat, 2 <= k -> 1 <= a ->
      let c := k * (a + 1); let t := a; let s := k
      c = s * (t + 1)) /\
    (forall k delta t c s : Nat,
      2 <= k -> 1 <= t -> t <= k - 1 ->
      k * k + k <= 2 * delta + 2 ->
      2 * (delta - t + 1) <= c ->
      c <= s * (t + 1) ->
      k <= s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c s t h
    have : s * (t + 1) = s * t + s := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro _ _ _ _
    rfl
  · intro k delta t c s hk htLo htHi hdeg hc hs
    have hgt : (k - 1) * (t + 1) < 2 * (delta - t + 1) := by
      have hprod : (k - 1) * (t + 1) <= (k - 1) * k :=
        Nat.mul_le_mul_left (k - 1) (by omega)
      have hkk : (k - 1) * k + k = k * k := by
        have hk1 : (k - 1) + 1 = k := by omega
        calc
          (k - 1) * k + k = (k - 1) * k + 1 * k := by rw [Nat.one_mul]
          _ = ((k - 1) + 1) * k := (Nat.add_mul (k - 1) 1 k).symm
          _ = k * k := by rw [hk1]
      omega
    have hltMul : (k - 1) * (t + 1) < s * (t + 1) := by omega
    have hlt : k - 1 < s := lt_of_mul_lt_pos_right hltMul
    omega

/-- `sol_25`: Complete degree-column annihilation (Zou + Dual Ma–Ning–Zhao overlap). -/
theorem sol_25_bondy_sqrt_column_annihilation :
    (forall k delta n : Nat,
      4 <= k -> k < delta ->
      5 * (mu1 k delta) * (mu1 k delta) + 3 * (mu1 k delta) + 9 <= 4 * k ->
      (n <= 4 * delta - 6 \/ 5 * (mu1 k delta) * (mu1 k delta) + 7 * (mu1 k delta) <= n)) /\
    (let k := 26; let delta := 29; let m := mu1 k delta
     m = 4 /\ 5 * m * m + 3 * m + 9 <= 4 * k /\
     5 * m * m + 7 * m = 108 /\ 4 * delta - 6 = 110) := by
  refine ⟨?_, by decide⟩
  intro k delta n hk hkd hover
  unfold mu1 at hover ⊢
  match Nat.decLe n (4 * delta - 6) with
  | isTrue hlo => exact Or.inl hlo
  | isFalse hhi =>
    apply Or.inr
    have hgt : 4 * delta - 5 <= n := by omega
    omega

/-- `sol_26`: Bondy–Jung coupling, `Theta(k^4)` right-tail annihilation, linear `6k/5` wall,
and exact `4k(2k + 3)` census collapse for `k ∈ {4, 5, 6}`. -/
theorem sol_26_bondy_jung_coupling_and_tail_annihilation :
    (forall k delta n : Nat,
      4 <= k -> k <= delta ->
      B2 k delta + k <= n ->
      n <= B1 k delta - 2 ->
      n <= 5 * k * k + 7 * k - 1 ->
      2 * k <= delta /\ delta <= 6 * k + 3) /\
    (forall k delta : Nat,
      4 <= k -> 6 * k + 4 <= delta ->
      5 * k * k + 7 * k <= B2 k delta + k) /\
    (forall k : Nat, 4 <= k ->
      sumOneTo (4 * k) + 10 * k = 4 * k * (2 * k + 3)) /\
    (4 * 4 * (2 * 4 + 3) = 176 /\
     4 * 5 * (2 * 5 + 3) = 260 /\
     4 * 6 * (2 * 6 + 3) = 360) /\
    (forall k delta : Nat,
      7 <= k -> k <= delta ->
      (delta <= k + 4 \/ 5 * delta <= 6 * k - 12) ->
      delta < 2 * k) := by
  refine ⟨?_, ?_, ?_, by decide, ?_⟩
  · intro k delta n hk hkd hlo hhi1 hhi2
    unfold B2 at hlo
    unfold B1 at hhi1
    have hmul : (delta - k + 2) * (k + 1) = k * (delta - k + 2) + (delta - k + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    have hleft : 2 * k <= delta := by omega
    have hrightMul : k * (delta - k + 3) <= 5 * k * k + 7 * k - 1 := by
      have hd3 : delta - k + 3 = (delta - k + 2) + 1 := by omega
      have heq : k * (delta - k + 3) = k * (delta - k + 2) + k := by
        rw [hd3, Nat.mul_add, Nat.mul_one]
      omega
    have hltMul : k * (delta - k + 3) < k * (5 * k + 7) := by
      have hexp : k * (5 * k + 7) = 5 * k * k + 7 * k := by
        rw [Nat.mul_add]
        have : k * (5 * k) = 5 * k * k := by
          rw [Nat.mul_comm k (5 * k), Nat.mul_assoc]
        rw [this, Nat.mul_comm k 7]
      omega
    have hlt : delta - k + 3 < 5 * k + 7 := lt_of_mul_lt_pos_right (by
      rw [Nat.mul_comm (delta - k + 3) k, Nat.mul_comm (5 * k + 7) k]; exact hltMul)
    exact ⟨hleft, by omega⟩
  · intro k delta hk hd
    unfold B2
    have hle : 5 * k + 7 <= delta - k + 3 := by omega
    have hmul : k * (5 * k + 7) <= k * (delta - k + 3) := Nat.mul_le_mul_left k hle
    have h1 : k * (5 * k + 7) = 5 * k * k + 7 * k := by
      rw [Nat.mul_add]
      have : k * (5 * k) = 5 * k * k := by
        rw [Nat.mul_comm k (5 * k), Nat.mul_assoc]
      rw [this, Nat.mul_comm k 7]
    have h2 : k * (delta - k + 3) = k * (delta - k + 2) + k := by
      have hd3 : delta - k + 3 = (delta - k + 2) + 1 := by omega
      rw [hd3, Nat.mul_add, Nat.mul_one]
    omega
  · intro k hk
    have h2 := two_mul_sumOneTo (4 * k)
    have hrhs : 2 * (4 * k * (2 * k + 3)) = 4 * k * (4 * k + 1) + 2 * (10 * k) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have h1 : 2 * (4 * k * (2 * k)) = 4 * k * (4 * k) := by
        have : 4 * k * (2 * k) = 8 * (k * k) := by
          calc
            4 * k * (2 * k) = 4 * (k * (2 * k)) := Nat.mul_assoc 4 k (2 * k)
            _ = 4 * (2 * (k * k)) := by rw [← Nat.mul_assoc k 2 k, Nat.mul_comm k 2, Nat.mul_assoc]
            _ = (4 * 2) * (k * k) := (Nat.mul_assoc 4 2 (k * k)).symm
            _ = 8 * (k * k) := rfl
        have h2a : 4 * k * (4 * k) = 16 * (k * k) := by
          calc
            4 * k * (4 * k) = 4 * (k * (4 * k)) := Nat.mul_assoc 4 k (4 * k)
            _ = 4 * (4 * (k * k)) := by rw [← Nat.mul_assoc k 4 k, Nat.mul_comm k 4, Nat.mul_assoc]
            _ = (4 * 4) * (k * k) := (Nat.mul_assoc 4 4 (k * k)).symm
            _ = 16 * (k * k) := rfl
        rw [this, h2a]; omega
      have h3 : 2 * (4 * k * 3) = 24 * k := by omega
      have h4 : 4 * k * 1 = 4 * k := Nat.mul_one (4 * k)
      omega
    omega
  · intro k delta hk hkd hcase
    rcases hcase with h1 | h2 <;> omega

/-- `sol_27`: Exact Jung crossing-deficit identity, unconditional `b = q + 1` closure
for `k ∈ {7, 8, 9, 10}`, and endpoint-only barrier `(k - 4)q > 8`. -/
theorem sol_27_jung_crossing_deficit_and_endpoint_barrier :
    (forall k q rCap D deltaNC : Nat,
      7 <= k -> rCap <= q -> D <= q + 2 ->
      2 * (2 * q + 6 - rCap) + (q + 2 - D) * (k - 2) + deltaNC + D * (k - 2) =
        B2 k (k + q) + deltaNC + 2 * (q - rCap) + 8) /\
    (forall k q rCap D deltaNC : Nat,
      7 <= k -> rCap <= q -> D <= q + 2 ->
      D * (k - 2) <= deltaNC + 2 * (q - rCap) + 8 ->
      B2 k (k + q) <= 2 * (2 * q + 6 - rCap) + (q + 2 - D) * (k - 2) + deltaNC) /\
    (forall k q rCap : Nat,
      7 <= k -> k <= 10 -> rCap <= q ->
      B2 k (k + q) <= 2 * (2 * q + 6 - rCap) + (q + 1) * (k - 2)) /\
    (forall k q : Nat, 4 <= k ->
      (2 * (2 * q + 6) + 2 * (k - 2) < B2 k (k + q) <-> 8 < (k - 4) * q)) /\
    (2 * (2 * 3 + 6) + 2 * (7 - 2) = 34 /\ B2 7 10 = 35) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro k q rCap D deltaNC hk hr hD
    unfold B2
    have hs : k + q - k + 2 = q + 2 := by omega
    rw [hs]
    have hadd : (q + 2 - D) * (k - 2) + D * (k - 2) = (q + 2) * (k - 2) := by
      rw [← Nat.add_mul]
      have : (q + 2 - D) + D = q + 2 := by omega
      rw [this]
    have hmul : (q + 2) * (k - 2) + 2 * (q + 2) = k * (q + 2) := by
      rw [Nat.mul_comm 2 (q + 2), ← Nat.mul_add]
      have : (k - 2) + 2 = k := by omega
      rw [this, Nat.mul_comm]
    omega
  · intro k q rCap D deltaNC hk hr hD hcond
    have hid := (by
      unfold B2
      have hs : k + q - k + 2 = q + 2 := by omega
      rw [hs]
      have hadd : (q + 2 - D) * (k - 2) + D * (k - 2) = (q + 2) * (k - 2) := by
        rw [← Nat.add_mul]
        have : (q + 2 - D) + D = q + 2 := by omega
        rw [this]
      have hmul : (q + 2) * (k - 2) + 2 * (q + 2) = k * (q + 2) := by
        rw [Nat.mul_comm 2 (q + 2), ← Nat.mul_add]
        have : (k - 2) + 2 = k := by omega
        rw [this, Nat.mul_comm]
      omega : 2 * (2 * q + 6 - rCap) + (q + 2 - D) * (k - 2) + deltaNC + D * (k - 2) =
        B2 k (k + q) + deltaNC + 2 * (q - rCap) + 8)
    omega
  · intro k q rCap hk hk10 hr
    have h1 : (q + 1) * (k - 2) + (k - 2) = (q + 2) * (k - 2) := by
      have : q + 1 + 1 = q + 2 := by omega
      calc
        (q + 1) * (k - 2) + (k - 2) = (q + 1) * (k - 2) + 1 * (k - 2) := by rw [Nat.one_mul]
        _ = (q + 1 + 1) * (k - 2) := (Nat.add_mul (q + 1) 1 (k - 2)).symm
        _ = (q + 2) * (k - 2) := by rw [this]
    unfold B2
    have hs : k + q - k + 2 = q + 2 := by omega
    rw [hs]
    have hmul : (q + 2) * (k - 2) + 2 * (q + 2) = k * (q + 2) := by
      rw [Nat.mul_comm 2 (q + 2), ← Nat.mul_add]
      have : (k - 2) + 2 = k := by omega
      rw [this, Nat.mul_comm]
    omega
  · intro k q hk
    unfold B2
    have hs : k + q - k + 2 = q + 2 := by omega
    rw [hs]
    have hexp : k * (q + 2) = (k - 4) * q + 4 * q + 2 * k := by
      have hk4 : k = (k - 4) + 4 := by omega
      conv => lhs; rw [hk4]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hexp]
    constructor <;> (intro h; omega)

/-- `sol_28`: Sharp `r`-dependent hyperbola `(lam - 4)(q - r) < 8`, universal `r >= q`
closure, and tree/forest elimination for `(lam - 4)(q - r) < 4(lam - 2)`. -/
theorem sol_28_pd_cd_r_hyperbola_and_tree_elimination :
    (forall lam q rCap : Nat, 4 <= lam -> rCap <= q ->
      (B2 lam (lam + q) < 2 * lam + 4 * q + 8 + rCap * (lam - 4) <->
        (lam - 4) * (q - rCap) < 8)) /\
    (forall lam q : Nat, 4 <= lam ->
      2 * (2 * q + 6 - q) + (q + 2) * (lam - 2) = B2 lam (lam + q) + 8 /\
      (q + 4) * lam = B2 lam (lam + q) + 2 * lam) /\
    (forall lam q rCap : Nat, 4 <= lam -> q + 3 <= rCap ->
      B2 lam (lam + q) + lam <= rCap * lam) /\
    (forall lam q rCap : Nat, 4 <= lam -> rCap <= q + 2 ->
      2 * (2 * lam + 2 * q - 2 - rCap) + (rCap + 2) * (lam - 2) =
        6 * lam + 4 * q - 8 + rCap * (lam - 4)) /\
    (forall lam q rCap : Nat, 4 <= lam -> rCap <= q ->
      (B2 lam (lam + q) < 6 * lam + 4 * q - 8 + rCap * (lam - 4) <->
        (lam - 4) * (q - rCap) < 4 * (lam - 2))) /\
    (forall lam q rCap : Nat, 4 <= lam -> rCap <= q -> q - rCap <= 4 ->
      B2 lam (lam + q) + 8 <= 6 * lam + 4 * q - 8 + rCap * (lam - 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam q rCap hlam hr
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hexp : lam * (q + 2) = (lam - 4) * q + 4 * q + 2 * lam := by
      have hl4 : lam = (lam - 4) + 4 := by omega
      conv => lhs; rw [hl4]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsub : (lam - 4) * (q - rCap) + rCap * (lam - 4) = (lam - 4) * q := by
      rw [Nat.mul_comm rCap (lam - 4), ← Nat.mul_add]
      have : (q - rCap) + rCap = q := by omega
      rw [this]
    rw [hexp]
    constructor <;> (intro h; omega)
  · intro lam q hlam
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    constructor
    · have h1 : (q + 2) * (lam - 2) + 2 * (q + 2) = lam * (q + 2) := by
        rw [Nat.mul_comm 2 (q + 2), ← Nat.mul_add]
        have : (lam - 2) + 2 = lam := by omega
        rw [this, Nat.mul_comm]
      omega
    · have hq4 : q + 4 = (q + 2) + 2 := by omega
      rw [hq4, Nat.add_mul, Nat.mul_comm (q + 2) lam]
  · intro lam q rCap hlam hr
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hle : (q + 3) * lam <= rCap * lam := Nat.mul_le_mul_right lam hr
    have heq : (q + 3) * lam = lam * (q + 2) + lam := by
      have : q + 3 = (q + 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm (q + 2) lam]
    omega
  · intro lam q rCap hlam hr
    have h1 : 2 * (2 * lam + 2 * q - 2 - rCap) = 4 * lam + 4 * q - 4 - 2 * rCap := by omega
    have h2 : (rCap + 2) * (lam - 2) = rCap * (lam - 4) + 2 * rCap + 2 * lam - 4 := by
      have hl2 : lam - 2 = (lam - 4) + 2 := by omega
      rw [hl2, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [h1, h2]
    omega
  · intro lam q rCap hlam hr
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hexp : lam * (q + 2) = (lam - 4) * q + 4 * q + 2 * lam := by
      have hl4 : lam = (lam - 4) + 4 := by omega
      conv => lhs; rw [hl4]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsub : (lam - 4) * (q - rCap) + rCap * (lam - 4) = (lam - 4) * q := by
      rw [Nat.mul_comm rCap (lam - 4), ← Nat.mul_add]
      have : (q - rCap) + rCap = q := by omega
      rw [this]
    rw [hexp]
    constructor <;> (intro h; omega)
  · intro lam q rCap hlam hr hqr4
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hexp : lam * (q + 2) = (lam - 4) * q + 4 * q + 2 * lam := by
      have hl4 : lam = (lam - 4) + 4 := by omega
      conv => lhs; rw [hl4]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsub : (lam - 4) * (q - rCap) + rCap * (lam - 4) = (lam - 4) * q := by
      rw [Nat.mul_comm rCap (lam - 4), ← Nat.mul_add]
      have : (q - rCap) + rCap = q := by omega
      rw [this]
    have hbd : (lam - 4) * (q - rCap) <= (lam - 4) * 4 := Nat.mul_le_mul_left (lam - 4) hqr4
    rw [hexp]
    omega

/-- `sol_29`: Unconditional dominating-cycle Smith discharge (`t = 1`), Dirac-coupled
threshold, and linear-degree `B2`-coupled threshold (`delta >= 2k - 2`). -/
theorem sol_29_smith_linear_degree_and_dominating_discharge :
    (forall k delta c s : Nat,
      2 <= k -> k <= delta -> 2 * delta <= c -> c <= 2 * s -> k <= s) /\
    (forall k delta t c s : Nat,
      2 <= k -> 1 <= t ->
      (k - 1) * (t + 1) < 2 * delta ->
      2 * delta <= c -> c <= s * (t + 1) ->
      k <= s) /\
    (forall k delta t c s : Nat,
      2 <= k -> k <= delta -> 1 <= t ->
      (k - 1) * (t + 1) < k * (delta - k + 2) ->
      B2 k delta <= c -> c <= s * (t + 1) ->
      k <= s) /\
    (forall k delta c s : Nat,
      2 <= k -> 2 * k - 2 <= delta ->
      B2 k delta <= c -> c <= s * k ->
      k <= s) /\
    (forall k t : Nat, 2 <= k -> 1 <= t ->
      B2 k (k + t - 1) = k * (t + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k delta c s hk hkd hc hs
    omega
  · intro k delta t c s hk ht hcond hc hs
    have hlt : (k - 1) * (t + 1) < s * (t + 1) := by omega
    have hks : k - 1 < s := lt_of_mul_lt_pos_right hlt
    omega
  · intro k delta t c s hk hkd ht hcond hc hs
    unfold B2 at hc
    have hlt : (k - 1) * (t + 1) < s * (t + 1) := by omega
    have hks : k - 1 < s := lt_of_mul_lt_pos_right hlt
    omega
  · intro k delta c s hk hd hc hs
    unfold B2 at hc
    have hge : k * k <= k * (delta - k + 2) := Nat.mul_le_mul_left k (by omega)
    have hle : k * k <= k * s := by
      have hcomm : s * k = k * s := Nat.mul_comm s k
      omega
    exact le_of_mul_le_pos_left (by omega) hle
  · intro k t hk ht
    unfold B2
    have : k + t - 1 - k + 2 = t + 1 := by omega
    rw [this]

/-- `sol_30`: Canonical Kelmans degree-sum/potential monotonicity and `G_5^cut` witness. -/
theorem sol_30_kelmans_multistep_and_exact_2cut_witness :
    (forall du dv a b : Nat,
      a <= du -> a <= b -> dv = du + (b - a) ->
      (du - a) + (dv + a) = du + dv /\
      (du - a) * (du - a) + (dv + a) * (dv + a) = du * du + dv * dv + 2 * a * b /\
      2 * a * a <= 2 * a * b) /\
    (g5cutAdj k0 k1 = true /\
     g5cutAdj k0 k2 = true /\
     g5cutAdj k1 k2 = true /\
     IsWalk g5cutAdj [k2, k1, k4, k3] /\
     IsWalk g5cutAdj [k2, k0, k3, k4] /\
     IsWalk g5cutAdj [k0, k1, k4, k3] /\
     IsWalk g5cutAdj [k4, k1, k0, k2] /\
     IsWalk g5cutAdj [k3, k0, k1, k2] /\
     kelmansAdj g5cutAdj k0 k1 k0 k3 = false /\
     kelmansAdj g5cutAdj k0 k1 k0 k4 = false /\
     kelmansAdj g5cutAdj k0 k1 k2 k3 = false /\
     kelmansAdj g5cutAdj k0 k1 k2 k4 = false) := by
  refine ⟨?_, ?_⟩
  · intro du dv a b had hab hdv
    have h1 : (du - a) + (dv + a) = du + dv := by omega
    have hsq1 : (du - a) * (du - a) + 2 * (a * du) = du * du + a * a := by
      have hdu : du = (du - a) + a := by omega
      have hdu2 : du * du = (du - a) * (du - a) + 2 * (a * (du - a)) + a * a := by
        conv => lhs; rw [hdu]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : (du - a) * a = a * (du - a) := Nat.mul_comm (du - a) a
        omega
      have hadu : a * du = a * (du - a) + a * a := by
        conv => lhs; rw [hdu]
        rw [Nat.mul_add]
      rw [hdu2, hadu]
      omega
    have hsq2 : (dv + a) * (dv + a) = dv * dv + 2 * (a * dv) + a * a := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : dv * a = a * dv := Nat.mul_comm dv a
      omega
    have hdiff : a * dv = a * du + a * (b - a) := by
      rw [hdv, Nat.mul_add]
    have hba : a * (b - a) + a * a = a * b := by
      rw [← Nat.mul_add]
      have : (b - a) + a = b := by omega
      rw [this]
    have h2ab : 2 * a * b = 2 * (a * b) := Nat.mul_assoc 2 a b
    have h2 : (du - a) * (du - a) + (dv + a) * (dv + a) = du * du + dv * dv + 2 * a * b := by omega
    have h3 : 2 * a * a <= 2 * a * b := Nat.mul_le_mul_left (2 * a) hab
    exact ⟨h1, h2, h3⟩
  · exact ⟨rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, trivial⟩,
      ⟨rfl, rfl, rfl, trivial⟩,
      ⟨rfl, rfl, rfl, trivial⟩,
      ⟨rfl, rfl, rfl, trivial⟩,
      ⟨rfl, rfl, rfl, trivial⟩,
      rfl, rfl, rfl, rfl⟩

end CycleDominationCore
