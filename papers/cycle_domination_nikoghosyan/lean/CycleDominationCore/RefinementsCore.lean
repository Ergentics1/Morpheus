/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CycleDominationCore.RefinementsDefs
public import CycleDominationCore.KelmansPathLifting

/-!
# Paper #19 Pure-Init Core Refinements (`sol_01`, `sol_02`, `sol_05`–`sol_16`)

Constructive, choice-free (`0 Classical.choice`, `0 sorryAx`) proofs of dual involutions,
tight quadratic domination, full-domain sharpness families, Bondy finite-box reductions,
cyclic total variation (`sol_12`), and **repaired `ERR-CD-07` endpoint-degree forcing (`sol_13`)**
using the genuine degree-budget premise `delta <= degInt + commonOnC`.
-/

@[expose] public section

namespace CycleDominationCore

private theorem absDiff_symm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  rcases dec_split (P := a <= b) with h1 | h1 <;> rcases dec_split (P := b <= a) with h2 | h2 <;>
    simp [h1, h2] <;> omega

private theorem absDiff_tri (a b c : Nat) : absDiff a c <= absDiff a b + absDiff b c := by
  unfold absDiff
  rcases dec_split (P := a <= c) with h1 | h1 <;>
    rcases dec_split (P := a <= b) with h2 | h2 <;>
    rcases dec_split (P := b <= c) with h3 | h3 <;>
    simp [h1, h2, h3] <;> omega

private theorem listLastD_append_cons :
    forall (l r : List Nat) (x d : Nat), listLastD (l ++ x :: r) d = listLastD r x
  | [], _, _, _ => rfl
  | a :: rest, r, x, _ => listLastD_append_cons rest r x a

private theorem pathTV_ge_endpoints : forall (a : Nat) (xs : List Nat),
    absDiff a (listLastD xs a) <= pathTV (a :: xs)
  | a, [] => by simp [absDiff, listLastD, pathTV]
  | _, [_] => by simp [listLastD, pathTV]
  | a, b :: c :: rest => by
      have ih := pathTV_ge_endpoints b (c :: rest)
      have htri := absDiff_tri a b (listLastD rest c)
      simp only [pathTV, listLastD] at ih ⊢
      omega

private theorem pathTV_append (a : Nat) :
    forall (l r : List Nat),
      pathTV (a :: (l ++ r)) =
        match r with
        | [] => pathTV (a :: l)
        | b :: bs => pathTV (a :: l) + absDiff (listLastD l a) b + pathTV (b :: bs) := by
  intro l r
  induction l generalizing a with
  | nil =>
      cases r with
      | nil => simp [pathTV]
      | cons b bs => simp [listLastD, pathTV]
  | cons x xs ih =>
      cases r with
      | nil => simp
      | cons b bs =>
          have ih' := ih x
          simp only [List.cons_append, pathTV, listLastD] at ih' ⊢
          rw [ih']; omega

private theorem cyclicTV_ge_two_absDiff_ordered (a b : Nat) (xs : List Nat) (u v : Nat)
    (hord : exists l1 l2 l3 : List Nat, (a :: b :: xs) = l1 ++ u :: l2 ++ v :: l3) :
    2 * absDiff u v <= cyclicTV (a :: b :: xs) := by
  rcases hord with ⟨l1, l2, l3, heq⟩
  have hlen : pathTV (a :: b :: xs) = pathTV (l1 ++ u :: l2 ++ v :: l3) := by rw [heq]
  dsimp only [cyclicTV]
  rw [hlen]
  cases l1 with
  | nil =>
      simp only [List.nil_append] at heq ⊢
      have ⟨hua, htl⟩ := List.cons.inj heq
      subst hua
      have hlast : listLastD (b :: xs) a = listLastD l3 v := by
        rw [htl]; exact listLastD_append_cons l2 l3 v a
      rw [hlast]
      rw [show (a :: l2) ++ v :: l3 = a :: (l2 ++ v :: l3) from rfl]
      have hsplit := pathTV_append a l2 (v :: l3)
      simp only at hsplit
      rw [hsplit]
      have h1 := pathTV_ge_endpoints a l2
      have h2 := pathTV_ge_endpoints v l3
      have htri1 := absDiff_tri a (listLastD l2 a) v
      have htri2 := absDiff_tri v (listLastD l3 v) a
      have hsym := absDiff_symm v a
      omega
  | cons a0 as =>
      simp only [List.cons_append] at heq ⊢
      have ⟨haeq, htl⟩ := List.cons.inj heq
      subst haeq
      have hlast : listLastD (b :: xs) a = listLastD l3 v := by
        rw [htl, show as ++ u :: l2 ++ v :: l3 = (as ++ [u] ++ l2) ++ v :: l3 by simp [List.append_assoc]]
        exact listLastD_append_cons (as ++ [u] ++ l2) l3 v a
      rw [hlast]
      have hs1 := pathTV_append a as (u :: (l2 ++ v :: l3))
      simp only at hs1
      rw [show as ++ u :: l2 ++ v :: l3 = as ++ (u :: (l2 ++ v :: l3)) by simp [List.append_assoc]]
      rw [hs1]
      have hs2 := pathTV_append u l2 (v :: l3)
      simp only at hs2
      rw [hs2]
      have h0 := pathTV_ge_endpoints a as
      have h1 := pathTV_ge_endpoints u l2
      have h2 := pathTV_ge_endpoints v l3
      have ht0 := absDiff_tri a (listLastD as a) u
      have ht1 := absDiff_tri u (listLastD l2 u) v
      have ht2 := absDiff_tri v (listLastD l3 v) a
      have ht3 := absDiff_tri v a u
      have hsym := absDiff_symm v u
      omega

private theorem mem_pair_ordered {V : Type} [DecidableEq V] :
    forall (l : List V) (u v : V), u ∈ l -> v ∈ l ->
      u = v \/
      (exists l1 l2 l3 : List V, l = l1 ++ u :: l2 ++ v :: l3) \/
      (exists l1 l2 l3 : List V, l = l1 ++ v :: l2 ++ u :: l3) := by
  intro l u v hu hv
  rcases dec_split (P := u = v) with huv | huv
  · exact Or.inl huv
  · rcases mem_split_list l u hu with ⟨l1, l2, rfl⟩
    have hv' : v ∈ l1 \/ v ∈ l2 := by
      rcases List.mem_append.mp hv with h1 | h2
      · exact Or.inl h1
      · cases h2 with
        | head => exact absurd rfl huv
        | tail _ h3 => exact Or.inr h3
    rcases hv' with h1 | h2
    · rcases mem_split_list l1 v h1 with ⟨a1, a2, rfl⟩
      exact Or.inr (Or.inr ⟨a1, a2, l2, by simp [List.append_assoc]⟩)
    · rcases mem_split_list l2 v h2 with ⟨b1, b2, rfl⟩
      exact Or.inr (Or.inl ⟨l1, b1, b2, by simp [List.append_assoc]⟩)

/-- `sol_01`: Exact separation of Theorem 1 involution `mu1` and Theorem 2 involution `mu2`. -/
theorem sol_01_dual_involutions_separation :
    (forall lam delta : Nat, 1 <= lam -> lam <= delta ->
      B1 (mu1 lam delta) delta = B1 lam delta) /\
    (forall lam delta : Nat, 2 <= lam -> lam <= delta ->
      2 <= mu2 lam delta /\ mu2 lam delta <= delta /\
      B2 (mu2 lam delta) delta = B2 lam delta) /\
    (forall lam delta : Nat, lam <= delta -> delta - lam + 2 < lam ->
      mu2 lam delta < lam /\
      B2 (mu1 lam delta) delta < B2 lam delta /\
      B2 (mu2 lam delta) delta = B2 lam delta) /\
    (B2 (mu1 7 9) 9 = 24 /\ B2 (mu2 7 9) 9 = 28 /\ B2 7 9 = 28) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam delta h1 hle
    unfold B1 mu1
    have hA : delta - (delta - lam + 1) + 2 = lam + 1 := by omega
    have hB : (delta - lam + 1) + 1 = delta - lam + 2 := by omega
    rw [hA, hB, Nat.mul_comm]
  · intro lam delta h2 hle
    unfold B2 mu2
    have hC : delta - (delta - lam + 2) + 2 = lam := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [hC, Nat.mul_comm]
  · intro lam delta hle hlt
    unfold B2 mu1 mu2
    have hC : delta - (delta - lam + 2) + 2 = lam := by omega
    have hD : delta - (delta - lam + 1) + 2 = lam + 1 := by omega
    refine ⟨hlt, ?_, ?_⟩
    · rw [hD]
      let q := delta - lam
      have hq : delta - lam = q := rfl
      rw [hq] at hlt ⊢
      have h1 : (q + 1) * (lam + 1) = (q + 1) * lam + (q + 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : lam * (q + 2) = (q + 1) * lam + lam := by
        rw [Nat.mul_comm lam (q + 2), show q + 2 = (q + 1) + 1 from rfl, Nat.add_mul, Nat.one_mul]
      rw [h1, h2]; omega
    · rw [hC, Nat.mul_comm]
  · decide

/-- `sol_02`: Tight quadratic domination (`+t`), upper regime, and negative-slack witness. -/
theorem sol_02_tight_quadratic_bridge_and_counterwitness :
    (forall delta lam t : Nat, lam <= t -> t <= delta - lam ->
      (t + 1) * (delta - t + 1) + t + 1 =
        B1 lam delta + (t - lam) * (delta - lam - t + 1) /\
      B1 lam delta <= (t + 1) * (delta - t + 1) + t + 1) /\
    (forall n delta lam t : Nat, lam <= delta -> n + 2 <= B1 lam delta ->
      delta - lam + 1 <= t -> n < B2 lam delta + t) /\
    (B1 2 10 = 30 /\ 28 + 2 <= B1 2 10 /\ B2 2 10 + 2 = 22 /\ 22 < 28) := by
  refine ⟨?_, ?_, ?_⟩
  · intro delta lam t h1 h2
    unfold B1
    let u := t - lam
    let v := delta - lam - t
    have ht : t = lam + u := by omega
    have hdt1 : delta - t + 1 = lam + v + 1 := by omega
    have hdl2 : delta - lam + 2 = lam + u + v + 2 := by omega
    have hv1 : delta - lam - t + 1 = v + 1 := by omega
    have hid : (t + 1) * (delta - t + 1) + t + 1 =
               (delta - lam + 2) * (lam + 1) + (t - lam) * (delta - lam - t + 1) := by
      have htl : t - lam = u := rfl
      rw [hdt1, hdl2, hv1, htl, ht]
      have hL : (lam + u + 1) * (lam + v + 1) =
                lam * lam + lam * v + lam + u * lam + u * v + u + lam + v + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have hR : (lam + u + v + 2) * (lam + 1) =
                lam * lam + lam + u * lam + u + v * lam + v + 2 * lam + 2 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
      have hUV : u * (v + 1) = u * v + u := by rw [Nat.mul_add, Nat.mul_one]
      have hvl : v * lam = lam * v := Nat.mul_comm v lam
      rw [hL, hR, hUV, hvl]; omega
    exact ⟨hid, by omega⟩
  · intro n delta lam t hle hn ht
    unfold B1 B2 at *
    have hsum : (delta - lam + 2) * (lam + 1) = lam * (delta - lam + 2) + (delta - lam + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (delta - lam + 2) lam]
    omega
  · decide

/-- `sol_05`: Full-domain unit-slack sharpness of `H(lam, a)` across all `a >= 1`. -/
theorem sol_05_H_full_domain_both_branches :
    forall lam a : Nat, 2 <= lam -> 1 <= a ->
      let n := lam + (lam + 1) * a
      let delta := lam + a - 1
      let c := lam * (a + 1)
      n + 2 = B1 lam delta + 1 /\
      c = B2 lam delta /\
      min (lam - 1) (delta - lam) < a := by
  intro lam a hlam ha
  unfold B1 B2
  have hd : lam + a - 1 - lam + 2 = a + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    have hmul : (a + 1) * (lam + 1) = (lam + 1) * a + lam + 1 := by
      rw [Nat.mul_comm (a + 1) (lam + 1), Nat.mul_add, Nat.mul_one]; omega
    omega
  · rw [hd]
  · have hmin : min (lam - 1) (lam + a - 1 - lam) <= a - 1 := by omega
    omega

/-- `sol_06`: All-lambda connectivity sharpness via `H(lam - 1, a)` for `a >= lam + 1`. -/
theorem sol_06_all_lambda_connectivity_sharpness :
    forall lam a : Nat, 2 <= lam -> lam + 1 <= a ->
      let n := (lam - 1) + lam * a
      let delta := lam + a - 2
      let c := (lam - 1) * (a + 1)
      n + 2 <= B1 lam delta /\
      c < B2 lam delta /\
      lam - 1 < a := by
  intro lam a hlam ha
  unfold B1 B2
  have hd : lam + a - 2 - lam + 2 = a := by omega
  refine ⟨?_, ?_, by omega⟩
  · rw [hd]
    have h1 : a * (lam + 1) = lam * a + a := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a lam]
    rw [h1]; omega
  · rw [hd]
    have hl : (lam - 1) + 1 = lam := by omega
    have h1 : (lam - 1) * (a + 1) + (a + 1) = lam * (a + 1) := by
      have h := Nat.add_mul (lam - 1) 1 (a + 1)
      rw [Nat.one_mul, hl] at h
      exact h.symm
    have h2 : lam * (a + 1) = lam * a + lam := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- `sol_07`: Exact unit-slack residual-circumference sharpness (`c_bar = lam - 2`). -/
theorem sol_07_unit_slack_residual_sharpness :
    forall lam s : Nat, 3 <= lam -> lam + 1 <= s ->
      let delta := s + lam - 3
      let c := s * (lam - 1)
      c + (s - lam) = B2 lam delta /\
      c < B2 lam delta /\
      (s = lam + 1 -> c + 1 = B2 lam delta) := by
  intro lam s hlam hs
  dsimp only
  unfold B2
  have hd : s + lam - 3 - lam + 2 = s - 1 := by omega
  have heq : s * (lam - 1) + (s - lam) = lam * (s - 1) := by
    let u := lam - 1
    let v := s - 1
    have hlam' : lam = u + 1 := by omega
    have hs' : s = v + 1 := by omega
    have hdiff : s - lam = v - u := by omega
    have hu : lam - 1 = u := rfl
    have hv : s - 1 = v := rfl
    rw [hu, hv, hdiff]
    have h1 : s * u = v * u + u := by rw [hs', Nat.add_mul, Nat.one_mul]
    have h2 : lam * v = u * v + v := by rw [hlam', Nat.add_mul, Nat.one_mul]
    rw [h1, h2, Nat.mul_comm v u]
    omega
  rw [hd]
  exact ⟨heq, by omega, fun h => by omega⟩

/-- `sol_08` (`MC-3` repaired): Arbitrary-`n` multi-lobe Li–Ning sharpness `M(r, m)`
(`m >= 2, r >= 1, k = 2m + 1 < n = 2rm + 2`), even-`k >= 6` sharpness `E_m` (`n = 2m + 1`),
and minimal even `k = 4` sharpness `E_2^*` (`n = 5`), with explicit `k < n` degree feasibility. -/
theorem sol_08_li_ning_arbitrary_n_and_even_k :
    (forall m r : Nat, 2 <= m -> 1 <= r ->
      let k := 2 * m + 1
      let n := 2 * r * m + 2
      let highCount := r * m
      let maxPathLen := 2 * m
      k < n /\
      2 * highCount = n - 2 /\
      2 * highCount < n - 1 /\
      maxPathLen + 1 = k) /\
    (forall m : Nat, 3 <= m ->
      let k := 2 * m
      let n := 2 * m + 1
      let highCount := m - 1
      let maxPathLen := 2 * m - 1
      k < n /\
      2 * highCount + 2 = n - 1 /\
      maxPathLen + 1 = k) /\
    (let k := 4; let n := 5; let highCount := 1; let maxPathLen := 3
     k < n /\ 2 * highCount + 2 = n - 1 /\ maxPathLen + 1 = k) := by
  refine ⟨?_, ?_, by decide⟩
  · intro m r hm hr
    have hrm : 2 <= r * m := by
      calc 2 <= m := hm
        _ = 1 * m := (Nat.one_mul m).symm
        _ <= r * m := Nat.mul_le_mul_right m hr
    have h1 : 2 * (r * m) = 2 * r * m := by rw [Nat.mul_assoc]
    have h2 : 2 * m <= 2 * r * m := by
      have hm1 : 1 * m <= r * m := Nat.mul_le_mul_right m hr
      rw [Nat.one_mul] at hm1
      omega
    refine ⟨by omega, by omega, by omega, by omega⟩
  · intro m hm
    exact ⟨by omega, by omega, by omega⟩

/-- `sol_09`: Bondy = Nikoghosyan identity and exact trapped finite box. -/
theorem sol_09_open_prob1_bondy_finite_box :
    (forall k delta : Nat, 1 <= k -> k <= delta ->
      (k + 1) * delta - k * (k - 1) = B1 k delta - 2) /\
    (forall k delta : Nat, 4 <= k -> k <= delta -> delta <= k + 2 ->
      B1 k delta - 2 <= 4 * delta - 6) /\
    (forall k delta n : Nat, 4 <= k -> k <= delta -> 4 * delta - 5 <= n -> n <= B1 k delta - 2 ->
      n <= 5 * k * k + 7 * k - 1 ->
      k + 3 <= delta /\ 4 * delta <= 5 * k * k + 7 * k + 4) /\
    (forall delta n : Nat, 4 <= delta -> 4 * delta - 5 <= n -> n <= B1 4 delta - 2 -> n <= 107 ->
      7 <= delta /\ delta <= 28) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k delta hk hle
    unfold B1
    let q := delta - k
    have hd : delta = k + q := by omega
    have hq : delta - k = q := rfl
    rw [hq]
    have h1 : (k + 1) * delta = k * k + k * q + k + q := by
      rw [hd]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    have h2 : k * (k - 1) + k = k * k := by
      have hk1 : k = (k - 1) + 1 := by omega
      have h := Nat.mul_add k (k - 1) 1
      rw [Nat.mul_one, ← hk1] at h
      exact h.symm
    have h3 : (q + 2) * (k + 1) = q * k + q + 2 * k + 2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
    have h4 : k * q = q * k := Nat.mul_comm k q
    rw [h1, h3, h4]
    omega
  · intro k delta hk hle hup
    unfold B1
    match hq : delta - k with
    | 0 =>
        have hd : delta = k := by omega
        rw [hd]; omega
    | 1 =>
        have hd : delta = k + 1 := by omega
        rw [hd]; omega
    | 2 =>
        have hd : delta = k + 2 := by omega
        rw [hd]; omega
    | _ + 3 => omega
  · intro k delta n hk hkd hlo hhi hcap
    refine ⟨?_, by omega⟩
    unfold B1 at hhi
    match hq : delta - k with
    | 0 =>
        have hd : delta = k := by omega
        rw [hq] at hhi; rw [hd] at hlo; omega
    | 1 =>
        have hd : delta = k + 1 := by omega
        rw [hq] at hhi; rw [hd] at hlo; omega
    | 2 =>
        have hd : delta = k + 2 := by omega
        rw [hq] at hhi; rw [hd] at hlo; omega
    | _ + 3 => omega
  · intro delta n h4 hlo hhi hcap
    unfold B1 at hhi
    exact ⟨by omega, by omega⟩

/-- `sol_10`: Dual Ma–Ning–Zhao discharge strip inside `n < 5k^2 + 7k`. -/
theorem sol_10_open_prob1_dual_discharge_strip :
    (forall k delta n : Nat, 4 <= k -> k < delta -> delta <= 2 * k - 2 ->
      n + 2 <= B1 k delta -> 5 * (mu1 k delta) * (mu1 k delta) + 7 * (mu1 k delta) <= n ->
      mu1 k delta < k /\ n + 2 <= B1 (mu1 k delta) delta /\ mu1 k delta - 1 < k - 1) /\
    (let k := 22; let delta := 25; let m := mu1 k delta
     m = 4 /\ 5 * m * m + 7 * m = 108 /\ B1 k delta - 2 = 113 /\ 113 < 5 * k * k + 7 * k) := by
  constructor
  · intro k delta n hk hlt hup hn _
    have hm_lt : mu1 k delta < k := by unfold mu1; omega
    have hsym : B1 (mu1 k delta) delta = B1 k delta :=
      sol_01_dual_involutions_separation.1 k delta (by omega) (by omega)
    refine ⟨hm_lt, ?_, by omega⟩
    rw [hsym]; exact hn
  · decide

/-- `sol_11`: `mu2`-duality discharge of the lower moderate-degree band. -/
theorem sol_11_open_prob2_mu2_duality_discharge :
    (forall k delta : Nat, 7 <= k -> k <= delta ->
      (delta <= k + 4 \/ 5 * delta <= 6 * k - 12) ->
      mu2 k delta < k /\
      mu2 k delta - 1 <= k - 1 /\
      B2 (mu2 k delta) delta = B2 k delta /\
      (mu2 k delta <= 6 \/ 6 * mu2 k delta <= delta)) /\
    (mu2 42 48 = 8 /\ 6 * mu2 42 48 = 48 /\ B2 8 48 = B2 42 48 /\ 48 < 6 * 42) := by
  constructor
  · intro k delta hk hkd hband
    have hm_lt : mu2 k delta < k := by
      unfold mu2
      rcases hband with h1 | h2 <;> omega
    have hsym : B2 (mu2 k delta) delta = B2 k delta :=
      (sol_01_dual_involutions_separation.2.1 k delta (by omega) hkd).2.2
    refine ⟨hm_lt, by unfold mu2; omega, hsym, ?_⟩
    rcases hband with h1 | h2
    · left; unfold mu2; omega
    · right; unfold mu2; omega
  · decide

/-- `sol_12`: Cyclic total-variation lower bound and bilinear span threshold. -/
theorem sol_12_open_prob2_cyclic_tv_obstruction :
    (forall (a b : Nat) (xs : List Nat),
      forall u v : Nat, Membership.mem (a :: b :: xs) u -> Membership.mem (a :: b :: xs) v ->
        2 * absDiff u v <= cyclicTV (a :: b :: xs)) /\
    (forall k q span : Nat, 2 * k + 2 * span >= k * (q + 2) <-> 2 * span >= k * q) := by
  constructor
  · intro a b xs u v hu hv
    rcases mem_pair_ordered (a :: b :: xs) u v hu hv with rfl | h1 | h2
    · simp [absDiff]
    · exact cyclicTV_ge_two_absDiff_ordered a b xs u v h1
    · rw [absDiff_symm]
      exact cyclicTV_ge_two_absDiff_ordered a b xs v u h2
  · intro k q span
    have hm : k * (q + 2) = k * q + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
    rw [hm]
    constructor <;> (intro h; omega)

/-- `sol_13` (`ERR-CD-07` repaired): Genuine degree-budget endpoint-degree forcing
(`delta <= degInt + commonOnC` & `degInt <= k - 3` derives `delta - k + 3 <= commonOnC`
non-tautologically) and common-neighbor discharge `B2 k delta <= cycLen`. -/
theorem sol_13_open_prob2_endpoint_forcing :
    forall k delta t degInt commonOnC cycLen : Nat,
      3 <= k -> k <= delta -> k - 1 <= t ->
      degInt <= k - 3 ->
      delta <= degInt + commonOnC ->
      commonOnC * (t + 1) <= cycLen ->
      (delta - k) + 3 <= commonOnC /\
      B2 k delta <= cycLen := by
  intro k delta t degInt commonOnC cycLen hk hkd ht hdeg hbud hcyc
  have hcomm : delta - k + 3 <= commonOnC := by omega
  refine ⟨hcomm, ?_⟩
  unfold B2
  have h1 : (delta - k + 2) * k <= commonOnC * (t + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm] at h1
  omega

/-- `sol_14`: Symmetric join rigidity and clique-chain separation. -/
theorem sol_14_open_prob3_join_rigidity_and_chains :
    (forall lam a d : Nat, 2 <= lam -> 1 <= a -> d <= a - 1 ->
      (lam * (a + 1) = B2 lam (lam + d) <-> d = a - 1)) /\
    (forall lam m r : Nat, 2 <= lam -> 2 <= m -> 2 <= r ->
      let cBar := m
      let pBar := r * m
      let delta := lam + m - 1
      let cycLen := lam * (r * m + 1)
      cBar < pBar /\ B2 lam delta < cycLen) := by
  constructor
  · intro lam a d hlam ha hd
    unfold B2
    have hsub : lam + d - lam + 2 = d + 2 := by omega
    rw [hsub]
    constructor
    · intro heq
      have hpos : 0 < lam := by omega
      have hcancel : a + 1 = d + 2 := Nat.eq_of_mul_eq_mul_left hpos heq
      omega
    · intro hdeq
      have : d + 2 = a + 1 := by omega
      rw [this]
  · intro lam m r hlam hm hr
    dsimp only
    unfold B2
    have hsub : lam + m - 1 - lam + 2 = m + 1 := by omega
    rw [hsub]
    have hrm : m < r * m := by
      have : 1 * m < r * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      simpa using this
    exact ⟨hrm, Nat.mul_lt_mul_of_pos_left (by omega) (by omega)⟩

/-- `sol_15`: Exact `R6` minimum order (`n >= 24`) and `G_27` minimal realization. -/
theorem sol_15_r6_min_order_and_g27 :
    (forall lam delta t : Nat, 3 <= lam -> 4 <= delta - lam ->
      lam <= (delta - lam) + 2 -> (delta - lam) + 2 <= t -> t <= 2 * (delta - lam) - 2 ->
      24 <= B2 lam delta + t) /\
    (let lam := 3; let delta := 7; let q := delta - lam; let t := 6
     let cycLen := 21; let n := 27
     q = 4 /\ q + 2 <= t /\ t <= 2 * q - 2 /\ B2 lam delta = 18 /\
     B2 lam delta <= cycLen /\ cycLen + t = n) := by
  constructor
  · intro lam delta t hlam hq hle htlo hthi
    unfold B2
    have h1 : 3 * 6 <= lam * (delta - lam + 2) := Nat.mul_le_mul hlam (by omega)
    omega
  · decide

/-- `sol_16`: Non-vacuity witness suite across core refinements. -/
theorem sol_16_non_vacuity_witnesses :
    B1 3 7 = 24 /\ B2 3 7 = 18 /\
    B2 3 4 = 9 /\ 4 * 2 + 1 = 9 /\
    2 * (3 * 2) = 14 - 2 /\ 2 * 2 + 1 = 5 := by
  unfold B1 B2
  decide

end CycleDominationCore
