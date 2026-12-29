/-
Copyright (c) 2026 Ergentics LLC. All rights reserved.
Author: Ashton Wilson (Ergentics, LLC)
Released under Apache License 2.0 as described in the file LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CycleDominationCore.RefinementsDefs

/-!
# Paper #19 Hypotheses `H1`–`H10` (Theorems 19–28, `sol_31`–`sol_40`)

Constructive, choice-free (`0 Classical.choice`, `0 sorryAx`) Lean 4.36.0 proofs of all
ten Edition-3/Edition-4 hypotheses:
- `sol_31`–`sol_35`: `H1`–`H5` (Theorems 19–23: Bondy 3-tag floor, Jung interior detours,
  Master `g`-hyperbola, Smith Euclidean conservation, Kelmans `kappa`-monotonicity & `G_8^bridge`).
- `sol_36`–`sol_40`: `H6`–`H10` (Theorems 24–28: universal `v_2`-charging & `k = 4` Dirac-type
  Bondy annihilation + `k = 6` zero-gain ceiling, Shifted Jung hyperbola `(k - 5)q <= 8` &
  barriers, Shifted Master `g`-hyperbola & `lambda = 5` wall, unconditional Smith closure for
  all `t <= 3` via `{K_1, K_2, K_{1,m}, K_3}`, and exact iterated Kelmans recurrence
  `f_m(c) = ceil((c - 2)/2^m) + 2` + kernel-certified `Fin 12` `G_12^dbl`).
-/

@[expose] public section

namespace CycleDominationCore

/-- `sol_31` (`H1` / Theorem 19): Unconditional Bondy 3-tag crossing floor `n >= 4*delta - k + 6`. -/
theorem sol_31_h1_bondy_3tag_crossing_floor :
    (forall k delta rCap b t : Nat,
      4 <= k -> k <= delta -> rCap <= delta - k + 1 -> rCap + 2 <= b -> k <= t ->
      4 * delta - 2 * k + 6 <= 2 * (2 * (delta - k) + 4 - rCap) + b * (k - 1) /\
      4 * delta - k + 6 <= 2 * (2 * (delta - k) + 4 - rCap) + b * (k - 1) + t) /\
    (forall k delta rCap : Nat,
      4 <= k -> k <= delta -> delta - k + 2 <= rCap ->
      B1 k delta <= rCap * (k + 1)) /\
    (forall delta n : Nat,
      4 <= delta -> 4 * delta + 2 <= n -> n <= B1 4 delta - 2 -> n <= 107 ->
      14 <= delta /\ delta <= 26) /\
    (sumOneTo 10 + (10 + 6 + 2) = 73 /\
     B1 5 10 - 2 < 4 * 10 - 5 + 6 /\
     4 * 14 + 2 = 58 /\ 58 = B1 4 14 - 2) /\
    (forall k delta : Nat,
      4 <= k -> k <= 10 -> k <= delta ->
      4 * delta - 5 < 4 * delta - k + 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k delta rCap b t hk hkd hr hb ht
    have hmul : (rCap + 2) * (k - 1) <= b * (k - 1) := Nat.mul_le_mul_right (k - 1) hb
    have hexp : (rCap + 2) * (k - 1) = rCap * (k - 1) + 2 * (k - 1) := Nat.add_mul rCap 2 (k - 1)
    have hrk : 2 * rCap <= rCap * (k - 1) := by
      have : rCap * 2 <= rCap * (k - 1) := Nat.mul_le_mul_left rCap (by omega)
      rw [Nat.mul_comm rCap 2] at this
      exact this
    constructor <;> omega
  · intro k delta rCap hk hkd hr
    unfold B1
    exact Nat.mul_le_mul_right (k + 1) hr
  · intro delta n hd hlo hhi h107
    unfold B1 at hhi
    exact ⟨by omega, by omega⟩
  · decide
  · intro k delta hk hk10 hkd
    omega

/-- `sol_32` (`H2` / Theorem 20): Jung 3-case interior-attachment detours and barrier closures. -/
theorem sol_32_h2_jung_interior_attachment_detours :
    (forall t j : Nat, 3 <= t -> 2 <= j -> j + 1 <= t ->
      2 * (j + 1) = 2 + 2 * j /\
      4 <= 2 * j /\
      (j + 1) = 2 + (j - 1) /\
      1 <= j - 1 /\
      (j + 1) + (t - j + 2) = (t + 1) + 2) /\
    (forall k q m : Nat, 5 <= k -> 1 <= q ->
      (k - 4) * q <= 8 + 2 * m ->
      B2 k (k + q) <= 4 * q + 2 * k + 8 + 2 * m) /\
    (4 * 3 + 2 * 7 + 8 + 1 = B2 7 10 /\
     4 * 1 + 2 * 13 + 8 + 1 = B2 13 14 /\
     4 * 2 + 2 * 9 + 8 + 2 = B2 9 11 /\
     4 * 3 + 2 * 8 + 8 + 4 = B2 8 11) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t j ht hj hjt
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro k q m hk hq hcond
    unfold B2
    have hs : k + q - k + 2 = q + 2 := by omega
    rw [hs]
    have hexp : k * (q + 2) = (k - 4) * q + 4 * q + 2 * k := by
      have hk4 : k = (k - 4) + 4 := by omega
      conv => lhs; rw [hk4]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [hexp]
    omega
  · decide

/-- `sol_33` (`H3` / Theorem 21): Bounded-block cyclic residuals and Master `g`-Hyperbola. -/
theorem sol_33_h3_master_g_hyperbola_and_triangle_cacti :
    (forall lam g q rCap : Nat, 4 <= lam -> 2 <= g -> g <= lam - 2 -> rCap <= q ->
      2 * (2 * (lam + q - g + 1) - rCap) + (rCap + 2) * (lam - 2) =
        6 * lam + 4 * q - 4 * g + rCap * (lam - 4)) /\
    (forall lam g q rCap : Nat, 4 <= lam -> 2 <= g -> g <= lam - 2 -> rCap <= q ->
      (B2 lam (lam + q) < 6 * lam + 4 * q - 4 * g + rCap * (lam - 4) <->
        (lam - 4) * (q - rCap) < 4 * (lam - g))) /\
    (forall lam q rCap : Nat, 5 <= lam -> rCap <= q -> q - rCap <= 4 ->
      B2 lam (lam + q) + 4 <= 6 * lam + 4 * q - 12 + rCap * (lam - 4)) /\
    (forall lam : Nat, 6 <= lam -> 8 < 4 * (lam - 3)) /\
    (4 * (5 - 3) = 8 /\ B2 5 13 = 6 * 5 + 4 * 8 - 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam g q rCap hlam hg hgl hr
    have h1 : (rCap + 2) * (lam - 2) = rCap * (lam - 2) + 2 * (lam - 2) := Nat.add_mul rCap 2 (lam - 2)
    have h2 : rCap * (lam - 2) = rCap * (lam - 4) + 2 * rCap := by
      have hl2 : lam - 2 = (lam - 4) + 2 := by omega
      rw [hl2, Nat.mul_add, Nat.mul_comm rCap 2]
    rw [h1, h2]
    omega
  · intro lam g q rCap hlam hg hgl hr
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
  · intro lam hlam
    omega
  · decide

/-- `sol_34` (`H4` / Theorem 22): Exact Smith Euclidean floor-ceiling conservation identity
and sharpened unconditional threshold `delta >= k + t - 1 - t / k`. -/
theorem sol_34_h4_smith_euclidean_deficit_and_threshold :
    (forall k t delta : Nat, 2 <= k -> 1 <= t -> k <= delta -> delta <= k + t - 1 ->
      (B2 k delta + t) / (t + 1) + (k * (k + t - 1 - delta)) / (t + 1) = k) /\
    (forall k t delta : Nat, 2 <= k -> 1 <= t -> k <= delta ->
      ((k - 1) * (t + 1) < B2 k delta <-> k + t - 1 <= delta + t / k)) /\
    ((4 * (4 + 2 - 1 - 4)) / 3 = 1 /\
     (4 * (4 + 3 - 1 - 4)) / 4 = 2 /\
     (5 * (5 + 2 - 1 - 5)) / 3 = 1 /\
     (7 * (7 + 2 - 1 - 7)) / 3 = 2) /\
    (forall k t : Nat, 7 <= k -> 1 <= t -> t <= 599 ->
      k / 600 <= (2 * k + t) / (t + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k t delta hk ht hkd hdt
    unfold B2
    let d := t + 1
    have hd_pos : 0 < d := by omega
    let A := k * (k + t - 1 - delta)
    let qA := A / d
    let rA := A % d
    have hdivmod : d * qA + rA = A := Nat.div_add_mod A d
    have hr_lt : rA < d := Nat.mod_lt A hd_pos
    have hsum : k * (delta - k + 2) + A = k * d := by
      change k * (delta - k + 2) + k * (k + t - 1 - delta) = k * (t + 1)
      rw [← Nat.mul_add]
      have : (delta - k + 2) + (k + t - 1 - delta) = t + 1 := by omega
      rw [this]
    have hqA_le : qA <= k := by
      have h1 : d * qA <= d * k := by
        have hcomm : k * d = d * k := Nat.mul_comm k d
        omega
      exact le_of_mul_le_pos_left hd_pos h1
    rcases dec_split (P := rA = 0) with hr0 | hrpos
    · have hB2_eq : k * (delta - k + 2) = (k - qA) * d := by
        have hsub : (k - qA) * d + qA * d = k * d := by
          rw [← Nat.add_mul]
          have : (k - qA) + qA = k := by omega
          rw [this]
        have hcomm : d * qA = qA * d := Nat.mul_comm d qA
        omega
      have hquot : (k * (delta - k + 2) + t) / d = k - qA := by
        rw [hB2_eq, Nat.add_comm ((k - qA) * d) t, Nat.add_mul_div_right t (k - qA) hd_pos]
        have htdiv : t / d = 0 := Nat.div_eq_of_lt (by omega)
        omega
      exact by change (k * (delta - k + 2) + t) / d + qA = k; omega
    · have hqA_lt : qA < k := by
        have h1 : d * qA < d * k := by
          have hcomm : k * d = d * k := Nat.mul_comm k d
          omega
        exact lt_of_mul_lt_pos_left h1
      have hB2_eq : k * (delta - k + 2) + t = (d - rA) + (k - qA - 1) * d + t := by
        have hsub : (k - qA - 1) * d + (qA + 1) * d = k * d := by
          rw [← Nat.add_mul]
          have : (k - qA - 1) + (qA + 1) = k := by omega
          rw [this]
        have hq1 : (qA + 1) * d = qA * d + d := by
          rw [Nat.add_mul, Nat.one_mul]
        have hcomm : d * qA = qA * d := Nat.mul_comm d qA
        omega
      have hB2_eq2 : k * (delta - k + 2) + t = (t - rA) + (k - qA) * d := by
        have hstep : (k - qA) * d = (k - qA - 1) * d + d := by
          have : k - qA = (k - qA - 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hquot : (k * (delta - k + 2) + t) / d = k - qA := by
        rw [hB2_eq2, Nat.add_mul_div_right (t - rA) (k - qA) hd_pos]
        have hrem : (t - rA) / d = 0 := Nat.div_eq_of_lt (by omega)
        omega
      exact by change (k * (delta - k + 2) + t) / d + qA = k; omega
  · intro k t delta hk ht hkd
    unfold B2
    have hdivmod : k * (t / k) + t % k = t := Nat.div_add_mod t k
    have hmod_lt : t % k < k := Nat.mod_lt t (by omega)
    have hmul_sub : (k - 1) * (t + 1) + (t + 1) = k * (t + 1) := by
      have : k = (k - 1) + 1 := by omega
      conv => rhs; rw [this]
      rw [Nat.add_mul, Nat.one_mul]
    have hstep : k * (delta + t / k) = k * delta + k * (t / k) := Nat.mul_add k delta (t / k)
    have hkt1 : k * (k + t - 1) + k * (delta - k + 2) = k * (delta + t + 1) := by
      rw [← Nat.mul_add]
      have : (k + t - 1) + (delta - k + 2) = delta + t + 1 := by omega
      rw [this]
    have hdt1 : k * (delta + t + 1) = k * delta + k * (t + 1) := by
      rw [← Nat.mul_add]
      have : delta + (t + 1) = delta + t + 1 := by omega
      rw [this]
    constructor
    · intro hlt
      have h1 : k * (k + t - 1) <= k * delta + t := by omega
      have h2 : k * (k + t - 1) < k * (delta + t / k + 1) := by
        rw [Nat.mul_add, Nat.mul_one, hstep]
        omega
      have h3 : k + t - 1 < delta + t / k + 1 := lt_of_mul_lt_pos_left h2
      omega
    · intro hle
      have h1 : k * (k + t - 1) <= k * (delta + t / k) := Nat.mul_le_mul_left k hle
      omega
  · decide
  · intro k t hk ht ht599
    have h1 : 2 * k + t >= (k / 600) * (t + 1) := by
      have hdiv : 600 * (k / 600) <= k := Nat.mul_div_le k 600
      have hmul : (k / 600) * (t + 1) <= (k / 600) * 600 := Nat.mul_le_mul_left (k / 600) (by omega)
      have hcomm : (k / 600) * 600 = 600 * (k / 600) := Nat.mul_comm (k / 600) 600
      omega
    have h2 : ((k / 600) * (t + 1)) / (t + 1) <= (2 * k + t) / (t + 1) :=
      Nat.div_le_div_right h1
    rw [Nat.mul_div_cancel (k / 600) (by omega)] at h2
    exact h2

/-- `sol_35` (`H5` / Theorem 23): Universal Kelmans cut-transfer (`kappa`-monotonicity),
half-arc repaired floors, and kernel-certified 8-vertex refutation `G_8^bridge`. -/
theorem sol_35_h5_kelmans_kappa_monotone_and_bridge_refutation :
    (forall (V : Type) [DecidableEq V] (adj : V -> V -> Bool)
        (inS inX inY : V -> Bool) (u v : V),
      (forall a b, adj a b = adj b a) ->
      (forall a, adj a a = false) ->
      (forall a, inX a = true -> inY a = false) ->
      (forall a b, inX a = true -> inY b = true -> adj a b = false) ->
      Ne u v ->
      ((inS u = true -> inX v = true -> inY u = false ->
          forall y, inY y = true -> kelmansAdj adj u v u y = false) /\
       (inX u = true -> inY v = true ->
          forall w, inX w = true -> kelmansAdj adj u v u w = false))) /\
    (forall l1 l2 p1 p2 : Nat,
      1 <= p1 -> p1 < l1 -> 1 <= p2 -> p2 < l2 ->
      (l1 + l2 + 1) / 2 + 1 <= 1 + max p1 (l1 - p1) + max p2 (l2 - p2) /\
      (l1 + l2 + 1) / 2 + 2 <= 2 + max p1 (l1 - p1) + max p2 (l2 - p2)) /\
    (is2Connected8 g8bridgeAdj = true /\
     g8bridgeAdj e0 e1 = true /\
     g8bridgeAdj e0 e3 = true /\
     g8bridgeAdj e1 e3 = true /\
     hasCycleLen8 g8bridgeAdj 8 = true /\
     is2Connected8 (kelmansAdj g8bridgeAdj e0 e1) = true /\
     hasCycleLen8 (kelmansAdj g8bridgeAdj e0 e1) 5 = true /\
     hasCycleLen8 (kelmansAdj g8bridgeAdj e0 e1) 6 = false /\
     hasCycleLen8 (kelmansAdj g8bridgeAdj e0 e1) 7 = false /\
     hasCycleLen8 (kelmansAdj g8bridgeAdj e0 e1) 8 = false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ adj inS inX inY u v hsymm _ hdisj hnoXY huv
    constructor
    · intro _ hvX _ y hyY
      have hvy : adj v y = false := hnoXY v y hvX hyY
      have hy_ne_v : ¬ (y = v) := by
        intro heq; subst heq
        have hbad := hdisj y hvX
        rw [hyY] at hbad
        exact Bool.noConfusion hbad
      unfold kelmansAdj isPrivU
      cases huy : adj u y with
      | false => simp [hvy, huv, hy_ne_v]
      | true => simp [hvy, hy_ne_v]
    · intro huX hvY w hwX
      have hvw : adj v w = false := by rw [hsymm]; exact hnoXY w v hwX hvY
      have hw_ne_v : ¬ (w = v) := by
        intro heq; subst heq
        have hbad := hdisj w hwX
        rw [hvY] at hbad
        exact Bool.noConfusion hbad
      unfold kelmansAdj isPrivU
      cases huw : adj u w with
      | false => simp [hvw, huv, hw_ne_v]
      | true => simp [hvw, hw_ne_v]
  · intro l1 l2 p1 p2 hp1 hpl1 hp2 hpl2
    have hm1 : l1 <= 2 * max p1 (l1 - p1) := by
      have h1 : p1 <= max p1 (l1 - p1) := Nat.le_max_left p1 (l1 - p1)
      have h2 : l1 - p1 <= max p1 (l1 - p1) := Nat.le_max_right p1 (l1 - p1)
      omega
    have hm2 : l2 <= 2 * max p2 (l2 - p2) := by
      have h1 : p2 <= max p2 (l2 - p2) := Nat.le_max_left p2 (l2 - p2)
      have h2 : l2 - p2 <= max p2 (l2 - p2) := Nat.le_max_right p2 (l2 - p2)
      omega
    exact ⟨by omega, by omega⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Edition-4 Hypotheses H6-H10 / RQ15-RQ19 (Theorems 24-28, sol_36 .. sol_40)
-- ============================================================================

/-- `sol_36` (`H6` / Theorem 24): Universal pointwise `v_2`-charging arc surplus,
Bondy `5*delta - 2*k + 5` floor, complete `k = 4` Dirac-type Bondy closure (`73 -> 0`),
and explicit `k = 6` zero-gain ceiling (`5*delta - 7 < 6*delta - 18` for all `delta >= 12`). -/
theorem sol_36_h6_bondy_v2_charging_and_k4_annihilation :
    -- (1) Universal pointwise arc-charging surplus across crossing, A1-A1, and A2-A2 arcs
    (forall m eL t : Nat, eL <= 1 -> 3 <= t ->
      (m = 0 -> eL <= 1) /\
      (1 <= m -> m + eL - 1 + m <= 2 * m) /\
      (1 <= m -> m + eL + m <= 2 * m + 2) /\
      (m = 0 -> eL = 1 -> eL + (t - 3) = t - 2) /\
      (1 <= m -> m + eL + m + (t - 3) <= 2 * m + 2 * t - 4)) /\
    -- (2) Universal lower bound n >= 5*delta - 2*k + 5 from H1 + v_2 charging
    (forall k delta rCap b t : Nat,
      4 <= k -> k <= delta -> rCap <= delta - k + 1 -> rCap + 2 <= b -> k <= t ->
      5 * delta - 2 * k + 5 <=
        2 * (2 * (delta - k) + 4 - rCap) + b * (k - 1) + (k - 1) + (delta - k + 1 - rCap)) /\
    -- (3) Complete k = 4 Dirac-type Bondy closure: 5*delta - 3 > B1 4 delta - 2 for ALL delta >= 4
    (forall delta : Nat, 4 <= delta -> B1 4 delta - 2 + 9 = 5 * delta - 2 * 4 + 5) /\
    -- (4) Explicit k = 6 zero-gain ceiling: Jung 6*delta - 18 strictly dominates 5*delta - 7 for delta >= 12
    (forall delta : Nat, 12 <= delta -> 5 * delta - 2 * 6 + 5 < B2 6 delta + 6) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m eL t he ht
    refine ⟨fun _ => he, fun _ => by omega, fun _ => by omega,
            fun _ he1 => by omega, fun _ => by omega⟩
  · intro k delta rCap b t hk hkd hr hb ht
    have hmul : (rCap + 2) * (k - 1) <= b * (k - 1) := Nat.mul_le_mul_right (k - 1) hb
    have hexp : (rCap + 2) * (k - 1) = rCap * (k - 1) + 2 * (k - 1) := Nat.add_mul rCap 2 (k - 1)
    have hr3 : 3 * rCap <= rCap * (k - 1) := by
      have : rCap * 3 <= rCap * (k - 1) := Nat.mul_le_mul_left rCap (by omega)
      rw [Nat.mul_comm rCap 3] at this
      exact this
    omega
  · intro delta hd
    unfold B1
    omega
  · intro delta hd
    unfold B2
    omega

/-- `sol_37` (`H7` / Theorem 25): Shifted Jung hyperbola `(k - 5)*q <= 8`,
unconditional closure of `(7,3)`, `(7,4)`, `(9,2)`, `(13,1)`, and sharp minimal
barriers `(8,3)`, `(7,5)`, `(14,1)`. -/
theorem sol_37_h7_jung_shifted_hyperbola_and_barriers :
    (forall k q : Nat, 5 <= k ->
      (B2 k (k + q) <= 4 * q + 2 * k + 8 + q <-> (k - 5) * q <= 8)) /\
    (B2 7 10 <= 4 * 3 + 2 * 7 + 8 + 3 /\
     B2 7 11 <= 4 * 4 + 2 * 7 + 8 + 4 /\
     B2 9 11 <= 4 * 2 + 2 * 9 + 8 + 2 /\
     B2 13 14 <= 4 * 1 + 2 * 13 + 8 + 1) /\
    (4 * 3 + 2 * 8 + 8 + 3 = 39 /\ B2 8 11 = 40 /\
     4 * 5 + 2 * 7 + 8 + 5 = 47 /\ B2 7 12 = 49 /\
     4 * 1 + 2 * 14 + 8 + 1 = 41 /\ B2 14 15 = 42) := by
  refine ⟨?_, by decide, by decide⟩
  intro k q hk
  unfold B2
  have hs : k + q - k + 2 = q + 2 := by omega
  rw [hs]
  have hexp : k * (q + 2) = (k - 5) * q + 5 * q + 2 * k := by
    have hk5 : k = (k - 5) + 5 := by omega
    conv => lhs; rw [hk5]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [hexp]
  constructor <;> (intro h; omega)

/-- `sol_38` (`H8` / Theorem 26): Shifted Master `g`-Hyperbola
`5*(lam - g) - 2 - (lam - 5)*(q - r)`, universal `lam = 5, g = 3` `+8` surplus
refuting linear triangle-cactus equality at `(5, 8)`, and `g = 2` tree closures. -/
theorem sol_38_h8_shifted_master_g_hyperbola_and_lam5_wall :
    (forall lam g q rCap : Nat, 5 <= lam -> 2 <= g -> g <= lam - 2 -> rCap <= q ->
      (6 * lam + 4 * q - 4 * g + rCap * (lam - 4)) + (lam + q - rCap - g - 2) =
        7 * lam + 5 * q - 5 * g - 2 + rCap * (lam - 5)) /\
    (forall lam g q rCap : Nat, 5 <= lam -> 2 <= g -> g <= lam - 2 -> rCap <= q ->
      (B2 lam (lam + q) < 7 * lam + 5 * q - 5 * g - 2 + rCap * (lam - 5) <->
        (lam - 5) * (q - rCap) + 2 < 5 * (lam - g))) /\
    (forall q rCap : Nat, rCap <= q ->
      B2 5 (5 + q) + 8 = 7 * 5 + 5 * q - 5 * 3 - 2 + rCap * (5 - 5)) /\
    (forall q rCap : Nat, rCap <= q ->
      B2 5 (5 + q) + 13 = 7 * 5 + 5 * q - 5 * 2 - 2 + rCap * (5 - 5)) /\
    (forall lam q rCap : Nat, 5 <= lam -> rCap <= q -> q - rCap <= 5 ->
      B2 lam (lam + q) + 3 <= 7 * lam + 5 * q - 5 * 4 - 2 + rCap * (lam - 5)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam g q rCap hlam hg hgl hr
    have hr1 : rCap * (lam - 4) = rCap * (lam - 5) + rCap := by
      have hl : lam - 4 = (lam - 5) + 1 := by omega
      rw [hl, Nat.mul_add, Nat.mul_one]
    rw [hr1]
    omega
  · intro lam g q rCap hlam hg hgl hr
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hexp : lam * (q + 2) = (lam - 5) * q + 5 * q + 2 * lam := by
      have hl5 : lam = (lam - 5) + 5 := by omega
      conv => lhs; rw [hl5]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsub : (lam - 5) * (q - rCap) + rCap * (lam - 5) = (lam - 5) * q := by
      rw [Nat.mul_comm rCap (lam - 5), ← Nat.mul_add]
      have : (q - rCap) + rCap = q := by omega
      rw [this]
    rw [hexp]
    constructor <;> (intro h; omega)
  · intro q rCap _
    unfold B2
    have hs : 5 + q - 5 + 2 = q + 2 := by omega
    rw [hs]; omega
  · intro q rCap _
    unfold B2
    have hs : 5 + q - 5 + 2 = q + 2 := by omega
    rw [hs]; omega
  · intro lam q rCap hlam hr hqr5
    unfold B2
    have hs : lam + q - lam + 2 = q + 2 := by omega
    rw [hs]
    have hexp : lam * (q + 2) = (lam - 5) * q + 5 * q + 2 * lam := by
      have hl5 : lam = (lam - 5) + 5 := by omega
      conv => lhs; rw [hl5]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have hsub : (lam - 5) * (q - rCap) + rCap * (lam - 5) = (lam - 5) * q := by
      rw [Nat.mul_comm rCap (lam - 5), ← Nat.mul_add]
      have : (q - rCap) + rCap = q := by omega
      rw [this]
    have hbd : (lam - 5) * (q - rCap) <= (lam - 5) * 5 := Nat.mul_le_mul_left (lam - 5) hqr5
    rw [hexp]
    omega

/-- `sol_39` (`H9` / Theorem 27): Unconditional Smith closure for ALL `t <= 3` and ALL `k >= 2`
via exhaustive `P_4`-free classification `{K_1, K_2, K_{1,m}, K_3}` (`3k`, `4k - 2`, `4k`),
plus minimal open `t = 4, k = 9` linkage frontier witness. -/
theorem sol_39_h9_unconditional_smith_t_le_3_and_frontier :
    -- (1) K_1 (t = 1): c >= 2k => s >= k
    (forall k c s : Nat, 2 <= k -> 2 * k <= c -> c <= 2 * s -> k <= s) /\
    -- (2) K_2 (t = 2): exact sharp minimum c >= 3k across all 3 cases => s >= k
    (forall k a1 a2 r s : Nat, 2 <= k ->
      k - 1 <= a1 + r -> k - 1 <= a2 + r -> k <= a1 + a2 + r ->
      let b := match a1, a2 with
               | 0, 0 => r
               | 0, _ + 1 => r + 1
               | _ + 1, 0 => r + 1
               | _ + 1, _ + 1 => r + 2
      let c := 2 * (a1 + a2 + r) + b
      3 * k <= c /\ (c <= 3 * s -> k <= s)) /\
    -- (3) K_{1,m} star (t = 3): exact sharp minimum c >= 4k - 2 > 4(k - 1) => s >= k
    (forall k a1 a2 r s : Nat, 2 <= k ->
      k - 1 <= a1 + r -> k - 1 <= a2 + r ->
      let u := a1 + a2 + r
      let c := match a1, a2 with
               | 0, 0 => if r < k then 4 * r + 2 else 4 * r
               | 0, _ + 1 => 2 * u + 2 * (r + 1)
               | _ + 1, 0 => 2 * u + 2 * (r + 1)
               | _ + 1, _ + 1 => 2 * u + 2 * (r + 2)
      4 * k - 2 <= c /\ (c <= 4 * s -> k <= s)) /\
    -- (4) K_3 (t = 3): exact sharp minimum c >= 4k across all 4 singleton counts => s >= k
    (forall k r1 r2 r3 m s : Nat, 2 <= k ->
      k <= r1 + r2 + r3 + m ->
      k <= r1 + m + 2 -> k <= r2 + m + 2 -> k <= r3 + m + 2 ->
      k <= r1 + r2 + m + 1 -> k <= r1 + r3 + m + 1 -> k <= r2 + r3 + m + 1 ->
      let sg := (match r1 with | 0 => 0 | _ + 1 => 1) +
                (match r2 with | 0 => 0 | _ + 1 => 1) +
                (match r3 with | 0 => 0 | _ + 1 => 1)
      let c := 2 * (r1 + r2 + r3 + m) + 2 * (m + sg)
      4 * k <= c /\ (c <= 4 * s -> k <= s)) /\
    -- (5) Minimal open frontier at t = 4, k = 9: ceil(2*9 / 5) = 4 < 9 (Delta_link = 5)
    ((2 * 9 + 4) / 5 = 4 /\ 4 < 9 /\ 4 * 9 - 2 > 4 * 8) := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intro k c s hk hc hs; omega
  · intro k a1 a2 r s hk ha1 ha2 hu
    cases a1 <;> cases a2 <;> dsimp only <;> exact ⟨by omega, fun _ => by omega⟩
  · intro k a1 a2 r s hk ha1 ha2
    cases a1 <;> cases a2 <;> dsimp only
    · rcases dec_split (P := r < k) with hrk | hrk
      · rw [ite_eq_left hrk]; exact ⟨by omega, fun _ => by omega⟩
      · rw [ite_eq_right hrk]; exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
    · exact ⟨by omega, fun _ => by omega⟩
  · intro k r1 r2 r3 m s hk hu h1 h2 h3 h12 h13 h23
    cases r1 <;> cases r2 <;> cases r3 <;> dsimp only <;> exact ⟨by omega, fun _ => by omega⟩

private theorem ceil_div_halve_step (k p : Nat) (hk : 1 <= k) (hp : 1 <= p) :
    ((k + p - 1) / p + 1) / 2 = (k + 2 * p - 1) / (2 * p) := by
  have hp2 : 0 < 2 * p := by omega
  let a := (k - 1) / (2 * p)
  let r := (k - 1) % (2 * p)
  have hdm : 2 * p * a + r = k - 1 := Nat.div_add_mod (k - 1) (2 * p)
  have hrlt : r < 2 * p := Nat.mod_lt (k - 1) hp2
  have hRHS_eq : k + 2 * p - 1 = r + (a + 1) * (2 * p) := by
    have : (a + 1) * (2 * p) = 2 * p * a + 2 * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a (2 * p)]
    omega
  have hRHS : (k + 2 * p - 1) / (2 * p) = a + 1 := by
    rw [hRHS_eq, Nat.add_mul_div_right r (a + 1) hp2]
    have : r / (2 * p) = 0 := Nat.div_eq_of_lt hrlt
    omega
  rw [hRHS]
  rcases dec_split (P := r < p) with hrl | hrg
  · have hLHS_eq : k + p - 1 = r + (2 * a + 1) * p := by
      have : (2 * a + 1) * p = 2 * p * a + p := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 a p, Nat.mul_comm a p, ← Nat.mul_assoc]
      omega
    have hQ : (k + p - 1) / p = 2 * a + 1 := by
      rw [hLHS_eq, Nat.add_mul_div_right r (2 * a + 1) (by omega)]
      have : r / p = 0 := Nat.div_eq_of_lt hrl
      omega
    rw [hQ]; omega
  · have hLHS_eq : k + p - 1 = (r - p) + (2 * a + 2) * p := by
      have : (2 * a + 2) * p = 2 * p * a + 2 * p := by
        rw [Nat.add_mul, Nat.mul_assoc 2 a p, Nat.mul_comm a p, ← Nat.mul_assoc]
      omega
    have hQ : (k + p - 1) / p = 2 * a + 2 := by
      rw [hLHS_eq, Nat.add_mul_div_right (r - p) (2 * a + 2) (by omega)]
      have : (r - p) / p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [hQ]; omega

private theorem kelmansIterRec_eq_floor :
    forall (c m : Nat), 3 <= c -> kelmansIterRec c m = kelmansIterFloor c m
  | c, 0, hc => by
    unfold kelmansIterRec kelmansIterFloor
    simp; omega
  | c, m + 1, hc => by
    have ih := kelmansIterRec_eq_floor c m hc
    have hstep : kelmansIterRec c (m + 1) = (kelmansIterRec c m + 1) / 2 + 1 := rfl
    rw [hstep, ih]
    unfold kelmansIterFloor
    have hp : 1 <= 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hdiv := ceil_div_halve_step (c - 2) (2 ^ m) (by omega) hp
    have hshift : (((c - 2) + (2 ^ m - 1)) / 2 ^ m + 2 + 1) / 2 + 1 =
                  (((c - 2) + 2 ^ m - 1) / 2 ^ m + 1) / 2 + 2 := by
      have h1 : (c - 2) + (2 ^ m - 1) = (c - 2) + 2 ^ m - 1 := by omega
      rw [h1]; omega
    have h2 : (c - 2) + (2 * 2 ^ m - 1) = (c - 2) + 2 * 2 ^ m - 1 := by omega
    rw [hshift, hdiv, h2]

/-- `sol_40` (`H10` / Theorem 28): Exact iterated Kelmans circumference floor
`f_m(c) = ceil((c - 2)/2^m) + 2` (saturation at `c - 2 <= 2^m => 3`) and kernel-certified
`Fin 12` 2-step safe refutation `G_12^dbl` (`kappa: 2 -> 2 -> 2`, `tau: 114 -> 126 -> 138`,
`c: 12 -> 6 < 7` via 6-component `{6, 9}` separator isolation). -/
theorem sol_40_h10_iterated_kelmans_decay_and_g12dbl :
    (forall c m : Nat, 3 <= c -> kelmansIterRec c m = kelmansIterFloor c m) /\
    (forall c m : Nat, 3 <= c -> c - 2 <= 2 ^ m -> kelmansIterFloor c m = 3) /\
    (is2Connected12 g12DblAdj = true /\
     quadPot12 g12DblAdj = 114 /\
     IsWalk g12DblAdj [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d0] /\
     is2Connected12 g12DblStep1 = true /\
     quadPot12 g12DblStep1 = 126 /\
     is2Connected12 g12DblStep2 = true /\
     quadPot12 g12DblStep2 = 138 /\
     IsWalk g12DblStep2 [d6, d1, d2, d9, d4, d5, d6] /\
     g12SepIsolated = true /\
     g12CompSize 0 = 1 /\ g12CompSize 1 = 1 /\
     g12CompSize 2 = 2 /\ g12CompSize 3 = 2 /\
     g12CompSize 4 = 2 /\ g12CompSize 5 = 2 /\
     2 + 2 + 2 < (12 + 1) / 2 + 1) := by
  refine ⟨kelmansIterRec_eq_floor, ?_, ?_⟩
  · intro c m hc hle
    unfold kelmansIterFloor
    let p := 2 ^ m
    have hp : 1 <= p := Nat.one_le_pow m 2 (by omega)
    let X := c - 2 + (p - 1)
    have hdm : p * (X / p) + X % p = X := Nat.div_add_mod X p
    have hlo : p * 1 <= X := by omega
    have hhi : X < p * 2 := by omega
    have h1 : 1 <= X / p := by
      have hdiv := Nat.div_le_div_right (c := p) hlo
      rw [Nat.mul_comm p 1, Nat.mul_div_cancel 1 (by omega)] at hdiv
      exact hdiv
    have h2 : X / p < 2 := lt_of_mul_lt_pos_left (k := p) (by omega)
    change X / p + 2 = 3
    omega
  · refine ⟨rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩,
      rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

end CycleDominationCore
