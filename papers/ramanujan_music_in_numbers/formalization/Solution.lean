module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

/-!
# Morpheus Paper #16 Palomar Solution: Music in Numbers (Ramanujan Ed. 2)

Complete zero-`sorry`, zero-`Lean.ofReduceBool`, `-DwarningAsError=true` Mathlib4
`v4.36.0` proofs matching `Challenge.lean` theorem-for-theorem across all 16
statements in `MorpheusRamanujanChallenge`.
-/

@[expose] public section

namespace MorpheusRamanujanChallenge

/-- Exact integer Ramanujan sum `c_q(n)` via `Nat.gcd` and `Nat.totient`. -/
def mobiusInt (n : Nat) : Int :=
  if n == 0 then 0
  else if n == 1 then 1
  else
    let rec go (m p : Nat) (cnt : Nat) (fuel : Nat) : Int :=
      match fuel with
      | 0 => if cnt % 2 == 0 then 1 else -1
      | fuel' + 1 =>
        if p * p > m then
          let cnt' := if m > 1 then cnt + 1 else cnt
          if cnt' % 2 == 0 then 1 else -1
        else if m % p == 0 then
          let m' := m / p
          if m' % p == 0 then 0 else go m' (p + 1) (cnt + 1) fuel'
        else
          go m (p + 1) cnt fuel'
    go n 2 0 n

/-- Exact integer Ramanujan sum `c_q(n) = mu(q/g) * phi(q) / phi(q/g)`. -/
def ramanujanSum (q n : Nat) : Int :=
  let g := Nat.gcd q n
  let qg := q / g
  mobiusInt qg * Int.ofNat (Nat.totient q / Nat.totient qg)

/-- Pure tail-recursive Euler pentagonal partition table `p(0..n)` stored in reverse order. -/
def listGetD : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetD xs i

def partSum (rev : List Nat) (k : Nat) (j : Nat) (acc : Int) (fuel : Nat) : Nat :=
  match fuel with
  | 0 => Int.toNat acc
  | fuel' + 1 =>
    let g1 := j * (3 * j - 1) / 2
    if g1 > k then
      Int.toNat acc
    else
      let sign : Int := if j % 2 == 1 then 1 else -1
      let v1 : Int := Int.ofNat (listGetD rev (g1 - 1))
      let acc1 := acc + sign * v1
      let g2 := j * (3 * j + 1) / 2
      let acc2 :=
        if g2 > k then acc1
        else acc1 + sign * Int.ofNat (listGetD rev (g2 - 1))
      partSum rev k (j + 1) acc2 fuel'

def partLoop (rev : List Nat) (k : Nat) (rem : Nat) : List Nat :=
  match rem with
  | 0 => rev
  | rem' + 1 =>
    let pk := partSum rev k 1 0 k
    partLoop (pk :: rev) (k + 1) rem'

def partitionCount (n : Nat) : Nat :=
  listGetD (partLoop [1] 1 n) 0

/-- 1. Universal Euler four-square composition identity over `Int`. -/
theorem euler_four_square_identity (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 * a1 + a2 * a2 + a3 * a3 + a4 * a4) *
      (b1 * b1 + b2 * b2 + b3 * b3 + b4 * b4) =
    (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) *
      (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) +
    (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) *
      (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) +
    (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) *
      (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) +
    (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) *
      (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) := by
  ring

private theorem sq_ge_zero (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by ring
    omega

private theorem sq_ge_of_ge (x c : Int) (hc : 0 ≤ c) (h : c ≤ x) : c * c ≤ x * x := by
  calc c * c ≤ x * c := Int.mul_le_mul_of_nonneg_right h hc
  _ ≤ x * x := Int.mul_le_mul_of_nonneg_left h (by omega)

private theorem sq_ge_of_le_neg (x c : Int) (hc : 0 ≤ c) (h : x ≤ -c) : c * c ≤ x * x := by
  have hge : c ≤ -x := by omega
  have h1 : c * c ≤ (-x) * (-x) := sq_ge_of_ge (-x) c hc hge
  have heq : (-x) * (-x) = x * x := by ring
  omega

private theorem sq_bound (x c : Int) (hc : 0 ≤ c) (h : x * x < c * c) :
    -(c - 1) ≤ x ∧ x ≤ c - 1 := by
  constructor
  · by_cases hle : -(c - 1) ≤ x
    · exact hle
    · have : c * c ≤ x * x := sq_ge_of_le_neg x c hc (by omega)
      omega
  · by_cases hle : x ≤ c - 1
    · exact hle
    · have : c * c ≤ x * x := sq_ge_of_ge x c hc (by omega)
      omega

/-- 2. ERR-RAM-03: Dickson's `(1, 2, 5, 5)` universally omits `15` over `Int`. -/
theorem dickson_1_2_5_5_omits_15 (a b c d : Int) :
    a * a + 2 * (b * b) + 5 * (c * c) + 5 * (d * d) ≠ 15 := by
  intro h
  have ha0 : 0 ≤ a * a := sq_ge_zero a
  have hb0 : 0 ≤ b * b := sq_ge_zero b
  have hc0 : 0 ≤ c * c := sq_ge_zero c
  have hd0 : 0 ≤ d * d := sq_ge_zero d
  have ha : -3 ≤ a ∧ a ≤ 3 := sq_bound a 4 (by decide) (by omega)
  have hb : -2 ≤ b ∧ b ≤ 2 := sq_bound b 3 (by decide) (by omega)
  have hc : -1 ≤ c ∧ c ≤ 1 := sq_bound c 2 (by decide) (by omega)
  have hd : -1 ≤ d ∧ d ≤ 1 := sq_bound d 2 (by decide) (by omega)
  have hcas_c : c * c = 0 ∨ c * c = 1 := by
    have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcas_d : d * d = 0 ∨ d * d = 1 := by
    have : d = -1 ∨ d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcas_b : b * b = 0 ∨ b * b = 1 ∨ b * b = 4 := by
    have : b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hcas_a : a * a = 0 ∨ a * a = 1 ∨ a * a = 4 ∨ a * a = 9 := by
    have : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  omega

/-- 3. ERR-RAM-03 sharpness: `(1, 2, 5, 5)` represents every integer `1..14`. -/
theorem dickson_1_2_5_5_represents_1_to_14 :
    (1*1 + 2*0*0 + 5*0*0 + 5*0*0 = 1) ∧
    (0*0 + 2*1*1 + 5*0*0 + 5*0*0 = 2) ∧
    (1*1 + 2*1*1 + 5*0*0 + 5*0*0 = 3) ∧
    (2*2 + 2*0*0 + 5*0*0 + 5*0*0 = 4) ∧
    (0*0 + 2*0*0 + 5*1*1 + 5*0*0 = 5) ∧
    (2*2 + 2*1*1 + 5*0*0 + 5*0*0 = 6) ∧
    (0*0 + 2*1*1 + 5*1*1 + 5*0*0 = 7) ∧
    (0*0 + 2*2*2 + 5*0*0 + 5*0*0 = 8) ∧
    (3*3 + 2*0*0 + 5*0*0 + 5*0*0 = 9) ∧
    (0*0 + 2*0*0 + 5*1*1 + 5*1*1 = 10) ∧
    (3*3 + 2*1*1 + 5*0*0 + 5*0*0 = 11) ∧
    (2*2 + 2*2*2 + 5*0*0 + 5*0*0 = 12) ∧
    (0*0 + 2*2*2 + 5*1*1 + 5*0*0 = 13) ∧
    (3*3 + 2*0*0 + 5*1*1 + 5*0*0 = 14) := by
  decide

/-- 4. ERR-RAM-02: Bernoulli `B_20` numerator `174611 = 283 * 617` is composite with prime factors. -/
theorem bernoulli_b20_numerator_composite_and_primes :
    174611 = 283 * 617 ∧ Nat.Prime 283 ∧ Nat.Prime 617 ∧ ¬ Nat.Prime 174611 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro hp
  have hd : 283 ∣ 174611 := ⟨617, by norm_num⟩
  rcases hp.eq_one_or_self_of_dvd 283 hd with h | h <;> norm_num at h

/-- 5. ERR-FRONTIER-01: Frye (1988) Euler fourth-power counterexample. -/
theorem frye_euler_fourth_power_counterexample :
    (95800 : Nat)^4 + 217519^4 + 414560^4 = 422481^4 := by
  norm_num

/-- 6. ERR-FRONTIER-01: Lander–Parkin (1966) Euler fifth-power counterexample. -/
theorem lander_parkin_euler_fifth_power_counterexample :
    (27 : Nat)^5 + 84^5 + 110^5 + 133^5 = 144^5 := by
  norm_num

/-- 7. P00: Hardy–Ramanujan taxicab number `1729`. -/
theorem ramanujan_taxicab_1729 :
    (1 : Nat)^3 + 12^3 = 1729 ∧ 9^3 + 10^3 = 1729 := by
  norm_num

/-- 8. P15: Highly Composite Numbers `12` (`d=6`) and `60` (`d=12`) strictly dominate all smaller `m`. -/
theorem hcn_12_and_60_divisor_dominance :
    (∀ m : Nat, m < 12 → (Nat.divisors m).card < (Nat.divisors 12).card) ∧
    (∀ m : Nat, m < 60 → (Nat.divisors m).card < (Nat.divisors 60).card) := by
  constructor
  · decide
  · decide

/-- 9. P18: Ramanujan's `tau(n) ≡ sigma_11(n) (mod 691)` in `ZMod 691` for `n = 2, 3, 4, 5`. -/
theorem ramanujan_tau_zmod_691 :
    ((-24 : ZMod 691) = (2^11 + 1 : ZMod 691)) ∧
    ((252 : ZMod 691) = (3^11 + 1 : ZMod 691)) ∧
    ((-1472 : ZMod 691) = (4^11 + 2^11 + 1 : ZMod 691)) ∧
    ((4830 : ZMod 691) = (5^11 + 1 : ZMod 691)) := by
  decide

/-- 10. P18: Ramanujan `tau` multiplicativity on coprime products `6, 10, 15`. -/
theorem ramanujan_tau_multiplicativity_coprime_6_10_15 :
    ((-6048 : Int) = (-24) * 252) ∧
    ((-115920 : Int) = (-24) * 4830) ∧
    ((1217160 : Int) = 252 * 4830) := by
  norm_num

/-- 11. P18: Ramanujan–Mordell Hecke prime-square recursion `tau(p^2) = tau(p)^2 - p^11` for `p = 2, 3`. -/
theorem ramanujan_tau_hecke_prime_square_4_9 :
    ((-1472 : Int) = (-24) * (-24) - 2^11) ∧
    ((-113643 : Int) = 252 * 252 - 3^11) := by
  norm_num

/-- 12. P21: Ramanujan sums `c_q(0) = phi(q)` and zero-sum orthogonality over `Finset.range q`. -/
theorem ramanujan_sum_totient_and_orthogonality :
    ∀ q ∈ ([2, 3, 4, 5, 6, 7, 8, 12] : List Nat),
      ramanujanSum q 0 = Int.ofNat (Nat.totient q) ∧
      (∑ n ∈ Finset.range q, ramanujanSum q n) = 0 := by
  decide

set_option maxRecDepth 32768 in
/-- 13. P36: Exact MacMahon partition count `p(200) = 3972999029388`. -/
theorem ramanujan_partition_p200_macmahon :
    partitionCount 200 = 3972999029388 := by
  decide

/-- 14. P25: Ramanujan partition congruences modulo `5`, `7`, and `11`. -/
theorem ramanujan_partition_congruences_5_7_11 :
    (5 ∣ partitionCount 4) ∧ (5 ∣ partitionCount 9) ∧
    (7 ∣ partitionCount 5) ∧ (7 ∣ partitionCount 12) ∧
    (11 ∣ partitionCount 6) ∧ (11 ∣ partitionCount 17) := by
  decide

set_option maxRecDepth 32768 in
/-- 15. ERR-RAM-04: Chowla (1934) counterexample `p(243) ≡ 245 (mod 343)` (`49 ∣ p(243)`, `¬ 343 ∣ p(243)`). -/
theorem chowla_err_ram_04_p243_counterexample :
    (49 ∣ partitionCount 243) ∧
    ¬ (343 ∣ partitionCount 243) ∧
    partitionCount 243 % 343 = 245 := by
  decide

/-- 16. P18/LPS: `10^2 = -1` in `ZMod 101` and norm-5 Hurwitz quaternion matrix determinant `= 5`. -/
theorem lps_p101_imag_unit_and_norm5_determinant :
    ((10 : ZMod 101)^2 = -1) ∧
    ((1 + 2 * (10 : ZMod 101)) * (1 - 2 * (10 : ZMod 101)) = 5) ∧
    ((1 : ZMod 101) * 1 - (2 : ZMod 101) * (-2) = 5) ∧
    ((1 : ZMod 101) * 1 - (2 * (10 : ZMod 101)) * (2 * (10 : ZMod 101)) = 5) := by
  decide

end MorpheusRamanujanChallenge
