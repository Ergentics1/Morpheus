module

/-!
# Music in Numbers: Self-Contained Multi-Plane Verification and Formalization of
Ramanujan's Core Identities and Five Quarantined Errata

Zero-Mathlib, zero-`sorryAx`, zero-`Lean.ofReduceBool` Lean 4.36.0 formalization
covering universal algebraic identities, Dickson's `(1, 2, 5, 5)` non-universality
(`ERR-RAM-03`), Bernoulli `B_20` numerator factorization and primality (`ERR-RAM-02`),
Euler sum-of-powers refutations (`ERR-RAM-05`), MacMahon's `p(200)` and Chowla's
`p(243)` partition counterexample (`ERR-RAM-04`), and Ramanujan's `tau(n) ≡ sigma_11(n) (mod 691)`.
-/

public section

namespace MorpheusRamanujanMusicInNumbers

/-! ## 1. Universal Euler Four-Square Identity (over all `Int`) -/

/-- Universal Euler four-square composition identity over `Int`. -/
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
  grind

/-! ## 2. ERR-RAM-03: Dickson's `(1, 2, 5, 5)` Universal Non-Representability of `15` -/

private theorem sq_ge_zero (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

private theorem sq_ge_of_ge (x c : Int) (hc : 0 ≤ c) (h : c ≤ x) : c * c ≤ x * x := by
  calc c * c ≤ x * c := Int.mul_le_mul_of_nonneg_right h hc
  _ ≤ x * x := Int.mul_le_mul_of_nonneg_left h (by omega)

private theorem sq_ge_of_le_neg (x c : Int) (hc : 0 ≤ c) (h : x ≤ -c) : c * c ≤ x * x := by
  have hge : c ≤ -x := by omega
  have h1 : c * c ≤ (-x) * (-x) := sq_ge_of_ge (-x) c hc hge
  have heq : (-x) * (-x) = x * x := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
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

/-- Universal non-representability of `15` by `a^2 + 2b^2 + 5c^2 + 5d^2` over all `Int`. -/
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

/-- Constructive witnesses that `a^2 + 2b^2 + 5c^2 + 5d^2` represents every integer `1..14`. -/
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

/-! ## 3. ERR-RAM-02: Bernoulli `B_20` Numerator `174611 = 283 * 617` & Primality -/

def isPrime (n : Nat) : Prop :=
  n ≥ 2 ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

private def noDivisorIn (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => if n % (k + 1) == 0 then false else noDivisorIn n k

private theorem noDivisorIn_sound (n k d : Nat)
    (h : noDivisorIn n k = true) (hd1 : 2 ≤ d) (hdk : d ≤ k) : ¬(d ∣ n) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      unfold noDivisorIn at h
      by_cases hmod : n % (m' + 2) == 0
      · simp [hmod] at h
      · simp [hmod] at h
        by_cases heq : d = m' + 2
        · subst heq
          intro hdiv
          have hm0 : n % (m' + 2) = 0 := Nat.mod_eq_zero_of_dvd hdiv
          have : (n % (m' + 2) == 0) = true := beq_iff_eq.mpr hm0
          exact hmod this
        · exact ih h (by omega)

private theorem isPrime_of_sqrt_bound (n b : Nat) (hn : n ≥ 2) (hb : n < (b + 1) * (b + 1))
    (h : noDivisorIn n b = true) : isPrime n := by
  refine ⟨hn, ?_⟩
  intro d hdiv
  rcases hdiv with ⟨q, hq⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hq; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
        have hq1 : q ≠ 1 := by intro h1; subst h1; simp at hq; exact hdn hq.symm
        by_cases hdb : d ≤ b
        · exact False.elim (noDivisorIn_sound n b d h (by omega) hdb ⟨q, hq⟩)
        · have hqb : q ≤ b := by
            by_cases hqgt : q ≤ b
            · exact hqgt
            · have h1 : b + 1 ≤ d := by omega
              have h2 : b + 1 ≤ q := by omega
              have h3 : (b + 1) * (b + 1) ≤ d * q := Nat.mul_le_mul h1 h2
              omega
          have hqdiv : q ∣ n := ⟨d, by rw [Nat.mul_comm]; exact hq⟩
          exact False.elim (noDivisorIn_sound n b q h (by omega) hqb hqdiv)

theorem bernoulli_B20_numerator_factorization : 174611 = 283 * 617 := by
  decide

theorem bernoulli_B20_not_prime : ¬ isPrime 174611 := by
  intro ⟨_, hall⟩
  have hdiv : 283 ∣ 174611 := ⟨617, by decide⟩
  rcases hall 283 hdiv with h1 | h2 <;> omega

theorem prime_283 : isPrime 283 :=
  isPrime_of_sqrt_bound 283 16 (by decide) (by decide) (by decide)

theorem prime_617 : isPrime 617 :=
  isPrime_of_sqrt_bound 617 24 (by decide) (by decide) (by decide)

/-! ## 4. ERR-RAM-05 & Taxicab 1729: Euler Sum-of-Powers Refutations -/

theorem frye_euler_4th_refutation :
    95800 ^ 4 + 217519 ^ 4 + 414560 ^ 4 = 422481 ^ 4 := by
  decide

theorem lps_euler_5th_refutation :
    27 ^ 5 + 84 ^ 5 + 110 ^ 5 + 133 ^ 5 = 144 ^ 5 := by
  decide

theorem taxicab_1729 :
    1 ^ 3 + 12 ^ 3 = 1729 ∧ 9 ^ 3 + 10 ^ 3 = 1729 ∧ 1729 = 7 * 13 * 19 := by
  decide

/-! ## 5. ERR-RAM-04 & P25-P30: Pure Kernel-Reducible Pentagonal Partition Function -/

def getRev (rev : List Nat) (len idx : Nat) : Nat :=
  (rev.drop (len - 1 - idx)).headD 0

private def pentSum (rev : List Nat) (n : Nat) : Nat → Int → Nat
  | 0, acc => acc.toNat
  | k + 1, acc =>
    let j := k + 1
    let g1 := j * (3 * j - 1) / 2
    let g2 := j * (3 * j + 1) / 2
    let sign : Int := if j % 2 == 1 then 1 else -1
    let t1 : Int := if g1 ≤ n then sign * (getRev rev n (n - g1) : Int) else 0
    let t2 : Int := if g2 ≤ n then sign * (getRev rev n (n - g2) : Int) else 0
    pentSum rev n k (acc + t1 + t2)

private def partLoop : Nat → Nat → List Nat → List Nat
  | 0, _, rev => rev
  | rem + 1, cur, rev =>
    let val := pentSum rev cur 13 0
    partLoop rem (cur + 1) (val :: rev)

def partRevList (n : Nat) : List Nat :=
  partLoop n 1 [1]

/-- Exact partition function `part n` via Euler's pentagonal number theorem (pure kernel reduction). -/
def part (n : Nat) : Nat := (partRevList n).headD 0

set_option maxRecDepth 8192 in
theorem macmahon_p200_exact : part 200 = 3972999029388 := by
  decide

set_option maxRecDepth 8192 in
theorem chowla_p243_erratum :
    part 243 = 133978259344888 ∧ part 243 % 343 = 245 ∧ part 243 % 49 = 0 := by
  decide

set_option maxRecDepth 8192 in
/-- Ramanujan's three partition congruences verified on initial arithmetic progressions. -/
theorem ramanujan_partition_congruences_initial :
    (let rev := partRevList 250
     let get := fun idx => getRev rev 251 idx
     (List.range 45).all (fun k => get (5 * k + 4) % 5 == 0) &&
     (List.range 35).all (fun k => get (7 * k + 5) % 7 == 0) &&
     (List.range 22).all (fun k => get (11 * k + 6) % 11 == 0)) = true := by
  decide

/-! ## 6. P16: Pure Kernel-Reducible Ramanujan `tau(n) ≡ sigma_11(n) (mod 691)` -/

def coeffAt (p : List Int) (i : Nat) : Int :=
  (p.drop i).headD 0

private def polyMulTrunc (N : Nat) (a b : List Int) : List Int :=
  (List.range N).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => acc + coeffAt a i * coeffAt b (k - i)) 0

private def etaStep (N m : Nat) (f : List Int) : List Int :=
  (List.range N).map fun k =>
    if k < m then coeffAt f k else coeffAt f k - coeffAt f (k - m)

private def etaProd (N : Nat) : List Int :=
  (List.range (N - 1)).foldl (fun f i => etaStep N (i + 1) f)
    (1 :: List.replicate (N - 1) 0)

/-- First `N` coefficients `[tau(1), ..., tau(N)]` of `Delta(q) = q * prod (1 - q^m)^24`. -/
def tauList (N : Nat) : List Int :=
  let f := etaProd N
  let f2 := polyMulTrunc N f f
  let f4 := polyMulTrunc N f2 f2
  let f8 := polyMulTrunc N f4 f4
  let f16 := polyMulTrunc N f8 f8
  polyMulTrunc N f16 f8

private def powMod691 (base : Int) : Nat → Int
  | 0 => 1
  | e + 1 => (base * powMod691 base e) % 691

def sigma11Mod691 (n : Nat) : Int :=
  (List.range n).foldl (fun acc i =>
    let d := i + 1
    if n % d == 0 then (acc + powMod691 (d % 691) 11) % 691 else acc) 0

set_option maxRecDepth 4096 in
theorem ramanujan_tau_first_five :
    let t := tauList 12
    coeffAt t 0 = 1 ∧ coeffAt t 1 = -24 ∧ coeffAt t 2 = 252 ∧
      coeffAt t 3 = -1472 ∧ coeffAt t 4 = 4830 := by
  decide

set_option maxRecDepth 4096 in
theorem ramanujan_tau_mod_691_range12 :
    (let t := tauList 12
     (List.range 12).all (fun i =>
       let n := i + 1
       ((coeffAt t i - sigma11Mod691 n) % 691 + 691) % 691 == 0)) = true := by
  decide

#print axioms euler_four_square_identity
#print axioms dickson_1_2_5_5_omits_15
#print axioms dickson_1_2_5_5_represents_1_to_14
#print axioms bernoulli_B20_numerator_factorization
#print axioms bernoulli_B20_not_prime
#print axioms prime_283
#print axioms prime_617
#print axioms frye_euler_4th_refutation
#print axioms lps_euler_5th_refutation
#print axioms taxicab_1729
#print axioms macmahon_p200_exact
#print axioms chowla_p243_erratum
#print axioms ramanujan_partition_congruences_initial
#print axioms ramanujan_tau_first_five
#print axioms ramanujan_tau_mod_691_range12

end MorpheusRamanujanMusicInNumbers
