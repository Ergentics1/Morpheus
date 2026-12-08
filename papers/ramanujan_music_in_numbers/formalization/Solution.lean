module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic

/-!
# Morpheus Paper #16 Palomar Solution (Round 2): Universal Arithmetic & Expander Theorems

Complete zero-`sorry`, zero-`Lean.ofReduceBool`, `-DwarningAsError=true` Mathlib4
`v4.36.0` proofs matching `Challenge.lean` theorem-for-theorem across all 16
statements in `MorpheusRamanujanChallenge`.
-/

@[expose] public section

namespace MorpheusRamanujanChallenge

/-- Canonical complex Ramanujan sum `c_q(n) = ∑_{a < q, gcd(a,q)=1} exp(2πi a n / q)`. -/
noncomputable def ramanujanSumC (q n : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / (q : ℂ))

/-- Lipschitz integer quaternion multiplication on `ℤ × ℤ × ℤ × ℤ`. -/
def quatMul (q₁ q₂ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (a₁, b₁, c₁, d₁) := q₁
  let (a₂, b₂, c₂, d₂) := q₂
  ( a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂
  , a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂
  , a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂
  , a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ )

/-- Lipschitz integer quaternion conjugate. -/
def quatConj (q : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (a, b, c, d) := q
  (a, -b, -c, -d)

/-- Lipschitz integer quaternion norm `N(a,b,c,d) = a² + b² + c² + d²`. -/
def quatNorm (q : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let (a, b, c, d) := q
  a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

/-- General LPS quaternion-to-`M₂(ZMod p)` embedding for any `i_p : ZMod p`. -/
def lpsMatrix (p : ℕ) (ip : ZMod p) (q : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let (a, b, c, d) := q
  !![(a : ZMod p) + (b : ZMod p) * ip, (c : ZMod p) + (d : ZMod p) * ip;
     -(c : ZMod p) + (d : ZMod p) * ip, (a : ZMod p) - (b : ZMod p) * ip]

/-- 1. Universal Euler four-square composition identity (quaternion norm multiplicativity). -/
theorem euler_four_square_identity (q₁ q₂ : ℤ × ℤ × ℤ × ℤ) :
    quatNorm (quatMul q₁ q₂) = quatNorm q₁ * quatNorm q₂ := by
  rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
  simp only [quatNorm, quatMul]
  ring

private theorem sq_add_two_sq_mod5 (a b : ℤ) (h : (a ^ 2 + 2 * b ^ 2) % 5 = 0) :
    5 ∣ a ∧ 5 ∣ b := by
  have ha : (a % 5) ^ 2 % 5 = a ^ 2 % 5 := by
    have := Int.mul_emod a a 5
    simpa [sq] using this.symm
  have hb : (b % 5) ^ 2 % 5 = b ^ 2 % 5 := by
    have := Int.mul_emod b b 5
    simpa [sq] using this.symm
  have hmod : ((a % 5) ^ 2 + 2 * (b % 5) ^ 2) % 5 = 0 := by omega
  have ha1 : 0 ≤ a % 5 := Int.emod_nonneg a (by norm_num)
  have ha2 : a % 5 < 5 := Int.emod_lt_of_pos a (by norm_num)
  have hb1 : 0 ≤ b % 5 := Int.emod_nonneg b (by norm_num)
  have hb2 : b % 5 < 5 := Int.emod_lt_of_pos b (by norm_num)
  constructor <;>
  · rw [Int.dvd_iff_emod_eq_zero]
    interval_cases (a % 5) <;> interval_cases (b % 5) <;> omega

/-- 2. Exact 5-adic descent characterization for Dickson's `(1, 2, 5, 5)` form (`∀ n : ℤ`). -/
theorem quadform_1_2_5_5_mult5_iff (n : ℤ) :
    (∃ a b c d : ℤ, a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 5 * d ^ 2 = 5 * n) ↔
    (∃ a' b' c d : ℤ, 5 * (a' ^ 2 + 2 * b' ^ 2) + c ^ 2 + d ^ 2 = n) := by
  constructor
  · rintro ⟨a, b, c, d, h⟩
    have hmod : (a ^ 2 + 2 * b ^ 2) % 5 = 0 := by omega
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := sq_add_two_sq_mod5 a b hmod
    exact ⟨a', b', c, d, by linarith⟩
  · rintro ⟨a', b', c, d, h⟩
    exact ⟨5 * a', 5 * b', c, d, by linarith⟩

/-- 3. ERR-RAM-03: Dickson's `(1, 2, 5, 5)` universally omits `15` over `ℤ`. -/
theorem dickson_1_2_5_5_omits_15 (a b c d : ℤ) :
    a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 5 * d ^ 2 ≠ 15 := by
  intro h
  have hex : ∃ a b c d : ℤ, a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 5 * d ^ 2 = 5 * 3 := ⟨a, b, c, d, h⟩
  obtain ⟨a', b', c', d', h'⟩ := (quadform_1_2_5_5_mult5_iff 3).mp hex
  have ha' : a' ^ 2 = 0 := by nlinarith [sq_nonneg a', sq_nonneg b', sq_nonneg c', sq_nonneg d']
  have hb' : b' ^ 2 = 0 := by nlinarith [sq_nonneg a', sq_nonneg b', sq_nonneg c', sq_nonneg d']
  have hcd : c' ^ 2 + d' ^ 2 = 3 := by linarith
  have hc1 : -2 < c' := by nlinarith [sq_nonneg d']
  have hc2 : c' < 2 := by nlinarith [sq_nonneg d']
  have hd1 : -2 < d' := by nlinarith [sq_nonneg c']
  have hd2 : d' < 2 := by nlinarith [sq_nonneg c']
  interval_cases c' <;> interval_cases d' <;> omega

private theorem sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : (x % 8) ^ 2 % 8 = x ^ 2 % 8 := by
    have := Int.mul_emod x x 8
    simpa [sq] using this.symm
  have hx1 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have hx2 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  rw [← h]
  interval_cases (x % 8) <;> decide

private theorem three_sq_mod4_dvd2 (a b c : ℤ) (h : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha : (a % 2) ^ 2 % 4 = a ^ 2 % 4 := by
    have := Int.mul_ediv_add_emod a 2
    have hsq : a ^ 2 = 4 * ((a / 2) ^ 2 + (a / 2) * (a % 2)) + (a % 2) ^ 2 := by
      calc a ^ 2 = (2 * (a / 2) + a % 2) ^ 2 := by rw [this]
      _ = 4 * ((a / 2) ^ 2 + (a / 2) * (a % 2)) + (a % 2) ^ 2 := by ring
    omega
  have hb : (b % 2) ^ 2 % 4 = b ^ 2 % 4 := by
    have := Int.mul_ediv_add_emod b 2
    have hsq : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2) * (b % 2)) + (b % 2) ^ 2 := by
      calc b ^ 2 = (2 * (b / 2) + b % 2) ^ 2 := by rw [this]
      _ = 4 * ((b / 2) ^ 2 + (b / 2) * (b % 2)) + (b % 2) ^ 2 := by ring
    omega
  have hc : (c % 2) ^ 2 % 4 = c ^ 2 % 4 := by
    have := Int.mul_ediv_add_emod c 2
    have hsq : c ^ 2 = 4 * ((c / 2) ^ 2 + (c / 2) * (c % 2)) + (c % 2) ^ 2 := by
      calc c ^ 2 = (2 * (c / 2) + c % 2) ^ 2 := by rw [this]
      _ = 4 * ((c / 2) ^ 2 + (c / 2) * (c % 2)) + (c % 2) ^ 2 := by ring
    omega
  have ha1 : 0 ≤ a % 2 := Int.emod_nonneg a (by norm_num)
  have ha2 : a % 2 < 2 := Int.emod_lt_of_pos a (by norm_num)
  have hb1 : 0 ≤ b % 2 := Int.emod_nonneg b (by norm_num)
  have hb2 : b % 2 < 2 := Int.emod_lt_of_pos b (by norm_num)
  have hc1 : 0 ≤ c % 2 := Int.emod_nonneg c (by norm_num)
  have hc2 : c % 2 < 2 := Int.emod_lt_of_pos c (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [Int.dvd_iff_emod_eq_zero]
    interval_cases (a % 2) <;> interval_cases (b % 2) <;> interval_cases (c % 2) <;> omega

/-- 4. Universal Legendre infinite-family three-square obstruction (`∀ k m : ℕ, ∀ a b c : ℤ`). -/
theorem legendre_three_squares_obstruction (k m : ℕ) (a b c : ℤ) :
    a ^ 2 + b ^ 2 + c ^ 2 ≠ (4 : ℤ) ^ k * (8 * (m : ℤ) + 7) := by
  induction k generalizing a b c with
  | zero =>
    intro h
    have hm : (a ^ 2 + b ^ 2 + c ^ 2) % 8 = 7 := by omega
    rcases sq_mod8 a with ha | ha | ha <;>
    rcases sq_mod8 b with hb | hb | hb <;>
    rcases sq_mod8 c with hc | hc | hc <;> omega
  | succ k ih =>
    intro h
    have h4 : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 0 := by
      rw [h, pow_succ', mul_assoc]
      omega
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩, ⟨c', rfl⟩⟩ := three_sq_mod4_dvd2 a b c h4
    have h' : a' ^ 2 + b' ^ 2 + c' ^ 2 = (4 : ℤ) ^ k * (8 * (m : ℤ) + 7) := by
      have hmul : 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = 4 * ((4 : ℤ) ^ k * (8 * (m : ℤ) + 7)) := by
        calc 4 * (a' ^ 2 + b' ^ 2 + c' ^ 2)
            = (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 := by ring
          _ = (4 : ℤ) ^ (k + 1) * (8 * (m : ℤ) + 7) := h
          _ = 4 * ((4 : ℤ) ^ k * (8 * (m : ℤ) + 7)) := by rw [pow_succ', mul_assoc]
      omega
    exact ih a' b' c' h'

private def taxicabCheckUnique : Bool :=
  (List.range 12).all fun a =>
    (List.range 12).all fun b =>
      (List.range 12).all fun c =>
        (List.range 12).all fun d =>
          if 0 < a && a ≤ b && 0 < c && c ≤ d && a ^ 3 + b ^ 3 == c ^ 3 + d ^ 3 then
            a == c && b == d
          else
            true

private theorem taxicabCheckUnique_eq_true : taxicabCheckUnique = true := by
  decide

/-- 5. Complete Hardy–Ramanujan Taxicab(2) leastness theorem for `1729` (`∀ n < 1729`). -/
theorem ramanujan_taxicab_1729_least :
    (1 ^ 3 + 12 ^ 3 = 1729 ∧ 9 ^ 3 + 10 ^ 3 = 1729) ∧
    ∀ n < 1729, ∀ a b c d : ℕ,
      0 < a → a ≤ b → 0 < c → c ≤ d →
      a ^ 3 + b ^ 3 = n → c ^ 3 + d ^ 3 = n →
      a = c ∧ b = d := by
  refine ⟨by norm_num, ?_⟩
  intro n hn a b c d ha hab hc hcd habn hcdn
  have hb12 : b < 12 := by
    by_contra h
    push Not at h
    have h1 : 12 ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left h 3
    have h2 : 1 ≤ a ^ 3 := Nat.one_le_pow 3 a ha
    omega
  have hd12 : d < 12 := by
    by_contra h
    push Not at h
    have h1 : 12 ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left h 3
    have h2 : 1 ≤ c ^ 3 := Nat.one_le_pow 3 c hc
    omega
  have ha12 : a < 12 := lt_of_le_of_lt hab hb12
  have hc12 : c < 12 := lt_of_le_of_lt hcd hd12
  have hcheck := taxicabCheckUnique_eq_true
  simp only [taxicabCheckUnique, List.all_eq_true, List.mem_range] at hcheck
  have h1 := hcheck a ha12 b hb12 c hc12 d hd12
  have heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := habn.trans hcdn.symm
  simp only [ha, hab, hc, hcd, heq, decide_true, Bool.and_self, beq_self_eq_true,
    ite_true, Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

private theorem bernoulli_even_step (n : ℕ) (hn : 2 ≤ n) :
    bernoulli n = -(1 / ((n : ℚ) + 1)) *
      ∑ k ∈ Finset.range n, ((n + 1).choose k : ℚ) * bernoulli k := by
  have hspec := sum_bernoulli (n + 1)
  rw [Finset.sum_range_succ] at hspec
  have hchoose : ((n + 1).choose n : ℚ) = (n : ℚ) + 1 := by
    rw [Nat.choose_succ_self_right]
    push_cast
    ring
  rw [hchoose] at hspec
  have h0 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hne1 : (n + 1 : ℕ) ≠ 1 := by omega
  simp only [hne1, ite_false] at hspec
  field_simp [h0]
  linarith

private theorem bernoulli_4 : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private theorem bernoulli_6 : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_even_step 6 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4]
  norm_num [Nat.choose]

private theorem bernoulli_8 : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_even_step 8 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6]
  norm_num [Nat.choose]

private theorem bernoulli_10 : bernoulli 10 = 5 / 66 := by
  rw [bernoulli_even_step 10 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6, bernoulli_8]
  norm_num [Nat.choose]

private theorem bernoulli_12 : bernoulli 12 = -691 / 2730 := by
  rw [bernoulli_even_step 12 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6, bernoulli_8, bernoulli_10]
  norm_num [Nat.choose]

private theorem bernoulli_14 : bernoulli 14 = 7 / 6 := by
  rw [bernoulli_even_step 14 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6, bernoulli_8, bernoulli_10, bernoulli_12]
  norm_num [Nat.choose]

private theorem bernoulli_16 : bernoulli 16 = -3617 / 510 := by
  rw [bernoulli_even_step 16 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6, bernoulli_8, bernoulli_10, bernoulli_12, bernoulli_14]
  norm_num [Nat.choose]

private theorem bernoulli_18 : bernoulli 18 = 43867 / 798 := by
  rw [bernoulli_even_step 18 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6, bernoulli_8, bernoulli_10, bernoulli_12, bernoulli_14,
    bernoulli_16]
  norm_num [Nat.choose]

/-- 6. ERR-RAM-02: Exact Mathlib `bernoulli 20 = -174611 / 330` and primality of `283, 617`. -/
theorem bernoulli_b20_exact_and_composite_numerator :
    bernoulli 20 = -(174611 : ℚ) / 330 ∧
    174611 = 283 * 617 ∧
    Nat.Prime 283 ∧ Nat.Prime 617 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [bernoulli_even_step 20 (by decide)]
  simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_4, bernoulli_6, bernoulli_8, bernoulli_10, bernoulli_12, bernoulli_14,
    bernoulli_16, bernoulli_18]
  norm_num [Nat.choose]

/-- 7. Universal Ramanujan sum at `n = 0`: `c_q(0) = φ(q)` for all `q : ℕ`. -/
theorem ramanujanSumC_zero (q : ℕ) :
    ramanujanSumC q 0 = (Nat.totient q : ℂ) := by
  unfold ramanujanSumC
  simp only [mul_zero, Nat.cast_zero, zero_div, Complex.exp_zero, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  congr 1
  rw [Nat.totient]
  congr 1
  ext a
  simp [Nat.coprime_comm]

/-- 8. Universal periodicity of Ramanujan sums: `c_q(n + k * q) = c_q(n)` for all `q ≥ 1`. -/
theorem ramanujanSumC_periodic (q n k : ℕ) (hq : 1 ≤ q) :
    ramanujanSumC q (n + k * q) = ramanujanSumC q n := by
  unfold ramanujanSumC
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_congr rfl fun a _ => ?_
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * ((a * (n + k * q) : ℕ) : ℂ) / (q : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((a * n : ℕ) : ℂ) / (q : ℂ) +
      ((a * k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hq0]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- 9. Universal reality of Ramanujan sums: `conj (c_q(n)) = c_q(n)` for all `q ≥ 1, n : ℕ`. -/
theorem ramanujanSumC_conj_eq_self (q n : ℕ) (hq : 1 ≤ q) :
    starRingEnd ℂ (ramanujanSumC q n) = ramanujanSumC q n := by
  unfold ramanujanSumC
  rw [map_sum]
  by_cases hq1 : q = 1
  · subst hq1
    simp [Finset.range_one]
  · have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine Finset.sum_bij (fun a _ => q - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, Nat.coprime_zero_left] at ha
        omega
      exact ⟨by omega, (Nat.coprime_self_sub_left (le_of_lt ha.1)).mpr ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb
      have hb0 : b ≠ 0 := by
        intro h0
        rw [h0, Nat.coprime_zero_left] at hb
        omega
      refine ⟨q - b, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (Nat.coprime_self_sub_left (le_of_lt hb.1)).mpr hb.2⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      rw [← Complex.exp_conj]
      have hconj :
          starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * ((a * n : ℕ) : ℂ) / (q : ℂ)) =
          2 * (Real.pi : ℂ) * Complex.I * (((q - a) * n : ℕ) : ℂ) / (q : ℂ) +
          ((-(n : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        have hle : a ≤ q := le_of_lt ha.1
        simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast, Int.cast_neg, Int.cast_natCast]
        push_cast [Nat.cast_sub hle]
        field_simp [hq0]
        ring
      rw [hconj, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- 10. Universal zero-sum over one period: `∑_{n < q} c_q(n) = 0` for all `q ≥ 2`. -/
theorem ramanujanSumC_sum_period_eq_zero (q : ℕ) (hq : 2 ≤ q) :
    ∑ n ∈ Finset.range q, ramanujanSumC q n = 0 := by
  unfold ramanujanSumC
  rw [Finset.sum_comm]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.sum_eq_zero fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, Nat.coprime_zero_left] at ha
    omega
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))
  have hterm : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((a * n : ℕ) : ℂ) / (q : ℂ)) = z ^ n := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hratio : ((a : ℂ) / (q : ℂ)) = (m : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (q : ℂ))
          = 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ) := by ring
        _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
        _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
    have hreal : ((a : ℝ) / (q : ℝ)) = (m : ℝ) := by
      have hre := congrArg Complex.re hratio
      simpa using hre
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (a : ℝ) = (m : ℝ) * (q : ℝ) := (div_eq_iff (ne_of_gt hqpos)).mp hreal
    have hlt : (a : ℝ) < (q : ℝ) := Nat.cast_lt.mpr ha.1
    have hpos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
    have hm_gt : (0 : ℝ) < (m : ℝ) := by nlinarith
    have hm_lt : (m : ℝ) < 1 := by nlinarith
    have hm1 : 0 < m := by exact_mod_cast hm_gt
    have hm2 : m < 1 := by exact_mod_cast hm_lt
    omega
  rw [geom_sum_eq hz_ne]
  have hzq : z ^ q = 1 := by
    rw [← Complex.exp_nat_mul]
    have hexp : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ)) =
        (a : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hq0]
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
  rw [hzq, sub_self, zero_div]

private theorem exp_sum_eq_one_iff_dvd (q₁ q₂ a₁ a₂ : ℕ) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) :
    Complex.exp (2 * Real.pi * Complex.I * ((a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ))) = 1 ↔
    q₁ * q₂ ∣ a₁ * q₂ + a₂ * q₁ := by
  have hq1_ne : (q₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2_ne : (q₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have hratio : (a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2pi
      calc 2 * (Real.pi : ℂ) * Complex.I * ((a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ))
          = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
        _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring
    have hreal : (a₁ : ℝ) / (q₁ : ℝ) + (a₂ : ℝ) / (q₂ : ℝ) = (m : ℝ) := by
      have hre := congrArg Complex.re hratio
      simpa using hre
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) := by
      rw [← hreal]
      positivity
    have hm0 : 0 ≤ m := by exact_mod_cast hnonneg
    lift m to ℕ using hm0
    have hmul : (a₁ : ℝ) * (q₂ : ℝ) + (a₂ : ℝ) * (q₁ : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (m : ℝ) := by
      have h1' : ((a₁ : ℝ) / (q₁ : ℝ) + (a₂ : ℝ) / (q₂ : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ)) =
          (m : ℝ) * ((q₁ : ℝ) * (q₂ : ℝ)) := by
        rw [hreal]
        simp
      have h2' : ((a₁ : ℝ) / (q₁ : ℝ) + (a₂ : ℝ) / (q₂ : ℝ)) * ((q₁ : ℝ) * (q₂ : ℝ)) =
          (a₁ : ℝ) * (q₂ : ℝ) + (a₂ : ℝ) * (q₁ : ℝ) := by
        field_simp [hq1_ne, hq2_ne]
      linarith
    have hnat : a₁ * q₂ + a₂ * q₁ = q₁ * q₂ * m := by
      exact_mod_cast hmul
    exact ⟨m, hnat⟩
  · rintro ⟨m, hm⟩
    have hq1c : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq2c : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcm : (a₁ : ℂ) * (q₂ : ℂ) + (a₂ : ℂ) * (q₁ : ℂ) = (q₁ : ℂ) * (q₂ : ℂ) * (m : ℂ) := by
      exact_mod_cast hm
    have hfrac : (a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ) = (m : ℂ) := by
      field_simp [hq1c, hq2c]
      linear_combination hcm
    rw [hfrac, mul_comm, Complex.exp_nat_mul_two_pi_mul_I]

/-- 11. Universal Ramanujan–Parseval orthogonality (P21) for all `q₁, q₂ ∣ N`. -/
theorem ramanujanSumC_orthogonality (q₁ q₂ N : ℕ)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hd₁ : q₁ ∣ N) (hd₂ : q₂ ∣ N) :
    ∑ n ∈ Finset.range N, ramanujanSumC q₁ n * ramanujanSumC q₂ n =
      if q₁ = q₂ then ((N * Nat.totient q₁ : ℕ) : ℂ) else 0 := by
  unfold ramanujanSumC
  have hq1c : (q₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq2c : (q₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a₁ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
      ∑ n ∈ Finset.range N,
        ∑ a₂ ∈ (Finset.range q₂).filter (fun a => Nat.Coprime a q₂),
          Complex.exp (2 * Real.pi * Complex.I * ((a₁ * n : ℕ) : ℂ) / (q₁ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((a₂ * n : ℕ) : ℂ) / (q₂ : ℂ)) =
      ∑ a₂ ∈ (Finset.range q₂).filter (fun a => Nat.Coprime a q₂),
        if q₁ * q₂ ∣ a₁ * q₂ + a₂ * q₁ then (N : ℂ) else 0 := by
    intro a₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ)))
    have hterm : ∀ n : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * ((a₁ * n : ℕ) : ℂ) / (q₁ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a₂ * n : ℕ) : ℂ) / (q₂ : ℂ)) = z ^ n := by
      intro n
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    simp_rw [hterm]
    by_cases hdiv : q₁ * q₂ ∣ a₁ * q₂ + a₂ * q₁
    · have hz1 : z = 1 := (exp_sum_eq_one_iff_dvd q₁ q₂ a₁ a₂ hq₁ hq₂).mpr hdiv
      simp [hz1, hdiv]
    · have hz_ne : z ≠ 1 := fun h1 => hdiv ((exp_sum_eq_one_iff_dvd q₁ q₂ a₁ a₂ hq₁ hq₂).mp h1)
      rw [geom_sum_eq hz_ne, ite_eq_right_iff.mpr (fun h => absurd h hdiv)]
      obtain ⟨k₁, hk₁⟩ := hd₁
      obtain ⟨k₂, hk₂⟩ := hd₂
      have hzN : z ^ N = 1 := by
        rw [← Complex.exp_nat_mul]
        have hN1 : (N : ℂ) = (q₁ : ℂ) * (k₁ : ℂ) := by exact_mod_cast hk₁
        have hN2 : (N : ℂ) = (q₂ : ℂ) * (k₂ : ℂ) := by exact_mod_cast hk₂
        have hsumN : (N : ℂ) * ((a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ)) =
            ((a₁ * k₁ + a₂ * k₂ : ℕ) : ℂ) := by
          push_cast
          rw [mul_add]
          congr 1
          · rw [hN1]
            field_simp [hq1c]
          · rw [hN2]
            field_simp [hq2c]
        have hexp : (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a₁ : ℂ) / (q₁ : ℂ) + (a₂ : ℂ) / (q₂ : ℂ))) =
            ((a₁ * k₁ + a₂ * k₂ : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [← hsumN]
          ring
        rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
      rw [hzN, sub_self, zero_div]
  rw [Finset.sum_congr rfl hinner]
  split_ifs with hqeq
  · subst hqeq
    have hsum_one : ∀ a₁ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
        ∑ a₂ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁),
          (if q₁ * q₁ ∣ a₁ * q₁ + a₂ * q₁ then (N : ℂ) else 0) = (N : ℂ) := by
      intro a₁ ha₁
      simp only [Finset.mem_filter, Finset.mem_range] at ha₁
      have hiff : ∀ a₂, (q₁ * q₁ ∣ a₁ * q₁ + a₂ * q₁) ↔ (q₁ ∣ a₁ + a₂) := by
        intro a₂
        have : a₁ * q₁ + a₂ * q₁ = (a₁ + a₂) * q₁ := by ring
        rw [this]
        exact mul_dvd_mul_iff_right (by omega)
      simp_rw [hiff]
      by_cases h1 : q₁ = 1
      · subst h1
        simp [Finset.range_one]
      · have ha1_pos : 0 < a₁ := by
          by_contra h0
          have : a₁ = 0 := by omega
          rw [this, Nat.coprime_zero_left] at ha₁
          omega
        have hmem : q₁ - a₁ ∈ (Finset.range q₁).filter (fun a => Nat.Coprime a q₁) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, (Nat.coprime_self_sub_left (le_of_lt ha₁.1)).mpr ha₁.2⟩
        rw [Finset.sum_eq_single (q₁ - a₁)]
        · have hdiv : q₁ ∣ a₁ + (q₁ - a₁) := by
            rw [Nat.add_sub_of_le (le_of_lt ha₁.1)]
          simp [hdiv]
        · intro a₂ ha₂ hne
          simp only [Finset.mem_filter, Finset.mem_range] at ha₂
          have hndiv : ¬ (q₁ ∣ a₁ + a₂) := by
            rintro ⟨k, hk⟩
            have hlt : a₁ + a₂ < 2 * q₁ := by omega
            have hpos : 0 < a₁ + a₂ := by omega
            have hk1 : k = 1 := by nlinarith
            rw [hk1, mul_one] at hk
            omega
          simp [hndiv]
        · intro hnot
          exact absurd hmem hnot
    rw [Finset.sum_congr rfl hsum_one]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm]
    congr 2
    rw [Nat.totient]
    congr 1
    ext a
    simp [Nat.coprime_comm]
  · refine Finset.sum_eq_zero fun a₁ ha₁ => ?_
    refine Finset.sum_eq_zero fun a₂ ha₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have hndiv : ¬ (q₁ * q₂ ∣ a₁ * q₂ + a₂ * q₁) := by
      intro hdiv
      have h1 : q₁ ∣ a₁ * q₂ + a₂ * q₁ := dvd_trans (dvd_mul_right q₁ q₂) hdiv
      have h1' : q₁ ∣ a₁ * q₂ := (Nat.dvd_add_left (dvd_mul_left q₁ a₂)).mp h1
      have hq1_dvd_q2 : q₁ ∣ q₂ := (Nat.Coprime.dvd_of_dvd_mul_left ha₁.2.symm) h1'
      have h2 : q₂ ∣ a₁ * q₂ + a₂ * q₁ := dvd_trans (dvd_mul_left q₂ q₁) hdiv
      have h2' : q₂ ∣ a₂ * q₁ := (Nat.dvd_add_right (dvd_mul_left q₂ a₁)).mp h2
      have hq2_dvd_q1 : q₂ ∣ q₁ := (Nat.Coprime.dvd_of_dvd_mul_left ha₂.2.symm) h2'
      exact hqeq (Nat.dvd_antisymm hq1_dvd_q2 hq2_dvd_q1)
    simp [hndiv]

/-- 12. Universal LPS quaternion-to-`M₂(ZMod p)` multiplicative homomorphism. -/
theorem lpsMatrix_mul (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (q₁ q₂ : ℤ × ℤ × ℤ × ℤ) :
    lpsMatrix p ip (quatMul q₁ q₂) = lpsMatrix p ip q₁ * lpsMatrix p ip q₂ := by
  rcases q₁ with ⟨a₁, b₁, c₁, d₁⟩
  rcases q₂ with ⟨a₂, b₂, c₂, d₂⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [lpsMatrix, quatMul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -((b₁ : ZMod p) * (b₂ : ZMod p) + (d₁ : ZMod p) * (d₂ : ZMod p)) * hip
  · simp [lpsMatrix, quatMul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -((b₁ : ZMod p) * (d₂ : ZMod p) - (d₁ : ZMod p) * (b₂ : ZMod p)) * hip
  · simp [lpsMatrix, quatMul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -((d₁ : ZMod p) * (b₂ : ZMod p) - (b₁ : ZMod p) * (d₂ : ZMod p)) * hip
  · simp [lpsMatrix, quatMul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -((b₁ : ZMod p) * (b₂ : ZMod p) + (d₁ : ZMod p) * (d₂ : ZMod p)) * hip

/-- 13. Universal LPS determinant = quaternion norm law over `ZMod p`. -/
theorem lpsMatrix_det (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (q : ℤ × ℤ × ℤ × ℤ) :
    (lpsMatrix p ip q).det = (quatNorm q : ZMod p) := by
  rcases q with ⟨a, b, c, d⟩
  simp only [lpsMatrix, quatNorm, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_add, Int.cast_pow]
  linear_combination -((b : ZMod p) ^ 2 + (d : ZMod p) ^ 2) * hip

/-- 14. Universal LPS conjugate-product scalar law `Φ(q) Φ(q̄) = N(q) · I₂`. -/
theorem lpsMatrix_mul_conj (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (q : ℤ × ℤ × ℤ × ℤ) :
    lpsMatrix p ip q * lpsMatrix p ip (quatConj q) =
      (quatNorm q : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rcases q with ⟨a, b, c, d⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [lpsMatrix, quatConj, quatNorm, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -((b : ZMod p) ^ 2 + (d : ZMod p) ^ 2) * hip
  · simp [lpsMatrix, quatConj, quatNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [lpsMatrix, quatConj, quatNorm, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [lpsMatrix, quatConj, quatNorm, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -((b : ZMod p) ^ 2 + (d : ZMod p) ^ 2) * hip

/-- 15. Universal `GL₂(ZMod p)` invertibility of non-zero-norm LPS generators (incl. `X^{5,101}`). -/
theorem lpsMatrix_isUnit_of_norm_ne_zero (p : ℕ) [Fact p.Prime] (ip : ZMod p)
    (hip : ip ^ 2 = -1) (q : ℤ × ℤ × ℤ × ℤ) (hnorm : (quatNorm q : ZMod p) ≠ 0) :
    IsUnit (lpsMatrix p ip q) := by
  rw [Matrix.isUnit_iff_isUnit_det, lpsMatrix_det p ip hip q]
  exact isUnit_iff_ne_zero.mpr hnorm

/-- 16. Universal prime-power divisor count `|divisors (p^k)| = k + 1` and HCN records `12, 60`. -/
theorem divisor_card_prime_pow_and_hcn_records :
    (∀ p k : ℕ, Nat.Prime p → (p ^ k).divisors.card = k + 1) ∧
    (∀ m : ℕ, 1 ≤ m → m < 12 → m.divisors.card < (12 : ℕ).divisors.card) ∧
    (∀ m : ℕ, 1 ≤ m → m < 60 → m.divisors.card < (60 : ℕ).divisors.card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp
    rw [Nat.divisors_prime_pow hp]
    simp
  · intro m hm1 hm12
    have h : ∀ k ∈ Finset.range 12, 1 ≤ k → k.divisors.card < (12 : ℕ).divisors.card := by decide
    exact h m (Finset.mem_range.mpr hm12) hm1
  · intro m hm1 hm60
    have h : ∀ k ∈ Finset.range 60, 1 ≤ k → k.divisors.card < (60 : ℕ).divisors.card := by decide
    exact h m (Finset.mem_range.mpr hm60) hm1

end MorpheusRamanujanChallenge
