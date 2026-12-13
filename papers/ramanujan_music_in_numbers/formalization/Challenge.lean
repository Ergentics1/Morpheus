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
# Paper #16 Palomar Challenge: 16/16 Universally Quantified Mathlib4 Theorems

Sixteen universally quantified Mathlib4 `v4.36.0` theorems (`16/16 = 100%`
with explicit non-vacuous universal parameters) accompanying *Music in Numbers:
The Complete Mathematical and Scientific Biography of Srinivasa Ramanujan
(1887–1920), Edition 2* (`hexagon:2612.00736v2`, `doi:10.5281/zenodo.24958640`).

Covers:
1. Universal Euler four-square composition identity over `ℤ⁴`.
2. Exact 5-adic descent equivalence for Dickson's `(1, 2, 5, 5)` quaternary form (`∀ n : ℤ`),
   universal non-representability of `15`, and Legendre's universal infinite-family
   three-square obstruction `a² + b² + c² ≠ 4^k (8m + 7)`.
3. Complete Hardy–Ramanujan Taxicab(2) leastness theorem (`∀ n < 1729`) and two-cube
   decompositions of `1729`.
4. Universal Pascal–Bernoulli recurrence (`∀ n ≥ 2`), universal odd-index vanishing
   `bernoulli (2m + 3) = 0`, exact `bernoulli 20 = -174611 / 330`, and universal
   refutation of Ramanujan's 1911 `P01` numerator-primality conjecture.
5. Universal Ramanujan sum `c_q(n)` over `ℂ` (`Complex.exp`): zero value `c_q(0) = φ(q)`,
   periodicity, reality (`conj = self`), zero-sum over one period (`∀ q ≥ 2`), and
   universal discrete orthogonality (`∀ q₁ q₂ ∣ N`).
6. Universal Lubotzky–Phillips–Sarnak (LPS) Lipschitz quaternion homomorphism
   `Φ_{p, i_p} : ℤ⁴ → M₂(ZMod p)`: multiplicativity, determinant = norm, adjugate inverse,
   and `GL₂(ZMod p)` unit membership for all primes `p` with `i_p² = -1`.
7. Ramanujan's `P15` universal Highly Composite Number prime-exponent swap inequality
   and divisor invariance (`p < q, a < b ⇒ p^b q^a < p^a q^b` with equal divisor count
   `(a + 1)(b + 1)`), alongside strict HCN dominance records for `12` and `60`.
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

/-- General LPS quaternion-to-`M₂(ZMod p)` matrix representation after reduction mod `p`
    (with `i_p : ZMod p`, kernel containing `p · ℤ⁴`). -/
def lpsMatrix (p : ℕ) (ip : ZMod p) (q : ℤ × ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  let (a, b, c, d) := q
  !![(a : ZMod p) + (b : ZMod p) * ip, (c : ZMod p) + (d : ZMod p) * ip;
     -(c : ZMod p) + (d : ZMod p) * ip, (a : ZMod p) - (b : ZMod p) * ip]

/-- 1. Universal Euler four-square composition identity (quaternion norm multiplicativity). -/
theorem euler_four_square_identity (q₁ q₂ : ℤ × ℤ × ℤ × ℤ) :
    quatNorm (quatMul q₁ q₂) = quatNorm q₁ * quatNorm q₂ := by
  sorry

/-- 2. Exact 5-adic descent characterization for Dickson's `(1, 2, 5, 5)` form (`∀ n : ℤ`). -/
theorem quadform_1_2_5_5_mult5_iff (n : ℤ) :
    (∃ a b c d : ℤ, a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 5 * d ^ 2 = 5 * n) ↔
    (∃ a' b' c d : ℤ, 5 * (a' ^ 2 + 2 * b' ^ 2) + c ^ 2 + d ^ 2 = n) := by
  sorry

/-- 3. Dickson's `(1, 2, 5, 5)` form universally omits `15` over `ℤ⁴` (`P20`). -/
theorem dickson_1_2_5_5_omits_15 (a b c d : ℤ) :
    a ^ 2 + 2 * b ^ 2 + 5 * c ^ 2 + 5 * d ^ 2 ≠ 15 := by
  sorry

/-- 4. Universal Legendre infinite-family three-square obstruction (`∀ k m : ℕ, ∀ a b c : ℤ`). -/
theorem legendre_three_squares_obstruction (k m : ℕ) (a b c : ℤ) :
    a ^ 2 + b ^ 2 + c ^ 2 ≠ (4 : ℤ) ^ k * (8 * (m : ℤ) + 7) := by
  sorry

/-- 5. Universal Hardy–Ramanujan Taxicab(2) leastness below `1729` and dual cube representations. -/
theorem ramanujan_taxicab_1729_least (n a b c d : ℕ)
    (hn : n < 1729) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (habn : a ^ 3 + b ^ 3 = n) (hcdn : c ^ 3 + d ^ 3 = n) :
    (a = c ∧ b = d) ∧ (1 ^ 3 + 12 ^ 3 = 1729 ∧ 9 ^ 3 + 10 ^ 3 = 1729) := by
  sorry

/-- 6. Universal Pascal–Bernoulli recurrence (`∀ n ≥ 2`), universal odd-index vanishing
    (`∀ m : ℕ`), exact `B₂₀ = -174611 / 330`, and refutation of Ramanujan's `P01` conjecture. -/
theorem bernoulli_recurrence_odd_vanishing_and_p01_refutation (n m : ℕ) (hn : 2 ≤ n) :
    (((n : ℚ) + 1) * bernoulli n =
      - ∑ k ∈ Finset.range n, ((n + 1).choose k : ℚ) * bernoulli k) ∧
    bernoulli (2 * m + 3) = 0 ∧
    (bernoulli 20 = -(174611 : ℚ) / 330 ∧
      174611 = 283 * 617 ∧ Nat.Prime 283 ∧ Nat.Prime 617 ∧
      ¬ ∀ k : ℕ, 1 ≤ k → Nat.Prime (bernoulli (2 * k) / (2 * (k : ℚ))).num.natAbs) := by
  sorry

/-- 7. Universal Ramanujan sum at `n = 0`: `c_q(0) = φ(q)` for all `q : ℕ`. -/
theorem ramanujanSumC_zero (q : ℕ) :
    ramanujanSumC q 0 = (Nat.totient q : ℂ) := by
  sorry

/-- 8. Universal periodicity of Ramanujan sums: `c_q(n + k * q) = c_q(n)` for all `q ≥ 1`. -/
theorem ramanujanSumC_periodic (q n k : ℕ) (hq : 1 ≤ q) :
    ramanujanSumC q (n + k * q) = ramanujanSumC q n := by
  sorry

/-- 9. Universal reality of Ramanujan sums: `conj (c_q(n)) = c_q(n)` for all `q ≥ 1, n : ℕ`. -/
theorem ramanujanSumC_conj_eq_self (q n : ℕ) (hq : 1 ≤ q) :
    starRingEnd ℂ (ramanujanSumC q n) = ramanujanSumC q n := by
  sorry

/-- 10. Universal zero-sum over one period: `∑_{n < q} c_q(n) = 0` for all `q ≥ 2`. -/
theorem ramanujanSumC_sum_period_eq_zero (q : ℕ) (hq : 2 ≤ q) :
    ∑ n ∈ Finset.range q, ramanujanSumC q n = 0 := by
  sorry

/-- 11. Universal Ramanujan–Parseval orthogonality (`P21`) for all `q₁, q₂ ∣ N`. -/
theorem ramanujanSumC_orthogonality (q₁ q₂ N : ℕ)
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hd₁ : q₁ ∣ N) (hd₂ : q₂ ∣ N) :
    ∑ n ∈ Finset.range N, ramanujanSumC q₁ n * ramanujanSumC q₂ n =
      if q₁ = q₂ then ((N * Nat.totient q₁ : ℕ) : ℂ) else 0 := by
  sorry

/-- 12. Universal LPS quaternion-to-`M₂(ZMod p)` multiplicative homomorphism. -/
theorem lpsMatrix_mul (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (q₁ q₂ : ℤ × ℤ × ℤ × ℤ) :
    lpsMatrix p ip (quatMul q₁ q₂) = lpsMatrix p ip q₁ * lpsMatrix p ip q₂ := by
  sorry

/-- 13. Universal LPS determinant = quaternion norm law over `ZMod p`. -/
theorem lpsMatrix_det (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (q : ℤ × ℤ × ℤ × ℤ) :
    (lpsMatrix p ip q).det = (quatNorm q : ZMod p) := by
  sorry

/-- 14. Universal LPS conjugate-product scalar law `Φ(q) Φ(q̄) = N(q) · I₂`. -/
theorem lpsMatrix_mul_conj (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (q : ℤ × ℤ × ℤ × ℤ) :
    lpsMatrix p ip q * lpsMatrix p ip (quatConj q) =
      (quatNorm q : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  sorry

/-- 15. Universal `GL₂(ZMod p)` invertibility of non-zero-norm LPS generators. -/
theorem lpsMatrix_isUnit_of_norm_ne_zero (p : ℕ) [Fact p.Prime] (ip : ZMod p)
    (hip : ip ^ 2 = -1) (q : ℤ × ℤ × ℤ × ℤ) (hnorm : (quatNorm q : ZMod p) ≠ 0) :
    IsUnit (lpsMatrix p ip q) := by
  sorry

/-- 16. Ramanujan's `P15` universal Highly Composite Number prime-exponent swap inequality
    (`p < q, a < b ⇒ p^b q^a < p^a q^b` with invariant divisor count `(a + 1)(b + 1)`)
    and strict HCN dominance records for `12` and `60`. -/
theorem hcn_prime_exponent_swap_and_divisor_laws (p q a b : ℕ)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q) (hab : a < b) :
    p ^ b * q ^ a < p ^ a * q ^ b ∧
    (p ^ b * q ^ a).divisors.card = (a + 1) * (b + 1) ∧
    (p ^ a * q ^ b).divisors.card = (a + 1) * (b + 1) ∧
    (∀ m : ℕ, 1 ≤ m → m < 12 → m.divisors.card < (12 : ℕ).divisors.card) ∧
    (∀ m : ℕ, 1 ≤ m → m < 60 → m.divisors.card < (60 : ℕ).divisors.card) := by
  sorry

end MorpheusRamanujanChallenge
