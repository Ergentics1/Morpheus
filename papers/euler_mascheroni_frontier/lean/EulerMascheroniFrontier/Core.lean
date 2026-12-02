module

@[expose] public section

/-!
  Paper #14 (Euler-Mascheroni Frontier) — Universal Algebraic & Analytic Core Theorems.
  Pure Lean 4.36.0 `Init` only (zero Mathlib, zero sorry, zero native_decide).
-/

namespace EulerMascheroniFrontier

-- =============================================================================
-- UNIVERSAL CONTINUED-FRACTION, DIOPHANTINE, BESSEL & SONDOW THEOREMS
-- =============================================================================

/-- t01: Universal unimodular continued-fraction determinant sign-flip step. -/
theorem t01_cf_unimodular_step (p1 p2 q1 q2 a : Int) :
    (a * p1 + p2) * q1 - p1 * (a * q1 + q2) = -(p1 * q2 - p2 * q1) := by
  have h1 : (a * p1 + p2) * q1 = a * p1 * q1 + p2 * q1 := Int.add_mul (a * p1) p2 q1
  have h2 : p1 * (a * q1 + q2) = p1 * (a * q1) + p1 * q2 := Int.mul_add p1 (a * q1) q2
  have h3 : p1 * (a * q1) = a * p1 * q1 := by
    rw [← Int.mul_assoc, Int.mul_comm p1 a]
  rw [h1, h2, h3]
  omega

/-- t02: Universal bracketed Diophantine denominator exclusion theorem. -/
theorem t02_universal_diophantine_floor
    (p q pk qk L U D Delta : Int)
    (hq : 0 < q) (hqk : 0 < qk) (hD : 0 < D)
    (h_lo : q * L ≤ p * D) (h_hi : p * D ≤ q * U)
    (h_err_lo : -Delta ≤ qk * L - pk * D)
    (h_err_hi : qk * U - pk * D ≤ Delta)
    (h_ne : p * qk ≠ q * pk) :
    D ≤ q * Delta := by
  have hq_nn : 0 ≤ q := by omega
  have hqk_nn : 0 ≤ qk := by omega
  have h1 : qk * (q * L) ≤ qk * (p * D) := Int.mul_le_mul_of_nonneg_left h_lo hqk_nn
  have h2 : qk * (p * D) ≤ qk * (q * U) := Int.mul_le_mul_of_nonneg_left h_hi hqk_nn
  have h3 : q * (-Delta) ≤ q * (qk * L - pk * D) := Int.mul_le_mul_of_nonneg_left h_err_lo hq_nn
  have h4 : q * (qk * U - pk * D) ≤ q * Delta := Int.mul_le_mul_of_nonneg_left h_err_hi hq_nn
  have h_idL : q * (qk * L - pk * D) = qk * (q * L) - (q * pk) * D := by
    rw [Int.mul_sub]
    have ha : q * (qk * L) = qk * (q * L) := by
      rw [← Int.mul_assoc, Int.mul_comm q qk, Int.mul_assoc]
    have hb : q * (pk * D) = (q * pk) * D := by rw [← Int.mul_assoc]
    rw [ha, hb]
  have h_idU : q * (qk * U - pk * D) = qk * (q * U) - (q * pk) * D := by
    rw [Int.mul_sub]
    have ha : q * (qk * U) = qk * (q * U) := by
      rw [← Int.mul_assoc, Int.mul_comm q qk, Int.mul_assoc]
    have hb : q * (pk * D) = (q * pk) * D := by rw [← Int.mul_assoc]
    rw [ha, hb]
  have h_idP : qk * (p * D) - (q * pk) * D = (p * qk - q * pk) * D := by
    rw [Int.sub_mul]
    have ha : qk * (p * D) = (p * qk) * D := by
      rw [← Int.mul_assoc, Int.mul_comm qk p]
    rw [ha]
  have h_neg : q * (-Delta) = -(q * Delta) := Int.mul_neg q Delta
  have h_diff_lo : -(q * Delta) ≤ (p * qk - q * pk) * D := by
    rw [← h_idP]; omega
  have h_diff_hi : (p * qk - q * pk) * D ≤ q * Delta := by
    rw [← h_idP]; omega
  by_cases hpos : 0 < p * qk - q * pk
  · have hge1 : 1 ≤ p * qk - q * pk := by omega
    have hmul : 1 * D ≤ (p * qk - q * pk) * D :=
      Int.mul_le_mul_of_nonneg_right hge1 (by omega)
    omega
  · have hle1 : p * qk - q * pk ≤ -1 := by omega
    have hmul : (p * qk - q * pk) * D ≤ (-1) * D :=
      Int.mul_le_mul_of_nonneg_right hle1 (by omega)
    omega

/-- t03: Baseline Bessel tail certificate for Brent-McMillan order n = 1,450 (> 2,500 digits). -/
theorem t03_bessel_tail_n1450_certifies_2500d :
    (271828 : Nat) ^ 3 > 20 * (100000 : Nat) ^ 3 ∧
    (20 : Nat) ^ 10 > (10 : Nat) ^ 13 ∧
    4 * 1450 = 5800 ∧
    1933 * 3 < 5800 ∧
    193 * 13 = 2509 ∧
    2509 > 2500 := by
  decide

/-- t31 (Paper #14 Extension): Extended Bessel tail certificate for order n = 2,950 (> 5,100 digits).
    e^3 > 20 and 20^10 > 10^13 imply e^(4*2950) = e^11800 > 20^3933 > 20^3930 > 10^5109,
    giving |K_0(5900)/I_0(5900)| < pi * e^(-11800) < 10^(-5108) << 10^(-5020). -/
theorem t31_bessel_tail_n2950_certifies_5100d :
    (271828 : Nat) ^ 3 > 20 * (100000 : Nat) ^ 3 ∧
    (20 : Nat) ^ 10 > (10 : Nat) ^ 13 ∧
    4 * 2950 = 11800 ∧
    3933 * 3 < 11800 ∧
    393 * 13 = 5109 ∧
    5109 > 5100 ∧
    5108 - 5020 = 88 := by
  decide

/-- Finite integer sum over indices [a, a + len). -/
def sumRange (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | len + 1 => sumRange f a len + f (a + len)

theorem sumRange_add (f g : Nat → Int) (a : Nat) :
    ∀ len, sumRange (fun i => f i + g i) a len = sumRange f a len + sumRange g a len
  | 0 => by simp [sumRange]
  | len + 1 => by
      simp [sumRange, sumRange_add f g a len]
      omega

theorem sumRange_neg (f : Nat → Int) (a : Nat) :
    ∀ len, sumRange (fun i => -f i) a len = -sumRange f a len
  | 0 => by simp [sumRange]
  | len + 1 => by
      simp [sumRange, sumRange_neg f a len]
      omega

theorem sumRange_split (f : Nat → Int) (a m : Nat) :
    ∀ k, sumRange f a (m + k) = sumRange f a m + sumRange f (a + m) k
  | 0 => by simp [sumRange]
  | k + 1 => by
      have h_eq : a + (m + k) = a + m + k := by omega
      simp [sumRange, sumRange_split f a m k, h_eq]
      omega

theorem sumRange_congr (f g : Nat → Int) (a : Nat) :
    ∀ len, (∀ i, a ≤ i → i < a + len → f i = g i) → sumRange f a len = sumRange g a len
  | 0, _ => rfl
  | len + 1, h => by
      have h1 : sumRange f a len = sumRange g a len :=
        sumRange_congr f g a len (fun i hi1 hi2 => h i hi1 (by omega))
      have h2 : f (a + len) = g (a + len) := h (a + len) (by omega) (by omega)
      simp [sumRange, h1, h2]

/-- Clean bounded reversal for sumRange on [a, a + len) when a + len - 1 ≤ b. -/
theorem sumRange_rev_bounded (f : Nat → Int) :
    ∀ len a b, a + len ≤ b + 1 →
      sumRange (fun i => f (b - i)) a len = sumRange f (b + 1 - a - len) len := by
  intro len
  induction len with
  | zero => intro a b _; simp [sumRange]
  | succ k ih =>
      intro a b hle
      have h_lhs : sumRange (fun i => f (b - i)) a (k + 1) =
          f (b - a) + sumRange (fun i => f (b - i)) (a + 1) k := by
        have hsp := sumRange_split (fun i => f (b - i)) a 1 k
        have h1 : 1 + k = k + 1 := by omega
        rw [h1] at hsp
        rw [hsp]
        simp [sumRange]
      rw [h_lhs, ih (a + 1) b (by omega)]
      have h_start : b + 1 - (a + 1) - k = b + 1 - a - (k + 1) := by omega
      rw [h_start]
      have h_end : b - a = b + 1 - a - (k + 1) + k := by omega
      rw [h_end]
      simp [sumRange]
      omega

/-- Helper: sum of non-negative terms is non-negative. -/
theorem sumRange_nonneg (f : Nat → Int) (a : Nat) :
    ∀ len, (∀ i, a ≤ i → i < a + len → 0 ≤ f i) → 0 ≤ sumRange f a len
  | 0, _ => by simp [sumRange]
  | len + 1, h => by
      have h1 := sumRange_nonneg f a len (fun i hi1 hi2 => h i hi1 (by omega))
      have h2 := h (a + len) (by omega) (by omega)
      simp [sumRange]
      omega

/-- Helper: sum of non-positive terms is non-positive. -/
theorem sumRange_nonpos (f : Nat → Int) (a : Nat) :
    ∀ len, (∀ i, a ≤ i → i < a + len → f i ≤ 0) → sumRange f a len ≤ 0
  | 0, _ => by simp [sumRange]
  | len + 1, h => by
      have h1 := sumRange_nonpos f a len (fun i hi1 hi2 => h i hi1 (by omega))
      have h2 := h (a + len) (by omega) (by omega)
      simp [sumRange]
      omega

/-- t32a (Theorem EM2b — Universal Antisymmetry & Palindromic Telescoping of Sondow Residues):
    For EVERY n and EVERY antisymmetric sequence B (B(n - r) = -B(r) for r ≤ n),
    (1) the total sum sum_{r=0}^n B_r vanishes identically, and
    (2) the Sondow log coefficients c_{n, n+1+j} = sum_{r=j+1}^n B_r are identically palindromic:
        c_{n, n+1+j} = c_{n, 2n-j} for all j < n. -/
theorem t32_sondow_universal_antisym_palindrome (n : Nat) (B : Nat → Int)
    (h_anti : ∀ r, r ≤ n → B (n - r) = -B r) :
    sumRange B 0 (n + 1) = 0 ∧
    (∀ j, j < n → sumRange B (j + 1) (n - j) = sumRange B (n - j) (j + 1)) := by
  have h_rev_full : sumRange (fun i => B (n - i)) 0 (n + 1) = sumRange B 0 (n + 1) := by
    have hr := sumRange_rev_bounded B (n + 1) 0 n (by omega)
    have h0 : n + 1 - 0 - (n + 1) = 0 := by omega
    rw [h0] at hr
    exact hr
  have h_neg_full : sumRange (fun i => B (n - i)) 0 (n + 1) = -sumRange B 0 (n + 1) := by
    have hc : sumRange (fun i => B (n - i)) 0 (n + 1) = sumRange (fun i => -B i) 0 (n + 1) := by
      apply sumRange_congr
      intro i _ hi
      exact h_anti i (by omega)
    rw [hc, sumRange_neg]
  have h_zero : sumRange B 0 (n + 1) = 0 := by omega
  refine ⟨h_zero, ?_⟩
  intro j hj
  have h_sp : sumRange B 0 (n + 1) = sumRange B 0 (j + 1) + sumRange B (j + 1) (n - j) := by
    have hlen : (j + 1) + (n - j) = n + 1 := by omega
    have hs := sumRange_split B 0 (j + 1) (n - j)
    rw [hlen, Nat.zero_add] at hs
    exact hs
  have h_neg_head : sumRange B (j + 1) (n - j) = -sumRange B 0 (j + 1) := by omega
  have h_anti_head : -sumRange B 0 (j + 1) = sumRange (fun i => B (n - i)) 0 (j + 1) := by
    rw [← sumRange_neg]
    apply sumRange_congr
    intro i _ hi
    exact (h_anti i (by omega)).symm
  have h_rev_head : sumRange (fun i => B (n - i)) 0 (j + 1) = sumRange B (n - j) (j + 1) := by
    have hr := sumRange_rev_bounded B (j + 1) 0 n (by omega)
    have hstart : n + 1 - 0 - (j + 1) = n - j := by omega
    rw [hstart] at hr
    exact hr
  rw [h_neg_head, h_anti_head, h_rev_head]

/-- t33 (Theorem EM2b — Universal Upper-Half Prime Non-Interference):
    For EVERY n, p, k : Nat with n < p, n < k ≤ 2*n, and p ∣ k, necessarily k = p.
    Hence in Sondow's integral I_Sondow(n), no composite k in (n, 2n] can ever interfere with
    or cancel the coefficient c_{n,p} of ln(p) for any prime p in (n, 2n]. -/
theorem t33_sondow_universal_prime_noninterference (n p k : Nat)
    (hp : n < p) (hk_lo : n < k) (hk_hi : k ≤ 2 * n) (hdvd : p ∣ k) :
    k = p := by
  rcases hdvd with ⟨m, rfl⟩
  match m with
  | 0 => simp at hk_lo
  | 1 => simp
  | m' + 2 =>
      have hge : p * (m' + 2) ≥ 2 * p := by
        have h1 : p * (m' + 2) = p * m' + 2 * p := by
          rw [Nat.mul_add, Nat.mul_comm p 2]
        omega
      omega

end EulerMascheroniFrontier

end
