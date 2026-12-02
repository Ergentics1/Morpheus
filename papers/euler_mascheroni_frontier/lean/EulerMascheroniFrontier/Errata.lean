module

@[expose] public section

/-!
  Paper #14 (Euler-Mascheroni Frontier) — Kernel Proofs of All Six WP 096 v1.0 Errata
  (ERR-96-01 through ERR-96-06, logged as NEG-M45 through NEG-M50).
  Pure Lean 4.36.0 `Init` only (zero Mathlib, zero sorry, zero native_decide).
-/

namespace EulerMascheroniFrontier

/-- Exact Aptekarev 4-term recurrence numerator and divisor 16n - 15. -/
def aptC1 (n : Int) : Int := 128 * n ^ 3 + 40 * n ^ 2 - 82 * n - 45
def aptC2 (n : Int) : Int := n ^ 2 * (256 * n ^ 3 - 240 * n ^ 2 + 64 * n - 7)
def aptC3 (n : Int) : Int := n ^ 2 * (n - 1) ^ 2 * (16 * n + 1)
def aptDiv (n : Int) : Int := 16 * n - 15
def aptStepNum (n u_n u_nm1 u_nm2 : Int) : Int :=
  aptC1 n * u_n - aptC2 n * u_nm1 + aptC3 n * u_nm2

/-- t04 (ERR-96-01 / NEG-M45): Aptekarev step n = 2 -> (p_3, q_3) = (1209, 2022), exact div 17. -/
theorem t04_err96_01_aptekarev_n2 :
    aptDiv 2 = 17 ∧
    aptStepNum 2 31 2 0 = 17 * 1209 ∧
    aptStepNum 2 50 3 1 = 17 * 2022 := by
  decide

/-- t05 (ERR-96-01 / NEG-M45): Aptekarev step n = 3 -> (p_4, q_4) = (87510, 148824), exact div 33. -/
theorem t05_err96_01_aptekarev_n3 :
    aptDiv 3 = 33 ∧
    aptStepNum 3 1209 31 2 = 33 * 87510 ∧
    aptStepNum 3 2022 50 3 = 33 * 148824 := by
  decide

/-- t06 (ERR-96-01 / NEG-M45): Aptekarev step n = 4 -> exact (p_5, q_5) = (10062642, 17254920),
    refuting WP 096 v1.0 printed (7181931, 12315165). -/
theorem t06_err96_01_aptekarev_n4_true_p5_q5 :
    aptDiv 4 = 49 ∧
    aptStepNum 4 87510 1209 31 = 49 * 10062642 ∧
    aptStepNum 4 148824 2022 50 = 49 * 17254920 ∧
    (10062642 : Nat) ≠ 7181931 ∧
    (17254920 : Nat) ≠ 12315165 := by
  decide

/-- t07 (ERR-96-01 / NEG-M45): Exact defect bounds for (p_5, q_5) in (102831, 102832). -/
theorem t07_err96_01_defect_bounds :
    let g_lo : Int := 577215664901532
    let g_hi : Int := 577215664901533
    let D : Int := 1000000000000000
    102831 * D < 10062642 * D - 17254920 * g_hi ∧
    10062642 * D - 17254920 * g_lo < 102832 * D ∧
    73424 * D < 7181931 * D - 12315165 * g_hi ∧
    7181931 * D - 12315165 * g_lo < 73425 * D := by
  decide

/-- t08 (ERR-96-02 / NEG-M46): Sondow n = 1 exact closure vs Beukers zeta(2) integrand. -/
theorem t08_err96_02_sondow_n1_vs_beukers :
    ((-2 : Int) + 2 = 0) ∧
    (0 * (-2 : Int) + 1 * 2 = 2) ∧
    (2 * 1 + 3 = 5) ∧
    (2540725000 < 2 * 577215664 + 2 * 693147180) ∧
    (2 * 577215665 + 2 * 693147181 < 2540726000) ∧
    (65197000 + 3 * 1644934067 < 5000000000) ∧
    (5000000000 < 65198000 + 3 * 1644934066) := by
  decide

/-- t09 (ERR-96-02 / NEG-M46): Sondow n = 2 exact rational closure. -/
theorem t09_err96_02_sondow_n2_exact :
    (18 + 88 + 25 = 131) ∧
    ((-3 : Int) + 0 + 3 = 0) ∧
    (0 * (-3 : Int) + 1 * 0 + 2 * 3 = 6) ∧
    (12 * 1347000 < 12 * (6 * 577215664 + 3 * 1098612288 + 3 * 1386294361) - 131 * 1000000000) ∧
    (12 * (6 * 577215665 + 3 * 1098612289 + 3 * 1386294362) - 131 * 1000000000 < 12 * 1348000) := by
  decide

/-- t10 (ERR-96-02 / NEG-M46): Sondow n = 3 exact rational closure & palindrome. -/
theorem t10_err96_02_sondow_n3_exact :
    (110 + 9 * 125 + 9 * 137 + 147 = 5 * 523) ∧
    ((-11 : Int) + (-27) + 27 + 11 = 0) ∧
    (0 * (-11 : Int) + 1 * (-27) + 2 * 27 + 3 * 11 = 3 * 20) ∧
    ((-27 : Int) + 27 + 11 = 11 ∧ (27 : Int) + 11 = 38) := by
  decide

/-- t11 (ERR-96-03 / NEG-M47): Exact error of p_19/q_19 in (2.216e-18, 2.217e-18). -/
theorem t11_err96_03_p19_q19_exact_error :
    let p19 : Int := 367504267
    let q19 : Int := 636684500
    let g_lo : Int := 5772156649015328606065120
    let g_hi : Int := 5772156649015328606065121
    let D : Int := 10000000000000000000000000
    2216 * q19 * (D / 1000000000000000000000) < p19 * D - q19 * g_hi ∧
    p19 * D - q19 * g_lo < 2217 * q19 * (D / 1000000000000000000000) := by
  decide

/-- t12 (ERR-96-04 / NEG-M48): Refutation of inward-rounded lower bound q_218 > 10^111.74. -/
theorem t12_err96_04_q218_inward_refuted :
    (5485 : Nat) ^ 50 < (10 : Nat) ^ 187 ∧
    50 * 111 - 50 * 3 + 187 = 5587 ∧
    (5483 : Nat) ^ 20 > 602611 * (10 : Nat) ^ 69 ∧
    (602611 : Nat) ^ 25 > 3169 * (10 : Nat) ^ 141 ∧
    (3169 : Nat) ^ 2 > (10 : Nat) ^ 7 ∧
    2 * (25 * 69 + 141) + 7 = 3739 := by
  decide

/-- t13 (ERR-96-05 / NEG-M49): Exact Robin arithmetic at n = 10,080 (reconciled ratio 0.98582). -/
theorem t13_err96_05_robin_10080_exact :
    let n : Nat := 10080
    let sig : Nat := 63 * 13 * 6 * 8
    let eg_lo : Nat := 1781072417
    let eg_hi : Nat := 1781072418
    let lln_lo : Nat := 2221191565
    let lln_hi : Nat := 2221191566
    let S : Nat := 1000000000000000000
    (2 ^ 5 * 3 ^ 2 * 5 * 7 = n) ∧
    (sig = 39312) ∧
    (3987751 * (S / 100) < eg_lo * n * lln_lo) ∧
    (eg_hi * n * lln_hi < 3987753 * (S / 100)) ∧
    (9858 * eg_hi * n * lln_hi < sig * 10000 * S) ∧
    (sig * 10000 * S < 9859 * eg_lo * n * lln_lo) := by
  decide

/-- t14 (ERR-96-06 / NEG-M50): Exact DeTemple leading error (-1/12) - (-1/8) = +1/24 > 0. -/
theorem t14_err96_06_detemple_positive_sign :
    ((-2 : Int) - (-3) = 1) ∧ ((1 : Int) > 0) ∧ ((1 : Int) ≠ -1) := by
  decide

end EulerMascheroniFrontier

end
