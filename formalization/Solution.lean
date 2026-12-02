module

public import MorpheusMathlib.Paper15PC8

/-!
# Palomar Proved Solution — Paper #15 (`PC-VIII`, `hexagon:2612.00249`)

Discharges all `22/22` theorems advertised in `Challenge.lean` by delegating to
`MorpheusMathlib.Paper15PC8`, using only `[propext, Quot.sound, Classical.choice]`
with zero `sorry`, zero `sorryAx`, and zero `Lean.ofReduceBool`.
-/

@[expose] public section

namespace MorpheusPaper15

open Polynomial

def D_MAX : ℕ := 890007374

def D_MIN_R7 : ℕ := 883114509

def D_MIN_PC7 : ℕ := 883130516

noncomputable def t2Cent {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2

def ghostA8Shadow (u : ℝ) : ℝ := u ^ 4 - 12 * u ^ 3 + 18 * u ^ 2 + 1

-- 1. Centered Minkowski Energy & Real-Analytic Hunter–Schur Laws (`thm:slicing`)

theorem t2Cent_eq_sum_sq_sub {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    t2Cent x = (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2 / (n : ℝ) :=
  MorpheusMathlib.Paper15PC8.t2Cent_eq_sum_sq_sub hn x

theorem t2Cent_translate_invariant {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (k : ℝ) :
    t2Cent (fun i => x i + k) = t2Cent x :=
  MorpheusMathlib.Paper15PC8.t2Cent_translate_invariant hn x k

theorem t2Cent_neg_invariant {n : ℕ} (x : Fin n → ℝ) :
    t2Cent (fun i => -x i) = t2Cent x :=
  MorpheusMathlib.Paper15PC8.t2Cent_neg_invariant x

theorem universal_laguerre_samuelson_real {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ)
    (hsum : ∑ i : Fin n, y i = 0) (j : Fin n) :
    (n : ℝ) * (y j) ^ 2 ≤ ((n : ℝ) - 1) * ∑ i : Fin n, (y i) ^ 2 :=
  MorpheusMathlib.Paper15PC8.universal_laguerre_samuelson_real hn y hsum j

theorem universal_hankel_psd_real {n : ℕ} (y : Fin n → ℝ)
    (hsum : ∑ i : Fin n, y i = 0) :
    let S2 : ℝ := ∑ i : Fin n, (y i) ^ 2
    let S3 : ℝ := ∑ i : Fin n, (y i) ^ 3
    let S4 : ℝ := ∑ i : Fin n, (y i) ^ 4
    0 ≤ (n : ℝ) * S2 * ((n : ℝ) * S2 * S4 - (n : ℝ) * S3 ^ 2 - S2 ^ 3) :=
  MorpheusMathlib.Paper15PC8.universal_hankel_psd_real y hsum

theorem deg8_amgm_constant_term_real (x : Fin 8 → ℝ) :
    |∏ i : Fin 8, x i| ≤ ((∑ i : Fin 8, (x i) ^ 2) / 8) ^ 4 :=
  MorpheusMathlib.Paper15PC8.deg8_amgm_constant_term_real x

theorem e6_e7_real_hunter_ceilings :
    (64 * (D_MAX : ℝ) / 21) ^ ((1 : ℝ) / 6) < (262 : ℝ) / 7 ∧
    (8 * (D_MAX : ℝ)) ^ ((1 : ℝ) / 7) < (205 : ℝ) / 8 ∧
    (8 * (D_MAX : ℝ)) ^ ((1 : ℝ) / 7) < (207 : ℝ) / 8 :=
  MorpheusMathlib.Paper15PC8.e6_e7_real_hunter_ceilings

-- 2. Zero-Index Tables & Real 2-Inert Scaling (`prop:luts`)

theorem two_inert_scaling_real {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (c : ℝ) :
    t2Cent (fun i => c + 2 * y i) = 4 * t2Cent y :=
  MorpheusMathlib.Paper15PC8.two_inert_scaling_real hn y c

theorem no_int_div_of_no_zmod_root (p : ℕ) (f : Polynomial ℤ)
    (hno : ∀ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0) (n : ℤ) :
    ¬ ((p : ℤ) ∣ f.eval n) :=
  MorpheusMathlib.Paper15PC8.no_int_div_of_no_zmod_root p f hno n

-- 3. Literal Real-Analytic Zero-Transcendental Euler Bound (`lem:euler`)

theorem algebraic_euler_bound_real (p : ℕ) (hp : 2 ≤ p) :
    (1 - (1 : ℝ) / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) < 1 - (2 : ℝ) / (3 * (p : ℝ) ^ 2) :=
  MorpheusMathlib.Paper15PC8.algebraic_euler_bound_real p hp

-- 4. Track A Degree-7 `E_6` Polynomial & Prime Rigidity (`thm:agl3`)

theorem not_irreducible_of_mul_pos_deg {g h : Polynomial ℤ}
    (hg : 0 < g.natDegree) (hh : 0 < h.natDegree) :
    ¬ Irreducible (g * h) :=
  MorpheusMathlib.Paper15PC8.not_irreducible_of_mul_pos_deg hg hh

theorem deg7_hit2_not_irreducible :
    ¬ Irreducible
      ((X ^ 7 - X ^ 6 - 16 * X ^ 5 + 15 * X ^ 4 + 60 * X ^ 3 - 52 * X ^ 2 - 38 * X + C 7) :
        Polynomial ℤ) :=
  MorpheusMathlib.Paper15PC8.deg7_hit2_not_irreducible

theorem deg7_hit6_not_irreducible :
    ¬ Irreducible
      ((X ^ 7 - 3 * X ^ 6 - 12 * X ^ 5 + 38 * X ^ 4 - 4 * X ^ 3 - 31 * X ^ 2 + 6 * X + C 4) :
        Polynomial ℤ) :=
  MorpheusMathlib.Paper15PC8.deg7_hit6_not_irreducible

theorem deg7_f29737_mod13_and_a7_obstruction :
    ((X ^ 7 - 2 * X ^ 6 - 15 * X ^ 5 + 18 * X ^ 4 + 49 * X ^ 3 + 2 * X ^ 2 - 29 * X - C 11 :
        Polynomial ℤ).map (Int.castRingHom (ZMod 13))) =
      (X - C 1) * (X - C 4) * (X ^ 5 + 3 * X ^ 4 + 9 * X ^ 3 + 12 * X ^ 2 + 8 * X + C 7) ∧
    ¬ (5 ∣ 168) ∧
    (5 ∣ Fintype.card (alternatingGroup (Fin 7))) :=
  MorpheusMathlib.Paper15PC8.deg7_f29737_mod13_and_a7_obstruction

theorem m13_nat_prime_and_semiprime_rigidity :
    Nat.Prime 29723 ∧ Nat.Prime 29741 ∧ Nat.Prime 29753 ∧
    Nat.Prime 29759 ∧ Nat.Prime 29761 ∧ Nat.Prime 29789 ∧
    (29719 = 113 * 263 ∧ Nat.Prime 113 ∧ Nat.Prime 263) ∧
    (29737 = 131 * 227 ∧ Nat.Prime 131 ∧ Nat.Prime 227) ∧
    (29747 = 151 * 197 ∧ Nat.Prime 151 ∧ Nat.Prime 197) ∧
    (29749 = 71 * 419 ∧ Nat.Prime 71 ∧ Nat.Prime 419) ∧
    (29773 = 19 * 1567 ∧ Nat.Prime 19 ∧ Nat.Prime 1567) ∧
    (29779 = 97 * 307 ∧ Nat.Prime 97 ∧ Nat.Prime 307) ∧
    (29797 = 83 * 359 ∧ Nat.Prime 83 ∧ Nat.Prime 359) ∧
    1567 ^ 2 < 20134393 :=
  MorpheusMathlib.Paper15PC8.m13_nat_prime_and_semiprime_rigidity

-- 5. Track B Degree-8 `E_7` Closure & Even-Octic Imprimitivity (`thm:complete-50of50`, `cor:pure-arith`)

theorem sq115_hit4_not_irreducible :
    ¬ Irreducible
      ((X ^ 8 - 2 * X ^ 7 - 11 * X ^ 6 + 16 * X ^ 5 + 30 * X ^ 4 - 34 * X ^ 3 - 11 * X ^ 2 +
        8 * X + C 1) : Polynomial ℤ) :=
  MorpheusMathlib.Paper15PC8.sq115_hit4_not_irreducible

theorem even_octic_comp_symm {R : Type*} [CommRing R] (q : Polynomial R) (r : R) :
    (q.comp (X ^ 2)).eval (-r) = (q.comp (X ^ 2)).eval r :=
  MorpheusMathlib.Paper15PC8.even_octic_comp_symm q r

theorem track1_and_track2_round2_gap_ratios :
    (14165877872 : ℝ) / (D_MAX : ℝ) > 15.91 ∧
    (56547121408 : ℝ) / (D_MAX : ℝ) > 63.53 ∧
    (43330169281 : ℝ) / (D_MAX : ℝ) > 48.68 :=
  MorpheusMathlib.Paper15PC8.track1_and_track2_round2_gap_ratios

-- 6. Preserved Negatives `NEG-M51` & `NEG-M52` over `ℝ` (`thm:neg-m51-m52`)

theorem neg_m51_ghostA8_shadow_pos_le_three_halves (u : ℝ) (hu : u ≤ 3 / 2) :
    1 ≤ ghostA8Shadow u :=
  MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_shadow_pos_le_three_halves u hu

theorem neg_m51_ghostA8_shadow_at_most_two_real_roots (u1 u2 u3 : ℝ)
    (h12 : u1 < u2) (h23 : u2 < u3)
    (hz1 : ghostA8Shadow u1 = 0) (hz2 : ghostA8Shadow u2 = 0) (hz3 : ghostA8Shadow u3 = 0) :
    False :=
  MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_shadow_at_most_two_real_roots u1 u2 u3 h12 h23 hz1 hz2 hz3

theorem neg_m51_ghostA8_not_five_distinct_real_roots (x1 x2 x3 x4 x5 : ℝ)
    (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5)
    (hz1 : ghostA8Shadow (x1 ^ 2) = 0) (hz2 : ghostA8Shadow (x2 ^ 2) = 0)
    (hz3 : ghostA8Shadow (x3 ^ 2) = 0) (hz4 : ghostA8Shadow (x4 ^ 2) = 0)
    (hz5 : ghostA8Shadow (x5 ^ 2) = 0) :
    False :=
  MorpheusMathlib.Paper15PC8.neg_m51_ghostA8_not_five_distinct_real_roots x1 x2 x3 x4 x5
    h12 h23 h34 h45 hz1 hz2 hz3 hz4 hz5

-- 7. Grand `50/50` Closure Partition & Canonical Group Orders (`thm:grand`)

theorem grand_50of50_partition_and_group_orders :
    (43 + 2 + 2 + 1 + 2 : ℕ) = 50 ∧
    8 * 168 = 1344 ∧
    Fintype.card (alternatingGroup (Fin 8)) = 20160 ∧
    Fintype.card (Equiv.Perm (Fin 8)) = 40320 ∧
    D_MIN_R7 < D_MIN_PC7 ∧
    D_MIN_PC7 < D_MAX ∧
    D_MAX < 14165877872 ∧
    (14165877872 : ℕ) < 43330169281 ∧
    (43330169281 : ℕ) < 56547121408 :=
  MorpheusMathlib.Paper15PC8.grand_50of50_partition_and_group_orders

end MorpheusPaper15

end
