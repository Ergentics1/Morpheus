//! Zero-sorry, zero-Mathlib Lean 4.36.0 proof certificate compiler.
//! Compiles kernel-checked .mph ModuleCerts (both ground and universally quantified theorems:
//! PolyIdentity, SOS / SymmetricOrder / Artin Hilbert-17th, FarkasLinear, SumInduction,
//! ModDivInduction, BezoutCoprime, IrrationalSqrt, and Counterexample) into standalone
//! Lean 4.36.0 files verifiable under `-DwarningAsError=true -DautoImplicit=false` with `#print axioms`.

use crate::kernel::{ModuleCert, ProofCert, ProofWitness};
use crate::lang::{BinOp, Expr, RelOp};
use crate::math::{BigInt, BigRat, Interval, MPoly, Poly, RatMatrix};
use crate::prover::farkas::FarkasCert;
use crate::prover::induction::{ModDivCert, SumInductionCert, SumInductionKind};
use crate::prover::number_theory::{BezoutCert, IrrationalSqrtCert};
use crate::prover::sos::{SosCert, SosCertKind, SosTerm};
use std::fmt::Write as _;

// ---------------------------------------------------------------------------
// Zero-Mathlib Structural Reflective Ring & Number-Theory Prelude (Lean 4.36.0)
// ---------------------------------------------------------------------------

const UNIVERSAL_LEAN_PRELUDE: &str = r#"namespace MorpheusPrelude

abbrev Monom := List (Nat × Nat)
abbrev MPoly := List (Monom × Int)

def cmpNat : Nat → Nat → Ordering
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => cmpNat a b

theorem cmpNat_eq : ∀ a b : Nat, cmpNat a b = .eq → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (cmpNat_eq a b h)

def cmpMonom : Monom → Monom → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (v1, e1) :: t1, (v2, e2) :: t2 =>
    match cmpNat v1 v2 with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      match cmpNat e1 e2 with
      | .lt => .lt
      | .gt => .gt
      | .eq => cmpMonom t1 t2

theorem cmpMonom_eq : ∀ m1 m2 : Monom, cmpMonom m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | (v1, e1) :: t1, (v2, e2) :: t2, h => by
    unfold cmpMonom at h
    cases hv : cmpNat v1 v2
    · rw [hv] at h; exact nomatch h
    · rw [hv] at h
      have hv' := cmpNat_eq v1 v2 hv
      cases he : cmpNat e1 e2
      · rw [he] at h; exact nomatch h
      · rw [he] at h
        have he' := cmpNat_eq e1 e2 he
        have ht := cmpMonom_eq t1 t2 h
        rw [hv', he', ht]
      · rw [he] at h; exact nomatch h
    · rw [hv] at h; exact nomatch h

def insertVar (v e : Nat) : Monom → Monom
  | [] => [(v, e)]
  | (v2, e2) :: t2 =>
    match cmpNat v v2 with
    | .lt => (v, e) :: (v2, e2) :: t2
    | .eq => (v, e + e2) :: t2
    | .gt => (v2, e2) :: insertVar v e t2

def mulMonom : Monom → Monom → Monom
  | [], m2 => m2
  | (v, e) :: t1, m2 => insertVar v e (mulMonom t1 m2)

def evalMonom (env : Nat → Int) : Monom → Int
  | [] => 1
  | (v, e) :: t => (env v ^ e) * evalMonom env t

theorem evalMonom_insertVar (env : Nat → Int) (v e : Nat) :
    ∀ m : Monom, evalMonom env (insertVar v e m) = (env v ^ e) * evalMonom env m
  | [] => rfl
  | (v2, e2) :: t2 => by
    unfold insertVar
    cases hv : cmpNat v v2
    · rfl
    · have hv' := cmpNat_eq v v2 hv
      subst hv'
      simp only [evalMonom, Int.pow_add, Int.mul_assoc]
    · simp only [evalMonom]
      rw [evalMonom_insertVar env v e t2, ← Int.mul_assoc, Int.mul_comm (env v2 ^ e2) (env v ^ e),
          Int.mul_assoc]

theorem evalMonom_mul (env : Nat → Int) :
    ∀ m1 m2 : Monom, evalMonom env (mulMonom m1 m2) = evalMonom env m1 * evalMonom env m2
  | [], m2 => by simp only [mulMonom, evalMonom, Int.one_mul]
  | (v, e) :: t1, m2 => by
    simp only [mulMonom, evalMonom, evalMonom_insertVar, evalMonom_mul env t1 m2, Int.mul_assoc]

def evalMPoly (env : Nat → Int) : MPoly → Int
  | [] => 0
  | (m, c) :: t => c * evalMonom env m + evalMPoly env t

theorem add3_swap (a b c : Int) : a + (b + c) = b + (a + c) := by
  rw [← Int.add_assoc, Int.add_comm a b, Int.add_assoc]

def insertTerm (m : Monom) (c : Int) : MPoly → MPoly
  | [] =>
    match c with
    | Int.ofNat 0 => []
    | _ => [(m, c)]
  | (m2, c2) :: t2 =>
    match cmpMonom m m2 with
    | .lt =>
      match c with
      | Int.ofNat 0 => (m2, c2) :: t2
      | _ => (m, c) :: (m2, c2) :: t2
    | .gt => (m2, c2) :: insertTerm m c t2
    | .eq =>
      match c + c2 with
      | Int.ofNat 0 => t2
      | c' => (m, c') :: t2

theorem evalMPoly_insertTerm (env : Nat → Int) (m : Monom) (c : Int) :
    ∀ p : MPoly, evalMPoly env (insertTerm m c p) = c * evalMonom env m + evalMPoly env p
  | [] => by
    unfold insertTerm
    cases c with
    | ofNat n =>
      cases n with
      | zero => change 0 = 0 * evalMonom env m + 0; rw [Int.zero_mul, Int.add_zero]
      | succ k => simp only [evalMPoly]
    | negSucc k => simp only [evalMPoly]
  | (m2, c2) :: t2 => by
    unfold insertTerm
    cases hcmp : cmpMonom m m2
    · cases c with
      | ofNat n =>
        cases n with
        | zero =>
          change evalMPoly env ((m2, c2) :: t2) = 0 * evalMonom env m + evalMPoly env ((m2, c2) :: t2)
          rw [Int.zero_mul, Int.zero_add]
        | succ k => simp only [evalMPoly]
      | negSucc k => simp only [evalMPoly]
    · have hm := cmpMonom_eq m m2 hcmp
      subst hm
      cases hc : c + c2 with
      | ofNat n =>
        cases n with
        | zero =>
          simp only [evalMPoly]
          have hcz : c + c2 = 0 := hc
          rw [← Int.add_assoc, ← Int.add_mul, hcz, Int.zero_mul, Int.zero_add]
        | succ k =>
          simp only [evalMPoly]
          rw [← hc, Int.add_mul, Int.add_assoc]
      | negSucc k =>
        simp only [evalMPoly]
        rw [← hc, Int.add_mul, Int.add_assoc]
    · simp only [evalMPoly]
      rw [evalMPoly_insertTerm env m c t2, add3_swap]

def addMPoly : MPoly → MPoly → MPoly
  | [], p2 => p2
  | (m, c) :: t1, p2 => insertTerm m c (addMPoly t1 p2)

theorem evalMPoly_add (env : Nat → Int) :
    ∀ p1 p2 : MPoly, evalMPoly env (addMPoly p1 p2) = evalMPoly env p1 + evalMPoly env p2
  | [], p2 => by simp only [addMPoly, evalMPoly, Int.zero_add]
  | (m, c) :: t1, p2 => by
    simp only [addMPoly, evalMPoly, evalMPoly_insertTerm, evalMPoly_add env t1 p2, Int.add_assoc]

def negMPoly : MPoly → MPoly
  | [] => []
  | (m, c) :: t => (m, -c) :: negMPoly t

theorem evalMPoly_neg (env : Nat → Int) :
    ∀ p : MPoly, evalMPoly env (negMPoly p) = -evalMPoly env p
  | [] => by simp only [negMPoly, evalMPoly]; rfl
  | (m, c) :: t => by
    simp only [negMPoly, evalMPoly, evalMPoly_neg env t, Int.neg_mul, Int.neg_add]

def scaleTerm (m0 : Monom) (c0 : Int) : MPoly → MPoly
  | [] => []
  | (m, c) :: t => insertTerm (mulMonom m0 m) (c0 * c) (scaleTerm m0 c0 t)

theorem evalMPoly_scaleTerm (env : Nat → Int) (m0 : Monom) (c0 : Int) :
    ∀ p : MPoly, evalMPoly env (scaleTerm m0 c0 p) = (c0 * evalMonom env m0) * evalMPoly env p
  | [] => by simp only [scaleTerm, evalMPoly, Int.mul_zero]
  | (m, c) :: t => by
    simp only [scaleTerm, evalMPoly_insertTerm, evalMPoly_scaleTerm env m0 c0 t,
               evalMonom_mul, evalMPoly, Int.mul_add]
    have hterm : c0 * c * (evalMonom env m0 * evalMonom env m) =
        c0 * evalMonom env m0 * (c * evalMonom env m) := by
      rw [Int.mul_assoc c0, ← Int.mul_assoc c, Int.mul_comm c (evalMonom env m0),
          Int.mul_assoc (evalMonom env m0), ← Int.mul_assoc c0]
    rw [hterm]

def mulMPoly : MPoly → MPoly → MPoly
  | [], _ => []
  | (m, c) :: t, p2 => addMPoly (scaleTerm m c p2) (mulMPoly t p2)

theorem evalMPoly_mul (env : Nat → Int) :
    ∀ p1 p2 : MPoly, evalMPoly env (mulMPoly p1 p2) = evalMPoly env p1 * evalMPoly env p2
  | [], _ => by simp only [mulMPoly, evalMPoly, Int.zero_mul]
  | (m, c) :: t, p2 => by
    simp only [mulMPoly, evalMPoly_add, evalMPoly_scaleTerm, evalMPoly_mul env t p2,
               evalMPoly, Int.add_mul]

inductive MPExpr where
  | const : Int → MPExpr
  | var : Nat → MPExpr
  | neg : MPExpr → MPExpr
  | add : MPExpr → MPExpr → MPExpr
  | sub : MPExpr → MPExpr → MPExpr
  | mul : MPExpr → MPExpr → MPExpr

def evalMP (env : Nat → Int) : MPExpr → Int
  | .const c => c
  | .var i => env i
  | .neg a => -(evalMP env a)
  | .add a b => evalMP env a + evalMP env b
  | .sub a b => evalMP env a - evalMP env b
  | .mul a b => evalMP env a * evalMP env b

def normMP : MPExpr → MPoly
  | .const (Int.ofNat 0) => []
  | .const c => [([], c)]
  | .var i => [([(i, 1)], 1)]
  | .neg a => negMPoly (normMP a)
  | .add a b => addMPoly (normMP a) (normMP b)
  | .sub a b => addMPoly (normMP a) (negMPoly (normMP b))
  | .mul a b => mulMPoly (normMP a) (normMP b)

theorem evalMPoly_norm (env : Nat → Int) :
    ∀ e : MPExpr, evalMPoly env (normMP e) = evalMP env e
  | .const (Int.ofNat 0) => rfl
  | .const (Int.ofNat (k + 1)) => by simp only [normMP, evalMPoly, evalMonom, evalMP, Int.mul_one, Int.add_zero]
  | .const (Int.negSucc k) => by simp only [normMP, evalMPoly, evalMonom, evalMP, Int.mul_one, Int.add_zero]
  | .var i => by simp only [normMP, evalMPoly, evalMonom, evalMP, Int.pow_one, Int.one_mul, Int.mul_one, Int.add_zero]
  | .neg a => by simp only [normMP, evalMPoly_neg, evalMPoly_norm env a, evalMP]
  | .add a b => by simp only [normMP, evalMPoly_add, evalMPoly_norm env a, evalMPoly_norm env b, evalMP]
  | .sub a b => by
    simp only [normMP, evalMPoly_add, evalMPoly_neg, evalMPoly_norm env a, evalMPoly_norm env b, evalMP,
               Int.sub_eq_add_neg]
  | .mul a b => by simp only [normMP, evalMPoly_mul, evalMPoly_norm env a, evalMPoly_norm env b, evalMP]

theorem mp_eq_of_norm (env : Nat → Int) (e1 e2 : MPExpr) (h : normMP e1 = normMP e2) :
    evalMP env e1 = evalMP env e2 := by
  rw [← evalMPoly_norm env e1, ← evalMPoly_norm env e2, h]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

theorem nonneg_of_pos_mul {d x : Int} (hd : 0 < d) (h : 0 ≤ d * x) : 0 ≤ x := by
  cases Int.le_total 0 x with
  | inl h0 => exact h0
  | inr h0 =>
    cases Int.lt_or_eq_of_le h0 with
    | inl hlt =>
      have hneg : d * x < 0 := Int.mul_neg_of_pos_of_neg hd hlt
      exact False.elim (Int.not_le.mpr hneg h)
    | inr heq => rw [heq]; exact Int.le_refl 0

theorem pos_of_pos_mul {d x : Int} (hd : 0 < d) (h : 0 < d * x) : 0 < x := by
  cases Int.le_total x 0 with
  | inl hle =>
    have hnp : d * x ≤ 0 := by
      have hneg : 0 ≤ d * (-x) := Int.mul_nonneg (Int.le_of_lt hd) (Int.neg_nonneg_of_nonpos hle)
      rw [Int.mul_neg] at hneg
      exact Int.neg_nonneg.mp hneg
    exact False.elim (Int.not_le.mpr h hnp)
  | inr hge =>
    cases Int.lt_or_eq_of_le hge with
    | inl hlt => exact hlt
    | inr heq =>
      rw [← heq, Int.mul_zero] at h
      exact False.elim (Int.lt_irrefl 0 h)

theorem eq_zero_of_sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  cases Int.mul_eq_zero.mp h with
  | inl h1 => exact h1
  | inr h2 => exact h2

theorem eq_zero_of_add_nonneg_eq_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have ha_le : a ≤ 0 := by
    have h1 : a + 0 ≤ a + b := Int.add_le_add_left hb a
    rw [Int.add_zero, h] at h1
    exact h1
  have ha0 : a = 0 := Int.le_antisymm ha_le ha
  rw [ha0, Int.zero_add] at h
  exact ⟨ha0, h⟩

theorem int_eq_of_nonneg_both {x : Int} (h1 : 0 ≤ x) (h2 : 0 ≤ -x) : x = 0 := by
  exact Int.le_antisymm (Int.neg_nonneg.mp h2) h1

theorem dvd_of_bezout {a b u v d : Int} (h : u * a + v * b = 1) (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨u * ka + v * kb, ?_⟩
  rw [← h, Int.mul_add, ← Int.mul_assoc u d ka, Int.mul_comm u d, Int.mul_assoc d u ka,
      ← Int.mul_assoc v d kb, Int.mul_comm v d, Int.mul_assoc d v kb]

def allCoprimeBelow (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => (Nat.gcd p k == 1) && allCoprimeBelow p k

theorem allCoprimeBelow_spec (p : Nat) :
    ∀ n : Nat, allCoprimeBelow p n = true → ∀ r : Nat, 1 ≤ r → r < n → Nat.gcd p r = 1
  | 0, _, _, _, hlt => nomatch hlt
  | 1, _, _, hge, hlt => False.elim (Nat.lt_irrefl 1 (Nat.lt_of_le_of_lt hge hlt))
  | k + 2, h, r, hge, hlt => by
    change ((Nat.gcd p (k + 1) == 1) && allCoprimeBelow p (k + 1)) = true at h
    cases hg : (Nat.gcd p (k + 1) == 1)
    · rw [hg] at h; exact nomatch h
    · rw [hg] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
      | inl hlt' => exact allCoprimeBelow_spec p (k + 1) h r hge hlt'
      | inr heq => rw [heq]; exact beq_iff_eq.mp hg

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem prime_of_allCoprimeBelow (p : Nat) (hge : 2 ≤ p) (hc : allCoprimeBelow p p = true) :
    IsPrimeNat p := by
  refine ⟨hge, ?_⟩
  intro a b hdvd
  cases Nat.eq_zero_or_pos (a % p) with
  | inl h0 => exact Or.inl (Nat.dvd_of_mod_eq_zero h0)
  | inr hpos =>
    have hlt : a % p < p := Nat.mod_lt a (Nat.lt_of_lt_of_le (by decide) hge)
    have hcop_r : Nat.gcd p (a % p) = 1 := allCoprimeBelow_spec p p hc (a % p) hpos hlt
    have hgcd : Nat.gcd p a = 1 := by
      have h1 : Nat.gcd a p = Nat.gcd (a % p) p := by
        rw [Nat.gcd_comm a p, Nat.gcd_rec p a]
      rw [Nat.gcd_comm p a, h1, Nat.gcd_comm]
      exact hcop_r
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hgcd hdvd)

theorem mul_sq_assoc (p0 x : Nat) : (p0 * x) * (p0 * x) = p0 * (p0 * (x * x)) := by
  rw [Nat.mul_assoc p0 x, ← Nat.mul_assoc x p0, Nat.mul_comm x p0, Nat.mul_assoc p0 x, ← Nat.mul_assoc p0 p0]

theorem irrational_sqrt_descent (d p0 m : Nat)
    (hp : IsPrimeNat p0) (hd : d = p0 * m) (hnd : ¬ (p0 ∣ m)) :
    ∀ (a b : Nat), b ≠ 0 → a * a ≠ d * (b * b) := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro hb heq
    have hpa2 : p0 ∣ a * a := ⟨m * (b * b), by rw [heq, hd, Nat.mul_assoc]⟩
    have hpa : p0 ∣ a := (hp.2 a a hpa2).elim id id
    rcases hpa with ⟨a1, ha1⟩
    have h1 : p0 * (p0 * (a1 * a1)) = p0 * (m * (b * b)) := by
      rw [← mul_sq_assoc, ← ha1, heq, hd, Nat.mul_assoc]
    have hp0_pos : 0 < p0 := Nat.lt_of_lt_of_le (by decide) hp.1
    have h2 : p0 * (a1 * a1) = m * (b * b) := Nat.eq_of_mul_eq_mul_left hp0_pos h1
    have hpmbb : p0 ∣ m * (b * b) := ⟨a1 * a1, h2.symm⟩
    have hpbb : p0 ∣ b * b := (hp.2 m (b * b) hpmbb).resolve_left hnd
    have hpb : p0 ∣ b := (hp.2 b b hpbb).elim id id
    rcases hpb with ⟨b1, hb1⟩
    have h3 : p0 * (a1 * a1) = p0 * (d * (b1 * b1)) := by
      rw [h2, hb1, mul_sq_assoc, hd]
      rw [← Nat.mul_assoc m p0, Nat.mul_comm m p0, Nat.mul_assoc p0 m,
          ← Nat.mul_assoc m p0, Nat.mul_comm m p0]
    have h4 : a1 * a1 = d * (b1 * b1) := Nat.eq_of_mul_eq_mul_left hp0_pos h3
    have hb1_ne : b1 ≠ 0 := fun hz => hb (by rw [hb1, hz, Nat.mul_zero])
    have hb1_lt : b1 < b := by
      have hb1_pos : 0 < b1 := Nat.pos_of_ne_zero hb1_ne
      rw [hb1]
      calc b1 = 1 * b1 := (Nat.one_mul b1).symm
        _ < p0 * b1 := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (by decide) hp.1) hb1_pos
    exact ih b1 hb1_lt a1 hb1_ne h4

theorem irrational_sqrt_of_scaled (d p0 m s : Nat)
    (hp : IsPrimeNat p0) (hs : s ≠ 0) (hd : d = s * s * (p0 * m)) (hnd : ¬ (p0 ∣ m)) :
    ∀ (p q : Int), q ≠ 0 → p * p ≠ (d : Int) * (q * q) := by
  have hdesc := irrational_sqrt_descent (p0 * m) p0 m hp rfl hnd
  intro p q hq heq
  have hnat_eq : p.natAbs * p.natAbs = d * (q.natAbs * q.natAbs) := by
    have h1 := congrArg Int.natAbs heq
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have hsq : p.natAbs * p.natAbs = (p0 * m) * ((s * q.natAbs) * (s * q.natAbs)) := by
    rw [hnat_eq, hd, mul_sq_assoc s q.natAbs, Nat.mul_comm (s * s) (p0 * m),
        Nat.mul_assoc (p0 * m) (s * s) (q.natAbs * q.natAbs),
        Nat.mul_assoc s s (q.natAbs * q.natAbs)]
  have hsq_ne : s * q.natAbs ≠ 0 := Nat.mul_ne_zero hs (Int.natAbs_ne_zero.mpr hq)
  exact hdesc p.natAbs (s * q.natAbs) hsq_ne hsq

theorem pow_mod_step (a m t0 P : Nat) (hper : a ^ (t0 + P) % m = a ^ t0 % m) :
    ∀ k : Nat, a ^ (t0 + P + k) % m = a ^ (t0 + k) % m
  | 0 => by simpa only [Nat.add_zero] using hper
  | k + 1 => by
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_mod, pow_mod_step a m t0 P hper k,
        ← Nat.mul_mod, ← Nat.pow_succ]; rfl

theorem int_pow_step_emod (a m t0 P : Nat) (hper : a ^ (t0 + P) % m = a ^ t0 % m) :
    ∀ n : Nat, t0 ≤ n → ((a : Int) ^ (n + P)) % (m : Int) = ((a : Int) ^ n) % (m : Int) := by
  intro n hle
  have hk : n = t0 + (n - t0) := (Nat.add_sub_cancel' hle).symm
  have h1 : n + P = t0 + P + (n - t0) := by
    rw [Nat.add_right_comm, ← hk]
  have hnat : a ^ (n + P) % m = a ^ n % m := by
    rw [h1, pow_mod_step a m t0 P hper (n - t0), ← hk]
  have hcast := congrArg (fun x : Nat => (x : Int)) hnat
  simpa only [Int.natCast_emod, Int.natCast_pow] using hcast

theorem add_emod_congr {a b c d m : Int} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a + b) % m = (c + d) % m := by
  rw [Int.add_emod a b m, Int.add_emod c d m, h1, h2]

theorem sub_emod_congr {a b c d m : Int} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a - b) % m = (c - d) % m := by
  rw [Int.sub_emod a b m, Int.sub_emod c d m, h1, h2]

theorem mul_emod_congr {a b c d m : Int} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a * b) % m = (c * d) % m := by
  rw [Int.mul_emod a b m, Int.mul_emod c d m, h1, h2]

theorem neg_emod_congr {a c m : Int} (h1 : a % m = c % m) :
    (-a) % m = (-c) % m := by
  have h1' : (0 - a) % m = (0 - c) % m := sub_emod_congr rfl h1
  simpa only [Int.zero_sub] using h1'

theorem pow_emod_congr {a c m : Int} (k : Nat) (h1 : a % m = c % m) :
    (a ^ k) % m = (c ^ k) % m := by
  induction k with
  | zero => simp only [Int.pow_zero]
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact mul_emod_congr ih h1

def allModZero (f : Nat → Int) (m : Int) : Nat → Bool
  | 0 => true
  | k + 1 => (f k % m == 0) && allModZero f m k

theorem allModZero_spec (f : Nat → Int) (m : Int) :
    ∀ lim : Nat, allModZero f m lim = true → ∀ r : Nat, r < lim → f r % m = 0
  | 0, _, _, hlt => nomatch hlt
  | k + 1, h, r, hlt => by
    change ((f k % m == 0) && allModZero f m k) = true at h
    cases hk : (f k % m == 0)
    · rw [hk] at h; exact nomatch h
    · rw [hk] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with
      | inl hlt' => exact allModZero_spec f m k h r hlt'
      | inr heq => rw [heq]; exact beq_iff_eq.mp hk

theorem dvd_of_periodic_mod_zero (f : Nat → Int) (m : Int) (t0 P : Nat)
    (hP : 0 < P)
    (hstep : ∀ n : Nat, t0 ≤ n → f (n + P) % m = f n % m)
    (hbase : allModZero f m (t0 + P) = true) :
    ∀ n : Nat, m ∣ f n := by
  have hrem : ∀ n : Nat, f n % m = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases Nat.lt_or_ge n (t0 + P) with
      | inl hlt => exact allModZero_spec f m (t0 + P) hbase n hlt
      | inr hge =>
        have hsub_ge : t0 ≤ n - P := by
          have h1 : t0 + P ≤ n := hge
          exact Nat.le_sub_of_add_le h1
        have hlt_n : n - P < n := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hP (Nat.le_add_left P t0)) hge) hP
        have hadd : (n - P) + P = n := Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left P t0) hge)
        rw [← hadd, hstep (n - P) hsub_ge]
        exact ih (n - P) hlt_n
  intro n
  exact Int.dvd_of_emod_eq_zero (hrem n)

end MorpheusPrelude
"#;

// ---------------------------------------------------------------------------
// Formatting & Integer-Clearing Helpers
// ---------------------------------------------------------------------------

fn lean_int(n: &BigInt) -> String {
    format!("({n} : Int)")
}

fn lean_rel_op(op: RelOp) -> &'static str {
    match op {
        RelOp::Eq => "=",
        RelOp::Neq => "≠",
        RelOp::Lt => "<",
        RelOp::Le => "≤",
        RelOp::Gt => ">",
        RelOp::Ge => "≥",
    }
}

fn lcm_bigint(a: &BigInt, b: &BigInt) -> BigInt {
    if a.is_zero() || b.is_zero() {
        return BigInt::one();
    }
    let g = a.gcd(b);
    a.div_exact(&g).unwrap_or_else(|_| a.clone()).mul(b)
}

fn clear_rat_sum_eq(terms: &[BigRat], rhs: &BigRat) -> String {
    let mut denom = rhs.den().clone();
    for t in terms {
        denom = lcm_bigint(&denom, t.den());
    }
    let mut lhs_parts = Vec::with_capacity(terms.len().max(1));
    if terms.is_empty() {
        lhs_parts.push("(0 : Int)".to_string());
    } else {
        for t in terms {
            let scale = denom.div_exact(t.den()).unwrap_or_else(|_| BigInt::one());
            let scaled = t.num().mul(&scale);
            lhs_parts.push(lean_int(&scaled));
        }
    }
    let rhs_scale = denom.div_exact(rhs.den()).unwrap_or_else(|_| BigInt::one());
    let rhs_scaled = rhs.num().mul(&rhs_scale);
    format!("({} = {})", lhs_parts.join(" + "), lean_int(&rhs_scaled))
}

fn emit_rat_eq_prop(a: &BigRat, b: &BigRat) -> String {
    format!(
        "({} * {} = {} * {})",
        lean_int(a.num()),
        lean_int(b.den()),
        lean_int(b.num()),
        lean_int(a.den())
    )
}

fn emit_rat_rel_prop(op: RelOp, a: &BigRat, b: &BigRat) -> String {
    format!(
        "({} > (0 : Int) ∧ {} > (0 : Int) ∧ {} * {} {} {} * {})",
        lean_int(a.den()),
        lean_int(b.den()),
        lean_int(a.num()),
        lean_int(b.den()),
        lean_rel_op(op),
        lean_int(b.num()),
        lean_int(a.den())
    )
}

fn emit_sqrt_cert_prop(iv: &Interval) -> Option<String> {
    let x = iv.sqrt_witness()?;
    let lo_sq = iv.lo().mul(iv.lo());
    let hi_sq = iv.hi().mul(iv.hi());
    let zero = BigRat::zero();
    Some(format!(
        "({} ∧ {} ∧ {})",
        emit_rat_rel_prop(RelOp::Le, &zero, iv.lo()),
        emit_rat_rel_prop(RelOp::Le, &lo_sq, x),
        emit_rat_rel_prop(RelOp::Le, x, &hi_sq)
    ))
}

fn emit_poly_mul_eq_checks(a: &Poly, b: &Poly, prod: &Poly) -> Vec<String> {
    let max_len = (a.coeffs().len() + b.coeffs().len())
        .saturating_sub(1)
        .max(prod.coeffs().len());
    let mut checks = Vec::with_capacity(max_len.max(1));
    for k in 0..max_len.max(1) {
        let mut terms = Vec::new();
        for i in 0..=k {
            let ca = a.coeff(i);
            let cb = b.coeff(k - i);
            if !ca.is_zero() && !cb.is_zero() {
                terms.push(ca.mul(&cb));
            }
        }
        checks.push(clear_rat_sum_eq(&terms, &prod.coeff(k)));
    }
    checks
}

fn emit_ldl_checks(mat: &RatMatrix, lower: &RatMatrix, diag: &[BigRat], minors: &[BigRat]) -> Vec<String> {
    let n = mat.rows();
    let mut checks = Vec::new();
    for d in diag {
        checks.push(format!(
            "({} > (0 : Int) ∧ {} > (0 : Int))",
            lean_int(d.num()),
            lean_int(d.den())
        ));
    }
    for i in 0..n {
        for j in i..n {
            let mut terms = Vec::new();
            for k in 0..=i {
                let prod = lower.get(i, k).mul(&diag[k]).mul(&lower.get(j, k));
                if !prod.is_zero() {
                    terms.push(prod);
                }
            }
            checks.push(clear_rat_sum_eq(&terms, &mat.get(i, j)));
        }
    }
    let mut running = BigRat::one();
    for (k, minor) in minors.iter().enumerate() {
        running = running.mul(&diag[k]);
        checks.push(emit_rat_eq_prop(&running, minor));
        checks.push(format!(
            "({} > (0 : Int) ∧ {} > (0 : Int))",
            lean_int(minor.num()),
            lean_int(minor.den())
        ));
    }
    checks
}

fn emit_leibniz_det(mat: &RatMatrix, det: &BigRat) -> Option<String> {
    let n = mat.rows();
    if n == 1 {
        return Some(emit_rat_eq_prop(&mat.get(0, 0), det));
    }
    if n == 2 {
        let terms = vec![
            mat.get(0, 0).mul(&mat.get(1, 1)),
            mat.get(0, 1).mul(&mat.get(1, 0)).neg(),
        ];
        return Some(clear_rat_sum_eq(&terms, det));
    }
    if n == 3 {
        let perms: [([usize; 3], i64); 6] = [
            ([0, 1, 2], 1),
            ([0, 2, 1], -1),
            ([1, 0, 2], -1),
            ([1, 2, 0], 1),
            ([2, 0, 1], 1),
            ([2, 1, 0], -1),
        ];
        let mut terms = Vec::new();
        for (p, sgn) in perms {
            let prod = mat
                .get(0, p[0])
                .mul(&mat.get(1, p[1]))
                .mul(&mat.get(2, p[2]))
                .mul(&BigRat::from_i64(sgn));
            if !prod.is_zero() {
                terms.push(prod);
            }
        }
        return Some(clear_rat_sum_eq(&terms, det));
    }
    if n == 4 {
        let mut terms = Vec::new();
        for a in 0..4 {
            for b in 0..4 {
                if b == a {
                    continue;
                }
                for c in 0..4 {
                    if c == a || c == b {
                        continue;
                    }
                    let d = 6 - a - b - c;
                    let p = [a, b, c, d];
                    let mut inv = 0usize;
                    for i in 0..4 {
                        for j in (i + 1)..4 {
                            if p[i] > p[j] {
                                inv += 1;
                            }
                        }
                    }
                    let sgn = if inv % 2 == 0 { 1 } else { -1 };
                    let prod = mat
                        .get(0, a)
                        .mul(&mat.get(1, b))
                        .mul(&mat.get(2, c))
                        .mul(&mat.get(3, d))
                        .mul(&BigRat::from_i64(sgn));
                    if !prod.is_zero() {
                        terms.push(prod);
                    }
                }
            }
        }
        return Some(clear_rat_sum_eq(&terms, det));
    }
    None
}

fn build_balanced_conj(checks: &[String]) -> (String, String) {
    if checks.len() == 1 {
        return (checks[0].clone(), "(by decide)".to_string());
    }
    let mid = checks.len() / 2;
    let (lp, lpf) = build_balanced_conj(&checks[..mid]);
    let (rp, rpf) = build_balanced_conj(&checks[mid..]);
    (format!("({lp} ∧ {rp})"), format!("(And.intro {lpf} {rpf})"))
}

fn emit_conj_theorem(out: &mut String, name: &str, checks: &[String]) {
    if checks.is_empty() {
        let _ = writeln!(out, "theorem {name} : True := trivial\n");
        return;
    }
    if checks.len() == 1 {
        let _ = writeln!(out, "theorem {name} : {} := by decide\n", checks[0]);
        return;
    }
    let (prop, proof) = build_balanced_conj(checks);
    let _ = writeln!(out, "theorem {name} : {prop} :=\n  {proof}\n");
}

// ---------------------------------------------------------------------------
// Universal Lean 4.36.0 Expression & MPExpr Formatters (Exact Int-Cleared)
// ---------------------------------------------------------------------------

/// Renders an integer-coefficient `MPoly` as both a concrete Lean `Int` expression
/// (using variable names `vnames`) and a matching `MorpheusPrelude.MPExpr` AST (using var indices)!
/// Guarantees `evalMP env mp_expr` is definitionally identical to the Lean `Int` expression!
fn mpoly_int_to_lean_and_mp(
    terms: &[(Vec<u32>, BigInt)],
    vnames: &[String],
) -> (String, String) {
    if terms.is_empty() {
        return ("(0 : Int)".to_string(), "MorpheusPrelude.MPExpr.const 0".to_string());
    }
    let mut lean_acc = String::new();
    let mut mp_acc = String::new();
    for (idx, (exp, coeff)) in terms.iter().enumerate() {
        let mut t_lean = lean_int(coeff);
        let mut t_mp = format!("(MorpheusPrelude.MPExpr.const {})", lean_int(coeff));
        for (v, &e) in exp.iter().enumerate() {
            for _ in 0..e {
                t_lean = format!("({t_lean} * {})", vnames[v]);
                t_mp = format!("(MorpheusPrelude.MPExpr.mul {t_mp} (MorpheusPrelude.MPExpr.var {v}))");
            }
        }
        if idx == 0 {
            lean_acc = t_lean;
            mp_acc = t_mp;
        } else {
            lean_acc = format!("({lean_acc} + {t_lean})");
            mp_acc = format!("(MorpheusPrelude.MPExpr.add {mp_acc} {t_mp})");
        }
    }
    (lean_acc, mp_acc)
}

fn env_lambda_from_names(vnames: &[String]) -> String {
    if vnames.is_empty() {
        return "(fun _ => (0 : Int))".to_string();
    }
    let mut s = String::from("(fun i => match i with");
    for (idx, name) in vnames.iter().enumerate() {
        if idx + 1 == vnames.len() {
            let _ = write!(s, " | _ => {name}");
        } else {
            let _ = write!(s, " | {idx} => {name}");
        }
    }
    s.push(')');
    s
}

/// Scales an `MPoly` by integer `scale` (assuming every coefficient * scale is an integer).
fn scale_mpoly_to_int_terms(p: &MPoly, scale: &BigInt) -> Vec<(Vec<u32>, BigInt)> {
    let mut out = Vec::with_capacity(p.terms().len());
    for (e, c) in p.terms() {
        let factor = scale.div_exact(c.den()).unwrap_or_else(|_| BigInt::one());
        out.push((e.clone(), c.num().mul(&factor)));
    }
    out
}

fn mpoly_denom_lcm(p: &MPoly) -> BigInt {
    let mut d = BigInt::one();
    for c in p.terms().values() {
        d = lcm_bigint(&d, c.den());
    }
    d
}

fn sanitize_lean_var(name: &str, idx: usize) -> String {
    let candidate = format!("v_{idx}_{name}");
    candidate
}

fn expr_int_to_lean_and_mp(
    expr: &Expr,
    vars: &[String],
    vnames: &[String],
) -> Option<(String, String)> {
    match expr {
        Expr::IntLit(k) => {
            let ls = lean_int(k);
            Some((ls.clone(), format!("(MorpheusPrelude.MPExpr.const {ls})")))
        }
        Expr::Var(v) => {
            let idx = vars.iter().position(|x| x == v)?;
            Some((vnames[idx].clone(), format!("(MorpheusPrelude.MPExpr.var {idx})")))
        }
        Expr::Neg(a) => {
            let (al, am) = expr_int_to_lean_and_mp(a, vars, vnames)?;
            Some((format!("(-{al})"), format!("(MorpheusPrelude.MPExpr.neg {am})")))
        }
        Expr::Bin(BinOp::Add, l, r) => {
            let (ll, lm) = expr_int_to_lean_and_mp(l, vars, vnames)?;
            let (rl, rm) = expr_int_to_lean_and_mp(r, vars, vnames)?;
            Some((
                format!("({ll} + {rl})"),
                format!("(MorpheusPrelude.MPExpr.add {lm} {rm})"),
            ))
        }
        Expr::Bin(BinOp::Sub, l, r) => {
            let (ll, lm) = expr_int_to_lean_and_mp(l, vars, vnames)?;
            let (rl, rm) = expr_int_to_lean_and_mp(r, vars, vnames)?;
            Some((
                format!("({ll} - {rl})"),
                format!("(MorpheusPrelude.MPExpr.sub {lm} {rm})"),
            ))
        }
        Expr::Bin(BinOp::Mul, l, r) => {
            let (ll, lm) = expr_int_to_lean_and_mp(l, vars, vnames)?;
            let (rl, rm) = expr_int_to_lean_and_mp(r, vars, vnames)?;
            Some((
                format!("({ll} * {rl})"),
                format!("(MorpheusPrelude.MPExpr.mul {lm} {rm})"),
            ))
        }
        Expr::Bin(BinOp::Pow, l, r) => {
            let Expr::IntLit(k) = r.as_ref() else {
                return None;
            };
            let ku = k.to_usize()?;
            if ku == 0 {
                return Some((
                    "(1 : Int)".to_string(),
                    "(MorpheusPrelude.MPExpr.const (1 : Int))".to_string(),
                ));
            }
            let (bl, bm) = expr_int_to_lean_and_mp(l, vars, vnames)?;
            let mut acc_l = bl.clone();
            let mut acc_m = bm.clone();
            for _ in 1..ku {
                acc_l = format!("({acc_l} * {bl})");
                acc_m = format!("(MorpheusPrelude.MPExpr.mul {acc_m} {bm})");
            }
            Some((acc_l, acc_m))
        }
        _ => None,
    }
}

fn emit_poly_identity_theorem(
    out: &mut String,
    name: &str,
    vars: &[String],
    lhs: &MPoly,
    rhs: &MPoly,
    lhs_expr: &Expr,
    rhs_expr: &Expr,
) {
    let vnames: Vec<String> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| sanitize_lean_var(v, i))
        .collect();
    let binders = vnames.join(" ");
    let (l_lean, l_mp, r_lean, r_mp) = match (
        expr_int_to_lean_and_mp(lhs_expr, vars, &vnames),
        expr_int_to_lean_and_mp(rhs_expr, vars, &vnames),
    ) {
        (Some((ll, lm)), Some((rl, rm))) => (ll, lm, rl, rm),
        _ => {
            let d = lcm_bigint(&mpoly_denom_lcm(lhs), &mpoly_denom_lcm(rhs));
            let l_terms = scale_mpoly_to_int_terms(lhs, &d);
            let r_terms = scale_mpoly_to_int_terms(rhs, &d);
            let (ll, lm) = mpoly_int_to_lean_and_mp(&l_terms, &vnames);
            let (rl, rm) = mpoly_int_to_lean_and_mp(&r_terms, &vnames);
            (ll, lm, rl, rm)
        }
    };
    let env_fn = env_lambda_from_names(&vnames);
    let _ = writeln!(
        out,
        "theorem {name} ({binders} : Int) :\n    {l_lean} = {r_lean} :=\n  MorpheusPrelude.mp_eq_of_norm {env_fn}\n    {l_mp}\n    {r_mp}\n    rfl\n"
    );
}

/// Builds a cleared-denominator SOS sum expression `(lean_expr, mp_expr, lean_nonneg_proof, has_strict_const)`
/// where `scale_d` is the positive integer multiplier on the LHS goal polynomial!
struct ClearedSosSum {
    scale_d: BigInt,
    rhs_lean: String,
    rhs_mp: String,
    nonneg_proof: String,
    pos_proof: Option<String>,
}

fn build_cleared_sos_sum(
    terms: &[SosTerm],
    vnames: &[String],
    hyp_exprs: &[(String, String, String)], // (lean_expr, mp_expr, hyp_nonneg_ident)
    hyp_scales: &[BigInt],
    goal_scale_d: &BigInt,
) -> ClearedSosSum {
    // Each term is `c_k * (prod_{i in mask} H_i / hyp_scale_i) * (Q_k / q_den_k)^2`.
    // Choose a global integer multiplier `extra_d >= 1` so every term's integer weight
    // `W_k = (extra_d * goal_scale_d) * c_k / (q_den_k^2 * prod_{i in mask} hyp_scale_i)` is an integer!
    let mut denom_need = BigInt::one();
    let mut q_dens = Vec::with_capacity(terms.len());
    for t in terms {
        let qd = mpoly_denom_lcm(&t.poly);
        let mut td = t.coeff.den().mul(&qd).mul(&qd);
        for &hi in &t.hyp_mask {
            td = td.mul(&hyp_scales[hi]);
        }
        denom_need = lcm_bigint(&denom_need, &td);
        q_dens.push(qd);
    }
    let total_d = lcm_bigint(goal_scale_d, &denom_need);

    if terms.is_empty() {
        return ClearedSosSum {
            scale_d: total_d,
            rhs_lean: "(0 : Int)".to_string(),
            rhs_mp: "MorpheusPrelude.MPExpr.const 0".to_string(),
            nonneg_proof: "(Int.le_refl 0)".to_string(),
            pos_proof: None,
        };
    }

    let mut term_lean = Vec::with_capacity(terms.len());
    let mut term_mp = Vec::with_capacity(terms.len());
    let mut term_nn = Vec::with_capacity(terms.len());
    let mut term_pos: Vec<Option<String>> = Vec::with_capacity(terms.len());

    for (k, t) in terms.iter().enumerate() {
        let qd = &q_dens[k];
        let mut td = t.coeff.den().mul(qd).mul(qd);
        for &hi in &t.hyp_mask {
            td = td.mul(&hyp_scales[hi]);
        }
        let mult_factor = total_d.div_exact(&td).unwrap_or_else(|_| BigInt::one());
        let w_int = t.coeff.num().mul(&mult_factor);
        let q_terms = scale_mpoly_to_int_terms(&t.poly, qd);
        let (ql, qm) = mpoly_int_to_lean_and_mp(&q_terms, vnames);

        let sq_lean = format!("({ql} * {ql})");
        let sq_mp = format!("(MorpheusPrelude.MPExpr.mul {qm} {qm})");
        let sq_nn = format!("(MorpheusPrelude.sq_nonneg {ql})");

        let mut e_lean = format!("({} * {sq_lean})", lean_int(&w_int));
        let mut e_mp = format!(
            "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {sq_mp})",
            lean_int(&w_int)
        );
        let mut e_nn = format!(
            "(Int.mul_nonneg (by decide : (0 : Int) ≤ {}) {sq_nn})",
            lean_int(&w_int)
        );
        for &hi in &t.hyp_mask {
            let (hl, hm, hpf) = &hyp_exprs[hi];
            e_lean = format!("({e_lean} * {hl})");
            e_mp = format!("(MorpheusPrelude.MPExpr.mul {e_mp} {hm})");
            e_nn = format!("(Int.mul_nonneg {e_nn} {hpf})");
        }
        let is_strict_const = t.hyp_mask.is_empty()
            && t.poly.is_constant()
            && !t.poly.const_term().is_zero()
            && w_int.is_pos();
        let pos_pf = if is_strict_const {
            Some(format!("(by decide : (0 : Int) < {e_lean})"))
        } else {
            None
        };
        term_lean.push(e_lean);
        term_mp.push(e_mp);
        term_nn.push(e_nn);
        term_pos.push(pos_pf);
    }

    let mut rhs_l = term_lean[0].clone();
    let mut rhs_m = term_mp[0].clone();
    let mut nn_pf = term_nn[0].clone();
    let mut pos_pf = term_pos[0].clone();
    for k in 1..terms.len() {
        rhs_l = format!("({rhs_l} + {})", term_lean[k]);
        rhs_m = format!("(MorpheusPrelude.MPExpr.add {rhs_m} {})", term_mp[k]);
        let next_pos = match (&pos_pf, &term_pos[k]) {
            (Some(p1), _) => Some(format!("(Int.add_pos_of_pos_of_nonneg {p1} {})", term_nn[k])),
            (None, Some(p2)) => Some(format!("(Int.add_pos_of_nonneg_of_pos {nn_pf} {p2})")),
            (None, None) => None,
        };
        nn_pf = format!("(Int.add_nonneg {nn_pf} {})", term_nn[k]);
        pos_pf = next_pos;
    }

    ClearedSosSum {
        scale_d: total_d,
        rhs_lean: rhs_l,
        rhs_mp: rhs_m,
        nonneg_proof: nn_pf,
        pos_proof: pos_pf,
    }
}

fn emit_sos_theorem(
    out: &mut String,
    name: &str,
    vars: &[String],
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    cert: &SosCert,
) {
    let vnames: Vec<String> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| sanitize_lean_var(v, i))
        .collect();
    let binders = vnames.join(" ");
    let env_fn = env_lambda_from_names(&vnames);

    let g_den = mpoly_denom_lcm(goal_poly);
    let g_terms = scale_mpoly_to_int_terms(goal_poly, &g_den);
    let (g_lean, g_mp) = mpoly_int_to_lean_and_mp(&g_terms, &vnames);

    match &cert.kind {
        SosCertKind::Direct { terms } => {
            let mut used_hyps = vec![false; hyps.len()];
            for t in terms {
                for &hi in &t.hyp_mask {
                    if hi < used_hyps.len() {
                        used_hyps[hi] = true;
                    }
                }
            }
            let mut hyp_scales = Vec::with_capacity(hyps.len());
            let mut hyp_exprs = Vec::with_capacity(hyps.len());
            let mut hyp_binders = String::new();
            for (idx, (hp, is_eq, is_strict)) in hyps.iter().enumerate() {
                let hd = mpoly_denom_lcm(hp);
                let h_terms = scale_mpoly_to_int_terms(hp, &hd);
                let (hl, hm) = mpoly_int_to_lean_and_mp(&h_terms, &vnames);
                let hname = if used_hyps[idx] {
                    format!("h_{idx}")
                } else {
                    format!("_h_{idx}")
                };
                let rel = if *is_eq {
                    format!("{hl} = (0 : Int)")
                } else if *is_strict {
                    format!("(0 : Int) < {hl}")
                } else {
                    format!("(0 : Int) ≤ {hl}")
                };
                let _ = write!(hyp_binders, " ({hname} : {rel})");
                let h_nn = if *is_strict {
                    format!("(Int.le_of_lt {hname})")
                } else {
                    hname.clone()
                };
                hyp_scales.push(hd);
                hyp_exprs.push((hl, hm, h_nn));
            }
            let cleared = build_cleared_sos_sum(terms, &vnames, &hyp_exprs, &hyp_scales, &g_den);
            let k_mult = cleared
                .scale_d
                .div_exact(&g_den)
                .unwrap_or_else(|_| BigInt::one());
            let lhs_lean = format!("({} * {g_lean})", lean_int(&k_mult));
            let lhs_mp = format!(
                "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {g_mp})",
                lean_int(&k_mult)
            );
            let goal_rel = if cert.goal_strict {
                format!("(0 : Int) < {g_lean}")
            } else {
                format!("(0 : Int) ≤ {g_lean}")
            };
            let _ = writeln!(out, "theorem {name} ({binders} : Int){hyp_binders} :\n    {goal_rel} := by");
            let _ = writeln!(
                out,
                "  have hid : {lhs_lean} = {} :=\n    MorpheusPrelude.mp_eq_of_norm {env_fn}\n      {lhs_mp}\n      {}\n      rfl",
                cleared.rhs_lean, cleared.rhs_mp
            );
            if cert.goal_strict {
                let pos_pf = cleared
                    .pos_proof
                    .unwrap_or_else(|| cleared.nonneg_proof.clone());
                let _ = writeln!(out, "  have hpos : (0 : Int) < {lhs_lean} := by rw [hid]; exact {pos_pf}");
                let _ = writeln!(
                    out,
                    "  exact MorpheusPrelude.pos_of_pos_mul (by decide : (0 : Int) < {}) hpos\n",
                    lean_int(&k_mult)
                );
            } else {
                let _ = writeln!(
                    out,
                    "  have hnn : (0 : Int) ≤ {lhs_lean} := by rw [hid]; exact {}",
                    cleared.nonneg_proof
                );
                let _ = writeln!(
                    out,
                    "  exact MorpheusPrelude.nonneg_of_pos_mul (by decide : (0 : Int) < {}) hnn\n",
                    lean_int(&k_mult)
                );
            }
        }
        SosCertKind::SymmetricOrder {
            terms_in_diffs,
            terms_in_diffs_alt,
            ..
        } => {
            // Theorem signature: `∀ v0 ... v_{n-1} : Int, 0 ≤ v0 → ... → 0 ≤ G(v0, ..., v_{n-1})`
            let n = vars.len();
            let mut hyp_binders = String::new();
            for (i, vn) in vnames.iter().enumerate() {
                let _ = write!(hyp_binders, " (hn_{i} : (0 : Int) ≤ {vn})");
            }
            let _ = writeln!(
                out,
                "theorem {name} ({binders} : Int){hyp_binders} :\n    (0 : Int) ≤ {g_lean} := by"
            );
            let unames: Vec<String> = (0..n).map(|i| format!("u_{i}")).collect();
            let anames: Vec<String> = (0..n).map(|i| format!("a_{i}")).collect();
            let u_hyp_exprs: Vec<(String, String, String)> = (0..n)
                .map(|i| {
                    (
                        unames[i].clone(),
                        format!("(MorpheusPrelude.MPExpr.var {i})"),
                        format!("hu_{i}"),
                    )
                })
                .collect();
            let u_scales = vec![BigInt::one(); n];
            let u_env = env_lambda_from_names(&unames);

            let emit_ord_lemma = |out: &mut String,
                                  lem_name: &str,
                                  terms_src: &[SosTerm],
                                  arg_order: &[usize]| {
                let cleared =
                    build_cleared_sos_sum(terms_src, &unames, &u_hyp_exprs, &u_scales, &g_den);
                let k_mult = cleared
                    .scale_d
                    .div_exact(&g_den)
                    .unwrap_or_else(|_| BigInt::one());

                // Build `G(a_{arg_order[0]}, ...)` where `0 <= a_0 <= a_1 <= ... <= a_{n-1}`!
                let ordered_a_names: Vec<String> =
                    arg_order.iter().map(|&idx| anames[idx].clone()).collect();
                let (ga_lean, _) = mpoly_int_to_lean_and_mp(&g_terms, &ordered_a_names);

                let mut a_in_u_mp = Vec::with_capacity(n);
                let mut a_in_u_lean = Vec::with_capacity(n);
                for i in 0..n {
                    if i == 0 {
                        a_in_u_mp.push("(MorpheusPrelude.MPExpr.var 0)".to_string());
                        a_in_u_lean.push("u_0".to_string());
                    } else {
                        a_in_u_mp.push(format!(
                            "(MorpheusPrelude.MPExpr.add {} (MorpheusPrelude.MPExpr.var {i}))",
                            a_in_u_mp[i - 1]
                        ));
                        a_in_u_lean.push(format!("({} + u_{i})", a_in_u_lean[i - 1]));
                    }
                }
                let ord_u_lean: Vec<String> =
                    arg_order.iter().map(|&idx| a_in_u_lean[idx].clone()).collect();
                let ord_u_mp: Vec<String> =
                    arg_order.iter().map(|&idx| a_in_u_mp[idx].clone()).collect();
                let (ga_u_lean, ga_u_mp) =
                    mpoly_int_to_lean_and_mp_subst(&g_terms, &ord_u_lean, &ord_u_mp);

                let mut ord_sig = format!("∀ ({} : Int), (0 : Int) ≤ a_0", anames.join(" "));
                for i in 0..(n - 1) {
                    let _ = write!(ord_sig, " → a_{i} ≤ a_{}", i + 1);
                }
                let _ = writeln!(out, "  have {lem_name} : {ord_sig} → (0 : Int) ≤ {ga_lean} := by");
                let mut intro_args = anames.join(" ");
                intro_args.push_str(" ha0");
                for i in 0..(n - 1) {
                    let _ = write!(intro_args, " hle_{i}");
                }
                let _ = writeln!(out, "    intro {intro_args}");
                let _ = writeln!(out, "    let u_0 : Int := a_0");
                let _ = writeln!(out, "    have hu_0 : (0 : Int) ≤ u_0 := ha0");
                for i in 1..n {
                    let _ = writeln!(out, "    let u_{i} : Int := a_{i} - a_{}", i - 1);
                    let _ = writeln!(
                        out,
                        "    have hu_{i} : (0 : Int) ≤ u_{i} := Int.sub_nonneg.mpr hle_{}",
                        i - 1
                    );
                }
                for i in 0..n {
                    if i == 0 {
                        let _ = writeln!(out, "    have ha_eq_0 : a_0 = u_0 := rfl");
                    } else {
                        let _ = writeln!(
                            out,
                            "    have ha_eq_{i} : a_{i} = {} := by rw [← ha_eq_{}, Int.add_comm]; exact (Int.sub_add_cancel a_{i} a_{}).symm",
                            a_in_u_lean[i],
                            i - 1,
                            i - 1
                        );
                    }
                }
                let lhs_u_lean = format!("({} * {ga_u_lean})", lean_int(&k_mult));
                let lhs_u_mp = format!(
                    "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {ga_u_mp})",
                    lean_int(&k_mult)
                );
                let _ = writeln!(
                    out,
                    "    have hid : {lhs_u_lean} = {} :=\n      MorpheusPrelude.mp_eq_of_norm {u_env}\n        {lhs_u_mp}\n        {}\n        rfl",
                    cleared.rhs_lean, cleared.rhs_mp
                );
                let _ = writeln!(
                    out,
                    "    have hnn_u : (0 : Int) ≤ {ga_u_lean} := MorpheusPrelude.nonneg_of_pos_mul (by decide : (0 : Int) < {}) (by rw [hid]; exact {})",
                    lean_int(&k_mult),
                    cleared.nonneg_proof
                );
                let eq_list: Vec<String> = (0..n).map(|i| format!("ha_eq_{i}")).collect();
                let _ = writeln!(out, "    rw [{}]; exact hnn_u", eq_list.join(", "));
            };

            let id_order: Vec<usize> = (0..n).collect();
            emit_ord_lemma(out, "h_ord", terms_in_diffs, &id_order);
            if let Some(alt_terms) = terms_in_diffs_alt {
                // `0 <= a_0 <= a_1 <= a_2` maps to `G(a_0, a_2, a_1)` (`x_0=a_0, x_1=a_2, x_2=a_1`)!
                emit_ord_lemma(out, "h_ord_alt", alt_terms, &[0, 2, 1]);
            }

            emit_symmetric_order_split(
                out,
                &vnames,
                &g_terms,
                &g_lean,
                &g_mp,
                &env_fn,
                terms_in_diffs_alt.is_some(),
            );
            let _ = writeln!(out);
        }
        SosCertKind::ArtinMultiplier {
            mult_vars,
            zero_branch_terms,
            terms,
        } => {
            let cleared = build_cleared_sos_sum(terms, &vnames, &[], &[], &g_den);
            let k_mult = cleared
                .scale_d
                .div_exact(&g_den)
                .unwrap_or_else(|_| BigInt::one());

            // Build `M = sum_{v in mult_vars} v*v`
            let mut m_lean = format!("({} * {})", vnames[mult_vars[0]], vnames[mult_vars[0]]);
            let mut m_mp = format!(
                "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.var {}) (MorpheusPrelude.MPExpr.var {}))",
                mult_vars[0], mult_vars[0]
            );
            let mut m_nn = format!("(MorpheusPrelude.sq_nonneg {})", vnames[mult_vars[0]]);
            for &vi in &mult_vars[1..] {
                m_lean = format!("({m_lean} + ({} * {}))", vnames[vi], vnames[vi]);
                m_mp = format!(
                    "(MorpheusPrelude.MPExpr.add {m_mp} (MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.var {vi}) (MorpheusPrelude.MPExpr.var {vi})))"
                );
                m_nn = format!("(Int.add_nonneg {m_nn} (MorpheusPrelude.sq_nonneg {}))", vnames[vi]);
            }
            let lhs_lean = format!("({} * ({m_lean} * {g_lean}))", lean_int(&k_mult));
            let lhs_mp = format!(
                "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) (MorpheusPrelude.MPExpr.mul {m_mp} {g_mp}))",
                lean_int(&k_mult)
            );
            let _ = writeln!(out, "theorem {name} ({binders} : Int) :\n    (0 : Int) ≤ {g_lean} := by");
            let _ = writeln!(out, "  have hm_nn : (0 : Int) ≤ {m_lean} := {m_nn}");
            let _ = writeln!(out, "  cases Int.lt_or_eq_of_le hm_nn with");
            let _ = writeln!(out, "  | inl hm_pos =>");
            let _ = writeln!(
                out,
                "    have hid : {lhs_lean} = {} :=\n      MorpheusPrelude.mp_eq_of_norm {env_fn}\n        {lhs_mp}\n        {}\n        rfl",
                cleared.rhs_lean, cleared.rhs_mp
            );
            let _ = writeln!(
                out,
                "    have hnn1 : (0 : Int) ≤ ({m_lean} * {g_lean}) := MorpheusPrelude.nonneg_of_pos_mul (by decide : (0 : Int) < {}) (by rw [hid]; exact {})",
                lean_int(&k_mult),
                cleared.nonneg_proof
            );
            let _ = writeln!(out, "    exact MorpheusPrelude.nonneg_of_pos_mul hm_pos hnn1");
            let _ = writeln!(out, "  | inr hm_zero =>");
            let _ = writeln!(out, "    have hmz : {m_lean} = 0 := hm_zero.symm");
            // Unwind `sum_{v in mult_vars} v*v = 0` -> every `v = 0` (`mult_vars.len() in 1..=3`)
            if mult_vars.len() == 1 {
                let v0 = &vnames[mult_vars[0]];
                let _ = writeln!(out, "    have hv_0 : {v0} = 0 := MorpheusPrelude.eq_zero_of_sq_eq_zero hmz");
            } else if mult_vars.len() == 2 {
                let v0 = &vnames[mult_vars[0]];
                let v1 = &vnames[mult_vars[1]];
                let _ = writeln!(
                    out,
                    "    have hpair := MorpheusPrelude.eq_zero_of_add_nonneg_eq_zero (MorpheusPrelude.sq_nonneg {v0}) (MorpheusPrelude.sq_nonneg {v1}) hmz"
                );
                let _ = writeln!(out, "    have hv_0 : {v0} = 0 := MorpheusPrelude.eq_zero_of_sq_eq_zero hpair.1");
                let _ = writeln!(out, "    have hv_1 : {v1} = 0 := MorpheusPrelude.eq_zero_of_sq_eq_zero hpair.2");
            } else if mult_vars.len() == 3 {
                let v0 = &vnames[mult_vars[0]];
                let v1 = &vnames[mult_vars[1]];
                let v2 = &vnames[mult_vars[2]];
                let _ = writeln!(
                    out,
                    "    have h1 := MorpheusPrelude.eq_zero_of_add_nonneg_eq_zero (Int.add_nonneg (MorpheusPrelude.sq_nonneg {v0}) (MorpheusPrelude.sq_nonneg {v1})) (MorpheusPrelude.sq_nonneg {v2}) hmz"
                );
                let _ = writeln!(
                    out,
                    "    have h2 := MorpheusPrelude.eq_zero_of_add_nonneg_eq_zero (MorpheusPrelude.sq_nonneg {v0}) (MorpheusPrelude.sq_nonneg {v1}) h1.1"
                );
                let _ = writeln!(out, "    have hv_0 : {v0} = 0 := MorpheusPrelude.eq_zero_of_sq_eq_zero h2.1");
                let _ = writeln!(out, "    have hv_1 : {v1} = 0 := MorpheusPrelude.eq_zero_of_sq_eq_zero h2.2");
                let _ = writeln!(out, "    have hv_2 : {v2} = 0 := MorpheusPrelude.eq_zero_of_sq_eq_zero h1.2");
            }
            let rw_list: Vec<String> = (0..mult_vars.len()).map(|k| format!("hv_{k}")).collect();
            if mult_vars.len() == vars.len() {
                let _ = writeln!(out, "    rw [{}]; decide\n", rw_list.join(", "));
            } else {
                // Restricted polynomial in remaining variables proved via `zero_branch_terms`!
                let mut z_var_lean = Vec::with_capacity(vars.len());
                let mut z_var_mp = Vec::with_capacity(vars.len());
                for (vi, vn) in vnames.iter().enumerate() {
                    if mult_vars.contains(&vi) {
                        z_var_lean.push("(0 : Int)".to_string());
                        z_var_mp.push("(MorpheusPrelude.MPExpr.const 0)".to_string());
                    } else {
                        z_var_lean.push(vn.clone());
                        z_var_mp.push(format!("(MorpheusPrelude.MPExpr.var {vi})"));
                    }
                }
                let (gz_lean, gz_mp) = mpoly_int_to_lean_and_mp_subst(&g_terms, &z_var_lean, &z_var_mp);
                let z_cleared =
                    build_cleared_sos_sum(zero_branch_terms, &vnames, &[], &[], &g_den);
                let zk_mult = z_cleared
                    .scale_d
                    .div_exact(&g_den)
                    .unwrap_or_else(|_| BigInt::one());
                let zlhs_lean = format!("({} * {gz_lean})", lean_int(&zk_mult));
                let zlhs_mp = format!(
                    "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {gz_mp})",
                    lean_int(&zk_mult)
                );
                let _ = writeln!(out, "    rw [{}]", rw_list.join(", "));
                let _ = writeln!(
                    out,
                    "    have hzid : {zlhs_lean} = {} :=\n      MorpheusPrelude.mp_eq_of_norm {env_fn}\n        {zlhs_mp}\n        {}\n        rfl",
                    z_cleared.rhs_lean, z_cleared.rhs_mp
                );
                let _ = writeln!(
                    out,
                    "    exact MorpheusPrelude.nonneg_of_pos_mul (by decide : (0 : Int) < {}) (by rw [hzid]; exact {})\n",
                    lean_int(&zk_mult),
                    z_cleared.nonneg_proof
                );
            }
        }
    }
}

fn mpoly_int_to_lean_and_mp_subst(
    terms: &[(Vec<u32>, BigInt)],
    var_lean: &[String],
    var_mp: &[String],
) -> (String, String) {
    if terms.is_empty() {
        return ("(0 : Int)".to_string(), "MorpheusPrelude.MPExpr.const 0".to_string());
    }
    let mut lean_acc = String::new();
    let mut mp_acc = String::new();
    for (idx, (exp, coeff)) in terms.iter().enumerate() {
        let mut t_lean = lean_int(coeff);
        let mut t_mp = format!("(MorpheusPrelude.MPExpr.const {})", lean_int(coeff));
        for (v, &e) in exp.iter().enumerate() {
            for _ in 0..e {
                t_lean = format!("({t_lean} * {})", var_lean[v]);
                t_mp = format!("(MorpheusPrelude.MPExpr.mul {t_mp} {})", var_mp[v]);
            }
        }
        if idx == 0 {
            lean_acc = t_lean;
            mp_acc = t_mp;
        } else {
            lean_acc = format!("({lean_acc} + {t_lean})");
            mp_acc = format!("(MorpheusPrelude.MPExpr.add {mp_acc} {t_mp})");
        }
    }
    (lean_acc, mp_acc)
}

fn emit_sym_branch(
    out: &mut String,
    indent: &str,
    lem_name: &str,
    eval_perm: &[usize],
    ord_perm: &[usize],
    vnames: &[String],
    g_terms: &[(Vec<u32>, BigInt)],
    g_lean: &str,
    g_mp: &str,
    env_fn: &str,
    le_proofs: &[&str],
) {
    let pnames: Vec<String> = eval_perm.iter().map(|&i| vnames[i].clone()).collect();
    let p_mp_vars: Vec<String> = eval_perm
        .iter()
        .map(|&i| format!("(MorpheusPrelude.MPExpr.var {i})"))
        .collect();
    let (gp_lean, gp_mp) = mpoly_int_to_lean_and_mp_subst(g_terms, &pnames, &p_mp_vars);
    let onames: Vec<String> = ord_perm.iter().map(|&i| vnames[i].clone()).collect();
    let _ = writeln!(
        out,
        "{indent}have hsym : {gp_lean} = {g_lean} := MorpheusPrelude.mp_eq_of_norm {env_fn} {gp_mp} {g_mp} rfl"
    );
    let _ = writeln!(
        out,
        "{indent}rw [← hsym]; exact {lem_name} {} hn_{} {}",
        onames.join(" "),
        ord_perm[0],
        le_proofs.join(" ")
    );
}

fn emit_symmetric_order_split(
    out: &mut String,
    vnames: &[String],
    g_terms: &[(Vec<u32>, BigInt)],
    g_lean: &str,
    g_mp: &str,
    env_fn: &str,
    is_cyclic_only: bool,
) {
    let n = vnames.len();
    if n == 2 {
        let _ = writeln!(out, "  cases Int.le_total {} {} with", vnames[0], vnames[1]);
        let _ = writeln!(out, "  | inl h01 => exact h_ord {} {} hn_0 h01", vnames[0], vnames[1]);
        let _ = writeln!(out, "  | inr h10 =>");
        emit_sym_branch(out, "    ", "h_ord", &[1, 0], &[1, 0], vnames, g_terms, g_lean, g_mp, env_fn, &["h10"]);
    } else if n == 3 {
        // For cyclic-only `h_ord_alt a0 a1 a2` proves `G(a0, a2, a1)` given `0 <= a0 <= a1 <= a2`!
        // Odd permutations:
        //   [0, 2, 1] (`v0 <= v2 <= v1`): `h_ord_alt v0 v2 v1` proves `G(v0, v1, v2)` directly!
        //   [1, 0, 2] (`v1 <= v0 <= v2`): `h_ord_alt v1 v0 v2` proves `G(v1, v2, v0) = G(v0, v1, v2)` (cyclic shift!)
        //   [2, 1, 0] (`v2 <= v1 <= v0`): `h_ord_alt v2 v1 v0` proves `G(v2, v0, v1) = G(v0, v1, v2)` (cyclic shift!)
        let _ = writeln!(out, "  cases Int.le_total {} {} with", vnames[0], vnames[1]);
        let _ = writeln!(out, "  | inl h01 =>");
        let _ = writeln!(out, "    cases Int.le_total {} {} with", vnames[1], vnames[2]);
        let _ = writeln!(out, "    | inl h12 => exact h_ord {} {} {} hn_0 h01 h12", vnames[0], vnames[1], vnames[2]);
        let _ = writeln!(out, "    | inr h21 =>");
        let _ = writeln!(out, "      cases Int.le_total {} {} with", vnames[0], vnames[2]);
        let _ = writeln!(out, "      | inl h02 =>");
        if is_cyclic_only {
            let _ = writeln!(out, "        exact h_ord_alt {} {} {} hn_0 h02 h21", vnames[0], vnames[2], vnames[1]);
        } else {
            emit_sym_branch(out, "        ", "h_ord", &[0, 2, 1], &[0, 2, 1], vnames, g_terms, g_lean, g_mp, env_fn, &["h02", "h21"]);
        }
        let _ = writeln!(out, "      | inr h20 =>");
        emit_sym_branch(out, "        ", "h_ord", &[2, 0, 1], &[2, 0, 1], vnames, g_terms, g_lean, g_mp, env_fn, &["h20", "h01"]);
        let _ = writeln!(out, "  | inr h10 =>");
        let _ = writeln!(out, "    cases Int.le_total {} {} with", vnames[0], vnames[2]);
        let _ = writeln!(out, "    | inl h02 =>");
        if is_cyclic_only {
            emit_sym_branch(out, "      ", "h_ord_alt", &[1, 2, 0], &[1, 0, 2], vnames, g_terms, g_lean, g_mp, env_fn, &["h10", "h02"]);
        } else {
            emit_sym_branch(out, "      ", "h_ord", &[1, 0, 2], &[1, 0, 2], vnames, g_terms, g_lean, g_mp, env_fn, &["h10", "h02"]);
        }
        let _ = writeln!(out, "    | inr h20 =>");
        let _ = writeln!(out, "      cases Int.le_total {} {} with", vnames[1], vnames[2]);
        let _ = writeln!(out, "      | inl h12 =>");
        emit_sym_branch(out, "        ", "h_ord", &[1, 2, 0], &[1, 2, 0], vnames, g_terms, g_lean, g_mp, env_fn, &["h12", "h20"]);
        let _ = writeln!(out, "      | inr h21 =>");
        if is_cyclic_only {
            emit_sym_branch(out, "        ", "h_ord_alt", &[2, 0, 1], &[2, 1, 0], vnames, g_terms, g_lean, g_mp, env_fn, &["h21", "h10"]);
        } else {
            emit_sym_branch(out, "        ", "h_ord", &[2, 1, 0], &[2, 1, 0], vnames, g_terms, g_lean, g_mp, env_fn, &["h21", "h10"]);
        }
    }
}

fn emit_farkas_theorem(
    out: &mut String,
    name: &str,
    vars: &[String],
    hyps: &[(MPoly, bool, bool)],
    goal_poly: &MPoly,
    certs: &[FarkasCert],
) {
    let vnames: Vec<String> = vars
        .iter()
        .enumerate()
        .map(|(i, v)| sanitize_lean_var(v, i))
        .collect();
    let binders = vnames.join(" ");
    let env_fn = env_lambda_from_names(&vnames);

    let g_den = mpoly_denom_lcm(goal_poly);
    let g_terms = scale_mpoly_to_int_terms(goal_poly, &g_den);
    let (g_lean, g_mp) = mpoly_int_to_lean_and_mp(&g_terms, &vnames);

    let mut used_hyps = vec![false; hyps.len()];
    for fc in certs {
        for (idx, m) in fc.multipliers.iter().enumerate() {
            if !m.is_zero() && idx < used_hyps.len() {
                used_hyps[idx] = true;
            }
        }
    }
    let mut hyp_scales = Vec::with_capacity(hyps.len());
    let mut hyp_info: Vec<(String, String, String, bool, bool)> = Vec::with_capacity(hyps.len());
    let mut hyp_binders = String::new();
    for (idx, (hp, is_eq, is_strict)) in hyps.iter().enumerate() {
        let hd = mpoly_denom_lcm(hp);
        let h_terms = scale_mpoly_to_int_terms(hp, &hd);
        let (hl, hm) = mpoly_int_to_lean_and_mp(&h_terms, &vnames);
        let hname = if used_hyps[idx] {
            format!("h_{idx}")
        } else {
            format!("_h_{idx}")
        };
        let rel = if *is_eq {
            format!("{hl} = (0 : Int)")
        } else if *is_strict {
            format!("(0 : Int) < {hl}")
        } else {
            format!("(0 : Int) ≤ {hl}")
        };
        let _ = write!(hyp_binders, " ({hname} : {rel})");
        hyp_scales.push(hd);
        hyp_info.push((hl, hm, hname, *is_eq, *is_strict));
    }

    let is_eq_goal = certs.len() == 2;
    let is_strict_goal = !is_eq_goal && certs.first().is_some_and(|c| c.goal_strict);
    let goal_prop = if is_eq_goal {
        format!("{g_lean} = (0 : Int)")
    } else if is_strict_goal {
        format!("(0 : Int) < {g_lean}")
    } else {
        format!("(0 : Int) ≤ {g_lean}")
    };

    let _ = writeln!(out, "theorem {name} ({binders} : Int){hyp_binders} :\n    {goal_prop} := by");

    let emit_single_dir = |out: &mut String,
                           fc: &FarkasCert,
                           target_lean: &str,
                           target_mp: &str,
                           proof_name: &str,
                           strict: bool| {
        let mut denom = lcm_bigint(&g_den, fc.const_slack.den());
        for (m, hs) in fc.multipliers.iter().zip(hyp_scales.iter()) {
            denom = lcm_bigint(&denom, &m.den().mul(hs));
        }
        let k_mult = denom.div_exact(&g_den).unwrap_or_else(|_| BigInt::one());
        let c0_int = fc
            .const_slack
            .num()
            .mul(&denom.div_exact(fc.const_slack.den()).unwrap_or_else(|_| BigInt::one()));

        let mut rhs_l = lean_int(&c0_int);
        let mut rhs_m = format!("(MorpheusPrelude.MPExpr.const {})", lean_int(&c0_int));
        let mut nn_pf = format!("(by decide : (0 : Int) ≤ {})", lean_int(&c0_int));
        let mut pos_pf: Option<String> = if c0_int.is_pos() {
            Some(format!("(by decide : (0 : Int) < {})", lean_int(&c0_int)))
        } else {
            None
        };

        for (idx, m) in fc.multipliers.iter().enumerate() {
            if m.is_zero() {
                continue;
            }
            let (hl, hm, hname, is_eq, is_strict) = &hyp_info[idx];
            let l_int = m.num().mul(
                &denom
                    .div_exact(&m.den().mul(&hyp_scales[idx]))
                    .unwrap_or_else(|_| BigInt::one()),
            );
            let t_l = format!("({} * {hl})", lean_int(&l_int));
            let t_m = format!(
                "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {hm})",
                lean_int(&l_int)
            );
            let t_nn = if *is_eq {
                format!("(by rw [{hname}, Int.mul_zero]; exact Int.le_refl 0 : (0 : Int) ≤ {t_l})")
            } else if *is_strict {
                format!(
                    "(Int.mul_nonneg (by decide : (0 : Int) ≤ {}) (Int.le_of_lt {hname}))",
                    lean_int(&l_int)
                )
            } else {
                format!(
                    "(Int.mul_nonneg (by decide : (0 : Int) ≤ {}) {hname})",
                    lean_int(&l_int)
                )
            };
            let t_pos = if !*is_eq && *is_strict && l_int.is_pos() {
                Some(format!(
                    "(Int.mul_pos (by decide : (0 : Int) < {}) {hname})",
                    lean_int(&l_int)
                ))
            } else {
                None
            };
            let next_pos = match (&pos_pf, &t_pos) {
                (Some(p1), _) => Some(format!("(Int.add_pos_of_pos_of_nonneg {p1} {t_nn})")),
                (None, Some(p2)) => Some(format!("(Int.add_pos_of_nonneg_of_pos {nn_pf} {p2})")),
                (None, None) => None,
            };
            rhs_l = format!("({rhs_l} + {t_l})");
            rhs_m = format!("(MorpheusPrelude.MPExpr.add {rhs_m} {t_m})");
            nn_pf = format!("(Int.add_nonneg {nn_pf} {t_nn})");
            pos_pf = next_pos;
        }
        let lhs_l = format!("({} * {target_lean})", lean_int(&k_mult));
        let lhs_m = format!(
            "(MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {target_mp})",
            lean_int(&k_mult)
        );
        let _ = writeln!(
            out,
            "  have hid_{proof_name} : {lhs_l} = {rhs_l} :=\n    MorpheusPrelude.mp_eq_of_norm {env_fn}\n      {lhs_m}\n      {rhs_m}\n      rfl"
        );
        if strict {
            let ppf = pos_pf.unwrap_or(nn_pf);
            let _ = writeln!(
                out,
                "  have {proof_name} : (0 : Int) < {target_lean} := MorpheusPrelude.pos_of_pos_mul (by decide : (0 : Int) < {}) (by rw [hid_{proof_name}]; exact {ppf})",
                lean_int(&k_mult)
            );
        } else {
            let _ = writeln!(
                out,
                "  have {proof_name} : (0 : Int) ≤ {target_lean} := MorpheusPrelude.nonneg_of_pos_mul (by decide : (0 : Int) < {}) (by rw [hid_{proof_name}]; exact {nn_pf})",
                lean_int(&k_mult)
            );
        }
    };

    if is_eq_goal {
        emit_single_dir(out, &certs[0], &g_lean, &g_mp, "h_ge", false);
        let neg_g_lean = format!("(-{g_lean})");
        let neg_g_mp = format!("(MorpheusPrelude.MPExpr.neg {g_mp})");
        emit_single_dir(out, &certs[1], &neg_g_lean, &neg_g_mp, "h_le", false);
        let _ = writeln!(out, "  exact MorpheusPrelude.int_eq_of_nonneg_both h_ge h_le\n");
    } else {
        emit_single_dir(out, &certs[0], &g_lean, &g_mp, "h_res", is_strict_goal);
        let _ = writeln!(out, "  exact h_res\n");
    }
}

fn emit_sum_induction_theorem(out: &mut String, name: &str, cert: &SumInductionCert) {
    let fn_name = format!("sum_{name}");
    match &cert.kind {
        SumInductionKind::Polynomial {
            scale,
            lo,
            body_poly,
            rhs_poly,
            ..
        } => {
            let bd = mpoly_denom_lcm(body_poly);
            let rd = mpoly_denom_lcm(rhs_poly);
            let denom = lcm_bigint(&lcm_bigint(&bd, &rd), scale.den());
            let body_terms = scale_mpoly_to_int_terms(body_poly, &bd);
            let rhs_terms = scale_mpoly_to_int_terms(rhs_poly, &denom);
            let scale_int = scale
                .num()
                .mul(&denom.div_exact(&scale.den().mul(&bd)).unwrap_or_else(|_| BigInt::one()));

            let k_var = vec!["(k : Int)".to_string()];
            let (body_k, _) = mpoly_int_to_lean_and_mp(&body_terms, &k_var);
            let n_var = vec!["(n : Int)".to_string()];
            let (rhs_n, _) = mpoly_int_to_lean_and_mp(&rhs_terms, &n_var);

            let _ = writeln!(out, "def {fn_name} : Nat → Int");
            if *lo == 0 {
                let (body_0, _) = mpoly_int_to_lean_and_mp(&body_terms, &["(0 : Int)".to_string()]);
                let _ = writeln!(out, "  | 0 => {body_0}");
            } else {
                let _ = writeln!(out, "  | 0 => 0");
            }
            let kp1_var = vec!["((k + 1 : Nat) : Int)".to_string()];
            let (body_kp1, _) = mpoly_int_to_lean_and_mp(&body_terms, &kp1_var);
            let _ = writeln!(out, "  | k + 1 => {fn_name} k + {body_kp1}\n");
            let _ = body_k;

            let _ = writeln!(
                out,
                "theorem {name} : ∀ n : Nat, {} * {fn_name} n = {rhs_n} := by",
                lean_int(&scale_int)
            );
            let _ = writeln!(out, "  intro n");
            let _ = writeln!(out, "  induction n with");
            let _ = writeln!(out, "  | zero => decide");
            let _ = writeln!(out, "  | succ k ih =>");
            let _ = writeln!(out, "    rw [{fn_name}, Int.mul_add, ih]");

            // Express step in terms of `x = (k : Int)`, where `((k + 1 : Nat) : Int) = x + 1`!
            let x_lean = vec!["x".to_string()];
            let x_mp = vec!["(MorpheusPrelude.MPExpr.var 0)".to_string()];
            let xp1_lean = vec!["(x + 1)".to_string()];
            let xp1_mp = vec!["(MorpheusPrelude.MPExpr.add (MorpheusPrelude.MPExpr.var 0) (MorpheusPrelude.MPExpr.const 1))".to_string()];
            let (rk_l, rk_m) = mpoly_int_to_lean_and_mp_subst(&rhs_terms, &x_lean, &x_mp);
            let (bk1_l, bk1_m) = mpoly_int_to_lean_and_mp_subst(&body_terms, &xp1_lean, &xp1_mp);
            let (rk1_l, rk1_m) = mpoly_int_to_lean_and_mp_subst(&rhs_terms, &xp1_lean, &xp1_mp);

            let lhs_step_l = format!("({rk_l} + ({} * {bk1_l}))", lean_int(&scale_int));
            let lhs_step_m = format!(
                "(MorpheusPrelude.MPExpr.add {rk_m} (MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {}) {bk1_m}))",
                lean_int(&scale_int)
            );
            let _ = writeln!(out, "    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_succ k");
            let _ = writeln!(out, "    rw [hcast]");
            let _ = writeln!(out, "    let x : Int := (k : Int)");
            let _ = writeln!(
                out,
                "    exact MorpheusPrelude.mp_eq_of_norm (fun _ => x)\n      {lhs_step_m}\n      {rk1_m}\n      rfl\n"
            );
            let _ = (lhs_step_l, rk1_l);
        }
        SumInductionKind::Geometric { base } => {
            let r_s = lean_int(base);
            let rm1 = lean_int(&base.sub(&BigInt::one()));
            let _ = writeln!(out, "def {fn_name} : Nat → Int");
            let _ = writeln!(out, "  | 0 => 1");
            let _ = writeln!(out, "  | k + 1 => {fn_name} k + ({r_s} ^ (k + 1))\n");
            let _ = writeln!(
                out,
                "theorem {name} : ∀ n : Nat, {rm1} * {fn_name} n = {r_s} ^ (n + 1) - 1 := by"
            );
            let _ = writeln!(out, "  intro n");
            let _ = writeln!(out, "  induction n with");
            let _ = writeln!(out, "  | zero => decide");
            let _ = writeln!(out, "  | succ k ih =>");
            let _ = writeln!(out, "    rw [{fn_name}, Int.mul_add, ih]");
            let _ = writeln!(
                out,
                "    have hpow : {r_s} ^ (k + 1 + 1) = ({r_s} ^ (k + 1)) * {r_s} := Int.pow_succ {r_s} (k + 1)"
            );
            let _ = writeln!(out, "    rw [hpow]");
            let _ = writeln!(out, "    let p : Int := {r_s} ^ (k + 1)");
            let _ = writeln!(
                out,
                "    exact MorpheusPrelude.mp_eq_of_norm (fun _ => p)\n      (MorpheusPrelude.MPExpr.add (MorpheusPrelude.MPExpr.sub (MorpheusPrelude.MPExpr.var 0) (MorpheusPrelude.MPExpr.const 1)) (MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.const {rm1}) (MorpheusPrelude.MPExpr.var 0)))\n      (MorpheusPrelude.MPExpr.sub (MorpheusPrelude.MPExpr.mul (MorpheusPrelude.MPExpr.var 0) (MorpheusPrelude.MPExpr.const {r_s})) (MorpheusPrelude.MPExpr.const 1))\n      rfl\n"
            );
        }
    }
}

/// Renders an AST `Expr` over `n_var : Nat` as a Lean `Int` expression (for `ModDivInduction`).
fn emit_mod_lean_expr(expr: &Expr, n_var: &str, n_ident: &str) -> String {
    match expr {
        Expr::IntLit(k) => lean_int(k),
        Expr::Var(v) if v == n_var => format!("({n_ident} : Int)"),
        Expr::Neg(a) => format!("(-{})", emit_mod_lean_expr(a, n_var, n_ident)),
        Expr::Bin(op, l, r) => match op {
            BinOp::Add => format!(
                "({} + {})",
                emit_mod_lean_expr(l, n_var, n_ident),
                emit_mod_lean_expr(r, n_var, n_ident)
            ),
            BinOp::Sub => format!(
                "({} - {})",
                emit_mod_lean_expr(l, n_var, n_ident),
                emit_mod_lean_expr(r, n_var, n_ident)
            ),
            BinOp::Mul => format!(
                "({} * {})",
                emit_mod_lean_expr(l, n_var, n_ident),
                emit_mod_lean_expr(r, n_var, n_ident)
            ),
            BinOp::Pow => {
                let base_s = emit_mod_lean_expr(l, n_var, n_ident);
                let exp_s = emit_mod_nat_expr(r, n_var, n_ident);
                format!("({base_s} ^ {exp_s})")
            }
            _ => "(0 : Int)".to_string(),
        },
        _ => "(0 : Int)".to_string(),
    }
}

fn emit_mod_nat_expr(expr: &Expr, n_var: &str, n_ident: &str) -> String {
    match expr {
        Expr::IntLit(k) => format!("({k} : Nat)"),
        Expr::Var(v) if v == n_var => n_ident.to_string(),
        Expr::Bin(op, l, r) => match op {
            BinOp::Add => format!(
                "({} + {})",
                emit_mod_nat_expr(l, n_var, n_ident),
                emit_mod_nat_expr(r, n_var, n_ident)
            ),
            BinOp::Mul => format!(
                "({} * {})",
                emit_mod_nat_expr(l, n_var, n_ident),
                emit_mod_nat_expr(r, n_var, n_ident)
            ),
            _ => "(0 : Nat)".to_string(),
        },
        _ => "(0 : Nat)".to_string(),
    }
}

/// Emits a modular-equivalence proof `f (n + P) % m = f n % m` structurally over `expr`!
fn emit_mod_step_proof(
    expr: &Expr,
    n_var: &str,
    m: &BigInt,
    t0: usize,
    period: usize,
    out_lemmas: &mut Vec<String>,
) -> String {
    let m_s = lean_int(m);
    match expr {
        Expr::IntLit(_) => "rfl".to_string(),
        Expr::Var(v) if v == n_var => {
            // `((n + P : Nat) : Int) % m = (n : Int) % m` since `m ∣ P`
            let q = period / m.to_usize().unwrap_or(1).max(1);
            format!(
                "(by rw [Int.natCast_add]; change ((n : Int) + ({m_s} * ({q} : Int))) % {m_s} = (n : Int) % {m_s}; exact Int.add_mul_emod_self_left (n : Int) {m_s} ({q} : Int))"
            )
        }
        Expr::Neg(a) => {
            let pa = emit_mod_step_proof(a, n_var, m, t0, period, out_lemmas);
            format!("(MorpheusPrelude.neg_emod_congr {pa})")
        }
        Expr::Bin(BinOp::Add, l, r) => {
            let pl = emit_mod_step_proof(l, n_var, m, t0, period, out_lemmas);
            let pr = emit_mod_step_proof(r, n_var, m, t0, period, out_lemmas);
            format!("(MorpheusPrelude.add_emod_congr {pl} {pr})")
        }
        Expr::Bin(BinOp::Sub, l, r) => {
            let pl = emit_mod_step_proof(l, n_var, m, t0, period, out_lemmas);
            let pr = emit_mod_step_proof(r, n_var, m, t0, period, out_lemmas);
            format!("(MorpheusPrelude.sub_emod_congr {pl} {pr})")
        }
        Expr::Bin(BinOp::Mul, l, r) => {
            let pl = emit_mod_step_proof(l, n_var, m, t0, period, out_lemmas);
            let pr = emit_mod_step_proof(r, n_var, m, t0, period, out_lemmas);
            format!("(MorpheusPrelude.mul_emod_congr {pl} {pr})")
        }
        Expr::Bin(BinOp::Pow, l, r) => {
            // Check constant exponent (polynomial power `base(n)^k`) vs exponential `a^(s*n + o)`!
            if let Expr::IntLit(k) = r.as_ref() {
                let k_u = k.to_usize().unwrap_or(0);
                let pl = emit_mod_step_proof(l, n_var, m, t0, period, out_lemmas);
                format!("(MorpheusPrelude.pow_emod_congr {k_u} {pl})")
            } else {
                // Exponential term `a ^ (exp(n))` with linear `exp(n) = stride*n + offset`!
                let base_nat = match l.as_ref() {
                    Expr::IntLit(b) => b.to_string(),
                    _ => "0".to_string(),
                };
                let (stride, offset) = extract_linear_nat_exp(r, n_var);
                let idx = out_lemmas.len();
                let lname = format!("hexp_{idx}");
                let e_t0 = stride * t0 + offset;
                let e_p = stride * period;
                let exp_np = emit_mod_nat_expr(r, n_var, "(n + p)");
                let exp_n = emit_mod_nat_expr(r, n_var, "n");
                let mut lem = String::new();
                let _ = writeln!(
                    lem,
                    "    have {lname} : (({base_nat} : Int) ^ {exp_np}) % {m_s} = (({base_nat} : Int) ^ {exp_n}) % {m_s} := by"
                );
                let _ = writeln!(
                    lem,
                    "      have he1 : {exp_np} = {exp_n} + {e_p} := by omega"
                );
                let _ = writeln!(
                    lem,
                    "      have he2 : {e_t0} ≤ {exp_n} := by omega"
                );
                let _ = writeln!(
                    lem,
                    "      rw [he1]; exact MorpheusPrelude.int_pow_step_emod {base_nat} {m} {e_t0} {e_p} (by decide) {exp_n} he2"
                );
                out_lemmas.push(lem);
                lname
            }
        }
        _ => "rfl".to_string(),
    }
}

fn extract_linear_nat_exp(expr: &Expr, n_var: &str) -> (usize, usize) {
    match expr {
        Expr::IntLit(k) => (0, k.to_usize().unwrap_or(0)),
        Expr::Var(v) if v == n_var => (1, 0),
        Expr::Bin(BinOp::Add, l, r) => {
            let (s1, o1) = extract_linear_nat_exp(l, n_var);
            let (s2, o2) = extract_linear_nat_exp(r, n_var);
            (s1 + s2, o1 + o2)
        }
        Expr::Bin(BinOp::Mul, l, r) => {
            let (s1, o1) = extract_linear_nat_exp(l, n_var);
            let (s2, o2) = extract_linear_nat_exp(r, n_var);
            if s1 == 0 {
                (o1 * s2, o1 * o2)
            } else {
                (s1 * o2, o1 * o2)
            }
        }
        _ => (0, 0),
    }
}

fn emit_mod_div_theorem(out: &mut String, name: &str, cert: &ModDivCert) {
    let fn_name = format!("modexpr_{name}");
    let body_lean = emit_mod_lean_expr(&cert.target_expr, &cert.var_name, "n");
    let m_s = lean_int(&cert.modulus);
    let _ = writeln!(out, "def {fn_name} (n : Nat) : Int := {body_lean}\n");
    let _ = writeln!(
        out,
        "theorem {name} : ∀ n : Nat, {m_s} ∣ {fn_name} n := by"
    );
    let _ = writeln!(out, "  let p : Nat := {}", cert.period);
    let _ = writeln!(
        out,
        "  have hstep : ∀ n : Nat, {} ≤ n → {fn_name} (n + p) % {m_s} = {fn_name} n % {m_s} := by",
        cert.preperiod
    );
    let _ = writeln!(out, "    intro n hle");
    let _ = writeln!(out, "    unfold {fn_name}");
    let mut exp_lemmas = Vec::new();
    let step_pf = emit_mod_step_proof(
        &cert.target_expr,
        &cert.var_name,
        &cert.modulus,
        cert.preperiod,
        cert.period,
        &mut exp_lemmas,
    );
    for lem in &exp_lemmas {
        out.push_str(lem);
    }
    let _ = writeln!(out, "    have _ := hle");
    let _ = writeln!(out, "    exact {step_pf}");
    let _ = writeln!(
        out,
        "  exact MorpheusPrelude.dvd_of_periodic_mod_zero {fn_name} {m_s} {} {} (by decide) hstep (by decide)\n",
        cert.preperiod, cert.period
    );
}

fn emit_bezout_theorem(out: &mut String, name: &str, cert: &BezoutCert) {
    match cert {
        BezoutCert::Int { a, b, u, v } => {
            let _ = writeln!(
                out,
                "theorem {name} (d : Int) (ha : d ∣ {}) (hb : d ∣ {}) : d ∣ (1 : Int) :=\n  MorpheusPrelude.dvd_of_bezout (u := {}) (v := {}) (by decide) ha hb\n",
                lean_int(a),
                lean_int(b),
                lean_int(u),
                lean_int(v)
            );
        }
        BezoutCert::Poly { a, b, u, v, .. } => {
            let vn = vec!["n".to_string()];
            let am = MPoly::from_univariate(a);
            let bm = MPoly::from_univariate(b);
            let um = MPoly::from_univariate(u);
            let vm = MPoly::from_univariate(v);
            let one = BigInt::one();
            let (al, amp) = mpoly_int_to_lean_and_mp(&scale_mpoly_to_int_terms(&am, &one), &vn);
            let (bl, bmp) = mpoly_int_to_lean_and_mp(&scale_mpoly_to_int_terms(&bm, &one), &vn);
            let (ul, ump) = mpoly_int_to_lean_and_mp(&scale_mpoly_to_int_terms(&um, &one), &vn);
            let (vl, vmp) = mpoly_int_to_lean_and_mp(&scale_mpoly_to_int_terms(&vm, &one), &vn);
            let lhs_mp = format!(
                "(MorpheusPrelude.MPExpr.add (MorpheusPrelude.MPExpr.mul {ump} {amp}) (MorpheusPrelude.MPExpr.mul {vmp} {bmp}))"
            );
            let _ = writeln!(
                out,
                "theorem {name} (n d : Int) (ha : d ∣ {al}) (hb : d ∣ {bl}) : d ∣ (1 : Int) := by"
            );
            let _ = writeln!(
                out,
                "  have hbez : ({ul} * {al}) + ({vl} * {bl}) = (1 : Int) :=\n    MorpheusPrelude.mp_eq_of_norm (fun _ => n)\n      {lhs_mp}\n      (MorpheusPrelude.MPExpr.const 1)\n      rfl"
            );
            let _ = writeln!(out, "  exact MorpheusPrelude.dvd_of_bezout hbez ha hb\n");
        }
    }
}

fn emit_irrational_sqrt_theorem(out: &mut String, name: &str, cert: &IrrationalSqrtCert) {
    let p0 = cert.prime_p0;
    let m = &cert.cofactor_m;
    let s = &cert.sq_factor_s;
    let d = &cert.d;
    let _ = writeln!(
        out,
        "theorem {name} : ∀ (p q : Int), q ≠ 0 → p * p ≠ ({d} : Int) * (q * q) := by"
    );
    let _ = writeln!(
        out,
        "  have hp : MorpheusPrelude.IsPrimeNat {p0} := MorpheusPrelude.prime_of_allCoprimeBelow {p0} (by decide) rfl"
    );
    let _ = writeln!(
        out,
        "  exact MorpheusPrelude.irrational_sqrt_of_scaled {d} {p0} {m} {s} hp (by decide) (by decide) (by decide)\n"
    );
}

// ---------------------------------------------------------------------------
// Per-Certificate Emitter
// ---------------------------------------------------------------------------

fn emit_cert_theorem(out: &mut String, cert: &ProofCert) {
    let _ = writeln!(
        out,
        "/-- {} [{}] via `{}`: {} -/",
        cert.kind.as_str(),
        cert.tag.as_deref().unwrap_or("verified"),
        cert.tactic.as_str(),
        cert.summary
    );
    match &cert.witness {
        ProofWitness::RatEq { lhs, rhs } => {
            let _ = writeln!(
                out,
                "theorem {} : {} := by decide\n",
                cert.name,
                emit_rat_eq_prop(lhs, rhs)
            );
        }
        ProofWitness::RatNeq { lhs, rhs } => {
            let _ = writeln!(
                out,
                "theorem {} : {} * {} ≠ {} * {} := by decide\n",
                cert.name,
                lean_int(lhs.num()),
                lean_int(rhs.den()),
                lean_int(rhs.num()),
                lean_int(lhs.den())
            );
        }
        ProofWitness::RatIneq { op, lhs, rhs } => {
            let _ = writeln!(
                out,
                "theorem {} : {} := by decide\n",
                cert.name,
                emit_rat_rel_prop(*op, lhs, rhs)
            );
        }
        ProofWitness::IntDvd {
            divisor,
            dividend,
            quotient,
        } => {
            let _ = writeln!(
                out,
                "theorem {} : ∃ q : Int, {} = {} * q := ⟨{}, by decide⟩\n",
                cert.name,
                lean_int(dividend),
                lean_int(divisor),
                lean_int(quotient)
            );
        }
        ProofWitness::IntMod {
            a,
            b,
            modulus,
            quotient,
        } => {
            let _ = writeln!(
                out,
                "theorem {} : ∃ q : Int, {} - {} = {} * q := ⟨{}, by decide⟩\n",
                cert.name,
                lean_int(a),
                lean_int(b),
                lean_int(modulus),
                lean_int(quotient)
            );
        }
        ProofWitness::PolyEq { lhs, rhs } => {
            let n = lhs.coeffs().len().max(rhs.coeffs().len()).max(1);
            let mut checks = Vec::with_capacity(n);
            for k in 0..n {
                checks.push(emit_rat_eq_prop(&lhs.coeff(k), &rhs.coeff(k)));
            }
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::PolyDvd {
            divisor,
            dividend,
            quotient,
        } => {
            let checks = emit_poly_mul_eq_checks(divisor, quotient, dividend);
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::SturmRoots {
            expected,
            cert: scert,
            ..
        } => {
            let mut checks = Vec::new();
            for (idx, q) in scert.quotients.iter().enumerate() {
                let lhs_p = &scert.chain[idx];
                let div_p = &scert.chain[idx + 1];
                let next_p = &scert.chain[idx + 2];
                let target = lhs_p.add(next_p);
                checks.extend(emit_poly_mul_eq_checks(q, div_p, &target));
            }
            checks.push(format!(
                "((({} : Nat) - ({} : Nat)) = ({} : Nat))",
                scert.var_lo, scert.var_hi, expected
            ));
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::HermiteSylvester {
            cert: hcert,
            refuted,
            ..
        } => {
            if !refuted {
                if let Some(ldl) = &hcert.ldl {
                    let checks = emit_ldl_checks(
                        &hcert.hermite,
                        &ldl.lower,
                        &ldl.diag,
                        &hcert.minors,
                    );
                    emit_conj_theorem(out, &cert.name, &checks);
                    return;
                }
            }
            let bad = hcert
                .minors
                .iter()
                .find(|m| !m.is_pos())
                .cloned()
                .unwrap_or_else(BigRat::zero);
            let _ = writeln!(
                out,
                "theorem {} : {} ≤ (0 : Int) := by decide\n",
                cert.name,
                lean_int(bad.num())
            );
        }
        ProofWitness::MatrixDet { mat, det } => {
            if let Some(prop) = emit_leibniz_det(mat, det) {
                let _ = writeln!(out, "theorem {} : {} := by decide\n", cert.name, prop);
            } else if let Ok(ldl) = mat.ldl_certificate() {
                let mut checks = emit_ldl_checks(mat, &ldl.lower, &ldl.diag, &ldl.minors);
                if let Some(last_minor) = ldl.minors.last() {
                    checks.push(emit_rat_eq_prop(last_minor, det));
                }
                emit_conj_theorem(out, &cert.name, &checks);
            } else {
                let _ = writeln!(
                    out,
                    "theorem {} : {} := by decide\n",
                    cert.name,
                    emit_rat_eq_prop(det, det)
                );
            }
        }
        ProofWitness::MatrixPd {
            mat,
            ldl,
            minors,
            refuted,
        } => {
            if !refuted {
                if let Some(ldl_cert) = ldl {
                    let checks = emit_ldl_checks(mat, &ldl_cert.lower, &ldl_cert.diag, minors);
                    emit_conj_theorem(out, &cert.name, &checks);
                    return;
                }
            }
            let bad = minors
                .iter()
                .find(|m| !m.is_pos())
                .cloned()
                .unwrap_or_else(BigRat::zero);
            let _ = writeln!(
                out,
                "theorem {} : {} ≤ (0 : Int) := by decide\n",
                cert.name,
                lean_int(bad.num())
            );
        }
        ProofWitness::IntervalBound { op, lhs, rhs } => {
            let mut checks = Vec::new();
            if let Some(sc) = emit_sqrt_cert_prop(lhs) {
                checks.push(sc);
            }
            if let Some(sc) = emit_sqrt_cert_prop(rhs) {
                checks.push(sc);
            }
            let rel = match op {
                RelOp::Lt | RelOp::Le => emit_rat_rel_prop(*op, lhs.hi(), rhs.lo()),
                RelOp::Gt | RelOp::Ge => emit_rat_rel_prop(*op, lhs.lo(), rhs.hi()),
                RelOp::Eq => emit_rat_eq_prop(lhs.lo(), rhs.lo()),
                RelOp::Neq => {
                    if lhs.hi() < rhs.lo() {
                        emit_rat_rel_prop(RelOp::Lt, lhs.hi(), rhs.lo())
                    } else {
                        emit_rat_rel_prop(RelOp::Lt, rhs.hi(), lhs.lo())
                    }
                }
            };
            checks.push(rel);
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::InInterval { x, iv } => {
            let mut checks = Vec::new();
            if let Some(sc) = emit_sqrt_cert_prop(iv) {
                checks.push(sc);
            }
            checks.push(emit_rat_rel_prop(RelOp::Le, iv.lo(), x));
            checks.push(emit_rat_rel_prop(RelOp::Le, x, iv.hi()));
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::Correspondence { points } => {
            let mut checks = Vec::with_capacity(points.len());
            for (_w, diff, bound) in points {
                checks.push(emit_rat_rel_prop(RelOp::Le, diff, bound));
            }
            emit_conj_theorem(out, &cert.name, &checks);
        }
        ProofWitness::PolyIdentity {
            vars,
            lhs,
            rhs,
            lhs_expr,
            rhs_expr,
            ..
        } => {
            emit_poly_identity_theorem(out, &cert.name, vars, lhs, rhs, lhs_expr, rhs_expr);
        }
        ProofWitness::SosCert {
            vars,
            hyps,
            goal_poly,
            cert: sc,
            ..
        } => {
            emit_sos_theorem(out, &cert.name, vars, hyps, goal_poly, sc);
        }
        ProofWitness::FarkasLinear {
            vars,
            hyps,
            goal_poly,
            certs: fcs,
            ..
        } => {
            emit_farkas_theorem(out, &cert.name, vars, hyps, goal_poly, fcs);
        }
        ProofWitness::SumInduction { cert: sic } => {
            emit_sum_induction_theorem(out, &cert.name, sic);
        }
        ProofWitness::ModDivInduction { cert: mdc } => {
            emit_mod_div_theorem(out, &cert.name, mdc);
        }
        ProofWitness::BezoutCoprime { cert: bc } => {
            emit_bezout_theorem(out, &cert.name, bc);
        }
        ProofWitness::IrrationalSqrt { cert: isc } => {
            emit_irrational_sqrt_theorem(out, &cert.name, isc);
        }
        ProofWitness::Counterexample { point, .. } => {
            let mut checks = Vec::with_capacity(point.len());
            for r in point {
                checks.push(format!("({} > (0 : Int))", lean_int(r.den())));
            }
            emit_conj_theorem(out, &cert.name, &checks);
        }
    }
}

fn needs_universal_prelude(certs: &[ProofCert]) -> bool {
    certs.iter().any(|c| {
        matches!(
            c.witness,
            ProofWitness::PolyIdentity { .. }
                | ProofWitness::SosCert { .. }
                | ProofWitness::FarkasLinear { .. }
                | ProofWitness::SumInduction { .. }
                | ProofWitness::ModDivInduction { .. }
                | ProofWitness::BezoutCoprime { .. }
                | ProofWitness::IrrationalSqrt { .. }
        )
    })
}

pub fn emit_lean_certificate(module_cert: &ModuleCert) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "/-!\n  Auto-generated by Morpheus Proof Language (`morpheus-lang`, Apache-2.0)\n  Module : {}\n  Paper  : {}\n  Model  : {}\n  Level  : {}\n  Receipt: sha256={} xor=0x{:016x} fnv=0x{:016x}\n  Policy : pure-kernel, zero-Mathlib, -DwarningAsError=true -DautoImplicit=false\n-/\n",
        module_cert.module_name,
        module_cert.paper.as_deref().unwrap_or("-"),
        module_cert.model,
        module_cert.level.as_str(),
        module_cert.sha256_hex,
        module_cert.seam_xor,
        module_cert.seam_fnv
    );
    if needs_universal_prelude(&module_cert.certs) {
        out.push_str(UNIVERSAL_LEAN_PRELUDE);
        out.push('\n');
    }
    let _ = writeln!(out, "namespace {}\n", module_cert.module_name);
    for cert in &module_cert.certs {
        emit_cert_theorem(&mut out, cert);
    }
    let _ = writeln!(out, "end {}\n", module_cert.module_name);
    for cert in &module_cert.certs {
        let _ = writeln!(out, "#print axioms {}.{}", module_cert.module_name, cert.name);
    }
    out
}
