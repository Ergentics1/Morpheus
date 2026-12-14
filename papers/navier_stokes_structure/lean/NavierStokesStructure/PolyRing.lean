module

/-
Zero-Axiom Structurally Recursive Reflected Integer Polynomial Normalizer (Paper #17 §8.1).
Every recursive function is structurally recursive on a single list argument
(no `WellFounded.fix`), so `PolyExpr.norm` reduces directly in the Lean 4 kernel
with ZERO axioms (`[propext]` — no `Classical.choice`, no `sorryAx`, no `ofReduceBool`).
-/

@[expose] public section

namespace NavierStokesStructure

/-- Abstract syntax tree for integer polynomials in `Nat`-indexed variables. -/
inductive PolyExpr where
  | const : Int → PolyExpr
  | var   : Nat → PolyExpr
  | add   : PolyExpr → PolyExpr → PolyExpr
  | sub   : PolyExpr → PolyExpr → PolyExpr
  | neg   : PolyExpr → PolyExpr
  | mul   : PolyExpr → PolyExpr → PolyExpr

/-- Direct denotation of a `PolyExpr` under a variable assignment `env`. -/
def PolyExpr.eval (env : Nat → Int) : PolyExpr → Int
  | .const c => c
  | .var i   => env i
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a   => -(a.eval env)
  | .mul a b => a.eval env * b.eval env

/-- Canonical monomial represented as a sorted list of variable indices. -/
abbrev Mono := List Nat

def Mono.eval (env : Nat → Int) : Mono → Int
  | []      => 1
  | v :: vs => env v * Mono.eval env vs

def Mono.insert (x : Nat) : Mono → Mono
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: Mono.insert x ys

def Mono.mul : Mono → Mono → Mono
  | [], ys      => ys
  | x :: xs, ys => Mono.insert x (Mono.mul xs ys)

def Mono.cmp : Mono → Mono → Ordering
  | [], []         => .eq
  | [], _ :: _     => .lt
  | _ :: _, []     => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt
    else if x > y then .gt
    else Mono.cmp xs ys

theorem Mono.eval_insert (env : Nat → Int) (x : Nat) : ∀ (ys : Mono),
    Mono.eval env (Mono.insert x ys) = env x * Mono.eval env ys
  | [] => by simp [Mono.insert, Mono.eval]
  | y :: ys => by
    unfold Mono.insert
    split
    · rfl
    · simp only [Mono.eval]
      rw [Mono.eval_insert env x ys, Int.mul_left_comm]

theorem Mono.eval_mul (env : Nat → Int) : ∀ (xs ys : Mono),
    Mono.eval env (Mono.mul xs ys) = Mono.eval env xs * Mono.eval env ys
  | [], ys => by simp [Mono.mul, Mono.eval]
  | x :: xs, ys => by
    simp only [Mono.mul, Mono.eval]
    rw [Mono.eval_insert, Mono.eval_mul env xs ys, Int.mul_assoc]

theorem Mono.cmp_eq_iff : ∀ {xs ys : Mono}, Mono.cmp xs ys = .eq → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Mono.cmp] at h
  | _ :: _, [], h => by simp [Mono.cmp] at h
  | x :: xs, y :: ys, h => by
    unfold Mono.cmp at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i hlt hgt
        have hxy : x = y := Nat.le_antisymm (Nat.not_lt.mp hgt) (Nat.not_lt.mp hlt)
        subst hxy
        exact congrArg (x :: ·) (Mono.cmp_eq_iff h)

/-- Canonical normal form: sorted list of `(monomial, non-zero coeff)` pairs. -/
abbrev NormPoly := List (Mono × Int)

def NormPoly.eval (env : Nat → Int) : NormPoly → Int
  | []           => 0
  | (m, c) :: ts => c * Mono.eval env m + NormPoly.eval env ts

def NormPoly.insertTerm (m : Mono) (c : Int) : NormPoly → NormPoly
  | [] => if c = 0 then [] else [(m, c)]
  | (m2, c2) :: ts =>
    match Mono.cmp m m2 with
    | .lt => if c = 0 then (m2, c2) :: ts else (m, c) :: (m2, c2) :: ts
    | .gt => (m2, c2) :: NormPoly.insertTerm m c ts
    | .eq =>
      let s := c + c2
      if s = 0 then ts else (m2, s) :: ts

def NormPoly.add : NormPoly → NormPoly → NormPoly
  | [], ys           => ys
  | (m, c) :: xs, ys => NormPoly.insertTerm m c (NormPoly.add xs ys)

def NormPoly.neg : NormPoly → NormPoly
  | []           => []
  | (m, c) :: ts => (m, -c) :: NormPoly.neg ts

def NormPoly.mulTerm (m : Mono) (c : Int) : NormPoly → NormPoly
  | []             => []
  | (m2, c2) :: ts => NormPoly.insertTerm (Mono.mul m m2) (c * c2) (NormPoly.mulTerm m c ts)

def NormPoly.mul : NormPoly → NormPoly → NormPoly
  | [], _            => []
  | (m, c) :: xs, ys => NormPoly.add (NormPoly.mulTerm m c ys) (NormPoly.mul xs ys)

theorem NormPoly.eval_insertTerm (env : Nat → Int) (m : Mono) (c : Int) : ∀ (ys : NormPoly),
    NormPoly.eval env (NormPoly.insertTerm m c ys) = c * Mono.eval env m + NormPoly.eval env ys
  | [] => by
    unfold NormPoly.insertTerm
    cases (decEq c 0) with
    | isTrue hz => simp [hz, NormPoly.eval]
    | isFalse hz => simp [hz, NormPoly.eval]
  | (m2, c2) :: ts => by
    unfold NormPoly.insertTerm
    cases hcmp : Mono.cmp m m2 with
    | lt =>
      dsimp only
      cases (decEq c 0) with
      | isTrue hz => simp [hz, NormPoly.eval]
      | isFalse hz => simp [hz, NormPoly.eval]
    | gt =>
      dsimp only
      simp only [NormPoly.eval]
      rw [NormPoly.eval_insertTerm env m c ts, Int.add_left_comm]
    | eq =>
      dsimp only
      have hm : m = m2 := Mono.cmp_eq_iff hcmp
      subst hm
      cases (decEq (c + c2) 0) with
      | isTrue hz =>
        simp only [hz, ↓reduceIte, NormPoly.eval]
        rw [← Int.add_assoc, ← Int.add_mul, hz, Int.zero_mul, Int.zero_add]
      | isFalse hz =>
        simp only [hz, ↓reduceIte, NormPoly.eval]
        rw [Int.add_mul, Int.add_assoc]

theorem NormPoly.eval_add (env : Nat → Int) : ∀ (xs ys : NormPoly),
    NormPoly.eval env (NormPoly.add xs ys) = NormPoly.eval env xs + NormPoly.eval env ys
  | [], ys => by simp [NormPoly.add, NormPoly.eval]
  | (m, c) :: xs, ys => by
    simp only [NormPoly.add, NormPoly.eval]
    rw [NormPoly.eval_insertTerm, NormPoly.eval_add env xs ys, Int.add_assoc]

theorem NormPoly.eval_neg (env : Nat → Int) : ∀ (xs : NormPoly),
    NormPoly.eval env (NormPoly.neg xs) = -(NormPoly.eval env xs)
  | [] => by simp [NormPoly.neg, NormPoly.eval]
  | (m, c) :: xs => by
    simp only [NormPoly.neg, NormPoly.eval]
    rw [NormPoly.eval_neg env xs, Int.neg_mul, Int.neg_add]

theorem NormPoly.eval_mulTerm (env : Nat → Int) (m : Mono) (c : Int) : ∀ (ys : NormPoly),
    NormPoly.eval env (NormPoly.mulTerm m c ys) = (c * Mono.eval env m) * NormPoly.eval env ys
  | [] => by simp [NormPoly.mulTerm, NormPoly.eval]
  | (m2, c2) :: ys => by
    simp only [NormPoly.mulTerm, NormPoly.eval]
    rw [NormPoly.eval_insertTerm, NormPoly.eval_mulTerm env m c ys, Mono.eval_mul, Int.mul_add]
    have hterm : (c * Mono.eval env m) * (c2 * Mono.eval env m2) =
        (c * c2) * (Mono.eval env m * Mono.eval env m2) := by
      rw [Int.mul_assoc, Int.mul_left_comm (Mono.eval env m) c2 (Mono.eval env m2), ← Int.mul_assoc]
    rw [hterm]

theorem NormPoly.eval_mul (env : Nat → Int) : ∀ (xs ys : NormPoly),
    NormPoly.eval env (NormPoly.mul xs ys) = NormPoly.eval env xs * NormPoly.eval env ys
  | [], _ => by simp [NormPoly.mul, NormPoly.eval]
  | (m, c) :: xs, ys => by
    simp only [NormPoly.mul, NormPoly.eval]
    rw [NormPoly.eval_add, NormPoly.eval_mulTerm, NormPoly.eval_mul env xs ys, Int.add_mul]

/-- Normalize an arbitrary `PolyExpr` to canonical `NormPoly`. -/
def PolyExpr.norm : PolyExpr → NormPoly
  | .const c => if c = 0 then [] else [([], c)]
  | .var i   => [([i], 1)]
  | .add a b => NormPoly.add a.norm b.norm
  | .sub a b => NormPoly.add a.norm (NormPoly.neg b.norm)
  | .neg a   => NormPoly.neg a.norm
  | .mul a b => NormPoly.mul a.norm b.norm

/-- Soundness of reflected integer polynomial normalization (zero Classical.choice). -/
theorem PolyExpr.eval_norm (env : Nat → Int) : ∀ (e : PolyExpr),
    NormPoly.eval env e.norm = e.eval env
  | .const c => by
    unfold PolyExpr.norm PolyExpr.eval
    cases (decEq c 0) with
    | isTrue hz => simp [hz, NormPoly.eval]
    | isFalse hz => simp [hz, NormPoly.eval, Mono.eval]
  | .var i => by simp [PolyExpr.norm, PolyExpr.eval, NormPoly.eval, Mono.eval]
  | .add a b => by
    simp only [PolyExpr.norm, PolyExpr.eval]
    rw [NormPoly.eval_add, PolyExpr.eval_norm env a, PolyExpr.eval_norm env b]
  | .sub a b => by
    simp only [PolyExpr.norm, PolyExpr.eval]
    rw [NormPoly.eval_add, NormPoly.eval_neg, PolyExpr.eval_norm env a, PolyExpr.eval_norm env b, ← Int.sub_eq_add_neg]
  | .neg a => by
    simp only [PolyExpr.norm, PolyExpr.eval]
    rw [NormPoly.eval_neg, PolyExpr.eval_norm env a]
  | .mul a b => by
    simp only [PolyExpr.norm, PolyExpr.eval]
    rw [NormPoly.eval_mul, PolyExpr.eval_norm env a, PolyExpr.eval_norm env b]

/-- Reflection bridge: equal normal forms imply equal integer evaluations (zero axioms). -/
theorem PolyExpr.eq_of_norm_eq (env : Nat → Int) (a b : PolyExpr) (h : a.norm = b.norm) :
    a.eval env = b.eval env := by
  rw [← PolyExpr.eval_norm env a, ← PolyExpr.eval_norm env b, h]

instance : Add PolyExpr := ⟨PolyExpr.add⟩
instance : Sub PolyExpr := ⟨PolyExpr.sub⟩
instance : Neg PolyExpr := ⟨PolyExpr.neg⟩
instance : Mul PolyExpr := ⟨PolyExpr.mul⟩

end NavierStokesStructure
