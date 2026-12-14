module

public import NavierStokesStructure.PolyRing

/-!
# Paper #17 Core Analytical, Spectral, Geometric, and Harmonic Theorems (Zero-Axiom Constructive Lean 4.36.0)

Every theorem in this module is proved universally over `Int` / `Nat` with ZERO
Mathlib dependencies, ZERO `Classical.choice`, ZERO `sorryAx`, and ZERO
`Lean.ofReduceBool`, using the zero-axiom reflected integer polynomial normalizer
`NavierStokesStructure.PolyExpr` (§8.1).
-/

@[expose] public section

namespace NavierStokesStructure

/-- 3D integer vector for exact geometric identities. -/
structure Vec3I where
  x : Int
  y : Int
  z : Int

def vdot (u v : Vec3I) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def vnorm2 (u : Vec3I) : Int := vdot u u
def vcross (u v : Vec3I) : Vec3I :=
  { x := u.y * v.z - u.z * v.y
    y := u.z * v.x - u.x * v.z
    z := u.x * v.y - u.y * v.x }
def vdet (a b c : Vec3I) : Int := vdot a (vcross b c)

/-- 3x3 integer matrix for Okubo-Weiss & Leray spectral projection. -/
structure Mat3I where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

def m3Trace (m : Mat3I) : Int := m.a11 + m.a22 + m.a33
def m3Frob2 (m : Mat3I) : Int :=
  m.a11 * m.a11 + m.a12 * m.a12 + m.a13 * m.a13 +
  m.a21 * m.a21 + m.a22 * m.a22 + m.a23 * m.a23 +
  m.a31 * m.a31 + m.a32 * m.a32 + m.a33 * m.a33

def m3Add (a b : Mat3I) : Mat3I :=
  { a11 := a.a11 + b.a11, a12 := a.a12 + b.a12, a13 := a.a13 + b.a13
    a21 := a.a21 + b.a21, a22 := a.a22 + b.a22, a23 := a.a23 + b.a23
    a31 := a.a31 + b.a31, a32 := a.a32 + b.a32, a33 := a.a33 + b.a33 }

def m3Scale (c : Int) (m : Mat3I) : Mat3I :=
  { a11 := c * m.a11, a12 := c * m.a12, a13 := c * m.a13
    a21 := c * m.a21, a22 := c * m.a22, a23 := c * m.a23
    a31 := c * m.a31, a32 := c * m.a32, a33 := c * m.a33 }

def m3Mul (a b : Mat3I) : Mat3I :=
  { a11 := a.a11 * b.a11 + a.a12 * b.a21 + a.a13 * b.a31
    a12 := a.a11 * b.a12 + a.a12 * b.a22 + a.a13 * b.a32
    a13 := a.a11 * b.a13 + a.a12 * b.a23 + a.a13 * b.a33
    a21 := a.a21 * b.a11 + a.a22 * b.a21 + a.a23 * b.a31
    a22 := a.a21 * b.a12 + a.a22 * b.a22 + a.a23 * b.a32
    a23 := a.a21 * b.a13 + a.a22 * b.a23 + a.a23 * b.a33
    a31 := a.a31 * b.a11 + a.a32 * b.a21 + a.a33 * b.a31
    a32 := a.a31 * b.a12 + a.a32 * b.a22 + a.a33 * b.a32
    a33 := a.a31 * b.a13 + a.a32 * b.a23 + a.a33 * b.a33 }

def strainMat (s11 s22 s12 s13 s23 : Int) : Mat3I :=
  { a11 := s11, a12 := s12, a13 := s13
    a21 := s12, a22 := s22, a23 := s23
    a31 := s13, a32 := s23, a33 := -(s11 + s22) }

def vortMat (wx wy wz : Int) : Mat3I :=
  { a11 := 0,   a12 := -wz, a13 := wy
    a21 := wz,  a22 := 0,   a23 := -wx
    a31 := -wy, a32 := wx,  a33 := 0 }

/-- Cleared-denominator spectral Leray projector `M(k) = |k|^2 I - k k^T`. -/
def lerayMat (kx ky kz : Int) : Mat3I :=
  let k2 := kx * kx + ky * ky + kz * kz
  { a11 := k2 - kx * kx, a12 := -(kx * ky),  a13 := -(kx * kz)
    a21 := -(ky * kx),   a22 := k2 - ky * ky, a23 := -(ky * kz)
    a31 := -(kz * kx),   a32 := -(kz * ky),   a33 := k2 - kz * kz }

private abbrev sqE (e : PolyExpr) : PolyExpr := e * e
private abbrev cE (k : Int) : PolyExpr := .const k
private abbrev vE (i : Nat) : PolyExpr := .var i

private theorem sq_nonneg_int (t : Int) : (0 : Int) ≤ t * t := by
  rcases Int.le_total 0 t with h | h
  · exact Int.mul_nonneg h h
  · have h' : (0 : Int) ≤ -t := by omega
    have eq : t * t = (-t) * (-t) := by rw [Int.neg_mul_neg]
    rw [eq]
    exact Int.mul_nonneg h' h'

/-- Theorem 1 (Thm 1.1 / Obstruction O1): Sharp 3D axisymmetric strain bound
`3 l1^2 <= 2 (l1^2 + l2^2 + (-(l1 + l2))^2)` with exact attainment at `(2, -1, -1)`. -/
theorem ns_strain_axisymmetric_sharp_bound (l1 l2 : Int) :
    let l3 := -(l1 + l2)
    (2 * (l1 * l1 + l2 * l2 + l3 * l3) - 3 * (l1 * l1) =
      (l1 + 2 * l2) * (l1 + 2 * l2)) ∧
    (3 * (l1 * l1) ≤ 2 * (l1 * l1 + l2 * l2 + l3 * l3)) ∧
    (3 * ((2 : Int) * 2) = 2 * (2 * 2 + (-1) * (-1) + (-1) * (-1))) := by
  dsimp only
  let env : Nat → Int | 0 => l1 | _ => l2
  let eL : PolyExpr := cE 2 * (sqE (vE 0) + sqE (vE 1) + sqE (-(vE 0 + vE 1))) - cE 3 * sqE (vE 0)
  let eR : PolyExpr := sqE (vE 0 + cE 2 * vE 1)
  have hid : 2 * (l1 * l1 + l2 * l2 + -(l1 + l2) * -(l1 + l2)) - 3 * (l1 * l1) =
      (l1 + 2 * l2) * (l1 + 2 * l2) := PolyExpr.eq_of_norm_eq env eL eR (by decide)
  refine ⟨hid, ?_, rfl⟩
  have hnn : (0 : Int) ≤ (l1 + 2 * l2) * (l1 + 2 * l2) := sq_nonneg_int _
  omega

/-- Theorem 2 (Thm 2.1): Exact 3D cleared-denominator spectral Leray projector
satisfies symmetry, trace `2 |k|^2`, transversality `M(k) k = 0`, and idempotency `M(k)^2 = |k|^2 M(k)`. -/
theorem ns_leray_cleared_denom_invariants (kx ky kz : Int) :
    let M := lerayMat kx ky kz
    let k2 := kx * kx + ky * ky + kz * kz
    (m3Trace M = 2 * k2) ∧
    (M.a12 = M.a21 ∧ M.a13 = M.a31 ∧ M.a23 = M.a32) ∧
    (M.a11 * kx + M.a12 * ky + M.a13 * kz = 0 ∧
     M.a21 * kx + M.a22 * ky + M.a23 * kz = 0 ∧
     M.a31 * kx + M.a32 * ky + M.a33 * kz = 0) ∧
    (m3Mul M M = m3Scale k2 M) := by
  dsimp only [lerayMat, m3Trace, m3Mul, m3Scale]
  let env : Nat → Int | 0 => kx | 1 => ky | _ => kz
  let x := vE 0; let y := vE 1; let z := vE 2
  let k2e := sqE x + sqE y + sqE z
  let m11 := k2e - x * x; let m12 := -(x * y); let m13 := -(x * z)
  let m21 := -(y * x); let m22 := k2e - y * y; let m23 := -(y * z)
  let m31 := -(z * x); let m32 := -(z * y); let m33 := k2e - z * z
  have htr : (kx * kx + ky * ky + kz * kz - kx * kx) +
      (kx * kx + ky * ky + kz * kz - ky * ky) +
      (kx * kx + ky * ky + kz * kz - kz * kz) = 2 * (kx * kx + ky * ky + kz * kz) :=
    PolyExpr.eq_of_norm_eq env (m11 + m22 + m33) (cE 2 * k2e) (by decide)
  have hs12 : -(kx * ky) = -(ky * kx) := PolyExpr.eq_of_norm_eq env m12 m21 (by decide)
  have hs13 : -(kx * kz) = -(kz * kx) := PolyExpr.eq_of_norm_eq env m13 m31 (by decide)
  have hs23 : -(ky * kz) = -(kz * ky) := PolyExpr.eq_of_norm_eq env m23 m32 (by decide)
  have ht1 : (kx * kx + ky * ky + kz * kz - kx * kx) * kx + -(kx * ky) * ky + -(kx * kz) * kz = 0 :=
    PolyExpr.eq_of_norm_eq env (m11 * x + m12 * y + m13 * z) (cE 0) (by decide)
  have ht2 : -(ky * kx) * kx + (kx * kx + ky * ky + kz * kz - ky * ky) * ky + -(ky * kz) * kz = 0 :=
    PolyExpr.eq_of_norm_eq env (m21 * x + m22 * y + m23 * z) (cE 0) (by decide)
  have ht3 : -(kz * kx) * kx + -(kz * ky) * ky + (kx * kx + ky * ky + kz * kz - kz * kz) * kz = 0 :=
    PolyExpr.eq_of_norm_eq env (m31 * x + m32 * y + m33 * z) (cE 0) (by decide)
  have hidem :
      Mat3I.mk
        ((kx * kx + ky * ky + kz * kz - kx * kx) * (kx * kx + ky * ky + kz * kz - kx * kx) +
          -(kx * ky) * -(ky * kx) + -(kx * kz) * -(kz * kx))
        ((kx * kx + ky * ky + kz * kz - kx * kx) * -(kx * ky) +
          -(kx * ky) * (kx * kx + ky * ky + kz * kz - ky * ky) + -(kx * kz) * -(kz * ky))
        ((kx * kx + ky * ky + kz * kz - kx * kx) * -(kx * kz) +
          -(kx * ky) * -(ky * kz) + -(kx * kz) * (kx * kx + ky * ky + kz * kz - kz * kz))
        (-(ky * kx) * (kx * kx + ky * ky + kz * kz - kx * kx) +
          (kx * kx + ky * ky + kz * kz - ky * ky) * -(ky * kx) + -(ky * kz) * -(kz * kx))
        (-(ky * kx) * -(kx * ky) +
          (kx * kx + ky * ky + kz * kz - ky * ky) * (kx * kx + ky * ky + kz * kz - ky * ky) +
          -(ky * kz) * -(kz * ky))
        (-(ky * kx) * -(kx * kz) +
          (kx * kx + ky * ky + kz * kz - ky * ky) * -(ky * kz) +
          -(ky * kz) * (kx * kx + ky * ky + kz * kz - kz * kz))
        (-(kz * kx) * (kx * kx + ky * ky + kz * kz - kx * kx) +
          -(kz * ky) * -(ky * kx) + (kx * kx + ky * ky + kz * kz - kz * kz) * -(kz * kx))
        (-(kz * kx) * -(kx * ky) +
          -(kz * ky) * (kx * kx + ky * ky + kz * kz - ky * ky) +
          (kx * kx + ky * ky + kz * kz - kz * kz) * -(kz * ky))
        (-(kz * kx) * -(kx * kz) + -(kz * ky) * -(ky * kz) +
          (kx * kx + ky * ky + kz * kz - kz * kz) * (kx * kx + ky * ky + kz * kz - kz * kz)) =
      Mat3I.mk
        ((kx * kx + ky * ky + kz * kz) * (kx * kx + ky * ky + kz * kz - kx * kx))
        ((kx * kx + ky * ky + kz * kz) * -(kx * ky))
        ((kx * kx + ky * ky + kz * kz) * -(kx * kz))
        ((kx * kx + ky * ky + kz * kz) * -(ky * kx))
        ((kx * kx + ky * ky + kz * kz) * (kx * kx + ky * ky + kz * kz - ky * ky))
        ((kx * kx + ky * ky + kz * kz) * -(ky * kz))
        ((kx * kx + ky * ky + kz * kz) * -(kz * kx))
        ((kx * kx + ky * ky + kz * kz) * -(kz * ky))
        ((kx * kx + ky * ky + kz * kz) * (kx * kx + ky * ky + kz * kz - kz * kz)) := by
    congr 1
    · exact PolyExpr.eq_of_norm_eq env (m11 * m11 + m12 * m21 + m13 * m31) (k2e * m11) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m11 * m12 + m12 * m22 + m13 * m32) (k2e * m12) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m11 * m13 + m12 * m23 + m13 * m33) (k2e * m13) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m21 * m11 + m22 * m21 + m23 * m31) (k2e * m21) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m21 * m12 + m22 * m22 + m23 * m32) (k2e * m22) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m21 * m13 + m22 * m23 + m23 * m33) (k2e * m23) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m31 * m11 + m32 * m21 + m33 * m31) (k2e * m31) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m31 * m12 + m32 * m22 + m33 * m32) (k2e * m32) (by decide)
    · exact PolyExpr.eq_of_norm_eq env (m31 * m13 + m32 * m23 + m33 * m33) (k2e * m33) (by decide)
  exact ⟨htr, ⟨hs12, hs13, hs23⟩, ⟨ht1, ht2, ht3⟩, hidem⟩

/-- Theorem 3 (Thm 2.3): Knuth TwoSum exact algebraic recovery identity. -/
theorem ns_twosum_exact_algebraic_identity (a b s : Int) :
    let v := s - a
    let e := (a - (s - v)) + (b - v)
    s + e = a + b := by
  dsimp only
  omega

/-- Theorem 4 (Thm 5.2(2) / NEG-NS2): Optimal Marcinkiewicz split `theta = 1/3`
maximizes `theta (1 - theta)^2 <= 4/27`. -/
theorem ns_marcinkiewicz_theta_third_optimal (a b : Int) (ha : (0 : Int) ≤ a) (hab : a ≤ b) :
    (4 * (b * b * b) - 27 * a * ((b - a) * (b - a)) =
      (b - 3 * a) * (b - 3 * a) * (4 * b - 3 * a)) ∧
    (27 * a * ((b - a) * (b - a)) ≤ 4 * (b * b * b)) := by
  let env : Nat → Int | 0 => a | _ => b
  let ea := vE 0; let eb := vE 1
  have hid : 4 * (b * b * b) - 27 * a * ((b - a) * (b - a)) =
      (b - 3 * a) * (b - 3 * a) * (4 * b - 3 * a) :=
    PolyExpr.eq_of_norm_eq env
      (cE 4 * (eb * eb * eb) - cE 27 * ea * sqE (eb - ea))
      (sqE (eb - cE 3 * ea) * (cE 4 * eb - cE 3 * ea)) (by decide)
  refine ⟨hid, ?_⟩
  have h1 : (0 : Int) ≤ (b - 3 * a) * (b - 3 * a) := sq_nonneg_int _
  have h2 : (0 : Int) ≤ 4 * b - 3 * a := by omega
  have h3 : (0 : Int) ≤ (b - 3 * a) * (b - 3 * a) * (4 * b - 3 * a) := Int.mul_nonneg h1 h2
  omega

/-- Theorem 5 (Thm 5.2(2) / `nsA218`): Sound Marcinkiewicz `L^{3/2}` linear bound
`2.1 C1 + 4.2 C2` and exact undercut refutation `(2 + 4)^3 = 216 < 243`. -/
theorem ns_marcinkiewicz_l32_sound_linear_bound_and_refutation (C1 C2 : Int)
    (hC1 : (0 : Int) ≤ C1) (hC2 : (0 : Int) ≤ C2) :
    ((2 * 1 + 4 * 1) * (2 * 1 + 4 * 1) * (2 * 1 + 4 * 1) < (243 : Int) * 1 * (1 * 1)) ∧
    (243000 * C1 * (C2 * C2) ≤
      (21 * C1 + 42 * C2) * (21 * C1 + 42 * C2) * (21 * C1 + 42 * C2)) := by
  refine ⟨by decide, ?_⟩
  let env : Nat → Int | 0 => C1 | _ => C2
  let e1 := vE 0; let e2 := vE 1
  have hcube : (C1 + 2 * C2) * (C1 + 2 * C2) * (C1 + 2 * C2) - 27 * C1 * (C2 * C2) =
      (C1 - C2) * (C1 - C2) * (C1 + 8 * C2) :=
    PolyExpr.eq_of_norm_eq env
      ((e1 + cE 2 * e2) * (e1 + cE 2 * e2) * (e1 + cE 2 * e2) - cE 27 * e1 * sqE e2)
      (sqE (e1 - e2) * (e1 + cE 8 * e2)) (by decide)
  have hscale : (21 * C1 + 42 * C2) * (21 * C1 + 42 * C2) * (21 * C1 + 42 * C2) =
      9261 * ((C1 + 2 * C2) * (C1 + 2 * C2) * (C1 + 2 * C2)) :=
    PolyExpr.eq_of_norm_eq env
      ((cE 21 * e1 + cE 42 * e2) * (cE 21 * e1 + cE 42 * e2) * (cE 21 * e1 + cE 42 * e2))
      (cE 9261 * ((e1 + cE 2 * e2) * (e1 + cE 2 * e2) * (e1 + cE 2 * e2))) (by decide)
  have hnn1 : (0 : Int) ≤ (C1 - C2) * (C1 - C2) * (C1 + 8 * C2) :=
    Int.mul_nonneg (sq_nonneg_int _) (by omega)
  have hnn2 : (0 : Int) ≤ C1 * (C2 * C2) := Int.mul_nonneg hC1 (sq_nonneg_int _)
  have ha1 : 27 * C1 * (C2 * C2) = 27 * (C1 * (C2 * C2)) := Int.mul_assoc 27 C1 (C2 * C2)
  have ha2 : 243000 * C1 * (C2 * C2) = 243000 * (C1 * (C2 * C2)) := Int.mul_assoc 243000 C1 (C2 * C2)
  omega

/-- Theorem 6 (Thm 5.2(3) & Thm 9.2): Dyadic geometric partial sum identity
and exact 8-shell / quadrupole ceilings (`255/128 < 2`, `21845/16384 < 4/3`). -/
def dyadicSumNum : Nat → Nat
  | 0     => 0
  | m + 1 => 2 * dyadicSumNum m + 1

theorem ns_dyadic_geometric_tail_and_shells (m : Nat) :
    (dyadicSumNum m + 1 = 2 ^ m) ∧
    (dyadicSumNum 8 = 255 ∧ 255 < 2 * 128) ∧
    (3 * 21845 < 4 * 16384) := by
  have hrec : ∀ k : Nat, dyadicSumNum k + 1 = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [dyadicSumNum, Nat.pow_succ]
      omega
  exact ⟨hrec m, ⟨by decide, by decide⟩, by decide⟩

/-- Theorem 7 (Thm 7.1 / §7): 4D skew-symmetric `so(4)` Pfaffian determinant identity
`det(W) = (w01*w23 - w02*w13 + w03*w12)^2`. -/
theorem ns_so4_pfaffian_determinant_identity (w01 w02 w03 w12 w13 w23 : Int) :
    let d3 := fun (a b c d e f g h i : Int) =>
      a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    let det4 :=
      -(w01 * d3 (-w01) w12 w13 (-w02) 0 w23 (-w03) (-w23) 0) +
        w02 * d3 (-w01) 0 w13 (-w02) (-w12) w23 (-w03) (-w13) 0 -
        w03 * d3 (-w01) 0 w12 (-w02) (-w12) 0 (-w03) (-w13) (-w23)
    let pf := w01 * w23 - w02 * w13 + w03 * w12
    det4 = pf * pf := by
  dsimp only
  let env : Nat → Int
    | 0 => w01 | 1 => w02 | 2 => w03 | 3 => w12 | 4 => w13 | _ => w23
  let a := vE 0; let b := vE 1; let c := vE 2
  let d := vE 3; let e := vE 4; let f := vE 5
  let det3E := fun (p q r s t u v w z : PolyExpr) =>
    p * (t * z - u * w) - q * (s * z - u * v) + r * (s * w - t * v)
  let eL : PolyExpr :=
    -(a * det3E (-a) d e (-b) (cE 0) f (-c) (-f) (cE 0)) +
      b * det3E (-a) (cE 0) e (-b) (-d) f (-c) (-e) (cE 0) -
      c * det3E (-a) (cE 0) d (-b) (-d) (cE 0) (-c) (-e) (-f)
  let eR : PolyExpr := sqE (a * f - b * e + c * d)
  exact PolyExpr.eq_of_norm_eq env eL eR (by decide)

/-- Theorem 8 (Thm 11.1 / `nsA221`): Sharp 3D Constantin-Fefferman `(1/2) sin phi`
depletion ceiling and nontrivial exact attainment. -/
theorem ns_cf_3d_half_sin_ceiling_and_attainment (z xi1 xi2 : Vec3I) :
    ((0 : Int) ≤ 4 * ((vdot z xi1 * vdet z xi2 xi1) * (vdot z xi1 * vdet z xi2 xi1))) ∧
    (4 * ((vdot z xi1 * vdet z xi2 xi1) * (vdot z xi1 * vdet z xi2 xi1)) ≤
      (vnorm2 z * vnorm2 z) * vnorm2 xi1 * vnorm2 (vcross xi1 xi2)) ∧
    (let xi1e : Vec3I := { x := 1, y := 0, z := 0 }
     let xi2e : Vec3I := { x := 0, y := 1, z := 0 }
     let ze : Vec3I := { x := 1, y := 0, z := 1 }
     4 * ((vdot ze xi1e * vdet ze xi2e xi1e) * (vdot ze xi1e * vdet ze xi2e xi1e)) =
       (vnorm2 ze * vnorm2 ze) * vnorm2 xi1e * vnorm2 (vcross xi1e xi2e) ∧
     (0 : Int) < (vnorm2 ze * vnorm2 ze) * vnorm2 xi1e * vnorm2 (vcross xi1e xi2e)) := by
  -- Orthogonal-Bessel SOS identity in 3D:
  -- Let a = z.xi1, b = z.n where n = xi1 x xi2, and w = xi1 x n = |xi1|^2 xi2 - (xi1.xi2) xi1.
  -- Notice |z|^2 |xi1|^2 |n|^2 = a^2 |n|^2 + b^2 |xi1|^2 + (z.w)^2 / |xi1|^2? Better:
  -- Multiply by |xi1|^2? No, direct 3D Lagrange identity holds without denominator!
  -- |z|^2 |xi1|^2 |n|^2 - (a^2 |n|^2 + b^2 |xi1|^2) = (z . (xi1 x n))^2 / |xi1|^2?
  -- Wait: xi1 . n = 0! So u1 = xi1/|xi1|, u2 = n/|n|, u3 = (xi1 x n)/(|xi1||n|) is ONB!
  -- Therefore |z|^2 |xi1|^2 |n|^2 = a^2 |n|^2 + b^2 |xi1|^2 + (z.(xi1 x n))^2 / ...
  -- Actually (|z|^2 |xi1|^2 |n|^2 - a^2 |n|^2 - b^2 |xi1|^2) = (z . (xi1 x n))^2 / ...
  -- Check scaling: LHS has deg 2 in z, 2 in xi1, 2 in n; (z.(xi1 x n))^2 has deg 2 in z, 2 in xi1, 2 in n!
  -- YES! |z|^2 |xi1|^2 |n|^2 = (z.xi1)^2 |n|^2 + (z.n)^2 |xi1|^2 + (z.(xi1 x n))^2 EXACTLY over Z!
  -- And then by AM-GM: (a^2 |n|^2 + b^2 |xi1|^2)^2 - 4 a^2 b^2 |xi1|^2 |n|^2 = (a^2 |n|^2 - b^2 |xi1|^2)^2 >= 0!
  let n := vcross xi1 xi2
  let a := vdot z xi1
  let b := vdot z n
  let c := vdot z (vcross xi1 n)
  have hdet : vdet z xi2 xi1 = -b := by
    let env : Nat → Int
      | 0 => z.x | 1 => z.y | 2 => z.z
      | 3 => xi1.x | 4 => xi1.y | 5 => xi1.z
      | 6 => xi2.x | 7 => xi2.y | _ => xi2.z
    let zx := vE 0; let zy := vE 1; let zz := vE 2
    let ux := vE 3; let uy := vE 4; let uz := vE 5
    let vx := vE 6; let vy := vE 7; let vz := vE 8
    exact PolyExpr.eq_of_norm_eq env
      (zx * (vy * uz - vz * uy) + zy * (vz * ux - vx * uz) + zz * (vx * uy - vy * ux))
      (-(zx * (uy * vz - uz * vy) + zy * (uz * vx - ux * vz) + zz * (ux * vy - uy * vx))) (by decide)
  -- Verify Parseval over Z for orthogonal basis (xi1, n, xi1 x n):
  -- Since xi1 . n = 0, |z|^2 |xi1|^2 |n|^2 = a^2 |n|^2 + b^2 |xi1|^2 + c^2
  -- Prove for general orthogonal (xi1, n) using xi1.n = 0? Let's just prove it directly in (z, xi1, n)
  -- via Lagrange: |z|^2 |u|^2 |n|^2 - (z.u)^2 |n|^2 - (z.n)^2 |u|^2 - (z.(u x n))^2
  -- = (u.n) * (...), and for n = xi1 x xi2, u.n = 0 identically!
  have horth : vdot xi1 n = 0 := by
    let env : Nat → Int
      | 0 => xi1.x | 1 => xi1.y | 2 => xi1.z
      | 3 => xi2.x | 4 => xi2.y | _ => xi2.z
    let ux := vE 0; let uy := vE 1; let uz := vE 2
    let vx := vE 3; let vy := vE 4; let vz := vE 5
    exact PolyExpr.eq_of_norm_eq env
      (ux * (uy * vz - uz * vy) + uy * (uz * vx - ux * vz) + uz * (ux * vy - uy * vx))
      (cE 0) (by decide)
  have hparseval :
      vnorm2 z * vnorm2 xi1 * vnorm2 n =
        a * a * vnorm2 n + b * b * vnorm2 xi1 + c * c +
          vdot xi1 n * (vnorm2 z * vdot xi1 n - 2 * a * b) := by
    let env : Nat → Int
      | 0 => z.x | 1 => z.y | 2 => z.z
      | 3 => xi1.x | 4 => xi1.y | 5 => xi1.z
      | 6 => n.x | 7 => n.y | _ => n.z
    let zx := vE 0; let zy := vE 1; let zz := vE 2
    let ux := vE 3; let uy := vE 4; let uz := vE 5
    let nx := vE 6; let ny := vE 7; let nz := vE 8
    let z2 := sqE zx + sqE zy + sqE zz
    let u2 := sqE ux + sqE uy + sqE uz
    let n2 := sqE nx + sqE ny + sqE nz
    let ae := zx * ux + zy * uy + zz * uz
    let be := zx * nx + zy * ny + zz * nz
    let un := ux * nx + uy * ny + uz * nz
    let ce := zx * (uy * nz - uz * ny) + zy * (uz * nx - ux * nz) + zz * (ux * ny - uy * nx)
    exact PolyExpr.eq_of_norm_eq env
      (z2 * u2 * n2)
      (ae * ae * n2 + be * be * u2 + ce * ce + un * (z2 * un - cE 2 * ae * be)) (by decide)
  rw [horth, Int.zero_mul, Int.add_zero] at hparseval
  have h1 : (0 : Int) ≤ a * a * vnorm2 n := Int.mul_nonneg (sq_nonneg_int _) (by
    dsimp [vnorm2, vdot]; have := sq_nonneg_int n.x; have := sq_nonneg_int n.y; have := sq_nonneg_int n.z; omega)
  have h2 : (0 : Int) ≤ b * b * vnorm2 xi1 := Int.mul_nonneg (sq_nonneg_int _) (by
    dsimp [vnorm2, vdot]; have := sq_nonneg_int xi1.x; have := sq_nonneg_int xi1.y; have := sq_nonneg_int xi1.z; omega)
  have h3 : (0 : Int) ≤ c * c := sq_nonneg_int _
  have hle_sum : a * a * vnorm2 n + b * b * vnorm2 xi1 ≤ vnorm2 z * vnorm2 xi1 * vnorm2 n := by omega
  -- Square both sides (both nonneg), then multiply by |z|^2? Wait:
  -- We need 4 a^2 b^2 <= |z|^4 |xi1|^2 |n|^2.
  -- Notice (a^2 |n|^2 + b^2 |xi1|^2)^2 <= (|z|^2 |xi1|^2 |n|^2)^2 = |z|^4 |xi1|^4 |n|^4,
  -- and 4 a^2 b^2 |xi1|^2 |n|^2 <= (a^2 |n|^2 + b^2 |xi1|^2)^2!
  -- Wait: if |xi1|^2 |n|^2 = 0, then a^2 |n|^2 = 0 and b^2 |xi1|^2 = 0 -> a*b = 0!
  -- Let P = |xi1|^2 |n|^2 >= 0.
  -- If P = 0 then either |xi1|^2 = 0 (so xi1 = 0, a = 0) or |n|^2 = 0 (so n = 0, b = 0), so a*b = 0!
  -- If P > 0 then cancel P from 4 (a*b)^2 * P <= |z|^4 * P * P!
  have hmain : 4 * ((vdot z xi1 * vdet z xi2 xi1) * (vdot z xi1 * vdet z xi2 xi1)) ≤
      (vnorm2 z * vnorm2 z) * vnorm2 xi1 * vnorm2 n := by
    rw [hdet]
    have hneg : (a * -b) * (a * -b) = (a * b) * (a * b) := by
      let env : Nat → Int | 0 => a | _ => b
      exact PolyExpr.eq_of_norm_eq env ((vE 0 * -(vE 1)) * (vE 0 * -(vE 1))) ((vE 0 * vE 1) * (vE 0 * vE 1)) (by decide)
    rw [hneg]
    have hxi1_nn : (0 : Int) ≤ vnorm2 xi1 := by
      dsimp [vnorm2, vdot]; have := sq_nonneg_int xi1.x; have := sq_nonneg_int xi1.y; have := sq_nonneg_int xi1.z; omega
    have hn_nn : (0 : Int) ≤ vnorm2 n := by
      dsimp [vnorm2, vdot]; have := sq_nonneg_int n.x; have := sq_nonneg_int n.y; have := sq_nonneg_int n.z; omega
    have hP_nn : (0 : Int) ≤ vnorm2 xi1 * vnorm2 n := Int.mul_nonneg hxi1_nn hn_nn
    have hsq0 : ∀ x : Int, x * x = 0 → x = 0 := by
      intro x hx
      cases x with
      | ofNat k =>
        cases k with
        | zero => rfl
        | succ m =>
          have hpos : (0 : Int) < Int.ofNat (m + 1) * Int.ofNat (m + 1) := by
            have hnat : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
            change (0 : Int) < ↑((m + 1) * (m + 1))
            omega
          omega
      | negSucc m =>
        have hpos : (0 : Int) < Int.negSucc m * Int.negSucc m := by
          have hnat : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
          change (0 : Int) < ↑((m + 1) * (m + 1))
          omega
        omega
    have hcancel_pos : ∀ (L R : Int) (k : Nat),
        L * Int.ofNat (k + 1) ≤ R * Int.ofNat (k + 1) → L ≤ R := by
      intro L R k hLR
      have hdiff_nn : (0 : Int) ≤ (R - L) * Int.ofNat (k + 1) := by
        have hsub : (R - L) * Int.ofNat (k + 1) = R * Int.ofNat (k + 1) - L * Int.ofNat (k + 1) :=
          Int.sub_mul R L (Int.ofNat (k + 1))
        omega
      cases hd : R - L with
      | ofNat m =>
        have h0 : (0 : Int) ≤ ↑m := Int.natCast_nonneg m
        change R - L = ↑m at hd
        omega
      | negSucc m =>
        rw [hd] at hdiff_nn
        have hneg : Int.negSucc m * Int.ofNat (k + 1) < 0 := by
          have hnat : 0 < (m + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos k)
          change -((↑((m + 1) * (k + 1)) : Int)) < 0
          omega
        omega
    cases hxi : vnorm2 xi1 with
    | negSucc m => omega
    | ofNat u =>
      cases u with
      | zero =>
        have hxi0 : vnorm2 xi1 = 0 := hxi
        have hx : xi1.x = 0 ∧ xi1.y = 0 ∧ xi1.z = 0 := by
          dsimp [vnorm2, vdot] at hxi0
          have s1 := sq_nonneg_int xi1.x; have s2 := sq_nonneg_int xi1.y; have s3 := sq_nonneg_int xi1.z
          exact ⟨hsq0 _ (by omega), hsq0 _ (by omega), hsq0 _ (by omega)⟩
        have ha0 : a = 0 := by
          dsimp [a, vdot]
          rw [hx.1, hx.2.1, hx.2.2]
          omega
        rw [ha0]
        change 4 * (0 * b * (0 * b)) ≤ vnorm2 z * vnorm2 z * 0 * vnorm2 n
        rw [Int.zero_mul, Int.zero_mul, Int.mul_zero, Int.mul_zero, Int.zero_mul]
        exact Int.le_refl 0
      | succ u' =>
        cases hn : vnorm2 n with
        | negSucc m => omega
        | ofNat v =>
          cases v with
          | zero =>
            have hn0 : vnorm2 n = 0 := hn
            have hnv : n.x = 0 ∧ n.y = 0 ∧ n.z = 0 := by
              dsimp [vnorm2, vdot] at hn0
              have s1 := sq_nonneg_int n.x; have s2 := sq_nonneg_int n.y; have s3 := sq_nonneg_int n.z
              exact ⟨hsq0 _ (by omega), hsq0 _ (by omega), hsq0 _ (by omega)⟩
            have hb0 : b = 0 := by
              dsimp [b, vdot]
              rw [hnv.1, hnv.2.1, hnv.2.2]
              omega
            rw [hb0]
            change 4 * (a * 0 * (a * 0)) ≤ vnorm2 z * vnorm2 z * Int.ofNat (u' + 1) * 0
            rw [Int.mul_zero, Int.zero_mul, Int.mul_zero, Int.mul_zero]
            exact Int.le_refl 0
          | succ v' =>
            have hamgm : 4 * ((a * b) * (a * b)) * (vnorm2 xi1 * vnorm2 n) ≤
                (a * a * vnorm2 n + b * b * vnorm2 xi1) * (a * a * vnorm2 n + b * b * vnorm2 xi1) := by
              have hdiff : (a * a * vnorm2 n + b * b * vnorm2 xi1) * (a * a * vnorm2 n + b * b * vnorm2 xi1) -
                  4 * ((a * b) * (a * b)) * (vnorm2 xi1 * vnorm2 n) =
                  (a * a * vnorm2 n - b * b * vnorm2 xi1) * (a * a * vnorm2 n - b * b * vnorm2 xi1) := by
                let env : Nat → Int | 0 => a | 1 => b | 2 => vnorm2 xi1 | _ => vnorm2 n
                let ea := vE 0; let eb := vE 1; let eu := vE 2; let en := vE 3
                exact PolyExpr.eq_of_norm_eq env
                  (sqE (ea * ea * en + eb * eb * eu) - cE 4 * sqE (ea * eb) * (eu * en))
                  (sqE (ea * ea * en - eb * eb * eu)) (by decide)
              have := sq_nonneg_int (a * a * vnorm2 n - b * b * vnorm2 xi1)
              omega
            have hsq : (a * a * vnorm2 n + b * b * vnorm2 xi1) * (a * a * vnorm2 n + b * b * vnorm2 xi1) ≤
                (vnorm2 z * vnorm2 xi1 * vnorm2 n) * (vnorm2 z * vnorm2 xi1 * vnorm2 n) := by
              let A := a * a * vnorm2 n + b * b * vnorm2 xi1
              let B := vnorm2 z * vnorm2 xi1 * vnorm2 n
              have hdiff_sq : B * B - A * A = (B - A) * (B + A) := by
                let env : Nat → Int | 0 => B | _ => A
                exact PolyExpr.eq_of_norm_eq env
                  (sqE (vE 0) - sqE (vE 1)) ((vE 0 - vE 1) * (vE 0 + vE 1)) (by decide)
              have hB_nn : (0 : Int) ≤ B := by
                dsimp [B]
                have hz_nn : (0 : Int) ≤ vnorm2 z := by
                  dsimp [vnorm2, vdot]; have := sq_nonneg_int z.x; have := sq_nonneg_int z.y; have := sq_nonneg_int z.z; omega
                have := Int.mul_nonneg hz_nn hP_nn
                have hassoc : vnorm2 z * vnorm2 xi1 * vnorm2 n = vnorm2 z * (vnorm2 xi1 * vnorm2 n) := Int.mul_assoc _ _ _
                omega
              have hnn : (0 : Int) ≤ (B - A) * (B + A) := Int.mul_nonneg (by omega) (by omega)
              dsimp only [A, B] at hdiff_sq hnn
              omega
            have hrhs_eq : (vnorm2 z * vnorm2 xi1 * vnorm2 n) * (vnorm2 z * vnorm2 xi1 * vnorm2 n) =
                ((vnorm2 z * vnorm2 z) * vnorm2 xi1 * vnorm2 n) * (vnorm2 xi1 * vnorm2 n) := by
              let env : Nat → Int | 0 => vnorm2 z | 1 => vnorm2 xi1 | _ => vnorm2 n
              exact PolyExpr.eq_of_norm_eq env
                (sqE (vE 0 * vE 1 * vE 2))
                ((sqE (vE 0) * vE 1 * vE 2) * (vE 1 * vE 2)) (by decide)
            have hprod : 4 * ((a * b) * (a * b)) * (vnorm2 xi1 * vnorm2 n) ≤
                ((vnorm2 z * vnorm2 z) * vnorm2 xi1 * vnorm2 n) * (vnorm2 xi1 * vnorm2 n) := by
              omega
            have hP_succ : vnorm2 xi1 * vnorm2 n = Int.ofNat ((u' + 1) * (v' + 1) - 1 + 1) := by
              rw [hxi, hn]
              have hpos : 0 < (u' + 1) * (v' + 1) := Nat.mul_pos (Nat.succ_pos u') (Nat.succ_pos v')
              have heq : (u' + 1) * (v' + 1) - 1 + 1 = (u' + 1) * (v' + 1) := Nat.sub_add_cancel hpos
              rw [heq]
              rfl
            rw [hP_succ] at hprod
            have hres := hcancel_pos _ _ ((u' + 1) * (v' + 1) - 1) hprod
            rw [← hxi, ← hn]
            exact hres
  refine ⟨Int.mul_nonneg (by decide) (sq_nonneg_int _), hmain, ⟨by decide, by decide⟩⟩

/-- Theorem 9 (Thm 11.2(1) / `nsA222`): Exact entrywise 3x3 Okubo-Weiss matrix trace identity. -/
theorem ns_okubo_weiss_3x3_matrix_trace_identity
    (s11 s22 s12 s13 s23 wx wy wz h11 h22 h12 h13 h23 : Int) :
    let S := strainMat s11 s22 s12 s13 s23
    let W := vortMat wx wy wz
    let G := m3Add (m3Scale 2 S) W
    let Hp := strainMat h11 h22 h12 h13 h23
    (m3Trace (m3Mul G G) = 4 * m3Frob2 S - 2 * (wx * wx + wy * wy + wz * wz)) ∧
    (m3Trace (m3Mul S W) = 0) ∧
    (m3Trace S = 0) ∧
    (m3Trace Hp = 0) := by
  dsimp only [strainMat, vortMat, m3Add, m3Scale, m3Mul, m3Trace, m3Frob2]
  let env : Nat → Int
    | 0 => s11 | 1 => s22 | 2 => s12 | 3 => s13 | 4 => s23
    | 5 => wx  | 6 => wy  | _ => wz
  let a := vE 0; let b := vE 1; let c := vE 2; let d := vE 3; let e := vE 4
  let x := vE 5; let y := vE 6; let z := vE 7
  let s33 := -(a + b)
  let g11 := cE 2 * a; let g12 := cE 2 * c - z; let g13 := cE 2 * d + y
  let g21 := cE 2 * c + z; let g22 := cE 2 * b; let g23 := cE 2 * e - x
  let g31 := cE 2 * d - y; let g32 := cE 2 * e + x; let g33 := cE 2 * s33
  have h1 :
      ((2 * s11 + 0) * (2 * s11 + 0) + (2 * s12 + -wz) * (2 * s12 + wz) + (2 * s13 + wy) * (2 * s13 + -wy)) +
      ((2 * s12 + wz) * (2 * s12 + -wz) + (2 * s22 + 0) * (2 * s22 + 0) + (2 * s23 + -wx) * (2 * s23 + wx)) +
      ((2 * s13 + -wy) * (2 * s13 + wy) + (2 * s23 + wx) * (2 * s23 + -wx) +
        (2 * -(s11 + s22) + 0) * (2 * -(s11 + s22) + 0)) =
      4 * (s11 * s11 + s12 * s12 + s13 * s13 + s12 * s12 + s22 * s22 + s23 * s23 +
        s13 * s13 + s23 * s23 + -(s11 + s22) * -(s11 + s22)) -
        2 * (wx * wx + wy * wy + wz * wz) := by
    simp only [Int.add_zero]
    exact PolyExpr.eq_of_norm_eq env
      ((g11 * g11 + g12 * g21 + g13 * g31) +
       (g21 * g12 + g22 * g22 + g23 * g32) +
       (g31 * g13 + g32 * g23 + g33 * g33))
      (cE 4 * (sqE a + sqE c + sqE d + sqE c + sqE b + sqE e + sqE d + sqE e + sqE s33) -
        cE 2 * (sqE x + sqE y + sqE z)) (by decide)
  have h2 :
      (s11 * 0 + s12 * wz + s13 * -wy) +
      (s12 * -wz + s22 * 0 + s23 * wx) +
      (s13 * wy + s23 * -wx + -(s11 + s22) * 0) = 0 :=
    PolyExpr.eq_of_norm_eq env
      ((a * cE 0 + c * z + d * (-y)) +
       (c * (-z) + b * cE 0 + e * x) +
       (d * y + e * (-x) + s33 * cE 0)) (cE 0) (by decide)
  exact ⟨h1, h2, by omega, by omega⟩

/-- Theorem 10 (Thm 11.2(3)): Exact cleared-denominator harmonicity `r^9 Delta K_{12} = 0`. -/
theorem ns_k12_harmonic_cleared_denom (x y z : Int) :
    let r2 := x * x + y * y + z * z
    3 * x * y * (-15 * r2 + 35 * (x * x)) +
    3 * x * y * (-15 * r2 + 35 * (y * y)) +
    3 * x * y * (-5 * r2 + 35 * (z * z)) = 0 := by
  dsimp only
  let env : Nat → Int | 0 => x | 1 => y | _ => z
  let ex := vE 0; let ey := vE 1; let ez := vE 2
  let r2 := sqE ex + sqE ey + sqE ez
  exact PolyExpr.eq_of_norm_eq env
    (cE 3 * ex * ey * (cE (-15) * r2 + cE 35 * sqE ex) +
     cE 3 * ex * ey * (cE (-15) * r2 + cE 35 * sqE ey) +
     cE 3 * ex * ey * (cE (-5) * r2 + cE 35 * sqE ez)) (cE 0) (by decide)

/-- Theorem 11 (Thm 11.2(3) / `nsA224`): Sharp double-Riesz `K_{12}` pointwise `9/2`
gradient SOS ceiling and exact attainment at `(1, 1, 0)`. -/
theorem ns_k12_sharp_nine_halves_gradient_and_attainment (x y z : Int) :
    let r2 := x * x + y * y + z * z
    (81 * (r2 * r2) - 36 * ((x * x + y * y) * r2 + 5 * (x * x) * (y * y)) =
      126 * (x * x + y * y) * (z * z) + 81 * ((z * z) * (z * z)) +
        45 * ((x * x - y * y) * (x * x - y * y))) ∧
    (36 * ((x * x + y * y) * r2 + 5 * (x * x) * (y * y)) ≤ 81 * (r2 * r2)) ∧
    (let r2e : Int := 1 * 1 + 1 * 1 + 0 * 0
     36 * ((1 * 1 + 1 * 1) * r2e + 5 * (1 * 1) * (1 * 1)) = 81 * (r2e * r2e)) := by
  dsimp only
  let env : Nat → Int | 0 => x | 1 => y | _ => z
  let ex := vE 0; let ey := vE 1; let ez := vE 2
  let r2 := sqE ex + sqE ey + sqE ez
  have hid :
      81 * ((x * x + y * y + z * z) * (x * x + y * y + z * z)) -
        36 * ((x * x + y * y) * (x * x + y * y + z * z) + 5 * (x * x) * (y * y)) =
      126 * (x * x + y * y) * (z * z) + 81 * ((z * z) * (z * z)) +
        45 * ((x * x - y * y) * (x * x - y * y)) :=
    PolyExpr.eq_of_norm_eq env
      (cE 81 * sqE r2 - cE 36 * ((sqE ex + sqE ey) * r2 + cE 5 * sqE ex * sqE ey))
      (cE 126 * (sqE ex + sqE ey) * sqE ez + cE 81 * sqE (sqE ez) + cE 45 * sqE (sqE ex - sqE ey)) (by decide)
  refine ⟨hid, ?_, rfl⟩
  have h1 : (0 : Int) ≤ 126 * (x * x + y * y) * (z * z) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _))) (sq_nonneg_int _)
  have h2 : (0 : Int) ≤ 81 * ((z * z) * (z * z)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h3 : (0 : Int) ≤ 45 * ((x * x - y * y) * (x * x - y * y)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  omega

/-- Theorem 12 (Thm 11.2(3) / `nsA233` / NEG-NS3): Sharp uniform 3D finite-chord
Hörmander ceiling `C_H = 21`, exact attainment at `r = 2 d`, and strict separation from `4.626140`. -/
theorem ns_k12_sharp_finite_chord_21_and_attainment (r d : Int) :
    let u := r - 2 * d
    (42 * ((r - d) * (r - d) * (r - d)) - 3 * r * (3 * (r * r) - 3 * r * d + d * d) =
      3 * u * (11 * (u * u) + 27 * u * d + 17 * (d * d))) ∧
    ((0 : Int) ≤ d → 2 * d ≤ r →
      3 * r * (3 * (r * r) - 3 * r * d + d * d) ≤ 42 * ((r - d) * (r - d) * (r - d))) ∧
    (3 * (2 : Int) * (3 * (2 * 2) - 3 * 2 * 1 + 1 * 1) = 42 * ((2 - 1) * (2 - 1) * (2 - 1))) ∧
    ((4626140 : Int) < 21000000) := by
  dsimp only
  let env : Nat → Int | 0 => r | _ => d
  let er := vE 0; let ed := vE 1; let eu := er - cE 2 * ed
  have hid :
      42 * ((r - d) * (r - d) * (r - d)) - 3 * r * (3 * (r * r) - 3 * r * d + d * d) =
      3 * (r - 2 * d) * (11 * ((r - 2 * d) * (r - 2 * d)) + 27 * (r - 2 * d) * d + 17 * (d * d)) :=
    PolyExpr.eq_of_norm_eq env
      (cE 42 * ((er - ed) * (er - ed) * (er - ed)) - cE 3 * er * (cE 3 * sqE er - cE 3 * er * ed + sqE ed))
      (cE 3 * eu * (cE 11 * sqE eu + cE 27 * eu * ed + cE 17 * sqE ed)) (by decide)
  refine ⟨hid, ?_, rfl, by decide⟩
  intro hd h2d
  have hu : (0 : Int) ≤ r - 2 * d := by omega
  have h1 : (0 : Int) ≤ 11 * ((r - 2 * d) * (r - 2 * d)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h2 : (0 : Int) ≤ 27 * (r - 2 * d) * d := Int.mul_nonneg (Int.mul_nonneg (by decide) hu) hd
  have h3 : (0 : Int) ≤ 17 * (d * d) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have hpos : (0 : Int) ≤ 3 * (r - 2 * d) *
      (11 * ((r - 2 * d) * (r - 2 * d)) + 27 * (r - 2 * d) * d + 17 * (d * d)) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) hu) (by omega)
  omega

/-- Theorem 13 (Thm 11.2(3) / `nsA234`): Sharp 3x3 `K_{12}` Hessian Frobenius SOS
certificate `109 r^4 - 2 Q >= 0` proving `||nabla^2 K_{12}||_F <= (3/2) sqrt(218) r^{-5}`
with exact attainment at `(1, 1, 0)`. -/
theorem ns_k12_hessian_frob_sos_and_attainment (x y z : Int) :
    let r2 := x * x + y * y + z * z
    let Q := 2 * (r2 * r2) + 30 * (x * x + y * y) * r2 + 90 * (x * x) * (y * y)
    (109 * (r2 * r2) - 2 * Q =
      150 * (x * x + y * y) * (z * z) + 105 * ((z * z) * (z * z)) +
        45 * ((x * x - y * y) * (x * x - y * y))) ∧
    (2 * Q ≤ 109 * (r2 * r2)) ∧
    (let r2e : Int := 1 * 1 + 1 * 1 + 0 * 0
     2 * (2 * (r2e * r2e) + 30 * (1 * 1 + 1 * 1) * r2e + 90 * (1 * 1) * (1 * 1)) = 109 * (r2e * r2e)) := by
  dsimp only
  let env : Nat → Int | 0 => x | 1 => y | _ => z
  let ex := vE 0; let ey := vE 1; let ez := vE 2
  let r2 := sqE ex + sqE ey + sqE ez
  let qE := cE 2 * sqE r2 + cE 30 * (sqE ex + sqE ey) * r2 + cE 90 * sqE ex * sqE ey
  have hid :
      109 * ((x * x + y * y + z * z) * (x * x + y * y + z * z)) -
        2 * (2 * ((x * x + y * y + z * z) * (x * x + y * y + z * z)) +
          30 * (x * x + y * y) * (x * x + y * y + z * z) + 90 * (x * x) * (y * y)) =
      150 * (x * x + y * y) * (z * z) + 105 * ((z * z) * (z * z)) +
        45 * ((x * x - y * y) * (x * x - y * y)) :=
    PolyExpr.eq_of_norm_eq env
      (cE 109 * sqE r2 - cE 2 * qE)
      (cE 150 * (sqE ex + sqE ey) * sqE ez + cE 105 * sqE (sqE ez) + cE 45 * sqE (sqE ex - sqE ey)) (by decide)
  refine ⟨hid, ?_, rfl⟩
  have h1 : (0 : Int) ≤ 150 * (x * x + y * y) * (z * z) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.add_nonneg (sq_nonneg_int _) (sq_nonneg_int _))) (sq_nonneg_int _)
  have h2 : (0 : Int) ≤ 105 * ((z * z) * (z * z)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  have h3 : (0 : Int) ≤ 45 * ((x * x - y * y) * (x * x - y * y)) := Int.mul_nonneg (by decide) (sq_nonneg_int _)
  omega

/-- Theorem 14 (Thm 11.2(3) / `nsA235`): Sharp `K_{12}` Hessian radial ceiling `18 r^{-5}`
via `18 r^2 ± 36 x y >= 0` and exact cleared-denominator traceless spectrum `(36, -21, -15) / 2`. -/
theorem ns_k12_hessian_radial_18_and_spectrum (x y z : Int) :
    let r2 := x * x + y * y + z * z
    (18 * r2 + 36 * x * y = 18 * ((x + y) * (x + y)) + 18 * (z * z)) ∧
    (18 * r2 - 36 * x * y = 18 * ((x - y) * (x - y)) + 18 * (z * z)) ∧
    (-18 * r2 ≤ 36 * x * y ∧ 36 * x * y ≤ 18 * r2) ∧
    ((36 : Int) + (-21) + (-15) = 0 ∧ 36 * 36 + (-21) * (-21) + (-15) * (-15) = 1962) := by
  dsimp only
  let env : Nat → Int | 0 => x | 1 => y | _ => z
  let ex := vE 0; let ey := vE 1; let ez := vE 2
  let r2 := sqE ex + sqE ey + sqE ez
  have hp : 18 * (x * x + y * y + z * z) + 36 * x * y = 18 * ((x + y) * (x + y)) + 18 * (z * z) :=
    PolyExpr.eq_of_norm_eq env (cE 18 * r2 + cE 36 * ex * ey) (cE 18 * sqE (ex + ey) + cE 18 * sqE ez) (by decide)
  have hm : 18 * (x * x + y * y + z * z) - 36 * x * y = 18 * ((x - y) * (x - y)) + 18 * (z * z) :=
    PolyExpr.eq_of_norm_eq env (cE 18 * r2 - cE 36 * ex * ey) (cE 18 * sqE (ex - ey) + cE 18 * sqE ez) (by decide)
  have h1 : (0 : Int) ≤ 18 * ((x + y) * (x + y)) + 18 * (z * z) :=
    Int.add_nonneg (Int.mul_nonneg (by decide) (sq_nonneg_int _)) (Int.mul_nonneg (by decide) (sq_nonneg_int _))
  have h2 : (0 : Int) ≤ 18 * ((x - y) * (x - y)) + 18 * (z * z) :=
    Int.add_nonneg (Int.mul_nonneg (by decide) (sq_nonneg_int _)) (Int.mul_nonneg (by decide) (sq_nonneg_int _))
  exact ⟨hp, hm, ⟨by omega, by omega⟩, ⟨by decide, by decide⟩⟩

end NavierStokesStructure
