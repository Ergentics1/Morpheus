module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.SetTheory.ZFC.Basic
public import Mathlib.Tactic

/-!
# Paper #17 Palomar Challenge: 18/18 Universally Quantified Mathlib4 Theorems

Eighteen standalone universally quantified Mathlib4 `v4.36.0` theorems (`18/18 = 100%`
with explicit non-vacuous universal parameters over canonical Mathlib4 types)
accompanying *Analytical, Spectral, and Foundational Structure of the Incompressible
Navier–Stokes Equations* (`hexagon:2612.01910`, GitHub Release `v1.9.0`).

Covers four pillars:
1. Spectral, tensor, and geometric Navier–Stokes algebra (`Matrix (Fin 3) (Fin 3) ℝ`,
   `Matrix (Fin 4) (Fin 4) ℝ`, `Matrix.det`, `Matrix.trace`, `crossProduct`):
   coordinate-free 3D traceless strain Rayleigh ceiling + iff axisymmetric extremizer,
   3D spectral Leray projector invariants & Pythagorean `L²` contraction, curved
   Navier-slip Weingarten identity & `S²` swirl refutation (`NEG-NS3`), 4D `so(4)`
   Pfaffian determinant, sharp 3D Constantin–Fefferman `(1/2) sin φ` depletion,
   and 3D Okubo–Weiss trace decomposition.
2. Discrete PDE conservation and critical-space analysis (`ZMod N`, `HasDerivAt`,
   `intervalIntegral`, `HasSum`): universal 2D 9-point Arakawa Jacobian antisymmetry,
   energy, and enstrophy conservation on `(ZMod N)²`, 3D divergence-free Lei–Lin
   Wiener bilinear kernel & real-calculus ODE regularity trap, normalized Koch–Tataru
   `BMO⁻¹` Picard contraction, optimal `θ = 1/3` Marcinkiewicz `L^{3/2}` multiplier
   `243` & linear majorant `2.1 C₁ + 4.2 C₂` (`NEG-NS4`), and dyadic/quadrupole
   infinite `HasSum` Carleman tails.
3. Real multivariable calculus (`deriv`, `HasDerivAt`, MVT) directly on the 3D
   double-Riesz kernel `K₁₂(x, y, z) = 3 x y / (x² + y² + z²)^{5/2}`: exact real
   gradient & sharp `9/2` ceiling (`NEG-NS2`), real harmonicity `Δ K₁₂ = 0`, global
   uniform finite-chord Hörmander ceiling `C_H = 21` (`NEG-NS1`), and exact `3 × 3`
   second-derivative Hessian symmetry, zero trace, Frobenius ceiling `(3/2) √218`,
   Euler radial ceiling `18`, and explicit `Matrix.mulVec` eigenvectors `(18, -21/2, -15/2)`.
4. Strictly choice-free (`[propext, Quot.sound]`, zero `Classical.choice`) Aczel ZF
   MLTT Strong Collection, choice hierarchy `AC → DC → AC_ω → AC_fin`, Bounded
   Collection / Separation, and `V₁ ∉ Y` non-collapse directly on canonical Mathlib4
   `PSet.{0}` and `ZFSet.{0}` (`NEG-NS8`).
-/

@[expose] public section

namespace MorpheusNS17Challenge

open scoped BigOperators Matrix

/-! ### Standalone Canonical Definitions (Mathlib4 Types Only, Zero `sorry` in Definitions) -/

/-- Squared Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

/-- Euclidean norm on `Fin 3 → ℝ`. -/
noncomputable def eucNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (normSq3 v)

/-- Euclidean inner product on `Fin 3 → ℝ`. -/
noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, u i * v i

/-- Squared Frobenius norm on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def frobNormSq3 (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

/-- Spectral Leray projector `P(k) = I₃ - ‖k‖⁻² k kᵀ` on `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def lerayProj (k : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (normSq3 k)⁻¹ • Matrix.vecMulVec k k

/-- Skew-symmetric vorticity tensor `A(ω)` with `A(ω) v = (1/2) (ω × v)`. -/
noncomputable def vorticitySkew (ω : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • !![0, -ω 2, ω 1; ω 2, 0, -ω 0; -ω 1, ω 0, 0]

/-- Curl vector extracted from velocity gradient matrix `G i j = ∂_j u_i`. -/
def curlVec (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![G 2 1 - G 1 2, G 0 2 - G 2 0, G 1 0 - G 0 1]

/-- First component `J_{++}` of the 9-point periodic Arakawa discrete Jacobian on `(ZMod N)²`. -/
def arakawaJ_pp {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  let i := p.1
  let j := p.2
  (ψ (i + 1, j) - ψ (i - 1, j)) * (ω (i, j + 1) - ω (i, j - 1)) -
  (ψ (i, j + 1) - ψ (i, j - 1)) * (ω (i + 1, j) - ω (i - 1, j))

/-- Second component `J_{+×}` of the 9-point periodic Arakawa discrete Jacobian on `(ZMod N)²`. -/
def arakawaJ_px {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  let i := p.1
  let j := p.2
  ψ (i + 1, j) * (ω (i + 1, j + 1) - ω (i + 1, j - 1)) -
  ψ (i - 1, j) * (ω (i - 1, j + 1) - ω (i - 1, j - 1)) -
  ψ (i, j + 1) * (ω (i + 1, j + 1) - ω (i - 1, j + 1)) +
  ψ (i, j - 1) * (ω (i + 1, j - 1) - ω (i - 1, j - 1))

/-- Third component `J_{×+}` of the 9-point periodic Arakawa discrete Jacobian on `(ZMod N)²`. -/
def arakawaJ_xp {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  let i := p.1
  let j := p.2
  ω (i, j + 1) * (ψ (i + 1, j + 1) - ψ (i - 1, j + 1)) -
  ω (i, j - 1) * (ψ (i + 1, j - 1) - ψ (i - 1, j - 1)) -
  ω (i + 1, j) * (ψ (i + 1, j + 1) - ψ (i + 1, j - 1)) +
  ω (i - 1, j) * (ψ (i - 1, j + 1) - ψ (i - 1, j - 1))

/-- Normalized 9-point Arakawa (1966) discrete Jacobian `J_A = (J_{++} + J_{+×} + J_{×+}) / 12`. -/
noncomputable def arakawaJ {N : ℕ} (ψ ω : ZMod N × ZMod N → ℝ) (p : ZMod N × ZMod N) : ℝ :=
  (1 / 12 : ℝ) * (arakawaJ_pp ψ ω p + arakawaJ_px ψ ω p + arakawaJ_xp ψ ω p)

/-- Normalized Koch–Tataru `BMO⁻¹` quadratic Picard operator `T(R) = 1/8 + R²`. -/
noncomputable def ktPicardMap (R : ℝ) : ℝ := (1 / 8 : ℝ) + R ^ 2

/-- Exact certified Koch–Tataru contraction radius `R_* = (2 - √2) / 4`. -/
noncomputable def ktRadius : ℝ := (2 - Real.sqrt 2) / 4

/-- 3D double-Riesz singular-integral kernel `K₁₂(p) = 3 p₀ p₁ / ‖p‖⁵` on `Fin 3 → ℝ`. -/
noncomputable def k12 (p : Fin 3 → ℝ) : ℝ :=
  3 * p 0 * p 1 / (Real.sqrt (normSq3 p)) ^ 5

/-- Coordinate partial derivative `∂₀ f(p)` via canonical Mathlib4 `deriv`. -/
noncomputable def pd0 (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f ![t, p 1, p 2]) (p 0)

/-- Coordinate partial derivative `∂₁ f(p)` via canonical Mathlib4 `deriv`. -/
noncomputable def pd1 (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f ![p 0, t, p 2]) (p 1)

/-- Coordinate partial derivative `∂₂ f(p)` via canonical Mathlib4 `deriv`. -/
noncomputable def pd2 (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f ![p 0, p 1, t]) (p 2)

/-- Actual `3 × 3` real second-partial-derivative Hessian matrix of `f` at `p`. -/
noncomputable def hessMatrix (f : (Fin 3 → ℝ) → ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![pd0 (pd0 f) p, pd0 (pd1 f) p, pd0 (pd2 f) p;
     pd1 (pd0 f) p, pd1 (pd1 f) p, pd1 (pd2 f) p;
     pd2 (pd0 f) p, pd2 (pd1 f) p, pd2 (pd2 f) p]

/-- Unordered pair pre-set `{a, b}` in canonical Mathlib4 `PSet.{0}`. -/
def psetPair (a b : PSet.{0}) : PSet.{0} :=
  PSet.mk Bool (fun t => if t then a else b)

/-- Canonical finite von Neumann stage `V_n` as a pre-set (`V_0 = ∅`, `V_{n+1} = {V_n}`). -/
def vnStage : Nat → PSet.{0}
  | 0     => PSet.empty
  | n + 1 => psetPair (vnStage n) (vnStage n)

/-- Isolated type-theoretic Axiom of Choice in `Prop`. -/
def TypeAxiomOfChoice : Prop :=
  ∀ (I : Type 0) (A : I → Type 0), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

/-- Isolated Dependent Choice in `Prop`. -/
def TypeDependentChoice : Prop :=
  ∀ (X : Type 0) (R : X → X → Prop),
    (∀ x, ∃ y, R x y) → ∀ x0 : X, ∃ s : Nat → X, s 0 = x0 ∧ ∀ n, R (s n) (s (n + 1))

/-- Isolated Countable Choice in `Prop`. -/
def TypeCountableChoice : Prop :=
  ∀ (A : Nat → Type 0), (∀ n, Nonempty (A n)) → Nonempty (∀ n, A n)

/-- Isolated Finite Choice in `Prop`. -/
def TypeFiniteChoice : Prop :=
  ∀ (n : Nat) (A : Fin n → Type 0), (∀ i, Nonempty (A i)) → Nonempty (∀ i, A i)

/-! ### Challenge Theorem Statements (18/18 Universally Quantified) -/

/-- 1. Sharp 3D traceless strain Rayleigh ceiling, complete iff axisymmetric extremizer
characterization, and exact attainment at `diag(2, -1, -1)` (Theorem 1.1, Eq. 1.5). -/
theorem strain_rayleigh_ceiling_and_extremizer (S : Matrix (Fin 3) (Fin 3) ℝ) (hTr : S.trace = 0)
    (v : Fin 3 → ℝ) :
    let α : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, v i * S i j * v j
    (3 * α ^ 2 ≤ 2 * frobNormSq3 S * (normSq3 v) ^ 2) ∧
    (v ≠ 0 →
      (3 * α ^ 2 = 2 * frobNormSq3 S * (normSq3 v) ^ 2 ↔
        ∃ c : ℝ, S = c • ((3 : ℝ) • Matrix.vecMulVec v v - normSq3 v • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) ∧
    (let S₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, -1, -1]
     let v₀ : Fin 3 → ℝ := ![1, 0, 0]
     S₀.transpose = S₀ ∧ S₀.trace = 0 ∧
     3 * (∑ i : Fin 3, ∑ j : Fin 3, v₀ i * S₀ i j * v₀ j) ^ 2 =
       2 * frobNormSq3 S₀ * (normSq3 v₀) ^ 2 ∧
     0 < frobNormSq3 S₀ * (normSq3 v₀) ^ 2) := by
  sorry

/-- 2. 3D spectral Leray projector `P(k) = I₃ - ‖k‖⁻² k kᵀ`: symmetry, idempotency,
transversality, trace `2`, and exact Pythagorean `L²` contraction (Theorem 2.1). -/
theorem leray_projector_invariants_and_contraction (k : Fin 3 → ℝ) (hk : k ≠ 0) :
    (lerayProj k).transpose = lerayProj k ∧
    lerayProj k * lerayProj k = lerayProj k ∧
    (lerayProj k).mulVec k = 0 ∧
    (lerayProj k).trace = 2 ∧
    (∀ v : Fin 3 → ℝ,
      normSq3 ((lerayProj k).mulVec v) + (dot3 k v) ^ 2 / normSq3 k = normSq3 v ∧
      normSq3 ((lerayProj k).mulVec v) ≤ normSq3 v) := by
  sorry

/-- 3. Curved Navier-slip Weingarten identity `2 S n = 2 Gᵀ n + ω × n`, tangential Leray
projection with shape operator `W`, and `S²` solid-body swirl refutation of omitted
`(ω × n)_τ` (Theorem 6.1(2), Eq. 6.1, `NEG-NS3`). -/
theorem curved_navier_slip_weingarten_identity (G W : Matrix (Fin 3) (Fin 3) ℝ)
    (n u : Fin 3 → ℝ) :
    let S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (G + G.transpose)
    ((2 : ℝ) • S).mulVec n = (2 : ℝ) • G.transpose.mulVec n + crossProduct (curlVec G) n ∧
    ((lerayProj n).mulVec (G.transpose.mulVec n) = -(W.mulVec u) →
      (lerayProj n).mulVec (((2 : ℝ) • S).mulVec n) =
        (lerayProj n).mulVec (crossProduct (curlVec G) n) - (2 : ℝ) • W.mulVec u) ∧
    (let Gs : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • vorticitySkew ![0, 0, 1]
     let Ss : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (Gs + Gs.transpose)
     let ns : Fin 3 → ℝ := ![1, 0, 0]
     let us : Fin 3 → ℝ := ![0, 1, 0]
     Ss = 0 ∧
     (lerayProj ns).mulVec (((2 : ℝ) • Ss).mulVec ns) = 0 ∧
     (lerayProj ns).mulVec (crossProduct (curlVec Gs) ns) - (2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec us) = 0 ∧
     -(2 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec us) ≠ 0) := by
  sorry

/-- 4. Universal 4D skew-symmetric `so(4)` Pfaffian determinant identity directly on
Mathlib4 `Matrix.det` (Section 7, Eq. 7.1). -/
theorem so4_skew_pfaffian_det (W : Matrix (Fin 4) (Fin 4) ℝ) (hskew : W.transpose = -W) :
    W.det = (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2) ^ 2 := by
  sorry

/-- 5. Sharp 3D Constantin–Fefferman `(1/2) sin φ` orthogonal-Bessel depletion ceiling
and exact nontrivial attainment (Theorem 11.1, Eq. 11.1). -/
theorem constantin_fefferman_half_sin_depletion (z ξ₁ ξ₂ : Fin 3 → ℝ) :
    4 * (dot3 z ξ₁ * Matrix.det (Matrix.of ![z, ξ₂, ξ₁])) ^ 2 ≤
      (normSq3 z) ^ 2 * normSq3 ξ₁ * normSq3 (crossProduct ξ₁ ξ₂) ∧
    (let ze : Fin 3 → ℝ := ![1, 0, 1]
     let u₁ : Fin 3 → ℝ := ![1, 0, 0]
     let u₂ : Fin 3 → ℝ := ![0, 1, 0]
     4 * (dot3 ze u₁ * Matrix.det (Matrix.of ![ze, u₂, u₁])) ^ 2 =
       (normSq3 ze) ^ 2 * normSq3 u₁ * normSq3 (crossProduct u₁ u₂) ∧
     0 < (normSq3 ze) ^ 2 * normSq3 u₁ * normSq3 (crossProduct u₁ u₂)) := by
  sorry

/-- 6. Universal 3D Okubo–Weiss matrix trace decomposition directly on Mathlib4
`Matrix.trace` (Theorem 11.2(1), Eq. 11.2). -/
theorem okubo_weiss_matrix_trace (S : Matrix (Fin 3) (Fin 3) ℝ) (hSym : S.transpose = S)
    (ω : Fin 3 → ℝ) :
    (S * vorticitySkew ω).trace = 0 ∧
    ((S + vorticitySkew ω) * (S + vorticitySkew ω)).trace =
      frobNormSq3 S - (1 / 2 : ℝ) * normSq3 ω := by
  sorry

/-- 7. Universal 2D 9-point Arakawa (1966) discrete Jacobian antisymmetry, kinetic-energy
conservation, and enstrophy conservation on `(ZMod N)²` for every `N ≥ 1` (Theorem 2.2, Eq. 2.1). -/
theorem arakawa_jacobian_antisymm_energy_enstrophy (N : ℕ) [NeZero N]
    (ψ ω : ZMod N × ZMod N → ℝ) :
    (∀ p : ZMod N × ZMod N, arakawaJ ψ ω p = -arakawaJ ω ψ p) ∧
    (∑ p : ZMod N × ZMod N, ψ p * arakawaJ ψ ω p = 0) ∧
    (∑ p : ZMod N × ZMod N, ω p * arakawaJ ψ ω p = 0) := by
  sorry

/-- 8. Universal 3D divergence-free Lei–Lin Wiener-algebra bilinear frequency kernel inequality
(Theorem 3.1). -/
theorem lei_lin_wiener_bilinear_kernel (p q up uq : Fin 3 → ℝ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) (hdiv : dot3 up p = 0) :
    |dot3 up q| * eucNorm uq / eucNorm (p + q) ≤
      (1 / 2 : ℝ) * ((eucNorm up / eucNorm p) * (eucNorm q * eucNorm uq) +
        (eucNorm p * eucNorm up) * (eucNorm uq / eucNorm q)) := by
  sorry

/-- 9. Actual real-calculus `HasDerivAt` + `intervalIntegral` Lei–Lin ODE regularity trap
(Theorem 3.1, Eq. 3.2). -/
theorem lei_lin_wiener_ode_trap (ν T : ℝ) (y y' z : ℝ → ℝ)
    (hT : 0 ≤ T) (hy0 : y 0 < ν)
    (hz_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ z t)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hy_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt y (y' t) t)
    (hode : ∀ t ∈ Set.Icc 0 T, y' t + ν * z t ≤ y t * z t) :
    (∀ t ∈ Set.Icc 0 T, y t ≤ y 0) ∧
    y T + (ν - y 0) * ∫ s in (0 : ℝ)..T, z s ≤ y 0 := by
  sorry

/-- 10. Normalized Koch–Tataru `BMO⁻¹` Picard contraction on `[0, R_*]` with exact root
`R_* = (2 - √2) / 4`, invariance, Lipschitz constant `1 - 1 / √2 < 1`, and fixed-point
uniqueness (Section 3.2, Eq. 3.3). -/
theorem koch_tataru_picard_contraction (x y : ℝ)
    (hx : x ∈ Set.Icc 0 ktRadius) (hy : y ∈ Set.Icc 0 ktRadius) :
    (0 < ktRadius ∧ ktPicardMap ktRadius = ktRadius) ∧
    ktPicardMap x ∈ Set.Icc 0 ktRadius ∧
    |ktPicardMap x - ktPicardMap y| ≤ (1 - 1 / Real.sqrt 2) * |x - y| ∧
    (1 - 1 / Real.sqrt 2 < 1) ∧
    (ktPicardMap x = x → x = ktRadius) := by
  sorry

/-- 11. Optimal `θ = 1/3` Marcinkiewicz `L^{3/2}` multiplier `243`, unique optimality on `(0, 1)`,
sound linear majorant `2.1 C₁ + 4.2 C₂`, and refutation of `2 C₁ + 4 C₂` (Theorem 5.2(2), Eq. 5.1,
`NEG-NS4`). -/
theorem marcinkiewicz_l32_optimal_multiplier_and_linear_majorant
    (θ C₁ C₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    (243 ≤ 36 / (θ * (1 - θ) ^ 2)) ∧
    (36 / (θ * (1 - θ) ^ 2) = 243 ↔ θ = 1 / 3) ∧
    (243 * C₁ * C₂ ^ 2 ≤ ((21 / 10 : ℝ) * C₁ + (42 / 10 : ℝ) * C₂) ^ 3) ∧
    (¬ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 243 * a * b ^ 2 ≤ (2 * a + 4 * b) ^ 3) := by
  sorry

/-- 12. Exact finite partial sums and infinite `HasSum` convergence for dyadic `2 C₀` and
quadrupole `(4/3) C₀` exterior Carleman tails (`33.3%` tightening, Theorem 5.2(3), Theory T3). -/
theorem dyadic_and_quadrupole_annular_series (C₀ : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, C₀ * (1 / 2 : ℝ) ^ j = C₀ * (2 - 2 * (1 / 2 : ℝ) ^ m)) ∧
    HasSum (fun j : ℕ => C₀ * (1 / 2 : ℝ) ^ j) (2 * C₀) ∧
    (∑ j ∈ Finset.range m, C₀ * (1 / 4 : ℝ) ^ j = C₀ * ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m))) ∧
    HasSum (fun j : ℕ => C₀ * (1 / 4 : ℝ) ^ j) ((4 / 3 : ℝ) * C₀) := by
  sorry

/-- 13. Real multivariable `deriv` gradient of `K₁₂`, exact squared norm, sharp pointwise
ceiling `9 / 2`, and exact attainment at `(1, 1, 0)` (Theorem 11.2(2), Eq. 11.3, `NEG-NS2`). -/
theorem k12_analytic_gradient_and_sharp_nine_halves (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    (pd0 k12 p = 3 * p 1 * (normSq3 p - 5 * (p 0) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 ∧
     pd1 k12 p = 3 * p 0 * (normSq3 p - 5 * (p 1) ^ 2) / (Real.sqrt (normSq3 p)) ^ 7 ∧
     pd2 k12 p = -15 * p 0 * p 1 * p 2 / (Real.sqrt (normSq3 p)) ^ 7) ∧
    ((pd0 k12 p) ^ 2 + (pd1 k12 p) ^ 2 + (pd2 k12 p) ^ 2 =
      9 * (((p 0) ^ 2 + (p 1) ^ 2) * normSq3 p + 5 * (p 0) ^ 2 * (p 1) ^ 2) / (normSq3 p) ^ 6) ∧
    ((pd0 k12 p) ^ 2 + (pd1 k12 p) ^ 2 + (pd2 k12 p) ^ 2 ≤ (9 / 2 : ℝ) ^ 2 / (normSq3 p) ^ 4) ∧
    (let q : Fin 3 → ℝ := ![1, 1, 0]
     (pd0 k12 q) ^ 2 + (pd1 k12 q) ^ 2 + (pd2 k12 q) ^ 2 = (9 / 2 : ℝ) ^ 2 / (normSq3 q) ^ 4) := by
  sorry

/-- 14. Actual real second-derivative harmonicity `Δ K₁₂ = 0` on `ℝ³ \ {0}` (Theorem 11.2(2)). -/
theorem k12_analytic_harmonic (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    pd0 (pd0 k12) p + pd1 (pd1 k12) p + pd2 (pd2 k12) p = 0 := by
  sorry

/-- 15. Sharp global uniform 3D Hörmander finite-chord ceiling `C_H = 21` proved directly on
`K₁₂(r₀ - h) - K₁₂(r₀)` via real-calculus MVT, with exact attainment at `r₀ = (1, 1, 0) / √2`,
`h = r₀ / 2` (Theorem 11.2(2), Eq. 11.4, `NEG-NS1`). -/
theorem k12_sharp_global_finite_chord_21 (r₀ h : Fin 3 → ℝ)
    (hr₀ : r₀ ≠ 0) (hh : eucNorm h ≤ eucNorm r₀ / 2) :
    |k12 (r₀ - h) - k12 r₀| ≤ 21 * eucNorm h / (eucNorm r₀) ^ 4 ∧
    (let r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
     let h_star : Fin 3 → ℝ := (1 / 2 : ℝ) • r_star
     eucNorm r_star = 1 ∧ eucNorm h_star = 1 / 2 ∧
     |k12 (r_star - h_star) - k12 r_star| = 21 * eucNorm h_star / (eucNorm r_star) ^ 4) := by
  sorry

/-- 16. Actual `3 × 3` real second-derivative Hessian matrix `∇² K₁₂`: Schwarz symmetry, zero trace,
sharp Frobenius ceiling `(981 / 2) / ‖p‖¹⁰`, Euler radial identity `pᵀ (∇² K₁₂) p = 12 K₁₂(p)` &
sharp radial ceiling `18 / ‖p‖³`, and exact `Matrix.mulVec` eigenvectors `(18, -21/2, -15/2)` at
`r₀ = (1, 1, 0) / √2` (Theorem 11.2(2), Eq. 11.5). -/
theorem k12_analytic_hessian_frob_radial_and_spectrum (p : Fin 3 → ℝ) (hp : p ≠ 0) :
    let H := hessMatrix k12 p
    H.transpose = H ∧
    H.trace = 0 ∧
    frobNormSq3 H ≤ (981 / 2 : ℝ) / (normSq3 p) ^ 5 ∧
    (∑ i : Fin 3, ∑ j : Fin 3, p i * H i j * p j = 12 * k12 p) ∧
    |∑ i : Fin 3, ∑ j : Fin 3, p i * H i j * p j| ≤ 18 / (eucNorm p) ^ 3 ∧
    (let r_star : Fin 3 → ℝ := ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]
     let H₀ := hessMatrix k12 r_star
     frobNormSq3 H₀ = 981 / 2 ∧
     H₀.mulVec ![1, 1, 0] = (18 : ℝ) • ![1, 1, 0] ∧
     H₀.mulVec ![1, -1, 0] = (-21 / 2 : ℝ) • ![1, -1, 0] ∧
     H₀.mulVec ![0, 0, 1] = (-15 / 2 : ℝ) • ![0, 0, 1]) := by
  sorry

/-- 17. Choice-free Aczel MLTT witness-family Strong Collection directly on canonical Mathlib4
`PSet.{0}`/`ZFSet.{0}`, isolated choice hierarchy `AC → DC → AC_ω → AC_fin`, and unconditional
ZF-only Finite Choice (Theorem 8.2(1a,2), strictly zero `Classical.choice`). -/
theorem aczel_zf_mltt_strong_collection_and_choice_hierarchy
    (R : ZFSet.{0} → ZFSet.{0} → Prop) (x : PSet.{0}) (g : x.Type → PSet.{0})
    (hg : ∀ a : x.Type, R (ZFSet.mk (x.Func a)) (ZFSet.mk (g a))) :
    (∃ Y : ZFSet.{0},
      (∀ u : ZFSet.{0}, u ∈ ZFSet.mk x → ∃ v : ZFSet.{0}, v ∈ Y ∧ R u v) ∧
      (∀ v : ZFSet.{0}, v ∈ Y → ∃ u : ZFSet.{0}, u ∈ ZFSet.mk x ∧ R u v)) ∧
    (TypeAxiomOfChoice → TypeDependentChoice) ∧
    (TypeDependentChoice → TypeCountableChoice) ∧
    (TypeCountableChoice → TypeFiniteChoice) ∧
    TypeFiniteChoice := by
  sorry

/-- 18. Choice-free Bounded Collection / Separation on canonical Mathlib4 `PSet.{0}`/`ZFSet.{0}`
given any bounding stage `S : PSet.{0}`, plus the explicit rank-1 non-collapse witness
showing `Y = {∅}` satisfies `V₁ ∉ Y` (Theorem 8.2(1b), `NEG-NS8`, zero `Classical.choice`). -/
theorem aczel_zf_bounded_collection_separation_and_v1_noncollapse
    (R : ZFSet.{0} → ZFSet.{0} → Prop) (x S : PSet.{0})
    (hS : ∀ u : ZFSet.{0}, u ∈ ZFSet.mk x → ∃ v : ZFSet.{0}, v ∈ ZFSet.mk S ∧ R u v) :
    (∃ Y : ZFSet.{0},
      (∀ u : ZFSet.{0}, u ∈ ZFSet.mk x → ∃ v : ZFSet.{0}, v ∈ Y ∧ R u v) ∧
      (∀ v : ZFSet.{0}, v ∈ Y → ∃ u : ZFSet.{0}, u ∈ ZFSet.mk x ∧ R u v)) ∧
    (let xEmpty : PSet.{0} := psetPair PSet.empty PSet.empty
     let Rtop : ZFSet.{0} → ZFSet.{0} → Prop := fun _ _ => True
     ∃ Y : ZFSet.{0},
       (∀ u : ZFSet.{0}, u ∈ ZFSet.mk xEmpty → ∃ v : ZFSet.{0}, v ∈ Y ∧ Rtop u v) ∧
       (∀ v : ZFSet.{0}, v ∈ Y → ∃ u : ZFSet.{0}, u ∈ ZFSet.mk xEmpty ∧ Rtop u v) ∧
       (∀ v : ZFSet.{0}, v ∈ Y ↔ v = ZFSet.mk PSet.empty) ∧
       ZFSet.mk (vnStage 1) ∉ Y) := by
  sorry

end MorpheusNS17Challenge
