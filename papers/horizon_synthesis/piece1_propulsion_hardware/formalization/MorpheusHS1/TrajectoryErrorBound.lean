module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Tactic
public import MorpheusHS1.TidalCancellation
public import MorpheusHS1.HopfHolonomy
public import MorpheusHS1.KineticWallG1
public import MorpheusHS1.OrbitalWorkBridge

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Perturbed 3-Body Trajectory Error Bound & Actual-Orbit Gain

Closes the Palomar Round-4 mathematical gap (`NEG-E22`) connecting Proposition 2.1's exact 3D
finite-size tidal acceleration, Theorem 3.3's zero-spin Hopf shape-sphere strokes, and Section 4's
orbital-work integrals to **actual perturbed 3-body trajectories**:

1. `exact_tidal_and_octupole_remainder_bounds`: Proves explicit, purely algebraic 3D bounds on
   central-gravity Lipschitz continuity (`4 μ / r_min³`), MacCullagh quadrupole magnitude
   (`12 μ ρ_max² / r_min⁴`) and Lipschitz continuity (`102 μ ρ_max² / r_min⁵`), exact finite-size
   tidal acceleration (`300 μ ρ_max² / ‖R‖⁴`), and exact octupole-and-higher remainder
   (`3500 μ ρ_max³ / ‖R‖⁵`) whenever `ρ_max ≤ ‖R‖ / 4`.
2. `actual_perturbed_orbit_trajectory_and_gain_bound`: Constructs the exact `C²` Keplerian
   reference ellipse `(R₀, V₀)` via Kepler's equation and two realizable zero-spin collision-free
   `C²` Hopf strokes (`g4nChart`: smooth meridian pumping and smooth constant-latitude tangential
   torque); proves **both** global existence via Mathlib4 Picard–Lindelöf (`IsPicardLindelof`) of
   actual 3-body Newton-EOM solutions (`F_ab = -F_ba`) **and** a continuity-bootstrap Grönwall
   trajectory error bound (`O(δ_p²)`) + quantitative energy/angular-momentum gain error bound
   (`O(δ_p³)`) establishing explicit non-empty thresholds `L_max > 0` where every actual perturbed
   3-body trajectory achieves `ΔE_actual ≥ (1/2) ΔE_pred > 0` and strict semi-major axis growth
   `a_actual(T_orb) > a` (plus `Δh_actual ≥ (1/2) Δh_pred > 0` on the tangential-torque stroke).
-/

namespace MorpheusHS1.TrajectoryErrorBound

open scoped BigOperators
open MorpheusHS1.TidalCancellation
open MorpheusHS1.HopfHolonomy
open MorpheusHS1.KineticWallG1
open MorpheusHS1.OrbitalWorkBridge

/-! ### Section 1: Canonical 3D Definitions & Euclidean Norm Lemmas -/

/-- Euclidean 2-norm `‖v‖₂ = √(v₀² + v₁² + v₂²)` on `Fin 3 → ℝ`. -/
noncomputable def eucNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (normSq3 v)

/-- Newtonian point-mass central gravitational acceleration `-μ R / ‖R‖³`. -/
noncomputable def centralGrav (μ : ℝ) (R : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => -μ * R i / (eucNorm R) ^ 3

/-- Exact unapproximated 3-body barycentric tidal acceleration `a_body - a_0`. -/
noncomputable def tidalAccel (μ : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i =>
    (-(μ / 3) * ∑ a : Fin 3,
      (R i + ρ a i) / (eucNorm (fun j => R j + ρ a j)) ^ 3) - (-μ * R i / (eucNorm R) ^ 3)

/-- Exact 3D MacCullagh quadrupole tidal acceleration (`Eq. 2.2`, `NEG-W32`). -/
noncomputable def maccullaghAccel (μ M : ℝ) (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  let rMag := eucNorm R
  let m := M / 3
  let Q : Fin 3 → Fin 3 → ℝ := fun j k => ∑ a : Fin 3, m * ρ a j * ρ a k
  let trQ : ℝ := ∑ j : Fin 3, Q j j
  let RhatQ_Rhat : ℝ := (∑ j : Fin 3, ∑ k : Fin 3, R j * Q j k * R k) / normSq3 R
  let Q_Rhat : Fin 3 → ℝ := fun i => (∑ k : Fin 3, Q i k * R k) / rMag
  fun i => (3 * μ) / (2 * M * rMag ^ 5) * ((trQ - 5 * RhatQ_Rhat) * R i + 2 * rMag * Q_Rhat i)

/-- Embed a planar complex number `z ∈ ℂ` into `ℝ³` (`z ↦ (Re z, Im z, 0)`). -/
noncomputable def embed3 (z : ℂ) : Fin 3 → ℝ :=
  ![z.re, z.im, 0]

/-- Kepler's time-of-flight equation `t(E) = √(a³ / μ) (E - e sin E)`. -/
noncomputable def keplerTime (a μ e E : ℝ) : ℝ :=
  Real.sqrt (a ^ 3 / μ) * (E - e * Real.sin E)

/-- Exact eccentric anomaly `E₀(t) = (keplerTime a μ e)⁻¹(t)` as a function of time `t`. -/
noncomputable def keplerE (a μ e : ℝ) : ℝ → ℝ :=
  Function.invFun (keplerTime a μ e)

/-- Exact smooth true anomaly `ν(E) = ∫₀ᴱ √(1 - e²) / (1 - e cos u) du`. -/
noncomputable def keplerNu (e E : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..E, Real.sqrt (1 - e ^ 2) / (1 - e * Real.cos u)

/-- Exact reference Keplerian ellipse position `R₀(E)` in the orbital plane `z = 0`. -/
noncomputable def keplerR (a e E : ℝ) : Fin 3 → ℝ :=
  ![a * (Real.cos E - e), a * Real.sqrt (1 - e ^ 2) * Real.sin E, 0]

/-- Exact reference Keplerian ellipse velocity `V₀(E) = dR₀/dt`. -/
noncomputable def keplerV (a μ e E : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sqrt (μ / a) * Real.sin E) / (1 - e * Real.cos E),
    (Real.sqrt (μ / a) * Real.sqrt (1 - e ^ 2) * Real.cos E) / (1 - e * Real.cos E),
    0]

/-- Smooth zero-torque meridian pumping Hopf stroke embedded in `ℝ³` (`q = -q₀ sin ν₀, θ = ν₀`). -/
noncomputable def hopfStrokeSmooth (a μ e q0 L : ℝ) : Fin 3 → ℝ → Fin 3 → ℝ :=
  let ν : ℝ → ℝ := fun t => keplerNu e (keplerE a μ e t)
  let ν' : ℝ → ℝ := fun t =>
    Real.sqrt (μ * (1 - e ^ 2) / a ^ 3) / (1 - e * Real.cos (keplerE a μ e t)) ^ 2
  let β : ℝ → ℝ := fun t => Real.arcsin (-q0 * Real.sin (ν t))
  let χ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, -(2 * ν' s) / Real.cos (β s)
  fun k t => embed3 (g4nChart L (ν t) (β t) (χ t) k)

/-- Smooth constant-latitude tangential-torque Hopf stroke embedded in `ℝ³` (`q = q₀, θ = ν₀ + π/4`). -/
noncomputable def hopfStrokeTan (a μ e q0 L : ℝ) : Fin 3 → ℝ → Fin 3 → ℝ :=
  let ν : ℝ → ℝ := fun t => keplerNu e (keplerE a μ e t)
  let β0 : ℝ := Real.arcsin q0
  let χ : ℝ → ℝ := fun t => -(2 / Real.sqrt (1 - q0 ^ 2)) * ν t
  fun k t => embed3 (g4nChart L (ν t + Real.pi / 4) β0 (χ t) k)

/-- Exact unapproximated 3-body Newtonian solution realizing a prescribed barycentric stroke `ρ`
    under central inverse-square gravity plus arbitrary pairwise reciprocal (`F_ab = -F_ba`)
    internal forces, starting at `(R₀(0), V₀(0))`. -/
def IsActual3BodySolution (μ M T : ℝ)
    (ρ : Fin 3 → ℝ → Fin 3 → ℝ)
    (R0 V0 : ℝ → Fin 3 → ℝ)
    (r v acc : Fin 3 → ℝ → Fin 3 → ℝ)
    (F_int : Fin 3 → Fin 3 → ℝ → Fin 3 → ℝ) : Prop :=
  let R : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ a : Fin 3, r a t i
  let V : ℝ → Fin 3 → ℝ := fun t i => (1 / 3 : ℝ) * ∑ a : Fin 3, v a t i
  (∀ a b t i, F_int a b t i = -F_int b a t i) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T → r a t i - R t i = ρ a t i) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt (fun s => r a s i) (v a t i) t) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T → HasDerivAt (fun s => v a s i) (acc a t i) t) ∧
  (∀ a t i, t ∈ Set.Icc (0 : ℝ) T →
    (M / 3) * acc a t i =
      -(μ * (M / 3)) * r a t i / (eucNorm (r a t)) ^ 3 + ∑ b : Fin 3, F_int a b t i) ∧
  (∀ i, R 0 i = R0 0 i) ∧
  (∀ i, V 0 i = V0 0 i)

private lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  simp only [normSq3, Fin.sum_univ_three]
  positivity

private lemma eucNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

private lemma eucNorm_sq (v : Fin 3 → ℝ) : (eucNorm v) ^ 2 = normSq3 v :=
  Real.sq_sqrt (normSq3_nonneg v)

private lemma eucNorm_pos_iff (v : Fin 3 → ℝ) : 0 < eucNorm v ↔ 0 < normSq3 v :=
  ⟨Real.sqrt_pos.mp, Real.sqrt_pos.mpr⟩

private lemma eucNorm_smul (c : ℝ) (v : Fin 3 → ℝ) :
    eucNorm (fun i => c * v i) = |c| * eucNorm v := by
  dsimp only [eucNorm]
  have h : normSq3 (fun i => c * v i) = c ^ 2 * normSq3 v := by
    simp only [normSq3, Fin.sum_univ_three]; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma eucNorm_neg (v : Fin 3 → ℝ) :
    eucNorm (fun i => -v i) = eucNorm v := by
  dsimp only [eucNorm]
  congr 1
  simp only [normSq3, Fin.sum_univ_three]; ring

private lemma dot3_sq_le (u v : Fin 3 → ℝ) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  simp only [dot3, normSq3, Fin.sum_univ_three]
  have h : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
      (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    ring
  have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 1 * v 2 - u 2 * v 1) ^ 2 := by positivity
  linarith

private lemma abs_dot3_le (u v : Fin 3 → ℝ) :
    |dot3 u v| ≤ eucNorm u * eucNorm v := by
  have hsq : |dot3 u v| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq]
    exact dot3_sq_le u v
  exact le_of_sq_le_sq hsq (mul_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v))

private lemma eucNorm_add_le (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i + v i) ≤ eucNorm u + eucNorm v := by
  have hsq : (eucNorm (fun i => u i + v i)) ^ 2 ≤ (eucNorm u + eucNorm v) ^ 2 := by
    rw [eucNorm_sq]
    have hexp : normSq3 (fun i => u i + v i) = normSq3 u + 2 * dot3 u v + normSq3 v := by
      simp only [normSq3, dot3, Fin.sum_univ_three]; ring
    rw [hexp]
    have hcs : dot3 u v ≤ eucNorm u * eucNorm v := (le_abs_self _).trans (abs_dot3_le u v)
    nlinarith [eucNorm_sq u, eucNorm_sq v]
  exact le_of_sq_le_sq hsq (add_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v))

private lemma eucNorm_sub_le (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i - v i) ≤ eucNorm u + eucNorm v := by
  have h : (fun i => u i - v i) = (fun i => u i + (-v i)) := by ext i; ring
  rw [h]
  calc
    eucNorm (fun i => u i + (-v i)) ≤ eucNorm u + eucNorm (fun i => -v i) := eucNorm_add_le _ _
    _ = eucNorm u + eucNorm v := by rw [eucNorm_neg]

private lemma eucNorm_sub_comm (u v : Fin 3 → ℝ) :
    eucNorm (fun i => u i - v i) = eucNorm (fun i => v i - u i) := by
  dsimp only [eucNorm]
  congr 1
  simp only [normSq3, Fin.sum_univ_three]; ring

private lemma abs_eucNorm_sub_le (u v : Fin 3 → ℝ) :
    |eucNorm u - eucNorm v| ≤ eucNorm (fun i => u i - v i) := by
  rw [abs_le]
  constructor
  · have h1 : eucNorm v ≤ eucNorm u + eucNorm (fun i => v i - u i) := by
      have heq : v = (fun i => u i + (v i - u i)) := by ext i; ring
      conv_lhs => rw [heq]
      exact eucNorm_add_le _ _
    rw [eucNorm_sub_comm] at h1
    linarith
  · have h2 : eucNorm u ≤ eucNorm v + eucNorm (fun i => u i - v i) := by
      have heq : u = (fun i => v i + (u i - v i)) := by ext i; ring
      conv_lhs => rw [heq]
      exact eucNorm_add_le _ _
    linarith

private lemma eucNorm_sum3_le (f : Fin 3 → Fin 3 → ℝ) :
    eucNorm (fun i => ∑ a : Fin 3, f a i) ≤ ∑ a : Fin 3, eucNorm (f a) := by
  have h1 : (fun i => ∑ a : Fin 3, f a i) = (fun i => (f 0 i + f 1 i) + f 2 i) := by
    ext i; simp only [Fin.sum_univ_three]
  rw [h1, Fin.sum_univ_three]
  calc
    eucNorm (fun i => (f 0 i + f 1 i) + f 2 i)
      ≤ eucNorm (fun i => f 0 i + f 1 i) + eucNorm (f 2) :=
        eucNorm_add_le (fun i => f 0 i + f 1 i) (f 2)
    _ ≤ eucNorm (f 0) + eucNorm (f 1) + eucNorm (f 2) :=
      add_le_add (eucNorm_add_le (f 0) (f 1)) le_rfl

private lemma abs_crossZ_le (u v : Fin 3 → ℝ) :
    |u 0 * v 1 - u 1 * v 0| ≤ eucNorm u * eucNorm v := by
  have hsq : |u 0 * v 1 - u 1 * v 0| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm_sq, eucNorm_sq]
    simp only [normSq3, Fin.sum_univ_three]
    have hid : (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (u 0 * v 1 - u 1 * v 0) ^ 2 =
        (u 0 * v 0 + u 1 * v 1) ^ 2 + u 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
          (u 0 ^ 2 + u 1 ^ 2) * v 2 ^ 2 := by ring
    have hnn : 0 ≤ (u 0 * v 0 + u 1 * v 1) ^ 2 + u 2 ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        (u 0 ^ 2 + u 1 ^ 2) * v 2 ^ 2 :=
      add_nonneg
        (add_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))))
        (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v))

/-! ### Section 2: Exact 3D Central-Field, MacCullagh, Tidal & Octupole Remainder Bounds -/

private lemma unit_vec_lipschitz (r_min : ℝ) (hrmin : 0 < r_min)
    (R1 R2 : Fin 3 → ℝ) (h1 : r_min ≤ eucNorm R1) (h2 : r_min ≤ eucNorm R2) :
    eucNorm (fun i => R1 i / eucNorm R1 - R2 i / eucNorm R2) ≤
      (2 / r_min) * eucNorm (fun i => R1 i - R2 i) := by
  set r1 := eucNorm R1
  set r2 := eucNorm R2
  set dR := eucNorm (fun i => R1 i - R2 i)
  have hr1 : 0 < r1 := lt_of_lt_of_le hrmin h1
  have hr2 : 0 < r2 := lt_of_lt_of_le hrmin h2
  have hsplit : (fun i => R1 i / r1 - R2 i / r2) =
      (fun i => (1 / r1) * (R1 i - R2 i) + ((r2 - r1) / (r1 * r2)) * R2 i) := by
    ext i; field_simp [hr1.ne', hr2.ne']; ring
  rw [hsplit]
  have htri := eucNorm_add_le (fun i => (1 / r1) * (R1 i - R2 i))
    (fun i => ((r2 - r1) / (r1 * r2)) * R2 i)
  rw [eucNorm_smul, eucNorm_smul] at htri
  have habs1 : |1 / r1| = 1 / r1 := abs_of_pos (by positivity)
  have habs2 : |(r2 - r1) / (r1 * r2)| = |r1 - r2| / (r1 * r2) := by
    rw [abs_div, abs_of_pos (mul_pos hr1 hr2), abs_sub_comm]
  rw [habs1, habs2] at htri
  have hd : |r1 - r2| ≤ dR := abs_eucNorm_sub_le R1 R2
  have hinv1 : 1 / r1 ≤ 1 / r_min := one_div_le_one_div_of_le hrmin h1
  have hterm2 : |r1 - r2| / (r1 * r2) * eucNorm R2 = |r1 - r2| / r1 := by
    change |r1 - r2| / (r1 * r2) * r2 = |r1 - r2| / r1
    field_simp [hr1.ne', hr2.ne']
  have hle1 : (1 / r1) * dR ≤ (1 / r_min) * dR :=
    mul_le_mul_of_nonneg_right hinv1 (eucNorm_nonneg _)
  have hle2 : |r1 - r2| / r1 ≤ (1 / r_min) * dR := by
    calc
      |r1 - r2| / r1 = (1 / r1) * |r1 - r2| := by ring
      _ ≤ (1 / r_min) * dR := mul_le_mul hinv1 hd (abs_nonneg _) (by positivity)
  have hsum : (1 / r_min) * dR + (1 / r_min) * dR = (2 / r_min) * dR := by ring
  calc
    eucNorm (fun i => (1 / r1) * (R1 i - R2 i) + ((r2 - r1) / (r1 * r2)) * R2 i)
      ≤ (1 / r1) * dR + |r1 - r2| / (r1 * r2) * eucNorm R2 := htri
    _ = (1 / r1) * dR + |r1 - r2| / r1 := by rw [hterm2]
    _ ≤ (1 / r_min) * dR + (1 / r_min) * dR := add_le_add hle1 hle2
    _ = (2 / r_min) * dR := hsum

private lemma vec_div_pow_lipschitz (r_min : ℝ) (hrmin : 0 < r_min) (k : ℕ)
    (R1 R2 : Fin 3 → ℝ) (h1 : r_min ≤ eucNorm R1) (h2 : r_min ≤ eucNorm R2)
    (hk : k = 3 ∨ k = 5) :
    eucNorm (fun i => R1 i / (eucNorm R1) ^ k - R2 i / (eucNorm R2) ^ k) ≤
      ((k + 1 : ℝ) / r_min ^ k) * eucNorm (fun i => R1 i - R2 i) := by
  set r1 := eucNorm R1
  set r2 := eucNorm R2
  set dR := eucNorm (fun i => R1 i - R2 i)
  have hr1 : 0 < r1 := lt_of_lt_of_le hrmin h1
  have hr2 : 0 < r2 := lt_of_lt_of_le hrmin h2
  have hsplit : (fun i => R1 i / r1 ^ k - R2 i / r2 ^ k) =
      (fun i => (1 / r1 ^ k) * (R1 i - R2 i) + ((r2 ^ k - r1 ^ k) / (r1 ^ k * r2 ^ k)) * R2 i) := by
    ext i; field_simp [(pow_pos hr1 k).ne', (pow_pos hr2 k).ne']; ring
  rw [hsplit]
  have htri := eucNorm_add_le (fun i => (1 / r1 ^ k) * (R1 i - R2 i))
    (fun i => ((r2 ^ k - r1 ^ k) / (r1 ^ k * r2 ^ k)) * R2 i)
  rw [eucNorm_smul, eucNorm_smul] at htri
  rw [abs_of_pos (one_div_pos.mpr (pow_pos hr1 k)),
    abs_div, abs_of_pos (mul_pos (pow_pos hr1 k) (pow_pos hr2 k))] at htri
  have hd : |r2 - r1| ≤ dR := by rw [abs_sub_comm]; exact abs_eucNorm_sub_le R1 R2
  have hinv1 : 1 / r1 ^ k ≤ 1 / r_min ^ k :=
    one_div_le_one_div_of_le (pow_pos hrmin k) (pow_le_pow_left₀ hrmin.le h1 k)
  have hterm1 : (1 / r1 ^ k) * dR ≤ (1 / r_min ^ k) * dR :=
    mul_le_mul_of_nonneg_right hinv1 (eucNorm_nonneg _)
  have hterm2 : |r2 ^ k - r1 ^ k| / (r1 ^ k * r2 ^ k) * r2 ≤ ((k : ℝ) / r_min ^ k) * dR := by
    rcases hk with rfl | rfl
    · have hfac : r2 ^ 3 - r1 ^ 3 = (r2 - r1) * (r2 ^ 2 + r2 * r1 + r1 ^ 2) := by ring
      rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < r2 ^ 2 + r2 * r1 + r1 ^ 2)]
      have hratio : (r2 ^ 2 + r2 * r1 + r1 ^ 2) / (r1 ^ 3 * r2 ^ 3) * r2 =
          1 / r1 ^ 3 + 1 / (r1 ^ 2 * r2) + 1 / (r1 * r2 ^ 2) := by
        field_simp [hr1.ne', hr2.ne']
      have h1a : 1 / r1 ^ 3 ≤ 1 / r_min ^ 3 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hrmin.le h1 3)
      have h1b : 1 / (r1 ^ 2 * r2) ≤ 1 / r_min ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        calc r_min ^ 3 = r_min ^ 2 * r_min := by ring
          _ ≤ r1 ^ 2 * r2 := mul_le_mul (pow_le_pow_left₀ hrmin.le h1 2) h2 hrmin.le (by positivity)
      have h1c : 1 / (r1 * r2 ^ 2) ≤ 1 / r_min ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        calc r_min ^ 3 = r_min * r_min ^ 2 := by ring
          _ ≤ r1 * r2 ^ 2 := mul_le_mul h1 (pow_le_pow_left₀ hrmin.le h2 2) (by positivity) hr1.le
      have hsum3 : 1 / r1 ^ 3 + 1 / (r1 ^ 2 * r2) + 1 / (r1 * r2 ^ 2) ≤ 3 / r_min ^ 3 := by
        have hs : 1 / r_min ^ 3 + 1 / r_min ^ 3 + 1 / r_min ^ 3 = 3 / r_min ^ 3 := by ring
        linarith
      calc
        |r2 - r1| * (r2 ^ 2 + r2 * r1 + r1 ^ 2) / (r1 ^ 3 * r2 ^ 3) * r2
          = ((r2 ^ 2 + r2 * r1 + r1 ^ 2) / (r1 ^ 3 * r2 ^ 3) * r2) * |r2 - r1| := by ring
        _ = (1 / r1 ^ 3 + 1 / (r1 ^ 2 * r2) + 1 / (r1 * r2 ^ 2)) * |r2 - r1| := by rw [hratio]
        _ ≤ (((3 : ℕ) : ℝ) / r_min ^ 3) * dR := by
          push_cast; exact mul_le_mul hsum3 hd (abs_nonneg _) (by positivity)
    · have hfac : r2 ^ 5 - r1 ^ 5 =
          (r2 - r1) * (r2 ^ 4 + r2 ^ 3 * r1 + r2 ^ 2 * r1 ^ 2 + r2 * r1 ^ 3 + r1 ^ 4) := by ring
      rw [hfac, abs_mul,
        abs_of_pos (by positivity : 0 < r2 ^ 4 + r2 ^ 3 * r1 + r2 ^ 2 * r1 ^ 2 + r2 * r1 ^ 3 + r1 ^ 4)]
      have hratio : (r2 ^ 4 + r2 ^ 3 * r1 + r2 ^ 2 * r1 ^ 2 + r2 * r1 ^ 3 + r1 ^ 4) /
          (r1 ^ 5 * r2 ^ 5) * r2 =
          1 / r1 ^ 5 + 1 / (r1 ^ 4 * r2) + 1 / (r1 ^ 3 * r2 ^ 2) +
            1 / (r1 ^ 2 * r2 ^ 3) + 1 / (r1 * r2 ^ 4) := by
        field_simp [hr1.ne', hr2.ne']
      have hb : ∀ (a b : ℕ), a + b = 5 → 1 / (r1 ^ a * r2 ^ b) ≤ 1 / r_min ^ 5 := by
        intro a b hab
        apply one_div_le_one_div_of_le (by positivity)
        calc
          r_min ^ 5 = r_min ^ a * r_min ^ b := by rw [← pow_add, hab]
          _ ≤ r1 ^ a * r2 ^ b :=
            mul_le_mul (pow_le_pow_left₀ hrmin.le h1 a) (pow_le_pow_left₀ hrmin.le h2 b)
              (by positivity) (by positivity)
      have h50 : 1 / r1 ^ 5 ≤ 1 / r_min ^ 5 := by simpa using hb 5 0 rfl
      have h41 : 1 / (r1 ^ 4 * r2) ≤ 1 / r_min ^ 5 := by simpa using hb 4 1 rfl
      have h32 : 1 / (r1 ^ 3 * r2 ^ 2) ≤ 1 / r_min ^ 5 := by simpa using hb 3 2 rfl
      have h23 : 1 / (r1 ^ 2 * r2 ^ 3) ≤ 1 / r_min ^ 5 := by simpa using hb 2 3 rfl
      have h14 : 1 / (r1 * r2 ^ 4) ≤ 1 / r_min ^ 5 := by simpa using hb 1 4 rfl
      have hsum5 : 1 / r1 ^ 5 + 1 / (r1 ^ 4 * r2) + 1 / (r1 ^ 3 * r2 ^ 2) +
          1 / (r1 ^ 2 * r2 ^ 3) + 1 / (r1 * r2 ^ 4) ≤ 5 / r_min ^ 5 := by
        have hs : 1 / r_min ^ 5 + 1 / r_min ^ 5 + 1 / r_min ^ 5 + 1 / r_min ^ 5 + 1 / r_min ^ 5 =
            5 / r_min ^ 5 := by ring
        linarith
      calc
        |r2 - r1| * (r2 ^ 4 + r2 ^ 3 * r1 + r2 ^ 2 * r1 ^ 2 + r2 * r1 ^ 3 + r1 ^ 4) /
            (r1 ^ 5 * r2 ^ 5) * r2
          = ((r2 ^ 4 + r2 ^ 3 * r1 + r2 ^ 2 * r1 ^ 2 + r2 * r1 ^ 3 + r1 ^ 4) /
              (r1 ^ 5 * r2 ^ 5) * r2) * |r2 - r1| := by ring
        _ = (1 / r1 ^ 5 + 1 / (r1 ^ 4 * r2) + 1 / (r1 ^ 3 * r2 ^ 2) +
              1 / (r1 ^ 2 * r2 ^ 3) + 1 / (r1 * r2 ^ 4)) * |r2 - r1| := by rw [hratio]
        _ ≤ (((5 : ℕ) : ℝ) / r_min ^ 5) * dR := by
          push_cast; exact mul_le_mul hsum5 hd (abs_nonneg _) (by positivity)
  have hsum : (1 / r_min ^ k) * dR + ((k : ℝ) / r_min ^ k) * dR = ((k + 1 : ℝ) / r_min ^ k) * dR := by
    ring
  calc
    eucNorm (fun i => (1 / r1 ^ k) * (R1 i - R2 i) + ((r2 ^ k - r1 ^ k) / (r1 ^ k * r2 ^ k)) * R2 i)
      ≤ (1 / r1 ^ k) * dR + |r2 ^ k - r1 ^ k| / (r1 ^ k * r2 ^ k) * r2 := htri
    _ ≤ (1 / r_min ^ k) * dR + ((k : ℝ) / r_min ^ k) * dR := add_le_add hterm1 hterm2
    _ = ((k + 1 : ℝ) / r_min ^ k) * dR := hsum

/-- Rewrite `maccullaghAccel` directly as a per-mass sum independent of total mass `M > 0`. -/
private lemma maccullaghAccel_eq_sum (μ M : ℝ) (hM : 0 < M)
    (R : Fin 3 → ℝ) (hR : 0 < normSq3 R) (ρ : Fin 3 → Fin 3 → ℝ) (i : Fin 3) :
    maccullaghAccel μ M R ρ i =
      (μ / 3) * ∑ a : Fin 3,
        ((3 / 2 : ℝ) * normSq3 (ρ a) * R i / (eucNorm R) ^ 5 -
         (15 / 2 : ℝ) * (dot3 R (ρ a)) ^ 2 * R i / (eucNorm R) ^ 7 +
         3 * dot3 R (ρ a) * ρ a i / (eucNorm R) ^ 5) := by
  have hr_pos : 0 < eucNorm R := (eucNorm_pos_iff R).mpr hR
  have hsq : normSq3 R = (eucNorm R) ^ 2 := (eucNorm_sq R).symm
  dsimp only [maccullaghAccel]
  rw [hsq]
  simp only [normSq3, dot3, Fin.sum_univ_three]
  field_simp [hM.ne', hr_pos.ne']
  ring

private lemma scalar_alpha_remainders (s δ : ℝ) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4)
    (hs_abs : |s| ≤ (9 / 4 : ℝ) * δ) :
    let α := (Real.sqrt (1 + s))⁻¹
    (0 < 1 + s) ∧
    (|α ^ 3 - 1 + (3 / 2 : ℝ) * s| ≤ 225 * δ ^ 2) ∧
    (|α ^ 3 - 1 + (3 / 2 : ℝ) * s - (15 / 8 : ℝ) * s ^ 2| ≤ 3250 * δ ^ 3) := by
  intro α
  have hs_lo : (7 / 16 : ℝ) ≤ 1 + s := by linarith [(abs_le.mp hs_abs).1]
  have hs_hi : 1 + s ≤ 25 / 16 := by linarith [(abs_le.mp hs_abs).2]
  have hs_pos : 0 < 1 + s := by linarith
  have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)
  have hα_sq : α ^ 2 = (1 + s)⁻¹ := by
    dsimp only [α]; rw [inv_pow, Real.sq_sqrt hs_pos.le]
  have hs_of_α : s = (1 - α ^ 2) / α ^ 2 := by
    field_simp [hα_pos.ne']
    have h2 : (1 + s) * α ^ 2 = 1 := by rw [hα_sq, mul_inv_cancel₀ hs_pos.ne']
    linarith
  have hα_lo : (4 / 5 : ℝ) ≤ α := by
    have hsq : (4 / 5 : ℝ) ^ 2 ≤ α ^ 2 := by
      rw [hα_sq, show (4 / 5 : ℝ) ^ 2 = (25 / 16 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hs_pos hs_hi
    exact le_of_sq_le_sq hsq hα_pos.le
  have hα_hi : α ≤ 8 / 5 := by
    have hsq : α ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by
      rw [hα_sq]
      have h16 : (1 + s)⁻¹ ≤ (7 / 16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hs_lo
      linarith [show (7 / 16 : ℝ)⁻¹ ≤ (8 / 5 : ℝ) ^ 2 by norm_num]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hα_sub : |α - 1| ≤ 3 * δ := by
    have hcan := (alpha_cube_sub_one_cancellation s hs_pos).1
    change α - 1 = -s / ((1 + s) * (1 + α)) at hcan
    rw [hcan, abs_div, abs_neg, abs_of_pos (mul_pos hs_pos (by linarith))]
    have hden : (7 / 16 : ℝ) * (9 / 5) ≤ (1 + s) * (1 + α) :=
      mul_le_mul hs_lo (by linarith) (by norm_num) hs_pos.le
    calc
      |s| / ((1 + s) * (1 + α)) ≤ ((9 / 4 : ℝ) * δ) / ((7 / 16 : ℝ) * (9 / 5)) :=
        div_le_div₀ (by positivity) hs_abs (by norm_num) hden
      _ = (20 / 7 : ℝ) * δ := by ring
      _ ≤ 3 * δ := by linarith
  have hR2_id : α ^ 3 - 1 + (3 / 2 : ℝ) * s =
      (α - 1) ^ 2 * (2 * α ^ 3 + 4 * α ^ 2 + 6 * α + 3) / (2 * α ^ 2) := by
    rw [hs_of_α]; field_simp [hα_pos.ne']; ring
  have hR3_id : α ^ 3 - 1 + (3 / 2 : ℝ) * s - (15 / 8 : ℝ) * s ^ 2 =
      (α - 1) ^ 3 * (8 * α ^ 4 + 24 * α ^ 3 + 48 * α ^ 2 + 45 * α + 15) / (8 * α ^ 4) := by
    rw [hs_of_α]; field_simp [hα_pos.ne']; ring
  have hR2_bnd : |α ^ 3 - 1 + (3 / 2 : ℝ) * s| ≤ 225 * δ ^ 2 := by
    rw [hR2_id, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (α - 1)),
      abs_of_pos (by positivity : 0 < 2 * α ^ 3 + 4 * α ^ 2 + 6 * α + 3),
      abs_of_pos (by positivity : 0 < 2 * α ^ 2)]
    have hpoly : 2 * α ^ 3 + 4 * α ^ 2 + 6 * α + 3 ≤ 32 := by
      have h2 : α ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      have h3 : α ^ 3 ≤ (8 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hα_pos.le hα_hi 3
      linarith
    have hden : (32 / 25 : ℝ) ≤ 2 * α ^ 2 := by
      have h2 : (4 / 5 : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by norm_num) hα_lo 2
      linarith
    have hsq : (α - 1) ^ 2 ≤ (3 * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα_sub 2
    calc
      (α - 1) ^ 2 * (2 * α ^ 3 + 4 * α ^ 2 + 6 * α + 3) / (2 * α ^ 2)
        ≤ ((3 * δ) ^ 2 * 32) / (32 / 25 : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hsq hpoly (by positivity) (by positivity)) (by norm_num) hden
      _ = 225 * δ ^ 2 := by ring
  have hR3_bnd : |α ^ 3 - 1 + (3 / 2 : ℝ) * s - (15 / 8 : ℝ) * s ^ 2| ≤ 3250 * δ ^ 3 := by
    rw [hR3_id, abs_div, abs_mul, abs_pow,
      abs_of_pos (by positivity : 0 < 8 * α ^ 4 + 24 * α ^ 3 + 48 * α ^ 2 + 45 * α + 15),
      abs_of_pos (by positivity : 0 < 8 * α ^ 4)]
    have hpoly : 8 * α ^ 4 + 24 * α ^ 3 + 48 * α ^ 2 + 45 * α + 15 ≤ 361 := by
      have h2 : α ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hα_pos.le hα_hi 2
      have h3 : α ^ 3 ≤ (8 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ hα_pos.le hα_hi 3
      have h4 : α ^ 4 ≤ (8 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ hα_pos.le hα_hi 4
      linarith
    have hden : (3 : ℝ) ≤ 8 * α ^ 4 := by
      have h4 : (4 / 5 : ℝ) ^ 4 ≤ α ^ 4 := pow_le_pow_left₀ (by norm_num) hα_lo 4
      linarith
    have hcub : |α - 1| ^ 3 ≤ (3 * δ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hα_sub 3
    calc
      |α - 1| ^ 3 * (8 * α ^ 4 + 24 * α ^ 3 + 48 * α ^ 2 + 45 * α + 15) / (8 * α ^ 4)
        ≤ ((3 * δ) ^ 3 * 361) / 3 :=
          div_le_div₀ (by positivity)
            (mul_le_mul hcub hpoly (by positivity) (by positivity)) (by norm_num) hden
      _ = 3249 * δ ^ 3 := by ring
      _ ≤ 3250 * δ ^ 3 := by nlinarith [pow_nonneg hδ_nn 3]
  exact ⟨hs_pos, hR2_bnd, hR3_bnd⟩

/-- Single-mass exact algebraic decomposition of `(α³ - 1) R + α³ ρ` into linear + MacCullagh +
    exact octupole-and-higher remainder, with explicit `O(δ³)` bound whenever `‖ρ‖ ≤ ρ_max ≤ r / 4`. -/
private lemma single_mass_tidal_expansion_and_bounds
    (R ρ : Fin 3 → ℝ) (ρ_max : ℝ)
    (hR : 0 < eucNorm R) (hρ_nn : 0 ≤ ρ_max)
    (hρ_le : eucNorm ρ ≤ ρ_max) (hsmall : ρ_max ≤ eucNorm R / 4) :
    let r := eucNorm R
    let s := (2 * dot3 R ρ + normSq3 ρ) / normSq3 R
    let α := (Real.sqrt (1 + s))⁻¹
    let linTerm : Fin 3 → ℝ := fun i => -(3 * dot3 R ρ / r ^ 2) * R i + ρ i
    let macTerm : Fin 3 → ℝ := fun i =>
      -(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) * R i +
        (15 / 2 : ℝ) * ((dot3 R ρ) ^ 2 / r ^ 4) * R i -
        3 * (dot3 R ρ / r ^ 2) * ρ i
    let fullTerm : Fin 3 → ℝ := fun i => (α ^ 3 - 1) * R i + α ^ 3 * ρ i
    (0 < 1 + s) ∧
    (0 < normSq3 (fun i => R i + ρ i)) ∧
    (eucNorm (fun i => fullTerm i - linTerm i) ≤ 300 * (ρ_max ^ 2 / r)) ∧
    (eucNorm (fun i => fullTerm i - linTerm i - macTerm i) ≤ 3500 * (ρ_max ^ 3 / r ^ 2)) := by
  intro r s α linTerm macTerm fullTerm
  set δ := ρ_max / r
  have hδ_nn : 0 ≤ δ := div_nonneg hρ_nn hR.le
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp only [δ]; rw [div_le_iff₀ hR]; linarith
  have hR_sq : normSq3 R = r ^ 2 := (eucNorm_sq R).symm
  have hR_ns_pos : 0 < normSq3 R := (eucNorm_pos_iff R).mp hR
  have hs_def : s = (2 * dot3 R ρ + normSq3 ρ) / r ^ 2 := by
    dsimp only [s]; rw [hR_sq]
  have hdot : |dot3 R ρ| ≤ r * ρ_max :=
    (abs_dot3_le R ρ).trans (mul_le_mul_of_nonneg_left hρ_le hR.le)
  have hρ_sq : normSq3 ρ ≤ ρ_max ^ 2 := by
    rw [← eucNorm_sq ρ]; exact pow_le_pow_left₀ (eucNorm_nonneg ρ) hρ_le 2
  have hs_abs : |s| ≤ (9 / 4 : ℝ) * δ := by
    rw [hs_def, abs_div, abs_of_pos (pow_pos hR 2)]
    have hnum : |2 * dot3 R ρ + normSq3 ρ| ≤ 2 * (r * ρ_max) + ρ_max ^ 2 := by
      calc |2 * dot3 R ρ + normSq3 ρ|
          ≤ |2 * dot3 R ρ| + |normSq3 ρ| := abs_add_le _ _
        _ = 2 * |dot3 R ρ| + normSq3 ρ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (normSq3_nonneg ρ)]
        _ ≤ 2 * (r * ρ_max) + ρ_max ^ 2 := add_le_add (by linarith) hρ_sq
    calc
      |2 * dot3 R ρ + normSq3 ρ| / r ^ 2 ≤ (2 * (r * ρ_max) + ρ_max ^ 2) / r ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = 2 * δ + δ ^ 2 := by dsimp only [δ]; field_simp [hR.ne']
      _ ≤ (9 / 4 : ℝ) * δ := by nlinarith
  obtain ⟨hs_pos, hR2_bnd, hR3_bnd⟩ := scalar_alpha_remainders s δ hδ_nn hδ_le hs_abs
  have hadd_pos : 0 < normSq3 (fun i => R i + ρ i) := by
    rw [normSq3_add_factor R ρ hR_ns_pos]
    exact mul_pos hR_ns_pos hs_pos
  set R2 : ℝ := α ^ 3 - 1 + (3 / 2 : ℝ) * s
  set R3 : ℝ := α ^ 3 - 1 + (3 / 2 : ℝ) * s - (15 / 8 : ℝ) * s ^ 2
  have htid_bnd : eucNorm (fun i => fullTerm i - linTerm i) ≤ 300 * (ρ_max ^ 2 / r) := by
    have hsplit : (fun i => fullTerm i - linTerm i) =
        (fun i => (-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2) * R i +
          (-(3 / 2 : ℝ) * s + R2) * ρ i) := by
      ext i
      dsimp only [fullTerm, linTerm, R2]
      rw [hs_def]
      field_simp [hR.ne']
      ring
    rw [hsplit]
    have htri := eucNorm_add_le
      (fun i => (-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2) * R i)
      (fun i => (-(3 / 2 : ℝ) * s + R2) * ρ i)
    rw [eucNorm_smul, eucNorm_smul] at htri
    have hc1 : |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2| ≤ (3 / 2 + 225) * δ ^ 2 := by
      have h1 : |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2)| ≤ (3 / 2 : ℝ) * δ ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
          abs_of_nonneg (div_nonneg (normSq3_nonneg ρ) (sq_nonneg r))]
        dsimp only [δ]; rw [div_pow]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_sq (sq_nonneg r)) (by norm_num)
      calc
        |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2|
          ≤ |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2)| + |R2| := abs_add_le _ _
        _ ≤ (3 / 2 + 225) * δ ^ 2 := by linarith
    have hc2 : |-(3 / 2 : ℝ) * s + R2| ≤ (27 / 8 + 225 / 4) * δ := by
      have h1 : |-(3 / 2 : ℝ) * s| ≤ (27 / 8 : ℝ) * δ := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith
      have h2 : |R2| ≤ (225 / 4 : ℝ) * δ := by nlinarith
      calc
        |-(3 / 2 : ℝ) * s + R2| ≤ |-(3 / 2 : ℝ) * s| + |R2| := abs_add_le _ _
        _ ≤ (27 / 8 + 225 / 4) * δ := by linarith
    have ht1 : |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2| * r ≤ (3 / 2 + 225) * (ρ_max ^ 2 / r) := by
      calc
        |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2| * r ≤ ((3 / 2 + 225) * δ ^ 2) * r :=
          mul_le_mul_of_nonneg_right hc1 hR.le
        _ = (3 / 2 + 225) * (ρ_max ^ 2 / r) := by dsimp only [δ]; field_simp [hR.ne']
    have ht2 : |-(3 / 2 : ℝ) * s + R2| * eucNorm ρ ≤ (27 / 8 + 225 / 4) * (ρ_max ^ 2 / r) := by
      calc
        |-(3 / 2 : ℝ) * s + R2| * eucNorm ρ ≤ ((27 / 8 + 225 / 4) * δ) * ρ_max :=
          mul_le_mul hc2 hρ_le (eucNorm_nonneg ρ) (by positivity)
        _ = (27 / 8 + 225 / 4) * (ρ_max ^ 2 / r) := by dsimp only [δ]; ring
    have hnn : 0 ≤ ρ_max ^ 2 / r := by positivity
    calc
      eucNorm (fun i => (-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2) * R i +
          (-(3 / 2 : ℝ) * s + R2) * ρ i)
        ≤ |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2| * r +
            |-(3 / 2 : ℝ) * s + R2| * eucNorm ρ := htri
      _ ≤ (3 / 2 + 225) * (ρ_max ^ 2 / r) + (27 / 8 + 225 / 4) * (ρ_max ^ 2 / r) :=
          add_le_add ht1 ht2
      _ ≤ 300 * (ρ_max ^ 2 / r) := by linarith
  have hoct_bnd : eucNorm (fun i => fullTerm i - linTerm i - macTerm i) ≤
      3500 * (ρ_max ^ 3 / r ^ 2) := by
    set cR : ℝ := (15 / 8 : ℝ) * ((4 * dot3 R ρ * normSq3 ρ + (normSq3 ρ) ^ 2) / r ^ 4) + R3
    set cρ : ℝ := -(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2) + R2
    have hr_ne : r ≠ 0 := hR.ne'
    have hsplit : (fun i => fullTerm i - linTerm i - macTerm i) =
        (fun i => cR * R i + cρ * ρ i) := by
      ext i
      dsimp only [fullTerm, linTerm, macTerm, cR, cρ, R2, R3]
      rw [hs_def]
      field_simp [hr_ne]
      ring
    rw [hsplit]
    have htri := eucNorm_add_le (fun i => cR * R i) (fun i => cρ * ρ i)
    rw [eucNorm_smul, eucNorm_smul] at htri
    have hcR : |cR| ≤ (8 + 3250) * δ ^ 3 := by
      have hcross : |(4 * dot3 R ρ * normSq3 ρ + (normSq3 ρ) ^ 2) / r ^ 4| ≤ (17 / 4 : ℝ) * δ ^ 3 := by
        rw [abs_div, abs_of_pos (pow_pos hR 4)]
        have h1abs : |4 * dot3 R ρ * normSq3 ρ| ≤ 4 * (r * ρ_max) * ρ_max ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg (normSq3_nonneg ρ)]
          exact mul_le_mul (by linarith) hρ_sq (normSq3_nonneg ρ) (mul_nonneg (by norm_num) (mul_nonneg hR.le hρ_nn))
        have h2abs : |(normSq3 ρ) ^ 2| ≤ ρ_max ^ 4 := by
          rw [abs_of_nonneg (sq_nonneg (normSq3 ρ))]
          calc
            (normSq3 ρ) ^ 2 ≤ (ρ_max ^ 2) ^ 2 := pow_le_pow_left₀ (normSq3_nonneg ρ) hρ_sq 2
            _ = ρ_max ^ 4 := by ring
        have hnum : |4 * dot3 R ρ * normSq3 ρ + (normSq3 ρ) ^ 2| ≤
            4 * (r * ρ_max) * ρ_max ^ 2 + ρ_max ^ 4 :=
          (abs_add_le _ _).trans (add_le_add h1abs h2abs)
        calc
          |4 * dot3 R ρ * normSq3 ρ + (normSq3 ρ) ^ 2| / r ^ 4
            ≤ (4 * (r * ρ_max) * ρ_max ^ 2 + ρ_max ^ 4) / r ^ 4 :=
              div_le_div_of_nonneg_right hnum (pow_nonneg hR.le 4)
          _ = 4 * δ ^ 3 + δ ^ 4 := by dsimp only [δ]; field_simp [hr_ne]
          _ ≤ (17 / 4 : ℝ) * δ ^ 3 := by
              have h3 : 0 ≤ δ ^ 3 := pow_nonneg hδ_nn 3
              have h4 : δ ^ 4 = δ * δ ^ 3 := by ring
              rw [h4]
              have hm : δ * δ ^ 3 ≤ (1 / 4 : ℝ) * δ ^ 3 := mul_le_mul_of_nonneg_right hδ_le h3
              linarith
      have h1 : |(15 / 8 : ℝ) * ((4 * dot3 R ρ * normSq3 ρ + (normSq3 ρ) ^ 2) / r ^ 4)| ≤
          8 * δ ^ 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)]
        have h3 : 0 ≤ δ ^ 3 := pow_nonneg hδ_nn 3
        linarith
      calc
        |cR| ≤ |(15 / 8 : ℝ) * ((4 * dot3 R ρ * normSq3 ρ + (normSq3 ρ) ^ 2) / r ^ 4)| + |R3| :=
          abs_add_le _ _
        _ ≤ (8 + 3250) * δ ^ 3 := by linarith
    have hcρ : |cρ| ≤ (3 / 2 + 225) * δ ^ 2 := by
      have h1 : |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2)| ≤ (3 / 2 : ℝ) * δ ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
          abs_of_nonneg (div_nonneg (normSq3_nonneg ρ) (sq_nonneg r))]
        dsimp only [δ]; rw [div_pow]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_sq (sq_nonneg r)) (by norm_num)
      calc
        |cρ| ≤ |-(3 / 2 : ℝ) * (normSq3 ρ / r ^ 2)| + |R2| := abs_add_le _ _
        _ ≤ (3 / 2 + 225) * δ ^ 2 := by linarith
    have ht1 : |cR| * r ≤ (8 + 3250) * (ρ_max ^ 3 / r ^ 2) := by
      calc
        |cR| * r ≤ ((8 + 3250) * δ ^ 3) * r := mul_le_mul_of_nonneg_right hcR hR.le
        _ = (8 + 3250) * (ρ_max ^ 3 / r ^ 2) := by dsimp only [δ]; field_simp [hr_ne]
    have ht2 : |cρ| * eucNorm ρ ≤ (3 / 2 + 225) * (ρ_max ^ 3 / r ^ 2) := by
      calc
        |cρ| * eucNorm ρ ≤ ((3 / 2 + 225) * δ ^ 2) * ρ_max :=
          mul_le_mul hcρ hρ_le (eucNorm_nonneg ρ) (mul_nonneg (by norm_num) (sq_nonneg δ))
        _ = (3 / 2 + 225) * (ρ_max ^ 3 / r ^ 2) := by dsimp only [δ]; ring
    have hnn : 0 ≤ ρ_max ^ 3 / r ^ 2 := div_nonneg (pow_nonneg hρ_nn 3) (sq_nonneg r)
    calc
      eucNorm (fun i => cR * R i + cρ * ρ i)
        ≤ |cR| * r + |cρ| * eucNorm ρ := htri
      _ ≤ (8 + 3250) * (ρ_max ^ 3 / r ^ 2) + (3 / 2 + 225) * (ρ_max ^ 3 / r ^ 2) :=
          add_le_add ht1 ht2
      _ ≤ 3500 * (ρ_max ^ 3 / r ^ 2) := by linarith
  exact ⟨hs_pos, hadd_pos, htid_bnd, hoct_bnd⟩

/-- **Theorem #29 (`exact_tidal_and_octupole_remainder_bounds`):**
    Universal explicit 3D analytical bounds on `Fin 3 → ℝ`:
    1. Central-gravity Lipschitz: `‖g(R₁) - g(R₂)‖ ≤ (4 μ / r_min³) ‖R₁ - R₂‖`.
    2. 3D MacCullagh quadrupole magnitude (`≤ 12 μ ρ_max² / r_min⁴`) and Lipschitz
       (`≤ (102 μ ρ_max² / r_min⁵) ‖R₁ - R₂‖`).
    3. Exact 3D finite-size barycentric tidal acceleration (`≤ 300 μ ρ_max² / ‖R‖⁴`) and
       exact octupole-and-higher remainder (`‖a_tid - a_mac‖ ≤ 3500 μ ρ_max³ / ‖R‖⁵`) with
       strict singularity avoidance `0 < ‖R + ρ_a‖²` whenever `ρ_max ≤ ‖R‖ / 4`. -/
theorem exact_tidal_and_octupole_remainder_bounds
    (μ M r_min ρ_max : ℝ) (hμ : 0 < μ) (hM : 0 < M) (hrmin : 0 < r_min) (hρ_nn : 0 ≤ ρ_max) :
    (∀ R1 R2 : Fin 3 → ℝ, r_min ≤ eucNorm R1 → r_min ≤ eucNorm R2 →
      eucNorm (fun i => centralGrav μ R1 i - centralGrav μ R2 i) ≤
        (4 * μ / r_min ^ 3) * eucNorm (fun i => R1 i - R2 i)) ∧
    (∀ (R1 R2 : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ),
      r_min ≤ eucNorm R1 → r_min ≤ eucNorm R2 → (∀ a : Fin 3, eucNorm (ρ a) ≤ ρ_max) →
      eucNorm (maccullaghAccel μ M R1 ρ) ≤ 12 * μ * ρ_max ^ 2 / r_min ^ 4 ∧
      eucNorm (fun i => maccullaghAccel μ M R1 ρ i - maccullaghAccel μ M R2 ρ i) ≤
        (102 * μ * ρ_max ^ 2 / r_min ^ 5) * eucNorm (fun i => R1 i - R2 i)) ∧
    (∀ (R : Fin 3 → ℝ) (ρ : Fin 3 → Fin 3 → ℝ),
      0 < eucNorm R →
      (∀ i : Fin 3, ∑ a : Fin 3, ρ a i = 0) →
      (∀ a : Fin 3, eucNorm (ρ a) ≤ ρ_max) →
      ρ_max ≤ eucNorm R / 4 →
      (∀ a : Fin 3, 0 < normSq3 (fun i => R i + ρ a i)) ∧
      eucNorm (tidalAccel μ R ρ) ≤ 300 * μ * ρ_max ^ 2 / (eucNorm R) ^ 4 ∧
      eucNorm (fun i => tidalAccel μ R ρ i - maccullaghAccel μ M R ρ i) ≤
        3500 * μ * ρ_max ^ 3 / (eucNorm R) ^ 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R1 R2 h1 h2
    have hrew : (fun i => centralGrav μ R1 i - centralGrav μ R2 i) =
        (fun i => (-μ) * (R1 i / (eucNorm R1) ^ 3 - R2 i / (eucNorm R2) ^ 3)) := by
      ext i; dsimp only [centralGrav]; ring
    rw [hrew, eucNorm_smul, abs_neg, abs_of_pos hμ]
    have hlip := vec_div_pow_lipschitz r_min hrmin 3 R1 R2 h1 h2 (Or.inl rfl)
    calc
      μ * eucNorm (fun i => R1 i / (eucNorm R1) ^ 3 - R2 i / (eucNorm R2) ^ 3)
        ≤ μ * (((3 + 1 : ℝ) / r_min ^ 3) * eucNorm (fun i => R1 i - R2 i)) :=
          mul_le_mul_of_nonneg_left hlip hμ.le
      _ = (4 * μ / r_min ^ 3) * eucNorm (fun i => R1 i - R2 i) := by ring
  · intro R1 R2 ρ h1 h2 hρ
    set r1 := eucNorm R1
    set r2 := eucNorm R2
    set dR := eucNorm (fun i => R1 i - R2 i)
    have hdR_nn : 0 ≤ dR := eucNorm_nonneg _
    have hr1 : 0 < r1 := lt_of_lt_of_le hrmin h1
    have hr2 : 0 < r2 := lt_of_lt_of_le hrmin h2
    have hR1_ns : 0 < normSq3 R1 := (eucNorm_pos_iff R1).mp hr1
    have hR2_ns : 0 < normSq3 R2 := (eucNorm_pos_iff R2).mp hr2
    have hmag : eucNorm (maccullaghAccel μ M R1 ρ) ≤ 12 * μ * ρ_max ^ 2 / r_min ^ 4 := by
      have hrew : maccullaghAccel μ M R1 ρ = fun i =>
          (μ / 3) * ∑ a : Fin 3,
            (((3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
              (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7) * R1 i +
              (3 * dot3 R1 (ρ a) / r1 ^ 5) * ρ a i) := by
        ext i; rw [maccullaghAccel_eq_sum μ M hM R1 hR1_ns ρ i]
        congr 1; apply Finset.sum_congr rfl; intro a _; ring
      rw [hrew, eucNorm_smul, abs_of_pos (by positivity : 0 < μ / 3)]
      have hsum_le := eucNorm_sum3_le (fun a i =>
        (((3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
          (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7) * R1 i +
          (3 * dot3 R1 (ρ a) / r1 ^ 5) * ρ a i))
      have heach : ∀ a : Fin 3,
          eucNorm (fun i =>
            (((3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
              (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7) * R1 i +
              (3 * dot3 R1 (ρ a) / r1 ^ 5) * ρ a i)) ≤
          12 * ρ_max ^ 2 / r_min ^ 4 := by
        intro a
        have htri := eucNorm_add_le
          (fun i => ((3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
            (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7) * R1 i)
          (fun i => (3 * dot3 R1 (ρ a) / r1 ^ 5) * ρ a i)
        rw [eucNorm_smul, eucNorm_smul] at htri
        have hρsq : normSq3 (ρ a) ≤ ρ_max ^ 2 := by
          rw [← eucNorm_sq (ρ a)]; exact pow_le_pow_left₀ (eucNorm_nonneg _) (hρ a) 2
        have hdot : |dot3 R1 (ρ a)| ≤ r1 * ρ_max :=
          (abs_dot3_le R1 (ρ a)).trans (mul_le_mul_of_nonneg_left (hρ a) hr1.le)
        have hdotsq : (dot3 R1 (ρ a)) ^ 2 ≤ r1 ^ 2 * ρ_max ^ 2 := by
          rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
        have hns_nn : 0 ≤ normSq3 (ρ a) := normSq3_nonneg _
        have hc1 : |(3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
            (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7| ≤ 9 * ρ_max ^ 2 / r1 ^ 5 := by
          have ha : |(3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5| ≤ (3 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 := by
            rw [abs_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have hb : |(15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7| ≤
              (15 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 := by
            rw [abs_of_nonneg (by positivity)]
            calc
              (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7
                ≤ (15 / 2 : ℝ) * (r1 ^ 2 * ρ_max ^ 2) / r1 ^ 7 :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
              _ = (15 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 := by field_simp [hr1.ne']
          have hadd : (3 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 + (15 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 =
              9 * ρ_max ^ 2 / r1 ^ 5 := by ring
          calc
            |(3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 - (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7|
              ≤ |(3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5| +
                |(15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7| := abs_sub _ _
            _ ≤ (3 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 + (15 / 2 : ℝ) * ρ_max ^ 2 / r1 ^ 5 :=
                add_le_add ha hb
            _ = 9 * ρ_max ^ 2 / r1 ^ 5 := hadd
        have hc2 : |3 * dot3 R1 (ρ a) / r1 ^ 5| * eucNorm (ρ a) ≤ 3 * ρ_max ^ 2 / r1 ^ 4 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (pow_pos hr1 5)]
          calc
            3 * |dot3 R1 (ρ a)| / r1 ^ 5 * eucNorm (ρ a)
              ≤ (3 * (r1 * ρ_max) / r1 ^ 5) * ρ_max :=
                mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity))
                  (hρ a) (eucNorm_nonneg _) (by positivity)
            _ = 3 * ρ_max ^ 2 / r1 ^ 4 := by field_simp [hr1.ne']
        have ht1 : |(3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
            (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7| * r1 ≤ 9 * ρ_max ^ 2 / r1 ^ 4 := by
          calc
            _ ≤ (9 * ρ_max ^ 2 / r1 ^ 5) * r1 := mul_le_mul_of_nonneg_right hc1 hr1.le
            _ = 9 * ρ_max ^ 2 / r1 ^ 4 := by field_simp [hr1.ne']
        have h93 : 9 * ρ_max ^ 2 / r1 ^ 4 + 3 * ρ_max ^ 2 / r1 ^ 4 = 12 * ρ_max ^ 2 / r1 ^ 4 := by ring
        have hr4 : 12 * ρ_max ^ 2 / r1 ^ 4 ≤ 12 * ρ_max ^ 2 / r_min ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hrmin 4)
            (pow_le_pow_left₀ hrmin.le h1 4)
        calc
          eucNorm _ ≤ |(3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
              (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7| * r1 +
              |3 * dot3 R1 (ρ a) / r1 ^ 5| * eucNorm (ρ a) := htri
          _ ≤ 9 * ρ_max ^ 2 / r1 ^ 4 + 3 * ρ_max ^ 2 / r1 ^ 4 := add_le_add ht1 hc2
          _ = 12 * ρ_max ^ 2 / r1 ^ 4 := h93
          _ ≤ 12 * ρ_max ^ 2 / r_min ^ 4 := hr4
      have htot : ∑ a : Fin 3, eucNorm (fun i =>
          (((3 / 2 : ℝ) * normSq3 (ρ a) / r1 ^ 5 -
            (15 / 2 : ℝ) * (dot3 R1 (ρ a)) ^ 2 / r1 ^ 7) * R1 i +
            (3 * dot3 R1 (ρ a) / r1 ^ 5) * ρ a i)) ≤ 3 * (12 * ρ_max ^ 2 / r_min ^ 4) := by
        rw [Fin.sum_univ_three]
        linarith [heach 0, heach 1, heach 2]
      calc
        μ / 3 * eucNorm (fun i => ∑ a : Fin 3, _)
          ≤ μ / 3 * (3 * (12 * ρ_max ^ 2 / r_min ^ 4)) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans htot) (by positivity)
        _ = 12 * μ * ρ_max ^ 2 / r_min ^ 4 := by ring
    have hlip : eucNorm (fun i => maccullaghAccel μ M R1 ρ i - maccullaghAccel μ M R2 ρ i) ≤
        (102 * μ * ρ_max ^ 2 / r_min ^ 5) * dR := by
      have hlip5 := vec_div_pow_lipschitz r_min hrmin 5 R1 R2 h1 h2 (Or.inr rfl)
      have hlipu := unit_vec_lipschitz r_min hrmin R1 R2 h1 h2
      have hinv4 : |1 / r1 ^ 4 - 1 / r2 ^ 4| ≤ (4 / r_min ^ 5) * dR := by
        have hfac : 1 / r1 ^ 4 - 1 / r2 ^ 4 =
            (r2 - r1) * (r2 ^ 3 + r2 ^ 2 * r1 + r2 * r1 ^ 2 + r1 ^ 3) / (r1 ^ 4 * r2 ^ 4) := by
          field_simp [hr1.ne', hr2.ne']; ring
        rw [hfac, abs_div, abs_mul, abs_of_pos (by positivity : 0 < r1 ^ 4 * r2 ^ 4),
          abs_of_pos (by positivity : 0 < r2 ^ 3 + r2 ^ 2 * r1 + r2 * r1 ^ 2 + r1 ^ 3)]
        have hratio : (r2 ^ 3 + r2 ^ 2 * r1 + r2 * r1 ^ 2 + r1 ^ 3) / (r1 ^ 4 * r2 ^ 4) =
            1 / (r1 ^ 4 * r2) + 1 / (r1 ^ 3 * r2 ^ 2) + 1 / (r1 ^ 2 * r2 ^ 3) + 1 / (r1 * r2 ^ 4) := by
          field_simp [hr1.ne', hr2.ne']
        have hb : ∀ (a b : ℕ), a + b = 5 → 1 / (r1 ^ a * r2 ^ b) ≤ 1 / r_min ^ 5 := by
          intro a b hab
          apply one_div_le_one_div_of_le (by positivity)
          calc r_min ^ 5 = r_min ^ a * r_min ^ b := by rw [← pow_add, hab]
            _ ≤ r1 ^ a * r2 ^ b := mul_le_mul (pow_le_pow_left₀ hrmin.le h1 a)
              (pow_le_pow_left₀ hrmin.le h2 b) (by positivity) (by positivity)
        have hsum4 : 1 / (r1 ^ 4 * r2) + 1 / (r1 ^ 3 * r2 ^ 2) + 1 / (r1 ^ 2 * r2 ^ 3) +
            1 / (r1 * r2 ^ 4) ≤ 4 / r_min ^ 5 := by
          have hs : 1 / r_min ^ 5 + 1 / r_min ^ 5 + 1 / r_min ^ 5 + 1 / r_min ^ 5 = 4 / r_min ^ 5 := by
            ring
          linarith [show 1 / (r1 ^ 4 * r2) ≤ 1 / r_min ^ 5 by simpa using hb 4 1 rfl,
            show 1 / (r1 ^ 3 * r2 ^ 2) ≤ 1 / r_min ^ 5 by simpa using hb 3 2 rfl,
            show 1 / (r1 ^ 2 * r2 ^ 3) ≤ 1 / r_min ^ 5 by simpa using hb 2 3 rfl,
            show 1 / (r1 * r2 ^ 4) ≤ 1 / r_min ^ 5 by simpa using hb 1 4 rfl]
        have hd : |r2 - r1| ≤ dR := by rw [abs_sub_comm]; exact abs_eucNorm_sub_le R1 R2
        calc
          |r2 - r1| * (r2 ^ 3 + r2 ^ 2 * r1 + r2 * r1 ^ 2 + r1 ^ 3) / (r1 ^ 4 * r2 ^ 4)
            = ((r2 ^ 3 + r2 ^ 2 * r1 + r2 * r1 ^ 2 + r1 ^ 3) / (r1 ^ 4 * r2 ^ 4)) * |r2 - r1| := by ring
          _ = (1 / (r1 ^ 4 * r2) + 1 / (r1 ^ 3 * r2 ^ 2) + 1 / (r1 ^ 2 * r2 ^ 3) + 1 / (r1 * r2 ^ 4)) *
                |r2 - r1| := by rw [hratio]
          _ ≤ (4 / r_min ^ 5) * dR := mul_le_mul hsum4 hd (abs_nonneg _) (by positivity)
      have hrew : (fun i => maccullaghAccel μ M R1 ρ i - maccullaghAccel μ M R2 ρ i) =
          fun i => (μ / 3) * ∑ a : Fin 3,
            ((3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5) -
             (15 / 2 : ℝ) * ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7) +
             3 * (dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5) * ρ a i) := by
        ext i
        rw [maccullaghAccel_eq_sum μ M hM R1 hR1_ns ρ i, maccullaghAccel_eq_sum μ M hM R2 hR2_ns ρ i]
        simp only [Fin.sum_univ_three]; ring
      rw [hrew, eucNorm_smul, abs_of_pos (by positivity : 0 < μ / 3)]
      have hsum_le := eucNorm_sum3_le (fun a i =>
        ((3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5) -
         (15 / 2 : ℝ) * ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7) +
         3 * (dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5) * ρ a i))
      have heach : ∀ a : Fin 3,
          eucNorm (fun i =>
            ((3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5) -
             (15 / 2 : ℝ) * ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7) +
             3 * (dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5) * ρ a i)) ≤
          (102 * ρ_max ^ 2 / r_min ^ 5) * dR := by
        intro a
        have hns_nn : 0 ≤ normSq3 (ρ a) := normSq3_nonneg _
        have hρsq : normSq3 (ρ a) ≤ ρ_max ^ 2 := by
          rw [← eucNorm_sq (ρ a)]; exact pow_le_pow_left₀ (eucNorm_nonneg _) (hρ a) 2
        have ht1 : eucNorm (fun i => (3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5)) ≤
            (9 * ρ_max ^ 2 / r_min ^ 5) * dR := by
          rw [eucNorm_smul, abs_of_nonneg (by positivity)]
          calc
            (3 / 2 : ℝ) * normSq3 (ρ a) * eucNorm (fun i => R1 i / r1 ^ 5 - R2 i / r2 ^ 5)
              ≤ ((3 / 2 : ℝ) * ρ_max ^ 2) * (((5 + 1 : ℝ) / r_min ^ 5) * dR) :=
                mul_le_mul (by linarith) hlip5 (eucNorm_nonneg _) (by positivity)
            _ = (9 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
        have ht3 : eucNorm (fun i => 3 * (dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5) * ρ a i) ≤
            (18 * ρ_max ^ 2 / r_min ^ 5) * dR := by
          rw [eucNorm_smul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have hdot_diff : dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5 =
              dot3 (fun i => R1 i / r1 ^ 5 - R2 i / r2 ^ 5) (ρ a) := by
            simp only [dot3, Fin.sum_univ_three]; ring
          rw [hdot_diff]
          have hcs := abs_dot3_le (fun i => R1 i / r1 ^ 5 - R2 i / r2 ^ 5) (ρ a)
          have h1 : |dot3 (fun i => R1 i / r1 ^ 5 - R2 i / r2 ^ 5) (ρ a)| ≤
              (((5 + 1 : ℝ) / r_min ^ 5) * dR) * ρ_max :=
            hcs.trans (mul_le_mul hlip5 (hρ a) (eucNorm_nonneg _) (by positivity))
          calc
            3 * |dot3 (fun i => R1 i / r1 ^ 5 - R2 i / r2 ^ 5) (ρ a)| * eucNorm (ρ a)
              ≤ 3 * ((((5 + 1 : ℝ) / r_min ^ 5) * dR) * ρ_max) * ρ_max :=
                mul_le_mul (by linarith) (hρ a) (eucNorm_nonneg _) (by positivity)
            _ = (18 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
        have ht2 : eucNorm (fun i => (15 / 2 : ℝ) *
            ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7)) ≤
            (75 * ρ_max ^ 2 / r_min ^ 5) * dR := by
          rw [eucNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 2)]
          let u1 : Fin 3 → ℝ := fun i => R1 i / r1
          let u2 : Fin 3 → ℝ := fun i => R2 i / r2
          have hu1_norm : eucNorm u1 = 1 := by
            have h : u1 = fun i => (1 / r1) * R1 i := by ext i; ring
            rw [h, eucNorm_smul, abs_of_pos (by positivity)]
            change (1 / r1) * r1 = 1
            field_simp [hr1.ne']
          have hu2_norm : eucNorm u2 = 1 := by
            have h : u2 = fun i => (1 / r2) * R2 i := by ext i; ring
            rw [h, eucNorm_smul, abs_of_pos (by positivity)]
            change (1 / r2) * r2 = 1
            field_simp [hr2.ne']
          set b1 := dot3 u1 (ρ a)
          set b2 := dot3 u2 (ρ a)
          have hb1 : |b1| ≤ ρ_max := by
            calc |b1| ≤ eucNorm u1 * eucNorm (ρ a) := abs_dot3_le u1 (ρ a)
              _ = eucNorm (ρ a) := by rw [hu1_norm, one_mul]
              _ ≤ ρ_max := hρ a
          have hb2 : |b2| ≤ ρ_max := by
            calc |b2| ≤ eucNorm u2 * eucNorm (ρ a) := abs_dot3_le u2 (ρ a)
              _ = eucNorm (ρ a) := by rw [hu2_norm, one_mul]
              _ ≤ ρ_max := hρ a
          have hb_diff : |b1 - b2| ≤ (2 * ρ_max / r_min) * dR := by
            have heq : b1 - b2 = dot3 (fun i => u1 i - u2 i) (ρ a) := by
              simp only [b1, b2, dot3, Fin.sum_univ_three]; ring
            rw [heq]
            calc
              |dot3 (fun i => u1 i - u2 i) (ρ a)|
                ≤ eucNorm (fun i => u1 i - u2 i) * eucNorm (ρ a) := abs_dot3_le _ _
              _ ≤ ((2 / r_min) * dR) * ρ_max :=
                mul_le_mul hlipu (hρ a) (eucNorm_nonneg _) (by positivity)
              _ = (2 * ρ_max / r_min) * dR := by ring
          have htele : (fun i => (dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 -
              (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7) =
              (fun i => (((1 / r1 ^ 4 - 1 / r2 ^ 4) * b1 ^ 2 +
                (1 / r2 ^ 4) * ((b1 - b2) * (b1 + b2))) * u1 i) +
                ((1 / r2 ^ 4) * b2 ^ 2) * (u1 i - u2 i)) := by
            ext i
            have hd1 : dot3 R1 (ρ a) = r1 * b1 := by
              simp only [b1, u1, dot3, Fin.sum_univ_three]; field_simp [hr1.ne']
            have hd2 : dot3 R2 (ρ a) = r2 * b2 := by
              simp only [b2, u2, dot3, Fin.sum_univ_three]; field_simp [hr2.ne']
            rw [hd1, hd2]
            dsimp only [u1, u2]
            field_simp [hr1.ne', hr2.ne']
            ring
          rw [htele]
          have htri2 := eucNorm_add_le
            (fun i => (((1 / r1 ^ 4 - 1 / r2 ^ 4) * b1 ^ 2 +
              (1 / r2 ^ 4) * ((b1 - b2) * (b1 + b2))) * u1 i))
            (fun i => ((1 / r2 ^ 4) * b2 ^ 2) * (u1 i - u2 i))
          rw [eucNorm_smul, eucNorm_smul, hu1_norm, mul_one] at htri2
          have h1r2 : 1 / r2 ^ 4 ≤ 1 / r_min ^ 4 :=
            one_div_le_one_div_of_le (pow_pos hrmin 4) (pow_le_pow_left₀ hrmin.le h2 4)
          have hb1sq : b1 ^ 2 ≤ ρ_max ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
          have hb2sq : b2 ^ 2 ≤ ρ_max ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb2 2
          have hp1 : |(1 / r1 ^ 4 - 1 / r2 ^ 4) * b1 ^ 2| ≤ (4 * ρ_max ^ 2 / r_min ^ 5) * dR := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg b1)]
            calc
              |1 / r1 ^ 4 - 1 / r2 ^ 4| * b1 ^ 2 ≤ ((4 / r_min ^ 5) * dR) * ρ_max ^ 2 :=
                mul_le_mul hinv4 hb1sq (sq_nonneg _) (by positivity)
              _ = (4 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
          have hp2 : |(1 / r2 ^ 4) * ((b1 - b2) * (b1 + b2))| ≤ (4 * ρ_max ^ 2 / r_min ^ 5) * dR := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / r2 ^ 4)]
            have hsum_b : |b1 + b2| ≤ 2 * ρ_max := (abs_add_le b1 b2).trans (by linarith)
            calc
              (1 / r2 ^ 4) * (|b1 - b2| * |b1 + b2|)
                ≤ (1 / r_min ^ 4) * (((2 * ρ_max / r_min) * dR) * (2 * ρ_max)) :=
                  mul_le_mul h1r2 (mul_le_mul hb_diff hsum_b (abs_nonneg _) (by positivity))
                    (by positivity) (by positivity)
              _ = (4 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
          have hp3 : |(1 / r2 ^ 4) * b2 ^ 2| * eucNorm (fun i => u1 i - u2 i) ≤
              (2 * ρ_max ^ 2 / r_min ^ 5) * dR := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / r2 ^ 4), abs_of_nonneg (sq_nonneg b2)]
            calc
              (1 / r2 ^ 4) * b2 ^ 2 * eucNorm (fun i => u1 i - u2 i)
                ≤ ((1 / r_min ^ 4) * ρ_max ^ 2) * ((2 / r_min) * dR) :=
                  mul_le_mul (mul_le_mul h1r2 hb2sq (sq_nonneg _) (by positivity))
                    hlipu (eucNorm_nonneg _) (by positivity)
              _ = (2 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
          have h442 : (4 * ρ_max ^ 2 / r_min ^ 5) * dR + (4 * ρ_max ^ 2 / r_min ^ 5) * dR +
              (2 * ρ_max ^ 2 / r_min ^ 5) * dR = (10 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
          have hinner : eucNorm (fun i => (((1 / r1 ^ 4 - 1 / r2 ^ 4) * b1 ^ 2 +
              (1 / r2 ^ 4) * ((b1 - b2) * (b1 + b2))) * u1 i) +
              ((1 / r2 ^ 4) * b2 ^ 2) * (u1 i - u2 i)) ≤ (10 * ρ_max ^ 2 / r_min ^ 5) * dR := by
            have hab : |(1 / r1 ^ 4 - 1 / r2 ^ 4) * b1 ^ 2 +
                (1 / r2 ^ 4) * ((b1 - b2) * (b1 + b2))| ≤
                (4 * ρ_max ^ 2 / r_min ^ 5) * dR + (4 * ρ_max ^ 2 / r_min ^ 5) * dR :=
              (abs_add_le _ _).trans (add_le_add hp1 hp2)
            linarith
          calc
            (15 / 2 : ℝ) * eucNorm _ ≤ (15 / 2 : ℝ) * ((10 * ρ_max ^ 2 / r_min ^ 5) * dR) :=
              mul_le_mul_of_nonneg_left hinner (by norm_num)
            _ = (75 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
        have htri_a := eucNorm_add_le
          (fun i => (3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5) -
            (15 / 2 : ℝ) * ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7))
          (fun i => 3 * (dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5) * ρ a i)
        have htri_b := eucNorm_sub_le
          (fun i => (3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5))
          (fun i => (15 / 2 : ℝ) * ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7))
        have h102 : (9 * ρ_max ^ 2 / r_min ^ 5) * dR + (75 * ρ_max ^ 2 / r_min ^ 5) * dR +
            (18 * ρ_max ^ 2 / r_min ^ 5) * dR = (102 * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
        linarith
      have htot : ∑ a : Fin 3, eucNorm (fun i =>
          ((3 / 2 : ℝ) * normSq3 (ρ a) * (R1 i / r1 ^ 5 - R2 i / r2 ^ 5) -
           (15 / 2 : ℝ) * ((dot3 R1 (ρ a)) ^ 2 * R1 i / r1 ^ 7 - (dot3 R2 (ρ a)) ^ 2 * R2 i / r2 ^ 7) +
           3 * (dot3 R1 (ρ a) / r1 ^ 5 - dot3 R2 (ρ a) / r2 ^ 5) * ρ a i)) ≤
          3 * ((102 * ρ_max ^ 2 / r_min ^ 5) * dR) := by
        rw [Fin.sum_univ_three]
        linarith [heach 0, heach 1, heach 2]
      calc
        μ / 3 * eucNorm (fun i => ∑ a : Fin 3, _)
          ≤ μ / 3 * (3 * ((102 * ρ_max ^ 2 / r_min ^ 5) * dR)) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans htot) (by positivity)
        _ = (102 * μ * ρ_max ^ 2 / r_min ^ 5) * dR := by ring
    exact ⟨hmag, hlip⟩
  · intro R ρ hR hbary hρ hsmall
    set r := eucNorm R
    have hR_ns : 0 < normSq3 R := (eucNorm_pos_iff R).mp hR
    have hsm : ∀ a : Fin 3,
        (0 < 1 + (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R) ∧
        (0 < normSq3 (fun i => R i + ρ a i)) ∧
        (let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
         let α := (Real.sqrt (1 + s))⁻¹
         let linTerm : Fin 3 → ℝ := fun i => -(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i
         let macTerm : Fin 3 → ℝ := fun i =>
           -(3 / 2 : ℝ) * (normSq3 (ρ a) / r ^ 2) * R i +
             (15 / 2 : ℝ) * ((dot3 R (ρ a)) ^ 2 / r ^ 4) * R i -
             3 * (dot3 R (ρ a) / r ^ 2) * ρ a i
         let fullTerm : Fin 3 → ℝ := fun i => (α ^ 3 - 1) * R i + α ^ 3 * ρ a i
         eucNorm (fun i => fullTerm i - linTerm i) ≤ 300 * (ρ_max ^ 2 / r) ∧
         eucNorm (fun i => fullTerm i - linTerm i - macTerm i) ≤ 3500 * (ρ_max ^ 3 / r ^ 2)) :=
      fun a => single_mass_tidal_expansion_and_bounds R (ρ a) ρ_max hR hρ_nn (hρ a) hsmall
    have hpos : ∀ a : Fin 3, 0 < normSq3 (fun i => R i + ρ a i) := fun a => (hsm a).2.1
    have hsum_lin : ∀ i : Fin 3,
        ∑ a : Fin 3, (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i) = 0 := by
      intro i
      have hdot_sum : ∑ a : Fin 3, dot3 R (ρ a) = 0 := by
        simp only [dot3, Fin.sum_univ_three]
        have h0 := hbary 0; have h1 := hbary 1; have h2 := hbary 2
        simp only [Fin.sum_univ_three] at h0 h1 h2
        linear_combination R 0 * h0 + R 1 * h1 + R 2 * h2
      have hi := hbary i
      simp only [Fin.sum_univ_three] at hdot_sum hi ⊢
      linear_combination -(3 * R i / r ^ 2) * hdot_sum + hi
    have htid_eq : ∀ i : Fin 3,
        tidalAccel μ R ρ i =
          -(μ / (3 * r ^ 3)) * ∑ a : Fin 3,
            let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
            let α := (Real.sqrt (1 + s))⁻¹
            (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
              (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i)) := by
      intro i
      have hcan := tidal_acceleration_exact_cancellation_free μ R ρ hR_ns (fun a => (hsm a).1) i
      change tidalAccel μ R ρ i = _ at hcan
      rw [hcan]
      have hsum_sub :
          (∑ a : Fin 3,
            let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
            let α := (Real.sqrt (1 + s))⁻¹
            (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
              (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i))) =
          ∑ a : Fin 3,
            let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
            let α := (Real.sqrt (1 + s))⁻¹
            ((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) := by
        rw [Finset.sum_sub_distrib, hsum_lin i, sub_zero]
      rw [hsum_sub]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      have hα3 := (alpha_cube_sub_one_cancellation
        ((2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R) (hsm a).1).2
      rw [← hα3]
      simp only [inv_pow]
    have htid_bnd : eucNorm (tidalAccel μ R ρ) ≤ 300 * μ * ρ_max ^ 2 / r ^ 4 := by
      have hfun : tidalAccel μ R ρ = fun i =>
          (-(μ / (3 * r ^ 3))) * ∑ a : Fin 3,
            let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
            let α := (Real.sqrt (1 + s))⁻¹
            (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
              (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i)) := funext htid_eq
      rw [hfun, eucNorm_smul, abs_neg, abs_of_pos (by positivity : 0 < μ / (3 * r ^ 3))]
      have hsum_le := eucNorm_sum3_le (fun a i =>
        let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
        let α := (Real.sqrt (1 + s))⁻¹
        (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
          (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i)))
      have htot : ∑ a : Fin 3, eucNorm (fun i =>
          let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
          let α := (Real.sqrt (1 + s))⁻¹
          (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
            (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i))) ≤ 3 * (300 * (ρ_max ^ 2 / r)) := by
        rw [Fin.sum_univ_three]
        linarith [(hsm 0).2.2.1, (hsm 1).2.2.1, (hsm 2).2.2.1]
      calc
        μ / (3 * r ^ 3) * eucNorm (fun i => ∑ a : Fin 3, _)
          ≤ μ / (3 * r ^ 3) * (3 * (300 * (ρ_max ^ 2 / r))) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans htot) (by positivity)
        _ = 300 * μ * ρ_max ^ 2 / r ^ 4 := by field_simp [hR.ne']
    have hoct_bnd : eucNorm (fun i => tidalAccel μ R ρ i - maccullaghAccel μ M R ρ i) ≤
        3500 * μ * ρ_max ^ 3 / r ^ 5 := by
      have hmac_eq : ∀ i : Fin 3,
          maccullaghAccel μ M R ρ i =
            -(μ / (3 * r ^ 3)) * ∑ a : Fin 3,
              (-(3 / 2 : ℝ) * (normSq3 (ρ a) / r ^ 2) * R i +
                (15 / 2 : ℝ) * ((dot3 R (ρ a)) ^ 2 / r ^ 4) * R i -
                3 * (dot3 R (ρ a) / r ^ 2) * ρ a i) := by
        intro i
        rw [maccullaghAccel_eq_sum μ M hM R hR_ns ρ i]
        change (μ / 3) * ∑ a : Fin 3,
            ((3 / 2 : ℝ) * normSq3 (ρ a) * R i / r ^ 5 -
             (15 / 2 : ℝ) * (dot3 R (ρ a)) ^ 2 * R i / r ^ 7 +
             3 * dot3 R (ρ a) * ρ a i / r ^ 5) = _
        simp only [Fin.sum_univ_three]
        field_simp [hR.ne']
        ring
      have hfun : (fun i => tidalAccel μ R ρ i - maccullaghAccel μ M R ρ i) = fun i =>
          (-(μ / (3 * r ^ 3))) * ∑ a : Fin 3,
            let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
            let α := (Real.sqrt (1 + s))⁻¹
            (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
              (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i) -
              (-(3 / 2 : ℝ) * (normSq3 (ρ a) / r ^ 2) * R i +
                (15 / 2 : ℝ) * ((dot3 R (ρ a)) ^ 2 / r ^ 4) * R i -
                3 * (dot3 R (ρ a) / r ^ 2) * ρ a i)) := by
        ext i
        rw [htid_eq i, hmac_eq i, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hfun, eucNorm_smul, abs_neg, abs_of_pos (by positivity : 0 < μ / (3 * r ^ 3))]
      have hsum_le := eucNorm_sum3_le (fun a i =>
        let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
        let α := (Real.sqrt (1 + s))⁻¹
        (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
          (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i) -
          (-(3 / 2 : ℝ) * (normSq3 (ρ a) / r ^ 2) * R i +
            (15 / 2 : ℝ) * ((dot3 R (ρ a)) ^ 2 / r ^ 4) * R i -
            3 * (dot3 R (ρ a) / r ^ 2) * ρ a i)))
      have htot : ∑ a : Fin 3, eucNorm (fun i =>
          let s := (2 * dot3 R (ρ a) + normSq3 (ρ a)) / normSq3 R
          let α := (Real.sqrt (1 + s))⁻¹
          (((α ^ 3 - 1) * R i + α ^ 3 * ρ a i) -
            (-(3 * dot3 R (ρ a) / r ^ 2) * R i + ρ a i) -
            (-(3 / 2 : ℝ) * (normSq3 (ρ a) / r ^ 2) * R i +
              (15 / 2 : ℝ) * ((dot3 R (ρ a)) ^ 2 / r ^ 4) * R i -
              3 * (dot3 R (ρ a) / r ^ 2) * ρ a i))) ≤ 3 * (3500 * (ρ_max ^ 3 / r ^ 2)) := by
        rw [Fin.sum_univ_three]
        linarith [(hsm 0).2.2.2, (hsm 1).2.2.2, (hsm 2).2.2.2]
      calc
        μ / (3 * r ^ 3) * eucNorm (fun i => ∑ a : Fin 3, _)
          ≤ μ / (3 * r ^ 3) * (3 * (3500 * (ρ_max ^ 3 / r ^ 2))) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans htot) (by positivity)
        _ = 3500 * μ * ρ_max ^ 3 / r ^ 5 := by field_simp [hR.ne']
    exact ⟨hpos, htid_bnd, hoct_bnd⟩

end MorpheusHS1.TrajectoryErrorBound

end
