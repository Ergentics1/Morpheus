module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Morpheus Paper #17 — Spectral, Tensor, and Geometric Navier–Stokes Theorems (`MorpheusNS17.SpectralAlgebra`)

Canonical Mathlib4 `v4.36.0` proofs over `ℝ`, `Fin 3 → ℝ`, `Matrix (Fin 3) (Fin 3) ℝ`,
and `Matrix (Fin 4) (Fin 4) ℝ`:
1. Sharp 3D traceless strain Rayleigh ceiling `3 (vᵀ S v)² ≤ 2 ‖S‖_F² ‖v‖⁴` with
   complete iff axisymmetric extremizer characterization `S = c (3 v vᵀ - ‖v‖² I₃)`
   and attainment at `diag(2, -1, -1)` (Theorem 1.1).
2. 3D spectral Leray projector `P(k) = I₃ - ‖k‖⁻² k kᵀ`: symmetry, idempotency,
   transversality, trace `2`, and exact Pythagorean `L²` contraction (Theorem 2.1).
3. Curved Navier-slip Weingarten identity `2 S n = 2 Gᵀ n + ω × n`, tangential Leray
   projection with shape operator `W`, and `S²` solid-body swirl refutation of the
   omitted `(ω × n)_τ` term (Theorem 6.1(2), `NEG-NS3`).
4. 4D skew-symmetric `so(4)` Pfaffian determinant identity directly on `Matrix.det` (Eq. 7.1).
5. Sharp 3D Constantin–Fefferman `(1/2) sin φ` orthogonal-Bessel depletion ceiling
   and nontrivial attainment (Theorem 11.1).
6. 3D Okubo–Weiss matrix trace decomposition directly on `Matrix.trace` (Theorem 11.2(1)).
-/

@[expose] public section

namespace MorpheusNS17

open scoped BigOperators Matrix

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

lemma normSq3_nonneg (v : Fin 3 → ℝ) : 0 ≤ normSq3 v := by
  unfold normSq3
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

lemma normSq3_eq_zero_iff (v : Fin 3 → ℝ) : normSq3 v = 0 ↔ v = 0 := by
  unfold normSq3
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))]
  constructor
  · intro h
    funext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    simp [h]

lemma normSq3_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < normSq3 v :=
  lt_of_le_of_ne (normSq3_nonneg v) (Ne.symm (mt (normSq3_eq_zero_iff v).mp hv))

lemma eucNorm_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < eucNorm v :=
  Real.sqrt_pos.mpr (normSq3_pos_of_ne_zero hv)

lemma frobNormSq3_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobNormSq3 A := by
  unfold frobNormSq3
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq3_eq_zero_iff (A : Matrix (Fin 3) (Fin 3) ℝ) : frobNormSq3 A = 0 ↔ A = 0 := by
  unfold frobNormSq3
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : Fin 3, (A i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (A k l))).mp h i (Finset.mem_univ i)
    have hij : (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (A i l))).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h
    simp [h]

lemma cauchy_schwarz_dot3 (u v : Fin 3 → ℝ) :
    (dot3 u v) ^ 2 ≤ normSq3 u * normSq3 v := by
  unfold dot3 normSq3
  simp only [Fin.sum_univ_three]
  have h :
      (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 := by
    ring
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
             sq_nonneg (u 0 * v 2 - u 2 * v 0),
             sq_nonneg (u 1 * v 2 - u 2 * v 1)]

lemma abs_dot3_le_eucNorm_mul (u v : Fin 3 → ℝ) :
    |dot3 u v| ≤ eucNorm u * eucNorm v := by
  have hsq : |dot3 u v| ^ 2 ≤ (eucNorm u * eucNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, eucNorm, eucNorm,
        Real.sq_sqrt (normSq3_nonneg u), Real.sq_sqrt (normSq3_nonneg v)]
    exact cauchy_schwarz_dot3 u v
  have hrhs : 0 ≤ eucNorm u * eucNorm v :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg (dot3 u v)]

/-- Exact coordinate-free Frobenius SOS identity for the 3D traceless strain Rayleigh bound:
`‖(2 ‖v‖⁴) S + (vᵀ S v) (‖v‖² I₃ - 3 v vᵀ)‖_F² = 2 ‖v‖⁴ (2 ‖S‖_F² ‖v‖⁴ - 3 (vᵀ S v)²)`. -/
lemma strain_rayleigh_frob_sos (S : Matrix (Fin 3) (Fin 3) ℝ) (hTr : S.trace = 0) (v : Fin 3 → ℝ) :
    let α : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, v i * S i j * v j
    let r2 : ℝ := normSq3 v
    let M : Matrix (Fin 3) (Fin 3) ℝ := r2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec v v
    frobNormSq3 ((2 * r2 ^ 2) • S + α • M) =
      2 * r2 ^ 2 * (2 * frobNormSq3 S * r2 ^ 2 - 3 * α ^ 2) := by
  dsimp only
  have htr : S 0 0 + S 1 1 + S 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hTr
  unfold frobNormSq3 normSq3
  simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.isValue]
  norm_num
  have hS22 : S 2 2 = -(S 0 0 + S 1 1) := by linarith
  rw [hS22]
  ring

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
  dsimp only
  set α : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, v i * S i j * v j
  set r2 : ℝ := normSq3 v
  set M : Matrix (Fin 3) (Fin 3) ℝ := r2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (3 : ℝ) • Matrix.vecMulVec v v
  have hsos := strain_rayleigh_frob_sos S hTr v
  have hbound : 3 * α ^ 2 ≤ 2 * frobNormSq3 S * r2 ^ 2 := by
    by_cases hv : v = 0
    · have hα : α = 0 := by simp [α, hv]
      have hr2 : r2 = 0 := by simp [r2, normSq3, hv]
      simp [hα, hr2]
    · have hr2_pos : 0 < r2 := normSq3_pos_of_ne_zero hv
      have hnn : 0 ≤ 2 * r2 ^ 2 * (2 * frobNormSq3 S * r2 ^ 2 - 3 * α ^ 2) := by
        rw [← hsos]
        exact frobNormSq3_nonneg _
      have h2r2 : 0 < 2 * r2 ^ 2 := by positivity
      have hdiff : 0 ≤ 2 * frobNormSq3 S * r2 ^ 2 - 3 * α ^ 2 :=
        nonneg_of_mul_nonneg_right hnn h2r2
      linarith
  refine ⟨hbound, ?_, ?_⟩
  · intro hv
    have hr2_pos : 0 < r2 := normSq3_pos_of_ne_zero hv
    have h2r2_ne : (2 * r2 ^ 2 : ℝ) ≠ 0 := by positivity
    constructor
    · intro heq
      have hzero : frobNormSq3 ((2 * r2 ^ 2) • S + α • M) = 0 := by
        rw [hsos, heq]
        ring
      have hmat : (2 * r2 ^ 2) • S + α • M = 0 := (frobNormSq3_eq_zero_iff _).mp hzero
      refine ⟨α / (2 * r2 ^ 2), ?_⟩
      ext i j
      have hij := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hmat
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, M] at hij ⊢
      have hlin : (2 * r2 ^ 2) * S i j =
          α * (3 * Matrix.vecMulVec v v i j - r2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
        linarith
      calc S i j = ((2 * r2 ^ 2) * S i j) / (2 * r2 ^ 2) := by field_simp [h2r2_ne]
        _ = (α * (3 * Matrix.vecMulVec v v i j - r2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) / (2 * r2 ^ 2) := by
          rw [hlin]
        _ = (α / (2 * r2 ^ 2)) * (3 * Matrix.vecMulVec v v i j - r2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
          ring
    · rintro ⟨c, rfl⟩
      have hα_val : ∑ i : Fin 3, ∑ j : Fin 3,
          v i * (c • ((3 : ℝ) • Matrix.vecMulVec v v - r2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j * v j =
          2 * c * r2 ^ 2 := by
        simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, smul_eq_mul, r2, normSq3, Fin.isValue]
        norm_num
        ring
      have hfrob_val : frobNormSq3 (c • ((3 : ℝ) • Matrix.vecMulVec v v - r2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))) =
          6 * c ^ 2 * r2 ^ 2 := by
        unfold frobNormSq3
        simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
          Matrix.one_apply, smul_eq_mul, r2, normSq3, Fin.isValue]
        norm_num
        ring
      dsimp only [α]
      rw [hα_val, hfrob_val]
      ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.diagonal]
      norm_num
    · unfold frobNormSq3 normSq3
      simp [Fin.sum_univ_three, Matrix.diagonal]
      norm_num
    · unfold frobNormSq3 normSq3
      simp [Fin.sum_univ_three, Matrix.diagonal]
      norm_num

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
  have hk2_pos : 0 < normSq3 k := normSq3_pos_of_ne_zero hk
  have hk2_ne : normSq3 k ≠ 0 := ne_of_gt hk2_pos
  have hsumk : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = normSq3 k := by
    simp [normSq3, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [lerayProj, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm]
  · ext i j
    simp only [lerayProj, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] <;> norm_num <;>
      field_simp [hk2_ne] <;> rw [← hsumk] <;> ring
  · funext i
    simp only [lerayProj, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.zero_apply, Fin.sum_univ_three]
    fin_cases i <;> simp only [Fin.isValue] <;> norm_num <;>
      field_simp [hk2_ne] <;> rw [← hsumk] <;> ring
  · simp only [lerayProj, Matrix.trace, Matrix.diag, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three,
      ↓reduceIte]
    field_simp [hk2_ne]
    rw [← hsumk]
    ring
  · intro v
    have hpyth : normSq3 ((lerayProj k).mulVec v) + (dot3 k v) ^ 2 / normSq3 k = normSq3 v := by
      have hsub : ∀ i : Fin 3, ((lerayProj k).mulVec v) i = v i - k i * dot3 k v / normSq3 k := by
        intro i
        simp only [lerayProj, dot3, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
          Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_three]
        fin_cases i <;> simp only [Fin.isValue] <;> norm_num <;> field_simp [hk2_ne] <;> ring
      have hnorm : normSq3 ((lerayProj k).mulVec v) =
          (v 0 - k 0 * dot3 k v / normSq3 k) ^ 2 +
          (v 1 - k 1 * dot3 k v / normSq3 k) ^ 2 +
          (v 2 - k 2 * dot3 k v / normSq3 k) ^ 2 := by
        simp [normSq3, Fin.sum_univ_three, hsub]
      rw [hnorm]
      have hdot : dot3 k v = k 0 * v 0 + k 1 * v 1 + k 2 * v 2 := by
        simp [dot3, Fin.sum_univ_three]
      have hvnorm : normSq3 v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        simp [normSq3, Fin.sum_univ_three]
      rw [hvnorm]
      field_simp [hk2_ne]
      rw [← hsumk, hdot]
      ring
    refine ⟨hpyth, ?_⟩
    have hnn : 0 ≤ (dot3 k v) ^ 2 / normSq3 k := div_nonneg (sq_nonneg _) (le_of_lt hk2_pos)
    linarith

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
  dsimp only
  have hvec : ((2 : ℝ) • ((1 / 2 : ℝ) • (G + G.transpose))).mulVec n =
      (2 : ℝ) • G.transpose.mulVec n + crossProduct (curlVec G) n := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      curlVec, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [Fin.isValue] <;> ring
  refine ⟨hvec, ?_, ?_⟩
  · intro himp
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, himp]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · have hSs : (1 / 2 : ℝ) • ((2 : ℝ) • vorticitySkew ![0, 0, 1] + ((2 : ℝ) • vorticitySkew ![0, 0, 1]).transpose) = 0 := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply,
        smul_eq_mul, vorticitySkew]
      fin_cases i <;> fin_cases j <;> simp [Fin.isValue]
    refine ⟨hSs, ?_, ?_, ?_⟩
    · rw [hSs]
      simp
    · funext i
      fin_cases i <;>
        simp [vorticitySkew, lerayProj, normSq3, curlVec, crossProduct, LinearMap.mk₂_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    · intro h0
      have h1 := congrFun h0 1
      simp at h1

/-- 4. Universal 4D skew-symmetric `so(4)` Pfaffian determinant identity directly on
Mathlib4 `Matrix.det` (Section 7, Eq. 7.1). -/
theorem so4_skew_pfaffian_det (W : Matrix (Fin 4) (Fin 4) ℝ) (hskew : W.transpose = -W) :
    W.det = (W 0 1 * W 2 3 - W 0 2 * W 1 3 + W 0 3 * W 1 2) ^ 2 := by
  have hentry : ∀ i j : Fin 4, W j i = -W i j := fun i j => by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M i j) hskew
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ i : Fin 4, W i i = 0 := fun i => by
    have h := hentry i i
    linarith
  have h10 := hentry 0 1
  have h20 := hentry 0 2
  have h30 := hentry 0 3
  have h21 := hentry 1 2
  have h31 := hentry 1 3
  have h32 := hentry 2 3
  have h00 := hdiag 0
  have h11 := hdiag 1
  have h22 := hdiag 2
  have h33 := hdiag 3
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.submatrix_apply, Fin.succAbove_zero,
    Matrix.det_fin_three, Fin.isValue]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  rw [h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
  ring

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
  constructor
  · set n : Fin 3 → ℝ := crossProduct ξ₁ ξ₂
    have hdet : Matrix.det (Matrix.of ![z, ξ₂, ξ₁]) = -dot3 z n := by
      rw [Matrix.det_fin_three]
      simp [n, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]
      ring
    have horth : dot3 ξ₁ n = 0 := by
      simp [n, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]
      ring
    set a : ℝ := dot3 z ξ₁
    set b : ℝ := dot3 z n
    set c : ℝ := dot3 z (crossProduct ξ₁ n)
    have hparseval :
        normSq3 z * normSq3 ξ₁ * normSq3 n =
          a ^ 2 * normSq3 n + b ^ 2 * normSq3 ξ₁ + c ^ 2 +
            dot3 ξ₁ n * (normSq3 z * dot3 ξ₁ n - 2 * a * b) := by
      simp [a, b, c, normSq3, dot3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]
      ring
    rw [horth, zero_mul, add_zero] at hparseval
    rw [hdet]
    by_cases hξ₁ : ξ₁ = 0
    · have ha : a = 0 := by simp [a, dot3, hξ₁]
      have hξ₁n : normSq3 ξ₁ = 0 := by simp [normSq3, hξ₁]
      simp [ha, hξ₁n]
    · by_cases hn : n = 0
      · have hb : b = 0 := by simp [b, dot3, hn]
        have hnn : normSq3 n = 0 := by simp [normSq3, hn]
        simp [hb, hnn]
      · have hP : 0 < normSq3 ξ₁ * normSq3 n :=
          mul_pos (normSq3_pos_of_ne_zero hξ₁) (normSq3_pos_of_ne_zero hn)
        have hsum_le : a ^ 2 * normSq3 n + b ^ 2 * normSq3 ξ₁ ≤ normSq3 z * normSq3 ξ₁ * normSq3 n := by
          nlinarith [sq_nonneg c]
        have hsum_nn : 0 ≤ a ^ 2 * normSq3 n + b ^ 2 * normSq3 ξ₁ :=
          add_nonneg (mul_nonneg (sq_nonneg _) (normSq3_nonneg _))
            (mul_nonneg (sq_nonneg _) (normSq3_nonneg _))
        have hamgm :
            4 * (a * -b) ^ 2 * (normSq3 ξ₁ * normSq3 n) ≤
              (a ^ 2 * normSq3 n + b ^ 2 * normSq3 ξ₁) ^ 2 := by
          nlinarith [sq_nonneg (a ^ 2 * normSq3 n - b ^ 2 * normSq3 ξ₁)]
        have hsq_le :
            (a ^ 2 * normSq3 n + b ^ 2 * normSq3 ξ₁) ^ 2 ≤
              (normSq3 z * normSq3 ξ₁ * normSq3 n) ^ 2 := by
          nlinarith [normSq3_nonneg z]
        have hmul :
            4 * (a * -b) ^ 2 * (normSq3 ξ₁ * normSq3 n) ≤
              ((normSq3 z) ^ 2 * normSq3 ξ₁ * normSq3 n) * (normSq3 ξ₁ * normSq3 n) := by
          calc 4 * (a * -b) ^ 2 * (normSq3 ξ₁ * normSq3 n)
              ≤ (normSq3 z * normSq3 ξ₁ * normSq3 n) ^ 2 := le_trans hamgm hsq_le
            _ = ((normSq3 z) ^ 2 * normSq3 ξ₁ * normSq3 n) * (normSq3 ξ₁ * normSq3 n) := by ring
        exact le_of_mul_le_mul_right hmul hP
  · constructor
    · rw [Matrix.det_fin_three]
      simp [dot3, normSq3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]
      norm_num
    · simp [normSq3, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three]

/-- 6. Universal 3D Okubo–Weiss matrix trace decomposition directly on Mathlib4
`Matrix.trace` (Theorem 11.2(1), Eq. 11.2). -/
theorem okubo_weiss_matrix_trace (S : Matrix (Fin 3) (Fin 3) ℝ) (hSym : S.transpose = S)
    (ω : Fin 3 → ℝ) :
    (S * vorticitySkew ω).trace = 0 ∧
    ((S + vorticitySkew ω) * (S + vorticitySkew ω)).trace =
      frobNormSq3 S - (1 / 2 : ℝ) * normSq3 ω := by
  have h10 : S 1 0 = S 0 1 := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hSym
  have h20 : S 2 0 = S 0 2 := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hSym
  have h21 : S 2 1 = S 1 2 := by
    simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hSym
  constructor
  · simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, vorticitySkew, Fin.sum_univ_three,
      h10, h20, h21]
    ring
  · simp [frobNormSq3, normSq3, Matrix.trace, Matrix.diag, Matrix.mul_apply, vorticitySkew,
      Fin.sum_univ_three, h10, h20, h21]
    ring

end MorpheusNS17
