module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

/-!
# Morpheus Horizon Synthesis Piece I: Safe-Perigee `K9`/`K8` Calculus & 3D `SO(3)` / Noether Plane-Lock
-/

namespace MorpheusHS1.SafePerigeeK9AndSO3

open scoped Matrix

/-- Safe-perigee annual eccentricity objective `g_K9(e) = (3 e + e^3) (1 - e) / (1 + e)^3`. -/
noncomputable def gK9 (e : ℝ) : ℝ :=
  (3 * e + e ^ 3) * (1 - e) / (1 + e) ^ 3

/-- Quartic derivative numerator `P_K9(e) = 3 - 12 e + 6 e^2 - 4 e^3 - e^4`. -/
noncomputable def pK9 (e : ℝ) : ℝ :=
  3 - 12 * e + 6 * e ^ 2 - 4 * e ^ 3 - e ^ 4

/-- Exact derivative of `g_K9` and strict decrease of `p_K9` on `[0, ∞)`. -/
theorem k9_objective_deriv_and_strict_anti_quartic :
    (∀ e : ℝ, -1 < e → HasDerivAt gK9 (pK9 e / (1 + e) ^ 4) e) ∧
    (∀ e : ℝ, HasDerivAt pK9 (-12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3) e) ∧
    (∀ e : ℝ, 0 ≤ e → -12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3 < 0) ∧
    StrictAntiOn pK9 (Set.Ici 0) := by
  have hdg : ∀ e : ℝ, -1 < e → HasDerivAt gK9 (pK9 e / (1 + e) ^ 4) e := by
    intro e he
    have h1pe : 1 + e ≠ 0 := by linarith
    have ha : HasDerivAt (fun x : ℝ => 3 * x + x ^ 3) (3 + 3 * e ^ 2) e := by
      have h1 : HasDerivAt (fun x : ℝ => 3 * x) (3 * 1) e := (hasDerivAt_id e).const_mul 3
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * e ^ 2) e := by
        simpa using hasDerivAt_pow 3 e
      convert h1.fun_add h2 using 1
      ring
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) e := by
      simpa using (hasDerivAt_const e (1 : ℝ)).fun_sub (hasDerivAt_id e)
    have hnum := ha.fun_mul hb
    have hc : HasDerivAt (fun x : ℝ => 1 + x) 1 e := by
      simpa using (hasDerivAt_const e (1 : ℝ)).fun_add (hasDerivAt_id e)
    have hden : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + e) ^ 2 * 1) e := hc.fun_pow 3
    have hq := hnum.fun_div hden (pow_ne_zero 3 h1pe)
    unfold gK9 pK9
    convert hq using 1
    field_simp [h1pe]
    ring
  have hdp : ∀ e : ℝ, HasDerivAt pK9 (-12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3) e := by
    intro e
    have h1 : HasDerivAt (fun _ : ℝ => (3 : ℝ)) 0 e := hasDerivAt_const e 3
    have h2 : HasDerivAt (fun x : ℝ => 12 * x) (12 * 1) e := (hasDerivAt_id e).const_mul 12
    have h3 : HasDerivAt (fun x : ℝ => 6 * x ^ 2) (6 * (2 * e)) e := by
      simpa using (hasDerivAt_pow 2 e).const_mul (6 : ℝ)
    have h4 : HasDerivAt (fun x : ℝ => 4 * x ^ 3) (4 * (3 * e ^ 2)) e := by
      simpa using (hasDerivAt_pow 3 e).const_mul (4 : ℝ)
    have h5 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * e ^ 3) e := by
      simpa using hasDerivAt_pow 4 e
    have hall := (((h1.fun_sub h2).fun_add h3).fun_sub h4).fun_sub h5
    unfold pK9
    convert hall using 1
    ring
  have hneg : ∀ e : ℝ, 0 ≤ e → -12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3 < 0 := by
    intro e he
    have hfac : -12 + 12 * e - 12 * e ^ 2 - 4 * e ^ 3 =
        -3 * (2 * e - 1) ^ 2 - 9 - 4 * e ^ 3 := by ring
    rw [hfac]
    have hsq : 0 ≤ (2 * e - 1) ^ 2 := sq_nonneg _
    have he3 : 0 ≤ e ^ 3 := pow_nonneg he 3
    linarith
  have hanti : StrictAntiOn pK9 (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    · intro x _
      exact (hdp x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hdp x).deriv]
      exact hneg x hx.le
  exact ⟨hdg, hdp, hneg, hanti⟩

/-- Literal existence, global uniqueness on `(0, 1)`, 16-digit bracket, and strict global
    maximality of `K9` `e_opt* ∈ [0.28170155790877390, 0.28170155790877416]` for `g_K9` on `(0, 1)`. -/
theorem k9_unique_global_maximizer_and_bracket :
    ∃! e_opt : ℝ,
      e_opt ∈ Set.Ioo (0 : ℝ) 1 ∧
      pK9 e_opt = 0 ∧
      (28170155790877390 / 10 ^ 17 : ℝ) ≤ e_opt ∧
      e_opt ≤ (28170155790877416 / 10 ^ 17 : ℝ) ∧
      (∀ e ∈ Set.Ioo (0 : ℝ) 1, e ≠ e_opt → gK9 e < gK9 e_opt) := by
  set lo : ℝ := 28170155790877390 / 10 ^ 17
  set hi : ℝ := 28170155790877416 / 10 ^ 17
  have hlo_hi : lo ≤ hi := by dsimp only [lo, hi]; norm_num
  have hlo_pos : 0 < lo := by dsimp only [lo]; norm_num
  have hhi_lt1 : hi < 1 := by dsimp only [hi]; norm_num
  have hplo : 0 < pK9 lo := by dsimp only [pK9, lo]; norm_num
  have hphi : pK9 hi < 0 := by dsimp only [pK9, hi]; norm_num
  have hkit := k9_objective_deriv_and_strict_anti_quartic
  have hcont_p : ContinuousOn pK9 (Set.Icc lo hi) := by
    intro x _
    exact (hkit.2.1 x).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (pK9 hi) (pK9 lo) := ⟨hphi.le, hplo.le⟩
  obtain ⟨e_opt, he_mem, he_zero⟩ := intermediate_value_Icc' hlo_hi hcont_p hzero_mem
  have he_ioo : e_opt ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hlo_pos he_mem.1, lt_of_le_of_lt he_mem.2 hhi_lt1⟩
  have hmono_left : StrictMonoOn gK9 (Set.Ioc 0 e_opt) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 e_opt)
    · intro x hx
      exact (hkit.1 x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hkit.1 x (by linarith [hx.1])).deriv]
      have hp_pos : 0 < pK9 x := by
        rw [← he_zero]
        exact hkit.2.2.2 hx.1.le he_ioo.1.le hx.2
      exact div_pos hp_pos (pow_pos (by linarith [hx.1]) 4)
  have hanti_right : StrictAntiOn gK9 (Set.Ico e_opt 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico e_opt 1)
    · intro x hx
      exact (hkit.1 x (by linarith [hx.1, he_ioo.1])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hkit.1 x (by linarith [hx.1, he_ioo.1])).deriv]
      have hp_neg : pK9 x < 0 := by
        rw [← he_zero]
        exact hkit.2.2.2 he_ioo.1.le (le_of_lt (lt_trans he_ioo.1 hx.1)) hx.1
      exact div_neg_of_neg_of_pos hp_neg (pow_pos (by linarith [hx.1, he_ioo.1]) 4)
  have hstrict_max : ∀ e ∈ Set.Ioo (0 : ℝ) 1, e ≠ e_opt → gK9 e < gK9 e_opt := by
    intro e he hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_left ⟨he.1, hlt.le⟩ ⟨he_ioo.1, le_rfl⟩ hlt
    · exact hanti_right ⟨le_rfl, he_ioo.2⟩ ⟨hgt.le, he.2⟩ hgt
  refine ⟨e_opt, ⟨he_ioo, he_zero, he_mem.1, he_mem.2, hstrict_max⟩, ?_⟩
  intro y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hkit.2.2.2 hy.1.1.le he_ioo.1.le hlt
    linarith [hy.2.1, he_zero]
  · have := hkit.2.2.2 he_ioo.1.le hy.1.1.le hgt
    linarith [hy.2.1, he_zero]

/-- Literal existence, uniqueness, and 16-digit bracket for `K8` retention scale
    `e_50* ∈ [0.11501333195111552, 0.11501333195111600]` solving `((1 - e)/(1 + e))^3 = 1/2`,
    plus exact `F35` loss witness `(389/411)^3 ∈ (0.8478, 0.8479)` and `NEG-W1`/`NEG-W6` bounds. -/
theorem k8_retention_scale_unique_root_and_f35_bounds :
    (∃! e50 : ℝ,
      e50 ∈ Set.Ioo (0 : ℝ) 1 ∧
      ((1 - e50) / (1 + e50)) ^ 3 = 1 / 2 ∧
      (11501333195111552 / 10 ^ 17 : ℝ) ≤ e50 ∧
      e50 ≤ (11501333195111600 / 10 ^ 17 : ℝ)) ∧
    ((8478 / 10000 : ℝ) < ((1 - 11 / 400 : ℝ) / (1 + 11 / 400 : ℝ)) ^ 3 ∧
      ((1 - 11 / 400 : ℝ) / (1 + 11 / 400 : ℝ)) ^ 3 < (8479 / 10000 : ℝ)) ∧
    ((7000 : ℝ) * (9 / 10) < 6378.137 ∧ (7000 : ℝ) * (3 / 4) < 6378.137) ∧
    (((7000000 / 2500 : ℝ) ^ 2) = 7840000) := by
  refine ⟨?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  set f : ℝ → ℝ := fun e => (1 + e) ^ 3 - 2 * (1 - e) ^ 3
  set lo : ℝ := 11501333195111552 / 10 ^ 17
  set hi : ℝ := 11501333195111600 / 10 ^ 17
  have hdf : ∀ e : ℝ, HasDerivAt f (3 * (1 + e) ^ 2 + 6 * (1 - e) ^ 2) e := by
    intro e
    have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 e := by
      simpa using (hasDerivAt_const e (1 : ℝ)).fun_add (hasDerivAt_id e)
    have h1 : HasDerivAt (fun x : ℝ => (1 + x) ^ 3) (3 * (1 + e) ^ 2 * 1) e := ha.fun_pow 3
    have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) e := by
      simpa using (hasDerivAt_const e (1 : ℝ)).fun_sub (hasDerivAt_id e)
    have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x) ^ 3) (2 * (3 * (1 - e) ^ 2 * (-1))) e :=
      (hb.fun_pow 3).const_mul 2
    convert h1.fun_sub h2 using 1
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · intro x _; exact (hdf x).continuousAt.continuousWithinAt
    · intro x hx
      rw [(hdf x).deriv]
      rw [interior_Ici] at hx
      nlinarith [sq_nonneg (1 - x)]
  have hlo_hi : lo ≤ hi := by dsimp only [lo, hi]; norm_num
  have hflo : f lo < 0 := by dsimp only [f, lo]; norm_num
  have hfhi : 0 < f hi := by dsimp only [f, hi]; norm_num
  have hcont : ContinuousOn f (Set.Icc lo hi) := by
    intro x _; exact (hdf x).continuousAt.continuousWithinAt
  obtain ⟨e50, he_mem, he_zero⟩ := intermediate_value_Icc hlo_hi hcont ⟨hflo.le, hfhi.le⟩
  have he_ioo : e50 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [lo] at he_mem; linarith [he_mem.1],
    by dsimp only [hi] at he_mem; linarith [he_mem.2]⟩
  have heq_rat : ∀ e : ℝ, -1 < e → (((1 - e) / (1 + e)) ^ 3 = 1 / 2 ↔ f e = 0) := by
    intro e he
    have h1pe : 1 + e ≠ 0 := by linarith
    dsimp only [f]
    rw [div_pow, div_eq_iff (pow_ne_zero 3 h1pe)]
    constructor <;> intro h <;> linarith
  refine ⟨e50, ⟨he_ioo, (heq_rat e50 (by linarith [he_ioo.1])).mpr he_zero, he_mem.1, he_mem.2⟩, ?_⟩
  intro y hy
  have hy_zero : f y = 0 := (heq_rat y (by linarith [hy.1.1])).mp hy.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hy.1.1.le he_ioo.1.le hlt
    linarith
  · have := hmono he_ioo.1.le hy.1.1.le hgt
    linarith

/-- Explicit 3D holonomy rotation `R_tot = R_x(+90°) R_z(-90°)` over `ℝ`. -/
def rTotMat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 0, 1,  0;
      0, 0, -1;
     -1, 0,  0 ]

/-- Section 5 `SO(3)` Rodrigues axis (`NEG-W18` / `NEG-W32`), exact `R_x(+90°) R_z(-90°)`
    factorization, exact 3-cycle `(1,0,0) ↦ (0,0,-1) ↦ (0,1,0) ↦ (1,0,0)`, universal right-handed
    `+2π/3` Rodrigues rotation formula about `(+1, +1, -1) / √3`, exact central-force Noether
    torque cancellation, and 3-mass out-of-plane zero-momentum plane-lock over `ℝ³`. -/
theorem so3_rodrigues_axis_and_noether_plane_lock :
    (!![(1 : ℝ), 0, 0; 0, 0, -1; 0, 1, 0] * !![0, 1, 0; -1, 0, 0; 0, 0, 1] = rTotMat) ∧
    (rTotMat ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
    (Matrix.trace rTotMat = 0) ∧
    (rTotMat ^ 3 = 1) ∧
    (rTotMat.mulVec ![1, 0, 0] = ![0, 0, -1] ∧
     rTotMat.mulVec ![0, 0, -1] = ![0, 1, 0] ∧
     rTotMat.mulVec ![0, 1, 0] = ![1, 0, 0]) ∧
    (rTotMat.mulVec ![1, 1, -1] = ![1, 1, -1]) ∧
    (rTotMat.mulVec ![-1, 1, -1] ≠ ![-1, 1, -1]) ∧
    (rTotMat.mulVec ![1, 1, 1] ≠ ![1, 1, 1]) ∧
    (∀ v : Fin 3 → ℝ,
      rTotMat.mulVec v =
        (-(1 / 2 : ℝ)) • v + (1 / 2 : ℝ) • crossProduct ![1, 1, -1] v +
          (1 / 2 : ℝ) • (dotProduct ![1, 1, -1] v) • ![1, 1, -1]) ∧
    (∀ (R ρ : Fin 3 → ℝ) (lam : ℝ),
      crossProduct ρ (lam • (R + ρ)) + crossProduct R (lam • (R + ρ)) = 0) ∧
    (∀ (x y z : Fin 3 → ℝ),
      z 0 + z 1 + z 2 = 0 →
      x 0 * z 0 + x 1 * z 1 + x 2 * z 2 = 0 →
      y 0 * z 0 + y 1 * z 1 + y 2 * z 2 = 0 →
      (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2) ≠ 0 →
      z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rTotMat, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rTotMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [rTotMat, Matrix.det_fin_three]
  · simp [rTotMat, Matrix.trace, Fin.sum_univ_three]
  · rw [pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rTotMat, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [rTotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [rTotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [rTotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [rTotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro h
    have h0 := congrFun h 0
    simp [rTotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
    norm_num at h0
  · intro h
    have h1 := congrFun h 1
    simp [rTotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1
    norm_num at h1
  · intro v
    ext i
    fin_cases i <;>
      simp [rTotMat, Matrix.mulVec, dotProduct, crossProduct, Fin.sum_univ_three,
        Pi.add_apply, smul_eq_mul, Matrix.vecHead, Matrix.vecTail] <;> ring
  · intro R ρ lam
    ext i
    fin_cases i <;> simp [crossProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  · intro x y z hcom hmx hmy hdet
    set D : ℝ := (x 0 - x 2) * (y 1 - y 2) - (x 1 - x 2) * (y 0 - y 2)
    have hz0 : D * z 0 = 0 := by
      calc
        D * z 0 = (y 1 - y 2) * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2 - x 2 * (z 0 + z 1 + z 2))
            - (x 1 - x 2) * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2 - y 2 * (z 0 + z 1 + z 2)) := by
              dsimp only [D]; ring
        _ = 0 := by rw [hcom, hmx, hmy]; ring
    have hz1 : D * z 1 = 0 := by
      calc
        D * z 1 = (x 0 - x 2) * (y 0 * z 0 + y 1 * z 1 + y 2 * z 2 - y 2 * (z 0 + z 1 + z 2))
            - (y 0 - y 2) * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2 - x 2 * (z 0 + z 1 + z 2)) := by
              dsimp only [D]; ring
        _ = 0 := by rw [hcom, hmx, hmy]; ring
    have h0 : z 0 = 0 := (mul_eq_zero.mp hz0).resolve_left hdet
    have h1 : z 1 = 0 := (mul_eq_zero.mp hz1).resolve_left hdet
    have h2 : z 2 = 0 := by linarith
    exact ⟨h0, h1, h2⟩

private lemma crossProduct_zero_apply (a b : Fin 3 → ℝ) :
    crossProduct a b 0 = a 1 * b 2 - a 2 * b 1 := by
  simp [crossProduct]

private lemma crossProduct_one_apply (a b : Fin 3 → ℝ) :
    crossProduct a b 1 = a 2 * b 0 - a 0 * b 2 := by
  simp [crossProduct]

private lemma crossProduct_two_apply (a b : Fin 3 → ℝ) :
    crossProduct a b 2 = a 0 * b 1 - a 1 * b 0 := by
  simp [crossProduct]

private lemma konig_angmom_decomp (m : ℝ) (r v : Fin 3 → Fin 3 → ℝ) :
    let M := 3 * m
    let R : Fin 3 → ℝ := (1 / 3 : ℝ) • (r 0 + r 1 + r 2)
    let V : Fin 3 → ℝ := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
    ∑ a : Fin 3, m • crossProduct (r a) (v a) =
      M • crossProduct R V + ∑ a : Fin 3, m • crossProduct (r a - R) (v a - V) := by
  intro M R V
  ext i
  fin_cases i
  · simp [M, R, V, Fin.sum_univ_three, crossProduct_zero_apply]; ring
  · simp [M, R, V, Fin.sum_univ_three, crossProduct_one_apply]; ring
  · simp [M, R, V, Fin.sum_univ_three, crossProduct_two_apply]; ring

private lemma noether_J_deriv_zero
    (m : ℝ) (r v acc : Fin 3 → ℝ → Fin 3 → ℝ)
    (lam : Fin 3 → ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ → ℝ)
    (hcsym : ∀ a b t, c a b t = c b a t)
    (hr : ∀ a t i, HasDerivAt (fun u => r a u i) (v a t i) t)
    (hv : ∀ a t i, HasDerivAt (fun u => v a u i) (acc a t i) t)
    (heom : ∀ a t, m • acc a t = lam a t • r a t + ∑ b : Fin 3, c a b t • (r a t - r b t))
    (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => (∑ a : Fin 3, m • crossProduct (r a u) (v a u)) i) 0 t := by
  have heom_i : ∀ a k, m * acc a t k =
      lam a t * r a t k +
      (c a 0 t * (r a t k - r 0 t k) + c a 1 t * (r a t k - r 1 t k) +
        c a 2 t * (r a t k - r 2 t k)) := by
    intro a k
    have h := congrFun (heom a t) k
    simpa [Fin.sum_univ_three] using h
  have hterm : ∀ a : Fin 3,
      HasDerivAt (fun u => (m • crossProduct (r a u) (v a u)) i)
        ((m • crossProduct (r a t) (acc a t)) i) t := by
    intro a
    match i with
    | 0 =>
      have hsub := (((hr a t 1).fun_mul (hv a t 2)).fun_sub ((hr a t 2).fun_mul (hv a t 1))).const_mul m
      have hfun : (fun u => (m • crossProduct (r a u) (v a u)) 0) =
          (fun u => m * (r a u 1 * v a u 2 - r a u 2 * v a u 1)) := by
        funext u; simp only [Pi.smul_apply, smul_eq_mul, crossProduct_zero_apply]
      have hval : m * (v a t 1 * v a t 2 + r a t 1 * acc a t 2 - (v a t 2 * v a t 1 + r a t 2 * acc a t 1)) =
          (m • crossProduct (r a t) (acc a t)) 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, crossProduct_zero_apply]; ring
      rw [hfun]; exact hval ▸ hsub
    | 1 =>
      have hsub := (((hr a t 2).fun_mul (hv a t 0)).fun_sub ((hr a t 0).fun_mul (hv a t 2))).const_mul m
      have hfun : (fun u => (m • crossProduct (r a u) (v a u)) 1) =
          (fun u => m * (r a u 2 * v a u 0 - r a u 0 * v a u 2)) := by
        funext u; simp only [Pi.smul_apply, smul_eq_mul, crossProduct_one_apply]
      have hval : m * (v a t 2 * v a t 0 + r a t 2 * acc a t 0 - (v a t 0 * v a t 2 + r a t 0 * acc a t 2)) =
          (m • crossProduct (r a t) (acc a t)) 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, crossProduct_one_apply]; ring
      rw [hfun]; exact hval ▸ hsub
    | 2 =>
      have hsub := (((hr a t 0).fun_mul (hv a t 1)).fun_sub ((hr a t 1).fun_mul (hv a t 0))).const_mul m
      have hfun : (fun u => (m • crossProduct (r a u) (v a u)) 2) =
          (fun u => m * (r a u 0 * v a u 1 - r a u 1 * v a u 0)) := by
        funext u; simp only [Pi.smul_apply, smul_eq_mul, crossProduct_two_apply]
      have hval : m * (v a t 0 * v a t 1 + r a t 0 * acc a t 1 - (v a t 1 * v a t 0 + r a t 1 * acc a t 0)) =
          (m • crossProduct (r a t) (acc a t)) 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, crossProduct_two_apply]; ring
      rw [hfun]; exact hval ▸ hsub
  have hsum_d : HasDerivAt (fun u => (∑ a : Fin 3, m • crossProduct (r a u) (v a u)) i)
      ((m • crossProduct (r 0 t) (acc 0 t)) i + (m • crossProduct (r 1 t) (acc 1 t)) i +
        (m • crossProduct (r 2 t) (acc 2 t)) i) t := by
    have hfun : (fun u => (∑ a : Fin 3, m • crossProduct (r a u) (v a u)) i) =
        (fun u => (m • crossProduct (r 0 u) (v 0 u)) i + (m • crossProduct (r 1 u) (v 1 u)) i +
          (m • crossProduct (r 2 u) (v 2 u)) i) := by
      funext u; simp [Fin.sum_univ_three]
    rw [hfun]
    exact ((hterm 0).fun_add (hterm 1)).fun_add (hterm 2)
  have hzero : (m • crossProduct (r 0 t) (acc 0 t)) i +
      (m • crossProduct (r 1 t) (acc 1 t)) i +
      (m • crossProduct (r 2 t) (acc 2 t)) i = 0 := by
    have hc10 := (hcsym 0 1 t).symm
    have hc20 := (hcsym 0 2 t).symm
    have hc21 := (hcsym 1 2 t).symm
    match i with
    | 0 =>
      have h01 := heom_i 0 1; have h02 := heom_i 0 2
      have h11 := heom_i 1 1; have h12 := heom_i 1 2
      have h21 := heom_i 2 1; have h22 := heom_i 2 2
      rw [hc10] at h11 h12; rw [hc20, hc21] at h21 h22
      simp only [Pi.smul_apply, smul_eq_mul, crossProduct_zero_apply]
      linear_combination
        r 0 t 1 * h02 - r 0 t 2 * h01 +
        r 1 t 1 * h12 - r 1 t 2 * h11 +
        r 2 t 1 * h22 - r 2 t 2 * h21
    | 1 =>
      have h00 := heom_i 0 0; have h02 := heom_i 0 2
      have h10 := heom_i 1 0; have h12 := heom_i 1 2
      have h20 := heom_i 2 0; have h22 := heom_i 2 2
      rw [hc10] at h10 h12; rw [hc20, hc21] at h20 h22
      simp only [Pi.smul_apply, smul_eq_mul, crossProduct_one_apply]
      linear_combination
        r 0 t 2 * h00 - r 0 t 0 * h02 +
        r 1 t 2 * h10 - r 1 t 0 * h12 +
        r 2 t 2 * h20 - r 2 t 0 * h22
    | 2 =>
      have h00 := heom_i 0 0; have h01 := heom_i 0 1
      have h10 := heom_i 1 0; have h11 := heom_i 1 1
      have h20 := heom_i 2 0; have h21 := heom_i 2 1
      rw [hc10] at h10 h11; rw [hc20, hc21] at h20 h21
      simp only [Pi.smul_apply, smul_eq_mul, crossProduct_two_apply]
      linear_combination
        r 0 t 0 * h01 - r 0 t 1 * h00 +
        r 1 t 0 * h11 - r 1 t 1 * h10 +
        r 2 t 0 * h21 - r 2 t 1 * h20
  exact hzero ▸ hsum_d

private lemma gronwall_out_of_plane_lock
    (m B : ℝ) (r v acc : Fin 3 → ℝ → Fin 3 → ℝ)
    (lam : Fin 3 → ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ → ℝ)
    (hm : 0 < m) (hB0 : 0 ≤ B)
    (hlamB : ∀ a t, |lam a t| ≤ B) (hcB : ∀ a b t, |c a b t| ≤ B)
    (hr : ∀ a t i, HasDerivAt (fun u => r a u i) (v a t i) t)
    (hv : ∀ a t i, HasDerivAt (fun u => v a u i) (acc a t i) t)
    (heom : ∀ a t, m • acc a t = lam a t • r a t + ∑ b : Fin 3, c a b t • (r a t - r b t))
    (hrz0 : r 0 0 2 = 0 ∧ r 1 0 2 = 0 ∧ r 2 0 2 = 0)
    (hvz0 : v 0 0 2 = 0 ∧ v 1 0 2 = 0 ∧ v 2 0 2 = 0) :
    ∀ t : ℝ, ∀ a : Fin 3, r a t 2 = 0 ∧ v a t 2 = 0 ∧ acc a t 2 = 0 := by
  let Ez : ℝ → ℝ := fun t =>
    ((r 0 t 2) ^ 2 + (v 0 t 2) ^ 2) + ((r 1 t 2) ^ 2 + (v 1 t 2) ^ 2) +
    ((r 2 t 2) ^ 2 + (v 2 t 2) ^ 2)
  let Ez' : ℝ → ℝ := fun t =>
    (2 * r 0 t 2 * v 0 t 2 + 2 * v 0 t 2 * acc 0 t 2) +
    (2 * r 1 t 2 * v 1 t 2 + 2 * v 1 t 2 * acc 1 t 2) +
    (2 * r 2 t 2 * v 2 t 2 + 2 * v 2 t 2 * acc 2 t 2)
  let K : ℝ := 1 + 7 * B / m
  have hEz_nn : ∀ t, 0 ≤ Ez t := fun t => by dsimp only [Ez]; positivity
  have hEz0 : Ez 0 = 0 := by
    dsimp only [Ez]
    rw [hrz0.1, hrz0.2.1, hrz0.2.2, hvz0.1, hvz0.2.1, hvz0.2.2]; ring
  have hdEz : ∀ t, HasDerivAt Ez (Ez' t) t := by
    intro t
    have ha_d : ∀ a : Fin 3, HasDerivAt (fun u => (r a u 2) ^ 2 + (v a u 2) ^ 2)
        (2 * r a t 2 * v a t 2 + 2 * v a t 2 * acc a t 2) t := by
      intro a
      have h1 : HasDerivAt (fun u => (r a u 2) ^ 2) (2 * (r a t 2) ^ 1 * v a t 2) t :=
        (hr a t 2).fun_pow 2
      have h2 : HasDerivAt (fun u => (v a u 2) ^ 2) (2 * (v a t 2) ^ 1 * acc a t 2) t :=
        (hv a t 2).fun_pow 2
      convert h1.fun_add h2 using 1
      ring
    exact ((ha_d 0).fun_add (ha_d 1)).fun_add (ha_d 2)
  have htwo_bnd : ∀ (w1 w2 coeff : ℝ), |coeff| ≤ B →
      -(B * (w1 ^ 2 + w2 ^ 2)) ≤ 2 * coeff * w1 * w2 ∧
      2 * coeff * w1 * w2 ≤ B * (w1 ^ 2 + w2 ^ 2) := by
    intro w1 w2 coeff hcb
    rw [← abs_le]
    calc
      |2 * coeff * w1 * w2| = |coeff| * |2 * w1 * w2| := by
        rw [show 2 * coeff * w1 * w2 = coeff * (2 * w1 * w2) by ring, abs_mul]
      _ ≤ B * (w1 ^ 2 + w2 ^ 2) := by
        have h2 : |2 * w1 * w2| ≤ w1 ^ 2 + w2 ^ 2 := by
          rw [abs_le]
          exact ⟨by linarith [sq_nonneg (w1 + w2)], by linarith [sq_nonneg (w1 - w2)]⟩
        exact mul_le_mul hcb h2 (abs_nonneg _) hB0
  have hEz_bnds : ∀ t, -(K * Ez t) ≤ Ez' t ∧ Ez' t ≤ K * Ez t := by
    intro t
    have hterm_b : ∀ a : Fin 3,
        -(B * (7 * (v a t 2) ^ 2 + 4 * (r a t 2) ^ 2 +
          ((r 0 t 2) ^ 2 + (r 1 t 2) ^ 2 + (r 2 t 2) ^ 2))) ≤
          m * (2 * v a t 2 * acc a t 2) ∧
        m * (2 * v a t 2 * acc a t 2) ≤
          B * (7 * (v a t 2) ^ 2 + 4 * (r a t 2) ^ 2 +
            ((r 0 t 2) ^ 2 + (r 1 t 2) ^ 2 + (r 2 t 2) ^ 2)) := by
      intro a
      have heom2 : m * acc a t 2 =
          lam a t * r a t 2 +
          (c a 0 t * (r a t 2 - r 0 t 2) + c a 1 t * (r a t 2 - r 1 t 2) +
            c a 2 t * (r a t 2 - r 2 t 2)) := by
        have h := congrFun (heom a t) 2
        simpa [Fin.sum_univ_three] using h
      have hrew : m * (2 * v a t 2 * acc a t 2) =
          2 * lam a t * v a t 2 * r a t 2 +
          (2 * c a 0 t * v a t 2 * r a t 2 - 2 * c a 0 t * v a t 2 * r 0 t 2) +
          (2 * c a 1 t * v a t 2 * r a t 2 - 2 * c a 1 t * v a t 2 * r 1 t 2) +
          (2 * c a 2 t * v a t 2 * r a t 2 - 2 * c a 2 t * v a t 2 * r 2 t 2) := by
        linear_combination 2 * v a t 2 * heom2
      rw [hrew]
      have hL := htwo_bnd (v a t 2) (r a t 2) (lam a t) (hlamB a t)
      have h0a := htwo_bnd (v a t 2) (r a t 2) (c a 0 t) (hcB a 0 t)
      have h0b := htwo_bnd (v a t 2) (r 0 t 2) (c a 0 t) (hcB a 0 t)
      have h1a := htwo_bnd (v a t 2) (r a t 2) (c a 1 t) (hcB a 1 t)
      have h1b := htwo_bnd (v a t 2) (r 1 t 2) (c a 1 t) (hcB a 1 t)
      have h2a := htwo_bnd (v a t 2) (r a t 2) (c a 2 t) (hcB a 2 t)
      have h2b := htwo_bnd (v a t 2) (r 2 t 2) (c a 2 t) (hcB a 2 t)
      constructor <;> linarith
    have ht0 := hterm_b 0; have ht1 := hterm_b 1; have ht2 := hterm_b 2
    have hm_rv : ∀ a : Fin 3,
        m * (-((r a t 2) ^ 2 + (v a t 2) ^ 2)) ≤ m * (2 * r a t 2 * v a t 2) ∧
        m * (2 * r a t 2 * v a t 2) ≤ m * ((r a t 2) ^ 2 + (v a t 2) ^ 2) := fun a =>
      ⟨mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (r a t 2 + v a t 2)]) hm.le,
       mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (r a t 2 - v a t 2)]) hm.le⟩
    have hm_rv0 := hm_rv 0; have hm_rv1 := hm_rv 1; have hm_rv2 := hm_rv 2
    have hm_lo : -(m * (K * Ez t)) ≤ m * Ez' t := by
      have hmK : m * (K * Ez t) = (m + 7 * B) * Ez t := by
        dsimp only [K]; field_simp [hm.ne']
      rw [hmK]
      dsimp only [Ez, Ez']
      linarith [ht0.1, ht1.1, ht2.1, hm_rv0.1, hm_rv1.1, hm_rv2.1]
    have hm_hi : m * Ez' t ≤ m * (K * Ez t) := by
      have hmK : m * (K * Ez t) = (m + 7 * B) * Ez t := by
        dsimp only [K]; field_simp [hm.ne']
      rw [hmK]
      dsimp only [Ez, Ez']
      linarith [ht0.2, ht1.2, ht2.2, hm_rv0.2, hm_rv1.2, hm_rv2.2]
    exact ⟨le_of_mul_le_mul_left (by linarith : m * (-(K * Ez t)) ≤ m * Ez' t) hm,
      le_of_mul_le_mul_left hm_hi hm⟩
  have hEz_zero : ∀ t : ℝ, Ez t = 0 := by
    intro t
    by_cases ht : 0 ≤ t
    · let F : ℝ → ℝ := fun u => Real.exp (-K * u) * Ez u
      have hdF : ∀ u, HasDerivAt F (Real.exp (-K * u) * (Ez' u - K * Ez u)) u := by
        intro u
        have hexp : HasDerivAt (fun x => Real.exp (-K * x)) (Real.exp (-K * u) * (-K)) u :=
          (by simpa using (hasDerivAt_id u).const_mul (-K) : HasDerivAt (fun x => -K * x) (-K) u).exp
        convert hexp.fun_mul (hdEz u) using 1
        ring
      have hanti : Antitone F := antitone_of_deriv_nonpos
        (fun u => (hdF u).differentiableAt)
        (fun u => by
          rw [(hdF u).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [(hEz_bnds u).2]))
      have hF_le : F t ≤ F 0 := hanti ht
      have hF0 : F 0 = 0 := by dsimp only [F]; rw [hEz0, mul_zero]
      have hF_nn : 0 ≤ F t := mul_nonneg (Real.exp_pos _).le (hEz_nn t)
      have hFt0 : Real.exp (-K * t) * Ez t = 0 := by dsimp only [F] at hF_le hF_nn; linarith
      exact (mul_eq_zero.mp hFt0).resolve_left (Real.exp_pos _).ne'
    · have hlt : t < 0 := lt_of_not_ge ht
      let G : ℝ → ℝ := fun u => Real.exp (K * u) * Ez u
      have hdG : ∀ u, HasDerivAt G (Real.exp (K * u) * (Ez' u + K * Ez u)) u := by
        intro u
        have hexp : HasDerivAt (fun x => Real.exp (K * x)) (Real.exp (K * u) * K) u :=
          (by simpa using (hasDerivAt_id u).const_mul K : HasDerivAt (fun x => K * x) K u).exp
        convert hexp.fun_mul (hdEz u) using 1
        ring
      have hmono : Monotone G := monotone_of_deriv_nonneg
        (fun u => (hdG u).differentiableAt)
        (fun u => by
          rw [(hdG u).deriv]
          exact mul_nonneg (Real.exp_pos _).le (by linarith [(hEz_bnds u).1]))
      have hG_le : G t ≤ G 0 := hmono hlt.le
      have hG0 : G 0 = 0 := by dsimp only [G]; rw [hEz0, mul_zero]
      have hG_nn : 0 ≤ G t := mul_nonneg (Real.exp_pos _).le (hEz_nn t)
      have hGt0 : Real.exp (K * t) * Ez t = 0 := by dsimp only [G] at hG_le hG_nn; linarith
      exact (mul_eq_zero.mp hGt0).resolve_left (Real.exp_pos _).ne'
  intro t a
  have h0 := hEz_zero t
  dsimp only [Ez] at h0
  have hsq_zero : ∀ x : ℝ, x ^ 2 ≤ 0 → x = 0 := fun x hx =>
    sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x))
  have hr0 : r 0 t 2 = 0 := hsq_zero _ (by
    linarith [sq_nonneg (v 0 t 2), sq_nonneg (r 1 t 2), sq_nonneg (v 1 t 2),
      sq_nonneg (r 2 t 2), sq_nonneg (v 2 t 2)])
  have hv0 : v 0 t 2 = 0 := hsq_zero _ (by
    linarith [sq_nonneg (r 0 t 2), sq_nonneg (r 1 t 2), sq_nonneg (v 1 t 2),
      sq_nonneg (r 2 t 2), sq_nonneg (v 2 t 2)])
  have hr1 : r 1 t 2 = 0 := hsq_zero _ (by
    linarith [sq_nonneg (r 0 t 2), sq_nonneg (v 0 t 2), sq_nonneg (v 1 t 2),
      sq_nonneg (r 2 t 2), sq_nonneg (v 2 t 2)])
  have hv1 : v 1 t 2 = 0 := hsq_zero _ (by
    linarith [sq_nonneg (r 0 t 2), sq_nonneg (v 0 t 2), sq_nonneg (r 1 t 2),
      sq_nonneg (r 2 t 2), sq_nonneg (v 2 t 2)])
  have hr2 : r 2 t 2 = 0 := hsq_zero _ (by
    linarith [sq_nonneg (r 0 t 2), sq_nonneg (v 0 t 2), sq_nonneg (r 1 t 2),
      sq_nonneg (v 1 t 2), sq_nonneg (v 2 t 2)])
  have hv2 : v 2 t 2 = 0 := hsq_zero _ (by
    linarith [sq_nonneg (r 0 t 2), sq_nonneg (v 0 t 2), sq_nonneg (r 1 t 2),
      sq_nonneg (v 1 t 2), sq_nonneg (r 2 t 2)])
  have hacc_z : acc a t 2 = 0 := by
    have h := congrFun (heom a t) 2
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    have hra : r a t 2 = 0 := by fin_cases a <;> assumption
    rw [hra, hr0, hr1, hr2] at h
    have hm0 : m * acc a t 2 = 0 := by linarith
    exact (mul_eq_zero.mp hm0).resolve_left hm.ne'
  fin_cases a
  · exact ⟨hr0, hv0, hacc_z⟩
  · exact ⟨hr1, hv1, hacc_z⟩
  · exact ⟨hr2, hv2, hacc_z⟩

/-- Dynamical Section 5 Noether Conservation & Plane-Lock Theorem:
    1. Exact König orbital + internal angular-momentum decomposition `J = L_orb + S_int`.
    2. For ANY 3-body trajectories obeying Newton's equations of motion in a central spherical
       field plus pairwise collinear Newton-3rd-law internal forces (`c_ab = c_ba`),
       `dJ/dt = 0` and hence `J(t) = J(0)` for ALL `t ∈ ℝ`.
    3. Whenever internal spin vanishes (`S_int(t) = 0`), orbital angular momentum is preserved
       (`L_orb(t) = J(0)`) and the center-of-mass orbit is locked orthogonal to `J(0)`:
       `R(t) · J(0) = 0 ∧ V(t) · J(0) = 0`.
    4. Starting barycentric (`∑ r_a(0) = 0`, `∑ v_a(0) = 0`), coplanar (`r_a(0)_2 = 0`),
       non-collinear, and with zero angular momentum (`J(0) = 0`), `J(0) = 0` forces
       `v_a(0)_2 = 0`, and under bounded central + 3rd-law force coefficients the equations
       of motion preserve `r_a(t)_2 = 0 ∧ v_a(t)_2 = 0 ∧ acc_a(t)_2 = 0` for ALL `t ∈ ℝ`
       via Grönwall out-of-plane energy uniqueness. -/
theorem dynamical_noether_and_plane_lock :
    (∀ (m : ℝ) (r v : Fin 3 → Fin 3 → ℝ),
      let M := 3 * m
      let R : Fin 3 → ℝ := (1 / 3 : ℝ) • (r 0 + r 1 + r 2)
      let V : Fin 3 → ℝ := (1 / 3 : ℝ) • (v 0 + v 1 + v 2)
      ∑ a : Fin 3, m • crossProduct (r a) (v a) =
        M • crossProduct R V + ∑ a : Fin 3, m • crossProduct (r a - R) (v a - V)) ∧
    (∀ (m : ℝ) (r v acc : Fin 3 → ℝ → Fin 3 → ℝ)
      (lam : Fin 3 → ℝ → ℝ) (c : Fin 3 → Fin 3 → ℝ → ℝ),
      0 < m →
      (∀ a b t, c a b t = c b a t) →
      (∀ a t i, HasDerivAt (fun u => r a u i) (v a t i) t) →
      (∀ a t i, HasDerivAt (fun u => v a u i) (acc a t i) t) →
      (∀ a t, m • acc a t = lam a t • r a t + ∑ b : Fin 3, c a b t • (r a t - r b t)) →
      let J : ℝ → Fin 3 → ℝ := fun t => ∑ a : Fin 3, m • crossProduct (r a t) (v a t)
      let R : ℝ → Fin 3 → ℝ := fun t => (1 / 3 : ℝ) • (r 0 t + r 1 t + r 2 t)
      let V : ℝ → Fin 3 → ℝ := fun t => (1 / 3 : ℝ) • (v 0 t + v 1 t + v 2 t)
      let Lorb : ℝ → Fin 3 → ℝ := fun t => (3 * m) • crossProduct (R t) (V t)
      let Sint : ℝ → Fin 3 → ℝ := fun t => ∑ a : Fin 3, m • crossProduct (r a t - R t) (v a t - V t)
      (∀ t i, HasDerivAt (fun u => J u i) 0 t) ∧
      (∀ t : ℝ, J t = J 0) ∧
      (∀ t : ℝ, Sint t = 0 →
        Lorb t = J 0 ∧ dotProduct (R t) (J 0) = 0 ∧ dotProduct (V t) (J 0) = 0) ∧
      (J 0 = 0 →
        r 0 0 + r 1 0 + r 2 0 = 0 →
        v 0 0 + v 1 0 + v 2 0 = 0 →
        (r 0 0 2 = 0 ∧ r 1 0 2 = 0 ∧ r 2 0 2 = 0) →
        (r 0 0 0 - r 2 0 0) * (r 1 0 1 - r 2 0 1) - (r 1 0 0 - r 2 0 0) * (r 0 0 1 - r 2 0 1) ≠ 0 →
        (v 0 0 2 = 0 ∧ v 1 0 2 = 0 ∧ v 2 0 2 = 0) ∧
        ((∃ B : ℝ, 0 ≤ B ∧ (∀ a t, |lam a t| ≤ B) ∧ (∀ a b t, |c a b t| ≤ B)) →
          ∀ t : ℝ, ∀ a : Fin 3, r a t 2 = 0 ∧ v a t 2 = 0 ∧ acc a t 2 = 0))) := by
  refine ⟨konig_angmom_decomp, ?_⟩
  intro m r v acc lam c hm hcsym hr hv heom J R V Lorb Sint
  have hdJ : ∀ t i, HasDerivAt (fun u => J u i) 0 t :=
    noether_J_deriv_zero m r v acc lam c hcsym hr hv heom
  have hJconst : ∀ t : ℝ, J t = J 0 := by
    intro t
    ext i
    exact is_const_of_deriv_eq_zero
      (fun u => (hdJ u i).differentiableAt) (fun u => (hdJ u i).deriv) t 0
  refine ⟨hdJ, hJconst, ?_, ?_⟩
  · intro t hSint0
    have hL : Lorb t = J 0 := by
      have hk := konig_angmom_decomp m (fun a => r a t) (fun a => v a t)
      change J t = Lorb t + Sint t at hk
      rw [hSint0, add_zero, hJconst t] at hk
      exact hk.symm
    refine ⟨hL, ?_, ?_⟩
    · rw [← hL]
      dsimp only [Lorb]
      simp [dotProduct, Fin.sum_univ_three, crossProduct_zero_apply, crossProduct_one_apply,
        crossProduct_two_apply]; ring
    · rw [← hL]
      dsimp only [Lorb]
      simp [dotProduct, Fin.sum_univ_three, crossProduct_zero_apply, crossProduct_one_apply,
        crossProduct_two_apply]; ring
  · intro hJ0 _hr0 hv0 hcopl hdet
    have hvz0_sum : v 0 0 2 + v 1 0 2 + v 2 0 2 = 0 := by
      simpa [Pi.add_apply] using congrFun hv0 2
    have hJ0_x : r 0 0 1 * v 0 0 2 + r 1 0 1 * v 1 0 2 + r 2 0 1 * v 2 0 2 = 0 := by
      have hx := congrFun hJ0 0
      simp only [J, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, Fin.isValue, crossProduct_zero_apply] at hx
      rw [hcopl.1, hcopl.2.1, hcopl.2.2] at hx
      have : m * (r 0 0 1 * v 0 0 2 + r 1 0 1 * v 1 0 2 + r 2 0 1 * v 2 0 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hm.ne'
    have hJ0_y : r 0 0 0 * v 0 0 2 + r 1 0 0 * v 1 0 2 + r 2 0 0 * v 2 0 2 = 0 := by
      have hy := congrFun hJ0 1
      simp only [J, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, Fin.isValue, crossProduct_one_apply] at hy
      rw [hcopl.1, hcopl.2.1, hcopl.2.2] at hy
      have : m * (r 0 0 0 * v 0 0 2 + r 1 0 0 * v 1 0 2 + r 2 0 0 * v 2 0 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hm.ne'
    have hvz0 : v 0 0 2 = 0 ∧ v 1 0 2 = 0 ∧ v 2 0 2 = 0 :=
      so3_rodrigues_axis_and_noether_plane_lock.2.2.2.2.2.2.2.2.2.2
        (fun a => r a 0 0) (fun a => r a 0 1) (fun a => v a 0 2) hvz0_sum hJ0_y hJ0_x hdet
    refine ⟨hvz0, ?_⟩
    rintro ⟨B, hB0, hlamB, hcB⟩
    exact gronwall_out_of_plane_lock m B r v acc lam c hm hB0 hlamB hcB hr hv heom hcopl hvz0

end MorpheusHS1.SafePerigeeK9AndSO3

end
