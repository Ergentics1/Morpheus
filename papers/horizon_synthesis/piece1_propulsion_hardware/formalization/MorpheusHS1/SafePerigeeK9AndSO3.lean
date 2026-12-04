module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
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

end MorpheusHS1.SafePerigeeK9AndSO3

end
