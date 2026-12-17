import GaussianMoments
import Mathlib.Analysis.Convex.Deriv

open MeasureTheory

namespace M2Gaussian

noncomputable def pref (y : ℝ) : ℝ := Real.exp (-(y^2/8))
noncomputable def prefD (y : ℝ) : ℝ := (-y/4)*pref y
noncomputable def prefDD (y : ℝ) : ℝ := (y^2/16 - 1/4)*pref y
noncomputable def overlap (y : ℝ) : ℝ := pref y * I y / 2
noncomputable def overlapD (y : ℝ) : ℝ := (prefD y * I y + pref y * I' y)/2
noncomputable def overlapDD (y : ℝ) : ℝ :=
  (prefDD y * I y + 2 * prefD y * I' y + pref y * I'' y)/2

private theorem pref_d (y : ℝ) : HasDerivAt pref (prefD y) y := by
  convert ((((hasDerivAt_id y).pow 2).div_const 8).neg.exp) using 1 <;> first
    | rfl
    | simp [pref, prefD]; ring

private theorem pref_dd (y : ℝ) : HasDerivAt prefD (prefDD y) y := by
  convert (((hasDerivAt_id y).neg.div_const 4).mul (pref_d y)) using 1 <;> first
    | rfl
    | simp [prefD, prefDD]; ring

theorem overlap_bounds (y : ℝ) :
    Real.exp (-(y^2/4))/2 ≤ overlap y ∧ overlap y ≤ Real.exp (-(y^2/8))/2 := by
  have hp := (Real.exp_pos (-(y^2/8))).le
  have h := mul_le_mul_of_nonneg_left (I_lower y) hp
  have h' := mul_le_mul_of_nonneg_left (I_le_one y) hp
  rw [← Real.exp_add] at h
  have he : -(y^2/8) + -(y^2/8) = -(y^2/4) := by ring
  rw [he] at h
  unfold overlap pref
  constructor <;> linarith

theorem overlap_pos (y : ℝ) : 0 < overlap y :=
  (half_pos (Real.exp_pos _)).trans_le (overlap_bounds y).1

theorem overlap_hasDerivAt (y : ℝ) : HasDerivAt overlap (overlapD y) y := by
  convert (((pref_d y).mul (I_hasDerivAt y)).div_const 2) using 1 <;> rfl

theorem overlapD_hasDerivAt (y : ℝ) : HasDerivAt overlapD (overlapDD y) y := by
  convert ((((pref_dd y).mul (I_hasDerivAt y)).add
    ((pref_d y).mul (I'_hasDerivAt y))).div_const 2) using 1 <;> first
    | rfl
    | simp [overlapDD]; ring

theorem overlap_antitone_abs {x y : ℝ} (h : |x| ≤ |y|) : overlap y ≤ overlap x := by
  have hxy : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have hp : pref y ≤ pref x := Real.exp_le_exp.mpr (by linarith)
  unfold overlap
  exact div_le_div_of_nonneg_right (mul_le_mul hp (I_antitone_abs h) (I_nonneg y)
    (Real.exp_pos _).le) (by norm_num)

theorem overlap_curvature_zero : deriv (deriv overlap) 0 = -(1/4) := by
  have hd : deriv overlap = overlapD := funext fun t => (overlap_hasDerivAt t).deriv
  rw [hd, (overlapD_hasDerivAt 0).deriv]
  norm_num [overlapDD, prefDD, prefD, pref, I, sech, I''_zero]

theorem overlap_not_convex {t : ℝ} (ht : 0 < t) : ¬ ConvexOn ℝ (Set.Icc (-t) t) overlap := by
  intro hc
  have h := hc.2 (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2+1/2=1)
  simp only [smul_eq_mul, mul_neg, neg_add_cancel] at h
  have h₀ := (overlap_bounds 0).1
  have h₁ := (overlap_bounds t).2
  have h₂ := (overlap_bounds (-t)).2
  have h₃ : Real.exp (-(t^2/8)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos ht])
  norm_num at h₀
  rw [neg_sq] at h₂
  linarith

private theorem pref_abs (y : ℝ) : |pref y| ≤ 1 := by
  rw [pref, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [sq_nonneg y]

private theorem prefD_abs (y : ℝ) : |prefD y| ≤ |y|/4 := by
  simpa [prefD, abs_mul, abs_div] using mul_le_mul_of_nonneg_left (pref_abs y)
    (by positivity : 0 ≤ |y|/4)

private theorem prefDD_abs (y : ℝ) : |prefDD y| ≤ y^2/16+1/4 := by
  have ht : |y^2/16 - 1/4| ≤ y^2/16 + 1/4 := by
    apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg y]
  rw [prefDD, abs_mul]
  have h := mul_le_mul ht (pref_abs y) (abs_nonneg _) (by positivity)
  simpa using h

theorem overlap_deriv_bound (y : ℝ) : |deriv overlap y| ≤ (|y|/4+1/2)/2 := by
  rw [(overlap_hasDerivAt y).deriv, overlapD, abs_div, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (I_nonneg y)]
  have h₁ := mul_le_mul (prefD_abs y) (I_le_one y) (I_nonneg y) (by positivity)
  have h₂ := mul_le_mul (pref_abs y) (I'_bound y) (abs_nonneg _) (by norm_num)
  linarith

theorem overlap_curvature (y : ℝ) :
    |deriv (deriv overlap) y| ≤ (y^2/16+|y|/4+1/2)/2 := by
  have hd : deriv overlap = overlapD := funext fun t => (overlap_hasDerivAt t).deriv
  rw [hd, (overlapD_hasDerivAt y).deriv, overlapDD, abs_div, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (abs_add_le _ _).trans
  have h₀ := abs_add_le (prefDD y * I y) (2 * prefD y * I' y)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (I_nonneg y), abs_of_pos (by norm_num : (0:ℝ)<2)] at h₀
  rw [abs_mul]
  have h₁ := mul_le_mul (prefDD_abs y) (I_le_one y) (I_nonneg y) (by positivity)
  have h₂ := mul_le_mul (prefD_abs y) (I'_bound y) (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul (pref_abs y) (I''_bound y) (abs_nonneg _) (by norm_num)
  linarith

theorem overlap_curvature_lt_two {y : ℝ} (hy : |y| ≤ 550001/100000) :
    |deriv (deriv overlap) y| < 2 := by
  apply (overlap_curvature y).trans_lt
  have h : |y|^2 ≤ (550001/100000 : ℝ)^2 := by gcongr
  rw [sq_abs] at h
  linarith

#print axioms overlap_bounds
#print axioms overlap_pos
#print axioms overlap_hasDerivAt
#print axioms overlapD_hasDerivAt
#print axioms overlap_antitone_abs
#print axioms overlap_curvature_zero
#print axioms overlap_not_convex
#print axioms overlap_deriv_bound
#print axioms overlap_curvature
#print axioms overlap_curvature_lt_two

end M2Gaussian
