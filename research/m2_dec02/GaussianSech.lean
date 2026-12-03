import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace M2Gaussian

noncomputable def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹
noncomputable def sechD (x : ℝ) : ℝ := -Real.sinh x / Real.cosh x ^ 2
noncomputable def sechDD (x : ℝ) : ℝ := sech x * (1 - 2 * sech x ^ 2)

theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (Real.cosh_pos x)

theorem sech_le_one (x : ℝ) : sech x ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh x)

theorem exp_lower_sech (x : ℝ) : Real.exp (-(x ^ 2 / 2)) ≤ sech x := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.cosh_pos x) (Real.cosh_le_exp_half_sq x)

theorem sech_hasDerivAt (x : ℝ) : HasDerivAt sech (sechD x) x := by
  convert (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne' using 1 <;> rfl

theorem sechD_hasDerivAt (x : ℝ) : HasDerivAt sechD (sechDD x) x := by
  have h := ((Real.hasDerivAt_sinh x).neg.div ((Real.hasDerivAt_cosh x).pow 2)
    (pow_ne_zero _ (Real.cosh_pos x).ne'))
  convert h using 1
  · rfl
  · unfold sechDD sech
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp [ne_of_gt (Real.cosh_pos x)] <;> ring_nf <;>
      rw [Real.sinh_sq] <;> ring

theorem abs_sechD_le (x : ℝ) : |sechD x| ≤ 1 := by
  rw [sechD, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (Real.cosh x)),
    div_le_one (sq_pos_of_pos (Real.cosh_pos x))]
  have hc := Real.one_le_cosh x
  have hs : |Real.sinh x| ≤ Real.cosh x := by
    exact (sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos x).le).mp
      (by rw [sq_abs, Real.sinh_sq]; linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (Real.cosh_pos x).le]

theorem abs_sechDD_le (x : ℝ) : |sechDD x| ≤ 1 := by
  have hs := (sech_pos x).le
  have ht := sech_le_one x
  have hu : sech x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)]
  rw [sechDD, abs_mul, abs_of_nonneg hs]
  have hw : |1 - 2 * sech x ^ 2| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (sech x)]⟩
  exact (mul_le_mul_of_nonneg_left hw hs).trans (by simpa only [mul_one] using ht)

#print axioms sech_pos
#print axioms sech_le_one
#print axioms exp_lower_sech
#print axioms sech_hasDerivAt
#print axioms sechD_hasDerivAt
#print axioms abs_sechD_le
#print axioms abs_sechDD_le

end M2Gaussian
