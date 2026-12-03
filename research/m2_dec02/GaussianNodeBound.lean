import GaussianOverlap
import GaussianTrapezoid
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Set Filter

namespace M2Gaussian

noncomputable def normalizer : ℝ := (Real.sqrt (2*Real.pi))⁻¹

theorem overlap_halfline (y : ℝ) :
    overlap y = pref y * normalizer * ∫ x in Ioi (0:ℝ), inner y x := by
  have hp (x : ℝ) : gaussianPDFReal 0 1 x * sech (y*(x/2)) = normalizer * inner y x := by
    have ht : y*(x/2) = x*(y/2) := by ring
    simp [gaussianPDFReal, normalizer, inner, envelope, ht, mul_assoc, neg_div]
  have he (x : ℝ) : inner y |x| = inner y x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]
      simp [inner, envelope, sech]
  have ha := integral_comp_abs (f := inner y)
  simp_rw [he] at ha
  unfold overlap I
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : NNReal) ≠ 0)]
  simp_rw [smul_eq_mul, hp, integral_const_mul, ha]
  ring

private theorem inner_nonneg (y x : ℝ) : 0 ≤ inner y x :=
  mul_nonneg (Real.exp_pos _).le (sech_pos _).le

private theorem inner_int (y : ℝ) : Integrable (inner y) := by
  have h : Integrable envelope := by
    convert integrable_exp_neg_mul_sq (b := 1/2) (by norm_num) using 1
    ext x
    unfold envelope
    congr 1
    ring
  apply h.mono' (continuous_iff_continuousAt.2 (fun x => (inner_d y x).continuousAt)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (inner_nonneg _ _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)

/-- A lower bound on the full Gaussian overlap using only the finite numerical sum. -/
theorem overlap_trapezoid_lower {y : ℝ} (hy : 0 ≤ y) :
    pref y * normalizer *
      (trapezoidal_integral (inner y) 3072 0 8 - 8*(1+y+y^2/4)/(12*384^2)) ≤ overlap y := by
  rw [overlap_halfline]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (by unfold normalizer; positivity))
  have h := (abs_le.mp (inner_trapezoid hy)).2
  have ht : (∫ x in (0:ℝ)..8, inner y x) ≤ ∫ x in Ioi (0:ℝ), inner y x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 8)]
    exact setIntegral_mono_set (inner_int y).integrableOn
      (Eventually.of_forall (inner_nonneg y)) (Eventually.of_forall fun _ hx => hx.1)
  linarith

#print axioms overlap_halfline
#print axioms overlap_trapezoid_lower

/-- At the right endpoint the Gaussian lies below its exponential tangent majorant. -/
theorem inner_tail (y : ℝ) : (∫ x in Ioi (8:ℝ), inner y x) ≤ Real.exp (-32)/8 := by
  have h (x : ℝ) : inner y x ≤ Real.exp 32 * Real.exp (-8*x) := by
    apply (mul_le_of_le_one_right (Real.exp_pos _).le (sech_le_one _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (x-8)]
  calc
    _ ≤ ∫ x in Ioi (8:ℝ), Real.exp 32 * Real.exp (-8*x) :=
      integral_mono (inner_int y).integrableOn
        ((integrableOn_exp_mul_Ioi (by norm_num : (-8:ℝ) < 0) 8).const_mul (Real.exp 32)) h
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-8:ℝ) < 0),
        show (-8:ℝ)*8 = -64 by norm_num,
        show -Real.exp (-64)/(-8) = Real.exp (-64)/8 by ring, ← mul_div_assoc, ← Real.exp_add]
      norm_num

theorem overlap_trapezoid_upper {y : ℝ} (hy : 0 ≤ y) :
    overlap y ≤ pref y * normalizer *
      (trapezoidal_integral (inner y) 3072 0 8 + 8*(1+y+y^2/4)/(12*384^2) + Real.exp (-32)/8) := by
  rw [overlap_halfline]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (by unfold normalizer; positivity))
  have h := (abs_le.mp (inner_trapezoid hy)).1
  have hsum := intervalIntegral.integral_interval_add_Ioi
    ((inner_int y).integrableOn (s := Ioi (0:ℝ))) ((inner_int y).integrableOn (s := Ioi (8:ℝ)))
  linarith [inner_tail y]

#print axioms inner_tail
#print axioms overlap_trapezoid_upper

end M2Gaussian
