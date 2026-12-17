import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2GaussianScaling
open MeasureTheory
open scoped ENNReal

/-- Actual real square integral scaling of a profile, not a symbolic check of
dimensions. Instantiating its amplitude then gives each Gaussian derivative scale. -/
theorem square_dilate {f : ℝ → ℝ} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) (k : ℝ) :
    (∫ x, (k*f (x/a))^2) = k^2*a*(∫ x, (f x)^2) := by
  have m : Measurable (fun x : ℝ => a⁻¹*x) := measurable_const_mul _
  have hnorm :
      (∫ x, (f (a⁻¹*x))^2) = a*(∫ x, (f x)^2) := by
    rw [← integral_map_of_stronglyMeasurable m (hf.pow_const 2).stronglyMeasurable,
      Real.map_volume_mul_left (inv_ne_zero ha.ne'), inv_inv, abs_of_pos ha,
      integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  simp_rw [div_eq_inv_mul, mul_pow, integral_const_mul, hnorm]
  ring

/-- The norm of the first derivative profile squared contributes sigma⁻³. -/
theorem derivative_one_integral {f : ℝ → ℝ} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, ((a^2)⁻¹*f (x/a))^2) = (a^3)⁻¹*(∫ x, (f x)^2) := by
  rw [square_dilate hf ha]
  congr 1
  field_simp

/-- The norm of the second derivative profile squared contributes sigma⁻⁵. -/
theorem derivative_two_integral {f : ℝ → ℝ} (hf : Measurable f)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, ((a^3)⁻¹*f (x/a))^2) = (a^5)⁻¹*(∫ x, (f x)^2) := by
  rw [square_dilate hf ha]
  congr 1
  field_simp

end M2GaussianScaling
#print axioms M2GaussianScaling.square_dilate
#print axioms M2GaussianScaling.derivative_one_integral
#print axioms M2GaussianScaling.derivative_two_integral
