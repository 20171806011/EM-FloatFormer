import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory

namespace M2Binary

/-- Completing the square for two positive likelihoods. -/
theorem risk_point {l r : ℝ} (hl : 0 < l) (hr : 0 < r) (g a b : ℝ) :
    l*r/(l+r)*(a-b)^2 ≤ l*(g-a)^2 + r*(g-b)^2 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (add_pos hl hr)]
  nlinarith only [sq_nonneg (l*(g-a)+r*(g-b))]

private theorem shift (y g : ℝ) :
    gaussianPDFReal (y/2) 1 g = gaussianPDFReal 0 1 g *
      Real.exp (-(y^2/8)) * Real.exp (y*(g/2)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- The harmonic overlap of the two genuine shifted normal densities. -/
theorem harmonic_gaussian (y g : ℝ) :
    let l := gaussianPDFReal (y/2) 1 g
    let r := gaussianPDFReal (-y/2) 1 g
    l*r/(l+r) = gaussianPDFReal 0 1 g *
      ((Real.exp (-(y^2/8))/2) * (Real.cosh (y*(g/2)))⁻¹) := by
  dsimp only
  rw [shift y g, shift (-y) g, neg_sq, neg_mul, Real.cosh_eq, Real.exp_neg (y*(g/2))]
  have h := gaussianPDFReal_pos 0 1 g (by norm_num)
  have he := Real.exp_pos (y*(g/2))
  have hp := Real.exp_pos (-(y^2/8))
  field_simp

/-- The binary risk floor for any reader having finite density-weighted losses.
The integral in the coefficient is taken against the standard Gaussian law. -/
theorem gaussian_risk_floor (y a b : ℝ) (reader : ℝ → ℝ)
    (hl : Integrable (fun g => gaussianPDFReal (y/2) 1 g * (reader g-a)^2))
    (hr : Integrable (fun g => gaussianPDFReal (-y/2) 1 g * (reader g-b)^2)) :
    Real.exp (-(y^2/8))/2 *
      (∫ g, (Real.cosh (y*(g/2)))⁻¹ ∂gaussianReal 0 1) * (a-b)^2 ≤
      (∫ g, (reader g-a)^2 ∂gaussianReal (y/2) 1) +
      (∫ g, (reader g-b)^2 ∂gaussianReal (-y/2) 1) := by
  rw [integral_gaussianReal_eq_integral_smul (μ := (0:ℝ)) (v := 1)
        (f := fun g => (Real.cosh (y*(g/2)))⁻¹) one_ne_zero,
      integral_gaussianReal_eq_integral_smul (μ := y/2) (v := 1)
        (f := fun g => (reader g-a)^2) one_ne_zero,
      integral_gaussianReal_eq_integral_smul (μ := -y/2) (v := 1)
        (f := fun g => (reader g-b)^2) one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_mul_const, ← integral_add hl hr]
  apply integral_mono_of_nonneg _ (hl.add hr) _
  · exact ae_of_all _ fun g => by
      have h := gaussianPDFReal_nonneg 0 1 g
      have hc := Real.cosh_pos (y*(g/2))
      positivity
  · apply ae_of_all
    intro g
    have h := risk_point (gaussianPDFReal_pos (y/2) 1 g one_ne_zero)
      (gaussianPDFReal_pos (-y/2) 1 g one_ne_zero) (reader g) a b
    rw [harmonic_gaussian] at h
    convert h using 1 <;> ring

#print axioms risk_point
#print axioms harmonic_gaussian
#print axioms gaussian_risk_floor

end M2Binary
