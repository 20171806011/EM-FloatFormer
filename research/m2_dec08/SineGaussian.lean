import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Gaussian smoothing of the oscillatory perturbation at sensor frequency
1/sigma. The exponential damping comes from the actual normal probability
measure, via its characteristic function at frequency one. -/
namespace Dec08SineGaussian
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem sine_normal_mean (theta : ℝ) :
    (∫ x : ℝ, Real.sin x ∂gaussianReal theta 1) =
      Real.exp (-(1/2:ℝ)) * Real.sin theta := by
  have hi : Integrable (fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)) (gaussianReal theta 1) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact ae_of_all _ (fun x => by simp)
  have hf : (∫ x : ℝ, Complex.exp ((x:ℂ)*Complex.I) ∂gaussianReal theta 1) =
      Complex.exp ((theta:ℂ)*Complex.I - 1/2) := by
    simpa [charFun_apply_real] using (charFun_gaussianReal (μ := theta) (v := 1) 1)
  have h := integral_im hi
  change (∫ x : ℝ, (Complex.exp ((x:ℂ)*Complex.I)).im ∂gaussianReal theta 1) =
    (∫ x : ℝ, Complex.exp ((x:ℂ)*Complex.I) ∂gaussianReal theta 1).im at h
  rw [hf] at h
  simp only [Complex.exp_ofReal_mul_I_im] at h
  calc
    _ = _ := h
    _ = Real.exp (-(1/2:ℝ))*Real.sin theta := by
      rw [Complex.exp_im]
      congr 2 <;> norm_num [Complex.sub_re, Complex.sub_im]

theorem shifted_sine (theta : ℝ) :
    (∫ z : ℝ, Real.sin (theta+z) ∂gaussianReal 0 1) =
      Real.exp (-(1/2:ℝ)) * Real.sin theta := by
  have hm : (gaussianReal 0 1).map (theta + ·) = gaussianReal theta 1 := by
    simpa using (gaussianReal_map_const_add (μ := 0) (v := 1) theta)
  calc
    _ = ∫ w, Real.sin w ∂(gaussianReal 0 1).map (theta + ·) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = _ := by rw [hm, sine_normal_mean]

noncomputable def smoothed (amplitude sigma phase mu : ℝ) : ℝ :=
  ∫ z : ℝ, amplitude * Real.sin ((mu+sigma*z)/sigma + phase) ∂gaussianReal 0 1

theorem smoothed_eq (a sigma phase mu : ℝ) (hs : sigma ≠ 0) :
    smoothed a sigma phase mu = a * (Real.exp (-(1/2:ℝ)) * Real.sin (mu/sigma + phase)) := by
  have h (z:ℝ) : (mu+sigma*z)/sigma + phase = mu/sigma + phase + z := by
    field_simp
    ring
  simp only [smoothed, h, integral_const_mul, shifted_sine]

/-- Derivative with respect to the *unscaled* sensor mean. -/
theorem smoothed_hasDerivAt (a sigma phase mu : ℝ) (hs : sigma ≠ 0) :
    HasDerivAt (smoothed a sigma phase)
      ((a/sigma) * Real.exp (-(1/2:ℝ)) * Real.cos (mu/sigma+phase)) mu := by
  have hfun : smoothed a sigma phase =
      fun x => (a*Real.exp (-(1/2:ℝ))) * Real.sin (x/sigma+phase) := by
    funext x
    rw [smoothed_eq _ _ _ _ hs, mul_assoc]
  rw [hfun]
  have harg : HasDerivAt (fun x : ℝ => x/sigma+phase) (1/sigma) mu :=
    ((hasDerivAt_id mu).div_const sigma).add_const phase
  convert harg.sin.const_mul (a*Real.exp (-(1/2:ℝ))) using 1
  ring

theorem smoothed_abs_bound (a sigma phase mu : ℝ) (hs : sigma ≠ 0) :
    |smoothed a sigma phase mu| ≤ |a| := by
  rw [smoothed_eq _ _ _ _ hs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h₁ := Real.abs_sin_le_one (mu/sigma+phase)
  have h₂ : Real.exp (-(1/2:ℝ)) ≤ 1 := (Real.exp_le_one_iff).mpr (by norm_num)
  apply mul_le_of_le_one_right (abs_nonneg a)
  exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans (by rwa [mul_one])

#print axioms sine_normal_mean
#print axioms shifted_sine
#print axioms smoothed_eq
#print axioms smoothed_hasDerivAt
#print axioms smoothed_abs_bound
end Dec08SineGaussian
