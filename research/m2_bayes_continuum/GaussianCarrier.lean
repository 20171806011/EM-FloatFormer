import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact denominator and first centered moment for a first harmonic under a
real exponential tilt of the actual standard Gaussian. The tilt parameter b
may be any real number (in the experiment b = λσ). -/
open MeasureTheory ProbabilityTheory
namespace M2GaussianCarrier

noncomputable abbrev γ := gaussianReal 0 1

theorem exponential_moment (z : ℂ) :
    (∫ x : ℝ, Complex.exp (z*x) ∂γ) = Complex.exp (z^2/2) := by
  simpa [complexMGF] using (complexMGF_id_gaussianReal (μ:=0) (v:=1) z)

theorem exponential_first_moment (z : ℂ) :
    (∫ x : ℝ, (x:ℂ)*Complex.exp (z*x) ∂γ) = z*Complex.exp (z^2/2) := by
  have h := hasDerivAt_complexMGF (X := id) (μ := γ) (z := z) (by simp)
  have he : complexMGF id γ = fun w : ℂ => Complex.exp (w^2/2) := by
    funext w
    exact exponential_moment w
  rw [he] at h
  have h' := ((((hasDerivAt_id z).fun_pow 2).div_const 2).cexp)
  calc
    _ = _ := h.unique h'
    _ = _ := by dsimp; ring

noncomputable def amplitude (A : ℂ) (x : ℝ) : ℝ :=
  (A*Complex.exp ((x:ℂ)*Complex.I)).re
noncomputable def weight (b : ℝ) (A : ℂ) (x : ℝ) : ℝ :=
  Real.exp (b*x) * (1+amplitude A x)
noncomputable def tiltPhase (A : ℂ) (b : ℝ) : ℂ := A*Complex.exp ((b:ℂ)*Complex.I)
noncomputable def damping : ℝ := Real.exp (-(1/2:ℝ))

private theorem frequency_split (b : ℝ) :
    Complex.exp (((b:ℂ)+Complex.I)^2/2) =
      (Real.exp (b^2/2):ℂ) * damping * Complex.exp ((b:ℂ)*Complex.I) := by
  rw [Complex.ofReal_exp, damping, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination Complex.I_sq/2

private theorem integrableC (j : ℕ) (z A : ℂ) :
    Integrable (fun x : ℝ => A*((x:ℂ)^j * Complex.exp (z*x))) γ := by
  exact (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (X:=id) (μ:=γ) (z:=z) (by simp) j).const_mul A

private theorem expand (b : ℝ) (A : ℂ) (x : ℝ) :
    weight b A x = (Complex.exp ((b:ℂ)*x)).re +
      (A*Complex.exp (((b:ℂ)+Complex.I)*x)).re := by
  have h : Complex.exp ((b:ℂ)*x) = (Real.exp (b*x):ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  rw [add_mul, Complex.exp_add, h, mul_left_comm A, mul_comm Complex.I (x:ℂ)]
  simp only [weight, amplitude, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,mul_add,mul_one]

private theorem moments (b : ℝ) (A : ℂ) (j : ℕ) :
    (∫ x : ℝ, x^j*weight b A x ∂γ) =
      (∫ x : ℝ, (x:ℂ)^j*Complex.exp ((b:ℂ)*x) ∂γ).re +
      (A * ∫ x : ℝ, (x:ℂ)^j*Complex.exp (((b:ℂ)+Complex.I)*x) ∂γ).re := by
  have fi (z c : ℂ) : Integrable
      (fun x : ℝ => (c * ((x:ℂ)^j * Complex.exp (z*x))).re) γ :=
    (integrableC j z c).re
  have f0 := fi (b:ℂ) 1
  simp only [one_mul] at f0
  have hx (x : ℝ) : x^j*weight b A x =
      ((x:ℂ)^j*Complex.exp ((b:ℂ)*x)).re +
      (A*((x:ℂ)^j*Complex.exp (((b:ℂ)+Complex.I)*x))).re := by
    rw [expand, mul_add, mul_left_comm A ((x:ℂ)^j), ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [hx]
  rw [integral_add f0 (fi _ _)]
  have c0 := (integrableC j (b:ℂ) 1)
  simp only [one_mul] at c0
  rw [show (∫ x : ℝ, ((x:ℂ)^j*Complex.exp ((b:ℂ)*x)).re ∂γ) = _ from integral_re c0,
      show (∫ x : ℝ, (A*((x:ℂ)^j*Complex.exp (((b:ℂ)+Complex.I)*x))).re ∂γ) = _ from
        integral_re (integrableC j _ _), integral_const_mul]
  rfl

theorem denominator (b : ℝ) (A : ℂ) :
    (∫ x : ℝ, weight b A x ∂γ) =
      Real.exp (b^2/2)*(1+damping*(tiltPhase A b).re) := by
  have h := moments b A 0
  simp only [pow_zero, one_mul, exponential_moment, frequency_split] at h
  rw [h]
  have hc : Complex.exp ((b:ℂ)^2/2) = (Real.exp (b^2/2):ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hc]
  rw [show A*((Real.exp (b^2/2):ℂ)*↑damping*Complex.exp ((b:ℂ)*Complex.I)) =
    (Real.exp (b^2/2)*damping:ℝ)*tiltPhase A b by unfold tiltPhase; push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem numerator (b : ℝ) (A : ℂ) :
    (∫ x : ℝ, x*weight b A x ∂γ) =
      Real.exp (b^2/2)*(b*(1+damping*(tiltPhase A b).re)-damping*(tiltPhase A b).im) := by
  have h := moments b A 1
  simp only [pow_one, exponential_first_moment, frequency_split] at h
  rw [h]
  have hc : Complex.exp ((b:ℂ)^2/2) = (Real.exp (b^2/2):ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hc]
  rw [show A*((↑b+Complex.I)*((Real.exp (b^2/2):ℂ)*↑damping*Complex.exp ((b:ℂ)*Complex.I))) =
    (Real.exp (b^2/2)*damping:ℝ)*((↑b+Complex.I)*tiltPhase A b) by
      unfold tiltPhase; push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,Complex.add_re, Complex.add_im,Complex.I_re, Complex.I_im,zero_mul,sub_zero,add_zero,zero_add,one_mul]
  ring

theorem tilted_mean (b : ℝ) (A : ℂ) (h : 1+damping*(tiltPhase A b).re ≠ 0) :
    (∫ x : ℝ, x*weight b A x ∂γ) / (∫ x : ℝ, weight b A x ∂γ) =
      b - damping*(tiltPhase A b).im/(1+damping*(tiltPhase A b).re) := by
  rw [numerator, denominator]
  field_simp [h, (Real.exp_pos (b^2/2)).ne']

/-- Uniform source intensity. The condition on the complex coefficient holds
for all sufficiently fine slabs in the construction; it also ensures that the
Gaussian Bayes denominator is strictly positive. -/
theorem flat_denominator_pos (A : ℂ) (ha : ‖A‖ ≤ 1/2) :
    0 < ∫ x : ℝ, weight 0 A x ∂γ := by
  rw [denominator]
  have hd : 0 < damping := Real.exp_pos _
  have hd1 : damping ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hr : |A.re| ≤ 1/2 := (Complex.abs_re_le_norm A).trans ha
  have hr' := (abs_le.mp hr).1
  simp only [tiltPhase, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    zero_pow (by decide : 2≠0), zero_div, Real.exp_zero, one_mul]
  nlinarith [mul_nonneg hd.le (show 0 ≤ A.re+1/2 by linarith)]

theorem flat_mean (A : ℂ) (ha : ‖A‖ ≤ 1/2) :
    (∫ x : ℝ, x*weight 0 A x ∂γ) / (∫ x : ℝ, weight 0 A x ∂γ) =
    -(damping*A.im/(1+damping*A.re)) := by
  have h := (flat_denominator_pos A ha).ne'
  rw [denominator] at h
  simp only [zero_pow (by decide : 2≠0), zero_div, Real.exp_zero, one_mul] at h
  simpa [tiltPhase] using tilted_mean 0 A h

#print axioms exponential_moment
#print axioms exponential_first_moment
#print axioms denominator
#print axioms numerator
#print axioms tilted_mean
#print axioms flat_denominator_pos
#print axioms flat_mean
end M2GaussianCarrier
