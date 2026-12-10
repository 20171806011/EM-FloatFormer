import BayesHarmonic
import GaussianCarrier

/-! The derivative of the outer Gaussian smoothing of the rational reference
posterior, including its nonlinear error. No sensor derivative of the real
remainder is assumed. -/
open MeasureTheory ProbabilityTheory
open M2GaussianCarrier
namespace M2PosteriorExpansion

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by simp [phase]

private theorem phase_shift (μ σ x : ℝ) (hs : σ ≠ 0) :
    phase ((μ+σ*x)/σ) = phase (μ/σ)*phase x := by
  rw [show (μ+σ*x)/σ = μ/σ+x by field_simp]
  simp [phase, add_mul, Complex.exp_add]

private theorem first_harmonic (A : ℂ) :
    (∫ x : ℝ, (A*phase x).im*x ∂γ) = damping*A.re := by
  have hi := (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
    (X:=id) (μ:=γ) (z:=Complex.I) (by simp) 1).const_mul A
  have hx (x : ℝ) : (A* ((x:ℂ)*Complex.exp (Complex.I*x))).im =
      (A*phase x).im*x := by
    rw [show A*((x:ℂ)*Complex.exp (Complex.I*x))=(A*phase x)*(x:ℂ) by
      unfold phase; rw [mul_comm Complex.I (x:ℂ)]; ring]
    simp
  simp only [id_eq, pow_one] at hi
  have h := integral_im hi
  change (∫ x : ℝ, (A*((x:ℂ)*Complex.exp (Complex.I*x))).im ∂γ) =
    (∫ x : ℝ, A*((x:ℂ)*Complex.exp (Complex.I*x)) ∂γ).im at h
  simp_rw [hx] at h
  rw [integral_const_mul, exponential_first_moment, Complex.I_sq] at h
  have hd : Complex.exp (-1/2 : ℂ) = (damping:ℂ) := by
    unfold damping
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hd] at h
  simpa [Complex.mul_im, Complex.mul_re, mul_comm] using h

private theorem id_int : Integrable (fun x : ℝ => x) γ := by
  have h : MemLp (fun g : ℝ => g) 2 γ :=
    memLp_two_of_variance_ne_zero (by fun_prop) (by simp [γ])
  exact h.integrable (by norm_num)

noncomputable def smooth (σ : ℝ) (f : ℝ → ℝ) (μ : ℝ) := ∫ x : ℝ, f (μ+σ*x) ∂γ

private theorem affine (c d σ μ : ℝ) :
    smooth σ (fun y => c+d*y) μ = c+d*μ := by
  unfold smooth
  have hx (x : ℝ) : c+d*(μ+σ*x)=(c+d*μ)+(d*σ)*x := by ring
  simp_rw [hx]
  rw [integral_add (integrable_const _) (id_int.const_mul _), integral_const_mul,
    integral_id_gaussianReal, integral_const]
  simp

private theorem bounded_int {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, |f x| ≤ C) (σ μ : ℝ) : Integrable (fun x => f (μ+σ*x)) γ :=
  (integrable_const C).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using h _)

noncomputable def sine (A : ℂ) (σ y : ℝ) : ℝ := (A*phase (y/σ)).im

private theorem measurable_sine (A : ℂ) (σ : ℝ) : Measurable (sine A σ) := by
  unfold sine phase
  fun_prop

private theorem abs_sine (A : ℂ) (σ y : ℝ) : |sine A σ y| ≤ ‖A‖ := by
  exact (Complex.abs_im_le_norm _).trans (by simp [norm_phase])

theorem smoothed_sine_hasDerivAt (A : ℂ) (σ μ : ℝ) (hs : σ ≠ 0) :
    HasDerivAt (smooth σ (sine A σ)) (damping*(A*phase (μ/σ)).re/σ) μ := by
  have h := M2BayesHarmonic.physical_score (sine A σ) (measurable_sine A σ)
    μ σ ‖A‖ hs (abs_sine A σ)
  have hx (x : ℝ) : sine A σ (μ+σ*x) = ((A*phase (μ/σ))*phase x).im := by
    rw [sine, phase_shift μ σ x hs, mul_assoc]
  simp_rw [hx, first_harmonic] at h
  exact h

/-- Mean, slope, sensor location and residual amplitude have their physical units.
The comparison is for the derivative of an actual normal integral. -/
theorem derivative_error (g E : ℝ → ℝ) (c d σ μ D : ℝ) (A : ℂ)
    (hs : 0 < σ) (hE : Measurable E) (hB : ∀ y, |E y| ≤ D)
    (hg : ∀ y, g y=c+d*y-(d*σ)*sine A σ y+E y) :
    |deriv (smooth σ g) μ-(d-d*damping*(A*phase (μ/σ)).re)| ≤ D/σ := by
  have he (y : ℝ) : smooth σ g y =
      (c+d*y) - (d*σ)*smooth σ (sine A σ) y + smooth σ E y := by
    unfold smooth
    simp_rw [hg]
    have ia : Integrable (fun x : ℝ => c+d*(y+σ*x)) γ :=
      (integrable_const _).add (((integrable_const _).add (id_int.const_mul _)).const_mul _)
    have ib := bounded_int (measurable_sine A σ) ‖A‖ (abs_sine A σ) σ y
    have ic := bounded_int hE D hB σ y
    have icomb : Integrable (fun x : ℝ => c+d*(y+σ*x)-(d*σ)*sine A σ (y+σ*x)) γ :=
      ia.sub (ib.const_mul _)
    have ib' : Integrable (fun x : ℝ => (d*σ)*sine A σ (y+σ*x)) γ := ib.const_mul _
    have ha := affine c d σ y
    change (∫ x : ℝ, c+d*(y+σ*x) ∂γ) = c+d*y at ha
    rw [integral_add icomb ic, integral_sub ia ib', integral_const_mul, ha]
  have af : HasDerivAt (fun y : ℝ => c+d*y) d μ := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id μ).const_mul d).const_add c
  have re := M2BayesHarmonic.physical_score E hE μ σ D hs.ne' hB
  have re' : HasDerivAt (smooth σ E) (deriv (smooth σ E) μ) μ := re.differentiableAt.hasDerivAt
  have h := ((af.sub ((smoothed_sine_hasDerivAt A σ μ hs.ne').const_mul (d*σ))).add re')
  have hd := h.deriv
  change deriv (fun y => c+d*y-(d*σ)*smooth σ (sine A σ) y+smooth σ E y) μ = _ at hd
  rw [show smooth σ g = _ from funext he]
  rw [hd]
  have alg (z u : ℝ) : d-d*σ*(damping*z/σ)+u-(d-d*damping*z)=u := by
    field_simp
    ring
  rw [alg]
  exact M2BayesHarmonic.physical_remainder_bound E hE μ σ D hs hB

/-- Directly specialize to the rational formula (B1). A already includes the
first-pass Gaussian damping and label amplitude. J bounds the modulus of the
curvature carrier, uniformly on the complete real line. -/
theorem ratio_derivative (g : ℝ → ℝ) (c d σ μ t J : ℝ) (A : ℂ) (j : ℝ → ℝ)
    (hs : 0 < σ) (hd : 0 ≤ d) (ht : |t| ≤ 1) (ha : ‖A‖ ≤ 1/2)
    (hm : Measurable j) (hj : ∀ y, |j y| ≤ J)
    (hg : ∀ y, g y=c+d*y+(-d*σ*sine A σ y-t*j y)/(1+(A*phase (y/σ)).re)) :
    |deriv (smooth σ g) μ-(d-d*damping*(A*phase (μ/σ)).re)| ≤
      2*(d*σ*‖A‖^2+J)/σ := by
  let E := fun y => (-d*σ*sine A σ y-t*j y)/(1+(A*phase (y/σ)).re)+d*σ*sine A σ y
  apply derivative_error g E c d σ μ _ A hs
  · dsimp [E,sine,phase]; fun_prop
  · intro y
    have hx : |(A*phase (y/σ)).re| ≤ ‖A‖ :=
      (Complex.abs_re_le_norm _).trans (by simp [norm_phase])
    exact M2BayesHarmonic.ratio_remainder d σ t _ _ _ ‖A‖ J hd hs.le ht ha hx (abs_sine _ _ _) (hj y)
  · intro y
    dsimp [E]
    rw [hg]
    ring

#print axioms smoothed_sine_hasDerivAt
#print axioms derivative_error
#print axioms ratio_derivative
end M2PosteriorExpansion
