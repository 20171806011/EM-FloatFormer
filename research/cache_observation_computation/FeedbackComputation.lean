import Curvature

/-! Exact local arithmetic, restricted readout obstruction, and feedback
non-identification. No theorem here asserts arbitrary-host generalization. -/
namespace FeedbackComputation
noncomputable def silu (x : ℝ) : ℝ := x/(1+Real.exp (-x))

theorem silu_product (x y : ℝ) :
    silu x*y+silu (-x)*(-y)=x*y := by
  have he : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  have hd : 1+Real.exp x ≠ 0 := ne_of_gt (by positivity)
  unfold silu
  rw [neg_neg, Real.exp_neg]
  field_simp
  <;> ring

/-- Valid scalar algebra with a supplied prior variance and precision.
It is not a posterior theorem for a non-Gaussian circle-valued state. -/
theorem supplied_gain_update {p ρ : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ) (μ y : ℝ) :
    μ*(1-p*ρ/(1+p*ρ))+(p*ρ/(1+p*ρ))*y = (μ+p*ρ*y)/(1+p*ρ) := by
  have hd : 1+p*ρ ≠ 0 := ne_of_gt (by positivity)
  field_simp
  <;> ring

theorem finite_gate_not_identity {α β : ℝ}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hβ : 0 < β) (hβ₁ : β < 1) :
    α*(1-β) < 1 := by
  have h := mul_le_mul_of_nonneg_right hα₁ (show 0 ≤ 1-β by linarith)
  nlinarith

/-- A posterior mean of a state in {-1,1} is bounded; the variance-one
linear Kalman prediction at y=3, R=1 is outside that range. -/
theorem phasor_linear_filter_counterexample {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    p*1+(1-p)*(-1) ≤ 1 ∧ (1/2:ℝ)*3 > 1 := by
  constructor <;> nlinarith [hp.1,hp.2]

/-- Full two-coordinate information is present, but an affine reader cannot
compute the product on the four corners with MSE below one. -/
theorem affine_product_error (a b c : ℝ) :
    ((a+b+c-1)^2+(a-b+c+1)^2+(-a+b+c+1)^2+(-a-b+c-1)^2)/4 =
      1+a^2+b^2+c^2 := by ring

theorem affine_product_floor (a b c : ℝ) :
    1 ≤ ((a+b+c-1)^2+(a-b+c+1)^2+(-a+b+c+1)^2+(-a-b+c-1)^2)/4 := by
  rw [affine_product_error]
  nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c]

/-- Both mechanisms, and all local updates, give the same zero loss on
probes in x2=0. Thus their loss feedback also fails to identify the sign. -/
theorem identical_probe_feedback (x w : ℝ) :
    x+(0:ℝ)=x-(0:ℝ) ∧
    (x+w*0-(x+0))^2=0 ∧ (x+w*0-(x-0))^2=0 := by
  constructor
  · ring
  constructor <;> ring

theorem opposite_update_identity (w : ℝ) :
    (w-1)^2+(w+1)^2=2*(1+w^2) := by ring

theorem no_common_strict_improvement (w : ℝ) :
    ¬ ((w-1)^2 < 1 ∧ (w+1)^2 < 1) := by
  intro h
  nlinarith [h.1,h.2,sq_nonneg w]

theorem separating_probe {x h : ℝ} (hh : h ≠ 0) : x+h ≠ x-h := by
  intro heq
  apply hh
  linarith

/-- Re-encoding from a finite code can only work when every source cell has
one destination code. This necessary condition is the transport obstruction. -/
theorem transported_cache_necessary {X M : Type*} (E : X → M)
    (R : X → X) (A : M → M) (hexact : ∀ x, A (E x)=E (R x))
    {x y : X} (hcell : E x=E y) : E (R x)=E (R y) := by
  rw [← hexact x, ← hexact y, hcell]

/-- Known covariance/precision is necessary even in a Gaussian update:
identical means with different variances require different gains. -/
theorem prior_variance_matters :
    ((1:ℝ)*1/(1+1*1)) ≠ (2*1/(1+2*1)) := by norm_num
end FeedbackComputation

#print axioms FeedbackComputation.silu_product
#print axioms FeedbackComputation.supplied_gain_update
#print axioms FeedbackComputation.finite_gate_not_identity
#print axioms FeedbackComputation.phasor_linear_filter_counterexample
#print axioms FeedbackComputation.affine_product_error
#print axioms FeedbackComputation.affine_product_floor
#print axioms FeedbackComputation.identical_probe_feedback
#print axioms FeedbackComputation.opposite_update_identity
#print axioms FeedbackComputation.no_common_strict_improvement
#print axioms FeedbackComputation.separating_probe
#print axioms FeedbackComputation.transported_cache_necessary
#print axioms FeedbackComputation.prior_variance_matters
