import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-! Actual standard-Gaussian integration. No Gaussian moments are postulated. -/
namespace QuadraticReadout
open MeasureTheory ProbabilityTheory
open scoped NNReal

structure Quad where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ

noncomputable def Quad.eval (p : Quad) (x : ℝ) : ℝ := p.c0+p.c1*x+p.c2*x^2
noncomputable def Quad.slope (p : Quad) (x : ℝ) : ℝ := p.c1+2*p.c2*x
noncomputable def Quad.smooth (p : Quad) (σ : ℝ) : Quad := ⟨p.c0+p.c2*σ^2,p.c1,p.c2⟩

theorem eval_hasDerivAt (p : Quad) (x : ℝ) : HasDerivAt p.eval (p.slope x) x := by
  convert ((hasDerivAt_const x p.c0).add ((hasDerivAt_id x).const_mul p.c1)).add
    (((hasDerivAt_id x).pow 2).const_mul p.c2) using 1 <;> simp [Quad.eval,Quad.slope] <;> ring

theorem smooth_slope (p : Quad) (σ x : ℝ) : (p.smooth σ).slope x=p.slope x := by rfl

/-- All actual standard-normal polynomial moments are integrable. -/
theorem normal_pow_integrable (n : ℕ) :
    Integrable (fun z : ℝ => z^n) (gaussianReal 0 1) := by
  exact integrable_pow_of_mem_interior_integrableExpSet (by simp) n

/-- This reuses the earlier second-moment argument, now alongside the new fourth moment. -/
theorem normal_second : (∫ z : ℝ, z^2 ∂gaussianReal 0 1)=1 := by
  have h := variance_fun_id_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

theorem mgf_d1 (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (x^2/2)) (t*Real.exp (t^2/2)) t := by
  convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1 <;> simp only [Pi.pow_apply,Pi.add_apply,id_eq] <;> ring

theorem mgf_d2 (t : ℝ) :
    HasDerivAt (fun x : ℝ => x*Real.exp (x^2/2))
      ((1+t^2)*Real.exp (t^2/2)) t := by
  convert (hasDerivAt_id t).mul (mgf_d1 t) using 1 <;> simp only [Pi.pow_apply,Pi.add_apply,id_eq] <;> ring

theorem mgf_d3 (t : ℝ) :
    HasDerivAt (fun x : ℝ => (1+x^2)*Real.exp (x^2/2))
      ((3*t+t^3)*Real.exp (t^2/2)) t := by
  convert ((hasDerivAt_const t (1:ℝ)).add ((hasDerivAt_id t).pow 2)).mul
    (mgf_d1 t) using 1 <;> simp only [Pi.pow_apply,Pi.add_apply,id_eq] <;> ring

theorem mgf_d4 (t : ℝ) :
    HasDerivAt (fun x : ℝ => (3*x+x^3)*Real.exp (x^2/2))
      ((3+6*t^2+t^4)*Real.exp (t^2/2)) t := by
  convert (((hasDerivAt_id t).const_mul 3).add ((hasDerivAt_id t).pow 3)).mul
    (mgf_d1 t) using 1 <;> simp only [Pi.pow_apply,Pi.add_apply,id_eq] <;> ring

theorem normal_third : (∫ z : ℝ, z^3 ∂gaussianReal 0 1)=0 := by
  have hm : iteratedDeriv 3 (mgf (fun z : ℝ => z) (gaussianReal 0 1)) 0 =
      (∫ z : ℝ, z^3 ∂gaussianReal 0 1) := by
    simpa only [Pi.pow_apply] using iteratedDeriv_mgf_zero
      (X := fun z : ℝ => z) (μ := gaussianReal 0 1) (by simp) 3
  rw [← hm,mgf_fun_id_gaussianReal]
  simp only [NNReal.coe_one,zero_mul,one_mul,zero_add]
  have h1 : deriv (fun x : ℝ => Real.exp (x^2/2)) = fun x => x*Real.exp (x^2/2) :=
    funext (fun x => (mgf_d1 x).deriv)
  have h2 : deriv (fun x : ℝ => x*Real.exp (x^2/2)) = fun x => (1+x^2)*Real.exp (x^2/2) :=
    funext (fun x => (mgf_d2 x).deriv)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [h1,h2,(mgf_d3 0).deriv]
  norm_num

theorem normal_fourth : (∫ z : ℝ, z^4 ∂gaussianReal 0 1)=3 := by
  have hm : iteratedDeriv 4 (mgf (fun z : ℝ => z) (gaussianReal 0 1)) 0 =
      (∫ z : ℝ, z^4 ∂gaussianReal 0 1) := by
    simpa only [Pi.pow_apply] using iteratedDeriv_mgf_zero
      (X := fun z : ℝ => z) (μ := gaussianReal 0 1) (by simp) 4
  rw [← hm,mgf_fun_id_gaussianReal]
  simp only [NNReal.coe_one,zero_mul,one_mul,zero_add]
  have h1 : deriv (fun x : ℝ => Real.exp (x^2/2)) = fun x => x*Real.exp (x^2/2) :=
    funext (fun x => (mgf_d1 x).deriv)
  have h2 : deriv (fun x : ℝ => x*Real.exp (x^2/2)) = fun x => (1+x^2)*Real.exp (x^2/2) :=
    funext (fun x => (mgf_d2 x).deriv)
  have h3 : deriv (fun x : ℝ => (1+x^2)*Real.exp (x^2/2)) = fun x => (3*x+x^3)*Real.exp (x^2/2) :=
    funext (fun x => (mgf_d3 x).deriv)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [h1,h2,h3,(mgf_d4 0).deriv]
  norm_num

theorem integral_quartic (A B C D E : ℝ) :
    (∫ z : ℝ, A+B*z+C*z^2+D*z^3+E*z^4 ∂gaussianReal 0 1)=A+C+3*E := by
  have hc : Integrable (fun _ : ℝ => A) (gaussianReal 0 1) := integrable_const _
  have h1 : Integrable (fun z : ℝ => B*z) (gaussianReal 0 1) := by
    simpa using (normal_pow_integrable 1).const_mul B
  have h2 := (normal_pow_integrable 2).const_mul C
  have h3 := (normal_pow_integrable 3).const_mul D
  have h4 := (normal_pow_integrable 4).const_mul E
  have hs4 := integral_add (((hc.add h1).add h2).add h3) h4
  have hs3 := integral_add ((hc.add h1).add h2) h3
  have hs2 := integral_add (hc.add h1) h2
  have hs1 := integral_add hc h1
  simp only [Pi.add_apply] at hs4 hs3 hs2 hs1
  have hB : (∫ z : ℝ, B*z ∂gaussianReal 0 1)=0 := by
    rw [integral_const_mul]
    simp
  rw [hs4,hs3,hs2,hs1,hB]
  simp [integral_const_mul,normal_second,normal_third,normal_fourth]
  <;> ring

/-- Quadratic Gaussian fluctuation is orthogonal to the constant and linear parts. -/
theorem hermite_risk (A B C : ℝ) :
    (∫ z : ℝ, (A+B*z+C*z^2)^2 ∂gaussianReal 0 1)=(A+C)^2+B^2+2*C^2 := by
  have hid : (fun z : ℝ => (A+B*z+C*z^2)^2)=
      fun z => A^2+(2*A*B)*z+(B^2+2*A*C)*z^2+(2*B*C)*z^3+C^2*z^4 := by funext z; ring
  rw [hid,integral_quartic]
  ring

/-- Actual Gaussian smoothing of every quadratic, including arbitrary coefficients. -/
theorem conditional_mean (p : Quad) (μ σ : ℝ) :
    (∫ z : ℝ, p.eval (μ+σ*z) ∂gaussianReal 0 1)=(p.smooth σ).eval μ := by
  have hid : (fun z : ℝ => p.eval (μ+σ*z))=
      fun z => (p.c0+p.c1*μ+p.c2*μ^2)+(σ*(p.c1+2*p.c2*μ))*z+
        (p.c2*σ^2)*z^2+0*z^3+0*z^4 := by funext z; dsimp [Quad.eval]; ring
  rw [hid,integral_quartic]
  dsimp [Quad.eval,Quad.smooth]
  ring

/-- No assumed moments: this is the exact conditional MSE under gaussianReal 0 1. -/
theorem conditional_risk (p : Quad) (μ T σ : ℝ) :
    (∫ z : ℝ, (p.eval (μ+σ*z)-T)^2 ∂gaussianReal 0 1)=
      ((p.smooth σ).eval μ-T)^2+σ^2*(p.slope μ)^2+2*σ^4*p.c2^2 := by
  have hid : (fun z : ℝ => (p.eval (μ+σ*z)-T)^2)=
      fun z => ((p.c0+p.c1*μ+p.c2*μ^2-T)+(σ*(p.c1+2*p.c2*μ))*z+
        (p.c2*σ^2)*z^2)^2 := by funext z; dsimp [Quad.eval]; ring
  rw [hid,hermite_risk]
  dsimp [Quad.eval,Quad.smooth,Quad.slope]
  ring

theorem mean_error_budget (p : Quad) (μ T σ : ℝ) :
    ((p.smooth σ).eval μ-T)^2 ≤
      (∫ z : ℝ, (p.eval (μ+σ*z)-T)^2 ∂gaussianReal 0 1) := by
  rw [conditional_risk]
  have h1 := mul_nonneg (sq_nonneg σ) (sq_nonneg (p.slope μ))
  have h2 : 0≤2*σ^4*p.c2^2 := by positivity
  linarith

theorem slope_budget (p : Quad) (μ T σ : ℝ) :
    σ^2*(p.slope μ)^2 ≤
      (∫ z : ℝ, (p.eval (μ+σ*z)-T)^2 ∂gaussianReal 0 1) := by
  rw [conditional_risk]
  have h2 : 0≤2*σ^4*p.c2^2 := by positivity
  nlinarith [sq_nonneg ((p.smooth σ).eval μ-T)]
end QuadraticReadout

#print axioms QuadraticReadout.eval_hasDerivAt
#print axioms QuadraticReadout.smooth_slope
#print axioms QuadraticReadout.normal_pow_integrable
#print axioms QuadraticReadout.normal_second
#print axioms QuadraticReadout.mgf_d1
#print axioms QuadraticReadout.mgf_d2
#print axioms QuadraticReadout.mgf_d3
#print axioms QuadraticReadout.mgf_d4
#print axioms QuadraticReadout.normal_third
#print axioms QuadraticReadout.normal_fourth
#print axioms QuadraticReadout.integral_quartic
#print axioms QuadraticReadout.hermite_risk
#print axioms QuadraticReadout.conditional_mean
#print axioms QuadraticReadout.conditional_risk
#print axioms QuadraticReadout.mean_error_budget
#print axioms QuadraticReadout.slope_budget
