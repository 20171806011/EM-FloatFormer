import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Gaussian differentiation for measurable decoders with linear growth.
No derivative of the decoder is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace M2GaussianScore

noncomputable abbrev γ := gaussianReal 0 1

theorem density_tilt (h x : ℝ) :
    gaussianPDFReal h 1 x = Real.exp (-h^2/2) * (gaussianPDFReal 0 1 x * Real.exp (h*x)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem translated_integral (f : ℝ → ℝ) (hf : Measurable f) (h : ℝ) :
    (∫ x, f (x+h) ∂γ) = Real.exp (-h^2/2) * ∫ x, f x*Real.exp (h*x) ∂γ := by
  have hm : γ.map (·+h) = gaussianReal h 1 := by
    simpa only [zero_add] using (gaussianReal_map_add_const (μ:=0) (v:=1) h)
  rw [← integral_map (μ:=γ) (φ:=(·+h)) (by fun_prop) hf.aestronglyMeasurable, hm,
    integral_gaussianReal_eq_integral_smul (f:=f) (v:=1) one_ne_zero,
    integral_gaussianReal_eq_integral_smul (f:=fun x => f x*Real.exp (h*x)) (v:=1) one_ne_zero,
    ← integral_const_mul]
  congr 1
  funext x
  rw [density_tilt]
  change _ * f x = _ * (_ * (f x * _))
  ring

private theorem local_bound {C x t val : ℝ} (hC : 0 ≤ C) (hv : |val| ≤ C*(1+|x|))
    (ht : |t| ≤ 1) :
    ‖val*(x*Real.exp (t*x))‖ ≤ C*(Real.exp (3*x)+Real.exp (-3*x)) := by
  have h1 : 1+|x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  have h2 : |x| ≤ Real.exp |x| := by linarith
  have ht' : t*x ≤ |x| := by
    calc
      t*x ≤ |t*x| := le_abs_self _
      _ = |t| *|x| := abs_mul _ _
      _ ≤ 1*|x| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = _ := one_mul _
  have ht'' := Real.exp_le_exp.mpr ht'
  have hc : Real.exp (3*|x|) ≤ Real.exp (3*x)+Real.exp (-3*x) := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-3*x)]
    · rw [abs_of_neg (lt_of_not_ge hx),show 3*(-x) = -3*x by ring]
      linarith [Real.exp_pos (3*x)]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (C*Real.exp |x|)*(Real.exp |x| * Real.exp |x|) := by
      gcongr
      exact hv.trans (mul_le_mul_of_nonneg_left h1 hC)
    _ = C*Real.exp (3*|x|) := by
      rw [show 3*|x| = |x|+(|x|+|x|) by ring, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hC

theorem tilted_derivative (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C*(1+|x|)) :
    HasDerivAt (fun t : ℝ => ∫ x, f x*Real.exp (t*x) ∂γ) (∫ x, x*f x ∂γ) 0 := by
  have hi : Integrable (fun x : ℝ => |x|) γ := (memLp_one_iff_integrable.mp
    (memLp_id_gaussianReal (μ:=0) (v:=1) 1)).abs
  have fi : Integrable f γ := by
    apply (((integrable_const (1:ℝ)).add hi).const_mul C).mono' hf.aestronglyMeasurable
    exact ae_of_all _ (fun x => by change ‖f x‖ ≤ C*(1+|x|); simpa only [Real.norm_eq_abs] using hb x)
  have bd : Integrable (fun x : ℝ => C*(Real.exp (3*x)+Real.exp (-3*x))) γ :=
    ((integrable_exp_mul_gaussianReal 3).add (integrable_exp_mul_gaussianReal (-3))).const_mul C
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=γ) (x₀:=(0:ℝ))
    (F:=fun (t x:ℝ) => f x*Real.exp (t*x)) (F':=fun (t x:ℝ) => f x*(x*Real.exp (t*x)))
    (bound:=fun x : ℝ => C*(Real.exp (3*x)+Real.exp (-3*x)))
    (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun _ => by fun_prop))
    (by simpa using fi) (by fun_prop)
    (ae_of_all _ (fun x t ht => local_bound hC (hb x) ((show |t| < 1 by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht).le)))
    bd (ae_of_all _ (fun x t _ => by
      convert (((hasDerivAt_id t).mul_const x).exp.const_mul (f x)) using 1 <;> simp [mul_comm]))
  simpa [mul_comm] using h.2

theorem unit_score (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C*(1+|x|)) :
    HasDerivAt (fun t : ℝ => ∫ x, f (x+t) ∂γ) (∫ x, x*f x ∂γ) 0 := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t^2/2)) 0 0 := by
    convert ((((hasDerivAt_id (0:ℝ)).pow 2).neg.div_const 2).exp) using 1 <;> norm_num
  have h := he.fun_mul (tilted_derivative f hf C hC hb)
  simpa only [translated_integral f hf, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, zero_mul, one_mul, zero_add] using h

theorem sensor_score (f : ℝ → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C*(1+|x|))
    (μ σ : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (fun y : ℝ => ∫ g, f (y+σ*g) ∂γ)
      ((∫ g, g*f (μ+σ*g) ∂γ)/σ) μ := by
  let F := fun g : ℝ => f (μ+σ*g)
  have hB (g:ℝ) : |F g| ≤ (C*(1+|μ|+|σ|))*(1+|g|) := by
    apply (hb _).trans
    have h := abs_add_le μ (σ*g)
    rw [abs_mul] at h
    have h' := mul_le_mul_of_nonneg_left (add_le_add_left h 1) hC
    nlinarith [mul_nonneg (mul_nonneg hC (abs_nonneg μ)) (abs_nonneg g),
      mul_nonneg hC (abs_nonneg g), mul_nonneg hC (abs_nonneg σ)]
  have h := unit_score F (by dsimp [F]; fun_prop) _ (by positivity) hB
  have hd : HasDerivAt (fun y : ℝ => (y-μ)/σ) (1/σ) μ :=
    ((hasDerivAt_id μ).sub_const μ).div_const σ
  have ht : (μ-μ)/σ = 0 := by simp
  rw [← ht] at h
  have hh := h.comp μ hd
  have hu : (fun t : ℝ => ∫ x, F (x+t) ∂γ) ∘ (fun y : ℝ => (y-μ)/σ) =
      fun y : ℝ => ∫ x, f (y+σ*x) ∂γ := by
    funext y
    change (∫ x, f (μ+σ*(x+(y-μ)/σ)) ∂γ) = _
    congr 1
    funext x
    congr 1
    field_simp
    ring
  rw [hu] at hh
  simpa [F, div_eq_mul_inv] using hh

#print axioms density_tilt
#print axioms translated_integral
#print axioms tilted_derivative
#print axioms unit_score
#print axioms sensor_score
end M2GaussianScore
