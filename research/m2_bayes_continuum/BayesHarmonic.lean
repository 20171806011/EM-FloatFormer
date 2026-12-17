import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonlinear posterior ratio and the derivative of an outer unit-Gaussian
smoothing of an arbitrary bounded measurable remainder. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace M2BayesHarmonic

/-- x and y are the real and imaginary parts of the tilted carrier. The
third input z is the real part of the centered curvature harmonic. -/
theorem ratio_remainder (d σ t x y z a b : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ σ)
    (ht : |t| ≤ 1) (ha : a ≤ 1/2) (hx : |x| ≤ a) (hy : |y| ≤ a)
    (hz : |z| ≤ b) :
    |(-d*σ*y-t*z)/(1+x)+d*σ*y| ≤ 2*(d*σ*a^2+b) := by
  have hlo : 1/2 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hp : 0 < 1+x := by linarith
  have eq : (-d*σ*y-t*z)/(1+x)+d*σ*y = (d*σ*y*x-t*z)/(1+x) := by
    field_simp
    ring
  rw [eq, abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  have hxy : |y| * |x| ≤ a*a := mul_le_mul hy hx (abs_nonneg _) ((abs_nonneg _).trans hy)
  have hprod : |d*σ*y*x| ≤ d*σ*a^2 := by
    simp only [abs_mul, abs_of_nonneg hd, abs_of_nonneg hs]
    nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hd hs)]
  have hz' : |t*z| ≤ b := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ht (abs_nonneg z)).trans (by simpa using hz)
  have hb : 0 ≤ d*σ*a^2+b := add_nonneg (by positivity) ((abs_nonneg _).trans hz)
  have ht' := abs_sub (d*σ*y*x) (t*z)
  nlinarith [mul_nonneg hb (show 0 ≤ 1+x-1/2 by linarith)]

noncomputable abbrev std := gaussianReal 0 1

private theorem density_tilt (u x : ℝ) :
    gaussianPDFReal u 1 x = gaussianPDFReal 0 1 x * Real.exp (u*x-u^2/2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem translate_as_tilt (f : ℝ → ℝ) (hf : Measurable f) (u : ℝ) :
    (∫ x, f (x+u) ∂std) = ∫ x, f x * Real.exp (u*x-u^2/2) ∂std := by
  have hm : std.map (· + u) = gaussianReal u 1 := by
    simpa [std] using (gaussianReal_map_add_const (μ := 0) (v := 1) u)
  calc
    _ = ∫ x, f x ∂gaussianReal u 1 := by
      rw [← hm, integral_map (by fun_prop) hf.aestronglyMeasurable]
    _ = _ := by
      rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero,
        integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul, density_tilt u]
      ring

private theorem envelope (u x : ℝ) (hu : |u| < 1) :
    |x-u| * Real.exp (u*x-u^2/2) ≤ Real.exp (2*x)+Real.exp (-2*x) := by
  have h₀ : u*x ≤ |x| := (le_abs_self _).trans (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hu.le (abs_nonneg _)).trans_eq (one_mul _))
  have h₁ : |x-u| ≤ |x|+1 := (abs_sub _ _).trans (by linarith)
  have h₂ : Real.exp (u*x-u^2/2) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have h₃ := mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp |x|) (Real.exp_pos |x|).le
  rw [← Real.exp_add] at h₄
  have h₅ : Real.exp (|x|+|x|) ≤ Real.exp (2*x)+Real.exp (-2*x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, ← two_mul]
      linarith [Real.exp_pos (-2*x)]
    · rw [abs_of_nonpos hx, show -x+-x = -2*x by ring]
      linarith [Real.exp_pos (2*x)]
  exact h₃.trans (h₄.trans h₅)

/-- Differentiation is on the sensor-mean argument. There is no continuity
assumption on f. The normalizing variance is one in this statement. -/
theorem smoothing_score (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ)
    (hb : ∀ x, |f x| ≤ B) :
    HasDerivAt (fun u : ℝ => ∫ x, f (x+u) ∂std) (∫ x, f x*x ∂std) 0 := by
  let F := fun (u x : ℝ) => f x*Real.exp (u*x-u^2/2)
  let F' := fun (u x : ℝ) => f x*((x-u)*Real.exp (u*x-u^2/2))
  let bound := fun x : ℝ => B*(Real.exp (2*x)+Real.exp (-2*x))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have bm : Integrable bound std := by
    exact ((integrable_exp_mul_gaussianReal 2).add (integrable_exp_mul_gaussianReal (-2))).const_mul _
  have base : Integrable f std :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)
  have bound' : ∀ᵐ x ∂std, ∀ u ∈ Metric.ball (0:ℝ) 1, ‖F' u x‖ ≤ bound x := by
    filter_upwards with x
    intro u hu
    simp only [Real.norm_eq_abs, F', abs_mul, abs_of_pos (Real.exp_pos _)]
    have hh := envelope u x (by simpa [Real.dist_eq] using hu)
    exact mul_le_mul (hb x) hh (by positivity) hB
  have diff : ∀ᵐ x ∂std, ∀ u ∈ Metric.ball (0:ℝ) 1, HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x
    intro u _
    have h : HasDerivAt (fun z : ℝ => z*x-z^2/2) (x-u) u := by
      convert (((hasDerivAt_id u).mul_const x).sub (((hasDerivAt_id u).pow 2).div_const 2)) using 1
      · funext z
        dsimp
      · dsimp
        ring
    convert h.exp.const_mul (f x) using 1
    dsimp [F,F']
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := std)
    (x₀ := (0:ℝ)) (Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ)<1))
    (F := F) (F' := F') (bound := bound)
    (Eventually.of_forall (fun u => by dsimp [F]; fun_prop))
    (by simpa [F] using base)
    (by dsimp [F']; fun_prop)
    bound' bm diff
  have he : (fun u : ℝ => ∫ x, f (x+u) ∂std) = (fun u => ∫ x, F u x ∂std) :=
    funext (translate_as_tilt f hf)
  rw [he]
  simpa [F'] using h.2

/-- On the physical sensor scale the derivative is the score integral / sigma. -/
theorem physical_score (f : ℝ → ℝ) (hf : Measurable f) (μ σ B : ℝ) (hs : σ ≠ 0)
    (hb : ∀ x, |f x| ≤ B) :
    HasDerivAt (fun y => ∫ x, f (y+σ*x) ∂std) ((∫ x, f (μ+σ*x)*x ∂std)/σ) μ := by
  let g := fun x => f (μ+σ*x)
  have h := smoothing_score g (hf.comp (by fun_prop)) B (fun x => hb _)
  have h' : HasDerivAt (fun y : ℝ => (y-μ)/σ) (1/σ) μ :=
    ((hasDerivAt_id μ).sub_const μ).div_const σ
  have p : (μ-μ)/σ = 0 := by simp
  rw [← p] at h
  have q := h.comp μ h'
  have he (y x : ℝ) : g (x+(y-μ)/σ) = f (y+σ*x) := by
    dsimp [g]
    congr 1
    field_simp
    ring
  change HasDerivAt (fun y => ∫ x, g (x+(y-μ)/σ) ∂std) (_*_) μ at q
  simpa only [he, mul_one_div, g] using q

theorem normal_abs_score : (∫ x : ℝ, |x| ∂std) ≤ 1 := by
  have gi : MemLp (fun g : ℝ => g) 2 std :=
    memLp_two_of_variance_ne_zero (by fun_prop) (by simp [std])
  have gm : (∫ g : ℝ, g^2 ∂std) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [std] using h
  have i1 : Integrable (fun x : ℝ => x) std := gi.integrable (by norm_num)
  have ir : Integrable (fun x : ℝ => 1+x^2) std := (integrable_const 1).add gi.integrable_sq
  have h := integral_mono (i1.abs.const_mul 2) ir (fun x => by
    change 2*|x| ≤ 1+x^2
    nlinarith [sq_nonneg (|x|-1), sq_abs x])
  change (∫ x, 2*|x| ∂std) ≤ (∫ x, 1+x^2 ∂std) at h
  rw [integral_const_mul, integral_add (integrable_const 1) gi.integrable_sq, integral_const, gm] at h
  simpa using (show (∫ x : ℝ, |x| ∂std) ≤ 1 by
    simp only [probReal_univ, one_smul] at h
    linarith)

theorem physical_remainder_bound (f : ℝ → ℝ) (hf : Measurable f) (μ σ B : ℝ) (hs : 0 < σ)
    (hb : ∀ x, |f x| ≤ B) :
    |deriv (fun y => ∫ x, f (y+σ*x) ∂std) μ| ≤ B/σ := by
  rw [(physical_score f hf μ σ B hs.ne' hb).deriv, abs_div, abs_of_pos hs]
  apply div_le_div_of_nonneg_right _ hs.le
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb μ)
  have gi : MemLp (fun g : ℝ => g) 2 std :=
    memLp_two_of_variance_ne_zero (by fun_prop) (by simp [std])
  have h1 : Integrable (fun x : ℝ => x) std := gi.integrable (by norm_num)
  have bound : Integrable (fun x : ℝ => B*|x|) std := h1.abs.const_mul _
  have point (x : ℝ) : |f (μ+σ*x)*x| ≤ B*|x| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg x)
  have hi : Integrable (fun x => |f (μ+σ*x)*x|) std := by
    apply bound.mono' (by fun_prop)
    filter_upwards with x
    simpa [Real.norm_eq_abs] using point x
  refine abs_integral_le_integral_abs.trans ((integral_mono hi bound point).trans ?_)
  rw [integral_const_mul]
  simpa using mul_le_mul_of_nonneg_left normal_abs_score hB

#print axioms ratio_remainder
#print axioms translate_as_tilt
#print axioms smoothing_score
#print axioms physical_score
#print axioms normal_abs_score
#print axioms physical_remainder_bound
end M2BayesHarmonic
