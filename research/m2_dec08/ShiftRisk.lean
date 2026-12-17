import BinCode
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Gaussian shift of a bounded measurable real residual. We use the
Lebesgue densities of three true Gaussian measures. Completing the square
with the unknown shifted mean as coefficient gives the sharp factor. -/
open MeasureTheory ProbabilityTheory
namespace M2Shift

theorem density_square (h x : ℝ) :
    (gaussianPDFReal h 1 x)^2 =
      Real.exp (h^2) * gaussianPDFReal 0 1 x * gaussianPDFReal (2*h) 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  let a := -(x-h)^2/2
  let b := -x^2/2
  let c := -(x-2*h)^2/2
  let k := (Real.sqrt (2*Real.pi))⁻¹
  change (k * Real.exp a)^2 =
    Real.exp (h^2) * (k * Real.exp b) * (k * Real.exp c)
  have he : Real.exp a * Real.exp a = Real.exp (h^2) * (Real.exp b * Real.exp c) := by
    rw [← Real.exp_add a a, ← Real.exp_add b c, ← Real.exp_add]
    congr 1
    dsimp [a,b,c]
    ring
  calc
    _ = k^2 * (Real.exp a * Real.exp a) := by ring
    _ = _ := by rw [he]; ring

theorem density_young (h x z m : ℝ) :
    (2*m) * (gaussianPDFReal h 1 x * z) ≤
      Real.exp (h^2) * (gaussianPDFReal 0 1 x * z^2) +
      m^2 * gaussianPDFReal (2*h) 1 x := by
  let k := Real.exp (h^2)
  let p := gaussianPDFReal 0 1 x
  let q := gaussianPDFReal h 1 x
  let t := gaussianPDFReal (2*h) 1 x
  have hid : q^2 = k*p*t := density_square h x
  have hp : 0 < k*p := mul_pos (Real.exp_pos _) (gaussianPDFReal_pos _ _ _ one_ne_zero)
  change 2*m*(q*z) ≤ k*(p*z^2)+m^2*t
  apply (mul_le_mul_iff_right₀ hp).mp
  have hsq := sq_nonneg (k*p*z-m*q)
  nlinarith only [hsq, show m^2*q^2 = m^2*(k*p*t) from congrArg (m^2 * ·) hid]

/-- Bounded measurable signed residual, with variance one and shifted mean h. -/
theorem shifted_risk (h : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, f x ∂gaussianReal h 1)^2 ≤
    Real.exp (h^2) * ∫ x, (f x)^2 ∂gaussianReal 0 1 := by
  let m := ∫ x, gaussianPDFReal h 1 x * f x
  have hi : Integrable (fun x => gaussianPDFReal h 1 x * f x) :=
    (integrable_gaussianPDFReal h 1).mul_bdd (c := B) hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)
  have h2 : Integrable (fun x => gaussianPDFReal 0 1 x * (f x)^2) := by
    apply (integrable_gaussianPDFReal 0 1).mul_bdd (c := B^2) (hf.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  let k := Real.exp (h^2)
  let A : ℝ → ℝ := fun x => gaussianPDFReal h 1 x * f x
  let B0 : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * (f x)^2
  let C : ℝ → ℝ := gaussianPDFReal (2*h) 1
  have hA : Integrable A := hi
  have hB : Integrable B0 := h2
  have hC : Integrable C := integrable_gaussianPDFReal (2*h) 1
  have hL : Integrable (fun x => (2*m)*A x) := hA.const_mul _
  have hR₁ : Integrable (fun x => k*B0 x) := hB.const_mul _
  have hR₂ : Integrable (fun x => m^2*C x) := hC.const_mul _
  have hR : Integrable (fun x => k*B0 x + m^2*C x) := hR₁.add hR₂
  have hpt (x : ℝ) : (2*m)*A x ≤ k*B0 x + m^2*C x := density_young h x (f x) m
  have hh : (∫ x, (2*m)*A x) ≤ ∫ x, k*B0 x + m^2*C x := integral_mono hL hR hpt
  have hc : (∫ x, C x) = 1 := integral_gaussianPDFReal_eq_one (2*h) one_ne_zero
  rw [integral_add hR₁ hR₂,
    integral_const_mul, integral_const_mul, integral_const_mul, hc, mul_one] at hh
  rw [integral_gaussianReal_eq_integral_smul (f := f) (μ := h) (v := 1) one_ne_zero,
      integral_gaussianReal_eq_integral_smul (f := fun x => (f x)^2) (μ := 0) (v := 1) one_ne_zero]
  change m^2 ≤ Real.exp (h^2) * ∫ x, gaussianPDFReal 0 1 x * (f x)^2
  change (2*m)*m ≤ Real.exp (h^2) * (∫ x, gaussianPDFReal 0 1 x * (f x)^2) + m^2 at hh
  nlinarith only [hh]

/-- In the coordinates of one actual standardized observation, f is the
physical residual evaluated at true-mean plus sigma times its argument. -/
theorem translated_risk (h : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    (∫ x, f (x+h) ∂gaussianReal 0 1)^2 ≤
       Real.exp (h^2) * ∫ x, (f x)^2 ∂gaussianReal 0 1 := by
  have he : (∫ x, f (x+h) ∂gaussianReal 0 1) = ∫ x, f x ∂gaussianReal h 1 := by
    have hm : (gaussianReal 0 1).map (· + h) = gaussianReal h 1 := by
      simpa only [zero_add] using (gaussianReal_map_add_const (μ := 0) (v := 1) h)
    rw [← hm, integral_map (by fun_prop) hf.aestronglyMeasurable]
  rw [he]
  exact shifted_risk h f hf B hb

/-- Physical form: the first integral evaluates the decoder at sensor
mean mu+sigma*h, while the loss on the right is at the original mean. -/
theorem readout_shift_risk (mu sigma h target : ℝ)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
    (target - ∫ x, g (mu+sigma*h+sigma*x) ∂gaussianReal 0 1)^2 ≤
      Real.exp (h^2) * ∫ x, (target-g (mu+sigma*x))^2 ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ := fun x => target-g (mu+sigma*x)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have bound (x : ℝ) : |f x| ≤ |target|+B := by
    dsimp [f]
    exact (abs_sub _ _).trans (add_le_add_right (hb _) _)
  have hx := translated_risk h f hf (|target|+B) bound
  have hobs : Measurable (fun x : ℝ => g (mu+sigma*h+sigma*x)) := by fun_prop
  have hi : Integrable (fun x : ℝ => g (mu+sigma*h+sigma*x)) (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hobs.aestronglyMeasurable B
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb (mu+sigma*h+sigma*x))))
  have he (x : ℝ) : f (x+h) = target - g (mu+sigma*h+sigma*x) := by
    dsimp [f]; rw [show mu+sigma*(x+h) = mu+sigma*h+sigma*x by ring]
  simp only [he, integral_sub (integrable_const target) hi, integral_const,
    probReal_univ, one_smul] at hx
  exact hx

/-- The actual encoder bin has a shift of at most half a noise unit.
This specializes the true Gaussian readout inequality to the reference
q_k used in the residual word. -/
theorem rounded_sensor_risk (mu sigma target : ℝ) (hs : sigma ≠ 0)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ x, |g x| ≤ B) :
    (target - ∫ x, g ((M2BinCode.nearest (mu/sigma) : ℝ)*sigma+sigma*x)
      ∂gaussianReal 0 1)^2 ≤
      2 * ∫ x, (target-g (mu+sigma*x))^2 ∂gaussianReal 0 1 := by
  let h : ℝ := (M2BinCode.nearest (mu/sigma) : ℝ) - mu/sigma
  have hr : |h| ≤ 1/2 := M2BinCode.nearest_error (mu/sigma)
  have hsq : h^2 ≤ 1/4 := by
    obtain ⟨hl, hh⟩ := abs_le.mp hr
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/2-h) (by linarith : 0 ≤ h+1/2)]
  have ha := Real.add_one_le_exp (-(h^2))
  rw [Real.exp_neg] at ha
  have hx := mul_le_mul_of_nonneg_right ha (Real.exp_pos (h^2)).le
  have hc : Real.exp (h^2) ≤ 2 := by
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hx
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1/4-h^2) (Real.exp_pos (h^2)).le]
  have he : mu+sigma*h = (M2BinCode.nearest (mu/sigma) : ℝ)*sigma := by
    dsimp [h]
    field_simp
    ring
  have hshift := readout_shift_risk mu sigma h target g hg B hb
  rw [he] at hshift
  exact hshift.trans (mul_le_mul_of_nonneg_right hc (integral_nonneg (fun _ => sq_nonneg _)))

#print axioms rounded_sensor_risk
#print axioms readout_shift_risk
#print axioms density_square
#print axioms density_young
#print axioms shifted_risk
#print axioms translated_risk
end M2Shift
