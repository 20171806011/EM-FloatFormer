import GaussianBins
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! An L¹ characteristic-function estimate controls the measure of a real
sublevel set. A centered auxiliary Gaussian provides a positive majorant. -/
namespace M6.SmallBallFourier
open MeasureTheory ProbabilityTheory Set Complex
open scoped NNReal
noncomputable section

def wave (t x : ℝ) : ℂ := Complex.exp (↑(t*x) * Complex.I)

@[simp] theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def characteristic {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (t : ℝ) :=
  ∫ x, wave t (f x) ∂μ

theorem small_ball {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) {e : ℝ} (he : 0 < e)
    (spec : Integrable (fun t => ‖characteristic μ f t‖)) :
    μ.real {x | |f x| ≤ e} ≤ 2*e*(∫ t, ‖characteristic μ f t‖) := by
  let b : ℝ≥0 := ⟨(e⁻¹)^2, by positivity⟩
  have hb : b ≠ 0 := by
    intro hb
    have hz := congrArg NNReal.toReal hb
    change (e⁻¹)^2 = 0 at hz
    exact (pow_ne_zero _ (inv_ne_zero he.ne')) hz
  let γ := gaussianReal 0 b
  let S := {x | |f x| ≤ e}
  have hs : MeasurableSet S := measurableSet_le hf.norm measurable_const
  have hg (x : X) : (charFun γ (f x)).re = Real.exp (-((b:ℝ)*(f x)^2)/2) := by
    rw [charFun_gaussianReal]
    simp only [ofReal_zero, mul_zero, zero_mul, zero_sub]
    rw [show -(↑(b:ℝ) * (↑(f x):ℂ)^2 / 2) = ((-((b:ℝ)*(f x)^2)/2 : ℝ):ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hpoint (x : X) : S.indicator (fun _ => (1/2:ℝ)) x ≤ (charFun γ (f x)).re := by
    rw [hg]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      change |f x| ≤ e at hx
      have hsq : (f x)^2 ≤ e^2 := sq_le_sq.mpr (by simpa [abs_of_pos he] using hx)
      have hscale : (b:ℝ)*e^2 = 1 := by change (e⁻¹)^2*e^2=1; field_simp
      have h := mul_le_mul_of_nonneg_left hsq b.coe_nonneg
      linarith [Real.add_one_le_exp (-((b:ℝ)*(f x)^2)/2)]
    · rw [indicator_of_notMem hx]; positivity
  have hfi : Integrable (fun x => charFun γ (f x)) μ :=
    (integrable_const (1:ℝ)).mono' ((stronglyMeasurable_charFun.measurable.comp hf).aestronglyMeasurable)
      (Filter.Eventually.of_forall (fun x => norm_charFun_le_one _))
  have integrals := integral_mono ((integrable_const (1/2:ℝ)).indicator hs) hfi.re hpoint
  rw [integral_indicator_const _ hs, smul_eq_mul, integral_re hfi] at integrals
  have swappable : Integrable (Function.uncurry (fun x t => wave t (f x))) (μ.prod γ) := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold Function.uncurry wave
      fun_prop
    · exact Filter.Eventually.of_forall (fun _ => (norm_wave ..).le)
  have hchar (x : X) : charFun γ (f x) = ∫ t, wave t (f x) ∂γ := by
    rw [charFun_apply_real]
    congr 1
    funext t
    simp [wave, mul_comm (f x : ℂ) (t : ℂ)]
  simp_rw [hchar] at integrals
  rw [integral_integral_swap swappable] at integrals
  change μ.real S * (1/2) ≤ (∫ t, characteristic μ f t ∂γ).re at integrals
  have peak : (Real.sqrt (2*Real.pi*(b:ℝ)))⁻¹ ≤ e := by
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.one_le_pi_div_two]
    have hroot : e⁻¹ ≤ Real.sqrt (2*Real.pi*(b:ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      change (b:ℝ) ≤ 2*Real.pi*b
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hπ b.coe_nonneg
    simpa [inv_inv] using inv_anti₀ (inv_pos.mpr he) hroot
  have hint : (∫ t, ‖characteristic μ f t‖ ∂γ) ≤ e*(∫ t, ‖characteristic μ f t‖) := by
    rw [integral_gaussianReal_eq_integral_smul hb, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (spec.const_mul e) ?_
    · exact Filter.Eventually.of_forall (fun t => mul_nonneg (gaussianPDFReal_nonneg ..) (norm_nonneg _))
    · exact Filter.Eventually.of_forall (fun t => mul_le_mul_of_nonneg_right
        ((GaussianBins.pdf_le_peak 0 b t).trans peak) (norm_nonneg _))
  have hnorm := norm_integral_le_integral_norm (μ := γ) (characteristic μ f)
  have hre := Complex.re_le_norm (∫ t, characteristic μ f t ∂γ)
  change μ.real S ≤ _
  linarith

#print axioms small_ball
end
end M6.SmallBallFourier

