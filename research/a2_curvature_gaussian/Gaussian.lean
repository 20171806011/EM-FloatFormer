import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Checked analytic kernels for a single fresh Gaussian observation. The
all-code bound and the remaining regimes are described in GAUSSIAN_STAGE.md. -/
set_option maxHeartbeats 20000
namespace A2Gaussian
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Actual standard-normal second moment, from Mathlib's Gaussian measure. -/
theorem normal_second_moment : (∫ n : ℝ, n^2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

/-- Conditional on the source, error and noise coefficient are constants.
The cross term vanishes because the noise is a fresh centered Gaussian. -/
theorem conditional_mse (e c σ : ℝ) :
    (∫ n : ℝ, (e+c*σ*n)^2 ∂gaussianReal 0 1) = e^2 + σ^2*c^2 := by
  have hi : Integrable (fun n : ℝ => n) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)
  have hsq : Integrable (fun n : ℝ => n^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hid : (fun n : ℝ => (e+c*σ*n)^2) =
      fun n => e^2 + (2*e*c*σ)*n + (σ^2*c^2)*n^2 := by funext n; ring
  have hconst : Integrable (fun _ : ℝ => e^2) (gaussianReal 0 1) := integrable_const _
  have hlin : Integrable (fun n : ℝ => (2*e*c*σ)*n) (gaussianReal 0 1) := hi.const_mul _
  have hquad : Integrable (fun n : ℝ => (σ^2*c^2)*n^2) (gaussianReal 0 1) := hsq.const_mul _
  have hsum : Integrable (fun n : ℝ => e^2+(2*e*c*σ)*n) (gaussianReal 0 1) := hconst.add hlin
  rw [hid, integral_add hsum hquad, integral_add hconst hlin]
  simp [integral_const_mul, normal_second_moment]
  rw [integral_const_mul]
  simp

/-- The risk decomposition as an iterated expectation under the exact source
law followed by independent standard Gaussian noise. -/
theorem risk_decomposition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (e c : Ω → ℝ) (σ : ℝ)
    (he : Integrable (fun ω => (e ω)^2) μ)
    (hc : Integrable (fun ω => (c ω)^2) μ) :
    (∫ ω, (∫ n : ℝ, (e ω+c ω*σ*n)^2 ∂gaussianReal 0 1) ∂μ) =
      (∫ ω, (e ω)^2 ∂μ) + σ^2*(∫ ω, (c ω)^2 ∂μ) := by
  simp_rw [conditional_mse]
  rw [integral_add he (hc.const_mul _), integral_const_mul]

/-- A sufficient small-noise budget, separate from the exact risk identity. -/
theorem small_noise_budget {detRisk coeffRisk σ r : ℝ}
    (hd : detRisk ≤ r^2/4) (hc : coeffRisk ≤ 9) (hn : σ^2 ≤ r^2/36) :
    detRisk+σ^2*coeffRisk ≤ r^2/2 := by
  have h := mul_le_mul_of_nonneg_left hc (sq_nonneg σ)
  nlinarith

/-- For this unshrunk tangent decoder the noise contribution is at least σ²;
this is a property of this decoder, not an information-theoretic noise floor. -/
theorem tangent_noise_cost {e c σ : ℝ} (hc : 1 ≤ c) :
    σ^2 ≤ (∫ n : ℝ, (e+c*σ*n)^2 ∂gaussianReal 0 1) := by
  rw [conditional_mse]
  have hcsq : 1 ≤ c^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcsq (sq_nonneg σ), sq_nonneg e]

/-- Quantizing the two target coordinates bypasses the noisy observation.
This holds pointwise for every t in the continuous interval. -/
theorem ignore_sensor_error {z zq f fq t r : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hz : |zq-z| ≤ r/2) (hf : |fq-f| ≤ r/2) :
    |(zq-t*fq)-(z-t*f)| ≤ r := by
  have h : (zq-t*fq)-(z-t*f) = (zq-z)-t*(fq-f) := by ring
  rw [h]
  calc
    _ ≤ |zq-z|+|t*(fq-f)| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (zq-z) 0 (t*(fq-f)))
    _ ≤ r/2+r/2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have hm := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (fq-f))
      nlinarith
    _ = r := by ring

/-- Uniform Gaussian density envelope, parameterized by variance. -/
theorem gaussian_pdf_bound (m x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal m v x ≤ (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ := by
  unfold gaussianPDFReal
  have hn : -(x-m)^2 / (2*(v:ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have he : Real.exp (-(x-m)^2/(2*(v:ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr hn
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he
    (inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi*(v:ℝ))))

/-- Integrating out the continuous nuisance v costs only 1/σ, not 1/σ².
The estimate is uniform over both means, hence over all action gaps. -/
theorem likelihood_overlap (m₀ m₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal m₀ v x * gaussianPDFReal m₁ v x)) ≤
      ENNReal.ofReal (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ := by
  calc
    _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal
        ((Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ * gaussianPDFReal m₀ v x) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left
        (gaussian_pdf_bound m₁ x v) (gaussianPDFReal_nonneg m₀ v x)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_gaussianPDFReal_eq_one m₀ hv,
        mul_one, ENNReal.ofReal_inv_of_pos (by positivity)]

/-- Genuine continuous (s,z) area, for arbitrary uniformly expanding demand.
This is the target-area kernel in the noisy all-code converse. -/
theorem demand_band_area (G : ℝ → ℝ) (hexpand : ∀ x y, |x-y| ≤ |G x-G y|)
    (f g q : ℝ) (hq : 0 ≤ q) :
    (volume.prod volume) {p : ℝ × ℝ | |p.2-f| ≤ q ∧ |p.2-G p.1-g| ≤ q} ≤
      ENNReal.ofReal (8*q^2) := by
  let S : Set ℝ := {s | |f-g-G s| ≤ 2*q}
  have hs : volume S ≤ ENNReal.ofReal (4*q) := by
    apply (Real.volume_le_diam S).trans
    apply EMetric.diam_le
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    apply (hexpand x y).trans
    change |f-g-G x| ≤ 2*q at hx
    change |f-g-G y| ≤ 2*q at hy
    obtain ⟨hxl,hxu⟩ := abs_le.mp hx
    obtain ⟨hyl,hyu⟩ := abs_le.mp hy
    apply abs_le.mpr
    constructor <;> linarith
  have hsub : {p : ℝ × ℝ | |p.2-f| ≤ q ∧ |p.2-G p.1-g| ≤ q} ⊆
      S ×ˢ Icc (f-q) (f+q) := by
    intro p hp
    obtain ⟨h₀l,h₀u⟩ := abs_le.mp hp.1
    obtain ⟨h₁l,h₁u⟩ := abs_le.mp hp.2
    constructor
    · change |f-g-G p.1| ≤ 2*q
      apply abs_le.mpr
      constructor <;> linarith
    · constructor <;> linarith
  calc
    _ ≤ (volume.prod volume) (S ×ˢ Icc (f-q) (f+q)) := measure_mono hsub
    _ = volume S * ENNReal.ofReal (2*q) := by
      rw [Measure.prod_prod, Real.volume_Icc]
      congr 2
      ring
    _ ≤ ENNReal.ofReal (4*q) * ENNReal.ofReal (2*q) := mul_le_mul_right' hs _
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Algebraic risk-capacity threshold implied by an incidence mass bound. -/
theorem noisy_cover_budget {N C q σ : ℝ} (hσ : 0 < σ)
    (hcover : (1/2:ℝ) ≤ N*(C*q^2/σ)) : σ/2 ≤ N*C*q^2 := by
  have h := mul_le_mul_of_nonneg_right hcover hσ.le
  have he : N*(C*q^2/σ)*σ = N*C*q^2 := by field_simp
  rw [he] at h
  nlinarith
end A2Gaussian

#print axioms A2Gaussian.normal_second_moment
#print axioms A2Gaussian.conditional_mse
#print axioms A2Gaussian.risk_decomposition
#print axioms A2Gaussian.small_noise_budget
#print axioms A2Gaussian.tangent_noise_cost
#print axioms A2Gaussian.ignore_sensor_error
#print axioms A2Gaussian.gaussian_pdf_bound
#print axioms A2Gaussian.likelihood_overlap
#print axioms A2Gaussian.demand_band_area
#print axioms A2Gaussian.noisy_cover_budget
