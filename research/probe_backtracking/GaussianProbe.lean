import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

noncomputable section
namespace ProbeGaussian
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- Actual Gaussian upper tail, from its integral MGF and Chernoff inequality. -/
theorem gaussian_upper_tail (v : ℝ≥0) (hv : 0 < v) (a : ℝ) (ha : 0≤a) :
    (gaussianReal 0 v).real {x : ℝ | a≤x} ≤ exp (-a^2/(2*(v:ℝ))) := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have ht : 0≤a/(v:ℝ) := div_nonneg ha hv'.le
  have hh := measure_ge_le_exp_mul_mgf (μ:=gaussianReal 0 v) (X:=fun x : ℝ => x)
    a ht (integrable_exp_mul_gaussianReal (a/(v:ℝ)))
  rw [mgf_fun_id_gaussianReal] at hh
  simp only [zero_mul,zero_add] at hh
  rw [← exp_add] at hh
  have he : -(a/(v:ℝ))*a+(v:ℝ)*(a/(v:ℝ))^2/2 = -a^2/(2*(v:ℝ)) := by
    field_simp
    <;> ring
  simpa only [he] using hh

/-- A deliberately simple rational batch certificate. -/
theorem exp_neg_four_le : exp (-4:ℝ) ≤ 1/16 := by
  have h : (2:ℝ)≤exp 1 := by convert add_one_le_exp (1:ℝ) using 1 <;> norm_num
  have hpow : (16:ℝ)≤(exp 1)^4 := by nlinarith [sq_nonneg (exp 1-2),sq_nonneg ((exp 1)^2-4)]
  have he : exp (4:ℝ)=(exp 1)^4 := by rw [← exp_nat_mul]; norm_num
  rw [←he] at hpow
  rw [exp_neg]
  simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) hpow

/-- A batch variance <=1/32 makes a half-unit one-sided error <=1/16. -/
theorem half_unit_batch_tail (v : ℝ≥0) (hv : 0<v) (hsmall : (v:ℝ)≤1/32) :
    (gaussianReal 0 v).real {x : ℝ | (1/2:ℝ)≤x} ≤ 1/16 := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have he : -((1/2:ℝ)^2)/(2*(v:ℝ))≤-4 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(v:ℝ))).mpr
    nlinarith
  exact (gaussian_upper_tail v hv (1/2) (by norm_num)).trans
    ((exp_le_exp.mpr he).trans exp_neg_four_le)

/-- Pointwise affinity of the actual two Gaussian densities. -/
theorem gaussian_affinity_density (a b x : ℝ) (v : ℝ≥0) (hv : v≠0) :
    sqrt (gaussianPDFReal a v x * gaussianPDFReal b v x) =
      exp (-(a-b)^2/(8*(v:ℝ))) * gaussianPDFReal ((a+b)/2) v x := by
  let c : ℝ := (sqrt (2*Real.pi*(v:ℝ)))⁻¹
  have hc : 0≤c := by dsimp [c]; positivity
  have hv' : (v:ℝ)≠0 := by exact_mod_cast hv
  have he : ((-(x-a)^2/(2*(v:ℝ)))+(-(x-b)^2/(2*(v:ℝ))))/2 =
      -(a-b)^2/(8*(v:ℝ)) + -(x-(a+b)/2)^2/(2*(v:ℝ)) := by
    field_simp
    <;> ring
  change sqrt ((c*exp (-(x-a)^2/(2*(v:ℝ))))*(c*exp (-(x-b)^2/(2*(v:ℝ))))) = _
  have hp : (c*exp (-(x-a)^2/(2*(v:ℝ))))*(c*exp (-(x-b)^2/(2*(v:ℝ)))) =
      c^2*exp ((-(x-a)^2/(2*(v:ℝ)))+(-(x-b)^2/(2*(v:ℝ)))) := by rw [exp_add];ring
  rw [hp, sqrt_mul (sq_nonneg _), sqrt_sq hc, ←exp_half, he, exp_add]
  simp only [gaussianPDFReal]
  dsimp [c]
  ring

/-- Full real-line Gaussian overlap integral; no finite observation cutoff. -/
theorem gaussian_affinity_integral (a b : ℝ) (v : ℝ≥0) (hv : v≠0) :
    (∫x : ℝ,sqrt (gaussianPDFReal a v x * gaussianPDFReal b v x)) =
      exp (-(a-b)^2/(8*(v:ℝ))) := by
  simp_rw [gaussian_affinity_density a b _ v hv]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one _ hv,mul_one]

/-- Every legal probe has means in [-1,1], so this affinity floor is uniform. -/
theorem bounded_mean_affinity (a b : ℝ) (v : ℝ≥0) (hv : 0<v)
    (ha : |a|≤1) (hb : |b|≤1) :
    exp (-1/(2*(v:ℝ))) ≤ ∫x : ℝ,sqrt (gaussianPDFReal a v x * gaussianPDFReal b v x) := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  rw [gaussian_affinity_integral a b v (ne_of_gt hv)]
  apply exp_le_exp.mpr
  have hab : |a-b|≤2 := (abs_sub a b).trans (by linarith)
  have hs : (a-b)^2≤4 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hab
    nlinarith [sq_nonneg (a-b)]
  have he : (-1/(2*(v:ℝ))) = -4/(8*(v:ℝ)) := by ring
  rw [he]
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<8*(v:ℝ))).mpr (by linarith)

end ProbeGaussian
#print axioms ProbeGaussian.gaussian_upper_tail
#print axioms ProbeGaussian.exp_neg_four_le
#print axioms ProbeGaussian.half_unit_batch_tail
#print axioms ProbeGaussian.gaussian_affinity_density
#print axioms ProbeGaussian.gaussian_affinity_integral
#print axioms ProbeGaussian.bounded_mean_affinity
