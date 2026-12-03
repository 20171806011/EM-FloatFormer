module
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace M3Gaussian

/-- Likelihood of the observation under mean b relative to mean a. -/
noncomputable def ratio (a b : ℝ) (v : ℝ≥0) (x : ℝ) : ℝ :=
  exp (((x-a)^2 - (x-b)^2) / (2*(v:ℝ)))

theorem density_shift (a b x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal a v x * ratio a b v x = gaussianPDFReal b v x := by
  unfold gaussianPDFReal ratio
  rw [mul_assoc, ← exp_add]
  congr 2
  ring

theorem density_second_moment (a b x : ℝ) (v : ℝ≥0) :
    gaussianPDFReal a v x * ratio a b v x ^ 2 =
      exp ((b-a)^2 / v) * gaussianPDFReal (2*b-a) v x := by
  unfold gaussianPDFReal ratio
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  by_cases hz : (v : ℝ) = 0
  · simp [hz]
  · field_simp
    <;> ring

theorem gaussian_shift_integral (f : ℝ → ℝ) (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, f x ∂gaussianReal b v = ∫ x, ratio a b v x * f x ∂gaussianReal a v := by
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by simp only [smul_eq_mul, ← mul_assoc, density_shift]

theorem second_moment (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, ratio a b v x ^ 2 ∂gaussianReal a v = exp ((b-a)^2 / v) := by
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul, density_second_moment, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ hv, mul_one]

private theorem ratio_sq_integrable (a b : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun x ↦ ratio a b v x ^ 2) (gaussianReal a v) := by
  exact Integrable.of_integral_ne_zero (by rw [second_moment a b hv]; exact (exp_pos _).ne')

/-- Weighted Cauchy--Schwarz, with the exact Gaussian second moment. -/
theorem midpoint (f : ℝ → ℝ) (a b R : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (hR : 0 < R)
    (hi : Integrable (fun x ↦ f x ^ 2) (gaussianReal a v))
    (hM : ∫ x, f x ^ 2 ∂gaussianReal a v ≤ R ^ 2) :
    |∫ x, f x ∂gaussianReal b v| ≤ R * exp ((b-a)^2 / (2*(v:ℝ))) := by
  let H := exp ((b-a)^2 / (2*(v:ℝ)))
  have hH : 0 < H := exp_pos _
  have hH2 : exp ((b-a)^2 / v) = H^2 := by
    dsimp [H]
    rw [← exp_nat_mul]
    congr 1
    have hz : (v:ℝ) ≠ 0 := by exact_mod_cast hv
    field_simp
    <;> ring
  have h2 : Integrable (fun x ↦ ratio a b v x ^ 2) (gaussianReal a v) :=
    ratio_sq_integrable a b hv
  have h := integral_mono_of_nonneg (μ := gaussianReal a v)
    (f := fun x ↦ (2*R*H) * |ratio a b v x * f x|)
    (ae_of_all _ fun x ↦ mul_nonneg (by positivity) (abs_nonneg _))
    ((hi.const_mul (H^2)).add (h2.const_mul (R^2)))
    (ae_of_all _ fun x ↦ by
      change (2*R*H) * |ratio a b v x * f x| ≤ H^2 * f x ^ 2 + R^2 * ratio a b v x ^ 2
      rw [abs_mul, abs_of_pos (show 0 < ratio a b v x from exp_pos _), ← sq_abs (f x)]
      nlinarith [sq_nonneg (H*|f x| - R*ratio a b v x)])
  simp only [Pi.add_apply, integral_add (hi.const_mul _) (h2.const_mul _),
    integral_const_mul, second_moment a b hv, hH2] at h
  rw [gaussian_shift_integral f a b hv]
  apply abs_integral_le_integral_abs.trans
  apply le_of_mul_le_mul_left (a := 2*R*H) _ (by positivity)
  calc
    _ ≤ H^2 * (∫ x, f x ^ 2 ∂gaussianReal a v) + R^2 * H^2 := h
    _ ≤ H^2 * R^2 + R^2 * H^2 := by gcongr
    _ = _ := by change _ = 2*R*H*(R*H); ring

/-- A clipped (hence integrable) reader compared to its target at a physical mean. -/
theorem reader_midpoint (g : ℝ → ℝ) (a b target R D : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hR : 0 < R) (hg : Integrable g (gaussianReal b v))
    (hi : Integrable (fun x ↦ (g x-target)^2) (gaussianReal a v))
    (hrisk : ∫ x, (g x-target)^2 ∂gaussianReal a v ≤ R^2)
    (hgap : (b-a)^2 ≤ D^2 * (v:ℝ)) :
    |(∫ x, g x ∂gaussianReal b v) - target| ≤ R * exp (D^2/2) := by
  have h := midpoint (fun x ↦ g x-target) a b R hv hR hi hrisk
  rw [integral_sub hg (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hR.le
  apply exp_le_exp.mpr
  have hp : 0 < (v:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*v)).mpr
  linarith

#print axioms density_shift
#print axioms density_second_moment
#print axioms gaussian_shift_integral
#print axioms second_moment
#print axioms midpoint
#print axioms reader_midpoint
end M3Gaussian
