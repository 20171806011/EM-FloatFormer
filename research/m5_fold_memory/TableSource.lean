import TableConverse
import ModuloExact

/-! Tonelli and the Gaussian location/scale formula connect the likelihood
converses to the original experiment which samples T and the noise independently. -/
noncomputable section
namespace M5.TableSource
open MeasureTheory ProbabilityTheory Set M5.GaussianFold
open scoped ENNReal

theorem normal_pdf (j y : ℝ) {s : ℝ} (hs : 0 < s) :
    gaussianPDFReal j (M5.ModuloExact.variance s) y = phi ((y-j)/s)/s := by
  have hvar : (M5.ModuloExact.variance s : ℝ) = s^2 := rfl
  simp only [gaussianPDFReal, hvar, phi]
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_sq hs.le]
  have he : -(y-j)^2/(2*s^2) = -(1/2:ℝ)*((y-j)/s)^2 := by
    simp only [div_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he, mul_inv_rev]
  ring

theorem source_likelihood (j : ℝ) {s : ℝ} (hs : 0 < s)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t in Icc (0:ℝ) 1, ∫⁻ z, f (t,j+t+s*z) ∂gaussianReal 0 1) =
      ∫⁻ y, ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (phi ((y-(j+t))/s)/s) * f (t,y) := by
  let F := fun t y : ℝ => ENNReal.ofReal (phi ((y-(j+t))/s)/s) * f (t,y)
  have hv : M5.ModuloExact.variance s ≠ 0 := by
    intro h
    have h' : s^2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have ht (t : ℝ) : (∫⁻ z, f (t,j+t+s*z) ∂gaussianReal 0 1) = ∫⁻ y, F t y := by
    have hm : Measurable (fun y => f (t,y)) := hf.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ z, f (t,s*z+(j+t)) ∂gaussianReal 0 1 := by simp_rw [add_comm (j+t)]
      _ = ∫⁻ y, f (t,y) ∂gaussianReal (j+t) (M5.ModuloExact.variance s) := by
        rw [← M5.ModuloExact.affine_standard_normal, lintegral_map hm (by fun_prop)]
      _ = _ := by
        rw [gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _
          (measurable_gaussianPDF _ _) hm]
        apply lintegral_congr
        intro y
        simp only [F, Pi.mul_apply, gaussianPDF, normal_pdf _ _ hs]
  simp_rw [ht]
  apply lintegral_lintegral_swap
  change AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (phi ((p.2-(j+p.1))/s)/s)*f p) _
  have hj : Measurable (fun _ : ℝ × ℝ => j) := measurable_const
  exact ((((phi_continuous.measurable.comp
    ((measurable_snd.sub (hj.add measurable_fst)).div_const s)).div_const s).ennreal_ofReal).mul
      hf).aemeasurable

#print axioms normal_pdf
#print axioms source_likelihood
end M5.TableSource
