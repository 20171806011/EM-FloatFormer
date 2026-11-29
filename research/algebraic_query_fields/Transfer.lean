import AField
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace QueryTransfer
open MeasureTheory
noncomputable section

theorem target_perturbation (z F t q r : ℝ) (hr : 0≤r)
    (hF : |F|≤3) (ht : |t-q|≤r/8) :
    |(z-t*F)-(z-q*F)|≤3*r/8 := by
  have hid : (z-t*F)-(z-q*F)=-(t-q)*F := by ring
  rw [hid,abs_mul,abs_neg]
  have h:=mul_le_mul ht hF (abs_nonneg F) (by positivity : 0≤r/8)
  nlinarith

theorem perturbed_square (f g C : ℝ) (hC : 0≤C) (hg : |g|≤C) :
    (f+g)^2≤2*f^2+2*C^2 := by
  have hg' := abs_le.mp hg
  have hsq : g^2≤C^2 := by nlinarith
  nlinarith [sq_nonneg (f-g)]

/-- Actual expectation inequality for any probability space, not a finite proxy. -/
theorem risk_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ) (r : ℝ)
    (hr : 0≤r) (hf : Integrable (fun ω => (f ω)^2) μ)
    (hfg : Integrable (fun ω => (f ω+g ω)^2) μ)
    (hg : ∀ ω, |g ω|≤3*r/8)
    (hE : (∫ ω, (f ω)^2 ∂μ)≤5*r^2/16) :
    (∫ ω, (f ω+g ω)^2 ∂μ)≤29*r^2/32 := by
  have hd : Integrable (fun ω => 2*(f ω)^2+2*(3*r/8)^2) μ :=
    (hf.const_mul 2).add (integrable_const _)
  have hm := integral_mono hfg hd (fun ω => perturbed_square (f ω) (g ω) (3*r/8) (by positivity) (hg ω))
  rw [integral_add (hf.const_mul 2) (integrable_const _),integral_const_mul] at hm
  simp only [integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at hm
  nlinarith

theorem risk_strict (r : ℝ) (hr : 0<r) : (29:ℝ)*r^2/32<r^2 := by nlinarith [sq_pos_of_pos hr]

/-- The cost identity does not include the number of nearby questions. -/
theorem quotient_rate (lr logU logP logD degree C : ℝ) :
    -(3/2:ℝ)*(lr/2)+2*(lr/2+logU+logP-lr)+degree*logD+C =
      (7/8:ℝ)*(-2*lr)+2*logU+2*logP+degree*logD+C := by ring
end
end QueryTransfer
#print axioms QueryTransfer.target_perturbation
#print axioms QueryTransfer.perturbed_square
#print axioms QueryTransfer.risk_transfer
#print axioms QueryTransfer.risk_strict
#print axioms QueryTransfer.quotient_rate
