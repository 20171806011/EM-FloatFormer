import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace ContinuumRisk
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def overlapConstant : ℝ := 2*Real.exp (-8)/Real.sqrt (2*Real.pi)

theorem overlapConstant_pos : 0<overlapConstant := by
  unfold overlapConstant
  positivity

theorem weighted_squared {f g k d T T' : ℝ}
    (hf : k≤f) (hg : k≤g) (hk : 0≤k) :
    k*(T'-T)^2/2≤f*(d-T)^2+g*(d-T')^2 := by
  have h0 : (T'-T)^2/2≤(d-T)^2+(d-T')^2 := by
    nlinarith [sq_nonneg (2*d-T-T')]
  have h1 := mul_le_mul_of_nonneg_right hf (sq_nonneg (d-T))
  have h2 := mul_le_mul_of_nonneg_right hg (sq_nonneg (d-T'))
  have h3 := mul_le_mul_of_nonneg_left h0 hk
  nlinarith

/-- Actual Gaussian density, with variance sigma squared. -/
theorem gaussian_lower {m y σ : ℝ} (hσ : 0<σ) (hy : |y-m|≤4*σ) :
    Real.exp (-8)/(σ*Real.sqrt (2*Real.pi)) ≤
      gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y := by
  have hn : Real.sqrt (2*Real.pi*σ^2)=σ*Real.sqrt (2*Real.pi) := by
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_sq_eq_abs,
      abs_of_pos hσ]
    ring
  have hex : (-8:ℝ)≤-(y-m)^2/(2*σ^2) := by
    apply (le_div_iff₀ (by positivity : 0<2*σ^2)).mpr
    nlinarith [sq_abs (y-m), mul_nonneg (sub_nonneg.mpr hy)
      (show 0≤4*σ+|y-m| by positivity)]
  unfold gaussianPDFReal
  simp only [NNReal.coe_mk,hn]
  rw [div_eq_mul_inv]
  calc
    _ = (σ*Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-8) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)

/-- A variable radius retains the constant when endpoint action spread grows with precision. -/
theorem gaussian_lower_radius {m y σ B : ℝ} (hσ : 0<σ) (hB : 0≤B)
    (hy : |y-m|≤B*σ) :
    Real.exp (-(B^2)/2)/(σ*Real.sqrt (2*Real.pi)) ≤
      gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y := by
  have hn : Real.sqrt (2*Real.pi*σ^2)=σ*Real.sqrt (2*Real.pi) := by
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_sq_eq_abs,
      abs_of_pos hσ]
    ring
  have hs : (y-m)^2≤(B*σ)^2 := by
    nlinarith [sq_abs (y-m),mul_nonneg (sub_nonneg.mpr hy)
      (show 0≤B*σ+|y-m| by positivity)]
  have hex : -(B^2)/2≤-(y-m)^2/(2*σ^2) := by
    apply (le_div_iff₀ (by positivity : 0<2*σ^2)).mpr
    nlinarith
  unfold gaussianPDFReal
  simp only [NNReal.coe_mk,hn]
  rw [div_eq_mul_inv]
  calc
    _ = (σ*Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(B^2)/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)

/-- The same subdensity is dominated by both endpoint laws, with no fixed-action premise. -/
theorem common_subdensity {m m' y σ B : ℝ} (hσ : 0<σ) (hB : 1≤B)
    (hmean : |m'-m|≤(B-1)*σ) (hy : y∈Icc (m-σ) (m+σ)) :
    Real.exp (-(B^2)/2)/(σ*Real.sqrt (2*Real.pi))≤
      gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y ∧
    Real.exp (-(B^2)/2)/(σ*Real.sqrt (2*Real.pi))≤
      gaussianPDFReal m' ⟨σ^2,sq_nonneg σ⟩ y := by
  have hy0 : |y-m|≤σ := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  have hy1 : |y-m'|≤B*σ := by
    calc
      _ ≤ |y-m|+|m-m'| := abs_sub_le _ _ _
      _ ≤ B*σ := by rw [abs_sub_comm m m']; nlinarith
  exact ⟨gaussian_lower_radius hσ (by linarith) (by nlinarith),
    gaussian_lower_radius hσ (by linarith) hy1⟩

/-- A single observation interval is shared by BOTH actual Gaussian laws. -/
theorem gaussian_pair_pointwise {m m' y σ T T' d : ℝ}
    (hσ : 0<σ) (hmean : |m'-m|≤3*σ)
    (hy : y∈Icc (m-σ) (m+σ)) :
    Real.exp (-8)/(σ*Real.sqrt (2*Real.pi))*(T'-T)^2/2 ≤
      gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y*(d-T)^2 +
      gaussianPDFReal m' ⟨σ^2,sq_nonneg σ⟩ y*(d-T')^2 := by
  have hy0 : |y-m|≤σ := by rw [abs_le]; constructor <;> linarith [hy.1,hy.2]
  have hy1 : |y-m'|≤4*σ := by
    calc
      _ ≤ |y-m|+|m-m'| := abs_sub_le _ _ _
      _ ≤ 4*σ := by rw [abs_sub_comm m m']; linarith
  exact weighted_squared (gaussian_lower hσ (by linarith)) (gaussian_lower hσ hy1) (by positivity)

/-- Fully integrated two-Gaussian risk bound for any measurable/integrable reader.
Integrability is automatic for the clipped readers used in the written operational proof. -/
theorem gaussian_pair_integrated (g : ℝ→ℝ) {m m' σ T T' : ℝ}
    (hσ : 0<σ) (hmean : |m'-m|≤3*σ)
    (hf : Integrable (fun y => gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y*(g y-T)^2))
    (hf' : Integrable (fun y => gaussianPDFReal m' ⟨σ^2,sq_nonneg σ⟩ y*(g y-T')^2)) :
    overlapConstant*(T'-T)^2/2 ≤
      (∫ y, gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y*(g y-T)^2)+
      (∫ y, gaussianPDFReal m' ⟨σ^2,sq_nonneg σ⟩ y*(g y-T')^2) := by
  let f : ℝ→ℝ := fun y =>
    gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y*(g y-T)^2+
    gaussianPDFReal m' ⟨σ^2,sq_nonneg σ⟩ y*(g y-T')^2
  have hfi : Integrable f := hf.add hf'
  have hn : ∀ y, 0≤f y := by
    intro y
    exact add_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
      (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))
  have hi := setIntegral_ge_of_const_le (μ:=volume) (s:=Icc (m-σ) (m+σ))
    measurableSet_Icc (by simp : volume (Icc (m-σ) (m+σ))≠∞)
    (fun y hy => gaussian_pair_pointwise (d:=g y) hσ hmean hy) hfi.integrableOn
  have hv : volume.real (Icc (m-σ) (m+σ))=2*σ := by
    unfold Measure.real
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0≤m+σ-(m-σ))]
    ring
  rw [hv] at hi
  have hid : Real.exp (-8)/(σ*Real.sqrt (2*Real.pi))*(T'-T)^2/2*(2*σ)=
      overlapConstant*(T'-T)^2/2 := by
    unfold overlapConstant
    field_simp
    <;> ring
  rw [hid] at hi
  have hle := setIntegral_le_integral (s:=Icc (m-σ) (m+σ)) hfi (ae_of_all _ hn)
  have hsum : (∫ y, f y) =
      (∫ y, gaussianPDFReal m ⟨σ^2,sq_nonneg σ⟩ y*(g y-T)^2)+
      (∫ y, gaussianPDFReal m' ⟨σ^2,sq_nonneg σ⟩ y*(g y-T')^2) := integral_add hf hf'
  exact hsum ▸ hi.trans hle

/-- Endpoint band widths alone force a small area under the true nonlinear F. -/
theorem pair_gap_cost {κ σ d P : ℝ} (hκ : 0≤κ) (hσ : 0≤σ)
    (hd : σ/2≤|d|) (hp : κ*d^2/2≤P) : κ*σ^2/8≤P := by
  have hs : σ^2/4≤d^2 := by nlinarith [sq_abs d]
  have hh := mul_le_mul_of_nonneg_left hs hκ
  linarith
end ContinuumRisk

#print axioms ContinuumRisk.overlapConstant_pos
#print axioms ContinuumRisk.weighted_squared
#print axioms ContinuumRisk.gaussian_lower
#print axioms ContinuumRisk.gaussian_pair_pointwise
#print axioms ContinuumRisk.gaussian_pair_integrated
#print axioms ContinuumRisk.pair_gap_cost

#print axioms ContinuumRisk.gaussian_lower_radius
#print axioms ContinuumRisk.common_subdensity
