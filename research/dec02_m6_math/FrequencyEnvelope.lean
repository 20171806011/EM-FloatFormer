import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Integrating the three frequency ranges gives the square root of the number
of bins. Indicators retain the endpoints and avoid a singularity at zero. -/
namespace M6.FrequencyEnvelope
open MeasureTheory Set
noncomputable section

def positivePart (J x : ℝ) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun t : ℝ => t ^ (-2:ℝ)) x +
  (Ioc (1:ℝ) J).indicator (fun t : ℝ => t ^ (-(1/2):ℝ)) x +
  (Ioi J).indicator (fun t : ℝ => J * t ^ (-(3/2):ℝ)) x

def profile (J x : ℝ) : ℝ :=
  (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ)) x + positivePart J x + positivePart J (-x)

private theorem parts {J : ℝ} (hJ : 1 ≤ J) :
    Integrable (positivePart J) ∧ (∫ x, positivePart J x) ≤ 1+4*Real.sqrt J := by
  have hp : 0 < J := by linarith
  have h₁ := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) zero_lt_one
  have con : ContinuousOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Icc 1 J) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (by linarith [ht.1]))
  have h₂ : IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Ioc 1 J) :=
    con.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₃ := (integrableOn_Ioi_rpow_of_lt (a := (-(3/2):ℝ)) (by norm_num) hp).const_mul J
  have i₁ := (integrable_indicator_iff measurableSet_Ioi).mpr h₁
  have i₂ := (integrable_indicator_iff measurableSet_Ioc).mpr h₂
  have i₃ := (integrable_indicator_iff measurableSet_Ioi).mpr h₃
  have mid : (∫ x in Ioc (1:ℝ) J, x ^ (-(1/2):ℝ)) = (Real.sqrt J-1)*2 := by
    rw [← intervalIntegral.integral_of_le hJ, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.sqrt_eq_rpow]
    ring
  have tail : (∫ x in Ioi J, J * x ^ (-(3/2):ℝ)) = 2*Real.sqrt J := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hp]
    norm_num
    rw [Real.rpow_neg hp.le, ← Real.sqrt_eq_rpow]
    have hs := Real.sq_sqrt hp.le
    have hn := (Real.sqrt_pos.mpr hp).ne'
    field_simp
    nlinarith
  refine ⟨(i₁.add i₂).add i₃,?_⟩
  unfold positivePart
  rw [integral_add (i₁.add i₂) i₃, integral_add i₁ i₂,
    integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi, mid, tail, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num
  linarith

theorem profile_integral {J : ℝ} (hJ : 1 ≤ J) :
    Integrable (profile J) ∧ (∫ t, profile J t) ≤ 12*Real.sqrt J := by
  obtain ⟨hi,hb⟩ := parts hJ
  have reflect : Integrable (fun x => positivePart J (-x)) := by
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding |>.mpr hi
  have low : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hs : 1 ≤ Real.sqrt J := by simpa using Real.sqrt_le_sqrt hJ
  refine ⟨(low.add hi).add reflect,?_⟩
  unfold profile
  rw [integral_add (low.add hi) reflect, integral_add low hi, integral_indicator_const 1 measurableSet_Icc,
    integral_neg_eq_self, Real.volume_real_Icc_of_le (by norm_num)]
  simp only [smul_eq_mul, mul_one]
  linarith

theorem profile_symm (J x : ℝ) : profile J (-x) = profile J x := by
  have eq : -x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Icc (-1:ℝ) 1 := by simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [profile, neg_neg, indicator_apply, eq]
  ring

theorem profile_low {J x : ℝ} (hJ : 1 ≤ J) (hx : |x| ≤ 1) : profile J x = 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  simp [profile, positivePart, Set.indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨hl,hr⟩),
    Set.indicator_of_notMem (show x ∉ Ioi (1:ℝ) from not_lt.mpr hr),
    Set.indicator_of_notMem (show x ∉ Ioi J from not_lt.mpr (hr.trans hJ)),
    Set.indicator_of_notMem (show -x ∉ Ioi (1:ℝ) from not_lt.mpr (by linarith)),
    Set.indicator_of_notMem (show -x ∉ Ioi J from not_lt.mpr (by linarith)),
    Set.indicator_of_notMem (show x ∉ Ioc (1:ℝ) J from fun h => (not_lt.mpr hr) h.1),
    Set.indicator_of_notMem (show -x ∉ Ioc (1:ℝ) J from fun h => by linarith [h.1])]

#print axioms profile_integral
#print axioms profile_low
end
end M6.FrequencyEnvelope

