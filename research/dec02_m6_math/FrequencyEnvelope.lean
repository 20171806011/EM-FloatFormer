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
  let a := (Ioi (1:ℝ)).indicator (fun t : ℝ => t ^ (-2:ℝ))
  let b := (Ioc (1:ℝ) J).indicator (fun t : ℝ => t ^ (-(1/2):ℝ))
  let c := (Ioi J).indicator (fun t : ℝ => J * t ^ (-(3/2):ℝ))
  have hp : 0 < J := by linarith
  have h₁ := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) zero_lt_one
  have con : ContinuousOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Icc 1 J) :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (by change t ≠ 0; linarith [ht.1]))
  have h₂ : IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Ioc 1 J) :=
    con.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₃ := (integrableOn_Ioi_rpow_of_lt (a := (-(3/2):ℝ)) (by norm_num) hp).const_mul J
  have i₁ : Integrable a := (integrable_indicator_iff measurableSet_Ioi).mpr h₁
  have i₂ : Integrable b := (integrable_indicator_iff measurableSet_Ioc).mpr h₂
  have i₃ : Integrable c := (integrable_indicator_iff measurableSet_Ioi).mpr h₃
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
  change (∫ x, (a+b) x + c x) ≤ _
  rw [integral_add (i₁.add i₂) i₃]
  change ((∫ x, a x + b x) + ∫ x, c x) ≤ _
  rw [integral_add i₁ i₂]
  dsimp only [a,b,c]
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi, mid, tail, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num
  linarith

theorem profile_integral {J : ℝ} (hJ : 1 ≤ J) :
    Integrable (profile J) ∧ (∫ t, profile J t) ≤ 12*Real.sqrt J := by
  obtain ⟨hi,hb⟩ := parts hJ
  have reflect : Integrable (fun x => positivePart J (-x)) := by
    exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have low : Integrable ((Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hs : 1 ≤ Real.sqrt J := by simpa using Real.sqrt_le_sqrt hJ
  refine ⟨(low.add hi).add reflect,?_⟩
  let a := (Icc (-1:ℝ) 1).indicator (fun _ => (1:ℝ))
  change (∫ x, (a + positivePart J) x + positivePart J (-x)) ≤ _
  rw [integral_add (low.add hi) reflect]
  change ((∫ x, a x + positivePart J x) + ∫ x, positivePart J (-x)) ≤ _
  rw [integral_add low hi]
  dsimp only [a]
  rw [integral_indicator_const 1 measurableSet_Icc,
    integral_neg_eq_self, Real.volume_real_Icc_of_le (by norm_num)]
  simp only [smul_eq_mul, mul_one]
  linarith

theorem profile_symm (J x : ℝ) : profile J (-x) = profile J x := by
  have eq : -x ∈ Icc (-1:ℝ) 1 ↔ x ∈ Icc (-1:ℝ) 1 := by simp only [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp only [profile, neg_neg, indicator_apply, eq]
  ring

theorem profile_low {J x : ℝ} (hJ : 1 ≤ J) (hx : |x| ≤ 1) : profile J x = 1 := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have z (y : ℝ) (hy : y ≤ 1) : positivePart J y = 0 := by
    have h₁ : ¬ 1 < y := not_lt.mpr hy
    have h₂ : ¬ J < y := not_lt.mpr (hy.trans hJ)
    simp only [positivePart, indicator_apply, mem_Ioi, mem_Ioc, h₁, h₂, false_and,
      ite_false, add_zero]
  rw [profile, z x hr, z (-x) (by linarith), indicator_of_mem (show x ∈ Icc (-1:ℝ) 1 from ⟨hl,hr⟩)]
  norm_num

#print axioms profile_integral
#print axioms profile_low

private theorem profile_pos {J t : ℝ} (ht : 1 < t) (hJ : 1 ≤ J) :
    profile J t = t ^ (-2:ℝ) +
      (if t ≤ J then t ^ (-(1/2):ℝ) else J * t ^ (-(3/2):ℝ)) := by
  have neg : ¬ 1 < -t := by linarith
  have negJ : ¬ J < -t := by linarith
  have outside : t ∉ Icc (-1:ℝ) 1 := fun h => (not_le.mpr ht) h.2
  rw [profile, indicator_of_notMem outside, zero_add]
  by_cases hj : t ≤ J
  · simp [positivePart, indicator_apply, ht, hj, not_lt.mpr hj, neg, negJ]
  · simp [positivePart, indicator_apply, ht, hj, lt_of_not_ge hj, neg, negJ]

private theorem profile_abs (J x : ℝ) : profile J x = profile J |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, profile_symm]

theorem profile_mid {J x : ℝ} (hx : 1 < |x|) (hj : |x| ≤ J) :
    profile J x = 1/|x|^2 + 1/Real.sqrt |x| := by
  rw [profile_abs, profile_pos hx (hx.le.trans hj), ite_eq_left hj]
  rw [Real.rpow_neg (abs_nonneg x), Real.rpow_neg (abs_nonneg x), ← Real.sqrt_eq_rpow]
  norm_num [one_div]

theorem profile_high {J x : ℝ} (hJ : 1 ≤ J) (hx : J < |x|) :
    profile J x = 1/|x|^2 + J/(|x|*Real.sqrt |x|) := by
  rw [profile_abs, profile_pos (hJ.trans_lt hx) hJ, ite_eq_right (not_le.mpr hx)]
  have hp : 0 < |x| := lt_trans zero_lt_one (hJ.trans_lt hx)
  rw [Real.rpow_neg (abs_nonneg x), Real.rpow_neg (abs_nonneg x),
    show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  norm_num [div_eq_mul_inv]

#print axioms profile_mid
#print axioms profile_high
end
end M6.FrequencyEnvelope

