module
public import ModuloExact
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Sharp sign-testing limits for a known radius. The threshold in standard
deviations is half the difference of the noiseless means divided by sigma. -/
@[expose] public section
noncomputable section
namespace M5.ModuloExact
open ProbabilityTheory MeasureTheory Set Filter
open scoped ENNReal Topology

def tailIndicator (t : ℝ) : ℝ → ℝ≥0∞ := (Ici t).indicator (fun _ ↦ 1)

theorem tail_integral (t : ℝ) :
    (∫⁻ z, tailIndicator t z ∂gaussianReal 0 1) = normalTail t := by
  simp [tailIndicator, normalTail, lintegral_indicator measurableSet_Ici]

theorem tail_continuous : Continuous normalTail := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hm (r : ℝ) : Measurable (tailIndicator r) := measurable_const.indicator measurableSet_Ici
  have bound (r z : ℝ) : tailIndicator r z ≤ 1 := by
    by_cases hz : z ∈ Ici r <;> simp [tailIndicator, hz]
  have : NullSingletonClass (gaussianReal (0:ℝ) 1) := nullSingletonClass_gaussianReal (by norm_num)
  have aene : ∀ᵐ z ∂gaussianReal 0 1, z ≠ t := by rw [ae_iff]; simp
  have hpt : ∀ᵐ z ∂gaussianReal 0 1, Tendsto (fun r ↦ tailIndicator r z)
      (𝓝 t) (𝓝 (tailIndicator t z)) := by
    filter_upwards [aene] with z hz
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with small | large
    · filter_upwards [lt_mem_nhds small] with r hr
      simp [tailIndicator, show z ∉ Ici t from not_le.mpr small,
        show z ∉ Ici r from not_le.mpr hr]
    · filter_upwards [gt_mem_nhds large] with r hr
      simp [tailIndicator, show z ∈ Ici t from large.le, show z ∈ Ici r from hr.le]
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := tailIndicator) (f := tailIndicator t) (l := 𝓝 t) (fun _ ↦ 1)
    (.of_forall hm) (.of_forall fun r ↦ ae_of_all _ (bound r)) (by simp) hpt
  unfold ContinuousAt
  simpa only [tail_integral] using h

theorem tail_atTop : Tendsto normalTail atTop (𝓝 0) := by
  have hpt (z : ℝ) : Tendsto (fun t ↦ tailIndicator t z) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop z] with t ht
    simp [tailIndicator, show z ∉ Ici t from not_le.mpr ht]
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := gaussianReal 0 1)
    (F := tailIndicator) (f := fun _ ↦ 0) (l := atTop) (fun _ ↦ 1)
    (.of_forall fun _ ↦ measurable_const.indicator measurableSet_Ici)
    (.of_forall fun t ↦ ae_of_all _ fun z ↦ by
      by_cases hz : z ∈ Ici t <;> simp [tailIndicator, hz]) (by simp) (ae_of_all _ hpt)
  simpa only [tail_integral, lintegral_zero] using h

theorem tail_zero : normalTail 0 = ENNReal.ofReal (1/2) := by
  let μ := gaussianReal (0:ℝ) 1
  have : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  have hneg : μ.map (fun z : ℝ ↦ -z) = μ := by simpa [μ] using
    (gaussianReal_map_neg (μ := 0) (v := 1))
  have symm : μ (Iic (0:ℝ)) = μ (Ici 0) := by
    calc
      _ = (μ.map (fun z : ℝ ↦ -z)) (Iic 0) := by rw [hneg]
      _ = μ (Ici 0) := by rw [Measure.map_apply (by fun_prop) measurableSet_Iic]; congr 1; ext z; simp
  have hsum := measure_add_measure_compl (μ := μ) (measurableSet_Ici (a := (0:ℝ)))
  rw [compl_Ici, measure_congr (Iio_ae_eq_Iic (μ := μ)), symm, measure_univ] at hsum
  have hv := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hv
  change μ (Ici 0) = _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by norm_num)]
  linarith

theorem finite_sign_regime {ι : Type*} {L : Filter ι} {ratio : ι → ℝ} {r : ℝ}
    (h : Tendsto ratio L (𝓝 r)) :
    Tendsto (fun i ↦ normalTail (ratio i)) L (𝓝 (normalTail r)) :=
  (tail_continuous.tendsto r).comp h

theorem collapsing_sign_regime {ι : Type*} {L : Filter ι} {ratio : ι → ℝ}
    (h : Tendsto ratio L (𝓝 0)) :
    Tendsto (fun i ↦ normalTail (ratio i)) L (𝓝 (ENNReal.ofReal (1/2))) := by
  rw [← tail_zero]
  exact finite_sign_regime h

theorem diverging_sign_regime {ι : Type*} {L : Filter ι} {ratio : ι → ℝ}
    (h : Tendsto ratio L atTop) :
    Tendsto (fun i ↦ normalTail (ratio i)) L (𝓝 0) := tail_atTop.comp h

#print axioms tail_integral
#print axioms tail_continuous
#print axioms tail_atTop
#print axioms tail_zero
#print axioms finite_sign_regime
#print axioms collapsing_sign_regime
#print axioms diverging_sign_regime
end M5.ModuloExact
