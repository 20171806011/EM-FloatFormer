import PackingBudget
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! An actual finite measure, e.g. the source law restricted to retained
states. Its total mass need not be one or bounded below. -/
open MeasureTheory Set
namespace M2PackingRisk

theorem retained_mass_cube {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : X → ℝ) (he : Measurable e) (hi : Integrable (fun x => (e x)^2) μ)
    {a R : ℝ} (ha : 0 ≤ a) (hR : (∫ x, (e x)^2 ∂μ) ≤ R)
    (sublevel : ∀ u : ℝ, 0 < u → μ.real {x | |e x| ≤ u} ≤ a*u) :
    (μ.real univ)^3 ≤ 8*a^2*R := by
  have nonneg : 0 ≤ ∫ x, (e x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  apply M2PackingBudget.cube measureReal_nonneg ha (nonneg.trans hR)
  intro u hu
  let good := {x | |e x| ≤ u}
  have hg : MeasurableSet good := measurableSet_le (continuous_abs.measurable.comp he) measurable_const
  have cover : goodᶜ ⊆ {x | u^2 ≤ (e x)^2} := by
    intro x hx
    have hx' : u < |e x| := lt_of_not_ge hx
    have bound := mul_self_le_mul_self hu.le hx'.le
    change u^2 ≤ (e x)^2
    simpa only [← sq, sq_abs] using bound
  have tail := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (ae_of_all _ (fun x => sq_nonneg (e x))) hi (u^2)
  have tail' := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) cover)
    (sq_nonneg u)).trans (tail.trans hR)
  have kept := mul_le_mul_of_nonneg_right (sublevel u hu) (sq_nonneg u)
  have mass := measureReal_add_measureReal_compl (μ := μ) hg
  change μ.real good*u^2 ≤ _ at kept
  rw [← mass, add_mul]
  nlinarith

#print axioms retained_mass_cube
end M2PackingRisk
