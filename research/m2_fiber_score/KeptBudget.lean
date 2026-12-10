import PieceBudget
import AffineChart
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

namespace M2KeptBudget
open MeasureTheory Set
open scoped ENNReal

/-- A retained (not necessarily contiguous) time chart has variation at most
one if the action values have only one kept preimage. -/
theorem retained_variation {n : ℕ} (S : Fin n → Set ℝ) (c k : Fin n → ℝ)
    (hK : ∀ i, k i ≠ 0) (hmeas : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j))) (hbox : ∀ i, S i ⊆ Icc 0 1) :
    ∑ i, ENNReal.ofReal |k i| * volume (M2AffineChart.a (c i) (k i) ⁻¹' S i) ≤ 1 := by
  simp_rw [M2AffineChart.retained_action_volume _ _ (hK _) (hmeas _)]
  exact M2AffineChart.no_double_count S hmeas hdisj hbox

/-- On the actual retained query measure, positive |slope| may be arbitrarily
large. Its integral (rather than its pointwise value) controls the risk floor. -/
theorem retained_reciprocal {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (k : α → ℝ) (hk : ∀ᵐ a ∂μ, 0 < k a)
    (hi : Integrable k μ) (hi' : Integrable (fun a => (k a)⁻¹^2) μ)
    (hcap : (∫ a, k a ∂μ) ≤ 1) :
    3*μ.real univ-2 ≤ ∫ a, (k a)⁻¹^2 ∂μ := by
  have h2 : Integrable (fun a => (2:ℝ)*k a) μ := hi.const_mul _
  have h3 : Integrable (fun _ : α => (3:ℝ)) μ := integrable_const _
  have h := integral_mono_ae (h3.sub h2) hi' (hk.mono fun _ h => M2PieceBudget.global_tangent h)
  change (∫ a, (3:ℝ)-2*k a ∂μ) ≤ _ at h
  rw [integral_sub h3 h2, integral_const, integral_const_mul, smul_eq_mul] at h
  linarith

theorem mass_floor {anchor mass noise : ℝ} (hn : 0 ≤ anchor)
    (h : 3*(1-mass)-2 ≤ noise) :
    anchor*(1-3*mass) ≤ anchor*noise := by
  exact mul_le_mul_of_nonneg_left (by linarith) hn

end M2KeptBudget
#print axioms M2KeptBudget.retained_variation
#print axioms M2KeptBudget.retained_reciprocal
#print axioms M2KeptBudget.mass_floor
