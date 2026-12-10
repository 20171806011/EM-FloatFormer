import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace M2AffineChart
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def a (c k t : ℝ) := k*t+c

theorem action_measurable (c k : ℝ) : Measurable (a c k) :=
  (measurable_const_mul k).add_const c

/-- Actual pushforward density for a signed affine action, not just a formal
Jacobian symbol. Both positive and negative slope are allowed. -/
theorem action_density (c k : ℝ) (hk : k ≠ 0) :
    Measure.map (a c k) volume = ENNReal.ofReal |k⁻¹| • (volume : Measure ℝ) := by
  let h := fun y : ℝ => y+c
  have hh : MeasurePreserving h volume volume := measurePreserving_add_right volume c
  change Measure.map (h ∘ (k * ·)) volume = _
  rw [← Measure.map_map hh.measurable (measurable_const_mul k),
    Real.map_volume_mul_left hk, Measure.map_smul _ hh.aemeasurable, hh.map_eq]

/-- Branch law with arbitrary measurable selected image, including disconnected
winning regions. The preimage will be within the original open interval when
the selected action set is itself contained in that interval's image. -/
theorem restricted_action_density (c k : ℝ) (hk : k ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    Measure.map (a c k) ((volume : Measure ℝ).restrict (a c k ⁻¹' S)) =
      ENNReal.ofReal |k⁻¹| • ((volume : Measure ℝ).restrict S) := by
  rw [← Measure.restrict_map (action_measurable c k) hS, action_density c k hk,
    Measure.restrict_smul]

theorem preimage_volume (c k : ℝ) (hk : k ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    volume (a c k ⁻¹' S) = ENNReal.ofReal |k⁻¹| * volume S := by
  rw [← Measure.map_apply (action_measurable c k) hS, action_density c k hk]
  rfl

/-- Integrating the original slope over a kept time set pays exactly the
Lebesgue measure of its retained action image. -/
theorem retained_action_volume (c k : ℝ) (hk : k ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal |k| * (volume (a c k ⁻¹' S)) = volume S := by
  rw [preimage_volume c k hk hS, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg k),
    ← abs_mul, mul_inv_cancel₀ hk, abs_one, ENNReal.ofReal_one, one_mul]

theorem no_double_count {n : ℕ} (S : Fin n → Set ℝ) (hmeas : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j))) (hbox : ∀ i, S i ⊆ Icc 0 1) :
    ∑ i, volume (S i) ≤ (1:ℝ≥0∞) := by
  calc
    (∑ i, volume (S i)) = ∑' i : Fin n, volume (S i) := (tsum_fintype _).symm
    _ = volume (⋃ i, S i) := (measure_iUnion hdisj hmeas).symm
    _ ≤ volume (Icc (0:ℝ) 1) := measure_mono (iUnion_subset hbox)
    _ = 1 := by rw [Real.volume_Icc]; norm_num

/-- In different ordered branches, closeness of the two times forces
closeness to an intervening boundary. -/
theorem first_near_knot {t u c δ : ℝ} (hbetween : (t ≤ c ∧ c ≤ u) ∨ (u ≤ c ∧ c ≤ t))
    (hclose : |t-u| < δ) : |t-c| < δ := by
  have ht := abs_lt.mp hclose
  apply abs_lt.mpr
  rcases hbetween with h|h
  · constructor <;> linarith [h.1,h.2,ht.1,ht.2]
  · constructor <;> linarith [h.1,h.2,ht.1,ht.2]

/-- Uniform first query mass near any of n partition boundaries. -/
theorem boundary_volume {n : ℕ} (c : Fin n → ℝ) (δ : ℝ) :
    volume (⋃ i, Ioo (c i-δ) (c i+δ)) ≤ (n:ℝ≥0∞)*ENNReal.ofReal (2*δ) := by
  calc
    _ ≤ ∑ i, (volume : Measure ℝ) (Ioo (c i-δ) (c i+δ)) := measure_iUnion_fintype_le _ _
    _ = _ := by
      simp_rw [Real.volume_Ioo, show ∀ i, c i+δ-(c i-δ)=2*δ by intro i; ring]
      simp [nsmul_eq_mul]

end
end M2AffineChart
#print axioms M2AffineChart.action_measurable
#print axioms M2AffineChart.action_density
#print axioms M2AffineChart.restricted_action_density
#print axioms M2AffineChart.preimage_volume
#print axioms M2AffineChart.retained_action_volume
#print axioms M2AffineChart.no_double_count
#print axioms M2AffineChart.first_near_knot
#print axioms M2AffineChart.boundary_volume
