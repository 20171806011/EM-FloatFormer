import Assembly
import Mathlib.Analysis.Complex.Exponential

/-! Density envelope for an M2 source segment. -/
open MeasureTheory Set
open scoped ENNReal
namespace Dec02.Assembly

/-- Density in coordinates (s,v,z) after restricting to a segment of
probability p. The support of exp(s) and the unit z-density are explicit. -/
noncomputable def segmentDensity (segment : Set ℝ) (fV : ℝ → ℝ) (p : ℝ)
    (x : State) : ℝ≥0∞ := by
  classical
  exact if x 0 ∈ segment ∧ Real.exp (x 0) ∈ Icc 1 2 ∧ x 2 ∈ Icc 0 1
    then ENNReal.ofReal (Real.exp (x 0) * fV (x 1) / p) else 0

theorem m2_segment_dominated (segment : Set ℝ) (fV : ℝ → ℝ) {p M : ℝ}
    (hp : 0 < p) (hM : 0 ≤ M) (hv : ∀ v, fV v ≤ M) :
    volume.withDensity (segmentDensity segment fV p) ≤
      ENNReal.ofReal (2*M/p) • volume := by
  apply dominated_of_density
  apply Filter.Eventually.of_forall
  intro x
  unfold segmentDensity
  split_ifs with h
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hp.le
    exact (mul_le_mul_of_nonneg_left (hv _) (Real.exp_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h.2.1.2 hM)
  · exact zero_le _

#print axioms m2_segment_dominated
end Dec02.Assembly
