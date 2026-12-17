import AssemblyColor
import AssemblyScreen
import AssemblyPrior

/-! Source-specific composition of the local M2 estimates. -/
open MeasureTheory Set
open scoped BigOperators
namespace Dec02.Assembly

/-- The conditional segment prior, pointwise triangular count, per-state
energy estimate and two-ended dyadic collision implication yield an explicit
message lower bound independent of the number J of available scales. -/
theorem m2_from_local_estimates {P N I J B : ℕ} (hP : 0 < P)
    (μ : Measure State) [IsProbabilityMeasure μ] (segment : Set ℝ) (fV : ℝ → ℝ)
    {p Mv : ℝ} (hp : 0 < p) (hMv : 0 < Mv) (hv : ∀ v, fV v ≤ Mv)
    (prior : μ = volume.withDensity (segmentDensity segment fV p))
    (E : Fin P → Set State) (bad : Fin P → State → List (Fin J))
    (riskMass : State → ℝ) (riskInt : Integrable riskMass μ)
    (risk : (∫ x, riskMass x ∂μ) ≤ 1) {r W C K A b ℓ : ℝ}
    (hr : 0 < r) (hW : 0 < W) (hC : 0 < C) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hb : b ≤ 1)
    (G : LocalGeometry P N I J E bad (W*r)) (both : bothBad G)
    (meas : ∀ t, MeasurableSet (E t)) (measRet : ∀ t, MeasurableSet (retained E bad B t))
    (measBad : ∀ t j, MeasurableSet {x | j ∈ bad t x})
    (hint : ∀ t, Integrable (fun x => ((bad t x).length : ℝ)) μ)
    (hbins : (I : ℝ) * r ≤ C)
    (support : ∀ x, (P : ℝ) * (1 - A * (b * (1 + 2*ℓ) + (1-b) * riskMass x)) ≤
      ∑ t, (E t).indicator (fun _ => (1 : ℝ)) x)
    (energy : ∀ x, (∑ t, ((bad t x).length : ℝ)) ≤ P * K * (1 + riskMass x)) :
    ((1 - A * (1 + 2*b*ℓ)) - 2*K/(B+1)) /
      (C * (2*Mv/p) * (2*W)^3 * 3^B * r^2) ≤ N := by
  apply global_both_bad_bound hP μ E bad hr (show 0 < 2*Mv/p by positivity) hW hC _ G both
    measRet measBad hbins (triangle_screen_mass μ E meas riskMass riskInt risk hA hb support) hint
    (integrated_bad_count μ (fun t x => (bad t x).length) hint riskMass riskInt risk hK energy)
  rw [prior]
  exact m2_segment_dominated segment fV hp hMv.le hv

#print axioms m2_from_local_estimates
end Dec02.Assembly
