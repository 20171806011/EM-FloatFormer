import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual source-law step of the near-optimal endpoint counterexample.
The input u is the summed squared bias divided by r². The coefficient c is
the smoothed gain evaluated at the true sensor mean. -/
open MeasureTheory
namespace M2BayesCut

noncomputable def selected (d c u : ℝ) : ℝ :=
  if u ≤ 1 then (max (d^2-c^2) 0)^2 else 0

theorem pointwise (d c u : ℝ) (hd : 2 ≤ d) (hu : 0 ≤ u) :
    9*(1-u-c^2) ≤ selected d c u := by
  unfold selected
  split
  · by_cases hc : c^2 ≤ 1
    · have hd' : 4 ≤ d^2 := by nlinarith [sq_nonneg (d-2)]
      have hm : 3 ≤ max (d^2-c^2) 0 := le_trans (by linarith) (le_max_left _ _)
      nlinarith [sq_nonneg (max (d^2-c^2) 0-3), sq_nonneg c]
    · nlinarith [sq_nonneg (max (d^2-c^2) 0)]
  · nlinarith [sq_nonneg c]

/-- The estimates are on the original, possibly nonatomic state/seed law.
Integrability hypotheses hold for bounded (at each fixed r) Gaussian-smoothed
readouts and their first derivatives. -/
theorem source_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (d c u : X → ℝ)
    (hd : ∀ x, 2 ≤ d x) (hu : ∀ x, 0 ≤ u x)
    (hi : Integrable u μ) (hs : Integrable (fun x => (c x)^2) μ)
    (hw : Integrable (fun x => selected (d x) (c x) (u x)) μ) :
    9*(1-(∫ x, u x ∂μ)-(∫ x, (c x)^2 ∂μ)) ≤
      ∫ x, selected (d x) (c x) (u x) ∂μ := by
  have base : Integrable (fun x => 1-u x) μ := (integrable_const 1).sub hi
  have sub : Integrable (fun x => 1-u x-(c x)^2) μ := base.sub hs
  have h := integral_mono (sub.const_mul 9) hw
      (fun x => pointwise (d x) (c x) (u x) (hd x) (hu x))
  simpa only [integral_const_mul, integral_sub base hs, integral_sub (integrable_const 1) hi,
    integral_const, probReal_univ, one_smul] using h

/-- Finite-resolution contradiction to a proposed universal C N r² bound.
The source mean-square controls and the message-count inequality are explicit. -/
theorem violates_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (d c u : X → ℝ)
    (hd : ∀ x, 2 ≤ d x) (hu : ∀ x, 0 ≤ u x)
    (hi : Integrable u μ) (hs : Integrable (fun x => (c x)^2) μ)
    (hw : Integrable (fun x => selected (d x) (c x) (u x)) μ)
    {C r : ℝ} {N : ℕ}
    (budget : (∫ x, u x ∂μ) + (∫ x, (c x)^2 ∂μ) ≤ 1/2)
    (size : C * N * r^2 < 9/2) :
    C * N * r^2 < ∫ x, selected (d x) (c x) (u x) ∂μ := by
  have h := source_integral μ d c u hd hu hi hs hw
  linarith

#print axioms pointwise
#print axioms source_integral
#print axioms violates_bound
end M2BayesCut
