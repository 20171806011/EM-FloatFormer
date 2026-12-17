import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace WrappedPhase
theorem covering_requires_six_radii (a b c w : ℝ)
    (h : a+b+c=1) (ha : a≤2*w) (hb : b≤2*w) (hc : c≤2*w) :
    1/6 ≤ w := by linarith

theorem covering_at_threshold (a b c : ℝ)
    (h : a+b+c=1) (ha : a≤1/3) (hb : b≤1/3) (hc : c≤1/3) :
    a=1/3 ∧ b=1/3 ∧ c=1/3 := by
  exact ⟨by linarith, by linarith, by linarith⟩

theorem largest_gap_radius (a b c w : ℝ)
    (h : a+b+c=1) (hm : a≤b) (hn : a≤c) :
    (1-(1-a-2*w))/2 ≤ 1/6+w := by linarith

theorem symmetric_attainment (w : ℝ) :
    (1-((1:ℝ)-1/3-2*w))/2 = w+1/6 := by linarith

theorem middle_interval_contains_overlap (a b c x w : ℝ)
    (hab : a≤b) (hbc : b≤c)
    (hl : a-w≤x ∧ x≤a+w) (hr : c-w≤x ∧ x≤c+w) :
    b-w≤x ∧ x≤b+w := by exact ⟨by linarith [hr.1],by linarith [hl.2]⟩
end WrappedPhase
#print axioms WrappedPhase.covering_requires_six_radii
#print axioms WrappedPhase.covering_at_threshold
#print axioms WrappedPhase.largest_gap_radius
#print axioms WrappedPhase.symmetric_attainment
#print axioms WrappedPhase.middle_interval_contains_overlap
