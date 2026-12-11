import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace PhaseInterval

theorem common_read_gap (x y z w : ℝ)
    (hx : |x-z| ≤ w) (hy : |y-z| ≤ w) : |x-y| ≤ 2*w := by
  have a := abs_le.mp hx
  have b := abs_le.mp hy
  exact abs_le.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩

theorem midpoint_shared (x y w : ℝ) (h : |x-y| ≤ 2*w) :
    |x-(x+y)/2| ≤ w ∧ |y-(x+y)/2| ≤ w := by
  have a := abs_le.mp h
  exact ⟨abs_le.mpr ⟨by linarith [a.1],by linarith [a.2]⟩,
         abs_le.mpr ⟨by linarith [a.2],by linarith [a.1]⟩⟩

theorem path_increment (a b c p q : ℝ) (ha : |a-b| ≤ p) (hb : |b-c| ≤ q) :
    |a-c| ≤ p+q := by
  have h := abs_le.mp ha
  have k := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith [h.1,k.1],by linarith [h.2,k.2]⟩

theorem clipped_metric_edge (a b cap w : ℝ)
    (ha : a ≤ b+w) (hb : b ≤ a+w) (_hw : 0 ≤ w) :
    |min a cap-min b cap| ≤ w := by
  rcases le_total a cap with ha'|ha' <;> rcases le_total b cap with hb'|hb'
  · rw [min_eq_left ha',min_eq_left hb']; exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [min_eq_left ha',min_eq_right hb']; exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [min_eq_right ha',min_eq_left hb']; exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [min_eq_right ha',min_eq_right hb']; exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem unavoidable_radius (r z : ℝ) :
    r ≤ max |z-r| |z+r| := by
  have ha : z+r ≤ max |z-r| |z+r| := (le_abs_self _).trans (le_max_right ..)
  have hb : -(z-r) ≤ max |z-r| |z+r| := (neg_le_abs _).trans (le_max_left ..)
  linarith
end PhaseInterval
#print axioms PhaseInterval.common_read_gap
#print axioms PhaseInterval.midpoint_shared
#print axioms PhaseInterval.path_increment
#print axioms PhaseInterval.clipped_metric_edge
#print axioms PhaseInterval.unavoidable_radius
