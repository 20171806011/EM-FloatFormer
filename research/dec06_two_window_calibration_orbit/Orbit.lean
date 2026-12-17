import Std
namespace Orbit

/-- A constant first difference is equivalent to a common additive gain. -/
theorem constant_gain (a : Nat → Int) (h : ∀ j, a (j+1) - a j = 0) :
    ∀ j, a j = a 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh := h j
    omega

/-- The vanishing second-difference recurrence fixes the lifted phase
from its first two entries. On the circle this recurrence is multiplicative. -/
theorem affine_phase (a : Nat → Int)
    (h : ∀ j, a (j+1+1) + a j - 2*a (j+1) = 0) :
    ∀ j, a (j+1) - a j = a 1 - a 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    have hh := h j
    omega

theorem affine_phase_invisible (i offset slope : Int) :
    (offset+slope*(i+2)) + (offset+slope*i) - 2*(offset+slope*(i+1)) = 0 := by
  simp only [Int.mul_add]
  omega

/-- Phase and complex determinant both miss a geometric *amplitude* tilt. -/
theorem real_tilt (r : Int) : 1 * (r*r) - r*r = 0 := by simp

/-- Exact real parts of the two cross products for the symmetric sample. -/
theorem symmetric_cross_products :
    ((1:Int)*1 - (-1)*1, (1:Int)*1 + (-1)*1) = (2,0) ∧
    (2:Int)*2 = 4 := by decide

#print axioms constant_gain
#print axioms affine_phase
#print axioms affine_phase_invisible
#print axioms real_tilt
#print axioms symmetric_cross_products
end Orbit
