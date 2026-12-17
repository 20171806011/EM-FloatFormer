import Std

namespace PhasePower

/-- An exact quadrature norm; all four input coordinates are integer IQ. -/
def qnorm (a b : Int) : Int := a * a + b * b

theorem square_sum_pair (x y : Int) :
    qnorm (x + y) (x - y) = 2 * qnorm x y := by
  simp only [qnorm, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.mul_neg, Int.neg_mul, Int.neg_neg]
  omega

theorem square_sum_diff (x y : Int) :
    (x + y) * (x + y) - (x - y) * (x - y) = 4 * (x*y) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.mul_neg, Int.neg_mul, Int.neg_neg]
  rw [Int.mul_comm y x]
  omega

theorem conjugate_control_same_power (a b c d : Int) :
    qnorm (a*c+b*d) (b*c-a*d) = qnorm (a*c-b*d) (b*c+a*d) := by
  have h₁ := square_sum_diff (a*c) (b*d)
  have h₂ := square_sum_diff (b*c) (a*d)
  have h₃ : (a*c)*(b*d) = (b*c)*(a*d) := by ac_rfl
  rw [h₃] at h₁
  unfold qnorm
  omega

/-- The correctly conjugated product carries exactly the ordinary product energy. -/
theorem conjugate_control_power_factor (a b c d : Int) :
    qnorm (a*c+b*d) (b*c-a*d) = qnorm a b * qnorm c d := by
  simp only [qnorm, Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
    Int.mul_neg, Int.neg_mul, Int.neg_neg]
  have h₁ : (a*c)*(a*c) = (a*a)*(c*c) := by ac_rfl
  have h₂ : (b*d)*(b*d) = (b*b)*(d*d) := by ac_rfl
  have h₃ : (b*c)*(b*c) = (b*b)*(c*c) := by ac_rfl
  have h₄ : (a*d)*(a*d) = (a*a)*(d*d) := by ac_rfl
  have h₅ : (a*c)*(b*d) = (b*c)*(a*d) := by ac_rfl
  have h₆ : (b*d)*(a*c) = (a*d)*(b*c) := by ac_rfl
  rw [h₁,h₂,h₃,h₄,h₅,h₆]
  omega

#print axioms square_sum_pair
#print axioms square_sum_diff
#print axioms conjugate_control_same_power
#print axioms conjugate_control_power_factor

end PhasePower
