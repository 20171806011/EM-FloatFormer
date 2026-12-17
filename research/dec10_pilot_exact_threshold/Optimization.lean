import Lean

namespace PilotOptimization
private theorem sq (x : Int) : x ^ 2 = x*x := by simp [Int.pow_succ]

/-- Clearing the positive denominator j(j+1) in f(j+1)-f(j). -/
theorem adjacent_numerator (j A T : Int) :
    (A + (j+1)^2*T)*j - (A + j^2*T)*(j+1) = j*(j+1)*T - A := by
  simp only [sq, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] <;> omega

/-- At integer j, the previous and next comparisons use pronic thresholds. -/
theorem adjacent_thresholds (j A T : Int) (h₁ : (j-1)*j*T ≤ A)
    (h₂ : A ≤ j*(j+1)*T) :
    (A + j^2*T)*(j-1) ≤ (A + (j-1)^2*T)*j ∧
    (A + j^2*T)*(j+1) ≤ (A + (j+1)^2*T)*j := by
  have hprev := adjacent_numerator (j-1) A T
  have hj : j - 1 + 1 = j := by omega
  rw [hj] at hprev
  have hnext := adjacent_numerator j A T
  omega

/-- Multiplying the fixed-cost advantage by j factors it into two terms. -/
theorem fixed_gap_numerator (n b T j : Int) (h : T = 1+b) :
    n*T*j - ((n-T)*j + n*b+j^2*T) = (j-1)*(n*b-j*T) := by
  subst T
  simp only [sq, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] <;> omega

/-- Denominator-cleared continuous gap above the square-root relaxation. -/
theorem square_gap_numerator (J X : Int) :
    J^2 + X^2 - (J*X+J*X) = (J-X)^2 := by
  simp only [sq, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.one_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] <;> omega

#print axioms adjacent_numerator
#print axioms adjacent_thresholds
#print axioms fixed_gap_numerator
#print axioms square_gap_numerator

end PilotOptimization
