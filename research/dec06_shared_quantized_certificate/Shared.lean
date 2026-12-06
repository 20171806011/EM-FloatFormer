import Std
namespace JointPerturbation

theorem squaredGap (r s : Int) :
    2*(r*s) ≤ r*r+s*s := by
  have h : 0 ≤ (s-r)*(s-r) := by
    by_cases he : 0 ≤ s-r
    · exact Int.mul_nonneg he he
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have e : (s-r)*(s-r) = s*s - s*r - (r*s - r*r) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm s r] at e
  omega

theorem scalarUpperTwiceScaled (r s cross squaredDelta : Int)
    (expand : s*s = r*r + 2*cross + squaredDelta) :
    2*(r*s) - 2*(r*r) - 2*cross ≤ squaredDelta := by
  have q := squaredGap r s
  omega

theorem exactExample (decoded full error : Int)
    (center : decoded = -1000)
    (bound : error ≤ 150)
    (shift : full = decoded+error) : full < 0 := by omega

theorem sharedMarginRange (l ra rb ηc : Int)
    (ll : -ηc ≤ l) (lu : l ≤ ηc) (a0 : 0 ≤ ra) (b0 : 0 ≤ rb)
    (ar : ra ≤ aMax) (br : rb ≤ bMax) :
    -ηc-bMax ≤ l+ra-rb ∧ l+ra-rb ≤ ηc+aMax := by omega

theorem minIntersection (f v old lhs rhs : Int)
    (a : f-old ≤ v) (b : v ≤ f+old)
    (c : f-lhs ≤ v) (d : v ≤ f+rhs) :
    f-min old lhs ≤ v ∧ v ≤ f+min old rhs := by omega

#print axioms squaredGap
#print axioms scalarUpperTwiceScaled
#print axioms exactExample
#print axioms sharedMarginRange
#print axioms minIntersection
end JointPerturbation
