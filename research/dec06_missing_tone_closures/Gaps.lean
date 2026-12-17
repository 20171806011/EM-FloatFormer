import Std
namespace Gaps

/-- In units of π modulo 2π, both local primitive closures vanish. -/
theorem gap_witness_local :
    ((2*0 - 3*0 + 0 : Int) % 2 = 0) ∧
    ((0 - 3*0 + 2*1 : Int) % 2 = 0) := by decide

theorem gap_witness_global : ((0 - 0 - 0 + 1 : Int) % 2 = 1) := by decide

theorem global_annihilates_ramp (a b : Int) :
    a - (a+b) - (a+3*b) + (a+4*b) = 0 := by omega

/-- Three gaps in adjacent-increment coordinates. These are the
unsigned maximal minors before dividing each row by its pair gcd. -/
theorem raw_minor1 (a b c : Int) :
    (-a)*(-b) - 0*c = a*b := by simp [Int.neg_mul, Int.mul_neg]
theorem raw_minor2 (b : Int) :
    b*(-b) - 0*0 = -(b*b) := by simp [Int.neg_mul, Int.mul_neg]
theorem raw_minor3 (a b c : Int) :
    b*c - (-a)*0 = b*c := by simp [Int.neg_mul, Int.mul_neg]

theorem no_affine_witness (a b : Int)
    (h0 : a % 2 = 0) (h1 : (a+b) % 2 = 0) :
    (a+4*b) % 2 ≠ 1 := by omega

#print axioms gap_witness_local
#print axioms gap_witness_global
#print axioms global_annihilates_ramp
#print axioms raw_minor1
#print axioms raw_minor2
#print axioms raw_minor3
#print axioms no_affine_witness
end Gaps
