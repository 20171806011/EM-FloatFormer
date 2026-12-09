import Std

def det (a b c d : Int) : Int := a*d-b*c

theorem leftAdjugate (a b c d : Int) :
    a*d+b*(-c) = det a b c d ∧
    a*(-b)+b*a = 0 ∧
    c*d+d*(-c) = 0 ∧
    c*(-b)+d*a = det a b c d := by
  simp [det, Int.mul_neg, Int.mul_comm, Int.sub_eq_add_neg]
  omega

theorem rankTwoIdentitySchur (a b c d e f g h : Int)
    (p : e*a+f*c = 1) (q : e*b+f*d = 0) (s : g*a+h*c = 0) (r : g*b+h*d = 1) :
    e * det a b c d = d ∧ f * det a b c d = -b ∧
    g * det a b c d = -c ∧ h * det a b c d = a := by
  have p1 := congrArg (d * ·) p
  have p2 := congrArg (c * ·) q
  have p3 := congrArg (b * ·) p
  have p4 := congrArg (a * ·) q
  have p5 := congrArg (d * ·) s
  have p6 := congrArg (c * ·) r
  have p7 := congrArg (b * ·) s
  have p8 := congrArg (a * ·) r
  simp only [det, Int.mul_add, Int.mul_sub, Int.mul_zero, Int.mul_one,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at *
  omega

theorem absoluteDetUpper (a b c d : Int) :
    (det a b c d).natAbs ≤ a.natAbs*d.natAbs + b.natAbs*c.natAbs := by
  have h := Int.natAbs_add_le (a*d) (-(b*c))
  simpa [det, Int.sub_eq_add_neg, Int.natAbs_neg, Int.natAbs_mul] using h

theorem maximalDetSigns (a b c d : Int) :
    det a b (-c) d = a*d+b*c := by simp [det, Int.mul_neg, Int.sub_eq_add_neg]

def schurNumerator (a c e f x y : Int) : Int :=
    e*a + f*c - e*x*c - f*y*a

theorem topLeftSchurExpansion (a c e f x y : Int) :
    e*(a-x*c) + f*(c-y*a) = schurNumerator a c e f x y := by
  simp only [schurNumerator, Int.mul_sub, Int.mul_assoc]
  omega

theorem middleBandProduct (a b n d : Int) :
    (a*a+b*b)*d*n - a*b*(n*n+d*d) = (a*d-b*n)*(a*n-b*d) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem middleBandUpper (a b n d : Int)
    (hl : b*d ≤ a*n) (hu : b*n ≤ a*d) :
    a*b*(n*n+d*d) ≤ (a*a+b*b)*d*n := by
  have hp₁ : 0 ≤ a*d-b*n := by omega
  have hp₂ : 0 ≤ a*n-b*d := by omega
  have hp := Int.mul_nonneg hp₁ hp₂
  rw [← middleBandProduct] at hp
  omega

def hprod (a b d r : Nat) :=
    min (a*d) (r*b)*min (a*d) (r*b) + min (b*d) (r*a)*min (b*d) (r*a)

theorem biasedBreakpointLeft :
    hprod 19 1 19 1 = (19*19 + 1) := by decide

theorem biasedBreakpointRight :
    hprod 19 1 1 19 = (19*19 + 1) := by decide

-- A = t/10 [[19,1],[-1,19]], B = t/190 [[19,-1],[1,19]],
-- at t² = 190/362 * 10 = 950/181.  Verify the common numerator.
theorem rationalConstructionNumerators :
    (19*19 + 1 : Int) = 362 ∧
    (19*(-1)+1*19 : Int) = 0 ∧
    ((-1)*19+19*1 : Int) = 0 ∧
    (362 : Nat)*950 = 181*1900 := by decide

theorem rankTwoPositiveCapExclusion :
    (10000-1 : Nat) > (2*19*100 + 362) := by decide

theorem equalEndpointScales :
    (19+1 : Nat) = 2*10 ∧ (100+100+1 : Nat) = 10*19+10*1+1 := by decide

theorem asymVersusSymBudget : (950 : Nat) < 50 * 181 := by decide

#print axioms leftAdjugate
#print axioms rankTwoIdentitySchur
#print axioms absoluteDetUpper
#print axioms maximalDetSigns
#print axioms topLeftSchurExpansion
#print axioms middleBandProduct
#print axioms middleBandUpper
#print axioms biasedBreakpointLeft
#print axioms biasedBreakpointRight
#print axioms rationalConstructionNumerators
#print axioms rankTwoPositiveCapExclusion
#print axioms equalEndpointScales
#print axioms asymVersusSymBudget
