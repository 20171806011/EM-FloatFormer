import Std
set_option autoImplicit false
namespace FreshPhase

/-- Here A=3|Re c| and w=sqrt(3)|Im c| after a common scale.
    The continuous trigonometric reduction is written separately. -/
theorem equilateralSmall (A w : Int) (hw : 0 ≤ w) (h : w ≤ A) :
    A*A+3*(w*w) ≤ (A+w)*(A+w) := by
  have hh := Int.mul_nonneg hw (show 0 ≤ A-w by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm] at hh ⊢
  omega

theorem equilateralLarge (A w : Int) (ha : 0 ≤ A) (h : A ≤ w) :
    A*A+3*(w*w) ≤ (2*w)*(2*w) := by
  have hh := Int.mul_nonneg (show 0 ≤ w-A by omega) (show 0 ≤ w+A by omega)
  rw [show 2*w=w+w by omega]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm] at hh ⊢
  omega

theorem equilateralSqWidth (A w D : Int) (ha : 0 ≤ A) (hw : 0 ≤ w)
    (h1 : A+w≤D) (h2 : 2*w≤D) : A*A+3*(w*w)≤D*D := by
  by_cases h : w ≤ A
  · calc
      A*A+3*(w*w) ≤ (A+w)*(A+w) := equilateralSmall A w hw h
      _ ≤ D*(A+w) := Int.mul_le_mul_of_nonneg_right h1 (by omega)
      _ ≤ D*D := Int.mul_le_mul_of_nonneg_left h1 (by omega)
  · calc
      A*A+3*(w*w) ≤ (2*w)*(2*w) := equilateralLarge A w ha (by omega)
      _ ≤ D*(2*w) := Int.mul_le_mul_of_nonneg_right h2 (by omega)
      _ ≤ D*D := Int.mul_le_mul_of_nonneg_left h2 (by omega)

/-- One fresh and one stale true center with the same report. -/
theorem commonReportCenters (e live stale r : Int)
    (ha : -e≤r-live) (hb : r-live≤e)
    (hc : -e≤r-stale) (hd : r-stale≤e) :
    -2*e≤live-stale ∧ live-stale≤2*e := by omega

theorem fourErrorWidth (e lo hi s x y : Int)
    (ha : x-lo≤e) (hb : s-x≤e) (hc : y-s≤e) (hd : hi-y≤e) :
    hi-lo≤4*e := by omega

/-- The midpoint between each live center and one stale center shares
    both error intervals (written after doubling, avoiding division). -/
theorem sharedMidReportScaled (e live stale : Int)
    (ha : -2*e≤live-stale) (hb : live-stale≤2*e) :
    -2*e≤(live+stale)-2*live ∧ (live+stale)-2*live≤2*e ∧
    -2*e≤(live+stale)-2*stale ∧ (live+stale)-2*stale≤2*e := by omega

theorem spanReemissionBoundary :
    (24:Int)-12=4*3 ∧
    21-24=-(3:Int) ∧ 15-12=3 ∧ 21-18=3 ∧ 15-18=-(3:Int) ∧
    16+2*1=18 ∧ (1:Int)^2+15=4^2 := by decide

theorem spanExactCopyBoundary :
    (12:Int)-6=2*3 ∧ 9-12=-(3:Int) ∧ 9-6=3 ∧
    (1:Int)^2+15=(2*2)^2 := by decide

/-- Unit two-port phase actuator is allowed to change the distribution
    of powers but not one port's magnitude. This is the integer algebra
    of its norm invariance, in a scaled orthogonal rotation. -/
theorem rotationPreservesInputPowerScaled (a b x y : Int) :
    (a*x-b*y)*(a*x-b*y)+(b*x+a*y)*(b*x+a*y)=(a*a+b*b)*(x*x+y*y) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub,
    Int.sub_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

#print axioms equilateralSmall
#print axioms equilateralLarge
#print axioms equilateralSqWidth
#print axioms commonReportCenters
#print axioms fourErrorWidth
#print axioms sharedMidReportScaled
#print axioms spanReemissionBoundary
#print axioms spanExactCopyBoundary
#print axioms rotationPreservesInputPowerScaled

end FreshPhase
