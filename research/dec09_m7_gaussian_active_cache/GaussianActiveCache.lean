import Std

def sq (u : Int) := u*u

theorem unbiasedRoundMean (l h r : Int) :
    (h-r)*l + r*(l+h) = h*(l+r) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem roundedCenteredVariance (h r : Int) :
    (h-r)*sq r + r*sq (h-r) = h*r*(h-r) := by
  simp only [sq,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem roundingVarianceQuarter (h r : Int) :
    (h*h) - ((r*(h-r)+r*(h-r))+(r*(h-r)+r*(h-r))) =
      sq (h-(r+r)) := by
  simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem nonnegativeRoundingQuarter (h r : Int) :
    ((r*(h-r)+r*(h-r))+(r*(h-r)+r*(h-r))) ≤ h*h := by
  have hp : 0 ≤ sq (h-(r+r)) := by
    unfold sq
    let x := h-(r+r)
    change 0≤x*x
    by_cases hx : 0≤x
    · exact Int.mul_nonneg hx hx
    · have hx' : 0≤-x := by omega
      simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg hx' hx'
  rw [← roundingVarianceQuarter] at hp
  omega

theorem squaredL1Moment (u v : Int) :
    sq u+sq v+sq u+sq v-sq (u+v)=sq (u-v) := by
  simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem predictableCrossCancels (a b c : Int) :
    a*b+a*(-b)+(-a)*c+(-a)*(-c)=0 := by
  simp only [Int.mul_neg,Int.neg_mul]
  omega

-- Scaled finite symmetric innovation version of the martingale moment.
-- b,c may differ: the second-axis shift depends on first report's sign.
theorem predictableSecondMoment (a b c : Int) :
    sq (a+b)+sq (a-b)+sq (-a+c)+sq (-a-c) =
      (sq a+sq a+sq a+sq a)+(sq b+sq b)+(sq c+sq c) := by
  simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm,
    Int.neg_mul,Int.mul_neg]
  omega

theorem remainderMeanZeroWeighted (h r d : Int) :
    (h-r)*(-r*d)+r*((h-r)*d)=0 := by
  simp only [Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem moduloDistanceSmall (i j m : Int)
    (hm : 0<m) (hh : -m<i-j ∧ i-j<m) (hmod : i%m=j%m) : i=j := by
  have h1 := Int.emod_add_ediv i m
  have h2 := Int.emod_add_ediv j m
  have he : i-j=m*(i/m-j/m) := by rw [Int.mul_sub]; omega
  by_cases h0 : i/m=j/m
  · rw [h0,Int.sub_self,Int.mul_zero] at he
    omega
  by_cases hpos : j/m < i/m
  · have ha : 1 ≤ i/m-j/m := by omega
    have hb := Int.mul_le_mul_of_nonneg_left ha (show 0≤m by omega)
    rw [Int.mul_one] at hb
    omega
  · have ha : 1 ≤ j/m-i/m := by omega
    have hp : j-i=m*(j/m-i/m) := by rw [Int.mul_sub]; omega
    have hb := Int.mul_le_mul_of_nonneg_left ha (show 0≤m by omega)
    rw [Int.mul_one] at hb
    omega

theorem pairedTailAlgebra (d q : Int) :
    sq d - sq (d-(q+q)) =
      (q*(d-q)+q*(d-q))+(q*(d-q)+q*(d-q)) := by
  simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
  omega

theorem successSlackFraction (d p c : Int) (h : c+c+c+c = d-(p+p)) :
    d-(p+p)-(c+c)=c+c := by omega

#print axioms unbiasedRoundMean
#print axioms roundedCenteredVariance
#print axioms roundingVarianceQuarter
#print axioms nonnegativeRoundingQuarter
#print axioms squaredL1Moment
#print axioms predictableCrossCancels
#print axioms predictableSecondMoment
#print axioms remainderMeanZeroWeighted
#print axioms moduloDistanceSmall
#print axioms pairedTailAlgebra
#print axioms successSlackFraction
