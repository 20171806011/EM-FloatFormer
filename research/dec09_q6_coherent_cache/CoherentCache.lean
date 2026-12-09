import Std

def sq (z : Int) := z*z

theorem coherentPortReal (a b x y p q : Int) :
    sq (p*a+q*x)+sq (p*b+q*y) =
      p*p*(a*a+b*b)+q*q*(x*x+y*y)+(p*q*(a*x+b*y)+p*q*(a*x+b*y)) := by
  simp only [sq, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem coherentPortQuad (a b x y p q : Int) :
    sq (p*a+q*y)+sq (p*b-q*x) =
      p*p*(a*a+b*b)+q*q*(x*x+y*y)+(p*q*(a*y-b*x)+p*q*(a*y-b*x)) := by
  simp only [sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem signedPilotSumDiff (a b x y : Int) :
    (a*x+b*y)+(a*x-b*y) = 2*(a*x) ∧
    (a*x+b*y)-(a*x-b*y) = 2*(b*y) := by omega

theorem commonReportGap (p q h e : Int)
    (hp : -e ≤ h-p ∧ h-p ≤ e) (hq : -e ≤ h-q ∧ h-q ≤ e) :
    -2*e ≤ p-q ∧ p-q ≤ 2*e := by omega

theorem targetNoIntersection (p q e : Int) (h : 2*e < q-p) :
    ¬∃ a : Int, (-e ≤ a-p ∧ a-p≤e) ∧ (-e≤a-q ∧ a-q≤e) := by omega

theorem intervalSameMod (a b m : Int)
    (hm : 0 < m) (hdelta : -m < a-b ∧ a-b < m)
    (hz : a%m = b%m) : a = b := by
  have haa := Int.emod_add_ediv a m
  have hbb := Int.emod_add_ediv b m
  have he : a-b = m*(a/m-b/m) := by
    rw [Int.mul_sub]
    omega
  by_cases hq : a/m = b/m
  · rw [hq, Int.sub_self, Int.mul_zero] at he
    omega
  by_cases hpos : b/m < a/m
  · have hone : 1 ≤ a/m-b/m := by omega
    have hv := Int.mul_le_mul_of_nonneg_left hone (show 0 ≤ m by omega)
    rw [Int.mul_one] at hv
    omega
  · have hneg : 1 ≤ b/m-a/m := by omega
    have hf : b-a = m*(b/m-a/m) := by
      rw [Int.mul_sub]
      omega
    have hv := Int.mul_le_mul_of_nonneg_left hneg (show 0 ≤ m by omega)
    rw [Int.mul_one] at hv
    omega

theorem rootDifferenceCore (a b : Int) (hb : 0 ≤ b) (hab : b≤a) :
    sq (a-b) ≤ sq a - sq b := by
  have ht := Int.mul_nonneg hb (show 0 ≤ a-b by omega)
  simp only [sq, Int.sub_mul, Int.mul_sub, Int.mul_comm] at *
  omega

theorem polarCosFractionNumerator (t u : Int) :
    (1-sq u)*(1+sq t)-(1-sq t)*(1+sq u) = ((sq t-sq u)+(sq t-sq u)) := by
  simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.one_mul, Int.mul_one]
  omega

theorem angleWidthFactorNumerator (t u : Int) :
    sq t-sq u-sq (t-u) = (u*(t-u)+u*(t-u)) := by
  simp only [sq,Int.sub_mul,Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem halfChartUnit (n d : Int) :
    sq (sq d - sq n)+sq (n*d+n*d) = sq (sq d+sq n) := by
  simp only [sq,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem angularCrossTerm (r s dotprod : Int) :
    (sq r+sq s-2*dotprod) - sq (r-s) = 2*(r*s-dotprod) := by
  simp only [sq,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_add]
  omega

theorem thickCornerExample :
    let lo : Int := 192-32
    let x : Int := 192-16+1
    let y : Int := 4
    sq lo ≤ sq x+sq y ∧ sq x+sq y < sq (192:Int) := by decide

#print axioms coherentPortReal
#print axioms coherentPortQuad
#print axioms signedPilotSumDiff
#print axioms commonReportGap
#print axioms targetNoIntersection
#print axioms intervalSameMod
#print axioms rootDifferenceCore
#print axioms polarCosFractionNumerator
#print axioms angleWidthFactorNumerator
#print axioms halfChartUnit
#print axioms angularCrossTerm
#print axioms thickCornerExample
