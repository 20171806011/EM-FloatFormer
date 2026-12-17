import Std

namespace ComposedCalibration

def sq (x : Int) := x*x

def holdMixed (x y : Int) :=
  sq (1+x+x+y)+sq (y+y+x)

def holdCancelled (_x y : Int) :=
  sq 1+sq (y+y)

theorem mixed_power_expansion (x y : Int) (h : x*x+y*y=1) :
    holdMixed x y =
      6+(x+x+x+x)+(y+y)+(x*y+x*y+x*y+x*y+x*y+x*y+x*y+x*y) := by
  simp only [holdMixed,sq,Int.add_mul,Int.mul_add,Int.one_mul,
    Int.mul_one,Int.mul_comm]
  omega

theorem cancellation_keeps_only_second_harmonic (x y : Int)
    (h : x*x+y*y=1) :
    holdCancelled x y=3-((x*x-y*y)+(x*x-y*y)) := by
  simp only [holdCancelled,sq,Int.add_mul,Int.mul_add,Int.one_mul,
    Int.mul_one]
  omega

theorem same_carrier_and_sideband_product_different_held_power :
    sq 1=sq (-1) ∧ holdMixed 1 0=10 ∧ holdMixed (-1) 0=2 := by decide

def scaledH (d p q r s x y : Int) : Int :=
  d+(p*x+p*x)-(q*y+q*y)
  +(r*(x*x-y*y)+r*(x*x-y*y))
  -(s*x*y+s*x*y+s*x*y+s*x*y)

theorem odd_lift_difference (d p q r s x y : Int) :
    scaledH d p q r s x y-scaledH d p q r s x (-y) =
      -(y*(q+s*x+s*x)+y*(q+s*x+s*x)+
        y*(q+s*x+s*x)+y*(q+s*x+s*x)) := by
  simp only [scaledH,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem two_contrasts_force_zero_odd_coefficients (q s : Int)
    (h₀ : q=0) (h₁ : q+s=0) :
    q=0 ∧ s=0 := by omega

theorem real_rotated_harmonics_drop_lift (d p r x y : Int) :
    scaledH d p 0 r 0 x y=scaledH d p 0 r 0 x (-y) := by
  simp [scaledH,Int.neg_mul_neg]

theorem shift_pi_odd_term (d p q r s x y : Int) :
    scaledH d p q r s x y-scaledH d p q r s (-x) (-y) =
      (p*x-q*y)+(p*x-q*y)+(p*x-q*y)+(p*x-q*y) := by
  simp only [scaledH,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.mul_assoc,Int.mul_comm]
  omega

theorem two_point_minimax_lower (a b est e : Int)
    (ha : est-a≤e) (hb : b-est≤e) :
    b-a≤e+e := by omega

def mmul (a b : Int × Int) : Int × Int :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

theorem misaligned_phase_invariant :
    mmul (0,-2) (mmul (2,1) (2,1))=(8,-6) := by decide

theorem independent_signs_are_not_required :
    scaledH 3 0 0 (-1) 0 1 0=scaledH 3 0 0 (-1) 0 (-1) 0 := by decide

#print axioms mixed_power_expansion
#print axioms cancellation_keeps_only_second_harmonic
#print axioms same_carrier_and_sideband_product_different_held_power
#print axioms odd_lift_difference
#print axioms two_contrasts_force_zero_odd_coefficients
#print axioms real_rotated_harmonics_drop_lift
#print axioms shift_pi_odd_term
#print axioms two_point_minimax_lower
#print axioms misaligned_phase_invariant
#print axioms independent_signs_are_not_required

end ComposedCalibration
