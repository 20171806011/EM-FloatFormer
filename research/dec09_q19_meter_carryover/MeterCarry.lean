import Std
set_option autoImplicit false
namespace MeterCarry

/-- Four ABBA slots after A: each transition has a slot-specific
    gauge offset if the affine drift is not separately known. -/
theorem abbaAffineAlias (aa ab ba bb d : Int) :
    (aa,ab-d+d,bb-2*d+2*d,ba-3*d+3*d)=(aa,ab,bb,ba) := by
  congr <;> omega

theorem abbaContrastChanges (aa ab ba bb d : Int) :
    ab-d-aa=ab-aa-d ∧ bb-2*d-(ba-3*d)=bb-ba+d ∧ bb-2*d-aa=bb-aa-2*d := by omega

theorem abbaAverageInvariant (aa ab ba bb d : Int) :
    (ab-d-aa)+(bb-2*d-(ba-3*d))=(ab-aa)+(bb-ba) := by omega

theorem sixContrastA (aa ab t : Int) :
    -4*aa+5*(ab+t)-(aa+5*t) = 5*(ab-aa) := by omega

theorem sixContrastBLeft (aa bb ba t : Int) :
    -3*aa+5*(bb+2*t)+5*(bb+3*t)-10*(ba+4*t)+3*(aa+5*t)=10*(bb-ba) := by omega

theorem sixContrastBRight (aa bb ba t : Int) :
    -aa+5*(bb+3*t)-5*(ba+4*t)+(aa+5*t)=5*(bb-ba) := by omega

theorem sixContrastSustained (aa bb t : Int) :
    -aa+(bb+2*t)+(bb+3*t)-(aa+5*t)=2*(bb-aa) := by omega

def weightCost (w0 w1 w2 w3 w4 w5 : Int) : Nat×Nat :=
    ((-w0).natAbs+(w0-w1).natAbs+(w1-w2).natAbs+(w2-w3).natAbs+
      (w3-w4).natAbs+(w4-w5).natAbs+w5.natAbs,
      w0.natAbs+w1.natAbs+w2.natAbs+w3.natAbs+w4.natAbs+w5.natAbs)

theorem stencilExact : weightCost (-4) 5 0 0 0 (-1)=(20,10) ∧
    weightCost (-3) 0 5 5 (-10) 3=(42,26) ∧
    weightCost (-1) 0 0 5 (-5) 1=(24,12) ∧
    weightCost (-1) 0 1 1 0 (-1)=(6,4) ∧
    weightCost (-1) 1 1 (-1) 0 0=(6,4) := by decide

theorem chooseBreakpoint (eta rho : Int) :
    21*eta+13*rho≤24*eta+12*rho ↔ rho≤3*eta := by omega

theorem driftGaugeCompatibleLeft (eta rho : Int) (hρ : 0≤rho)
    (h : rho≤3*eta) :
    -5*eta≤ -(2*eta+rho) ∧ -(2*eta+rho)≤5*eta := by omega

theorem driftGaugeCompatibleRight (eta rho : Int) (hη : 0≤eta) (h : 3*eta≤rho) :
    -5*rho≤6*eta+3*rho ∧ 6*eta+3*rho≤5*rho := by omega

theorem normalizedLowerCornerLeft (a b eta rho : Int) (hρ : 0≤rho)
    (h : rho≤3*eta) (ha : 21≤a) (hab : 60≤a+3*b) :
    21*eta+13*rho ≤ a*eta+b*rho := by
  have p := Int.mul_nonneg (show 0≤a-21 by omega) (show 0 ≤ 3*eta-rho by omega)
  have q := Int.mul_nonneg (show 0≤a+3*b-60 by omega) hρ
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at p q ⊢
  rw [show a*(eta*3)=3*(a*eta) by ac_rfl] at p
  rw [show b*(rho*3)=3*(b*rho) by ac_rfl] at q
  omega

theorem normalizedLowerCornerRight (a b eta rho : Int) (hη : 0≤eta)
    (h : 3*eta≤rho) (hb : 12≤b) (hab : 60≤a+3*b) :
    24*eta+12*rho ≤ a*eta+b*rho := by
  have p := Int.mul_nonneg (show 0≤b-12 by omega) (show 0 ≤ rho-3*eta by omega)
  have q := Int.mul_nonneg (show 0≤a+3*b-60 by omega) hη
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at p q ⊢
  rw [show b*(eta*3)=3*(b*eta) by ac_rfl] at p q
  omega

#print axioms abbaAffineAlias
#print axioms abbaContrastChanges
#print axioms abbaAverageInvariant
#print axioms sixContrastA
#print axioms sixContrastBLeft
#print axioms sixContrastBRight
#print axioms sixContrastSustained
#print axioms stencilExact
#print axioms chooseBreakpoint
#print axioms driftGaugeCompatibleLeft
#print axioms driftGaugeCompatibleRight
#print axioms normalizedLowerCornerLeft
#print axioms normalizedLowerCornerRight

end MeterCarry
