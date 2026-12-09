import Std
set_option autoImplicit false
namespace LifetimeMasks

/-- Two signed pair modes, after averaging the balanced within-mode coin. -/
theorem crossedArms (a b u v : Int) :
    (a*u+b*v)+(a*u-b*v)=2*(a*u) ∧
    (a*u+b*v)-(a*u-b*v)=2*(b*v) := by omega

theorem equalProductsOpposed (u v g : Int) :
    g-(g*u-g*v)=g*(1-u+v) := by
  simp only [Int.mul_add,Int.mul_sub,Int.mul_one]
  omega

theorem numberOfFresh (u x y v n : Int) (h : u+x+y+v=n) :
    (x+v)+(y+v)=n-u+v := by omega

theorem mixedTermsCancel (u a b v : Int) :
    (u+a+b+v)+(u-a-b+v)=2*(u+v) ∧
    (u+a-b-v)+(u-a+b-v)=2*(u-v) := by omega

theorem firstMomentCancel (c d : Int) :
    (c+d)-(c-d)=2*d ∧ (c+d)+(c-d)=2*c := by omega

/-- Common-mode alias, equal rho*q in common denominator, while
    the stratum mix changes. Here q_left=3/8 and q_right=5/8. -/
theorem commonModeAlias :
    (3+1:Nat)=1+3 ∧ 1*3*10=3*5*2 ∧
       (25:Nat)>11*2 ∧ (3:Nat)*25<11*10 := by decide

/-- Opposed-mode alias with pair reliability 1/4:
    u=(1 or 3)/20, v=(1 or 3)/5, hence a*u-b*v=0. -/
theorem unequalModeAlias :
    (4*1-4*1:Nat)=4*3-4*3 ∧ (9+1:Nat)=7+3 ∧
      (1:Nat)*23*58=23*29*2 ∧ 23*25<11*58 := by decide

theorem lifetimePositiveDenominator (D A q R : Int) (hD : 0<D)
    (h : A=D*R) : A≤D*q ↔ R≤q := by
  rw [h]
  constructor
  · intro hle
    by_cases hle' : R≤q
    · exact hle'
    · have hp := Int.mul_pos hD (show 0<R-q by omega)
      simp only [Int.mul_sub] at hp
      omega
  · intro hle
    exact Int.mul_le_mul_of_nonneg_left hle (by omega)

/-- Walsh inversion of a binary pair table, with no normalized
    divisions. Equal mass and three moments imply identical table. -/
theorem pairLawInversion (pp pm mp mm : Int) :
    let N:=pp+pm+mp+mm
    let x:=pp+pm-mp-mm
    let y:=pp-pm+mp-mm
    let z:=pp-pm-mp+mm
    N+x+y+z=4*pp ∧ N+x-y-z=4*pm ∧
    N-x+y-z=4*mp ∧ N-x-y+z=4*mm := by omega

#print axioms crossedArms
#print axioms equalProductsOpposed
#print axioms numberOfFresh
#print axioms mixedTermsCancel
#print axioms firstMomentCancel
#print axioms commonModeAlias
#print axioms unequalModeAlias
#print axioms lifetimePositiveDenominator
#print axioms pairLawInversion
end LifetimeMasks
