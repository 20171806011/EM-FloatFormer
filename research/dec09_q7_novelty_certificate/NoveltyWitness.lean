import Std
set_option autoImplicit false

namespace NoveltyWitness

/-- Physical state change is present in both independently calibrated contrasts. -/
theorem residualCancelsPhysicalChange (theta delta old new witness : Int) :
    (theta+delta+new)-(theta+old)-(delta+witness)=new-old-witness := by omega

theorem carriedErrorResidual (theta delta old witness : Int) :
    (theta+delta+old)-(theta+old)-(delta+witness)=-witness := by omega

/-- A literal old replay, unlike a current reading carrying old error, cancels no physical change. -/
theorem literalReplayResidual (theta delta old witness : Int) :
    (theta+old)-(theta+old)-(delta+witness)=-delta-witness := by omega

def variance (q v c : Int) : Int := q+v-2*c

theorem covarianceCanMaskExactly (q v c : Int) :
    variance q v c=v ↔ q=2*c := by simp [variance]; omega

theorem covarianceStrictSeparation (q v c : Int) :
    v<variance q v c ↔ 2*c<q := by simp [variance]; omega

theorem calibratedCovarianceCap (q v c cap : Int) (hc : c≤cap) (h : 2*cap<q) :
    v<variance q v c := by
  rw [covarianceStrictSeparation]
  omega

/-- The fully unknown coupling needs only a witness variance below q/4. -/
theorem preciseWitnessRulesOutMask (q v c : Int) (hq : 0<q)
    (hc : c*c≤q*v) (hv : 4*v<q) :
    2*c<q := by
  by_cases hp : 2*c<q
  · exact hp
  have h1 := Int.mul_le_mul_of_nonneg_left (by omega : q≤2*c) (by omega : 0≤q)
  have h2 := Int.mul_le_mul_of_nonneg_right (by omega : q≤2*c) (by omega : 0≤2*c)
  have h3 := Int.mul_le_mul_of_nonneg_left hc (by omega : (0:Int)≤4)
  have h4 := Int.mul_lt_mul_of_pos_left hv hq
  have p1 : q*(2*c)=(2*c)*q := Int.mul_comm _ _
  have p2 : (2*c)*(2*c)=4*(c*c) := by
    calc
      _ = (2*2)*(c*c) := by ac_rfl
      _ = _ := rfl
  have p3 : q*(4*v)=4*(q*v) := by ac_rfl
  rw [p1] at h1
  rw [p2] at h2
  rw [p3] at h4
  omega

/-- Coefficients in this witness are scaled by two; S, D, U are independent. -/
def gram (x y : Int×Int×Int) (s q u : Int) : Int :=
  x.1*y.1*s + x.2.1*y.2.1*q + x.2.2*y.2.2*u

theorem equalVarianceMaskWithFreshErrors (s q u : Int) (h : q=4*s) :
    gram (2,-1,0) (2,1,0) s q u=0 ∧
    gram (2,-1,0) (2,-1,0) s q u=gram (2,1,0) (2,1,0) s q u ∧
    gram (0,1,2) (0,1,2) s q u=gram (0,1,-2) (0,1,-2) s q u := by
  simp [gram]
  omega

theorem fixedOldTapeCentersNewResidual (slope old innovation witness : Int) :
    (slope*old+innovation)-old-witness=(slope-1)*old+innovation-witness := by
  rw [Int.sub_mul,Int.one_mul]
  omega

theorem anchoredFusionIdentity (d g x : Int) :
    d*(d*x*x-2*g*x)+g*g=(d*x-g)*(d*x-g) := by
  simp only [Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [show d*(g*(x*2))=2*(d*(g*x)) by ac_rfl]
  omega

#print axioms residualCancelsPhysicalChange
#print axioms carriedErrorResidual
#print axioms literalReplayResidual
#print axioms covarianceCanMaskExactly
#print axioms covarianceStrictSeparation
#print axioms calibratedCovarianceCap
#print axioms preciseWitnessRulesOutMask
#print axioms equalVarianceMaskWithFreshErrors
#print axioms fixedOldTapeCentersNewResidual
#print axioms anchoredFusionIdentity

end NoveltyWitness
