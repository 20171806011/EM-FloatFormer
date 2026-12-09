import Std
set_option autoImplicit false
namespace Stage10ShapeContrast

/-- The exact integer numerator for alpha = 4/5 and fallback = 5S-4W. -/
theorem fixedSafeNumerator (w s : Int) :
    4*w+(5*s-4*w)=5*s := by omega

theorem warpReflectOpposite (w s : Int) : (2*s-w)-s=-(w-s) := by omega

theorem residualLengthPreserved (w s : Int) :
    ((2*s-w)-s)*((2*s-w)-s)=(w-s)*(w-s) := by
  rw [warpReflectOpposite]
  exact Int.neg_mul_neg (w-s) (w-s)

theorem complexWarpPreserved (wr wi sr si : Int) :
    (((2*sr-wr)-sr)*((2*sr-wr)-sr)+((2*si-wi)-si)*((2*si-wi)-si))
      = ((wr-sr)*(wr-sr)+(wi-si)*(wi-si)) := by
  rw [residualLengthPreserved wr sr, residualLengthPreserved wi si]

theorem archiveE1RealOnly : (2*(18 : Int)-(-18)=54) ∧ (2*(1 : Int)-1=1) := by decide

theorem decodedOldThresholdFlip :
    (-18 : Int)*(-18)+1<32*32 ∧ (54 : Int)*54+1≥32*32 := by decide

theorem archivedNuisanceReflection :
    (2*(-2 : Int)-4=-8) ∧ (2*(15 : Int)-14=16) := by decide

theorem fallbackDeltaKeepsFiveTimesNormNumerator (w s : Int) :
    w-(5*s-4*w)=5*(w-s) := by omega

#print axioms fixedSafeNumerator
#print axioms warpReflectOpposite
#print axioms residualLengthPreserved
#print axioms complexWarpPreserved
#print axioms archiveE1RealOnly
#print axioms decodedOldThresholdFlip
#print axioms archivedNuisanceReflection
#print axioms fallbackDeltaKeepsFiveTimesNormNumerator
end Stage10ShapeContrast
