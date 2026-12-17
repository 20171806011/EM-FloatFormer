import Std
namespace CoherentCoordinates

-- Integer phase numerators, to be interpreted modulo a turn after equality.
theorem insideWindowUnchanged (x y windowPhase : Int) :
    (y+windowPhase)-(x+windowPhase)=y-x := by omega

theorem boundaryStepTransforms (x y left right : Int) :
    (y+right)-(x+left) = y-x+(right-left) := by omega

theorem matchedReferenceCancels (signal reference common : Int) :
    (signal+common)-(reference+common) = signal-reference := by omega

-- Frequencies are rescaled normalized numerators. This removes shared LO bias.
theorem twoToneEliminatesLO {f1 f2 lo F d1 d2 : Int}
    (h1 : d1*F=f1-lo) (h2 : d2*F=f2-lo) :
    (d2-d1)*F=f2-f1 := by
  rw [Int.sub_mul,h1,h2]
  omega

theorem identifiedRate {d rate₁ rate₂ spacing : Int} (distinct : d ≠ 0)
    (h1 : d*rate₁=spacing) (h2 : d*rate₂=spacing) : rate₁=rate₂ := by
  have z : d*(rate₁-rate₂)=0 := by rw [Int.mul_sub,h1,h2,Int.sub_self]
  have e : d=0 ∨ rate₁-rate₂=0 := Int.mul_eq_zero.mp z
  omega

-- Normalized frequencies 1/10 and 2/10: distinct physical situations, same phases.
theorem oneToneHardwareAmbiguity :
    (1000 : Int) = 10*(100-0) ∧ 2*1000 = 10*(200-0) ∧
    (1200 : Int) = 10*(100-(-20)) ∧ 2*1200 = 10*(220-(-20)) ∧
    (1000 : Int) ≠ 1200 ∧ (200 : Int) ≠ 220 := by decide

theorem nominalMetadataBias :
    125*1000 = (100 : Int)*1250 ∧ (100 : Int) ≠ 125 := by decide

#print axioms insideWindowUnchanged
#print axioms boundaryStepTransforms
#print axioms matchedReferenceCancels
#print axioms twoToneEliminatesLO
#print axioms identifiedRate
#print axioms oneToneHardwareAmbiguity
#print axioms nominalMetadataBias

end CoherentCoordinates
