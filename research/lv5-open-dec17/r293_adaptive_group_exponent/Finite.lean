import Lean
theorem midpointFirst : 1*9 = 3^2 := by decide
theorem midpointContinue : 36*1 = 6^2 ∧ 9*4 = 6^2 := by decide
theorem asymmetric : 9 < (3*64)/16 := by decide
#print axioms midpointFirst
#print axioms midpointContinue
#print axioms asymmetric
