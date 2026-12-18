import Lean
theorem twoReadBudget (b : Nat) (h : 2 ≤ b) : (b-2)/2+1 = b/2 := by omega
theorem threeReadBudget (b : Nat) (h : 3 ≤ b) : (b-3)/2+1 ≤ b/2 := by omega
theorem smallDenominators :
  ((List.range 11).map fun b => 2^(b/2+1)) = [2,2,4,4,8,8,16,16,32,32,64] := by decide
#print axioms twoReadBudget
#print axioms threeReadBudget
#print axioms smallDenominators
