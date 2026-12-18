import Lean
def finish (z : Nat) := max z 238
def pass (z : Nat) := (max z 272 + z)/2
theorem reversal : finish 170 = 238 ∧ pass 170 = 221 ∧ finish 250 = 250 ∧ pass 250 = 261 := by decide
#print axioms reversal
