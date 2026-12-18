import Lean

def record (j : Bool) : Bool := j
def target (layout : Bool) : Bool := record layout

theorem notIdentified : ¬ (∃ b : Bool, ∀ layout : Bool, b = target layout) := by decide

def unanimous : Bool → Bool → Option Bool
  | a,b => if a = b then some a else none

theorem oppositeIsAmbiguous : unanimous false true = none := by decide
theorem agreementIsIdentified : unanimous false false = some false := by decide

#print axioms notIdentified
#print axioms oppositeIsAmbiguous
#print axioms agreementIsIdentified
