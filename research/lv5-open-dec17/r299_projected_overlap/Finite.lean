import Lean
def l : List Nat := [0,3]
def r : List Nat := [0,1]
def first (xs : List Nat) := (xs.map (fun x => x % 2)).eraseDups
theorem firstBoth : first l = [0,1] ∧ first r = [0,1] := by decide
theorem sharedProjection : first (l.filter (fun x => r.contains x)) = [0] := by decide
#print axioms firstBoth
#print axioms sharedProjection
