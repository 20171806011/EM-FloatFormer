import Lean
def certified (a b : Bool) := (a != b)
theorem exactlyTwo : ([false,true].flatMap fun a =>
  [false,true].map fun b => certified a b) = [false,true,true,false] := by decide
theorem differingDirectZero (a b : Bool) (h : a ≠ b) :
    ([a,b].filter (fun c => c = a)).length = 1 := by
  cases a <;> cases b <;> simp_all
#print axioms exactlyTwo
#print axioms differingDirectZero
