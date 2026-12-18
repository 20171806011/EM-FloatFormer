import Lean
def bit (x i : Nat) := (x / 2^i) % 2
def completed (x : Nat) :=
  ((List.range 4).foldl (fun (left, n) i =>
    if left < 3 then (left,n)
    else if bit x i = 1 then (left-3,n+1) else (left-1,n)) (7,0)).2
def histogram := (List.range 3).map fun m =>
  ((List.range 16).filter fun x => completed x = m).length
theorem counts : histogram = [1,7,8] := by decide
#print axioms counts
