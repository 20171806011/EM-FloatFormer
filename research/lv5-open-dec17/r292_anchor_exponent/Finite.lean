import Lean
def err (a : Nat) :=
 (List.range (2^a)).foldl (fun s x =>
   let k := (List.range a).foldl (fun b i => b + (x / 2^i) % 2) 0
   s + min (7*3^(a-k)) (3^k)) 0
theorem counterexample : err 0 = 1 ∧ err 1 = 4 ∧ err 2 = 14 := by decide
#print axioms counterexample
