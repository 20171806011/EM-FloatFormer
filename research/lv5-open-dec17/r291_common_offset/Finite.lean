import Lean
def wt (x n : Nat) :=
  (List.range n).foldl (fun s i => s + (x / 2^i) % 2) 0
def errors (n good : Nat) :=
  (List.range (2^n)).foldl (fun s x =>
    let k := wt x n
    if 2*k > n then s+good^(n-k) else s) 0
theorem counts : errors 5 3 = 106 ∧ errors 3 7 = 22 := by decide
#print axioms counts
