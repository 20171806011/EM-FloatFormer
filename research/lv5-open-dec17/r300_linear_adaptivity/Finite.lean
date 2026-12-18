import Lean
def sp (xs : List Nat) (j y : Nat) := xs.filter fun x => (x / 2^j) % 2 = y
def loss (a b : List Nat) := min a.length b.length
def nxt (a b : List Nat) (j : Nat) :=
  loss (sp a j 0) (sp b j 0) + loss (sp a j 1) (sp b j 1)
def a : List Nat := [0,0,3,3]
def b : List Nat := [0,1,4,5]
def fixed (j k : Nat) := nxt (sp a j 0) (sp b j 0) k + nxt (sp a j 1) (sp b j 1) k
def adaptive (j k l : Nat) :=
 min (nxt (sp a j 0) (sp b j 0) k) (nxt (sp a j 0) (sp b j 0) l) +
 min (nxt (sp a j 1) (sp b j 1) k) (nxt (sp a j 1) (sp b j 1) l)
theorem fixedMass : [fixed 0 1,fixed 0 2,fixed 1 2]=[2,2,2] := by decide
theorem adaptiveMass : [adaptive 0 1 2,adaptive 1 0 2,adaptive 2 0 1]=[1,2,2] := by decide
#print axioms fixedMass
#print axioms adaptiveMass
