import Lean

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def cap (q k : Nat) : Nat := 2^k * (fac q)^2

theorem d4 : cap 2 2 < fac 4 ∧ fac 4 ≤ cap 2 3 := by decide
theorem d6 : cap 3 4 < fac 6 ∧ fac 6 ≤ cap 3 5 := by decide
theorem d8 : cap 4 6 < fac 8 ∧ fac 8 ≤ cap 4 7 := by decide
theorem d10 : cap 5 7 < fac 10 ∧ fac 10 ≤ cap 5 8 := by decide

#print axioms d4
#print axioms d6
#print axioms d8
#print axioms d10
