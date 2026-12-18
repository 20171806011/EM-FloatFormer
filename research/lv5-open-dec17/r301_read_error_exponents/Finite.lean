import Lean
def bit (x i : Nat) := (x / 2^i) % 2
def evenTail (x : Nat) := ((bit x 1 + bit x 2 + bit x 3) % 2 == 0)
def trace (x : Nat) := x &&& (if bit x 1 = 1 then 14 else 7)
def supported := (List.range 16).filter fun x => evenTail x
theorem adaptiveCommonLeaf : (supported.filter fun x =>
  trace x == trace 0 || trace x == trace 15) = [0] := by decide
theorem largerSupport : supported.length = 8 := by decide
#print axioms adaptiveCommonLeaf
#print axioms largerSupport
