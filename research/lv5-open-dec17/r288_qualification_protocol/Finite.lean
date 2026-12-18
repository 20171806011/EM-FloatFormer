import Lean
def bit (z i : Nat) := (z / 2^i) % 2
def truth (z : Nat) := (bit z 0 + bit z 3) % 2
def arm (a z : Nat) :=
  if a = 0 then truth z else if a < 4 then (bit z 1 + bit z 3) % 2
  else if a = 4 then (bit z 0 + bit z 3) % 2 else (bit z 0 + bit z 4) % 2
def vector : List Nat := (List.range 6).map fun a =>
  ((List.range 32).filter fun z => arm a z = truth z).length
theorem exactCounts : vector = [32,16,16,16,32,16] := by decide
#print axioms exactCounts
