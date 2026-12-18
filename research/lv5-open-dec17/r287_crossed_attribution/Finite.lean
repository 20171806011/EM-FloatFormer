import Lean

def bit (z i : Nat) := (z / 2^i) % 2
def px (a b : Nat) := (a+b)%2
def answer (z : Nat) := px (bit z 0) (bit z 4)
def modelCell (w i z : Nat) : Nat :=
  if i = 0 then bit z 1
  else if i = 1 then bit z (if w = 0 then 0 else 2)
  else if w = 2 then px (px (bit z 0) (bit z 1)) (bit z 2)
  else bit z 3
def score (w arm : Nat) :=
  ((List.range 32).filter (fun z =>
    px (modelCell w (if bit arm 0 = 1 then bit arm 1 else 0) z) (bit z 4) = answer z)).length
def scores (w : Nat) := (List.range 4).map (score w)
theorem crossed : [scores 0,scores 1,scores 2] =
  [[16,16,16,32],[16,16,16,16],[16,16,16,16]] := by decide
def fullParityScore (w : Nat) :=
  ((List.range 32).filter (fun z =>
    px (px (px (modelCell w 0 z) (modelCell w 1 z)) (modelCell w 2 z)) (bit z 4) = answer z)).length
theorem jointCoverage : [fullParityScore 1,fullParityScore 2] = [16,32] := by decide
#print axioms crossed
#print axioms jointCoverage
