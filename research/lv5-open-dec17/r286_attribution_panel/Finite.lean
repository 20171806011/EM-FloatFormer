import Lean

def bit (z i : Nat) := (z / 2^i) % 2
def bitXor (x r : Nat) := (x+r)%2

def raw (z : Nat) := bitXor (bit z 0) (bit z 3)

def pred (world path z : Nat) : Nat :=
  let registry := if world = 1 then 1 else 0
  let cell := fun i => if i = 0 then bit z 1 else bit z (if world = 2 then 2 else 0)
  let native := fun a => bitXor (cell (if world = 1 then 0 else a)) (bit z 3)
  if path = 0 then raw z
  else if path = 1 then native registry
  else if path = 2 then native 1
  else if path = 3 then bitXor (cell registry) (bit z 3)
  else bitXor (cell 1) (bit z 4)

def panel (w : Nat) := (List.range 5).map (fun p =>
  ((List.range 32).filter (fun z => pred w p z = raw z)).length)

theorem panelCorrect : [panel 0,panel 1,panel 2] =
 [[32,16,32,16,16],[32,16,16,32,16],[32,16,16,16,16]] := by decide

#print axioms panelCorrect
