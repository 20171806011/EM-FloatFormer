import Mathlib.Algebra.Order.Field.Rat

/-! A small, independent finite certificate. All eight atoms are calculated from
the input bits. Tests are ordinary closed reductions in the Lean kernel. -/
namespace ThreeTicks
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def leaves : List Nat := List.range 8

def atom (i : Nat) : Nat × Nat :=
  let a := (i.testBit 2).toNat
  let b := (i.testBit 1).toNat
  let c := (i.testBit 0).toNat
  (7 + 25*c + 15*b - 7*a, 20*b + 24*a)

def coord (i : Nat) (q : Bool) : Nat := if q then (atom i).2 else (atom i).1

def gap (i j : Nat) (q : Bool) : Nat :=
  (coord i q - coord j q) + (coord j q - coord i q)

def good (L : List Nat) : Bool :=
  [false, true].all fun q =>
    [false, true].any fun a =>
      L.all fun i => L.all fun j =>
        decide (gap i j a ≤ 18 → gap i j q ≤ 9)

def ok (color : Nat → Bool) : Bool :=
  good (leaves.filter color) && good (leaves.filter fun i => !(color i))

def allowedMasks : List Nat :=
  (List.range 128).filter fun k => ok fun i => (2*k).testBit i

def f (a b c d : Bool) (state u : Bool) : Bool :=
  if state then (if u then d else c) else (if u then b else a)

def outcome (g : Bool → Bool → Bool) (i : Nat) : Bool :=
  g (g (g false (i.testBit 2)) (i.testBit 1)) (i.testBit 0)

def run3 (i : Nat) : Nat :=
  let upd := fun (m : Nat) (u : Bool) => (2*m + u.toNat) % 3
  upd (upd (upd 0 (i.testBit 2)) (i.testBit 1)) (i.testBit 0)

theorem atoms : leaves.map atom =
    [(7,0),(32,0),(22,20),(47,20),(0,24),(25,24),(15,44),(40,44)] := by
  decide +kernel

theorem all_pairs :
    (leaves.all fun i => leaves.all fun j => good [i,j]) = true := by
  decide +kernel

theorem bad_triple : good [0,1,2] = false := by
  decide +kernel

theorem public_xor : ok (fun i => xor (i.testBit 1) (i.testBit 0)) = true := by
  decide +kernel

theorem unique_mask : allowedMasks = [51] := by
  decide +kernel

theorem no_two_state : ∀ a b c d : Bool, ok (outcome (f a b c d)) = false := by
  decide +kernel

theorem three_state :
    ([0,1,2].all fun v => good (leaves.filter (fun i => run3 i == v))) = true := by
  decide +kernel

end ThreeTicks

#print axioms ThreeTicks.atoms
#print axioms ThreeTicks.all_pairs
#print axioms ThreeTicks.bad_triple
#print axioms ThreeTicks.public_xor
#print axioms ThreeTicks.unique_mask
#print axioms ThreeTicks.no_two_state
#print axioms ThreeTicks.three_state

