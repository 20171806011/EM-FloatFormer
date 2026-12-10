import Std

/- Exhaust all simple labelled three-bit walks from 000 to 100. -/
namespace ClockErasure

def pop (s : Nat) := ((List.range 3).filter fun i => s.testBit i).length
abbrev Profile := Nat × Nat × Nat × Nat -- erasures, counts at doubled loads 1, 3, 5

def stepOptions (s j : Nat) : List Nat :=
  let reversible := if j == 0 || s.testBit (j-1) then [0] else []
  let erase := if s.testBit j then [1] else []
  reversible ++ erase

def extend (k w : Nat) (r : Profile) : Profile :=
  let (e, a, b, c) := r
  (e + k, a + (if w == 1 then 1 else 0), b + (if w == 3 then 1 else 0),
     c + (if w == 5 then 1 else 0))

def walks : Nat → Nat → List Nat → List Profile
  | 0, s, _ => if s == 4 then [(0,0,0,0)] else []
  | fu+1, s, seen =>
      if s == 4 then [(0,0,0,0)] else
      (List.range 3).flatMap fun j =>
        let t := s ^^^ (2^j)
        if seen.contains t then [] else
        (stepOptions s j).flatMap fun k =>
          (walks fu t (t :: seen)).map (extend k (pop s + pop t))

def outcomes := walks 7 0 [0]

def classes : List Profile :=
  [(0,1,2,2), (0,1,4,2), (1,1,2,2), (1,1,4,0), (1,1,4,2),
   (2,1,2,2), (2,1,4,0), (2,1,4,2), (3,1,4,2)]

theorem complete_table :
    outcomes.length = 16 ∧
    classes.map (fun q => outcomes.count q) = [1,1,3,1,3,2,1,3,1] ∧
    outcomes.all classes.contains = true := by decide

-- Replay explicit labelled programs. Each pair is (zero-based node, erase flag).
def replay (s : Nat) (seen : List Nat) : List (Nat × Nat) → Option Profile
  | [] => if s == 4 then some (0,0,0,0) else none
  | (j,k) :: rest =>
    let t := s ^^^ (2^j)
    if j < 3 && !seen.contains t && (stepOptions s j).contains k then
      (replay t (t :: seen) rest).map (extend k (pop s + pop t))
    else none

theorem three_witnesses :
    replay 0 [0] [(0,0),(1,0),(2,0),(1,0),(0,0)] = some (0,1,2,2) ∧
    replay 0 [0] [(0,0),(1,0),(0,0),(2,0),(1,1)] = some (1,1,4,0) ∧
    replay 0 [0] [(0,0),(1,0),(0,1),(2,0),(1,1)] = some (2,1,4,0) := by decide

#print axioms complete_table
#print axioms three_witnesses
end ClockErasure
