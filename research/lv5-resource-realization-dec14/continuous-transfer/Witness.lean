import Margins

/- Exact eight-bin circuit: integer mass units are 1/256 per observation
   and 1/16 per old label. No random coins are used after the old seal. -/
namespace CausalGate
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def lut (x : Bool) : List Nat :=
  if x then [11,17,23,29,35,41,47,53] else [53,47,41,35,29,23,17,11]

def mass (x : Bool) (i : Nat) : Nat := (lut x)[i]?.getD 0

def request (i : Nat) : Bool := 2 ≤ i && i < 6
def act (i : Nat) : Bool := 4 ≤ i

/-- Positive second answer iff the bin is above the threshold,
    given the first continuation label and the old sign. -/
def answer (first cue : Bool) (j : Nat) : Bool :=
  (if first then (if cue then 2 else 4) else (if cue then 4 else 6)) ≤ j

def cost (x : Bool) : Nat :=
  ((List.range 8).map (fun i => if request i then mass x i else 0)).sum

def err (x cue : Bool) : Nat :=
  ((List.range 8).map (fun i => mass x i *
    (if request i then
      ((List.range 8).map (fun j => if answer (act i) cue j = x then 0 else mass x j)).sum
     else if act i = x then 0 else 256))).sum

def bit (u : Nat) (j : Nat) : Bool := u.testBit j
def hint (m j : Nat) : Bool :=
  if j = 0 then bit m 0 else if j = 1 then bit m 1 else bit m 0 != bit m 1

def weight (u m : Nat) : Nat :=
  1+2*((List.range 3).map (fun j => if hint m j = bit u j then 1 else 0)).sum

def evalRecord (u j : Nat) : Nat :=
  ((List.range 4).map (fun m => weight u m * err (bit u j) (hint m j))).sum

theorem mass_sum (x : Bool) : (lut x).sum = 256 := by cases x <;> decide +kernel
theorem allocate (x : Bool) : cost x = 128 := by cases x <;> decide +kernel
theorem predicted (x : Bool) : err x x = 13456 := by cases x <;> decide +kernel
theorem mispredicted (x : Bool) : err x (!x) = 21360 := by cases x <;> decide +kernel

theorem encoder_norm : ∀ u : Fin 8, ((List.range 4).map (weight u.val)).sum = 16 := by
  decide +kernel

theorem cue_margin : ∀ u : Fin 8, ∀ j : Fin 3,
    ((List.range 4).map (fun m => if hint m j.val = bit u.val j.val then weight u.val m else 0)).sum = 10 := by
  decide +kernel

theorem end_to_end : ∀ u : Fin 8, ∀ j : Fin 3,
    evalRecord u.val j.val * 16384 = 4105 * 16 * 256 * 256 := by
  decide +kernel

theorem gap_numeric : 4105/16384 < frontier (3/4) (1/2) (1/4) := by
  rw [risk_anchor.1]; grind

end CausalGate
