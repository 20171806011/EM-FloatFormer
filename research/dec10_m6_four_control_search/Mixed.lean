import Std
namespace M6Mixed
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def bit (x i : Nat) := (x >>> i) % 2
def par (x : Nat) := bit x 0 ^^^ bit x 1 ^^^ bit x 2 ^^^ bit x 3 ^^^ bit x 4 ^^^ bit x 5 ^^^ bit x 6
def table : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => 2 | 4 => 4 | 5 => 7 | 6 => 1 | 7 => 6
  | 8 => 4 | 9 => 3 | 10 => 3 | 11 => 5 | 12 => 5 | 13 => 2 | 14 => 6 | _ => 0
def ctrl (x : Nat) := par (x &&& 15) + 2*bit x 6 + 4*par (x &&& 20) + 8*bit x 5
def word (x : Nat) := x + 128*table (ctrl x)
def read (q w : Nat) :=
  let s := bit w 5
  let h := bit w (if s = 0 then 7 else 8)
  if q=15 then h ^^^ bit w 6
  else if q=79 then h
  else if q=107 then h ^^^ s ^^^ bit w 2
  else h ^^^ s ^^^ bit w 4
theorem route : [15,79,107,127].all (fun q => (List.range 128).all
  (fun x => read q (word x) == par (x &&& q))) = true := by decide

def ctrlRows := List.range 16
theorem balanced : (List.range 8).all (fun d =>
  ((ctrlRows.filter (fun x => table x == d)).length == 2)) = true := by decide
theorem collision_in_menu : ctrlRows.all (fun a => ctrlRows.all (fun b =>
  !(decide (a<b) && table a == table b) || [3,6,7,9,11,12,13,14,15].contains (a ^^^ b))) = true := by decide

def comparator (z : Nat) := par ((z+16) &&& 11) + 2*par ((z+16) &&& 14) + 4*par ((z+16) &&& 29)
def matchWord (x : Nat) := table (ctrl x) == comparator (ctrl x)
theorem saturates : ((List.range 128).filter matchWord).length = 64 := by decide
def magnitude (x : Nat) : Int := if matchWord x == (bit x 6 == 0) then 1 else -1
theorem translate_nonzero : ((List.range 128).map magnitude).foldl (· + ·) 0 = (-32 : Int) := by decide
def columns : Array Nat := #[1,2,4,8,16,32,64,111,116,59]
def shortMasks := ((((List.range 1024).filter fun m =>
    ((List.range 10).filter fun i => bit m i == 1).length ≤ 3)).map fun m =>
    (List.range 10).foldl (fun t i => if bit m i=1 then t ^^^ columns[i]! else t) 0)
theorem missing_contrast : !(shortMasks.contains 23 || shortMasks.contains 87) = true := by decide
#print axioms route
#print axioms balanced
#print axioms collision_in_menu
#print axioms saturates
#print axioms translate_nonzero
#print axioms missing_contrast
end M6Mixed
