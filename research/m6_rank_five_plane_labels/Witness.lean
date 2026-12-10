import Std
set_option maxHeartbeats 0
set_option maxRecDepth 30000
namespace M6RankFive

def words : List Nat := List.range 128
def small : List Nat := List.range 7
def wt (x : Nat) := (small.map (fun i => (x >>> i) &&& 1)).sum
def dot (x y : Nat) := wt (x &&& y) % 2
def short : List Nat := [0,1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,36,40,48,64,65,66,68,72,80,96]
def high := words.filter (fun q => 4 ≤ wt q)
def ker : List Nat := [0,3,125,126]
def planes : List (List Nat) := [
  [0,5,9,12],[17,20,24,29],[1,4,16,21],[8,13,25,28],
  [32,41,49,56],[37,44,52,61],[33,36,40,45],[48,53,57,60]]
def labeledRows : List (List Nat) :=
  planes.map (fun p => p.flatMap (fun k => ker.map (k ^^^ ·)))
def label (x : Nat) : Nat :=
  ((List.range 8).find? fun i => (labeledRows[i]?.getD []).contains x).getD 8

theorem short_masks_exact : words.filter (fun r => wt r ≤ 2) = short := by decide
theorem classes_are_partition :
    (words.all fun x => (labeledRows.filter (·.contains x)).length == 1) = true := by decide
theorem affine_planes :
    planes.all (fun p => p.length == 4 && p.all (fun x =>
      p.all fun y => p.all fun z => p.contains (x ^^^ y ^^^ z))) = true := by decide

def good (p : List Nat) := high.all fun q =>
  short.any (fun r => p.all fun x => dot (q ^^^ r) (x ^^^ (p.headD 0)) == 0)
theorem all_local_tasks_pass : labeledRows.all good = true := by decide
theorem not_affine_labels : label 9 ≠ label 1 ^^^ label 8 ^^^ label 0 := by decide
theorem exact_period_kernel :
  words.filter (fun d => words.all (fun x => label (x ^^^ d) == label x)) = ker := by decide

/-- For a real raw bank plus three addressable slots, candidates are narrowed by
bit-mask intersection; the oracle tries every useful address. -/
def bankBits (x : Nat) := x ||| (label x <<< 7)
def maskWhere (f : Nat → Bool) := words.foldl (fun a x => if f x then a ||| (1 <<< x) else a) 0
def addressMasks : List Nat := (List.range 10).map (fun i => maskWhere fun x => ((bankBits x >>> i) &&& 1) == 1)
def full : Nat := (1 <<< 128) - 1
def feasible (truth : Nat) (d mask : Nat) : Bool :=
  if (mask &&& truth == 0) || (mask &&& truth == mask) then true else
  match d with
  | 0 => false
  | d+1 => addressMasks.any fun a =>
    let yes := a &&& mask
    let no := mask ^^^ yes
    yes != 0 && no != 0 && feasible truth d yes && feasible truth d no
def queryMask (q : Nat) := maskWhere (fun x => dot q x == 1)
theorem global_query39_fails : feasible (queryMask 39) 3 full = false := by decide

def piecewiseQuery (x : Nat) := if dot 1 x == 0 then dot 2 x else dot 4 x
def gatedOld : List Nat := words.filter (fun x => dot 15 x == piecewiseQuery x)
theorem zero_root_works : gatedOld.all (fun x =>
   dot 15 x == (if dot 1 x == 0 then dot 2 x else dot 4 x)) = true := by decide
theorem no_fixed_two_on_gated_old :
  small.all (fun i => small.all (fun j => gatedOld.any (fun x => gatedOld.any (fun y =>
    dot (1 <<< i) x == dot (1 <<< i) y && dot (1 <<< j) x == dot (1 <<< j) y &&
    dot 15 x != dot 15 y)))) = true := by decide

#print axioms short_masks_exact
#print axioms classes_are_partition
#print axioms affine_planes
#print axioms all_local_tasks_pass
#print axioms not_affine_labels
#print axioms exact_period_kernel
#print axioms global_query39_fails
#print axioms zero_root_works
#print axioms no_fixed_two_on_gated_old
end M6RankFive
