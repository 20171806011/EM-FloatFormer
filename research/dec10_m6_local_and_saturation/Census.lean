import Std
set_option autoImplicit false
set_option maxRecDepth 4000
namespace Census
def wt6 (q:Nat) : Nat := q%2+q/2%2+q/4%2+q/8%2+q/16%2+q/32%2
def ball (k a:Nat) : UInt64 := (List.range 64).foldl
  (fun s q => if wt6 (a ^^^ q) ≤ k then s ||| (1 <<< q.toUInt64) else s) 0
def onceAndTwice (B:Array (Array UInt64)) (a b c d:Nat) : UInt64 × UInt64 := (List.range 15).foldl (fun (once,twice) mask =>
  let r := ((if mask.testBit 0 then a else 0) ^^^
            (if mask.testBit 1 then b else 0) ^^^
            (if mask.testBit 2 then c else 0) ^^^
            (if mask.testBit 3 then d else 0))
  let q := B[3-wt6 mask]![r]!
  (once ||| q, twice ||| (once &&& q))) (0,0)

def all : UInt64 := 0xffffffffffffffff
def sweep (B:Array (Array UInt64)) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat
| 0, _, a, b, c, d =>
  let (x,y):=onceAndTwice B a b c d
  (1,if x == all then 1 else 0,if y == all then 1 else 0)
| k+1, lo, a, b, c, d =>
    (List.range (16-lo)).foldl (fun (p,q,r) j =>
      let t:=lo+j
      let (x,y,z):=sweep B k t (a*2+t%2) (b*2+t/2%2) (c*2+t/4%2) (d*2+t/8%2)
      (p+x,q+y,r+z)) (0,0,0)
def tab : Array (Array UInt64) :=
  ((List.range 4).map (fun k => ((List.range 64).map (ball k)).toArray)).toArray

/-- A small explicitly enumerated example has full coverage but is not
    doubly covered; the full 54,264-profile sweep is executable below. -/
theorem concrete_example : (onceAndTwice tab 63 48 16 32).1 = all ∧
                  (onceAndTwice tab 63 48 16 32).2 ≠ all := by decide

#print axioms concrete_example
end Census
def main : IO Unit := do
  let (n,c,d):=Census.sweep Census.tab 6 0 0 0 0 0
  IO.println s!"profiles={n}; missing={n-c}; full={c}; doubly covered={d}"
