import Std
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Directions
def wt7 (q:Nat) : Nat := q%2+q/2%2+q/4%2+q/8%2+q/16%2+q/32%2+q/64%2
def high : List Nat := (List.range 128).filter (fun q=> wt7 q ≥ 4)
def short : List Nat := (List.range 128).filter (fun q=> wt7 q ≤ 2)
def push (cols:List Nat) (q:Nat) :=
  cols.zipIdx.foldl (fun acc (a,i)=>if q.testBit i then acc ^^^ a else acc) 0
def image (cols:List Nat) : Array Nat := ((List.range 128).map (push cols)).toArray

-- Store each short preimage visibly: a list of length one is a forced XOR.
def buckets (P:Array Nat) : Array (List Nat) :=
  short.foldl (fun B r=>let k:=P[r]!; B.set! k (r::B[k]!)) (Array.replicate 16 [])
def spans (S:List Nat) (d:Nat) : List Nat :=
  if S.contains d then S else S ++ S.map (· ^^^ d)
def witness (P:Array Nat) : Nat :=
  let R:=buckets P
  if high.any (fun q=>R[P[q]! ]!.isEmpty) then 0
  else
    let S:=high.foldl (fun S q=>
      match R[P[q]!]! with | [r] => spans S (q ^^^ r) | _ => S) [0]
    if S.length==8 then 1 else 2

def project (a b c e d:Nat) : List Nat :=
  [1,2,4,a+8*(d%2),b+8*(d/2%2),c+8*(d/4%2),e+8*(d/8%2)]
def variants (a b c e:Nat) : Nat × Nat :=
  (List.range 15).foldl (fun (ok,fail) j =>
    match witness (image (project a b c e (j+1))) with
    | 1 => (1+ok,fail)
    | 2 => (ok,1+fail)
    | _ => (ok,fail)) (0,0)

def sweep : Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat)
| 0,_,a,b,c,e => [variants a b c e]
| k+1,lo,a,b,c,e =>
  (List.range (16-lo)).flatMap (fun j=>
    let t:=lo+j
    sweep k t (2*a+t%2) (2*b+t/2%2) (2*c+t/4%2) (2*e+t/8%2))

-- Illustrative admissible-flat witness; the census below is executable.
theorem concrete_zero_projection_has_no_collision :
   variants 0 0 0 0 = (0,0) := by decide

#print axioms concrete_zero_projection_has_no_collision
end Directions

def main : IO Unit := do
  let xs:=Directions.sweep 3 0 0 0 0 0
  IO.println s!"profiles={xs.length}; allowed directions={(xs.map Prod.fst).sum}; rank failures={(xs.map Prod.snd).sum}"
  IO.println s!"histogram={((List.range 16).map (fun v => (xs.filter (fun x=>x.1==v)).length))}"
