import Std
set_option autoImplicit false
set_option maxHeartbeats 200000000
set_option maxRecDepth 12000
namespace Profiles
def wt7 (q:Nat) : Nat := q%2+q/2%2+q/4%2+q/8%2+q/16%2+q/32%2+q/64%2
def cols (a b c:Nat) : List Nat := [1,2,4,8,a,b,c]
def image (a b c:Nat) (q:Nat) : Nat :=
  (cols a b c).zipIdx.foldl (fun acc (j,i)=>if q.testBit i then acc ^^^ j else acc) 0
def coverCert (a b c:Nat) (p:Nat) : Bool :=
  (!(0::cols a b c).contains p) &&
  (((List.range 128).filter (fun q=> wt7 q=2 ∧ image a b c q=p)).length ≤ 1) &&
  ((List.range 128).any (fun q=> wt7 q≥4 ∧ image a b c q=p))
def profile (a b c:Nat) : Bool := (List.range 16).any (coverCert a b c)

def sweep : Nat → Nat → Nat → Nat → Nat → Nat
| 0,_,a,b,c => if profile a b c then 1 else 0
| k+1,lo,a,b,c =>
  ((List.range (8-lo)).map (fun j =>
       let t:=lo+j
       sweep k t (a*2+t%2) (b*2+t/2%2) (c*2+t/4%2))).sum

def countOn (f d:Nat) := ((List.range 8).filter (fun x=>
  x<(x ^^^ d) ∧ f.testBit x ≠ f.testBit (x ^^^ d))).length
theorem unbalanced3 : ∀ f : Fin 256,
    (List.range 7).any (fun i => countOn f.val (i+1) != 2) := by decide

def secondBit (v:Fin 4) : Bool := v.val.testBit 1
def four : Fin 4 → Fin 4 → Fin 4 → Fin 4 → List (Fin 4) := fun a b c d => [a,b,c,d]
theorem balanced4 : ∀ a b c d:Fin 4,
   (four a b c d).Nodup → ((four a b c d).filter secondBit).length=2 := by decide

theorem unused_case : coverCert 0 0 0 7 = true := by decide
#print axioms unbalanced3
#print axioms balanced4
#print axioms unused_case
end Profiles
def main : IO Unit := IO.println s!"obstructed sorted profiles={Profiles.sweep 4 0 0 0 0}"
