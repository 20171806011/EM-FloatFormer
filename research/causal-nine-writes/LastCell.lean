import EightFails
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {w : Word} {a : Nat}

def row11 (w : Word) := lowX 4 w && lowY 4 w
def pivot4 (both : Bool) := if both then 2 else 0

def finalCode (q : Nat) (both : Bool) (a : Nat) :=
  if q≤6 then a
  else if q=7 then if a≤pivot4 both then a else a-1
  else if q=8 then if a/2=3 then 4 else a/2
  else 0

def firstOf (q : Nat) (both : Bool) (z : Nat) :=
  if q≤6 then z
  else if q=7 then if z≤pivot4 both then z else z+1
  else if q=8 then if z=4 then 6 else z*2
  else 6

def uncertain (q : Nat) (both : Bool) (z : Nat) :=
  decide (8≤q ∨ q=7 ∧ z=pivot4 both)

def tag (w : Word) (a : Nat) := finalCode (fee 4 w) (row11 w) a
def rep (w : Word) (a : Nat) := firstOf (fee 4 w) (row11 w) (tag w a)
def sharedCell (w : Word) (a : Nat) := uncertain (fee 4 w) (row11 w) (tag w a)

theorem last_table : ∀ q : Fin 10, ∀ d : Bool, ∀ i : Fin 8,
    let c := finalCode q.val d i.val
    c<8 ∧ q.val+pc c≤9 ∧ firstOf q.val d c<8 ∧
    (uncertain q.val d c=false → firstOf q.val d c=i.val) := by decide +kernel

theorem last_facts (l : w.length=3) (s : a<8) :
    tag w a<8 ∧ fee 4 w + pc (tag w a) ≤9 ∧ rep w a<8 ∧
    (sharedCell w a=false → rep w a=a) := by
  have h : fee 4 w<10 := by have := fee_cap 4 w;omega
  exact last_table ⟨_,h⟩ (row11 w) ⟨a,s⟩

end Nine

#print axioms Nine.last_table
#print axioms Nine.last_facts
