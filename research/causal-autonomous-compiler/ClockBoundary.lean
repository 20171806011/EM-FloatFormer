import PhaseCell
namespace Rotor
open Rolling Bridge

variable {s b d L i : Nat} {h : Bool} {P : Device} {K : Key s d L P} {w : Reg b}

/-- Alternation needs no writable bits if time is free but one bit
without that interface. Output is required even at the empty history. -/
def alternate : Goal Bool := fun w z => z=w.length.testBit 0

theorem clocked_zero : Bridge.Writable 1 alternate 0 := by
  exact ⟨fun _ _ _ => 0,fun t _ => t.testBit 0,fun _ _ _ _ => Nat.le_refl _,fun _ _ => rfl⟩

theorem empty_reg (w : Reg 0) : w=initial 0 := by
  funext i; exact Fin.elim0 i

theorem clockless_positive : ¬OneWrite 1 alternate 0 := by
  rintro ⟨E,out,_,h⟩
  have l : out (initial 0)=false := h [] trivial
  have e : out (execute E [0])=true := h [0] ⟨trivial,Nat.zero_lt_one⟩
  rw [empty_reg (execute E [0]),l] at e
  cases e

theorem clockless_one : Best (OneWrite 1 alternate) 1 := by
  constructor
  · let E : Writer 1 := fun _ _ => 1
    refine ⟨E,fun w => w 0,fun _ _ _ _ => Nat.le_refl _,?_⟩
    intro w l
    change execute E w 0=w.length.testBit 0
    induction w with
    | nil => rfl
    | cons a w ih =>
      have next : (w.length+1).testBit 0= !(w.length.testBit 0) := by
        rw [Nat.testBit_zero,Nat.testBit_zero]
        grind
      rw [execute,Rolling.flip,List.length_cons,next,ite_eq_left (by rfl),ih l.1]
  · intro j q
    by_cases z : j=0
    · subst j;exact False.elim (clockless_positive q)
    omega

/-- Counts only old device transition calls in the displayed evaluation
order with shared subexpressions inside each of writer and reader. -/
def startCalls (K : Key s d L P) (w : Reg b) (h : Bool) :=
  if h=false ∧ K.virgin=true ∧ snap L (row K w (!h)) 0=P.seed then 0 else L

theorem evaluation {u : Reg b} {h' : Bool} {x y : Nat} {j : Nat}
    (old : Ready K w h i x) (new : Ready K u h' j y) :
    startCalls K w h≤L ∧ startCalls K u h'+j<2*L ∧
    startCalls K w h+(startCalls K u h'+j)<3*L := by
  have l := new.pos
  have t := old.pos
  unfold startCalls
  grind

end Rotor

#print axioms Rotor.clocked_zero
#print axioms Rotor.empty_reg
#print axioms Rotor.clockless_positive
#print axioms Rotor.clockless_one
#print axioms Rotor.evaluation
