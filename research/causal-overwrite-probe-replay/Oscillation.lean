import Sharp
namespace Revise.Replay
open Finset
noncomputable section
variable {d : ℕ} {U : Type} {F : Table d U} {p : State d U}

/-- Two genuine insertions from reachable histories reverse the same two names. -/
def flipsBothWays (F : Table d U) (p : State d U) :=
  ∃ (u v : U) (X : Bits d) (i : Fin d), u≠v ∧ i∉X ∧
    Reach F p u X ∧ Reach F p v X ∧
    result (F u i true) X=v ∧ result (F v i true) X=u

theorem order_obstruction [PartialOrder U] (f : flipsBothWays F p) : ¬rising F p := by
  rintro up
  obtain ⟨u,v,X,i,e,n,a,b,c,g⟩ := f
  have one := up _ _ a i n
  have two := up _ _ b i n
  rw [c] at one
  rw [g] at two
  exact e (le_antisymm one two)

/-- Deliberately redundant: flip two positive names whenever the result is nonempty. -/
def alternate : Table 2 (Fin 3) := fun u i b => gather (univ : Bits 2).toList
  (fun X => if (write X i b).Nonempty then (if u=1 then 2 else 1) else 0)

def answerAlt (u : Fin 3) : Tree 2 := .reply (decide (u≠0))
def startAlt : State 2 (Fin 3) := (0,∅)

theorem alt_eval (u : Fin 3) (i : Fin 2) (b : Bool) (X : Bits 2) :
    result (alternate u i b) X=
      if (write X i b).Nonempty then (if u=1 then 2 else 1) else 0 := by
  simp [alternate,gather_result]

theorem alt_legal :
    paid alternate startAlt 2 ∧ budget answerAlt 0 ∧ solves alternate answerAlt startAlt ∧
    ownOnClear alternate startAlt := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u X _ i b;simp [alternate,gather_cost]
  · intro u;simp [answerAlt,depth]
  · intro u X h
    cases h with
    | initial => simp [answerAlt,read,startAlt]
    | @step v Y a i b =>
      rw [alt_eval]
      by_cases m : (write Y i b).Nonempty
      · by_cases e : v=1 <;> simp [answerAlt,read,m,e]
      · simp [answerAlt,read,m]
  · intro u X _ i _
    simp [alternate,gather_touch]

theorem alt_cycle : flipsBothWays alternate startAlt := by
  have first : Reach alternate startAlt 1 {0} := by
    have a := (Reach.initial (F:=alternate) (p:=startAlt)).step 0 true
    simpa [alt_eval,write,startAlt] using a
  have second : Reach alternate startAlt 2 {0} := by
    simpa [alt_eval,write] using first.step 0 true
  exact ⟨1,2,{0},1,by decide,by simp,first,second,by simp [alt_eval,write]⟩

#print axioms order_obstruction
#print axioms alt_eval
#print axioms alt_legal
#print axioms alt_cycle
end
end Revise.Replay
