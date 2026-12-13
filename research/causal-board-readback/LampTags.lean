import TightBoard
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k m R Q t : ℕ} {d : Machine k m} {x y : World k}

def pos (k : ℕ) (a b : Bool) : Lamp k := (Sum.inr (a,b),true)
def neg (k : ℕ) (a b : Bool) : Lamp k := (Sum.inr (a,b),false)
def readyBoard (x : World k) : Board (Wire k) :=
  insert (pos k (!x.2.1) true) (insert (pos k (!x.2.1) false) (segment x k))

theorem ready_size (x : World k) : (readyBoard x).card=k+2 := by
  have a : pos k (!x.2.1) false∉segment x k := by simp [segment_row,pos]
  have b : pos k (!x.2.1) true∉insert (pos k (!x.2.1) false) (segment x k) := by
    simp [segment_row,pos]
  rw [readyBoard,card_insert_of_notMem b,card_insert_of_notMem a,segment_size,min_self]

theorem positive (x : World k) (u : Bool) : pos k (!x.2.1) u∈readyBoard x := by
  cases u <;> simp [readyBoard]

theorem ready_header (x : World k) (j : Fin k) :
    (Sum.inl j,x.1 j)∈readyBoard x := by
  simp [readyBoard,segment_row]

theorem before_c (ok : Runs d R Q) (x : World k) :
    d.board x (k+2)=readyBoard x := by
  apply eq_of_subset_of_card_le _ (by rw [tight_size ok x (by omega),ready_size])
  rintro ⟨j,a⟩ g
  have truth := (belongs _ _ _).mp (clean ok x (show k+2≤k+4 by omega) g)
  cases j with
  | inl j =>
    rw [←truth];exact ready_header x j
  | inr z =>
    have diff : z.1≠x.2.1 := by
      intro e
      have hit (b : Bool) : word (x.1,x.2.1,b) (Sum.inr z)=a := by
        have h := same_before_c (x:=x) (y:=(x.1,x.2.1,b)) ok rfl rfl
        rw [h] at g
        exact (belongs _ _ _).mp (clean ok _ (by omega) g)
      have no := (hit z.2).trans (hit (!z.2)).symm
      simp [word,Prod.ext_iff,e] at no
    have ne : z≠x.2 := fun h => diff (congrArg Prod.fst h)
    have flip : z.1=(!x.2.1) := by cases h : z.1 <;> cases g : x.2.1 <;> simp_all
    have eq : z=(!x.2.1,z.2) := Prod.ext flip rfl
    have one : true=a := by simpa [word,ne] using truth
    rw [←one,eq]
    exact positive _ _

def payloadName : Lamp k → Payload
  | (.inl _,_) => (false,false)
  | (.inr (b,u),a) => (b,if a then !u else u)

def firstName : Lamp k → Bool
  | (.inl _,_) => false
  | (.inr (b,_),_) => !b

theorem middle_info (x : World k) (a : Lamp k)
    (now : a∈readyBoard x) (fresh : a∉segment x k) :
    firstName a=x.2.1 := by
  simp only [readyBoard,mem_insert] at now
  rcases now with rfl|rfl|h
  · simp [firstName,pos]
  · simp [firstName,pos]
  exact (fresh h).elim

theorem end_info (x : World k) (a : Lamp k)
    (now : a∈ideal (word x)) (fresh : a∉readyBoard x) :
    payloadName a=x.2 := by
  obtain ⟨i,b,c⟩ := x
  rcases a with ⟨j,s⟩
  rw [belongs] at now
  cases j with
  | inl j =>
    rw [←now] at fresh
    exact (fresh (ready_header _ _)).elim
  | inr z =>
    obtain ⟨p,q⟩ := z
    rw [←now] at fresh ⊢
    cases b <;> cases c <;> cases p <;> cases q <;>
      simp [word,payloadName,readyBoard,pos] at fresh ⊢

theorem middle_command (ok : Runs d R Q) (x : World k) :
    firstName (d.emit x (k+1))=x.2.1 := by
  apply middle_info
  · rw [←before_c ok]
    exact lit ok _ (by omega)
  rw [←at_gate ok]
  exact fun h => new_lamp ok x (by omega) (sub_board ok x (by omega) (by omega) h)

theorem end_command (ok : Runs d R Q) (x : World k) (a : k+2≤t) (b : t<k+4) :
    payloadName (d.emit x t)=x.2 := by
  apply end_info _ _ (true_lamp ok x b)
  rw [←before_c ok]
  exact fun h => new_lamp ok x b (sub_board ok x a b.le h)

#print axioms ready_size
#print axioms positive
#print axioms ready_header
#print axioms before_c
#print axioms middle_info
#print axioms end_info
#print axioms middle_command
#print axioms end_command
end Reveal.Acquire.Feedback
