import CoordinateList
namespace Reveal.Acquire.Feedback
open Finset
open scoped Classical
variable {k m t : ℕ}

def firstBoard (x : World k) := insert (pos k (!x.2.1) false) (segment x k)
def lastBoard (x : World k) := insert (neg k x.2.1 x.2.2) (readyBoard x)

def trace (x : World k) (t : ℕ) : Board (Wire k) :=
  if t≤k then segment x t
  else if t=k+1 then firstBoard x
  else if t=k+2 then readyBoard x
  else if t=k+3 then lastBoard x
  else ideal (word x)

def names (m : ℕ) (x : World k) (t : ℕ) : Bits m :=
  if t≤k then prefixBits m x t
  else if t≤k+2 then store m x.2.1 false
  else if t=k+3 then store m x.2.1 x.2.2
  else blank m

theorem digit_write (x : World k) (h : t<k) :
    segment x (t+1)=insert ((Sum.inl ⟨t,h⟩,x.1 ⟨t,h⟩) : Lamp k) (segment x t) := by
  ext a
  rw [segment_row,mem_insert,segment_row]
  constructor
  · rintro ⟨i,m,rfl⟩
    by_cases e : i.val=t
    · have p : i=⟨t,h⟩ := Fin.ext e
      left;rw [p]
    exact Or.inr ⟨i,by omega,rfl⟩
  rintro (rfl|⟨j,le,rfl⟩)
  · exact ⟨⟨t,h⟩,Nat.lt_succ_self _,rfl⟩
  exact ⟨j,by omega,rfl⟩

theorem last_write (x : World k) :
    ideal (word x)=insert (pos k x.2.1 (!x.2.2)) (lastBoard x) := by
  obtain ⟨i,b,c⟩ := x
  ext ⟨j,a⟩
  cases j with
  | inl j =>
    simp [belongs,word,lastBoard,readyBoard,neg,pos,segment_row]
  | inr z =>
    obtain ⟨u,v⟩ := z
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;>
      simp [belongs,word,lastBoard,readyBoard,neg,pos,segment_row]

theorem read_initial (x : World k) :
    bit (firstBoard x) (pos k false false)=x.2.1 := by
  obtain ⟨i,b,c⟩ := x
  cases b <;> simp [bit,firstBoard,pos,segment_row]

theorem read_second (x : World k) :
    bit (readyBoard x) (pos k false false)=x.2.1 := by
  obtain ⟨i,b,c⟩ := x
  cases b <;> simp [bit,readyBoard,pos,segment_row]

theorem read_last_b (x : World k) :
    bit (lastBoard x) (pos k false false)=x.2.1 := by
  obtain ⟨i,b,c⟩ := x
  cases b <;> simp [bit,lastBoard,readyBoard,pos,neg,segment_row]

theorem read_last_c (x : World k) :
    (! bit (lastBoard x) (neg k x.2.1 false))=x.2.2 := by
  obtain ⟨i,b,c⟩ := x
  cases c <;> simp [bit,lastBoard,readyBoard,pos,neg,segment_row]

theorem final_trace (x : World k) (le : k+4≤t) : trace x t=ideal (word x) := by
  simp [trace,show ¬t≤k by omega,show t≠k+1 by omega,show t≠k+2 by omega,
    show t≠k+3 by omega]

#print axioms digit_write
#print axioms last_write
#print axioms read_initial
#print axioms read_second
#print axioms read_last_b
#print axioms read_last_c
#print axioms final_trace
end Reveal.Acquire.Feedback
