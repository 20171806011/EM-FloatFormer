import Relax
import Mathlib.Data.Fintype.EquivFin
namespace Reveal
open Finset
variable {k t : ℕ}

abbrev Main (k : ℕ) := Fin 4 × Fin k
abbrev Aux (k : ℕ) := Fin (4*k+1)
abbrev Rows (k : ℕ) := Main k ⊕ Aux k

structure Case (k : ℕ) where
  major : Bool
  spare : Bool
  err : Finset (Main k)
  few : err.card≤k

def cleanCase (k : ℕ) (s : Bool) : Case k := ⟨s,s,∅,by simp⟩
def direction (e : Case k) : Truth (Rows k)
  | .inl j => if j∈e.err then !e.major else e.major
  | .inr _ => e.spare

open scoped Classical
noncomputable def book (k : ℕ) : Book (Rows k) :=
  univ.filter fun w => ∃ e : Case k, direction e=w

noncomputable def stream (k : ℕ) : Process (book k) (Case k) Bool where
  goal := direction
  signal e t :=
    if t=k then e.major
    else if t=3*k then e.spare
    else if 3*k<t then
      if h : t-(3*k+1)<Fintype.card (Main k) then
        decide ((Fintype.equivFin (Main k)).symm ⟨t-(3*k+1),h⟩∈e.err)
      else false
    else false
  inside e := mem_filter.mpr ⟨mem_univ _,e,rfl⟩
  full _ m := (mem_filter.mp m).2

theorem main_size (k : ℕ) : Fintype.card (Main k)=4*k := by
  simp [Main,Fintype.card_prod]

theorem row_size (k : ℕ) : Fintype.card (Rows k)=8*k+1 := by
  rw [Fintype.card_sum,main_size]
  simp only [Aux,Fintype.card_fin]
  omega

theorem same_start (e f : Case k) : same (stream k) k e f := by
  intro t h
  simp [stream,ne_of_lt h,show t≠3*k by omega,show ¬3*k<t by omega]

theorem same_group {e f : Case k} (h : e.major=f.major) :
    same (stream k) (3*k) e f := by
  intro t g
  simp [stream,h,ne_of_lt g,show ¬3*k<t by omega]

theorem got_major {e f : Case k} (s : same (stream k) t e f)
    (time : k<t) : e.major=f.major := by
  simpa [stream] using s _ time

theorem got_spare (pos : 0<k) {e f : Case k} (s : same (stream k) t e f)
    (time : 3*k<t) : e.spare=f.spare := by
  simpa [stream,show 3*k≠k by omega] using s _ time

theorem got_all (pos : 0<k) {e f : Case k} (s : same (stream k) t e f)
    (time : 7*k+1≤t) : e=f := by
  have a := got_major s (by omega)
  have c := got_spare pos s (by omega)
  have g : e.err=f.err := by
    ext j
    let i := Fintype.equivFin (Main k) j
    have le : i.val<4*k := by rw [←main_size];exact i.isLt
    have x := s (3*k+1+i.val) (by omega)
    have h : 3*k+1+i.val-(3*k+1)<Fintype.card (Main k) := by
      rw [Nat.add_sub_cancel_left]
      exact i.isLt
    simp only [stream,show 3*k+1+i.val≠k by omega,
      show 3*k+1+i.val≠3*k by omega,show 3*k<3*k+1+i.val by omega,
      ite_false,ite_true,dite_eq_left h] at x
    simpa [i] using x
  cases e;cases f
  simp_all

#print axioms main_size
#print axioms row_size
#print axioms same_start
#print axioms same_group
#print axioms got_major
#print axioms got_spare
#print axioms got_all
end Reveal
