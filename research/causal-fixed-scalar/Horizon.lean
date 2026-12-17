import Isometry
namespace Beacon
open Rolling

variable {d n : Nat} {A : Rule}

def Late (d : Nat) (A : Rule) (n x y : Nat) :=
  (∀ w : Word, Legal d w → w.length<n-1 → gap (through A x w) (through A y w)=0) ∧
  (∀ w : Word, Legal d w → w.length=n-1 → gap (through A x w) (through A y w)=1/4)

theorem delay (p : 0<d) (pn : 0<n) (lin : Linear d A) (per : Period A n)
    (all : Coding A n) :
    ∃ x y, x<2^n ∧ y<2^n ∧ x≠y ∧ Late d A n x y := by
  have sm := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : n-1<n)
  obtain ⟨x,hx,u⟩ := all.2.2 0 (Nat.two_pow_pos _)
  obtain ⟨y,hy,v⟩ := all.2.2 _ sm
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · intro e
    rw [e,v] at u
    have := Nat.two_pow_pos (n-1)
    omega
  · intro w l t
    rw [dichotomy,discrepancy p pn lin per _ _ l,u,v,Nat.mod_eq_of_lt (by omega : w.length<n),
      Nat.zero_testBit,Nat.testBit_two_pow_of_ne (by omega : n-1≠w.length)]
    rfl
  · intro w l t
    rw [dichotomy,discrepancy p pn lin per _ _ l,u,v,Nat.mod_eq_of_lt (by omega : w.length<n),
      Nat.zero_testBit,t,Nat.testBit_two_pow_self]
    rfl

theorem latest_pair (p : 0<d) (pn : 0<n) (lin : Linear d A) (per : Period A n)
    (scan : Scans d A n) (reach : Reaches d (2^n) n (track A)) :
    ∃ u v : Word, Legal d u ∧ Legal d v ∧ u.length=n ∧ v.length=n ∧
      track A u≠track A v ∧ Late d A n (track A u) (track A v) := by
  obtain ⟨x,y,hx,hy,e,g⟩ := delay p pn lin per (code_full p scan)
  obtain ⟨u,xu,ul,h⟩ := reach x hx
  obtain ⟨v,yv,vl,j⟩ := reach y hy
  exact ⟨u,v,xu,yv,ul,vl,by rw [h,j];exact e,by rw [h,j];exact g⟩

end Beacon

#print axioms Beacon.delay
#print axioms Beacon.latest_pair
