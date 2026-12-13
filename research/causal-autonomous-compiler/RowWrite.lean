import PreludeKey
namespace Rotor
open Rolling Bridge

variable {s b L d i j a v : Nat} {P : Device} {h : Bool} {w : Reg b}
    {K : Key s d L P}

def want (K : Key s d L P) (w : Reg b) (h : Bool) (i a : Nat) :=
  pair a ((originAt K w h).testBit i)
def change (K : Key s d L P) (w : Reg b) (h : Bool) (i a : Nat) :=
  row K w h i ^^^ want K w h i a
def act (K : Key s d L P) (w : Reg b) (h : Bool) (i a : Nat) :=
  wire s (block L h i) (change K w h i a)
def push (K : Key s d L P) (w : Reg b) (h : Bool) (i a : Nat) :=
  flip w (act K w h i a)

theorem change_bound (K : Key s d L P) (w : Reg b) (h : Bool) (cap : d≤2^s)
    (l : i<L) (t : a<d) : change K w h i a<cellSize s :=
  Nat.xor_lt_two_pow (row_bounded K w h l) (pair_bound cap t _)

theorem act_bound (K : Key s d L P) (w : Reg b) (h : Bool) (cap : d≤2^s)
    (size : wires s L≤b) (l : i<L) (t : a<d) : act K w h i a≤b :=
  wire_bound size (room l h) (change_bound K w h cap l t)

theorem cancel_code (z k u : Nat) : z ^^^ (z ^^^ k ^^^ u) ^^^ k=u := by
  rw [Nat.xor_assoc z k u,xor_cancel,Nat.xor_comm k,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

theorem pushed (cap : d≤2^s) (size : wires s L≤b) (l : i<L) (t : a<d)
    (K : Key s d L P) (w : Reg b) (h : Bool) :
    row K (push K w h i a) h i=want K w h i a := by
  rw [row,ite_eq_left l,push,act,
    data_here w (change_bound K w h cap l t) (act_bound K w h cap size l t),
    change,row,ite_eq_left l,cancel_code]

theorem pushed_earlier (cap : d≤2^s) (size : wires s L≤b) (l : i<L) (t : a<d)
    (K : Key s d L P) (w : Reg b) (h : Bool) (u : j<i) :
    row K (push K w h i a) h j=row K w h j := by
  have e : block L h i≠block L h j := by unfold block; split <;> omega
  rw [row,row,push,act,
    data_else w (change_bound K w h cap l t) (act_bound K w h cap size l t) e]

theorem pushed_old (cap : d≤2^s) (size : wires s L≤b) (l : i<L) (t : a<d)
    (K : Key s d L P) (w : Reg b) (h : Bool) :
    row K (push K w h i a) (!h)=row K w (!h) := by
  funext j
  by_cases u : j<L
  · have e : block L h i≠block L (!h) j := by cases h <;> simp [block] <;> omega
    rw [row,row,push,act,
      data_else w (change_bound K w h cap l t) (act_bound K w h cap size l t) e]
  · rw [row,row,ite_eq_right u,ite_eq_right u]

theorem fixed_origin (cap : d≤2^s) (size : wires s L≤b) (l : i<L) (t : a<d)
    (K : Key s d L P) (w : Reg b) (h : Bool) :
    originAt K (push K w h i a) h=originAt K w h := by
  rw [originAt,originAt,pushed_old cap size l t]

end Rotor

#print axioms Rotor.change_bound
#print axioms Rotor.act_bound
#print axioms Rotor.cancel_code
#print axioms Rotor.pushed
#print axioms Rotor.pushed_earlier
#print axioms Rotor.pushed_old
#print axioms Rotor.fixed_origin
