import Automaton
namespace Rotor
open Rolling Bridge

variable {s b L d i n : Nat} {P : Device}

structure Key (s d L : Nat) (P : Device) where
  tape : Tape
  virgin : Bool
  small : ∀ i, i<L → tape i<cellSize s
  trim : ∀ i, L≤i → tape i=0
  ready : startAt d L P virgin false tape=P.seed
  reserved : virgin=true → ¬Pre d L P

theorem key_exists (p : 0<d) (cap : d≤2^s) (h : Finite d L P) :
    Nonempty (Key s d L P) := by
  by_cases q : Pre d L P
  · obtain ⟨z,f,l,a,e⟩ := q
    refine ⟨⟨prelude L z f,false,?_,?_,?_,?_⟩⟩
    · intro i u
      rw [prelude,ite_eq_left u]
      exact pair_bound cap (a _ u) _
    · intro i u; rw [prelude,ite_eq_right (by omega : ¬i<L)]
    · simp only [startAt,Bool.false_eq_true,and_false,false_and,ite_false]
      exact (prelude_image P l a).trans e
    · intro j;cases j
  · refine ⟨⟨prelude L P.seed (fun _ => 0),true,?_,?_,?_,fun _ => q⟩⟩
    · intro i u
      rw [prelude,ite_eq_left u]
      exact pair_bound cap p _
    · intro i u;rw [prelude,ite_eq_right (by omega : ¬i<L)]
    · rw [startAt,prelude_snap _ h.init,ite_eq_left ⟨rfl,rfl,rfl⟩]

def row (K : Key s d L P) (w : Reg b) (h : Bool) (i : Nat) :=
  if i<L then data s w (block L h i) ^^^ K.tape i else 0

def originAt (K : Key s d L P) (w : Reg b) (h : Bool) :=
  startAt d L P K.virgin h (row K w (!h))

theorem virgin_row (K : Key s d L P) (h : Bool) (b : Nat) : row K (initial b) h=K.tape := by
  funext i
  by_cases t : i<L
  · simp [row,t,data,read_initial]
  · rw [row,ite_eq_right t,K.trim i (by omega)]

theorem virgin_origin (K : Key s d L P) (b : Nat) :
    originAt K (initial b) false=P.seed := by
  rw [originAt,virgin_row,K.ready]

theorem row_bounded (K : Key s d L P) (w : Reg b) (h : Bool) (u : i<L) :
    row K w h i<cellSize s := by
  rw [row,ite_eq_left u]
  exact Nat.xor_lt_two_pow (data_bound _ _ _) (K.small _ u)

theorem reserved_no_image (K : Key s d L P) (p : 0<d) (a : K.virgin=true) (u : Tape) :
    image d L P u≠P.seed := fun e => K.reserved a (image_pre p e)

end Rotor

#print axioms Rotor.key_exists
#print axioms Rotor.virgin_row
#print axioms Rotor.virgin_origin
#print axioms Rotor.row_bounded
#print axioms Rotor.reserved_no_image
