import WindowWords
namespace Window
open Rolling Bridge Beacon

variable {u v : Word} {n k : Nat}

def serial : Word → Nat
  | [] => 0
  | i::w => 8*serial w+i

theorem serial_law (a : Legal 8 u) :
    serial u<8^u.length ∧ digits 8 u.length (serial u)=u := by
  induction u with
  | nil => exact ⟨by decide,rfl⟩
  | cons i u ih =>
    obtain ⟨z,t⟩ := ih a.1
    have c := a.2
    rw [serial,List.length_cons,Nat.pow_succ,digits,Nat.mul_add_mod,
      Nat.mod_eq_of_lt c,Nat.mul_add_div (by decide :0<8),Nat.div_eq_of_lt c,Nat.add_zero,t]
    exact ⟨by omega,rfl⟩

def side (n : Nat) (w : Word) := decode (3*n) (serial w)

theorem side_unique (p : Legal 8 u) (q : Legal 8 v) (l : u.length=n)
    (m : v.length=n) (g : side n u=side n v) : u=v := by
  obtain ⟨a,c⟩ := serial_law p
  obtain ⟨r,s⟩ := serial_law q
  rw [l] at a c
  rw [m] at r s
  have b : serial u=serial v := by
    apply eq_bits (n:=3*n)
    · rw [Nat.pow_mul]; exact a
    · rw [Nat.pow_mul]; exact r
    · intro i hi
      exact congrFun g ⟨i,hi⟩
  exact c.symm.trans ((congrArg (digits 8 n) b).trans s)

def pastBlock (k i : Nat) := (digits 8 (4*k) i).drop (3*k)
def continuation (k i : Nat) := (digits 8 (4*k) i).take (3*k)

theorem split_time (k i : Nat) :
    Legal 8 (continuation k i) ∧ Legal 8 (pastBlock k i) ∧
    (continuation k i).length=3*k ∧ (pastBlock k i).length=k := by
  obtain ⟨u,v⟩ := digits_ok (by decide : 0<8) i (4*k)
  have g := legal_split u (3*k)
  refine ⟨g.1,g.2,?_⟩
  rw [continuation,pastBlock,List.length_take,List.length_drop,v]
  omega

theorem combine (i k : Nat) : continuation k i++pastBlock k i=digits 8 (4*k) i :=
  List.take_append_drop _ _

end Window

#print axioms Window.serial_law
#print axioms Window.side_unique
#print axioms Window.split_time
#print axioms Window.combine
