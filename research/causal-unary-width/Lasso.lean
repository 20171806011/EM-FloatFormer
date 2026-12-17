import ClosePrefix
namespace OrbitU
open Rolling Bridge Rotor

variable {b t r i : Nat} {c : Nat → Reg b} {α : Type} {x : Nat → α}

def turn (t r i : Nat) := if i+1<t+r then i+1 else t

def indexAt (t r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => turn t r (indexAt t r n)

theorem turn_lt (p : 0<r) (i : Nat) : turn t r i<t+r := by
  unfold turn; split <;> omega

theorem index_lt (p : 0<r) (n : Nat) : indexAt t r n<t+r := by
  cases n with
  | zero => rw [indexAt];omega
  | succ n => exact turn_lt p _

theorem future_at (p : 0<r) (h : Repeats x t r) (n k : Nat) :
    x (indexAt t r n+k)=x (n+k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have a := index_lt (t:=t) p n
    rw [show n+1+k=n+(k+1) by omega,←ih (k+1),indexAt,turn]
    split
    · rw [show indexAt t r n+1+k=indexAt t r n+(k+1) by omega]
    · rw [show indexAt t r n+(k+1)=t+k+r by omega,h _ (by omega)]

/-- Injective physical words on the finite prefix, returning to t. -/
structure Placement (t r : Nat) (c : Nat → Reg b) : Prop where
  zero : c 0=initial b
  unique : ∀ i j, i<t+r → j<t+r → c i=c j → i=j
  moves : ∀ i, i<t+r → One (c i) (c (turn t r i))

def labelAt (t r : Nat) (f : Nat → Reg b) (i : Nat) :=
  shift (f (t+r-1)) (f (t+r-1-i))

theorem attach_tail {f : Nat → Reg b} (h : Route f) (z : Close f r)
    (p : 0<r) (cap : t+r≤2^b) : Placement t r (labelAt t r f) := by
  constructor
  · exact shift_zero _
  · intro i j u v e
    have a := shift_injective e
    by_cases q : t+r-1-i<t+r-1-j
    · exact False.elim (h.inj _ _ q (by omega) a)
    by_cases s : t+r-1-j<t+r-1-i
    · exact False.elim (h.inj _ _ s (by omega) a.symm)
    omega
  · intro i v
    apply (hamming _ _).mpr
    apply shift_sparse
    unfold turn
    split
    · rw [show t+r-1-i=t+r-1-(i+1)+1 by omega]
      exact sparse_reverse (h.near _ (by omega))
    · rw [show t+r-1-i=0 by omega,show t+r-1-t=r-1 by omega]
      exact z

theorem place (p : 0<r) (ok : r=1 ∨ r%2=0) (cap : t+r≤2^b) :
    ∃ c : Nat → Reg b, Placement t r c := by
  obtain ⟨f,h,z⟩ := closing_prefix b r p ok (by omega)
  exact ⟨_,attach_tail h z p cap⟩

end OrbitU

#print axioms OrbitU.turn_lt
#print axioms OrbitU.index_lt
#print axioms OrbitU.future_at
#print axioms OrbitU.attach_tail
#print axioms OrbitU.place
