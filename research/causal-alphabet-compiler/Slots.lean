import Pack
namespace Bridge
open Rolling

variable {s L d b j a : Nat}

/-- Each slot can represent one symbol (<2^s) and one bit. -/
def cellSize (s : Nat) := 2^(s+1)
def width (s L : Nat) := (2*L)*(cellSize s-1)
def slot (s L : Nat) (p : Reg b) (t : Nat) := read (col (cellSize s) (t%(2*L))) p
def pair (a : Nat) (v : Bool) := 2*a+v.toNat
def put (s L t : Nat) (p : Reg b) (z : Nat) :=
  addr (cellSize s) (t%(2*L)) (slot s L p t ^^^ z)

theorem pair_bound (cap : d≤2^s) (h : a<d) (v : Bool) : pair a v<cellSize s := by
  have := one_digit v
  rw [pair,cellSize,Nat.pow_succ]
  omega

theorem pair_read (a : Nat) (v : Bool) : pair a v/2=a ∧ (pair a v).testBit 0=v := by
  unfold pair
  constructor
  · have := one_digit v; omega
  · rw [Nat.testBit_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by have := one_digit v;omega)]
    cases v <;> rfl

theorem column_small (s j i : Nat) : col (cellSize s) j i<cellSize s := by
  have h : 0<cellSize s := Nat.two_pow_pos _
  unfold col
  rw [Nat.succ_mul]
  split <;> omega

theorem slot_small (s L : Nat) (p : Reg b) (t : Nat) : slot s L p t<cellSize s := by
  let c := col (cellSize s) (t%(2*L))
  have upper (n : Nat) : partialXor c p n<cellSize s := by
    induction n with
    | zero => exact Nat.two_pow_pos _
    | succ n ih =>
      rw [partialXor]
      apply Nat.xor_lt_two_pow ih
      split
      · exact column_small _ _ _
      · exact Nat.two_pow_pos _
  exact upper b

theorem put_correct (pos : 0<L) (size : width s L≤b)
    (p : Reg b) (t : Nat) (e : j<cellSize s) :
    put s L t p j≤b ∧ slot s L (flip p (put s L t p j)) t=j ∧
    ∀ i, i<t → t<i+2*L → slot s L (flip p (put s L t p j)) i=slot s L p i := by
  have delta : slot s L p t ^^^ j<cellSize s := Nat.xor_lt_two_pow (slot_small _ _ _ _) e
  have bd : put s L t p j≤b :=
    addr_bound size (Nat.mod_lt t (by omega : 0<2*L)) delta
  refine ⟨bd,?_,?_⟩
  · unfold slot
    rw [read_update _ (col_zero _ _) p bd,put,col_here _ delta]
    exact xor_cancel _ _
  · intro i h g
    unfold slot
    rw [read_update _ (col_zero _ _) p bd,put,col_away (Ne.symm (residue i t (2*L) h g)) delta,
      Nat.xor_zero]

end Bridge

#print axioms Bridge.pair_bound
#print axioms Bridge.pair_read
#print axioms Bridge.column_small
#print axioms Bridge.slot_small
#print axioms Bridge.put_correct
