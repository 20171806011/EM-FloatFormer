import Sandwich
namespace Rotor
open Rolling Bridge

variable {s b c q v L : Nat}

/-- Each cell uses exactly M wires with syndrome values 0,...,M-1. -/
def wires (s L : Nat) := 2*L*cellSize s
def wire (s c v : Nat) := addr (cellSize s+1) c (v+1)
def dataCol (s c i : Nat) := col (cellSize s+1) c i - 1
def markCol (s c i : Nat) := if col (cellSize s+1) c i=0 then 0 else 1
def data (s : Nat) (w : Reg b) (c : Nat) := read (dataCol s c) w
def parity (s : Nat) (w : Reg b) (c : Nat) := (read (markCol s c) w).testBit 0

theorem wire_bound (size : wires s L≤b) (pos : c<2*L) (h : v<cellSize s) :
    wire s c v≤b :=
  addr_bound (d:=cellSize s+1) size pos (by omega)

theorem data_zero (s c : Nat) : dataCol s c 0=0 := by simp [dataCol,Rolling.col_zero]

theorem mark_zero (s c : Nat) : markCol s c 0=0 := by simp [markCol,Rolling.col_zero]

theorem column_range (s c i : Nat) : dataCol s c i<cellSize s := by
  have p : 0<cellSize s := Nat.two_pow_pos _
  unfold dataCol col
  rw [Nat.succ_mul]
  split <;> omega

theorem data_bound (s c : Nat) (w : Reg b) : data s w c<cellSize s := by
  have part (n : Nat) : partialXor (dataCol s c) w n<cellSize s := by
    induction n with
    | zero => exact Nat.two_pow_pos _
    | succ n ih =>
      rw [partialXor]
      apply Nat.xor_lt_two_pow ih
      split
      · exact column_range _ _ _
      · exact Nat.two_pow_pos _
  exact part b

theorem data_here (w : Reg b) (h : v<cellSize s) (p : wire s c v≤b) :
    data s (flip w (wire s c v)) c=data s w c ^^^ v := by
  rw [data,read_update _ (data_zero _ _) w p]
  have j : dataCol s c (wire s c v)=v := by
    rw [dataCol,wire,col_here _ (by omega : v+1<cellSize s+1),Nat.add_sub_cancel]
  rw [j];rfl

theorem data_else (w : Reg b) (h : v<cellSize s) (p : wire s c v≤b) (diff : c≠q) :
    data s (flip w (wire s c v)) q=data s w q := by
  rw [data,read_update _ (data_zero _ _) w p]
  have j : dataCol s q (wire s c v)=0 := by
    rw [dataCol,wire,col_away (Ne.symm diff) (by omega : v+1<cellSize s+1)]
  rw [j,Nat.xor_zero];rfl

theorem parity_step (w : Reg b) (h : v<cellSize s) (p : wire s c v≤b) (q : Nat) :
    parity s (flip w (wire s c v)) q =
      if q=c then !(parity s w q) else parity s w q := by
  rw [parity,read_update _ (mark_zero _ _) w p,Nat.testBit_xor]
  by_cases e : q=c
  · subst q
    have j : markCol s c (wire s c v)=1 := by
      rw [markCol,wire,col_here _ (by omega : v+1<cellSize s+1),ite_eq_right (by omega : v+1≠0)]
    rw [j,ite_eq_left rfl,show (1:Nat).testBit 0=true by decide,Bool.xor_true];rfl
  · have j : markCol s q (wire s c v)=0 := by
      rw [markCol,wire,col_away e (by omega : v+1<cellSize s+1),ite_eq_left rfl]
    rw [j,ite_eq_right e,Nat.zero_testBit,Bool.xor_false];rfl

end Rotor

#print axioms Rotor.wire_bound
#print axioms Rotor.data_zero
#print axioms Rotor.mark_zero
#print axioms Rotor.column_range
#print axioms Rotor.data_bound
#print axioms Rotor.data_here
#print axioms Rotor.data_else
#print axioms Rotor.parity_step
