import PivotMajority
namespace Pivotal

def dot : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | n+1,i,z => dot n i z ^^ (i.testBit n && z.testBit n)

theorem dot_zero (n i : Nat) : dot n i 0=false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dot,ih]

theorem bool_swap (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem dot_add (n i z v : Nat) : dot n i (z ^^^ v)=(dot n i z ^^ dot n i v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot,ih,Nat.testBit_xor,Bool.and_xor_distrib_left,bool_swap,dot,dot]

theorem dot_unit (n i j : Nat) : dot n i (2^j) = if j<n then i.testBit j else false := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot,ih,Nat.testBit_two_pow]
    by_cases k : j=n
    · simp [k]
    · simp [k,show (j<n+1)=(j<n) from propext (by omega)]

theorem bit_diff {n i j : Nat} (a : i<2^n) (b : j<2^n) (z : i≠j) :
    ∃ k, k<n ∧ i.testBit k≠j.testBit k := by
  apply Classical.byContradiction
  intro v
  apply z
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases l : t<n
  · apply Decidable.byContradiction;intro p;exact v ⟨t,l,p⟩
  · have h := Nat.pow_le_pow_right (show 0<2 by decide) (Nat.le_of_not_gt l)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a h),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b h)]

theorem dot_diff {n i j : Nat} (a : i<2^n) (b : j<2^n) (z : i≠j) :
    ∃ x, x<2^n ∧ dot n i x≠dot n j x := by
  obtain ⟨t,l,u⟩ := bit_diff a b z
  refine ⟨2^t,Nat.pow_lt_pow_right (by decide) l,?_⟩
  simp [dot_unit,l,u]

theorem dot_true {n i : Nat} (a : i<2^n) (z : i≠0) :
    ∃ x, x<2^n ∧ dot n i x=true := by
  obtain ⟨t,l,u⟩ := bit_diff a (Nat.pow_pos (by decide)) z
  refine ⟨2^t,Nat.pow_lt_pow_right (by decide) l,?_⟩
  simp [dot_unit,l];simpa using u

theorem dot_select (n i z : Nat) (b : Bool) :
    dot n i (if b then z else 0) = (b && dot n i z) := by
  cases b <;> simp [dot_zero]

theorem select_lt {n z : Nat} (h : z<2^n) (b : Bool) :
    (if b then z else 0) < 2^n := by
  split
  · exact h
  · exact Nat.pow_pos (by decide)

end Pivotal

#print axioms Pivotal.dot_zero
#print axioms Pivotal.bool_swap
#print axioms Pivotal.dot_add
#print axioms Pivotal.dot_unit
#print axioms Pivotal.bit_diff
#print axioms Pivotal.dot_diff
#print axioms Pivotal.dot_true
#print axioms Pivotal.dot_select
#print axioms Pivotal.select_lt
