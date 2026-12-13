import BurstLoss
namespace Switching
open Rolling Bridge Beacon Window

variable {k b m : Nat} {E : Writer b} {h : Word} {loss : Rat → Bool → Rat} {C : Rat}

theorem value_of_write (p : 0<k) (cap : LowWrite k E h) (a : Legal 8 h)
    (out : Report b) (u : price C loss) :
    (↑(4*k*96^(4*k)) : Rat)<640*C*fullLoss k E out loss h := by
  have r (i : Nat) (_ : i<8^(4*k)) :
      (↑(actual k h (4*k) i * bad (signs k E (verdict out) h i)) : Rat) ≤
       C*((actual k h (4*k) i : Rat) * burstLoss k E out loss h i) := by
    rw [Rat.natCast_mul,←Rat.mul_assoc C,Rat.mul_comm C,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left (pay_path E out u h i) Rat.natCast_nonneg
  have t := pay_sum _ _ _ r
  have z := Rat.natCast_lt_natCast.mpr (too_few p a E (verdict out) cap)
  rw [Rat.natCast_mul 160] at z
  rw [Nat.mul_assoc 4 k,Rat.natCast_mul 4]
  unfold flaws at z
  unfold fullLoss
  grind

theorem low_outcome (p : 0<k) (cap : LowWrite k E h) (a : Legal 8 h)
    (out : Report b) :
    (↑(4*k*96^(4*k)) : Rat)<20480*fullLoss k E out ae h ∧
    (↑(4*k*96^(4*k)) : Rat)<655360*fullLoss k E out se h := by
  have u := value_of_write p cap a out ae_unit
  have v := value_of_write p cap a out se_unit
  rw [show (640:Rat)*32=20480 by decide +kernel] at u
  rw [show (640:Rat)*1024=655360 by decide +kernel] at v
  exact ⟨u,v⟩


def Adequate (k : Nat) (E : Writer b) (out : Report b) (h : Word) :=
    (↑(4*k*96^(4*k)) : Rat)≥20480*fullLoss k E out ae h ∨
    (↑(4*k*96^(4*k)) : Rat)≥655360*fullLoss k E out se h

theorem expected_frontier (p : 0<k) (a : Legal 8 h) (out : Report b) (g : Adequate k E out h) :
    34*k*96^(4*k)<32*cash k E h + 25*(b-3*k)*96^(4*k) := by
  apply Nat.lt_of_not_ge
  intro e
  have x := low_outcome p e a out
  cases g with
  | inl l => exact Rat.not_lt.mpr l x.1
  | inr l => exact Rat.not_lt.mpr l x.2

theorem one_per_tick_in_mean (p : 0<k) (a : Legal 8 h) (out : Report b)
    (g : Adequate k E out h) (f : cash k E h≤k*96^(4*k)) : 77*k<25*b := by
  apply Nat.lt_of_not_ge
  intro s
  exact Nat.not_le_of_lt (expected_frontier p a out g) (equal_expected_budget E s f)

theorem minimum_width_burst (p : 0<k) (a : Legal 8 h) (out : Report b)
    (g : Adequate k E out h) (r : b = 3*k) : 17*k*96^(4*k)<16*cash k E h := by
  have t := expected_frontier p a out g
  rw [show b-3*k=0 by omega,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,
    Nat.mul_assoc 34] at t
  rw [Nat.mul_assoc 17]
  omega

end Switching

#print axioms Switching.value_of_write
#print axioms Switching.low_outcome
#print axioms Switching.expected_frontier
#print axioms Switching.one_per_tick_in_mean
#print axioms Switching.minimum_width_burst
