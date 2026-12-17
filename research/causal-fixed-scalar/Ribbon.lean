import Result
namespace Beacon
open Rolling

variable {n x y j t : Nat}

def turn (n x : Nat) := 2^(n-1)*(x%2) + (x/2)%2^(n-1)

theorem turn_bounded (p : 0<n) (x : Nat) : turn n x <2^n := by
  have h := Nat.mod_lt (x/2) (Nat.two_pow_pos (n-1))
  have l : x%2=0 ∨ x%2=1 := by omega
  have e : 2^n=2^(n-1)*2 := by rw [←Nat.pow_succ,show (n-1).succ=n by omega]
  rw [e]
  unfold turn
  rcases l with l|l <;> simp only [l,Nat.mul_zero,Nat.mul_one] <;> omega

theorem turn_at (x : Nat) (p : j<n) :
    (turn n x).testBit j=x.testBit (if j+1=n then 0 else j+1) := by
  unfold turn
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases e : j+1=n
  · rw [ite_eq_right (by omega : ¬j<n-1),ite_eq_left e,show j-(n-1)=0 by omega]
    simp
  · rw [ite_eq_left (by omega : j<n-1),ite_eq_right e]
    simp [Nat.testBit_div_two,show j<n-1 by omega]

theorem bounded_ext (a : x<2^n) (b : y<2^n)
    (bits : ∀ j, j<n → x.testBit j=y.testBit j) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : j<n
  · exact bits j e
  · have z := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt e)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a z),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b z)]

theorem turn_linear (p : 0<n) (x y : Nat) :
    turn n (x ^^^ y)=turn n x ^^^ turn n y := by
  apply bounded_ext (turn_bounded p _) (Nat.xor_lt_two_pow (turn_bounded p _) (turn_bounded p _))
  intro j h
  rw [Nat.testBit_xor,turn_at _ h,turn_at _ h,turn_at _ h,Nat.testBit_xor]

theorem turn_zero (n : Nat) : turn n 0=0 := by simp [turn]

def spin (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => turn n (spin n t x)

theorem spin_right (n t x : Nat) : spin n (t+1) x=spin n t (turn n x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [spin,ih]; rfl

theorem spin_zero (n t : Nat) : spin n t 0=0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [spin,ih,turn_zero]

theorem spin_bounded (p : 0<n) (a : x<2^n) (t : Nat) : spin n t x<2^n := by
  cases t with
  | zero => exact a
  | succ t => exact turn_bounded p _

theorem spin_linear (p : 0<n) (t x y : Nat) :
    spin n t (x ^^^ y)=spin n t x ^^^ spin n t y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [spin,ih,turn_linear p];rfl

theorem spin_at (x : Nat) (h : j<n) (t : Nat) :
    (spin n t x).testBit j=x.testBit ((j+t)%n) := by
  induction t generalizing j with
  | zero => simp [spin,Nat.mod_eq_of_lt h]
  | succ t ih =>
    rw [spin,turn_at _ h,ih (j:=if j+1=n then 0 else j+1) (by split <;> omega)]
    by_cases e : j+1=n
    · rw [ite_eq_left e,Nat.zero_add,show j+(t+1)=n+t by omega,Nat.add_mod_left]
    · rw [ite_eq_right e,show j+1+t=j+(t+1) by omega]

theorem spin_full (a : x<2^n) (p : 0<n) : spin n n x=x := by
  apply bounded_ext (spin_bounded p a _) a
  intro j h
  rw [spin_at _ h,Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem exposed (p : j<n) (x : Nat) : (spin n j x).testBit 0=x.testBit j := by
  rw [spin_at _ (by omega : 0<n),Nat.zero_add,Nat.mod_eq_of_lt p]

end Beacon

#print axioms Beacon.turn_bounded
#print axioms Beacon.turn_at
#print axioms Beacon.bounded_ext
#print axioms Beacon.turn_linear
#print axioms Beacon.turn_zero
#print axioms Beacon.spin_right
#print axioms Beacon.spin_zero
#print axioms Beacon.spin_bounded
#print axioms Beacon.spin_linear
#print axioms Beacon.spin_at
#print axioms Beacon.spin_full
#print axioms Beacon.exposed
