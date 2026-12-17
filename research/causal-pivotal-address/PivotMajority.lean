import PivotExact
namespace Pivotal

def oddProd : Nat → Nat
  | 0 => 1
  | j+1 => (2*j+1)*oddProd j

def evenProd : Nat → Nat
  | 0 => 1
  | j+1 => (2*j+2)*evenProd j

theorem positive_den (j : Nat) : 0<evenProd j := by
  induction j with
  | zero => decide
  | succ j ih => rw [evenProd];exact Nat.mul_pos (by omega) ih

theorem central_step (j : Nat) : (2*j+1)^2*(j+2)≤(2*j+2)^2*(j+1) := by
  grind

theorem central (j : Nat) : (oddProd j)^2*(j+1) ≤ (evenProd j)^2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [oddProd,evenProd,Nat.mul_pow,Nat.mul_pow]
    calc
      _ = (oddProd j)^2*((2*j+1)^2*(j+2)) := by ac_rfl
      _ ≤ (oddProd j)^2*((2*j+2)^2*(j+1)) := Nat.mul_le_mul_left _ (central_step j)
      _ = (2*j+2)^2*((oddProd j)^2*(j+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ih

theorem root_bound (v : Nat) : v*oddProd (v^2) ≤ evenProd (v^2) := by
  have e : (v*oddProd (v^2))^2 ≤ (evenProd (v^2))^2 := by
    rw [Nat.mul_pow,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (central (v^2))
  apply Nat.le_of_not_gt
  intro h
  rw [Nat.pow_two (v*oddProd (v^2)),Nat.pow_two (evenProd (v^2))] at e
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h) (by have := positive_den (v^2);omega)) e

theorem majority_budget {m K H bad : Nat} (J : Nat) (a : J=(64*m*K)^2)
    (h : bad * evenProd J ≤ 2*K*oddProd J*H) : 32*m*bad ≤ H := by
  have q : (64*m*K)*oddProd J ≤ evenProd J := by rw [a];exact root_bound _
  apply Nat.le_of_mul_le_mul_right _ (positive_den J)
  calc
    _ = 32*m*(bad*evenProd J) := by ac_rfl
    _ ≤ 32*m*(2*K*oddProd J*H) := Nat.mul_le_mul_left _ h
    _ = H*((64*m*K)*oddProd J) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ q

end Pivotal

#print axioms Pivotal.positive_den
#print axioms Pivotal.central_step
#print axioms Pivotal.central
#print axioms Pivotal.root_bound
#print axioms Pivotal.majority_budget
