import TwoWeights
namespace Switching
open Rolling Bridge Beacon Window

variable {b n : Nat}

def dist (p q : Reg b) (n : Nat) := total n (fun i => if bit p i=bit q i then 0 else 1)

theorem dist_next (p q : Reg b) (n : Nat) :
    dist p q (n+1) = dist p q n + if bit p n=bit q n then 0 else 1 := rfl

theorem dist_bound (p q : Reg b) (n : Nat) : dist p q n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [dist_next]
    split <;> omega

theorem dist_zero (p : Reg b) (n : Nat) : dist p p n=0 := by
  simp [dist,sum_const]

theorem triangle (p q r : Reg b) (n : Nat) : dist p r n≤dist p q n+dist q r n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [dist_next,dist_next,dist_next]
    cases bit p n <;> cases bit q n <;> cases bit r n <;> simp <;> omega

theorem dist_bad (r : Reg n) : dist (initial n) r n=bad r := by
  unfold dist bad countBits
  apply eq_sum
  intro i l
  have h : bit (initial n) i=false := by simp [bit,l,initial]
  rw [h]
  cases bit r i <;> decide

theorem weighted_dist (p q : Reg b) (n s t : Nat) :
    weight s t p q n = s^(dist p q n)*t^(n-dist p q n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := dist_bound p q n
    rw [weight,ih,dist_next,factor]
    by_cases x : bit p n=bit q n
    · rw [ite_eq_left x,ite_eq_left x,Nat.add_zero,
        show n+1-dist p q n=n-dist p q n+1 by omega,Nat.pow_succ,Nat.mul_assoc]
    · rw [ite_eq_right x,ite_eq_right x,show n+1-(dist p q n+1)=n-dist p q n by omega,
        Nat.pow_succ]
      ac_rfl

theorem square_decay (p q : Reg b) (n j : Nat) :
    weight (9^j) (16^j) p q n = decay (j*n) (j*dist p q n)^2 := by
  rw [weighted_dist,decay,←Nat.pow_mul,←Nat.pow_mul,←Nat.mul_sub,
    Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm _ 2,Nat.mul_comm _ 2,
    Nat.pow_mul 3 2,Nat.pow_mul 4 2]

end Switching

#print axioms Switching.dist_next
#print axioms Switching.dist_bound
#print axioms Switching.dist_zero
#print axioms Switching.triangle
#print axioms Switching.dist_bad
#print axioms Switching.weighted_dist
#print axioms Switching.square_decay
