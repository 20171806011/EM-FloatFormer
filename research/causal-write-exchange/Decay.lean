import PairedRates
namespace Switching
open Rolling Bridge Beacon Window

variable {B a z : Nat}

def decay (B z : Nat) := 3^z*4^(B-z)

theorem decay_plus {i j x y : Nat} (u : x≤i) (v : y≤j) :
    decay (i+j) (x+y)=decay i x*decay j y := by
  unfold decay
  rw [show i+j-(x+y)=i-x+(j-y) by omega,Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem before_tangent (x : Nat) : (4+x)*3^x ≤ 4*4^x := by
  induction x with
  | zero => decide
  | succ x ih =>
    have l := Nat.mul_le_mul_right (3^x) (by omega : (4+(x+1))*3 ≤ (4+x)*4)
    rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,←Nat.mul_assoc (4:Nat),Nat.mul_right_comm _ _ 3]
    rw [Nat.mul_right_comm _ 4 (3^x)] at l
    exact Nat.le_trans l (Nat.mul_le_mul_right _ ih)

theorem after_tangent (x : Nat) : 4*4^x ≤ 4*3^x+x*4^x := by
  by_cases t : 4≤x
  · exact Nat.le_trans (Nat.mul_le_mul_right _ t) (Nat.le_add_left _ _)
  have d : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases d with h|h|h|h <;> rw [h] <;> decide

theorem decay_tangent (u : a≤B) (z : Nat) :
    (4+a)*decay B a ≤ 4*decay B z+z*decay B a := by
  by_cases s : z≤a
  · obtain ⟨i,l⟩ := Nat.exists_eq_add_of_le s
    subst a
    have x := Nat.mul_le_mul_right (3^z*4^(B-(z+i))) (before_tangent i)
    have f : (4+i)*decay B (z+i) ≤ 4*decay B z := by
      unfold decay
      rw [show B-z=i+(B-(z+i)) by omega,Nat.pow_add,Nat.pow_add]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans x (Nat.le_of_eq (by ac_rfl)))
    have y := Nat.add_le_add_right f (z*decay B (z+i))
    rw [←Nat.add_mul,show 4+i+z=4+(z+i) by omega] at y
    exact y
  · obtain ⟨i,l⟩ := Nat.exists_eq_add_of_le (by omega : a≤z)
    subst z
    have w : 3^i*decay B a≤4^i*decay B (a+i) := by
      have f := Nat.mul_le_mul_left (3^(a+i))
        (Nat.pow_le_pow_right (by decide : 0<4) (by omega : B-a ≤ i+(B-(a+i))))
      rw [Nat.pow_add,Nat.pow_add] at f
      unfold decay
      rw [Nat.pow_add]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
        (Nat.le_trans f (Nat.le_of_eq (by ac_rfl)))
    have j := Nat.mul_le_mul_right (decay B a) (after_tangent i)
    have e := Nat.mul_le_mul_left 4 w
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at j
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide :0<4) (n:=i))
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    have t : 4^i * (4*decay B a) ≤ 4^i * (4*decay B (a+i)) + 4^i * (i*decay B a) :=
      Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans j
        (Nat.le_trans (Nat.add_le_add_right e _) (Nat.le_of_eq (by
          congr 1 <;> ac_rfl))))
    omega

end Switching

#print axioms Switching.decay_plus
#print axioms Switching.before_tangent
#print axioms Switching.after_tangent
#print axioms Switching.decay_tangent
