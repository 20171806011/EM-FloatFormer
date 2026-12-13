import PivotMoment
namespace Pivotal

theorem spread {u v D : Nat} (a : 2*D≤u+v) : 2*D^2≤u^2+v^2 := by
  have h := Nat.mul_self_le_mul_self a
  rcases Nat.le_total u v with l | l
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    have t : 2*(u^2+(u+k)^2)=(u+(u+k))*(u+(u+k))+k^2 := by grind
    rw [show 2*D*(2*D)=4*D^2 by grind] at h
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    have t : 2*((v+k)^2+v^2)=((v+k)+v)*((v+k)+v)+k^2 := by grind
    rw [show 2*D*(2*D)=4*D^2 by grind] at h
    omega

theorem best_hard {u v D n k : Nat} (a : 2*D≤u+v) :
    2*D^2*min n k ≤ n*u^2+k*v^2 := by
  have e := Nat.mul_le_mul_left (min n k) (spread a)
  rw [Nat.mul_add,Nat.mul_comm (min n k) (2*D^2)] at e
  exact Nat.le_trans e (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))
    (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)))

theorem hard_rate {D L n F : Nat} (d : 0<D)
    (l : 2*D^2*(n-F)≤L) (p : 8*L≤n*D^2) : 15*n≤16*F := by
  have a := Nat.mul_le_mul_left 8 l
  have s : 16*(n-F)*D^2 ≤ n*D^2 := by grind
  have := Nat.le_of_mul_le_mul_right s (Nat.pow_pos d)
  omega

theorem payload_rare {m s : Nat} (n : 7≤m) (p : 4*m≤s) :
    128*(m*2^m)≤2^s := by
  have h : m≤2^m := Nat.le_of_lt Nat.lt_two_pow_self
  have e := Nat.mul_le_mul_left 128 (Nat.mul_le_mul_right (2^m) h)
  rw [show 128=2^7 by decide,←Nat.pow_add,←Nat.pow_add] at e
  exact Nat.le_trans e (Nat.pow_le_pow_right (by decide) (by omega))

def pick (a b : Bool) : Nat := if a then 0 else if b then 1 else 2
def useful (a b c : Bool) (i : Nat) : Bool := if i=0 then a else if i=1 then b else c

theorem try_three (a b c : Bool) :
    (pick a b)<4 ∧ (useful a b c (pick a b) = (a || b || c)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem three_credit :
    sigma 8 (fun k => (useful (k.testBit 0) (k.testBit 1) (k.testBit 2)
        (pick (k.testBit 0) (k.testBit 1))).toNat) = 7 := by
  decide +kernel

end Pivotal

#print axioms Pivotal.spread
#print axioms Pivotal.best_hard
#print axioms Pivotal.hard_rate
#print axioms Pivotal.payload_rare
#print axioms Pivotal.try_three
#print axioms Pivotal.three_credit
