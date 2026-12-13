import BurstResults
namespace Nine
open Rolling Beacon Bridge Window Switching

def bridgeRow (x y z : Bool) (a : Nat) :=
  if y=z then 1000*units x y a
  else if a=0 then 1000*bright x else if a=1 then 11618 else if x then 11489 else 12489

theorem row_floor (x y z : Bool) : 95520 ≤ total 8 (bridgeRow x y z) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem column_ceiling (x y z : Bool) : ∀ a : Fin 8,
    (bridgeRow x y z a.val)^2 ≤ 1000^2*(units x y a.val)*(units x z a.val) := by
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem double_square (p q : Nat) : 8*p*q≤(2*p+q)^2 := by
  rcases Nat.le_total (2*p) q with a|a
  · obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le a
    rw [h]
    have u := Nat.zero_le (r*r)
    grind
  · obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le a
    have u := Nat.zero_le (r*r)
    have z : 8*p*q=4*(2*p)*q := by grind
    rw [z,h]
    grind

theorem folded (p q : Nat) : 8*p*q≤(min p q+p+q)^2 := by
  rcases Nat.le_total p q with a|a
  · rw [Nat.min_eq_left a,←Nat.two_mul];exact double_square p q
  · rw [Nat.min_eq_right a,show q+p+q=2*q+p by omega,Nat.mul_right_comm]
    exact double_square q p

theorem scalar_floor (p q v w : Nat) (h : w^2≤v^2*p*q) :
    113*w ≤ 40*v*(min p q+p+q) := by
  apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  have s := Nat.mul_le_mul_left (40^2*(v^2)) (folded p q)
  apply Nat.le_trans _ s
  have z := Nat.mul_le_mul (by decide : 113^2≤40^2*8) h
  exact Nat.le_trans z (by simp only [Nat.mul_assoc];exact Nat.le_of_eq (by ac_rfl))

end Nine

#print axioms Nine.row_floor
#print axioms Nine.column_ceiling
#print axioms Nine.double_square
#print axioms Nine.folded
#print axioms Nine.scalar_floor
