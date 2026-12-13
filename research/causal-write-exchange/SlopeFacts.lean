import WritePack
namespace Switching
open Rolling Bridge Beacon Window

variable {k b x y m n : Nat}

/-- Cauchy base and integer exponent factors for the pivot b=3k. -/
def base := (1176^4 * (16^10+9^10)^3 * 8^3 : Nat)
def floorTerm := ((96^128)*3^36*(4^231)^4:Nat)
def wide := (25^16:Nat)
def room := (4^32:Nat)

theorem pivot : base^16*wide^3 < floorTerm*room^3 := by decide +kernel
theorem compensated : wide * 3^25 ≤ room * 4^25 := by decide +kernel
theorem room_le : room≤wide := by decide +kernel

theorem pivot_power (p : 0<k) :
    base^(16*k)*wide^(3*k)<floorTerm^k*room^(3*k) := by
  have r := (Nat.pow_lt_pow_iff_left (a:=base^16*wide^3)
    (b:=floorTerm*room^3) (n:=k) (by omega)).mpr pivot
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul] at r
  exact r

theorem narrow_pivot (p : 0<k) (h : b≤3*k) :
    base^(16*k)*wide^b < floorTerm^k*room^b := by
  obtain ⟨i,r⟩ := Nat.exists_eq_add_of_le h
  have t := pivot_power p
  rw [r,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc] at t
  have w := Nat.mul_le_mul_left (base^(16*k)*wide^b) (Nat.pow_le_pow_left room_le i)
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt w t)

theorem ratio_pivot (p : 0<k) (b : Nat) :
    base^(16*k)*wide^b * 3^(25*(b-3*k)) <
     floorTerm^k*room^b*4^(25*(b-3*k)) := by
  by_cases h : b≤3*k
  · simpa [Nat.sub_eq_zero_of_le h] using narrow_pivot p h
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show 3*k≤b by omega)
  subst b
  rw [Nat.add_sub_cancel_left,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc,←Nat.mul_assoc,
    Nat.mul_assoc (base^(16*k)*wide^(3*k)),Nat.mul_assoc (floorTerm^k*room^(3*k))]
  have z := Nat.pow_le_pow_left compensated i
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul 3,←Nat.pow_mul 4] at z
  have pos : 0<room^i * 4^(25*i) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ z)
    (Nat.mul_lt_mul_of_pos_right (pivot_power p) pos)

end Switching

#print axioms Switching.pivot
#print axioms Switching.compensated
#print axioms Switching.room_le
#print axioms Switching.pivot_power
#print axioms Switching.narrow_pivot
#print axioms Switching.ratio_pivot
