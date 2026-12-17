import Separate
namespace Bridge
open Rolling Beacon

variable {d n b k t : Nat} {F : Word → Nat}

theorem floor_width (p : Reaches d (2^n) t F) (h : Realize d F b) : n≤b := by
  have a := weak (e:=0) (Q:=1) (by grind) (exact_ok (by grind) h)
  have z := weighted_bound p a (by decide : 1≤1)
  simp only [Nat.one_pow,Nat.one_mul,Nat.mul_one] at z
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp z

theorem checkpoint : 3^41 < (4^12:Nat)*2^41 := by decide

theorem slope (p : 0<k) (h : 4^k * 2^b ≤ 3^b) : 41*k<12*b := by
  have bp : 0<b := by
    by_cases q : b=0
    · rw [q,Nat.pow_zero,Nat.mul_one] at h
      have l := Nat.pow_lt_pow_right (by decide : 1<4) p
      rw [Nat.pow_zero] at l
      omega
    · omega
  have l := Nat.pow_le_pow_left h 41
  have r := (Nat.pow_lt_pow_iff_left (a:=3^41) (b:=4^12*2^41) (n:=b) (by omega)).mpr checkpoint
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm k 41,Nat.mul_comm b 41,
      ←Nat.pow_mul] at l
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm 41 b] at r
  rw [Nat.mul_comm 41 b] at l
  have u := Nat.lt_of_le_of_lt l r
  have v := Nat.lt_of_mul_lt_mul_right u
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<4)).mp v

theorem extra (p : 0<k) (h : Realize 8 (track (shift (3*k) (three k))) b) :
    41*k < 12*b := by
  have a := weak (e:=0) (Q:=1) (by grind) (exact_ok (by grind) h)
  have z := weighted_bound (three_reaches p) a (by decide : 1≤2)
  rw [Nat.one_pow,Nat.mul_one,Nat.pow_mul,show 2^3=2*4 by decide,
       Nat.mul_pow,Nat.mul_assoc] at z
  exact slope p (Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _))

end Bridge

#print axioms Bridge.floor_width
#print axioms Bridge.checkpoint
#print axioms Bridge.slope
#print axioms Bridge.extra
