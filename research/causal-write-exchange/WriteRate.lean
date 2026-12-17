import SlopeFacts
namespace Switching
open Rolling Bridge Beacon Window

variable {k b Q : Nat} {w e : Nat → Nat}

theorem scaled_match (r s t : Nat) (h : 25*(b-3*k)≤36*k) :
    (r^128*s^36*(t^231)^4)^k*(t^32)^b*t^(25*(b-3*k)) =
      (r^(4*k))^32 * (s^(36*k-25*(b-3*k))*t^(32*(10*(3*k)+b)-(36*k-25*(b-3*k)))) * s^(25*(b-3*k)) := by
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_mul,
      ←Nat.pow_mul t 32,show 231*(4*k)=924*k by omega,←Nat.pow_mul r (4*k),show 4*k*32=128*k by omega,
      show 32*(10*(3*k)+b)-(36*k-25*(b-3*k))=924*k+32*b+25*(b-3*k) by omega,
      Nat.pow_add t,Nat.pow_add t,
      show 36*k=36*k-25*(b-3*k)+25*(b-3*k) by omega, Nat.pow_add s,
      show 36*k-25*(b-3*k)+25*(b-3*k)-25*(b-3*k)=36*k-25*(b-3*k) by omega]
  ac_rfl

theorem powered_price (p : 0<k) (h : 25*(b-3*k)≤36*k) :
    (base^k * 25^b)^16 < (96^(4*k))^32*decay (32*(10*(3*k)+b)) (36*k-25*(b-3*k)) := by
  have r := ratio_pivot p b
  apply Nat.lt_of_mul_lt_mul_right (a:=3^(25*(b-3*k)))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm k 16,Nat.mul_comm b 16,
    Nat.pow_mul 25]
  apply Nat.lt_of_lt_of_le r
  apply Nat.le_of_eq
  exact scaled_match 96 3 4 h

theorem entropy_free (p : 0<k) (mass : total Q w = 96^(4*k))
    (sq : total Q (fun i => (w i)^2) ≤ 1176^(4*k))
    (d : ∀ i, i<Q → e i≤10*(3*k)+b)
    (cap : total Q (fun i => decay (10*(3*k)+b) (e i)^2) ≤
      (16^10+9^10)^(3*k)*25^b*2^(3*(3*k))) :
    36*k*total Q w < 32*total Q (fun i => w i*e i)+25*(b-3*k)*total Q w := by
  have z := cauchy Q w (fun i => decay (10*(3*k)+b) (e i))
  have t := Nat.le_trans z (Nat.mul_le_mul sq cap)
  rw [Nat.pow_mul 2 3 (3*k),show 2^3=8 by decide] at t
  let S := total Q (fun i => w i*decay (10*(3*k)+b) (e i))
  have f : S^2≤base^k*25^b := by
    refine Nat.le_trans t (Nat.le_of_eq ?_)
    unfold base
    rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul]
    ac_rfl
  have nonzero : 0<total Q w := by rw [mass];exact Nat.pow_pos (by decide)
  apply Nat.lt_of_not_ge
  intro bad
  have h : 25*(b-3*k)≤36*k := Nat.le_of_mul_le_mul_right (by omega) nonzero
  have a : 32*total Q (fun i => w i*e i) ≤ (36*k-25*(b-3*k))*total Q w := by
    rw [Nat.sub_mul];omega
  have u := mean_decay nonzero d (by omega : 36*k-25*(b-3*k)≤32*(10*(3*k)+b)) a
  rw [mass] at u
  have g := Nat.pow_le_pow_left f 16
  rw [←Nat.pow_mul] at g
  have i := Nat.le_trans u g
  exact Nat.not_le_of_lt (powered_price p h) i

end Switching

#print axioms Switching.scaled_match
#print axioms Switching.powered_price
#print axioms Switching.entropy_free
