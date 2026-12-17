import FeeMoments
namespace Switching
open Rolling Bridge Beacon Window

variable {k x y : Nat}

def overflow (k : Nat) (w : Word) := if fee k w>3*k/2 then 1 else 0
def lostMass (k : Nat) := oldMean k k (overflow k)
def threshold3 (k : Nat) := 3*k/2+1

theorem pay_exp {w : Word} (l : w.length=k) :
    overflow k w * expWeight k (threshold3 k) ≤ expWeight k (fee k w) := by
  have g := fee_cap k w
  rw [l] at g
  unfold overflow threshold3
  split
  · rw [Nat.one_mul];exact exp_mono (by omega) g
  · simp

theorem lost_sq (p : 0<k) :
    lostMass k ^2 * 72^(3*k) ≤ (58395^k)^2 := by
  have t : lostMass k*expWeight k (threshold3 k)≤58395^k := by
    apply Nat.le_trans _ (exp_bound k k)
    unfold lostMass oldMean
    rw [←sum_right]
    apply le_sum
    intro i _
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (pay_exp (digits_ok (by decide :0<8) i k).2)
  have g := Nat.pow_le_pow_left t 2
  rw [Nat.mul_pow] at g
  have q : 72^(3*k)≤expWeight k (threshold3 k)^2 :=
    exp_half (by unfold threshold3;omega) (by unfold threshold3;omega)
  exact Nat.le_trans (Nat.mul_le_mul_left _ q) g

def upperRatio := (58395^2:Nat)
def lowerRatio := (96^2*72^3:Nat)

theorem fixed_exponent :
    2560^2*(upperRatio^180)^10 < (lowerRatio^180)^10 := by decide +kernel

theorem amplify {m n : Nat} (u : 0<x) (v : x≤y)
    (z : 2560^2*(x^m)^n < (y^m)^n) (t : m*n≤k) : 2560^2*x^k < y^k := by
  rw [←Nat.pow_mul,←Nat.pow_mul] at z
  obtain ⟨j,f⟩ := Nat.exists_eq_add_of_le t
  rw [f,Nat.pow_add,Nat.pow_add,←Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right z (Nat.pow_pos (n:=j) u))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v j))

theorem mature (t : 1800≤k) : 2560^2*upperRatio^k < lowerRatio^k :=
  amplify (by decide) (by decide) fixed_exponent t

theorem tail_prob (t : 1800≤k) : 2560*lostMass k<96^k := by
  have g := Nat.mul_le_mul_left (2560^2) (lost_sq (show 0<k by omega))
  have q := mature t
  unfold upperRatio lowerRatio at q
  rw [Nat.mul_pow,←Nat.pow_mul 58395,Nat.mul_comm 2 k,Nat.pow_mul 58395,
      ←Nat.pow_mul 96,Nat.mul_comm 2 k,Nat.pow_mul 96 k,←Nat.pow_mul 72] at q
  have z := Nat.lt_of_le_of_lt g q
  rw [←Nat.mul_assoc,←Nat.mul_pow] at z
  exact (Nat.pow_lt_pow_iff_left (n:=2) (by decide)).mp (Nat.lt_of_mul_lt_mul_right z)

end Switching

#print axioms Switching.pay_exp
#print axioms Switching.lost_sq
#print axioms Switching.fixed_exponent
#print axioms Switching.amplify
#print axioms Switching.mature
#print axioms Switching.tail_prob
