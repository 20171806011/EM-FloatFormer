import PrefixMass
namespace Switching
open Rolling Bridge Beacon Window

variable {k n x y : Nat}

theorem exact_mean (k : Nat) :
    12*cash k (burst k (3*k)) [] ≤ 17*k*96^(4*k) := by
  have e (i : Nat) (_ : i<8^(4*k)) :
      actual k [] (4*k) i * billAt k (burst k (3*k)) [] i =
      actual k [] (4*k) i * fee k (pastBlock k i) := by
    obtain ⟨_,a,_,l⟩ := split_time k i
    have m := fee_cap k (pastBlock k i)
    rw [l] at m
    rw [billAt,paid_exactly a (Nat.le_of_eq l) m]
  unfold cash
  rw [eq_sum e,prefix_marginal,←Nat.mul_assoc]
  have x := Nat.mul_le_mul_right (96^(3*k)) (mean_bound k k)
  rw [Nat.mul_assoc (17*k),←Nat.pow_add,show k+3*k=4*k by omega] at x
  exact x

theorem exp_add (l : x≤3*n) (s : y≤3) :
    expWeight (n+1) (x+y)=expWeight n x*expWeight 1 y := by
  unfold expWeight
  rw [show 3*(n+1)-(x+y)=3*n-x+(3*1-y) by omega,Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem exp_bound (k n : Nat) :
    oldMean k n (fun w => expWeight n (fee k w)) ≤ 58395^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [branch,Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ih)
    unfold oldMean
    rw [←sum_right]
    apply le_sum
    intro i _
    let w := digits 8 n i
    have l : fee k w≤3*n := by
      have t := fee_cap k w
      rw [show w.length=n from (digits_ok (by decide :0<8) i n).2] at t
      exact t
    have eq (a : Nat) (_ : a<8) :
        channel k w a*expWeight (n+1) (fee k (a::w)) =
        expWeight n (fee k w)*(channel k w a*expWeight 1 (tariff k w a)) := by
      rw [fee,exp_add l (tariff_cap _ _ _)]
      ac_rfl
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp only
    rw [eq_sum eq,sum_scale]
    exact Nat.mul_le_mul_left _ (moments _ _).2

theorem exp_mono (l : x≤y) (f : y≤3*n) : expWeight n x≤expWeight n y := by
  unfold expWeight
  have b := Nat.mul_le_mul_left (9^x) (Nat.pow_le_pow_left (by decide :8≤9) (y-x))
  have c := Nat.mul_le_mul_right (8^(3*n-y)) b
  rw [←Nat.pow_add 9,show x+(y-x)=y by omega,Nat.mul_assoc,←Nat.pow_add 8,
    show y-x+(3*n-y)=3*n-x by omega] at c
  exact c

theorem exp_half (l : x≤3*k) (v : 3*k≤2*x) :
    72^(3*k)≤expWeight k x ^ 2 := by
  have h := Nat.pow_le_pow_left (by decide :8≤9) (2*x-3*k)
  have g := Nat.mul_le_mul_right (8^(2*(3*k-x))) h
  rw [←Nat.pow_add,show 2*x-3*k+2*(3*k-x)=3*k by omega] at g
  have q := Nat.mul_le_mul_left (9^(3*k)) g
  rw [←Nat.mul_pow,Nat.mul_comm 9 8,←Nat.mul_assoc,←Nat.pow_add,
    show 3*k+(2*x-3*k)=x*2 by omega,show 2*(3*k-x)=(3*k-x)*2 by omega] at q
  rw [expWeight,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  exact q

end Switching

#print axioms Switching.exact_mean
#print axioms Switching.exp_add
#print axioms Switching.exp_bound
#print axioms Switching.exp_mono
#print axioms Switching.exp_half
