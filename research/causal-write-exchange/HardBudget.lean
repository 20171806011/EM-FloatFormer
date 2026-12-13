import Outcome
namespace Switching
open Rolling Bridge Beacon Window

variable {k i : Nat} {C : Rat} {loss : Rat → Bool → Rat}

theorem pay_when_lost (p : 0<k) (q : CapLoss C loss) (i : Nat) :
    C*burstLoss k (burst k (3*k/2)) (reportX k) loss [] i ≤
       (↑(4*k*overflow k (pastBlock k i)) : Rat) := by
  obtain ⟨w,u,_,l⟩ := split_time k i
  have v := old_block_bound p q u l
  have t := future_bound p q u l w
  have r : 4*k*overflow k (pastBlock k i)=
      k*overflow k (pastBlock k i)+3*k*overflow k (pastBlock k i) := by
    rw [←Nat.add_mul,show k+3*k=4*k by omega]
  rw [r,Rat.natCast_add,burstLoss,Rat.mul_add]
  grind

theorem paid_window (p : 0<k) (q : CapLoss C loss) :
    C*fullLoss k (burst k (3*k/2)) (reportX k) loss [] ≤
      (↑(4*k*(lostMass k*96^(3*k))) : Rat) := by
  unfold lostMass
  rw [←prefix_marginal,←sum_scale]
  apply cap_sum
  intro i _
  rw [←Nat.mul_assoc (4*k),Nat.mul_comm (4*k) (actual k [] (4*k) i),Nat.mul_assoc,
      Rat.natCast_mul,←Rat.mul_assoc C,Rat.mul_comm C,Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (pay_when_lost p q i) Rat.natCast_nonneg

theorem hard_result (m : 1800≤k) :
    Limit k (burst k (3*k/2)) (3*k/2) ∧
    20480*fullLoss k (burst k (3*k/2)) (reportX k) ae [] <
      (↑(4*k*96^(4*k)) : Rat) ∧
    655360*fullLoss k (burst k (3*k/2)) (reportX k) se [] <
      (↑(4*k*96^(4*k)) : Rat) := by
  have p : 0<k := by omega
  have g := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right (tail_prob m) (Nat.pow_pos (n:=3*k) (by decide :0<96)))
    (show 0<4*k by omega)
  rw [←Nat.pow_add,show k+3*k=4*k by omega,Nat.mul_assoc 2560,←Nat.mul_assoc,
    Nat.mul_comm (4*k) 2560,Nat.mul_assoc] at g
  have x := Rat.natCast_lt_natCast.mpr g
  rw [Rat.natCast_mul 2560] at x
  have y := paid_window p ae_cap
  have z := paid_window p se_cap
  have u : 0 ≤ (↑(4*k*(lostMass k*96^(3*k))) : Rat) := Rat.natCast_nonneg
  exact ⟨always_limited _ _,by grind,by grind⟩

end Switching

#print axioms Switching.pay_when_lost
#print axioms Switching.paid_window
#print axioms Switching.hard_result
