import SuffixCosts
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {k b n : Nat} {c : Rat → Bool → Rat}

theorem after_tick (E : Writer b) (out : Report b) (s : Separating c) (u : Word) (q : n<3*k) :
    (↑(96^(3*k-n):Nat):Rat)*scored k E out c u n ≤ after k E out c u := by
  have t := pruned k n (3*k-n) u (fun w => eachCost k E out c (w++u))
  rw [Nat.add_sub_of_le (by omega : n≤3*k)] at t
  rw [scored,←t]
  exact compare_words (fun w _ _ => tick_le E out s u w q)

theorem expensive (E : Writer b) (out : Report b) (s : Separating c) (u : Word) :
    (↑(hit (¬Cheap k E out c u)*96^(3*k):Nat):Rat)≤3*after k E out c u := by
  by_cases p : Cheap k E out c u
  · rw [show hit (¬Cheap k E out c u)=0 by simp [hit,p],Nat.zero_mul]
    apply Rat.mul_nonneg (by decide : (0:Rat)≤3)
    apply (below_sum _ _ _).1
    intro i _
    apply Rat.mul_nonneg Rat.natCast_nonneg
    unfold fullPair
    exact Rat.add_nonneg (below_sum _ _ (fun _ _ => s.1 _ _)).1
      (below_sum _ _ (fun _ _ => s.1 _ _)).1
  · rw [hits p,Nat.one_mul]
    unfold Cheap at p
    obtain ⟨j,t⟩ := Classical.not_forall.mp p
    have x : j<3*k := by exact Classical.byContradiction (fun m => t (fun y => False.elim (m y)))
    have d := Rat.not_lt.mp (fun h => t (fun _ => h))
    have q := Rat.mul_le_mul_of_nonneg_left d (@Rat.natCast_nonneg ((96:Nat)^(3*k-j)))
    rw [←Rat.natCast_mul,←Nat.pow_add,Nat.sub_add_cancel (by omega : j≤3*k),
      ←Rat.mul_assoc,Rat.mul_comm _ 3,Rat.mul_assoc] at q
    exact Rat.le_trans q (Rat.mul_le_mul_of_nonneg_left (after_tick E out s u x) (by decide))

theorem cost_floor {E : Writer 12} (a : Limit 4 E 8) (out : Report 12) (s : Separating c) :
    (↑(3291921*96^12:Nat):Rat) ≤ 3*fullLoss 4 E out c [] := by
  rw [slotted]
  apply Rat.le_trans (Rat.natCast_le_natCast.mpr
    (Nat.mul_le_mul_right (96^12) (expensive_mass a out s)))
  rw [←sum_right]
  apply pay_sum
  intro i _
  rw [Nat.mul_comm (hit _),Nat.mul_assoc,Rat.natCast_mul,←Rat.mul_assoc (3:Rat),
        Rat.mul_comm (3:Rat),Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left (expensive E out s _) Rat.natCast_nonneg

end Nine

#print axioms Nine.after_tick
#print axioms Nine.expensive
#print axioms Nine.cost_floor
