import ExpensiveBill
namespace Nine
open Rolling Beacon Bridge Window Switching

variable {b k : Nat}

theorem scale_loss (k : Nat) (E : Writer b) (out : Report b)
    (C : Rat) (c : Rat → Bool → Rat) :
    fullLoss k E out (mult C c) []=C*fullLoss k E out c [] := by
  have tick (n : Nat) (u w : Word) :
      addRat n (burstTimed k E out (mult C c) n u w)=C*addRat n (burstTimed k E out c n u w) :=
    scaled_sum n C (burstTimed k E out c n u w)
  unfold fullLoss
  rw [←scaled_sum]
  apply same_sum
  intro i _
  rw [burstLoss,burstLoss,tick,tick,←Rat.mul_add,←Rat.mul_assoc,Rat.mul_comm _ C,Rat.mul_assoc]

theorem prices {x y : Rat} (a : (↑(3291921*96^12:Nat):Rat) ≤ 3*(16*x))
    (b : (↑(3291921*96^12:Nat):Rat) ≤ 3*(512*y)) :
    (↑(16*96^16:Nat):Rat)<20480*x ∧ (↑(16*96^16:Nat):Rat)<655360*y := by
  grind

theorem lower_both {E : Writer 12} (a : Limit 4 E 8) (out : Report 12) :
    (↑(16*96^16:Nat):Rat)<20480*fullLoss 4 E out ae [] ∧
    (↑(16*96^16:Nat):Rat)<655360*fullLoss 4 E out se [] := by
  have v := cost_floor a out abs_sep
  have w := cost_floor a out sq_sep
  rw [scale_loss] at v w
  exact prices v w

theorem need_nine {E : Writer 12} {out : Report 12} {r : Nat}
    (ad : Adequate 4 E out []) (l : Limit 4 E r) : 9≤r := by
  apply Nat.le_of_not_gt
  intro t
  have a := lower_both (E:=E) (fun w h u => Nat.le_trans (l w h u) (by omega)) out
  exact ad.elim (fun q => Rat.not_lt.mpr q a.1) (fun q => Rat.not_lt.mpr q a.2)

end Nine

#print axioms Nine.scale_loss
#print axioms Nine.prices
#print axioms Nine.lower_both
#print axioms Nine.need_nine
