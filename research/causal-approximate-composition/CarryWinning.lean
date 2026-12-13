import CarryMarket
import CarryContact

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [LinearOrder I] [Fintype M] [Fintype J]
variable {p q r : Law I} {cap c : I → ℝ}
variable {C : Pair J}

def winningTest (p q : Law I) (C : Pair J) (z : J) :=
  reject (⟨p,q⟩ : Pair I) (C.left.p z) (C.right.p z)

omit [LinearOrder I] in
theorem mark_cut (p q : Law I) (i : I) (z w : J)
    (a : C.left.p z < C.right.p z) (b : C.right.p w < C.left.p w) :
    winningTest p q C z i ≤ winningTest p q C w i := by
  have v (k : C.right.p z*q.p i < C.left.p z*p.p i) :
      C.right.p w*q.p i < C.left.p w*p.p i := by
    have r : q.p i < p.p i :=
      lt_of_not_ge fun t => k.not_ge (mul_le_mul a.le t (p.nn _) (C.right.nn _))
    exact (mul_le_mul_of_nonneg_right b.le (q.nn _)).trans_lt
      (mul_lt_mul_of_pos_left r ((C.right.nn w).trans_lt b))
  simp only [winningTest,reject]
  split_ifs with l r
  · exact le_rfl
  · exact False.elim (r (v l))
  · exact zero_le_one
  · exact le_rfl

theorem winning_valid (g : Minimal q p cap) (full : ∀ i, 0 < q.p i) (C : Pair J) :
    UpperTest C (winningTest p q C) := by
  refine ⟨?_,fun z => cut_mono g full (C.left.nn z) _,mark_cut p q⟩
  intro z i
  unfold winningTest reject
  split <;> simp

omit [LinearOrder I] in
theorem winning_exact (p q : Law I) (C : Pair J) :
    ticketRisk p C.left (winningTest p q C) - ticketRisk q C.right (winningTest p q C) =
      fixed (⟨p,q⟩ : Pair I) C := by
  rw [ticket_gap (⟨p,q⟩ : Pair I),fixed_swap]
  apply sum_congr rfl
  exact fun z _ => reward_eq (⟨p,q⟩ : Pair I) _ _

theorem winning_robust (g : Minimal q p cap) (full : ∀ i, 0 < q.p i)
    (row : beneath r cap) (C : Pair J) :
    fixed (⟨p,q⟩ : Pair I) C ≤
      ticketRisk r C.left (winningTest p q C) - ticketRisk q C.right (winningTest p q C) := by
  rw [← winning_exact]
  refine sub_le_sub ?_ le_rfl
  unfold ticketRisk
  rw [val_comm p C.left,val_comm r C.left]
  exact val_mono _ fun z => cut_supports g full row (C.left.nn z) _

end Carry

#print axioms Carry.mark_cut
#print axioms Carry.winning_valid
#print axioms Carry.winning_exact
#print axioms Carry.winning_robust
