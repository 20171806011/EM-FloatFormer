import CoinCalendar

noncomputable section
namespace Needle

theorem add_cap {S : Type} (D : Device S) (x : Word) (k n : ℕ) :
    ceilingCost D (k+n) x ≤ ceilingCost D k x + nodes k (premium D n) x := by
  induction k generalizing x with
  | zero =>
    rw [Nat.zero_add]
    change ceilingCost D n x ≤ loss D mix truth x + premium D n x
    rw [premium]
    linarith
  | succ k ih =>
    rw [Nat.succ_add,ceilingCost,ceilingCost,nodes]
    have pos (z : Word) : 0 ≤ nodes k (premium D n) z := by
      have h := node_order (x := z) (n := k) (F := fun y => (0:ℝ)*mix y)
        (G := premium D n) (fun y _ => by rw [zero_mul];exact premium_nn _ _ _)
      rw [node_scale,zero_mul] at h
      exact h
    apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right (add_nonneg (pos _) (pos _)))
    apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
    linarith only [ih (x++[false]),ih (x++[true])]

def earlyTest (x : Word) := decide (x = [true,true,true])

set_option maxHeartbeats 2400000 in
theorem bad_stop : stopRisk short earlyTest 0 5 = 73/1024 := by
  norm_num [stopRisk,nodes,stopped,earlyTest,loss_eq,out,state,walk,short,shortRead,shortWrite,
    pick,rise,fall,mix,iid,pbit,abs_of_neg,abs_of_nonneg]

set_option maxHeartbeats 3000000 in
theorem good_start : ceilingCost lesson 5 [] = 115/2048 := by
  rw [early_ceiling (by simp)]
  norm_num [ceilingCost,loss_eq,out,state,walk,tuned,short,shortRead,shortWrite,
    pick,rise,fall,mix,iid,pbit,abs_of_neg,abs_of_nonneg,max_def]

end Needle

#print axioms Needle.add_cap
#print axioms Needle.bad_stop
#print axioms Needle.good_start
