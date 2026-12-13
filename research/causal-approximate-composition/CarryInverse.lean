import CarryCanonical

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M]

def inverse (q : Law I) (F : Channel I M) : Channel M I := fun m =>
  if h : 0 < (mix q F).p m then {
    p x := q.p x * (F x).p m / (mix q F).p m
    nn x := div_nonneg (mul_nonneg (q.nn _) ((F _).nn _)) h.le
    total := by
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h.ne' }
  else q

theorem inverse_joint (q : Law I) (F : Channel I M) (m : M) (x : I) :
    (mix q F).p m * (inverse q F m).p x = q.p x * (F x).p m := by
  unfold inverse
  split
  · rename_i h
    exact mul_div_cancel₀ _ h.ne'
  · rename_i h
    rw [le_antisymm (le_of_not_gt h) ((mix q F).nn _),zero_mul]
    refine le_antisymm (mul_nonneg (q.nn _) ((F _).nn _)) ?_
    exact (single_le_sum (f := fun i => q.p i * (F i).p m)
      (fun _ _ => mul_nonneg (q.nn _) ((F _).nn _)) (mem_univ x)).trans (le_of_not_gt h)

theorem reverse_order (q : Law I) (F : Channel I M) (f : M → I → ℝ) :
    value (mix q F) (fun m => value (inverse q F m) (f m)) =
      value q (fun x => value (F x) fun m => f m x) := by
  simp only [value,mul_sum,← mul_assoc,inverse_joint]
  rw [sum_comm]

def reconstruction (a : Belief I) (q : Law I) (F : Channel I M)
    (G : Channel M I) : Pair (I × Bool) where
  left := mix q fun x => mix (F x) fun m => mix (G m) (drawAt a x)
  right := mix q fun x => drawAt a x x

theorem bayes_swap (a : Belief I) (q : Law I) (F : Channel I M) (G : Channel M I) :
    reconstruction a q F G = experiment a (mix q F) (inverse q F) G := by
  unfold reconstruction experiment
  congr 1
  · apply test_ext
    intro f
    simp only [mix_test]
    simpa only [mix_test] using (reverse_order q F (fun m x => value (G m) fun y => value (drawAt a x y) f)).symm
  · apply test_ext
    intro f
    simp only [mix_test]
    simpa only [mix_test,val_const] using
      (reverse_order q F (fun _ x => value (drawAt a x x) f)).symm

theorem posterior_bound (a : Belief I) (q : Law I) (F : Channel I M) (G : Channel M I) :
    tv (reconstruction a q F (inverse q F))^2 ≤ tv (reconstruction a q F G) := by
  rw [bayes_swap,bayes_swap]
  exact square_transfer _ _ _ _

theorem inverse_live {q : Law I} {F : Channel I M} {m : M} (e : 0 < (mix q F).p m)
    (full : ∀ i, 0 < q.p i) (x : I) :
    0 < (inverse q F m).p x ↔ 0 < (F x).p m := by
  have h := inverse_joint q F m x
  exact ⟨fun v => pos_of_mul_pos_right ((mul_pos e v).trans_eq h) (q.nn x),
    fun v => pos_of_mul_pos_right ((mul_pos (full x) v).trans_eq h.symm) e.le⟩

/-- The canonical reconstruction is budget-safe exactly when every
message fiber respects the cost diameter. Other readers need not. -/
theorem diameter {q : Law I} (full : ∀ i, 0 < q.p i) (F : Channel I M) (c : I → ℝ) (b : ℝ) :
    Safe c b F (inverse q F) ↔
      ∀ x y m, 0 < (F x).p m → 0 < (F y).p m → c x ≤ c y+b := by
  constructor
  · intro h x y m p r
    have w := (mix_pos q F m).mpr ⟨x,full x,p⟩
    exact h x m y p ((inverse_live w full y).mpr r)
  · intro h x m y p r
    have w := (mix_pos q F m).mpr ⟨x,full x,p⟩
    exact h x y m p ((inverse_live w full y).mp r)

end Carry

#print axioms Carry.inverse_joint
#print axioms Carry.reverse_order
#print axioms Carry.bayes_swap
#print axioms Carry.posterior_bound
#print axioms Carry.inverse_live
#print axioms Carry.diameter
