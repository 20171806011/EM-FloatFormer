import CarryBrier

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I M : Type} [Fintype I] [Fintype M]

omit [Fintype I] in
theorem observe_bound {f : I × Bool → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (u v : ℝ) (x : I) :
    observe u f x - observe v f x ≤ |u-v| := by
  have a := h (x,true)
  have b := h (x,false)
  have e : |f (x,true)-f (x,false)| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show observe u f x - observe v f x =
        (u-v)*(f (x,true)-f (x,false)) from by unfold observe; ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) e

def deviation (a : Belief I) (W : Law M) (D : Channel M I) :=
  value W fun m => value (D m) fun x => |msgBelief a D m - a.t x|

theorem canonical_upper (a : Belief I) (W : Law M) (D : Channel M I) :
    tv (experiment a W D D) ≤ deviation a W D := by
  rw [tv,← reward_eq,one_mul,one_mul,experiment_left,experiment_right,← val_sub]
  apply val_mono
  intro m
  rw [← val_sub]
  exact val_mono _ fun x => observe_bound (reject_range _ _ _) _ _ x

theorem mean_square (p : Law I) (f : I → ℝ) :
    (value p f)^2 ≤ value p (fun x => (f x)^2) := by
  have t := square_center p f 0
  simp only [sub_zero] at t
  exact t.symm ▸ le_add_of_nonneg_left (val_nonneg p fun _ => sq_nonneg _)

theorem deviation_squared (a : Belief I) (W : Law M) (D : Channel M I) :
    (deviation a W D)^2 ≤ dispersion a W D := by
  refine le_trans (mean_square W (fun m => value (D m) fun x => |msgBelief a D m-a.t x|)) ?_
  apply val_mono
  intro m
  simpa only [sq_abs,sub_sq_comm (msgBelief a D m)] using
    mean_square (D m) (fun x => |msgBelief a D m-a.t x|)

/-- The posterior redraw bound is sharp in the small-error regime.
No support or charging rights are inferred from this inequality. -/
theorem square_transfer (a : Belief I) (W : Law M) (D G : Channel M I) :
    tv (experiment a W D D)^2 ≤ tv (experiment a W D G) := by
  have h := canonical_upper a W D
  have t : 0 ≤ tv (experiment a W D D) := sum_nonneg fun _ _ => pp_nonneg _
  exact (pow_le_pow_left₀ t h 2).trans ((deviation_squared a W D).trans
    ((dispersion_lower a W D G).trans (brier_lower a W D G)))

def readBack (f : I → M) (a : Belief I) (D : Channel M I) (z : I × Bool) : ℝ :=
  if msgBelief a D (f z.1) ≥ a.t z.1 then (if z.2 then 1 else 0)
    else (if z.2 then 0 else 1)

omit [Fintype M] in
theorem readBack_range (f : I → M) (a : Belief I) (D : Channel M I) (z : I × Bool) :
    0 ≤ readBack f a D z ∧ readBack f a D z ≤ 1 := by
  unfold readBack
  split <;> split <;> norm_num

theorem canonical_exact (a : Belief I) (W : Law M) (D : Channel M I) (f : I → M)
    (h : ∀ m x, 0 < (D m).p x → f x = m) :
    tv (experiment a W D D) = deviation a W D := by
  refine le_antisymm (canonical_upper _ _ _) ?_
  apply le_trans _ (reward_le _ 1 1 _ (readBack_range f a D))
  rw [one_mul,one_mul,experiment_left,experiment_right,← val_sub]
  apply val_mono
  intro m
  rw [← val_sub]
  apply val_support_le
  intro x e
  simp only [observe,readBack,h m x e,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i k
    rw [abs_of_nonneg (sub_nonneg.mpr k)]
    linarith
  · rename_i k
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge k))]
    linarith

end Carry

#print axioms Carry.observe_bound
#print axioms Carry.canonical_upper
#print axioms Carry.mean_square
#print axioms Carry.deviation_squared
#print axioms Carry.square_transfer
#print axioms Carry.readBack_range
#print axioms Carry.canonical_exact
