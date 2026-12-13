import CoinModulus
import CoinCompare

noncomputable section
namespace Needle

variable {S : Type} {D : Device S} {T A : ℕ}

theorem exact_risk (p : ∀ x : Word, x.length = T → out D x = truth x) :
    risk D mix truth T = 0 := by
  rw [risk,show (0:ℝ) = 0 * nodes T mix [] by ring,← node_scale]
  apply nodes_congr
  intro x h
  simp at h
  rw [loss,p x h,sub_self,abs_zero,mul_zero,zero_mul]

/-- Every error of an endpoint classifier lies outside the corresponding
typical count window. -/
theorem windows (h : ∀ x : Word, x.length = T →
    (out D x = 1/4 ∧ ¬Near true T A (heads x)) ∨
    (out D x = 3/4 ∧ ¬Near false T A (heads x))) :
    4*(A:ℝ)^2 * risk D mix truth T ≤ 6*T := by
  have q := transfer_upper (T := T) (D := D)
    (fun x => dev false T (heads x)^2) (fun x => dev true T (heads x)^2) (4*(A:ℝ)^2)
  have b (p : Bool) : avg p T (fun x => dev p T (heads x)^2) = 3*T := variance p T
  rw [b,b] at q
  apply le_trans (q ?_) (by linarith)
  intro x l
  rcases h x l with ⟨t,z⟩|⟨t,z⟩
  · rw [endpoint_quarter _ _ t]
    linarith only [mul_le_mul_of_nonneg_left (far_cost z) (iid_pos true x).le,
      mul_nonneg (iid_pos false x).le (sq_nonneg (dev false T (heads x)))]
  rw [endpoint_high _ _ t]
  linarith only [mul_le_mul_of_nonneg_left (far_cost z) (iid_pos false x).le,
    mul_nonneg (iid_pos true x).le (sq_nonneg (dev true T (heads x)))]

theorem windows_ok (b : 4*((5*scale T:ℕ):ℝ)^2 * risk D mix truth T ≤ 6*T) :
    risk D mix truth T ≤ 1/16 := by
  have a : (T:ℝ) < (scale T:ℝ)^2 := by exact_mod_cast (scale_bounds T).2
  have z : (0:ℝ) < scale T := by exact_mod_cast (show 0 < scale T by unfold scale;omega)
  apply le_of_mul_le_mul_left _ (show 0 < 4*((5*scale T:ℕ):ℝ)^2 by push_cast; positivity)
  apply b.trans
  push_cast
  nlinarith

end Needle

#print axioms Needle.exact_risk
#print axioms Needle.windows
#print axioms Needle.windows_ok
