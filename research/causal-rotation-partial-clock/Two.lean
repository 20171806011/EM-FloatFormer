import Charges

/-! An exact unrestricted continuum example at the first record q=1.
The same two-state machine works for *every* phase interface. -/
noncomputable section
namespace PhaseCost.Rotation

theorem two_noise :
    3/5 < noise 2 ∧ noise 2 < 4/5 ∧ (noise 2)^3 = noise 2/2 := by
  have h := noise_sq (show 0 < 2 by decide)
  norm_num at h
  have pos : 0 < noise 2 := by unfold noise; positivity
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  linear_combination (noise 2/2)*h

theorem two_target (x : ℕ → Input) (q : Bool) :
    proj q (plant x 2 / 2) =
      if q then 3/10*(x 0).val + (x 1).val/2 else 2/5*(x 0).val := by
  cases q <;> norm_num [plant, proj, R, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;> ring

def half_machine : Machine Input Policy Bool where
  start := false
  write _ _ u := if 1/2 ≤ u.val then true else false
  out b := ⟨id,fun q _ => if q then (if b then 21/40 else 11/40) else 1/5⟩

theorem half_works (p : ℕ) (x : ℕ → Input) :
    experiment 2 x (half_machine.out (run half_machine p x 2)) := by
  intro q _ _
  have u := (x 0).property
  have v := (x 1).property
  obtain ⟨lo,_,cube⟩ := two_noise
  norm_num [run, half_machine, two_target,cube]
  cases q <;> split_ifs <;> norm_num [abs_le] <;> constructor <;> linarith

def one : Input := ⟨1,by norm_num⟩

theorem extremes (q : Bool) :
    |proj q (plant (fun _ => one) 2/2 - plant (fun _ => zero) 2/2)| =
    if q then 4/5 else 2/5 := by
  rw [proj_sub,two_target,two_target]
  cases q <;> norm_num [one,zero]

theorem two_lower {p W : ℕ} (h : Fits (experiment 2) 2 p W) : 2 ≤ W := by
  obtain ⟨M,inst,card,m,ok⟩ := h
  let _ : Fintype M := inst
  by_contra! bad
  have small : Fintype.card M ≤ 1 := by omega
  have hi := ok (fun _ => one)
  have lo := ok (fun _ => zero)
  rw [Fintype.card_le_one_iff.mp small (run m p (fun _ => one) 2)
    (run m p (fun _ => zero) 2)] at hi
  have gap := common_receipt hi lo true
  obtain ⟨lb,ub,cube⟩ := two_noise
  norm_num [extremes,cube] at gap
  split_ifs at gap <;> specialize gap (by linarith) <;> linarith

theorem two_exact (p : ℕ) : width 2 p = 2 := by
  have opt := is_optimal (show 0 < 2 by decide) p
  exact Nat.le_antisymm
    (opt.2 2 ⟨Bool,inferInstance,Fintype.card_bool.le,half_machine,half_works p⟩)
    (two_lower opt.1)

#print axioms two_noise
#print axioms two_target
#print axioms half_works
#print axioms extremes
#print axioms two_lower
#print axioms two_exact

end PhaseCost.Rotation
