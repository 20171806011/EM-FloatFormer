import CarryFloorTests

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {ρ t d : ℝ} (a : Atomic (1/2) ρ) (w : TinyShift t)

theorem trial_X : deficit (trialPair w) (1/2) = 0 := by
  rw [deficit_price,profile,trial_low]
  norm_num

theorem trial_Y : deficit (flipPair (trialPair w)) (1/2) = 1/8+t := trial_high w

theorem third_floor (v : 0 < ρ) (h : ρ ≤ 1/3) : Atomic (1/2) ρ :=
  ⟨by norm_num,by norm_num,v,by linarith,by norm_num;linarith⟩

include a in
theorem trial_restricted :
    ThreeBounds a (trialPair w) ((1-ρ)*(1/8+t)) := by
  have y : 0 ≤ 1/8+t := by linarith [w.nn]
  have v := a.second
  norm_num at v
  have b := mul_le_mul_of_nonneg_right v y
  have g := right_vanish a (trial_X w)
  rw [ThreeBounds,trial_X,trial_Y]
  exact ⟨mul_nonneg (atom_bounds a).2.2.1.le y,by linarith only [b],
    add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos a.floor.le g)⟩

theorem width_two_floor :
    Feasible (trialSource w) fare 0
      (fun p => ProbeBound a (⟨p,trialSource w⟩ : Pair _) d) Bool ↔
        (1-ρ)*(1/8+t) ≤ d := by
  constructor
  · rintro ⟨F,G,v,k⟩
    let p := outputLaw (trialSource w) F G
    have g : Shared (⟨p,trialSource w⟩ : Pair _) := fun i _ => trial_positive w i
    have y : 0 ≤ d := (deficit_nonneg _ _).trans ((finite_floor a _ g).mp k).1
    have u := (atom_bounds a).2.2.1
    have z := losing_fraction a g k
    rw [mul_comm,← le_div_iff₀ u]
    exact (width_two_value w _ (div_nonneg y u.le)).mp ⟨F,G,v,z⟩
  intro v
  refine ⟨trialWrite,trialRead,trial_safe,?_⟩
  rw [trial_output]
  have h := (finite_floor a _ (trial_shared w)).mpr (trial_restricted a w)
  intro J _ C y
  exact (h J C y).trans (add_le_add le_rfl v)

theorem sharp_floor_market :
    ReportBudget (trialSource w) fare 0 (sampleThree a)
      (fun C => fixed halfMirror C + d) Bool ↔ (1-ρ)*(1/8+t) ≤ d :=
  (floor_market a _ (trial_positive w) _ fare_strict 0 d Bool).trans
    (width_two_floor a w)

/-- At the unperturbed source's allowance, the first detector must
be allowed an atom strictly smaller than this cutoff. -/
theorem atom_resolution :
    ¬ ReportBudget (trialSource w) fare 0 (sampleThree a)
      (fun C => fixed halfMirror C + 1/8) Bool ↔ ρ < t/(1/8+t) := by
  rw [sharp_floor_market,not_le,lt_div_iff₀ (by linarith [w.nn] : 0 < 1/8+t)]
  constructor <;> intro h <;> linarith only [h]

end Carry

#print axioms Carry.trial_X
#print axioms Carry.trial_Y
#print axioms Carry.third_floor
#print axioms Carry.trial_restricted
#print axioms Carry.width_two_floor
#print axioms Carry.sharp_floor_market
#print axioms Carry.atom_resolution
