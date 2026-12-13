import Cascade
noncomputable section
namespace Tilt

-- A proposed zero can either be retained, or deterministically switched
-- to one after it is read. No post credit is spent in the former case.
def arm (n r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0,x,_ => cascade n r 0 x
  | s+1,x,y => max (cascade n r (s+1) x) (cascade n r s y)

def seeing (n r s x y : ℕ) := avg (arm n r s x y) (arm n r s y x)

def stage (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,s,x,y => seeing n 0 s x y
  | r+1,s,x,y =>
    max (seeing n (r+1) s x y) (max (cascade n r s x) (cascade n r s y))

theorem arm_expand (n r s x y : ℕ) :
    arm n r (s+1) x y=cascade n r s (max (near n x) y) := by
  rw [arm,cascade_post,cascade_max]

theorem no_cross (n r s x y : ℕ) (g : y ≤ near n x) :
    arm n r s x y=cascade n r s x := by
  cases s with
  | zero => rfl
  | succ s => rw [arm_expand,max_eq_left g,cascade_post]

theorem covered (n x y : ℕ) :
    max (near n y) x ≤ near n (max (near n x) y) := by
  exact max_le (near_mono n (le_max_right _ _)) ((near_large n x).trans
    ((le_max_left _ _).trans (near_large _ _)))

theorem expand_sees (n r s x y : ℕ) :
    seeing n r (s+1) x y =
    seeing n r s (max (near n x) y) (max (near n y) x) := by
  rw [seeing,arm_expand,arm_expand,seeing,no_cross _ _ _ _ _ (covered n x y),
    no_cross _ _ _ _ _ (covered n y x)]

theorem sees_lower (n s x y : ℕ) :
    cascade (n+1) 0 s (x+y) ≤ seeing n 0 s x y := by
  induction s generalizing x y with
  | zero =>
    simp only [seeing,arm,cascade,projected,density_split,le_refl]
  | succ s ih =>
    rw [cascade_post,expand_sees]
    exact (cascade_mono _ _ _ (near_le n x y)).trans (ih _ _)

theorem sees_upper (n r s m : ℕ) :
    seeing n r s (low n m) (high n m) ≤ cascade (n+1) r s m := by
  induction s generalizing m with
  | zero => exact wait_projection n r m
  | succ s ih =>
    rw [expand_sees,cascade_post,max_eq_left ((low_large n m).trans (near_large _ _)),
      max_eq_right (threshold n m),← (transposed_threshold n m).1,← (transposed_threshold n m).2]
    exact ih _

theorem sees_lift (n r s x y : ℕ) :
    seeing (n+1) (r+1) s x y=seeing n r s (low n x) (low n y) := by
  cases s <;> simp only [seeing,arm,cascade_pre]

theorem stage_lift (n r s x y : ℕ) :
    stage n r s (low n x) (low n y) ≤ stage (n+1) (r+1) s x y := by
  conv_rhs => rw [stage,sees_lift]
  cases r with
  | zero =>
    rw [stage]
    exact le_max_left _ _
  | succ r =>
    rw [stage,cascade_pre,cascade_pre]

theorem stage_lower (n r s x y : ℕ) :
    cascade (n+1) r s (x+y) ≤ stage n r s x y := by
  induction n generalizing r x y with
  | zero =>
    cases r with
    | zero => exact sees_lower _ _ _ _
    | succ r =>
      rw [cascade_pre,stage]
      refine le_max_of_le_right ?_
      rw [← cascade_max]
      exact cascade_mono _ _ _ (low_base _ _)
  | succ n ih =>
    cases r with
    | zero => exact sees_lower _ _ _ _
    | succ r =>
      rw [cascade_pre]
      refine (cascade_mono _ r s (low_step n x y)).trans ?_
      rw [cascade_max,cascade_max]
      refine max_le ?_ ((ih r _ _).trans (stage_lift _ _ _ _ _))
      rw [stage]
      exact le_max_right _ _

theorem stage_exact (n r s m : ℕ) :
    stage n r s (low n m) (high n m)=cascade (n+1) r s m := by
  apply le_antisymm
  · cases r with
    | zero => exact sees_upper _ _ _ _
    | succ r =>
      rw [stage]
      refine max_le (sees_upper _ _ _ _) ?_
      rw [cascade_pre,max_eq_left (cascade_mono _ _ _ (low_large n m))]
  have e := stage_lower n r s (low n m) (high n m)
  rw [low_high] at e
  exact e

end Tilt
end

#print axioms Tilt.arm_expand
#print axioms Tilt.no_cross
#print axioms Tilt.covered
#print axioms Tilt.expand_sees
#print axioms Tilt.sees_lower
#print axioms Tilt.sees_upper
#print axioms Tilt.sees_lift
#print axioms Tilt.stage_lift
#print axioms Tilt.stage_lower
#print axioms Tilt.stage_exact
