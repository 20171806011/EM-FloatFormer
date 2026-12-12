import Transpose
noncomputable section
namespace Tilt

-- Fair mass, then zero-section projection for each forced pre move.
def density (n m : ℕ) := (m:ℝ) / 2^n

def projected : ℕ → ℕ → ℕ → ℝ
  | n,0,m => density n m
  | 0,_+1,m => m
  | n+1,r+1,m => projected n r (low n m)

-- One closed-neighbourhood step for each forced post move.
def cascade (n r : ℕ) : ℕ → ℕ → ℝ
  | 0,m => projected n r m
  | s+1,m => cascade n r s (near n m)

theorem density_split (n x y : ℕ) :
    density (n+1) (x+y)=avg (density n x) (density n y) := by
  unfold density avg
  rw [Nat.cast_add,pow_succ]
  ring

theorem density_strict (n : ℕ) : StrictMono (density n) := by
  intro x y t
  exact div_lt_div_of_pos_right (by exact_mod_cast t) (by positivity)

theorem projected_mono (n r : ℕ) : Monotone (projected n r) := by
  induction r generalizing n with
  | zero =>
    intro i j e
    rw [projected,projected]
    exact (density_strict n).monotone e
  | succ r ih =>
    intro x y h
    cases n with
    | zero => simp only [projected]; exact_mod_cast h
    | succ n => exact ih n (low_monotone n h)

theorem cascade_mono (n r s : ℕ) : Monotone (cascade n r s) := by
  induction s with
  | zero => exact projected_mono n r
  | succ s ih => exact fun _ _ h => ih (near_mono n h)

theorem cascade_zero (r s m : ℕ) : cascade 0 r s m=(m:ℝ) := by
  induction s with
  | zero => cases r <;> simp [cascade,projected,density]
  | succ s ih => rw [cascade,near,ih]

theorem cascade_post (n r s m : ℕ) :
    cascade n r (s+1) m=cascade n r s (near n m) := by rfl

theorem cascade_pre (n r s m : ℕ) :
    cascade (n+1) (r+1) s m=cascade n r s (low n m) := by
  induction s generalizing m with
  | zero => rfl
  | succ s ih => rw [cascade_post,ih,(transposed_threshold _ _).1,cascade_post]

theorem cascade_max (n r s x y : ℕ) :
    cascade n r s (max x y)=max (cascade n r s x) (cascade n r s y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (cascade_mono n r s h)]
  rw [max_eq_left h,max_eq_left (cascade_mono n r s h)]

theorem low_base (x y : ℕ) : low 0 (x+y) ≤ max x y := by
  rcases le_total y x with h|h
  · rw [max_eq_left h]
    exact low_min _ _ x y rfl h
  rw [max_eq_right h]
  exact low_min _ _ y x (add_comm _ _) h

theorem low_step (n x y : ℕ) :
    low (n+1) (x+y) ≤ max (max x y) (low n x+low n y) := by
  have e := ibill_le (n+1) x y
  unfold imbalance at e
  have i := high_fit n x
  have j := high_fit n y
  have k := high_fit (n+1) (x+y)
  have r := low_high n x
  have s := low_high n y
  have t := low_high (n+1) (x+y)
  omega

theorem cross_bound (n m : ℕ) :
    low n (high (n+1) m) ≤ high n (low (n+1) m) := by
  have h := high_monotone n (threshold (n+1) m)
  rw [(transposed_threshold _ _).2] at h
  exact h

theorem wait_projection (n r m : ℕ) :
    avg (projected n r (low n m)) (projected n r (high n m)) ≤ projected (n+1) r m := by
  induction r generalizing n m with
  | zero =>
    simp only [projected,← density_split,low_high,le_refl]
  | succ r ih =>
    cases n with
    | zero =>
      have h := low_large 0 m
      rw [projected,projected,projected]
      have l : (high 0 m:ℝ) ≤ low 0 m := by exact_mod_cast h
      have e : projected 0 r (low 0 m)=(low 0 m:ℝ) := cascade_zero r 0 _
      rw [e]
      unfold avg
      linarith
    | succ n =>
      simp only [projected]
      refine le_trans ?_ (ih n (low (n+1) m))
      exact avg_mono le_rfl (projected_mono _ _ (cross_bound _ _))

end Tilt
end

#print axioms Tilt.density_split
#print axioms Tilt.density_strict
#print axioms Tilt.projected_mono
#print axioms Tilt.cascade_mono
#print axioms Tilt.cascade_zero
#print axioms Tilt.cascade_post
#print axioms Tilt.cascade_pre
#print axioms Tilt.cascade_max
#print axioms Tilt.low_base
#print axioms Tilt.low_step
#print axioms Tilt.cross_bound
#print axioms Tilt.wait_projection
