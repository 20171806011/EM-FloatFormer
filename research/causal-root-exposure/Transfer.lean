import Dormant
noncomputable section
namespace Recovery

variable {H A O W : Type} [Fintype O] [Fintype A]
variable {b : ℝ} {w : H → ℝ} {s h k : H} {t : Tree H A O W}
variable (r : Desk H W) (l : Law H A O) (n : A → O → Tree H A O W)


theorem exposed_weights (z : ∀ h, 0 < w h)
    (e : test s (.ask r l n) b w) {a : A} (u : 0 < gap r l n b w s a) :
    ∀ h, w h=w s := by
  have p := clip_pos u
  exact e.1.2.1 ((bill_nonneg r l n (z s) free a).trans_lt (sub_pos.mp p))

theorem exposed_cap (v : enough b w (.ask r l n)) (z : ∀ h, 0 < w h)
    (e : test s (.ask r l n) b w) (h : H) (a : A) :
    cap r l n h a=cap r l n s a := by
  have u := e.2.1 h a
  rw [whole_gap r l n v (z h),whole_gap r l n v (z s)] at u
  by_cases c : 0 < gap r l n b w s a
  · rw [exposed_weights r l n z e c h] at u
    exact mul_left_cancel₀ (z s).ne' u
  have y : w s * cap r l n s a=0 := by
    rw [← whole_gap r l n v (z s)]
    exact le_antisymm (le_of_not_gt c) (le_max_left _ _)
  exact ((mul_eq_zero.mp (u.trans y)).resolve_left (z h).ne').trans
    ((mul_eq_zero.mp y).resolve_left (z s).ne').symm

theorem inherited_forecast (f : calibrated (.ask r l n)) (v : enough b w (.ask r l n))
    (z : ∀ h, 0 < w h) (e : test s (.ask r l n) b w)
    (p : ∀ h, r.p h=r.p s) {a : A} (o : O) (u : 0 < gap r l n b w s a) :
    ∀ h, (desk (n a o)).p h=(desk (n a o)).p s := by
  have y := local_data _ (e.2.2 a o u)
  by_cases t : stopCost (gap r l n b w s a) (edge l w a o) s (n a o)<gap r l n b w s a
  · exact forecast_visible y t
  have j (h : H) : (desk (n a o)).p h=r.p h := by
    have d := (le_of_not_gt t).trans_eq (y.1 h).symm
    have d' := d.trans (min_le_right _ _)
    rw [← e.2.1 h,whole_gap r l n v (z h),edge,mul_assoc] at d'
    exact at_equality r l n f h a o (le_of_mul_le_mul_left d' (z h))
  exact fun h => (j h).trans ((p h).trans (j s).symm)

theorem inherited_gate (v : enough b w (.ask r l n)) (z : ∀ h, 0 < w h)
    (e : test s (.ask r l n) b w) (h : H) (a : A) (o : O)
    (j : label h (n a o)=label s (n a o)) :
    gate r l n h a o=gate r l n s a o := by
  rw [gate,gate,exposed_cap r l n v z e h a,free_equal j]
  split
  next g =>
    have u : 0 < gap r l n b w s a := by
      rw [whole_gap r l n v (z s)]
      exact mul_pos (z s) g.1
    have y := local_data _ (e.2.2 a o u)
    have t := y.2.1 (lt_min u (mul_pos (edge_pos l z a o s) g.2)) h
    rw [edge,edge,exposed_weights r l n z e u h] at t
    exact mul_left_cancel₀ (z s).ne' t
  rfl

end Recovery

#print axioms Recovery.exposed_weights
#print axioms Recovery.exposed_cap
#print axioms Recovery.inherited_forecast
#print axioms Recovery.inherited_gate
