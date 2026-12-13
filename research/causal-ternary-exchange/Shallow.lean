import Transition
noncomputable section
namespace Tri

variable {u : ℝ}

theorem shallow_value (p : 0 ≤ u) (q : u ≤ 1) : free u (row 0 1 2)=3+6*u := by
  obtain ⟨a,b,c,_⟩ := face_values p
  rw [row,free_branch,a,b,c,advance,
    max_eq_right (by linarith : 1+2*u ≤ 2+u),max_eq_right (by linarith)]
  unfold trial
  ring

theorem shallow_bound (p : 0 ≤ u) (q : u ≤ 1) (A : Event 2) (h : size A=3) :
    3+6*u ≤ free u A := by
  have z := child_floor p q A
  rw [h] at z
  refine le_trans (le_of_eq ?_) z
  change 3+6*u = quad u 3 12 9
  norm_num [quad]
  ring

theorem shared_two (p : 0 ≤ u) (q : u ≤ 1) : Shared u 3 (row 0 1 2) := by
  intro r s
  by_cases h : 2 ≤ r+s
  · refine ⟨depth_two.1,?_⟩
    intro A t
    rw [full p _ _ _ h,full p A _ _ h,shallow_value p q]
    exact shallow_bound p q A t
  rcases (show r=0 ∧ s=0 ∨ r=1 ∧ s=0 ∨ r=0 ∧ s=1 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨depth_two.1,by intro A t;rw [idle,idle,depth_two.1,t]⟩
  · exact (early_pairs p).2.1.1
  exact (early_pairs p).2.1.2

theorem shared_one (p : 0 ≤ u) : Shared u 1 (fan 1) := by
  intro r s
  refine ⟨depth_one.1,?_⟩
  intro A t
  by_cases h : 1 ≤ r+s
  · rw [full p _ _ _ h,full p A _ _ h,exact_face p,exact_face p,depth_one.1,t]
  obtain ⟨rfl,rfl⟩ : r=0 ∧ s=0 := by omega
  rw [idle,idle,depth_one.1,t]

theorem first_loss (p : 0 < u) (q : u ≤ 1) :
    Shared u 1 (fan 1) ∧ Shared u 3 (row 0 1 2) ∧
    ((∃ A : Event 3, Shared u 9 A) ↔ 1/4 ≤ u) ∧ ¬∃ A : Event 4, Both u 27 A := by
  refine ⟨shared_one p.le,shared_two p.le q,?_,four_conflict p⟩
  rw [three_transition p.le q, or_iff_right (ne_of_gt p)]

end Tri
end

#print axioms Tri.shallow_value
#print axioms Tri.shallow_bound
#print axioms Tri.shared_two
#print axioms Tri.shared_one
#print axioms Tri.first_loss
