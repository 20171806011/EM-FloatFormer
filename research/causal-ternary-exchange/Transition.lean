import Cobalt
noncomputable section
namespace Tri

variable {u : ℝ} {n : ℕ}

def Shared (u : ℝ) (m : ℕ) (A : Event n) := ∀ r s, Hardest u r s m A

theorem no_effect (A : Event n) (r s : ℕ) : value 0 r s A = (size A : ℝ) := by
  induction A generalizing r s with
  | leaf x => cases x <;> simp [size,value]
  | fork K ih => simp [value,act,seen,direct,trial,total,size,ih]

theorem shared_zero (A : Event n) {m : ℕ} (h : size A=m) : Shared 0 m A := by
  refine fun _ _ => ⟨h,?_⟩
  intro B e
  rw [no_effect,no_effect,e,h]

theorem mixed_optimum (p : 0 < u) (q : u ≤ 1) :
    (∀ A : Event 3, size A=9 → mixVal u ≤ value u 1 1 A) ∧
    ∃ A : Event 3, size A=9 ∧ value u 1 1 A=mixVal u := by
  refine ⟨mixed_lower p.le q,?_⟩
  rcases lt_or_ge u (1/4) with h|h
  · exact ⟨amber,amber_counts.1,(amber_mix p.le q).trans (low_phase p h).symm⟩
  exact ⟨cobalt,cobalt_counts.1,(cobalt_mix p.le q).trans (high_phase p h).symm⟩

theorem cobalt_all (p : 0 < u) (q : u ≤ 1) (h : 1/4 ≤ u) : Shared u 9 cobalt := by
  intro r s
  by_cases z : 3 ≤ r+s
  · refine ⟨cobalt_counts.1,?_⟩
    intro A t
    rw [full p.le _ _ _ z,full p.le A _ _ z,cobalt_free p.le q]
    exact full_lower p.le q A t
  rcases (show r=0 ∧ s=0 ∨ r=1 ∧ s=0 ∨ r=0 ∧ s=1 ∨
      r=2 ∧ s=0 ∨ r=1 ∧ s=1 ∨ r=0 ∧ s=2 by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨cobalt_counts.1,by intro A t;rw [idle,idle,cobalt_counts.1,t]⟩
  · exact (early_pairs p.le).2.2.1
  · exact (early_pairs p.le).2.2.2
  · exact ⟨cobalt_counts.1,by intro A t; rw [cobalt_pre2 p.le q];exact (two_floor p.le q A t).1⟩
  · refine ⟨cobalt_counts.1,?_⟩
    intro A t
    rw [cobalt_mix p.le q,←high_phase p h]
    exact mixed_lower p.le q A t
  exact ⟨cobalt_counts.1,by intro A t;rw [cobalt_post2 p.le q];exact post_floor p.le q A t⟩

theorem conflict_at_three (p : 0 < u) (q : u ≤ 1) (h : u < 1/4) :
    ¬∃ A : Event 3, Hardest u 0 1 9 A ∧ Hardest u 1 1 9 A := by
  rintro ⟨A,⟨g,t⟩,⟨_,m⟩⟩
  specialize t cobalt cobalt_counts.1
  rw [single_post p.le,single_post p.le,g,cobalt_counts.1,cobalt_counts.2.2] at t
  unfold trial at t
  have v : post A ≤ 21 := by
    have z := le_of_mul_le_mul_left (le_of_add_le_add_left t) p
    exact_mod_cast z
  have a := forced_collision p.le q A g v
  specialize m amber amber_counts.1
  rw [amber_mix p.le q] at m
  exact not_le.mpr ((phase_test p).2 h) (a.trans m)

theorem three_transition (p : 0 ≤ u) (q : u ≤ 1) :
    (∃ A : Event 3, Shared u 9 A) ↔ u=0 ∨ 1/4 ≤ u := by
  constructor
  · rintro ⟨A,g⟩
    rcases p.eq_or_lt with z|v
    · exact Or.inl z.symm
    exact Or.inr (le_of_not_gt fun h => conflict_at_three v q h ⟨A,g 0 1,g 1 1⟩)
  rintro (rfl|h)
  · exact ⟨cobalt,shared_zero _ cobalt_counts.1⟩
  exact ⟨cobalt,cobalt_all (by linarith) q h⟩

theorem four_transition (p : 0 ≤ u) : (∃ A : Event 4, Shared u 27 A) ↔ u=0 := by
  constructor
  · rintro ⟨A,g⟩
    rcases p.eq_or_lt with z|v
    · exact z.symm
    exact (four_conflict v ⟨A,g 1 0,g 0 1⟩).elim
  rintro rfl
  exact ⟨leftTree,shared_zero _ left_counts.1⟩

theorem below_coordinate (p : 0 < u) (q : u < 1) :
    value u 3 0 cobalt / 27 < (1+2*u)/3 := by
  rw [full p.le _ 3 0 (by omega),cobalt_free p.le q.le,(main_polys u).2.2.2.2]
  have t : 0 < u*(1-u)^2 := by have := sub_pos.mpr q; positivity
  linarith

end Tri
end

#print axioms Tri.no_effect
#print axioms Tri.shared_zero
#print axioms Tri.mixed_optimum
#print axioms Tri.cobalt_all
#print axioms Tri.conflict_at_three
#print axioms Tri.three_transition
#print axioms Tri.four_transition
#print axioms Tri.below_coordinate
