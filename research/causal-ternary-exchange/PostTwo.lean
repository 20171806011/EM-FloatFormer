import Routes
noncomputable section
namespace Tri

variable {u : ℝ}

theorem use_trial (p : 0 ≤ u) (q : u ≤ 1) (K : Section) (i j : Letter) :
    quad u (counts K i) (pb 2 (counts K i)+counts K j) (pb 2 (counts K j)) ≤
      trial u (value u 0 1 (K i)) (top fun t => value u 0 1 (K t)) := by
  have w := le_top (fun t => value u 0 1 (K t)) j
  have g := trial_mono p q (remaining_post p (K i)) ((remaining_post p (K j)).trans w)
  refine le_trans (le_of_eq ?_) g
  simp only [quad,trial,counts,Nat.cast_add]
  ring

theorem chosen_trial (p : 0 ≤ u) (q : u ≤ 1) (K : Section) (i : Letter) :
    quad u (counts K i) (charge (top (counts K)) (counts K i))
      (finish (top (counts K)) (counts K i)) ≤
    seen u 2 (fun j => value u 0 2 (K j)) (fun j => value u 0 1 (K j)) i := by
  rw [seen,ite_eq_left (by omega : 0 < (2:ℕ))]
  unfold charge finish
  split
  · rename_i h
    obtain ⟨j,e⟩ := top_mem (counts K)
    have z := use_trial p q K i j
    rw [e] at z
    rw [max_eq_right h.le]
    exact le_max_of_le_right z
  rename_i h
  rw [max_eq_left (le_of_not_gt h),full p (K i) 0 2 (by omega)]
  exact le_max_of_le_left (child_floor p q _)

theorem post_floor (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) (g : size A=9) :
    max (D u) (Z u) ≤ value u 0 2 A := by
  refine max_le (two_floor p q A g).2.2 ?_
  cases A with
  | fork K =>
    have t : total (counts K)=9 := g
    have v := total_mono (chosen_trial p q K)
    rw [quad_sum,t] at v
    obtain ⟨l,r⟩ := (root_audit _ t).2.2.2.1
    exact ((quad_mono p q l r).trans v).trans (see_le u 0 2 K)

theorem main_polys (u : ℝ) :
    D u=9+12*u+6*u^2 ∧ X u=9+15*u ∧ Y u=9+14*u+4*u^2 ∧
    Z u=9+15*u+2*u^2 ∧ F u=9+15*u+6*u^2-3*u^3 := by
  norm_num [D,X,Y,Z,F,quad,cubic]
  repeat' first | constructor | ring

theorem phase_test (p : 0 < u) : Y u < X u ↔ u < 1/4 := by
  obtain ⟨_,b,c,_,_⟩ := main_polys u
  rw [b,c]
  constructor
  · intro h
    by_contra! z
    nlinarith only [h,p,z]
  intro h
  nlinarith only [h,p]

theorem low_phase (p : 0 < u) (h : u < 1/4) : mixVal u=Y u := by
  have q : u ≤ 1 := by linarith
  have v : D u ≤ Y u := quad_mono p.le q (by omega) le_rfl
  rw [mixVal,min_eq_right ((phase_test p).2 h).le,max_eq_right v]

theorem high_phase (p : 0 < u) (h : 1/4 ≤ u) : mixVal u=max (D u) (X u) := by
  rw [mixVal,min_eq_left (le_of_not_gt (mt (phase_test p).mp (not_lt.mpr h)))]

end Tri
end

#print axioms Tri.use_trial
#print axioms Tri.chosen_trial
#print axioms Tri.post_floor
#print axioms Tri.main_polys
#print axioms Tri.phase_test
#print axioms Tri.low_phase
#print axioms Tri.high_phase
