import Bernstein
noncomputable section
namespace Tri

abbrev Section := Letter → Event 2
def counts (K : Section) (i : Letter) := size (K i)
def D (u : ℝ) := quad u 9 30 27
def X (u : ℝ) := quad u 9 33 24
def Y (u : ℝ) := quad u 9 32 27
def Z (u : ℝ) := quad u 9 33 26
def F (u : ℝ) := cubic u 9 42 63 27
def mixVal (u : ℝ) := max (D u) (min (X u) (Y u))

variable {u : ℝ} {K : Section}

theorem remaining_pre (p : 0 ≤ u) (A : Event 2) :
    trial u (size A) (pa 2 (size A)) ≤ value u 1 0 A := by
  rw [single_pre p]
  have e := (three_lower (by omega) A).1
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast e) p)

theorem remaining_post (p : 0 ≤ u) (A : Event 2) :
    trial u (size A) (pb 2 (size A)) ≤ value u 0 1 A := by
  rw [single_post p]
  have e := (three_lower (by omega) A).2
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast e) p)

theorem full_lower (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) (g : size A=9) :
    F u ≤ free u A := by
  cases A with
  | fork K =>
    let m := counts K
    obtain ⟨i,e⟩ := top_mem m
    have t : total m=9 := g
    obtain ⟨f,d,h⟩ := (root_audit m t).1
    have v := route_two p q m (fun j => middle (m j)) (fun j => last (m j))
      (fun j => free u (K j)) i (fun j => child_floor p q (K j))
    rw [e,t] at v
    rw [free]
    exact (cubic_mono p q f d h).trans v

theorem hold_two (p : 0 ≤ u) (q : u ≤ 1) (K : Section) (r s : ℕ) (h : 2 ≤ r+s) :
    quad u (total (counts K)) (tally (counts K) middle) (tally (counts K) last) ≤
      value u r s (.fork K) := by
  refine le_trans ?_ (stay _ _ _ _)
  unfold tally
  rw [← quad_sum]
  apply total_mono
  intro i
  rw [full p _ _ _ h]
  exact child_floor p q _

theorem aim_two (p : 0 ≤ u) (q : u ≤ 1) (K : Section) :
    quad u (total (counts K)) (tally (counts K) (pa 2)+3*top (counts K))
      (3*pa 2 (top (counts K))) ≤ direct u (fun i => value u 1 0 (K i)) := by
  obtain ⟨i,e⟩ := top_mem (counts K)
  have f := route_one p q (counts K) (fun j => pa 2 (counts K j))
    (fun j => value u 1 0 (K j)) i (fun j => remaining_pre p (K j))
  rw [e] at f
  exact f

theorem aim_mix (p : 0 ≤ u) (q : u ≤ 1) (K : Section) :
    quad u (total (counts K)) (tally (counts K) (pb 2)+3*top (counts K))
      (3*pb 2 (top (counts K))) ≤ value u 1 1 (.fork K) := by
  obtain ⟨i,e⟩ := top_mem (counts K)
  have f := route_one p q (counts K) (fun j => pb 2 (counts K j))
    (fun j => value u 0 1 (K j)) i (fun j => remaining_post p (K j))
  rw [e] at f
  exact f.trans (pre_le _ 0 _ _)

theorem two_floor (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) (g : size A=9) :
    D u ≤ value u 2 0 A ∧ D u ≤ value u 1 1 A ∧ D u ≤ value u 0 2 A := by
  cases A with
  | fork K =>
    have t : total (counts K)=9 := g
    rcases (root_audit _ t).2.1 with ⟨l,r⟩|⟨l,r⟩
    · have v (i j : ℕ) (k : 2 ≤ i+j) : D u ≤ value u i j (.fork K) := by
        have z := hold_two p q K i j k
        rw [t] at z
        exact (quad_mono p q l r).trans z
      exact ⟨v 2 0 (by omega),v 1 1 (by omega),v 0 2 (by omega)⟩
    have z := aim_two p q K
    rw [t] at z
    have h := (quad_mono p q l r).trans z
    have v := h.trans (switch_all u 1 0 K)
    have more : direct u (fun i => value u 1 0 (K i)) ≤
        direct u (fun i => value u 0 1 (K i)) := by
      apply direct_mono p q
      intro i
      rw [single_pre p,single_post p]
      have d := post_dominates (K i)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast d) p)
    exact ⟨h.trans (pre_le u 1 0 K),v,(h.trans more).trans (switch_all u 0 1 K)⟩

theorem mixed_lower (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) (g : size A=9) :
    mixVal u ≤ value u 1 1 A := by
  refine max_le (two_floor p q A g).2.1 ?_
  cases A with
  | fork K =>
    have t : total (counts K)=9 := g
    have z := aim_mix p q K
    rw [t] at z
    rcases (root_audit _ t).2.2.1 with ⟨l,r⟩|⟨l,r⟩
    · exact (min_le_left _ _).trans ((quad_mono p q l r).trans z)
    exact (min_le_right _ _).trans ((quad_mono p q l r).trans z)

theorem forced_collision (p : 0 ≤ u) (q : u ≤ 1) (A : Event 3) (g : size A=9)
    (best : post A ≤ 21) : X u ≤ value u 1 1 A := by
  cases A with
  | fork K =>
    have t : total (counts K)=9 := g
    have z := aim_mix p q K
    rw [t] at z
    obtain ⟨l,r⟩ := (root_audit _ t).2.2.2.2 ((post_test K).trans best)
    exact (quad_mono p q l r).trans z

end Tri
end

#print axioms Tri.remaining_pre
#print axioms Tri.remaining_post
#print axioms Tri.full_lower
#print axioms Tri.hold_two
#print axioms Tri.aim_two
#print axioms Tri.aim_mix
#print axioms Tri.two_floor
#print axioms Tri.mixed_lower
#print axioms Tri.forced_collision
