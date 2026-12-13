import Cells
noncomputable section
namespace Transcript

theorem three_bound {x y m : ℝ} (p : 0 ≤ m) (a : |x|=m) (b : |y|=m) :
    four (fun h => max (adverse h x y) 0)=3*m := by
  rcases abs_choice x with u|u <;> rcases abs_choice y with v|v
  · rw [u] at a
    rw [v] at b
    rw [a,b]
    simp [four,adverse,dir,combine,max_eq_right (neg_le_self p),max_eq_left (neg_le_self p),
      max_eq_left p,max_eq_right (neg_nonpos.mpr p)]
    ring
  · have c : x=m := by linarith
    have d : y= -m := by linarith
    rw [c,d]
    simp [four,adverse,dir,combine,max_eq_right (neg_le_self p),max_eq_left (neg_le_self p),
      max_eq_left p,max_eq_right (neg_nonpos.mpr p)]
    ring
  · have c : x= -m := by linarith
    have d : y=m := by linarith
    rw [c,d]
    simp [four,adverse,dir,combine,max_eq_right (neg_le_self p),max_eq_left (neg_le_self p),
      max_eq_left p,max_eq_right (neg_nonpos.mpr p)]
    ring
  have c : x= -m := by linarith
  have d : y= -m := by linarith
  rw [c,d]
  simp [four,adverse,dir,combine,max_eq_right (neg_le_self p),max_eq_left (neg_le_self p),
    max_eq_left p,max_eq_right (neg_nonpos.mpr p)]
  ring

variable {Ω : Type} {n r : ℕ} (w : Ω → ℝ) (s : Finset Ω)
  (f : Bool → Ω → Bool) (k : Bool → Bool → Bool → Plan Ω n)

theorem take_legal (g : ℝ → ℝ → ℝ) :
    g (bias w s (f false)) (bias w s (f true)) ≤ risk w g flexible s (.act f k) := by
  rw [risk]
  cases n
  · exact le_rfl
  exact le_max_left _ _

theorem wait_legal (g : ℝ → ℝ → ℝ) (t : 0<n) :
    (mix fun a z => risk w g flexible (cut s (f false) a) (k false a z)) ≤
      risk w g flexible s (.act f k) := by
  rw [risk]
  cases n
  · omega
  exact le_max_of_le_right (le_max_left _ _)

theorem last_later (t : 0<n) :
    (mix fun a z => risk w wide (exactAt 0) (cut s (f false) a) (k false a z)) ≤
      risk w wide (exactAt 0) s (.act f k) := by
  rw [risk,earlier t]
  exact le_max_left _ _

theorem last_nonneg (P : Plan Ω n) : 0 ≤ risk w wide (exactAt 0) s P := by
  induction P generalizing s with
  | done => simp [risk]
  | @act t f k ih =>
    by_cases hv : 0<t
    · apply le_trans _ (last_later w s f k hv)
      have g (a z : Bool) := ih false a z (cut s (f false) a)
      unfold mix
      linarith only [g true true,g true false,g false true,g false false]
    have tt : t=0 := by omega
    subst t
    rw [risk,schedule,pick]
    exact le_max_of_le_left (abs_nonneg _)

theorem one_atom_last (P : Plan Ω n) (t : 0<n) (b : s.card ≤ 1) :
    mass w s ≤ risk w wide (exactAt 0) s P := by
  induction P generalizing s with
  | done => omega
  | @act m f k ih =>
    by_cases hv : 0<m
    · apply le_trans _ (last_later w s f k hv)
      have g (a z : Bool) := ih false a z (cut s (f false) a) hv
        ((Finset.card_filter_le _ _).trans b)
      unfold mix
      linarith only [g true true,g true false,g false true,g false false,split_mass w s (f false)]
    have tt : m=0 := by omega
    subst m
    rw [risk,schedule,pick]
    apply le_max_of_le_left
    have j := split_cards s (f false)
    have e : (cut s (f false) true).card=0 ∨ (cut s (f false) false).card=0 := by omega
    have y := split_mass w s (f false)
    unfold bias
    rcases e with e|e
    · rw [Finset.card_eq_zero.mp e] at y ⊢
      simp only [mass,Finset.sum_empty,zero_add,zero_sub,abs_neg] at y ⊢
      exact y.ge.trans (le_abs_self _)
    rw [Finset.card_eq_zero.mp e] at y ⊢
    simp only [mass,Finset.sum_empty,add_zero,sub_zero] at y ⊢
    exact y.ge.trans (le_abs_self _)

theorem fair_wait (nw : ∀ i, 0 ≤ w i) (P : Plan Ω n) (e : exactCell w s P r)
    (u : 0<r) (h : World) : 0 ≤ risk w (adverse h) flexible s P := by
  induction P generalizing s with
  | done => simp [risk]
  | @act t f k ih =>
    by_cases empty : s=∅
    · rw [empty,adverse_empty]
    rcases (hard_node w s f k nw e.1 false).2 with a|a
    · apply le_trans _ (take_legal w s f k _)
      have y (q : Bool) : bias w s (f q)=0 :=
        abs_eq_zero.mp ((hard_node w s f k nw e.1 q).1.symm.trans a)
      simp [adverse,y]
    have v (x z : Bool) := pure_children w s f k nw e empty a false x z
    have b : 0<t := by
      by_contra d
      have ht : t=0 := by omega
      subst t
      have m (x : Bool) : cut s (f false) x=∅ := by
        by_contra g
        have z := v x true
        have y : k false x true=.done := by cases k false x true; rfl
        rw [y] at z
        exact u.ne' (cell_last w _ z g)
      have j := split_cards s (f false)
      rw [m,m] at j
      exact empty (Finset.card_eq_zero.mp (by simpa using j.symm))
    apply le_trans _ (wait_legal w s f k _ b)
    have g (x z : Bool) := ih false x z _ (v x z)
    unfold mix
    linarith only [g true true,g true false,g false true,g false false]

theorem first_three (nw : ∀ i, 0 ≤ w i) (e : exactCell w s (.act f k) r)
    (u : 0<r) (b : extent w s f=mass w s) :
    3*mass w s ≤ four (fun h => risk w (adverse h) flexible s (.act f k)) := by
  have c (q : Bool) := (hard_node w s f k nw e.1 q).1.symm.trans b
  rw [← three_bound (mass_pos w s nw) (c false) (c true)]
  exact four_mono fun h => max_le (take_legal w s f k _) (fair_wait w s nw _ e u h)

end Transcript
end

#print axioms Transcript.three_bound
#print axioms Transcript.take_legal
#print axioms Transcript.wait_legal
#print axioms Transcript.last_later
#print axioms Transcript.last_nonneg
#print axioms Transcript.one_atom_last
#print axioms Transcript.fair_wait
#print axioms Transcript.first_three
