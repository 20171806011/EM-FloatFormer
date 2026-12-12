import Examples
noncomputable section
namespace Tri

variable {u : ℝ}

theorem cobalt_free (p : 0 ≤ u) (q : u ≤ 1) : free u cobalt=F u := by
  obtain ⟨_,l,r,_⟩ := free_rows p q
  rw [cobalt,free_branch,l,r,advance,max_self,max_eq_right (by nlinarith),
    (main_polys u).2.2.2.2]
  unfold trial
  ring

theorem cobalt_pre2 (p : 0 ≤ u) (q : u ≤ 1) : value u 2 0 cobalt=D u := by
  obtain ⟨_,l,r,_⟩ := free_rows p q
  obtain ⟨_,i,j,_⟩ := pre_rows p
  rw [cobalt,eval20 p,l,r,i,j,advance,max_self,max_eq_right (by linarith : 1+2*u ≤ 4+2*u),
    (main_polys u).1]
  unfold trial
  rw [max_eq_left (by nlinarith)]
  ring

theorem trial_id (u x : ℝ) : trial u x x=x := by unfold trial;ring

theorem shift_max (x y z : ℝ) : max x y + z = max (x+z) (y+z) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (by linarith)]
  rw [max_eq_left h,max_eq_left (by linarith)]

theorem cobalt_inspect (p : 0 ≤ u) (q : u ≤ 1) (x y : ℝ)
    (l : x ≤ y) (g : y ≤ 4+4*u+u^2) :
    inspect u (free u e1) (free u e4) (free u e4) x y y =
      max (D u) (trial u x y + 2*(4+4*u+u^2)) := by
  obtain ⟨_,a,b,_⟩ := free_rows p q
  rw [a,b,inspect,max_self,max_eq_right l,trial_id,max_eq_left g,shift_max,shift_max,(main_polys u).1]
  congr 1 <;> ring

theorem cobalt_post2 (p : 0 ≤ u) (q : u ≤ 1) : value u 0 2 cobalt=max (D u) (Z u) := by
  obtain ⟨_,i,j,_⟩ := post_rows p
  rw [cobalt,eval02 p,i,j,cobalt_inspect p q _ _ (by linarith) (by nlinarith),
    (main_polys u).2.2.2.1]
  unfold trial
  congr 1
  ring

theorem cobalt_mix (p : 0 ≤ u) (q : u ≤ 1) : value u 1 1 cobalt=max (D u) (X u) := by
  obtain ⟨_,a,b,_⟩ := pre_rows p
  obtain ⟨_,i,j,_⟩ := post_rows p
  rw [cobalt,eval11 p,a,b,i,j,cobalt_inspect p q _ _ (by linarith) (by nlinarith),
    advance,max_self,max_eq_right (by linarith : 1+4*u ≤ 4+4*u),max_assoc,(main_polys u).2.1]
  unfold trial
  rw [max_eq_right (by nlinarith : (1-u)*(1+2*u)+u*(4+2*u)+2*(4+4*u+u^2) ≤
    (1-u)*((1+4*u)+(4+4*u)+(4+4*u))+u*(3*(4+4*u)))]
  congr 1
  ring

theorem amber_mix (p : 0 ≤ u) (q : u ≤ 1) : value u 1 1 amber=Y u := by
  obtain ⟨z,_,r,s⟩ := free_rows p q
  obtain ⟨c,_,a,b⟩ := pre_rows p
  obtain ⟨t,_,i,j⟩ := post_rows p
  rw [amber,eval11 p,z,r,s,c,a,b,t,i,j,inspect,advance,
    max_eq_right (by linarith : 4+2*u ≤ 5+4*u),
    max_eq_right (by linarith : 4+4*u ≤ 5+4*u),
    max_eq_right (by linarith : 0 ≤ 5+4*u),trial_id,
    max_eq_right (by unfold trial;nlinarith : 0 ≤ trial u 0 (5+4*u)),
    max_eq_left (by unfold trial;nlinarith : trial u (4+2*u) (5+4*u) ≤ 4+4*u+u^2),
    max_eq_left (by nlinarith : 5+4*u ≤ 5+5*u-u^2),(main_polys u).2.2.1]
  apply le_antisymm
  · unfold trial; exact max_le (by linarith) (by linarith)
  unfold trial
  apply le_max_of_le_left
  linarith

end Tri
end

#print axioms Tri.cobalt_free
#print axioms Tri.cobalt_pre2
#print axioms Tri.trial_id
#print axioms Tri.shift_max
#print axioms Tri.cobalt_inspect
#print axioms Tri.cobalt_post2
#print axioms Tri.cobalt_mix
#print axioms Tri.amber_mix
