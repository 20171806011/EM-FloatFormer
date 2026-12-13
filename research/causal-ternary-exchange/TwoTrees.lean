import TwoLayers
noncomputable section
namespace Tri

variable {u : ℝ}

theorem second_split (A B C : Event 3) (u : ℝ) : value u 2 0 (branch A B C)=
    max (value u 2 0 A + value u 2 0 B + value u 2 0 C)
    (advance u (value u 1 0 A) (value u 1 0 B) (value u 1 0 C)) := by
  change value u 2 0 (.fork _) = _
  rw [value,act,ite_eq_left (by omega : 0<(2:ℕ)),seen_zero]
  rfl

theorem block_counts : size e6=6 ∧ pre e6=9 ∧ size block8=8 ∧ pre block8=12 ∧
    size block11=11 ∧ pre block11=18 := by decide +kernel

theorem block_single (p : 0 ≤ u) : value u 1 0 e6=6+3*u ∧
    value u 1 0 block8=8+4*u ∧ value u 1 0 block11=11+7*u := by
  obtain ⟨a,b,c,d,e,f⟩ := block_counts
  simp only [single_pre p,a,b,c,d,e,f,trial]
  norm_num
  repeat' first | constructor | ring

theorem block_eight (p : 0 ≤ u) (q : u ≤ 1) :
    value u 2 0 block8=8+8*u+2*u^2 := by
  obtain ⟨a,_,b,_⟩ := free_rows p q
  obtain ⟨c,_,d,_⟩ := pre_rows p
  rw [block8,eval20 p,a,b,c,d,advance,max_self,max_eq_right (by linarith : 0 ≤ 4+2*u)]
  unfold trial
  rw [max_eq_left (by linarith)]
  ring

theorem block_eleven (p : 0 ≤ u) (q : u ≤ 1) :
    value u 2 0 block11=11+14*u+2*u^2 := by
  have w : free u e6=6+3*u := by
    rw [e6,row,free_branch,(face_values p).2.2.1,advance,max_self,max_self,trial]
    ring
  obtain ⟨_,a,b,_⟩ := free_rows p q
  obtain ⟨_,c,d,_⟩ := pre_rows p
  rw [block11,eval20 p,a,b,w,c,d,(block_single p).1,advance,
    max_eq_right (by linarith : 4+2*u ≤ 6+3*u),max_eq_right (by linarith : 1+2*u ≤ 6+3*u)]
  unfold trial
  rw [max_eq_right (by nlinarith)]
  ring

theorem left_double (p : 0 ≤ u) (q : u ≤ 1) :
    value u 2 0 leftTree=27+30*u+6*u^2 := by
  rw [leftTree,second_split,block_eight p q,block_eleven p q,(block_single p).2.1,
    (block_single p).2.2,advance,max_eq_right (by linarith : 8+4*u ≤ 11+7*u),
    max_eq_right (by linarith : 8+4*u ≤ 11+7*u),trial,max_eq_left (by linarith)]
  ring

theorem double_floor (p : 0 ≤ u) (q : u ≤ 1) (A : Event 4) (e : size A=27) :
    27+30*u+6*u^2 ≤ value u 2 0 A ∧
      (post A ≤ 60 → 27+39*u+6*u^2 ≤ value u 2 0 A) := by
  have h := second_root p q A e
  norm_num [quad] at h
  exact ⟨by linarith [h.1],by intro t;linarith [h.2 t]⟩

theorem double_best (p : 0 ≤ u) (q : u ≤ 1) : Hardest u 2 0 27 leftTree := by
  refine ⟨left_counts.1,?_⟩
  intro A e
  rw [left_double p q]
  exact (double_floor p q A e).1

end Tri
end

#print axioms Tri.second_split
#print axioms Tri.block_counts
#print axioms Tri.block_single
#print axioms Tri.block_eight
#print axioms Tri.block_eleven
#print axioms Tri.left_double
#print axioms Tri.double_floor
#print axioms Tri.double_best
