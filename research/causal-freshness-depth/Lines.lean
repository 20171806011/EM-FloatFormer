import States
noncomputable section
namespace Revision

variable {n r : ℕ}

def stage (_g : 0 < r ∧ r < n) (k : ℕ) : Ix n × Ix n :=
  if h : k < depth n r then (schedule n r ⟨k,h⟩).val else (⟨1,by omega⟩,0)

def shift (j : Ix n) : ℝ := if j=0 then 0 else 1/8

def physical (g : 0 < r ∧ r < n) (k : ℕ) (t : ℝ) :=
  base n + t • axis (stage g k).1 + shift (stage g k).2 • axis (stage g k).2

def line (g : 0 < r ∧ r < n) (k : ℕ) (t : ℝ) :=
  atom (0 : Ix n) + t • atom (stage g k).1 + shift (stage g k).2 • atom (stage g k).2

variable (g : 0 < r ∧ r < n)

theorem stage_first : stage g 0=(high n,0) := by
  rw [stage,dite_eq_left (depth_positive g.2)]
  exact first_slot g.2

theorem stage_last : stage g (depth n r)=(⟨1,by omega⟩,0) := by simp [stage]

theorem stage_legal (k : ℕ) : (stage g k).2 < (stage g k).1 ∧ (stage g k).1 ≠ 0 := by
  have b : (stage g k).2 < (stage g k).1 := by
    unfold stage; split
    next h => exact (schedule n r ⟨k,h⟩).property.2
    exact (show 0 < 1 by decide)
  exact ⟨b,ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) b)⟩

theorem unasked {k : ℕ} (p : k < depth n r) : r < (stage g k).1.val := by
  rw [stage,dite_eq_left p]
  exact (schedule n r ⟨k,p⟩).property.1

theorem ordered {j k : ℕ} (l : j < k) (p : k < depth n r) :
    (stage g k).1 < (stage g j).1 ∨
      ((stage g k).1=(stage g j).1 ∧ (stage g j).2 < (stage g k).2) := by
  have h := before (show (⟨j,l.trans p⟩ : Fin (depth n r)) < ⟨k,p⟩ from l)
  rw [stage,dite_eq_left p,stage,dite_eq_left (l.trans p)]
  rcases lt_trichotomy (schedule n r ⟨k,p⟩).val.1 (schedule n r ⟨j,l.trans p⟩).val.1 with t|t|t
  · exact Or.inl t
  · apply Or.inr
    refine ⟨t,?_⟩
    unfold key at h
    rw [t] at h
    exact Nat.lt_of_add_lt_add_left h
  exact False.elim (h.not_ge (key_order t).le)

theorem line_moments (k : ℕ) (t : ℝ) : moment (physical g k t)=line g k t := by
  have z : 0 < n := by omega
  unfold physical line
  rw [moments_add,moments_add,moments_mul,moments_base z,
      moments_axis z (stage_legal g k).2,moments_mul]
  by_cases p : (stage g k).2=0
  · simp [shift,p]
  rw [moments_axis z p]

theorem line_mass (k : ℕ) (t : ℝ) : line g k t 0=1 := by
  have a := (stage_legal g k).2
  by_cases p : (stage g k).2=0 <;> simp [line,shift,p,a,atom]

theorem line_coordinate (k : ℕ) (t : ℝ) : line g k t (stage g k).1=t := by
  have h := stage_legal g k
  simp [line,atom,h.2.symm,h.1.ne]

theorem line_other (k : ℕ) (t : ℝ) (j : Ix n)
    (a : j ≠ 0) (b : j ≠ (stage g k).1) (c : j ≠ (stage g k).2) :
    line g k t j=0 := by simp [line,atom,a.symm,b.symm,c.symm]

theorem line_anchor (k : ℕ) (t : ℝ) (e : (stage g k).2 ≠ 0) :
    line g k t (stage g k).2=1/8 := by
  have h := stage_legal g k
  simp [line,atom,h.1.ne',Ne.symm e,shift,e]

theorem physical_belief (k : ℕ) {t : ℝ} (p : 0 ≤ t) (q : t ≤ 1/8) :
    Belief (physical g k t) := by
  have y : 0 < n := by omega
  have h (j : Ix n) : 0 ≤ shift j ∧ shift j ≤ 1/8 := by
    unfold shift; split <;> norm_num
  refine ⟨?_,?_⟩
  · intro i
    obtain ⟨a,b⟩ := h (stage g k).2
    have u := mul_nonneg p (atom_nonneg (stage g k).1 i)
    have v := mul_nonneg a (atom_nonneg (stage g k).2 i)
    have m : 0 < atom (high n) i/2 + (1/2-t-shift (stage g k).2)*common n i := by
      by_cases w : i=high n
      · rw [w,common_high]; norm_num [atom]
      exact add_pos_of_nonneg_of_pos (by have := atom_nonneg (high n) i; positivity)
        (mul_pos (by linarith) (common_positive w y))
    simp only [physical,base,axis,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [m,u,v]
  have f := line_moments g k t
  have b := congrFun f 0
  rw [line_mass,moment,ite_eq_left rfl] at b
  exact b

end Revision

#print axioms Revision.stage_first
#print axioms Revision.stage_last
#print axioms Revision.stage_legal
#print axioms Revision.unasked
#print axioms Revision.ordered
#print axioms Revision.line_moments
#print axioms Revision.line_mass
#print axioms Revision.line_coordinate
#print axioms Revision.line_other
#print axioms Revision.line_anchor
#print axioms Revision.physical_belief
