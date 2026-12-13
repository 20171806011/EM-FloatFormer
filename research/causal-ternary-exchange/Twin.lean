import TwoTrees
noncomputable section
namespace Tri

def e6alt := row 0 3 3
def other11 := branch e0 e5 e6alt
def twin := branch block8 block8 other11

theorem twin_counts : size twin=27 ∧ pre twin=42 ∧ post twin=64 := by decide +kernel

theorem other_counts : size e6alt=6 ∧ pre e6alt=9 ∧ size other11=11 ∧ pre other11=18 := by
  decide +kernel

variable {u : ℝ}

theorem other_eleven (p : 0 ≤ u) (q : u ≤ 1) :
    value u 2 0 other11 = value u 2 0 block11 := by
  have w : free u e6alt=6+3*u := by
    rw [e6alt,row,free_branch,(face_values p).1,(face_values p).2.2.2,
      advance,max_self,max_eq_right (by norm_num),trial]
    ring
  have v : value u 1 0 e6alt=6+3*u := by
    rw [single_pre p,other_counts.1,other_counts.2.1,trial]
    norm_num
    ring
  obtain ⟨a,_,_,b⟩ := free_rows p q
  obtain ⟨c,_,_,d⟩ := pre_rows p
  rw [other11,eval20 p,a,b,w,c,d,v,advance,block_eleven p q,
    max_eq_right (by linarith : 5+4*u ≤ 6+3*u),max_eq_right (by linarith : 0 ≤ 6+3*u)]
  unfold trial
  rw [max_eq_right (by nlinarith)]
  ring

theorem twin_double (p : 0 ≤ u) (q : u ≤ 1) : value u 2 0 twin = value u 2 0 leftTree := by
  rw [twin,leftTree,second_split,second_split,other_eleven p q,
    single_pre p other11,single_pre p block11,other_counts.2.2.1,other_counts.2.2.2,
    block_counts.2.2.2.2.1,block_counts.2.2.2.2.2]

theorem twins_minimal (p : 0 ≤ u) (q : u ≤ 1) :
    Hardest u 1 0 27 twin ∧ Hardest u 2 0 27 twin := by
  constructor
  · refine ⟨twin_counts.1,?_⟩
    intro B e
    have t := (four_separate p).1.2 B e
    rw [single_pre p leftTree,left_counts.1,left_counts.2.1] at t
    rw [single_pre p twin,twin_counts.1,twin_counts.2.1]
    exact t
  refine ⟨twin_counts.1,?_⟩
  intro B e
  rw [twin_double p q]
  exact (double_best p q).2 B e

theorem twin_gap (p : 0 ≤ u) :
    prob u 0 1 twin - prob u 0 1 leftTree = u/81 := by
  rw [(first_price p twin).2,(first_price p leftTree).2,twin_counts.1,
    left_counts.1,twin_counts.2.2,left_counts.2.2]
  norm_num
  ring

theorem double_conflict (p : 0 < u) (q : u ≤ 1) :
    ¬∃ A : Event 4, Hardest u 2 0 27 A ∧ Hardest u 0 1 27 A := by
  rintro ⟨A,⟨g,t⟩,⟨_,m⟩⟩
  specialize m rightTree right_counts.1
  rw [single_post p.le,single_post p.le,g,right_counts.1,right_counts.2.2] at m
  unfold trial at m
  have v : post A ≤ 60 := by
    have z := le_of_mul_le_mul_left (le_of_add_le_add_left m) p
    exact_mod_cast z
  have a := (double_floor p.le q A g).2 v
  specialize t leftTree left_counts.1
  rw [left_double p.le q] at t
  linarith

theorem task_switch (p : 0 < u) (q : u ≤ 1) :
    prob u 2 0 twin < prob u 0 1 twin ∧ prob u 0 1 rightTree < prob u 2 0 rightTree := by
  rw [(first_price p.le twin).2,(first_price p.le rightTree).2,twin_counts.1,
    right_counts.1,twin_counts.2.2,right_counts.2.2,prob,prob,
    twin_double p.le q,left_double p.le q]
  have z := (double_floor p.le q rightTree right_counts.1).2 right_counts.2.2.le
  norm_num
  constructor <;> nlinarith

theorem marginal_cross (p : 0 ≤ u) (q : u ≤ 1) :
    prob u 2 0 leftTree - prob u 0 1 rightTree = u*(2*u-1)/27 := by
  rw [(first_price p rightTree).2,right_counts.1,right_counts.2.2,prob,left_double p q]
  norm_num
  ring

end Tri
end

#print axioms Tri.twin_counts
#print axioms Tri.other_counts
#print axioms Tri.other_eleven
#print axioms Tri.twin_double
#print axioms Tri.twins_minimal
#print axioms Tri.twin_gap
#print axioms Tri.double_conflict
#print axioms Tri.task_switch
#print axioms Tri.marginal_cross
