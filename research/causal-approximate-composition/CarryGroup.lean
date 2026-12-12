import CarryGrid

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]

def withinName (q : Law I) (f : I → M) : Channel M I := fun m =>
  if h : 0 < (push q f).p m then {
    p x := q.p x * (pureLaw (f x)).p m / (push q f).p m
    nn x := div_nonneg (mul_nonneg (q.nn _) ((pureLaw _).nn _)) h.le
    total := by
      simp only [div_eq_mul_inv,← sum_mul]
      exact mul_inv_cancel₀ h.ne' }
  else q

theorem within_joint (q : Law I) (f : I → M) (m : M) (x : I) :
    (push q f).p m * (withinName q f m).p x = q.p x * (pureLaw (f x)).p m := by
  unfold withinName
  split
  · rename_i h
    exact mul_div_cancel₀ _ h.ne'
  · rename_i h
    rw [le_antisymm (le_of_not_gt h) ((push q f).nn _),zero_mul]
    by_cases e : f x = m
    · have z : q.p x = 0 := le_antisymm (le_of_not_gt fun b =>
        h ((push_pos _ _ _).mpr ⟨x,b,e⟩)) (q.nn _)
      rw [z,zero_mul]
    · simp [pureLaw,e]

theorem within_original (q : Law I) (f : I → M) :
    mix (push q f) (withinName q f) = q := by
  apply law_ext
  intro x
  change ∑ m, (push q f).p m * (withinName q f m).p x = _
  simp only [within_joint,← mul_sum,Law.total,mul_one]

def regroup (q : Law I) (f : I → M) (K : Channel I J) : Channel M J :=
  follow (withinName q f) K

theorem regroup_law (q : Law I) (f : I → M) (K : Channel I J) :
    mix (push q f) (regroup q f K) = mix q K := by
  rw [regroup,← mix_assoc,within_original]

theorem regroup_support {q : Law I} {f : I → M} {K : Channel I J} {m : M} {j : J}
    (a : 0 < (push q f).p m) (b : 0 < (regroup q f K m).p j) :
    ∃ x, f x = m ∧ 0 < q.p x ∧ 0 < (K x).p j := by
  obtain ⟨x,p,k⟩ := (mix_pos _ _ _).mp b
  have h := mul_pos a p
  rw [within_joint] at h
  have u : 0 < q.p x := pos_of_mul_pos_left h ((pureLaw _).nn m)
  have v : 0 < (pureLaw (f x)).p m := pos_of_mul_pos_right h (q.nn x)
  exact ⟨x,(pure_pos _ _).mp v,u,k⟩

end Carry

#print axioms Carry.within_joint
#print axioms Carry.within_original
#print axioms Carry.regroup_law
#print axioms Carry.regroup_support
