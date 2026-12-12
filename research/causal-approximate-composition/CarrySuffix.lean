import CarrySeparate

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J M : Type} [Fintype I] [Fintype J] [Fintype M]

theorem suffix_only {P : Pair I} {Q : Pair J} (p : Shared P) (q : Shared Q) :
    InContexts P Q ↔
      ∀ (K : Type) [Fintype K] (t : Plan K), Ready t →
        step P (limit t) 1 1 ≤ step Q (limit t) 1 1 := by
  rw [contextual_iff p q]
  constructor
  · exact fun h _ _ t _ => step_mono p q h (plan_shape t) zero_le_one _
  · intro h
    apply (binary_prefix_complete p q).mp
    intro C a
    rw [fixed_swap,fixed_swap C Q]
    simpa only [step,limit,endRisk,one_mul,fixed,tail] using
      h Bool (.take C .stop) ⟨a,trivial⟩

theorem twice (P : Pair I) :
    fixed P standard = (2*profile P (1/2) + profile P 2)/3 := by
  rw [fixed_swap,fixed,Fintype.sum_bool]
  have a : standard.left.p true = 2/3 := rfl
  have b : standard.left.p false = 1/3 := by norm_num [standard,toss]
  have d : standard.right.p true = (2/3)*(1/2) := by norm_num [standard,toss]
  have e : standard.right.p false = (1/3)*2 := by norm_num [standard,toss]
  rw [a,b,d,e,tail_scaled P (by norm_num),tail_scaled P (by norm_num)]
  ring

theorem profile_base (P : Pair I) (t : ℝ) : 1-t ≤ profile P t := by
  simpa only [profile,val_const,one_mul,mul_one] using
    reward_le P 1 t (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)

theorem one_suffix (P : Pair I) (a : Shared P) :
    fixed P standard ≤ 1/3 ↔ InContexts P standard := by
  rw [contextual_iff a standard_ok,twice]
  obtain ⟨u,v,w,_⟩ := standard_values
  constructor
  · intro h
    apply (finite_profile a standard_ok).mpr
    intro z e
    rcases standard_grid e with rfl|rfl|rfl
    · rw [u,profile_zero]
    · rw [v]
      linarith [profile_nonneg P 2]
    · rw [w]
      linarith [profile_base P (1/2)]
  · intro h
    linarith [(h (1/2) (by norm_num)).trans_eq v,(h 2 (by norm_num)).trans_eq w]

theorem post_separation {k : ℕ} [NeZero (spanN k)] (h : 2 ≤ k) (M : Type) [Fintype M] :
    let q := uniform (spanN k)
    (Feasible q fare 0 (fun r => tv (⟨r,q⟩ : Pair _) ≤ 1/3) M ↔ 3 ≤ Fintype.card M) ∧
    (Feasible q fare 0 (fun r => fixed (⟨r,q⟩ : Pair _) standard ≤ 1/3) M ↔
      2*k ≤ Fintype.card M) := by
  intro q
  obtain ⟨e,u,_⟩ := memory_separation h M
  rw [e] at u
  have m (r : Law (Fin (spanN k))) :
      fixed (⟨r,q⟩ : Pair _) standard ≤ 1/3 ↔ Weaker (⟨r,q⟩ : Pair _) standard :=
    (one_suffix _ (fun _ _ => uniform_full _)).trans
      (contextual_iff (fun _ _ => uniform_full _) standard_ok)
  refine ⟨u,?_⟩
  simp only [Feasible,m]
  exact count_profile

end Carry

#print axioms Carry.suffix_only
#print axioms Carry.twice
#print axioms Carry.profile_base
#print axioms Carry.one_suffix
#print axioms Carry.post_separation
