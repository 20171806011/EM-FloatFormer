import CarrySourceLower

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I K : Type} [Fintype I] [Fintype K]

theorem single_reserve (a b : I → ℝ) (j : I) (d : ℝ)
    (h : ∀ i, a i ≤ b i) (z : a j + d ≤ b j) :
    (∑ i, a i) + d ≤ ∑ i, b i := by
  have u (i : I) : a i + (if j = i then d else 0) ≤ b i := by
    by_cases e : j = i
    · rw [← e,ite_eq_left rfl];exact z
    rw [ite_eq_right e,add_zero]
    exact h i
  simpa only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] using
    sum_le_sum (s := univ) (fun i _ => u i)

theorem cool_step {P : Plan K} (r : Ready P) {u v : ℝ} (q : 0 < v) (w : v ≤ u) :
    ∃ g : ℝ, 0 < g ∧ ∀ {t : ℝ} (h : TinyShift t),
      step (trialPair h) (limit P) u v + g ≤
        step halfMirror (limit P) u v + (1/8+t)*v := by
  obtain ⟨n,C,s,e⟩ := plan_equivalent r
  have a (X : Type) [Fintype X] (D : Pair X) :
      step D (limit P) u v = step C (tail D) u v := by
    rw [sum_swap,step,step]
    exact sum_congr rfl fun i _ => e _ _ (mul_nonneg q.le (D.right.nn i))
  obtain ⟨j,y,z⟩ := positive_high C s
  refine ⟨v*C.right.p j/12,by positivity,?_⟩
  intro t h
  rw [a _ (trialPair h),a _ halfMirror]
  have b (i) := allowance_tail (show 0 ≤ 1/8+t by linarith [h.nn]) (trial_afford h)
    (mul_nonneg (q.le.trans w) (C.left.nn i)) (mul_nonneg q.le (C.right.nn i))
  have k := single_reserve _ _ j (v*C.right.p j/12) b (by
    have f := trial_cool h (mul_pos q y).le (mul_le_mul w z y.le (q.le.trans w))
    linarith only [f])
  simpa only [step,sum_add_distrib,← mul_sum,C.left.total,C.right.total,mul_one,
    zero_mul,add_zero] using k

def continuationValue {J : Type} [Fintype J] (C : Pair I) (f : I → Plan K) (A : Pair J) :=
  ∑ i, step A (limit (f i)) (C.left.p i) (C.right.p i)

theorem cool_context (C : Pair I) (s : Shared C) (f : I → Plan K) (r : ∀ i, Ready (f i)) :
    ∃ g : ℝ, 0 < g ∧ ∀ {t : ℝ} (h : TinyShift t),
      continuationValue C f (trialPair h) + g ≤ continuationValue C f halfMirror + (1/8+t) := by
  obtain ⟨j,y,z⟩ := positive_high C s
  obtain ⟨g,p,d⟩ := cool_step (r j) y z
  refine ⟨g,p,?_⟩
  intro t h
  have b (i) := allowance_step (show 0 ≤ 1/8+t by linarith [h.nn]) (trial_afford h)
    (r i) (C.left.nn i) (C.right.nn i)
  have k := single_reserve _ _ j g b (by simpa using d h)
  simpa only [continuationValue,sum_add_distrib,← mul_sum,C.left.total,C.right.total,
    mul_one,zero_mul,add_zero] using k

theorem cool_fixed (C : Pair I) (s : Shared C) :
    ∃ g : ℝ, 0 < g ∧ ∀ {t : ℝ} (h : TinyShift t),
      fixed (trialPair h) C + g ≤ fixed halfMirror C + (1/8+t) := by
  obtain ⟨j,y,z⟩ := positive_high C s
  refine ⟨C.right.p j/12,by positivity,?_⟩
  intro t h
  rw [fixed_swap,fixed_swap halfMirror]
  have b (i) := allowance_tail (show 0 ≤ 1/8+t by linarith [h.nn]) (trial_afford h)
    (C.left.nn i) (C.right.nn i)
  have k := single_reserve _ _ j (C.right.p j/12) b
    (by linarith only [trial_cool h y.le z])
  simpa only [fixed,sum_add_distrib,← mul_sum,C.left.total,C.right.total,
    mul_one,zero_mul,add_zero] using k

end Carry

#print axioms Carry.single_reserve
#print axioms Carry.cool_step
#print axioms Carry.cool_context
#print axioms Carry.cool_fixed
