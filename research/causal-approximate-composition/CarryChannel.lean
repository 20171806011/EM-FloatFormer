import CarryPlan

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

abbrev Channel (I J : Type) [Fintype J] := I → Law J

def pureLaw (i : I) : Law I where
  p j := if i = j then 1 else 0
  nn _ := by split <;> norm_num
  total := by simp

def mix (p : Law I) (k : Channel I J) : Law J where
  p j := ∑ i, p.p i * (k i).p j
  nn _ := sum_nonneg fun _ _ => mul_nonneg (p.nn _) ((k _).nn _)
  total := by
    rw [sum_comm]
    simp only [← mul_sum,Law.total,mul_one]

def follow (a : Channel I J) (b : Channel J K) : Channel I K := fun i => mix (a i) b
def push (p : Law I) (g : I → J) := mix p (fun i => pureLaw (g i))
def post (A : Pair I) (k : Channel I J) : Pair J := ⟨mix A.left k,mix A.right k⟩

theorem law_ext {p q : Law I} (h : ∀ i, p.p i = q.p i) : p = q := by
  cases p; cases q
  congr
  exact funext h

theorem pure_test (i : I) (f : I → ℝ) : value (pureLaw i) f = f i := by
  simp [pureLaw,value]

theorem pure_pos (i j : I) : 0 < (pureLaw i).p j ↔ i = j := by
  by_cases h : i = j <;> simp [pureLaw,h]

theorem mix_test (p : Law I) (k : Channel I J) (f : J → ℝ) :
    value (mix p k) f = value p (fun i => value (k i) f) := by
  simp only [mix,value,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem push_test (p : Law I) (g : I → J) (f : J → ℝ) :
    value (push p g) f = value p (fun i => f (g i)) := by
  simp only [push,mix_test,pure_test]

theorem mix_assoc (p : Law I) (k : Channel I J) (l : Channel J K) :
    mix (mix p k) l = mix p (follow k l) := by
  apply law_ext
  intro z
  exact mix_test p k (fun j => (l j).p z)

theorem mix_pure (p : Law I) : mix p pureLaw = p := by
  apply law_ext
  intro i
  simp [mix,pureLaw]

theorem pure_mix (i : I) (f : Channel I J) : mix (pureLaw i) f = f i := by
  apply law_ext
  intro j
  simp [mix,pureLaw]

theorem mix_pos (p : Law I) (k : Channel I J) (j : J) :
    0 < (mix p k).p j ↔ ∃ i, 0 < p.p i ∧ 0 < (k i).p j := by
  constructor
  · intro w
    by_contra! h
    change 0 < ∑ i, p.p i * (k i).p j at w
    apply w.not_ge
    apply sum_nonpos
    intro i _
    rcases (p.nn i).eq_or_lt with r|r
    · rw [← r,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (p.nn i) (h i r)
  · rintro ⟨i,a,b⟩
    exact (mul_pos a b).trans_le (single_le_sum (f := fun t => p.p t * (k t).p j)
      (fun t _ => mul_nonneg (p.nn t) ((k t).nn j)) (mem_univ i))

theorem push_pos (p : Law I) (g : I → J) (j : J) :
    0 < (push p g).p j ↔ ∃ i, 0 < p.p i ∧ g i = j := by
  simp only [push,mix_pos,pure_pos]

theorem post_shared {A : Pair I} (s : Shared A) (k : Channel I J) : Shared (post A k) := by
  intro j g
  obtain ⟨i,p,q⟩ := (mix_pos _ _ _).mp g
  exact (mix_pos _ _ _).mpr ⟨i,s i p,q⟩

theorem post_weaker (A : Pair I) (k : Channel I J) : Weaker (post A k) A := by
  intro t _
  let f := reject (post A k) 1 t
  let u := fun i => value (k i) f
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1 := fun i => ⟨val_nonneg _ fun j =>
      (reject_range (post A k) 1 t j).1, val_le _ fun j => (reject_range (post A k) 1 t j).2⟩
  rw [profile,← reward_eq]
  simp only [post,mix_test]
  exact reward_le A 1 t u hu

theorem compile_after {A : Pair I} {B : Pair K} (h : Certified A B) (k : Channel I J) :
    Certified (post A k) B :=
  ⟨post_shared h.1 k,fun t n => (post_weaker A k t n).trans (h.2 t n)⟩

end Carry

#print axioms Carry.law_ext
#print axioms Carry.pure_test
#print axioms Carry.pure_pos
#print axioms Carry.mix_test
#print axioms Carry.push_test
#print axioms Carry.mix_assoc
#print axioms Carry.mix_pure
#print axioms Carry.pure_mix
#print axioms Carry.mix_pos
#print axioms Carry.push_pos
#print axioms Carry.post_shared
#print axioms Carry.post_weaker
#print axioms Carry.compile_after
