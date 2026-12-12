import CarryQuiet

open Finset
open scoped Classical
noncomputable section
namespace Carry

def lone := quietPair (show (0:ℝ) < 1/4 by norm_num)
  (show (1:ℝ)/4 ≤ 1/2 by norm_num) true
def loneRef := mirror (show (0:ℝ) < 1/4 by norm_num)

theorem lone_cost {d : ℝ} (e : 0 ≤ d) :
    ContextBound (fun _ : Unit => lone) loneRef d ↔ 1/16 ≤ d := by
  have k := (two_modes (by norm_num : (0:ℝ) < 1/4) (by norm_num) e).2.1 true
  rw [show ((1:ℝ)/4)/4 = 1/16 by norm_num] at k
  exact k

theorem lone_line : Afford lone loneRef 0 (1/16) := by
  have p : (0:ℝ) < 1/4 := by norm_num
  have h : (1:ℝ)/4 ≤ 1/2 := by norm_num
  have t : Shared lone := hard_shared (quiet_hard p h) true
  apply (finite_allowance t (mirror_shared p) (by norm_num : (0:ℝ) ≤ 1/16)).mpr
  obtain ⟨l,r⟩ := (quiet_cuts p h).2.2
  apply (mirror_tests _ p (by norm_num) le_rfl).mpr
  exact ⟨l.le.trans (by norm_num),r.le.trans (by norm_num)⟩

theorem lone_strict {u v : ℝ} (q : 0 < v) (w : v ≤ u) :
    tail lone u v < tail loneRef u v + 0*u + (1/16)*v := by
  unfold lone loneRef
  rw [quiet_bill,tail,Fintype.sum_bool]
  norm_num [modeRead,threeWay,mirror,pp,max_def]
  split_ifs <;> linarith

variable {I K : Type} [Fintype I] [Fintype K]

theorem positive_high (C : Pair I) (s : Shared C) :
    ∃ i, 0 < C.right.p i ∧ C.right.p i ≤ C.left.p i := by
  by_contra! h
  have u (i : I) : C.left.p i ≤ C.right.p i := by
    rcases (C.left.nn i).eq_or_lt with w|w
    · rw [← w]; exact C.right.nn i
    exact (h i (s i w)).le
  obtain ⟨j,g⟩ := positive_member C.right
  have t := sum_lt_sum (s := univ) (fun i _ => u i) ⟨j,mem_univ _,h j g⟩
  exact t.ne (C.left.total.trans C.right.total.symm)

theorem lone_step {t : Plan K} (r : Ready t) {u v : ℝ} (q : 0 < v) (w : v ≤ u) :
    step lone (limit t) u v < step loneRef (limit t) u v + 0*u + (1/16)*v := by
  obtain ⟨n,C,s,e⟩ := plan_equivalent r
  have a (X : Type) [Fintype X] (D : Pair X) :
      step D (limit t) u v = step C (tail D) u v := by
    rw [sum_swap,step,step]
    exact sum_congr rfl fun i _ => e _ _ (mul_nonneg q.le (D.right.nn i))
  rw [a _ lone,a _ loneRef]
  obtain ⟨j,y,z⟩ := positive_high C s
  have k := sum_lt_sum (s := univ) (fun i _ =>
    allowance_tail (by norm_num) lone_line (mul_nonneg (q.le.trans w) (C.left.nn i)) (mul_nonneg q.le (C.right.nn i)))
    ⟨j,mem_univ _,lone_strict (mul_pos q y) (mul_le_mul w z y.le (q.le.trans w))⟩
  simpa only [step,sum_add_distrib,← mul_sum,C.left.total,C.right.total,mul_one] using k

/-- The least valid margin is not attained by any supported finite
prefix, even allowing a separate adaptive suffix at each public outcome. -/
theorem margin_unattained (C : Pair I) (s : Shared C) (t : I → Plan K)
    (r : ∀ i, Ready (t i)) :
    (∑ i, step lone (limit (t i)) (C.left.p i) (C.right.p i)) <
      (∑ i, step loneRef (limit (t i)) (C.left.p i) (C.right.p i)) + 1/16 := by
  obtain ⟨j,y,z⟩ := positive_high C s
  have h := sum_lt_sum (s := univ) (fun i _ =>
    allowance_step (by norm_num) lone_line (r i) (C.left.nn i) (C.right.nn i))
    ⟨j,mem_univ _,lone_step (r j) y z⟩
  simpa only [sum_add_distrib,← mul_sum,C.left.total,C.right.total,mul_one,add_zero] using h

end Carry

#print axioms Carry.lone_cost
#print axioms Carry.lone_line
#print axioms Carry.lone_strict
#print axioms Carry.positive_high
#print axioms Carry.lone_step
#print axioms Carry.margin_unattained
