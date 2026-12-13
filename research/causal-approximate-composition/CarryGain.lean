import CarryProduct

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d : ℝ}

/-- Deficiency of a prescribed two-letter list of local profiles. -/
def fixed (A : Pair I) (B : Pair J) :=
  ∑ i, tail B (A.left.p i) (A.right.p i)

def chooseAfter (B : Pair I) (A : Pair J) (C : Pair K) :=
  ∑ i, max (tail A (B.left.p i) (B.right.p i)) (tail C (B.left.p i) (B.right.p i))

def changeAfter (B : Pair I) (A : Pair J) (C : Pair K) :=
  ∑ i, pp (tail A (B.left.p i) (B.right.p i) - tail C (B.left.p i) (B.right.p i))

/-- Two slots, cheap B uses one ticket, expensive A uses two. Three tickets in total. -/
def fixedBest (B : Pair I) (A : Pair J) := max (fixed B B) (fixed B A)
def adaptiveBest (B : Pair I) (A : Pair J) := chooseAfter B A B
def gain (B : Pair I) (A : Pair J) := adaptiveBest B A - fixedBest B A

theorem fixed_swap (A : Pair I) (B : Pair J) : fixed A B = fixed B A := by
  unfold fixed tail
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm,mul_comm (A.right.p _)]

theorem choose_swap (B : Pair I) (A : Pair J) (C : Pair K) :
    chooseAfter B A C = chooseAfter B C A := by
  simp only [chooseAfter,max_comm]

theorem choose_delta (B : Pair I) (A : Pair J) (C : Pair K) :
    chooseAfter B A C - fixed B C = changeAfter B A C := by
  rw [chooseAfter,fixed,changeAfter,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (tail A (B.left.p i) (B.right.p i)) (tail C (B.left.p i) (B.right.p i))
    with h|h
  · rw [max_eq_right h,sub_self,pp_zero _ (sub_nonpos.mpr h)]
  · rw [max_eq_left h,pp_id _ (sub_nonneg.mpr h)]

theorem gain_eq (B : Pair I) (A : Pair J) :
    gain B A = min (changeAfter B A B) (changeAfter B B A) := by
  unfold gain adaptiveBest fixedBest
  rw [← choose_delta,← choose_delta B B A,choose_swap B B A]
  rcases le_total (fixed B B) (fixed B A) with h|h
  · rw [max_eq_right h,min_eq_right (by linarith)]
  · rw [max_eq_left h,min_eq_left (by linarith)]

theorem gain_nonneg (B : Pair I) (A : Pair J) : 0 ≤ gain B A := by
  rw [gain_eq]
  exact le_min (sum_nonneg fun _ _ => pp_nonneg _) (sum_nonneg fun _ _ => pp_nonneg _)

theorem delta_control (B : Pair I) (A : Pair J) (C : Pair K)
    (b : Scale d) (e : tv B = d) (f : tv A = d) (g : tv C = d) :
    changeAfter B A C ≤ d*(1-d)*
      (change (positive B b e) (negative C b g) (negative A b f) +
       change (negative B b e) (positive C b g) (positive A b f)) := by
  let U := positive B b e
  let V := negative B b e
  let X := negative C b g
  let Y := positive C b g
  let W := negative A b f
  let Z := positive A b f
  have n := mul_nonneg b.pos.le (sub_nonneg.mpr b.hi.le)
  change changeAfter B A C ≤ d*(1-d)*(change U X W + change V Y Z)
  unfold changeAfter change value
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have eq : tail A (B.left.p i) (B.right.p i) - tail C (B.left.p i) (B.right.p i) =
      d*(1-d)*(U.w.p i*(curve X (U.x i)-curve W (U.x i)) +
        V.w.p i*(curve Y (V.x i)-curve Z (V.x i))) := by
    rw [row_cost B A b e f,row_cost B C b e g]
    unfold crossRow U V X Y Z W
    ring
  rw [eq,pp_mul n]
  apply mul_le_mul_of_nonneg_left _ n
  apply (pp_add _ _).trans
  rw [pp_mul (U.w.nn i),pp_mul (V.w.nn i)]

theorem gain_middle (B : Pair I) (A : Pair J) (b : Scale d) (e : tv B = d) (f : tv A = d) :
    gain B A ≤ d*(1-d)/3 := by
  have am := pair_mean A b f
  have w : mean (negative A b f) ≤ 1 := by linarith [mean_low (positive A b f)]
  have z : mean (positive A b f) ≤ 1 := by linarith [mean_low (negative A b f)]
  have u := one_third _ _ _ _ (pair_mean B b e) w z
  have n := mul_nonneg b.pos.le (sub_nonneg.mpr b.hi.le)
  rw [gain_eq]
  apply (min_le_min (delta_control B A B b e f e) (delta_control B B A b e e f)).trans
  rw [← min_scale n]
  exact (mul_le_mul_of_nonneg_left u n).trans_eq (by ring)

theorem rough_gain (B : Pair I) (A : Pair J) (e : tv B = d) (f : tv A = d) :
    gain B A ≤ d*(1-d) := by
  rw [gain_eq]
  apply (min_le_left _ _).trans
  have n : 0 ≤ d := e ▸ tv_nonneg B
  calc
    _ ≤ ∑ i, common B i * d := by
      apply sum_le_sum
      intro i _
      have k := tail_max A (B.left.nn i) (B.right.nn i)
      rw [f] at k
      unfold common
      exact max_le (by linarith [tail_floor B (B.left.p i) (B.right.p i)])
        (mul_nonneg (common_nonneg _ _) n)
    _ = _ := by rw [← sum_mul,common_total,e,mul_comm]

/-- Sharp profile-independent gain of an adaptive order over a fixed order.
No assumption on the sizes of either output alphabet or common support. -/
theorem adaptive_third (B : Pair I) (A : Pair J) (e : tv B = d) (f : tv A = d) :
    gain B A ≤ d*(1-d)/3 := by
  have c := rough_gain B A e f
  have h := tv_nonneg B
  have g := tv_le B
  rw [e] at h g
  rcases h.eq_or_lt with z|z
  · rw [← z] at c ⊢
    simpa using c
  rcases g.eq_or_lt with y|y
  · rw [y] at c ⊢
    simpa using c
  exact gain_middle B A ⟨z,y⟩ e f

theorem one_twelfth (B : Pair I) (A : Pair J) (h : tv B = tv A) :
    gain B A ≤ 1/12 := by
  linarith [adaptive_third B A h rfl, sq_nonneg (tv A - 1/2)]

end Carry

#print axioms Carry.fixed_swap
#print axioms Carry.choose_swap
#print axioms Carry.choose_delta
#print axioms Carry.gain_eq
#print axioms Carry.gain_nonneg
#print axioms Carry.delta_control
#print axioms Carry.gain_middle
#print axioms Carry.rough_gain
#print axioms Carry.adaptive_third
#print axioms Carry.one_twelfth
