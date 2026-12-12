import CarrySuffix
import CarryPrescribed

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I]

def red : Pair Bool where
  left := toss (4/5) (by norm_num) (by norm_num)
  right := toss (2/5) (by norm_num) (by norm_num)

def blue : Pair Bool where
  left := toss (3/5) (by norm_num) (by norm_num)
  right := toss (1/5) (by norm_num) (by norm_num)

def beforeMark (A : Pair I) := max (fixed A red) (fixed A blue)
def afterMark (A : Pair I) := chooseAfter A red blue
def narrow (x y : ℝ) := y ≤ 2*x ∧ x ≤ 2*y

theorem colors :
    Shared red ∧ Shared blue ∧ tv red = 2/5 ∧ tv blue = 2/5 := by
  have h : Shared red := by intro i _; cases i <;> norm_num [red,toss]
  have k : Shared blue := by intro i _; cases i <;> norm_num [blue,toss]
  exact ⟨h,k,by norm_num [red,toss,tv,tail,Fintype.sum_bool,pp,max_def],
    by norm_num [blue,toss,tv,tail,Fintype.sum_bool,pp,max_def]⟩

theorem red_form (x y : ℝ) :
    tail red x y = pp (x*(4/5)-y*(2/5)) + pp (x*(1/5)-y*(3/5)) := by
  norm_num [tail,red,toss,Fintype.sum_bool]
theorem blue_form (x y : ℝ) :
    tail blue x y = pp (x*(3/5)-y*(1/5)) + pp (x*(2/5)-y*(4/5)) := by
  norm_num [tail,blue,toss,Fintype.sum_bool]
theorem standard_form (x y : ℝ) :
    tail standard x y = pp (x*(2/3)-y*(1/3)) + pp (x*(1/3)-y*(2/3)) := by
  norm_num [tail,standard,toss,Fintype.sum_bool]

theorem hinge_tight (x y : ℝ) : x ≤ pp x + pp y ∧
    (pp x + pp y = x ↔ 0 ≤ x ∧ y ≤ 0) := by
  have w := pp_nonneg x
  have r := pp_nonneg y
  have t := pp_large x
  have v := pp_large y
  refine ⟨by linarith,fun e => ⟨by linarith,by linarith⟩,fun ⟨l,d⟩ => ?_⟩
  rw [pp_id _ l,pp_zero _ d,add_zero]

theorem fixed_exact (A : Pair I) (B : Pair Bool) (a b : ℝ)
    (f : ℝ → ℝ → ℝ)
    (h : ∀ x y, tail B x y = pp (x*a-y*b) + pp (f x y)) :
    fixed A B ≤ a-b ↔ ∀ i, 0 ≤ A.left.p i*a-A.right.p i*b ∧
      f (A.left.p i) (A.right.p i) ≤ 0 := by
  let u (i : I) := A.left.p i*a-A.right.p i*b
  let v (i : I) := f (A.left.p i) (A.right.p i)
  have s : ∑ i, u i = a-b := by
    simp [u,sum_sub_distrib,← sum_mul,Law.total]
  have k : ∀ i ∈ (univ : Finset I), u i ≤ pp (u i)+pp (v i) :=
    fun i _ => (hinge_tight _ _).1
  rw [fixed,← s]
  simp only [h]
  constructor
  · intro y i
    have e := (sum_eq_sum_iff_of_le k).mp (le_antisymm (sum_le_sum k) y) i (mem_univ _)
    exact (hinge_tight _ _).2.mp e.symm
  · intro y
    exact (sum_congr rfl (fun i _ => (hinge_tight _ _).2.mpr (y i))).le

theorem before_iff (A : Pair I) :
    beforeMark A ≤ 2/5 ↔ ∀ i, narrow (A.left.p i) (A.right.p i) := by
  rw [beforeMark,max_le_iff]
  have r := fixed_exact A red (4/5) (2/5) (fun x y => x*(1/5)-y*(3/5)) red_form
  have t := fixed_exact A blue (3/5) (1/5) (fun x y => x*(2/5)-y*(4/5)) blue_form
  norm_num at r t
  rw [r,t]
  constructor
  · rintro ⟨h,k⟩ i
    exact ⟨by linarith [(h i).1],by linarith [(k i).2]⟩
  · intro k
    constructor <;> intro i <;> constructor <;>
      linarith [(k i).1,(k i).2,A.left.nn i,A.right.nn i]

theorem pre_standard (A : Pair I) :
    beforeMark A ≤ 2/5 ↔ fixed A standard ≤ 1/3 := by
  have t := fixed_exact A standard (2/3) (1/3) (fun x y => x*(1/3)-y*(2/3)) standard_form
  norm_num at t
  rw [before_iff,t]
  apply forall_congr'
  intro i
  unfold narrow
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem switched (x y : ℝ) (u : 0 ≤ x) (v : 0 ≤ y) :
    5 * max (tail red x y) (tail blue x y) =
      (3*x-y)+pp (x-y)+pp (y-3*x)+pp (x-3*y) := by
  rw [red_form,blue_form]
  rcases le_total x y with k|k
  · rw [pp_zero (x-y) (by linarith),pp_zero (x-3*y) (by linarith),
        pp_zero (x*(1/5)-y*(3/5)) (by linarith),
        pp_zero (x*(2/5)-y*(4/5)) (by linarith),add_zero,add_zero,
        max_eq_right (pp_mono (by linarith))]
    rcases le_total (3*x) y with a|a
    · rw [pp_zero _ (by linarith),pp_id _ (by linarith)]; ring
    · rw [pp_id _ (by linarith),pp_zero _ (by linarith)]; ring
  · rw [pp_id (x-y) (by linarith),pp_zero (y-3*x) (by linarith),
        pp_id (x*(4/5)-y*(2/5)) (by linarith),
        pp_id (x*(3/5)-y*(1/5)) (by linarith)]
    rcases le_total x (2*y) with a|a
    · rw [pp_zero _ (by linarith),pp_zero _ (by linarith),pp_zero _ (by linarith)]
      rw [max_eq_left (by linarith)]; ring
    rcases le_total x (3*y) with s|s
    · rw [pp_zero _ (by linarith),pp_id _ (by linarith),pp_zero _ (by linarith)]
      rw [max_eq_left (by linarith)]; ring
    · rw [pp_id _ (by linarith),pp_id _ (by linarith),pp_id _ (by linarith)]
      rw [max_eq_left (by linarith)]; ring

def spill (A : Pair I) :=
  ∑ i, (pp (A.right.p i - 3*A.left.p i) + pp (A.left.p i - 3*A.right.p i))

theorem switched_price (A : Pair I) :
    5*afterMark A = 2 + tv A + spill A := by
  unfold afterMark chooseAfter
  rw [mul_sum]
  simp only [fun i => switched _ _ (A.left.nn i) (A.right.nn i)]
  simp only [sum_add_distrib,
    sum_sub_distrib,← mul_sum,Law.total,tv,tail,one_mul,spill]
  ring

theorem switched_lower (A : Pair I) : 2/5 + tv A /5 ≤ afterMark A := by
  have a : 0 ≤ spill A := sum_nonneg fun _ _ => add_nonneg (pp_nonneg _) (pp_nonneg _)
  linarith [switched_price A]

theorem switched_narrow (A : Pair I) (a : beforeMark A ≤ 2/5) :
    afterMark A = 2/5 + tv A /5 := by
  have w := (before_iff A).mp a
  have k : spill A = 0 := by
    apply sum_eq_zero
    intro i _
    rw [pp_zero _ (by linarith [(w i).1,A.left.nn i]),
      pp_zero _ (by linarith [(w i).2,A.right.nn i]),add_zero]
  linarith [switched_price A]

theorem after_zero (A : Pair I) :
    afterMark A ≤ 2/5 ↔ tv A ≤ 0 := by
  constructor
  · intro y; linarith [switched_lower A]
  · intro y
    have k (i : I) : A.left.p i = A.right.p i := by
      have l := (tv_flip A).le.trans y
      have m (B : Pair I) (h : tv B ≤ 0) : B.left.p i ≤ B.right.p i := by
        have t := single_le_sum (f := fun j => pp (1*B.left.p j - 1*B.right.p j))
          (fun _ _ => pp_nonneg _) (mem_univ i)
        linarith [(pp_large _).trans (t.trans h)]
      exact le_antisymm (m _ y) (m _ l)
    have e : beforeMark A ≤ 2/5 := (before_iff _).mpr fun i => by
      rw [k]
      exact ⟨by linarith [A.right.nn i],by linarith [A.right.nn i]⟩
    linarith [switched_narrow A e]

def oneColor (B : Pair Bool) : Plan Bool := .take B .stop
def chooseColor : Plan Bool := .fork (oneColor red) (oneColor blue)

theorem color_ready : Ready chooseColor :=
  ⟨⟨colors.1,trivial⟩,colors.2.1,trivial⟩

theorem color_value (A : Pair I) :
    step A (limit chooseColor) 1 1 = afterMark A := by
  simp [chooseColor,oneColor,step,limit,pointmax,endRisk,afterMark,chooseAfter,tail]

theorem fixed_color (A : Pair I) (B : Pair Bool) :
    step A (limit (oneColor B)) 1 1 = fixed A B := by
  simp [oneColor,step,limit,endRisk,fixed,tail]

end Carry

#print axioms Carry.colors
#print axioms Carry.red_form
#print axioms Carry.blue_form
#print axioms Carry.standard_form
#print axioms Carry.hinge_tight
#print axioms Carry.fixed_exact
#print axioms Carry.before_iff
#print axioms Carry.pre_standard
#print axioms Carry.switched
#print axioms Carry.switched_price
#print axioms Carry.switched_lower
#print axioms Carry.switched_narrow
#print axioms Carry.after_zero
#print axioms Carry.color_ready
#print axioms Carry.color_value
#print axioms Carry.fixed_color
