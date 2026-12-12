import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- We distinguish a repaired row P from its reference Q. -/
structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

structure Pair (I : Type) [Fintype I] where
  left : Law I
  right : Law I

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def pp (x : ℝ) : ℝ := max x 0

def value (p : Law I) (f : I → ℝ) := ∑ i, p.p i * f i

def tail (A : Pair I) (u v : ℝ) := ∑ i, pp (u * A.left.p i - v * A.right.p i)

def tv (A : Pair I) := tail A 1 1

def Shared (A : Pair I) : Prop := ∀ i, 0 < A.left.p i → 0 < A.right.p i

theorem pp_nonneg (x : ℝ) : 0 ≤ pp x := le_max_right _ _

theorem pp_large (x : ℝ) : x ≤ pp x := le_max_left _ _

theorem pp_zero (x : ℝ) (hx : x ≤ 0) : pp x = 0 := max_eq_right hx

theorem pp_id (x : ℝ) (hx : 0 ≤ x) : pp x = x := max_eq_left hx

theorem pp_minus (x y : ℝ) : pp (x-y) = x-min x y := by
  rcases le_total x y with h | h
  · rw [pp_zero _ (sub_nonpos.mpr h), min_eq_left h, sub_self]
  · rw [pp_id _ (sub_nonneg.mpr h), min_eq_right h]

theorem pp_mul {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : pp (a*x) = a*pp x := by
  rcases le_total x 0 with h | h
  · rw [pp_zero _ (mul_nonpos_of_nonneg_of_nonpos ha h),pp_zero _ h,mul_zero]
  · rw [pp_id _ (mul_nonneg ha h),pp_id _ h]

theorem pp_add (a b : ℝ) : pp (a+b) ≤ pp a+pp b :=
  max_le (add_le_add (pp_large _) (pp_large _)) (add_nonneg (pp_nonneg _) (pp_nonneg _))

theorem pp_mono {a b : ℝ} (h : a ≤ b) : pp a ≤ pp b := max_le_max h le_rfl

theorem pp_sum (x : I → ℝ) : pp (∑ i, x i) ≤ ∑ i, pp (x i) :=
  max_le (sum_le_sum fun _ _ => pp_large _) (sum_nonneg fun _ _ => pp_nonneg _)

theorem val_const (p : Law I) (r : ℝ) : value p (fun _ => r) = r := by
  rw [value,← sum_mul,p.total,one_mul]

theorem val_mono (p : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : value p f ≤ value p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem val_nonneg (p : Law I) {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ value p f :=
  sum_nonneg fun i _ => mul_nonneg (p.nn i) (h i)

theorem val_le (p : Law I) {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : value p f ≤ a :=
  (val_mono p (g := fun _ => a) h).trans_eq (val_const p a)

theorem val_add (p : Law I) (f g : I → ℝ) :
    value p (fun i => f i + g i) = value p f + value p g := by
  simp only [value,mul_add,sum_add_distrib]

theorem val_sub (p : Law I) (f g : I → ℝ) :
    value p (fun i => f i - g i) = value p f - value p g := by
  simp only [value,mul_sub,sum_sub_distrib]

theorem val_mul (p : Law I) (a : ℝ) (f : I → ℝ) :
    value p (fun i => a * f i) = a * value p f := by
  simp only [value,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem val_comm (p : Law I) (q : Law J) (f : I → J → ℝ) :
    value p (fun i => value q (f i)) = value q (fun j => value p (fun i => f i j)) := by
  simp only [value,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem tail_overlap (A : Pair I) (u v : ℝ) :
    tail A u v = u - ∑ i, min (u*A.left.p i) (v*A.right.p i) := by
  simp only [tail,pp_minus,sum_sub_distrib,← mul_sum,A.left.total,mul_one]

theorem tail_floor (A : Pair I) (u v : ℝ) : pp (u-v) ≤ tail A u v := by
  have g := pp_sum fun i => u*A.left.p i - v*A.right.p i
  rw [sum_sub_distrib,← mul_sum,← mul_sum,A.left.total,A.right.total,mul_one,mul_one] at g
  exact g

theorem tv_overlap (A : Pair I) :
    tv A = 1 - ∑ i, min (A.left.p i) (A.right.p i) := by
  simp [tv,tail_overlap]

theorem tv_nonneg (A : Pair I) : 0 ≤ tv A :=
  sum_nonneg fun _ _ => pp_nonneg _

theorem tv_le (A : Pair I) : tv A ≤ 1 := by
  rw [tv_overlap]
  exact sub_le_self _ (sum_nonneg fun i _ => le_min (A.left.nn i) (A.right.nn i))

theorem tail_scale (A : Pair I) {w : ℝ} (hw : 0 ≤ w) (u v : ℝ) :
    tail A (w*u) (w*v) = w * tail A u v := by
  simp only [tail,mul_assoc,← mul_sub,pp_mul hw,mul_sum]

theorem tail_max (A : Pair I) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    tail A u v ≤ pp (u-v) + min u v * tv A := by
  rw [tail_overlap,pp_minus,tv_overlap,mul_sub,mul_one]
  have k : min u v * (∑ i, min (A.left.p i) (A.right.p i)) ≤
      ∑ i, min (u*A.left.p i) (v*A.right.p i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have n := le_min (A.left.nn i) (A.right.nn i)
    exact le_min (mul_le_mul (min_le_left _ _) (min_le_left _ _) n hu)
      (mul_le_mul (min_le_right _ _) (min_le_right _ _) n hv)
  linarith

theorem reward_le (A : Pair I) (u v : ℝ) (f : I → ℝ) (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    u*value A.left f - v*value A.right f ≤ tail A u v := by
  simp only [tail,value,mul_sum,← sum_sub_distrib,← mul_assoc,← sub_mul]
  apply sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_right (pp_large _) (h i).1).trans
    (mul_le_of_le_one_right (pp_nonneg _) (h i).2)

def reject (A : Pair I) (u v : ℝ) (i : I) :=
  if v*A.right.p i < u*A.left.p i then (1 : ℝ) else 0

theorem reward_eq (A : Pair I) (u v : ℝ) :
    u*value A.left (reject A u v) - v*value A.right (reject A u v) = tail A u v := by
  simp only [tail,value,mul_sum,← sum_sub_distrib,← mul_assoc,← sub_mul,reject]
  apply sum_congr rfl
  intro i _
  split
  · rename_i h
    rw [mul_one,pp_id _ (sub_nonneg.mpr h.le)]
  · rename_i h
    rw [mul_zero,pp_zero _ (sub_nonpos.mpr (le_of_not_gt h))]

theorem reject_range (A : Pair I) (u v : ℝ) (i : I) :
    0 ≤ reject A u v i ∧ reject A u v i ≤ 1 := by
  unfold reject
  split <;> norm_num

end Carry

#print axioms Carry.pp_nonneg
#print axioms Carry.pp_large
#print axioms Carry.pp_zero
#print axioms Carry.pp_id
#print axioms Carry.pp_minus
#print axioms Carry.pp_mul
#print axioms Carry.pp_add
#print axioms Carry.pp_mono
#print axioms Carry.pp_sum
#print axioms Carry.val_const
#print axioms Carry.val_mono
#print axioms Carry.val_nonneg
#print axioms Carry.val_le
#print axioms Carry.val_add
#print axioms Carry.val_sub
#print axioms Carry.val_mul
#print axioms Carry.val_comm
#print axioms Carry.tail_overlap
#print axioms Carry.tail_floor
#print axioms Carry.tv_overlap
#print axioms Carry.tv_nonneg
#print axioms Carry.tv_le
#print axioms Carry.tail_scale
#print axioms Carry.tail_max
#print axioms Carry.reward_le
#print axioms Carry.reward_eq
#print axioms Carry.reject_range
