import CarryCompare
import CarryCollapse

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K]

def Afford (A : Pair I) (B : Pair J) (a b : ℝ) :=
  ∀ z : ℝ, 0 ≤ z → profile A z ≤ profile B z + a + b*z

def AtKnots (A : Pair I) (B : Pair J) (a b : ℝ) :=
  ∀ z ∈ knots B, profile A z ≤ profile B z + a + b*z

theorem finite_allowance {A : Pair I} {B : Pair J} (pa : Shared A) (pb : Shared B)
    {a b : ℝ} (nb : 0 ≤ b) : Afford A B a b ↔ AtKnots A B a b := by
  refine ⟨fun h x k => h _ (knot_nonneg k),?_⟩
  intro h t nt
  rcases before_after B nt with ⟨x,k,l,z⟩ | ⟨x,k,y,j,l,r,z⟩
  · apply (profile_drop A l).trans
    linarith only [h x k,above_last pb z,profile_nonneg B t,mul_le_mul_of_nonneg_left l nb]
  rcases (l.trans r).eq_or_lt with q|q
  · have xt : x = t := by linarith
    exact xt ▸ h x k
  apply le_of_mul_le_mul_left _ (sub_pos.mpr q)
  linarith only [profile_chord pa l r,profile_linear pb l r z,
    mul_le_mul_of_nonneg_left (h x k) (sub_nonneg.mpr r),
    mul_le_mul_of_nonneg_left (h y j) (sub_nonneg.mpr l)]

theorem allowance_tail {A : Pair I} {B : Pair J} {a b : ℝ} (nb : 0 ≤ b)
    (h : Afford A B a b) {u v : ℝ} (nu : 0 ≤ u) (nv : 0 ≤ v) :
    tail A u v ≤ tail B u v + a*u + b*v := by
  rcases nu.eq_or_lt with w|p
  · have z (T : Pair I) : tail T u v = 0 := by
      apply tail_off
      intro i
      rw [← w,zero_mul]
      exact mul_nonneg nv (T.right.nn _)
    have q : 0 ≤ tail B u v := sum_nonneg fun _ _ => pp_nonneg _
    rw [z,← w,mul_zero,add_zero]
    exact add_nonneg (w ▸ q) (mul_nonneg nb nv)
  have k := mul_le_mul_of_nonneg_left (h (v/u) (div_nonneg nv nu)) nu
  have g := mul_div_cancel₀ v p.ne'
  rw [mul_add,mul_add,← tail_scaled _ nu,← tail_scaled _ nu,mul_left_comm u b,g] at k
  linarith

theorem allowance_sum {A : E → Pair I} {B : Pair J} {a b : ℝ} (nb : 0 ≤ b)
    (h : ∀ e, Afford (A e) B a b) (C : Pair K) (f : K → E) :
    (∑ i, tail (A (f i)) (C.left.p i) (C.right.p i)) ≤ fixed C B + a + b := by
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    allowance_tail nb (h (f i)) (C.left.nn i) (C.right.nn i))
  simp only [fixed,sum_add_distrib,← mul_sum,C.left.total,C.right.total,mul_one,le_refl]

theorem sum_swap (A : Pair I) (C : Pair K) (u v : ℝ) :
    step A (tail C) u v = step C (tail A) u v := by
  unfold step tail
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_right_comm u,mul_right_comm v]

/-- The same two allowances transfer without amplification to *every*
supported finite continuation, for all incoming weights at once. -/
theorem allowance_step {A : Pair I} {B : Pair J} {a b : ℝ} (nb : 0 ≤ b)
    (h : Afford A B a b) {t : Plan K} (r : Ready t) {u v : ℝ} (nu : 0 ≤ u) (nv : 0 ≤ v) :
    step A (limit t) u v ≤ step B (limit t) u v + a*u + b*v := by
  obtain ⟨n,C,_,e⟩ := plan_equivalent r
  have w (X : Type) [Fintype X] (D : Pair X) :
      step D (limit t) u v = step C (tail D) u v := by
    rw [sum_swap,step,step]
    exact sum_congr rfl fun i _ => e _ _ (mul_nonneg nv (D.right.nn i))
  rw [w _ A,w _ B]
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    allowance_tail nb h (mul_nonneg nu (C.left.nn i)) (mul_nonneg nv (C.right.nn i)))
  simp only [step,sum_add_distrib,← mul_sum,C.left.total,C.right.total,mul_one,le_refl]

theorem allowance_context {A : E → Pair I} {B : Pair J} {a b : ℝ} (nb : 0 ≤ b)
    (h : ∀ e, Afford (A e) B a b) {N : Type} [Fintype N]
    (C : Pair K) (f : K → E) (t : K → Plan N) (r : ∀ i, Ready (t i)) :
    (∑ i, step (A (f i)) (limit (t i)) (C.left.p i) (C.right.p i)) ≤
      (∑ i, step B (limit (t i)) (C.left.p i) (C.right.p i)) + a + b := by
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    allowance_step nb (h (f i)) (r i) (C.left.nn i) (C.right.nn i))
  simp only [sum_add_distrib,← mul_sum,C.left.total,C.right.total,mul_one,le_refl]

end Carry

#print axioms Carry.finite_allowance
#print axioms Carry.allowance_tail
#print axioms Carry.allowance_sum
#print axioms Carry.sum_swap
#print axioms Carry.allowance_step
#print axioms Carry.allowance_context
