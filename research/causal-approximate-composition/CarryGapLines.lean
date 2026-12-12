import CarryMiss

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J : Type} [Fintype I] [Fintype J] {x y z c a b : ℝ}

theorem linear_ceiling (A : Pair I) (u : x ≤ z) (v : z ≤ y)
    (g : tail A x 1 ≤ a*x+b) (h : tail A y 1 ≤ a*y+b) :
    tail A z 1 ≤ a*z+b := by
  let f := reject A z 1
  have w := (reward_le A x 1 f (reject_range _ _ _)).trans g
  have k := (reward_le A y 1 f (reject_range _ _ _)).trans h
  have e : z*value A.left f - 1*value A.right f = tail A z 1 := reward_eq _ _ _
  rcases le_total (value A.left f) a with t|t
  · linarith only [w,e,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr u)]
  linarith only [k,e,mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr v)]

def testGap (A : Pair I) (B : Pair J) (z : ℝ) := tail A z 1 - tail B z 1

theorem linear_gap (A : Pair I) (B : Pair J) (u : x ≤ z) (v : z ≤ y)
    (L M : ℝ) (row : ∀ t, x ≤ t → t ≤ y → tail B t 1 = L*t+M)
    (g : testGap A B x ≤ a*x+b) (h : testGap A B y ≤ a*y+b) :
    testGap A B z ≤ a*z+b := by
  unfold testGap at g h ⊢
  rw [row x le_rfl (u.trans v)] at g
  rw [row y (u.trans v) le_rfl] at h
  rw [row z u v]
  have k : tail A z 1 ≤ (a+L)*z+(b+M) :=
    linear_ceiling A u v (by linarith only [g]) (by linarith only [h])
  linarith only [k]

theorem mirror_mid (p : 0 < c) (h : c ≤ z) (k : z ≤ 1/c) :
    tail (mirror p) z 1 = (1/(1+c))*z + -(c/(1+c)) := by
  have a := (le_div_iff₀ p).mp k
  have v : 0 < 1+c := by linarith
  have r : 0 ≤ z*(1/(1+c))-1*(c/(1+c)) := by
    rw [mul_one_div,one_mul,← sub_div]
    exact div_nonneg (sub_nonneg.mpr h) v.le
  have s : z*(c/(1+c))-1*(1/(1+c)) ≤ 0 := by
    rw [← mul_div_assoc,one_mul,← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr a) v.le
  rw [tail,Fintype.sum_bool]
  change pp (z*(1/(1+c))-1*(c/(1+c))) + pp (z*(c/(1+c))-1*(1/(1+c))) = _
  rw [pp_id _ r,pp_zero _ s]
  ring

theorem mirror_end (p : 0 < c) (h : c ≤ 1) (k : 1/c ≤ z) :
    tail (mirror p) z 1 = z-1 := by
  have a := (div_le_iff₀ p).mp k
  have v : 0 < 1+c := by linarith
  have b : c ≤ z := h.trans ((one_le_div p).mpr h |>.trans k)
  have r : 0 ≤ z*(1/(1+c))-1*(c/(1+c)) := by
    rw [mul_one_div,one_mul,← sub_div]
    exact div_nonneg (sub_nonneg.mpr b) v.le
  have s : 0 ≤ z*(c/(1+c))-1*(1/(1+c)) := by
    rw [← mul_div_assoc,one_mul,← sub_div]
    exact div_nonneg (sub_nonneg.mpr a) v.le
  rw [tail,Fintype.sum_bool]
  change pp (z*(1/(1+c))-1*(c/(1+c))) + pp (z*(c/(1+c))-1*(1/(1+c))) = _
  rw [pp_id _ r,pp_id _ s]
  field_simp
  ring

end Carry

#print axioms Carry.linear_ceiling
#print axioms Carry.linear_gap
#print axioms Carry.mirror_mid
#print axioms Carry.mirror_end
