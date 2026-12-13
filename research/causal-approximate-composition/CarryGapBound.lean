import CarryGapLines

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I : Type} [Fintype I] {x y z c d μ : ℝ}

theorem gap_near (A : Pair I) (p : 0 < c) (k : z ≤ c) :
    testGap A (mirror p) z ≤ deficit (flipPair A) c := by
  have a := (pp_nonneg _).trans (tail_floor (mirror p) z 1)
  exact (sub_le_self _ a).trans (deficit_mono (flipPair A) k)

theorem gap_at_c (A : Pair I) (p : 0 < c) (h : c ≤ 1) :
    testGap A (mirror p) c = deficit (flipPair A) c := by
  rw [testGap,(mirror_rows p h).2,sub_zero]
  rfl

theorem gap_far (A : Pair I) (p : 0 < c) (h : c ≤ 1) (k : 1/c ≤ z) :
    testGap A (mirror p) z = profile (flipPair A) z := by
  rw [testGap,mirror_end p h k]
  change deficit (flipPair A) z - (z-1) = _
  rw [deficit_price]
  ring

theorem gap_at_reciprocal (A : Pair I) (p : 0 < c) (h : c ≤ 1) :
    testGap A (mirror p) (1/c) = deficit A c / c := by
  rw [gap_far A p h le_rfl]
  apply (eq_div_iff p.ne').mpr
  have k := tail_scale (flipPair A) p.le 1 (1/c)
  rw [mul_one,mul_one_div_cancel p.ne'] at k
  rw [mul_comm]
  exact k.symm

theorem gap_decreases (A : Pair I) (p : 0 < c) (h : c ≤ 1) (k : 1/c ≤ y) (a : y ≤ z) :
    testGap A (mirror p) z ≤ testGap A (mirror p) y := by
  rw [gap_far A p h (k.trans a),gap_far A p h k]
  apply sum_le_sum
  intro i _
  exact pp_mono (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right a (A.left.nn _)))

theorem mirror_reciprocal (p : 0 < c) (h : c ≤ 1) : c ≤ 1/c :=
  h.trans ((one_le_div p).mpr h)

/-- A nonincreasing affine bound can be tested at three endpoints. -/
theorem bounded_gap (A : Pair I) (p : 0 < c) (h : c ≤ 1)
    {R k b : ℝ} (_w : 1/c ≤ R) (a : k ≤ 0)
    (l : deficit (flipPair A) c ≤ k*c+b)
    (m : deficit A c / c ≤ k*(1/c)+b)
    (r : testGap A (mirror p) R ≤ k*R+b) (v : z ≤ R) :
    testGap A (mirror p) z ≤ k*z+b := by
  rcases le_total z c with u|u
  · apply (gap_near A p u).trans
    exact l.trans (add_le_add (mul_le_mul_of_nonpos_left u a) le_rfl)
  have f := (gap_at_reciprocal A p h).trans_le m
  rcases le_total z (1/c) with q|q
  · exact linear_gap A (mirror p) u q _ _ (fun _ => mirror_mid p)
      ((gap_at_c A p h).trans_le l) f
  exact linear_gap A (mirror p) q v 1 (-1) (fun _ j _ => by
    rw [mirror_end p h j];ring) f r

theorem ceiling_gap (A : Pair I) (p : 0 < c) (h : c ≤ 1)
    (m : deficit A c / c ≤ deficit (flipPair A) c) (z : ℝ) :
    testGap A (mirror p) z ≤ deficit (flipPair A) c := by
  rcases le_total z (1/c) with q|q
  · have k := bounded_gap A p h le_rfl (le_refl (0:ℝ))
      (show deficit (flipPair A) c ≤ 0*c+deficit (flipPair A) c by simp)
      (by simpa using m) (by rw [gap_at_reciprocal A p h];simpa using m) q
    simpa using k
  exact (gap_decreases A p h le_rfl q).trans ((gap_at_reciprocal A p h).trans_le m)

end Carry

#print axioms Carry.gap_near
#print axioms Carry.gap_at_c
#print axioms Carry.gap_far
#print axioms Carry.gap_at_reciprocal
#print axioms Carry.gap_decreases
#print axioms Carry.mirror_reciprocal
#print axioms Carry.bounded_gap
#print axioms Carry.ceiling_gap
