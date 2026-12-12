import CarryThird

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- The overlap of a product consists of overlap on both coordinates
and two possible cancellations of opposite excesses. -/
theorem cell_min {p q r s : ℝ} (np : 0 ≤ p) (nq : 0 ≤ q) (nr : 0 ≤ r) (ns : 0 ≤ s) :
    min (p*r) (q*s) = min p q * min r s +
      min (pp (p-q) * min r s) (min p q * pp (s-r)) +
      min (pp (q-p) * min r s) (min p q * pp (r-s)) := by
  rcases le_total p q with a|a <;> rcases le_total r s with b|b <;>
    simp only [pp_minus]
  · rw [min_eq_left a,min_eq_right a,min_eq_left b,min_eq_right b]
    simp only [sub_self,zero_mul,mul_zero]
    rw [min_eq_left (mul_le_mul a b nr nq),
      min_eq_left (mul_nonneg np (sub_nonneg.mpr b)),
      min_eq_right (mul_nonneg (sub_nonneg.mpr a) nr)]
    ring
  · rw [min_eq_left a,min_eq_right a,min_eq_right b,min_eq_left b]
    simp only [sub_self,zero_mul,mul_zero,min_self,add_zero]
    rw [min_comm ((q-p)*s),← min_add_add_left]
    congr 1 <;> ring
  · rw [min_eq_right a,min_eq_left a,min_eq_left b,min_eq_right b]
    simp only [sub_self,zero_mul,mul_zero,min_self,add_zero]
    rw [← min_add_add_left]
    congr 1 <;> ring
  · rw [min_eq_right a,min_eq_left a,min_eq_right b,min_eq_left b]
    simp only [sub_self,zero_mul,mul_zero]
    rw [min_eq_right (mul_le_mul a b ns np),
      min_eq_right (mul_nonneg (sub_nonneg.mpr a) ns),
      min_eq_left (mul_nonneg nq (sub_nonneg.mpr b))]
    ring

variable {I J : Type} [Fintype I] [Fintype J]

def common (A : Pair I) (i : I) := min (A.left.p i) (A.right.p i)
def excess (A : Pair I) (i : I) := pp (A.left.p i - A.right.p i)
def flipPair (A : Pair I) : Pair I := ⟨A.right,A.left⟩

theorem common_nonneg (A : Pair I) (i : I) : 0 ≤ common A i := le_min (A.left.nn i) (A.right.nn i)
theorem excess_nonneg (A : Pair I) (i : I) : 0 ≤ excess A i := pp_nonneg _

theorem common_total (A : Pair I) : ∑ i, common A i = 1-tv A := by
  rw [tv_overlap]
  unfold common
  ring

theorem excess_total (A : Pair I) : ∑ i, excess A i = tv A := by
  simp [excess,tv,tail]

theorem common_flip (A : Pair I) (i : I) : common (flipPair A) i = common A i :=
  min_comm _ _

theorem tv_flip (A : Pair I) : tv (flipPair A) = tv A := by
  have a := common_total (flipPair A)
  simp only [common_flip,common_total] at a
  linarith

structure Scale (d : ℝ) : Prop where
  pos : 0 < d
  hi : d < 1

variable {d : ℝ}

def signedSample (A : Pair I) (b : Scale d) (e : tv A = d) : Sample I where
  w := {
    p := fun i => excess A i/d
    nn := fun i => div_nonneg (excess_nonneg _ _) b.pos.le
    total := by simp only [div_eq_mul_inv,← sum_mul,excess_total,e,mul_inv_cancel₀ b.pos.ne'] }
  x := fun i => (common A i / (1-d)) / (excess A i / d)
  nn := fun i => div_nonneg (div_nonneg (common_nonneg _ _) (sub_nonneg.mpr b.hi.le))
                     (div_nonneg (excess_nonneg _ _) b.pos.le)

def positive (A : Pair I) (b : Scale d) (e : tv A = d) := signedSample A b e
def negative (A : Pair I) (b : Scale d) (e : tv A = d) :=
  signedSample (flipPair A) b ((tv_flip A).trans e)

theorem weight_back (A : Pair I) (b : Scale d) (e : tv A = d) (i : I) :
    d * (signedSample A b e).w.p i = excess A i := by
  change d * (excess A i/d) = _
  exact mul_div_cancel₀ _ b.pos.ne'

theorem weighted_back (A : Pair I) (b : Scale d) (e : tv A = d) (i : I)
    (h : 0 < excess A i) :
    (signedSample A b e).w.p i * (signedSample A b e).x i = common A i/(1-d) := by
  exact mul_div_cancel₀ _ (div_pos h b.pos).ne'

theorem zero_back (A : Pair I) (b : Scale d) (e : tv A = d) (i : I)
    (h : excess A i = 0) :
    (signedSample A b e).w.p i = 0 := by
  change excess A i/d = 0
  rw [h,zero_div]

theorem pair_mean (A : Pair I) (b : Scale d) (e : tv A = d) :
    mean (positive A b e) + mean (negative A b e) ≤ 1 := by
  have s : ∑ i, common A i/(1-d) = 1 := by
    simp only [div_eq_mul_inv,← sum_mul,common_total,e,mul_inv_cancel₀ (sub_pos.mpr b.hi).ne']
  calc
    _ ≤ ∑ i, common A i/(1-d) := by
      unfold mean value
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have h : 0 ≤ common A i/(1-d) :=
        div_nonneg (common_nonneg A i) (sub_nonneg.mpr b.hi.le)
      rcases lt_trichotomy (A.left.p i) (A.right.p i) with r|r|r
      · have x : excess A i = 0 := pp_zero _ (sub_nonpos.mpr r.le)
        have y : 0 < excess (flipPair A) i := (sub_pos.mpr r).trans_le (pp_large _)
        unfold positive negative
        rw [zero_back _ _ _ _ x,zero_mul,zero_add,weighted_back _ _ _ _ y,common_flip]
      · have x : excess A i = 0 := pp_zero _ (sub_nonpos.mpr r.le)
        have y : excess (flipPair A) i = 0 := pp_zero _ (sub_nonpos.mpr r.ge)
        unfold positive negative
        rw [zero_back _ _ _ _ x,zero_back _ _ _ _ y,zero_mul,zero_mul,zero_add]
        exact h
      · have x : 0 < excess A i := (sub_pos.mpr r).trans_le (pp_large _)
        have y : excess (flipPair A) i = 0 := pp_zero _ (sub_nonpos.mpr r.le)
        unfold positive negative
        rw [zero_back _ _ _ _ y,zero_mul,add_zero,weighted_back _ _ _ _ x]
    _ = 1 := s

theorem min_scale {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    a * min x y = min (a*x) (a*y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h ha)]
  · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h ha)]

end Carry

#print axioms Carry.cell_min
#print axioms Carry.common_nonneg
#print axioms Carry.excess_nonneg
#print axioms Carry.common_total
#print axioms Carry.excess_total
#print axioms Carry.common_flip
#print axioms Carry.tv_flip
#print axioms Carry.weight_back
#print axioms Carry.weighted_back
#print axioms Carry.zero_back
#print axioms Carry.pair_mean
#print axioms Carry.min_scale
