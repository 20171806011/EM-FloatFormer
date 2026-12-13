import CarryCancel

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {d : ℝ}

theorem cancel_one (A : Pair I) (B : Pair J) (b : Scale d) (e : tv A = d) (f : tv B = d)
    (i : I) (j : J) :
    min (excess A i * common B j) (common A i * excess B j) =
      d*(1-d)*((signedSample A b e).w.p i *
        ((signedSample B b f).w.p j * min ((signedSample A b e).x i) ((signedSample B b f).x j))) := by
  let U := signedSample A b e
  let V := signedSample B b f
  rcases (excess_nonneg A i).eq_or_lt with z|x
  · rw [← z,zero_mul,min_eq_left (mul_nonneg (common_nonneg _ _) (excess_nonneg _ _)),
      zero_back A b e i z.symm,zero_mul,mul_zero]
  rcases (excess_nonneg B j).eq_or_lt with z|y
  · rw [← z,mul_zero,min_eq_right (mul_nonneg (excess_nonneg _ _) (common_nonneg _ _)),
      zero_back B b f j z.symm,zero_mul,mul_zero,mul_zero]
  have nd := (sub_pos.mpr b.hi).ne'
  have h : 0 ≤ d*(1-d)*U.w.p i*V.w.p j :=
    mul_nonneg (mul_nonneg (mul_nonneg b.pos.le (sub_nonneg.mpr b.hi.le)) (U.w.nn _)) (V.w.nn _)
  have l : d*(1-d)*U.w.p i*V.w.p j*U.x i = common A i * excess B j := by
    calc
      _ = (1-d)*(U.w.p i * U.x i)*(d*V.w.p j) := by ring
      _ = _ := by unfold U V; rw [weighted_back A b e i x,weight_back,mul_div_cancel₀ _ nd]
  have r : d*(1-d)*U.w.p i*V.w.p j*V.x j = excess A i * common B j := by
    calc
      _ = d*U.w.p i*((1-d)*(V.w.p j * V.x j)) := by ring
      _ = _ := by unfold U V; rw [weighted_back B b f j y,weight_back,mul_div_cancel₀ _ nd]
  change _ = d*(1-d)*(U.w.p i*(V.w.p j * min (U.x i) (V.x j)))
  rw [← mul_assoc,← mul_assoc,min_scale h,l,r,min_comm]

theorem cancellation (A : Pair I) (B : Pair J) (b : Scale d) (e : tv A = d) (f : tv B = d)
    (i : I) :
    (∑ j, min (excess A i * common B j) (common A i * excess B j)) =
      d*(1-d)*((signedSample A b e).w.p i *
        curve (signedSample B b f) ((signedSample A b e).x i)) := by
  simp only [cancel_one A B b e f i,curve,value,mul_sum]

def crossRow (U : Sample I) (V : Sample J) (i : I) := U.w.p i * curve V (U.x i)

theorem row_cost (A : Pair I) (B : Pair J) (b : Scale d) (e : tv A = d) (f : tv B = d) (i : I) :
    tail B (A.left.p i) (A.right.p i) =
      A.left.p i - common A i * (1-d) - d*(1-d) *
        (crossRow (positive A b e) (negative B b f) i +
         crossRow (negative A b e) (positive B b f) i) := by
  have eq (j : J) :
      min (A.left.p i * B.left.p j) (A.right.p i * B.right.p j) =
        common A i * common B j +
        min (excess A i * common (flipPair B) j) (common A i * excess (flipPair B) j) +
        min (excess (flipPair A) i * common B j) (common (flipPair A) i * excess B j) := by
    rw [common_flip,common_flip]
    exact cell_min (A.left.nn i) (A.right.nn i) (B.left.nn j) (B.right.nn j)
  rw [tail_overlap]
  simp only [eq,sum_add_distrib]
  rw [← mul_sum,common_total B,f,cancellation A (flipPair B) b e ((tv_flip B).trans f),
      cancellation (flipPair A) B b ((tv_flip A).trans e) f]
  unfold positive negative crossRow
  ring

end Carry

#print axioms Carry.cancel_one
#print axioms Carry.cancellation
#print axioms Carry.row_cost
