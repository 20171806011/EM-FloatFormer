import CarryLattice

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {n G m s i : ℕ} {κ e t d g w z u : ℝ}

theorem geometric_time (a : 0 ≤ u) (m : ℕ) :
    u^m*(1+(1-u)*(m:ℝ)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [pow_succ,Nat.cast_succ]
    have v := mul_nonneg (mul_nonneg (pow_nonneg a m)
      (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)) (sq_nonneg (1-u))
    linarith

theorem spend_offset (a : 0 ≤ u) (b : u < 1) (v : Offset u w s)
    (h : z ≤ 2*m) :
    2*(1+z)*u^(m+s) ≤ w*(1-u) := by
  have f := sub_pos.mpr b
  have p : u^m*(1-u)*(1+z) ≤ 2 := by
    have d := mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg a m) f.le)
    linarith [geometric_time a m,pow_nonneg a m,
      mul_nonneg (pow_nonneg a m) a]
  have r := mul_le_mul_of_nonneg_right p (pow_nonneg a s)
  by_contra! k
  have e := mul_lt_mul_of_pos_right k f
  unfold Offset at v
  rw [pow_add] at e
  linarith [pow_nonneg a s]

theorem pay_endpoint [NeZero n] (p : Paid n κ e G) (a : 0 ≤ κ)
    (A : Lattice n G κ e t d g w) (b : 0 < w) (l : 0 ≤ u) (r : u < 1)
    (v : Offset u w s) (h : overrun n G g ≤ 2*m)
    (side : u^i*(1-u)*(g/2) ≤ 1+n*d) :
    shrinking u G (cushion n κ e G) ≤ i + m + s := by
  have q := Nat.cast_pos (α := ℝ) |>.mpr p.pos
  have y : 0 < cushion n κ e G := lt_of_lt_of_le zero_lt_one (paid_cushion a p)
  have x := mul_le_mul_of_nonneg_left side (mul_nonneg q.le b.le)
  have d₁ : u^i*G*w*(1-u) ≤ 2*(1+overrun n G g)*cushion n κ e G := by
    by_contra! t₁
    have e₁ := mul_lt_mul_of_pos_left t₁ A.pos
    linarith only [x,e₁,compare_split p a A]
  have y₁ := mul_le_mul_of_nonneg_left (spend_offset l r v h)
    (mul_nonneg (pow_nonneg l i) q.le)
  apply (shrink_min q y r).2
  rw [add_assoc,pow_add]
  by_contra! t₁
  have e₁ := mul_lt_mul_of_pos_right t₁ (show 0 < 2*(1+overrun n G g) by
    linarith [overrun_nonneg A])
  linarith only [e₁,y₁,d₁]

end Carry

#print axioms Carry.geometric_time
#print axioms Carry.spend_offset
#print axioms Carry.pay_endpoint
