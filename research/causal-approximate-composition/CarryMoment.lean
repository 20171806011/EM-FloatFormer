import CarryCurve

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem change_other (U : Sample I) (V : Sample J) (W : Sample K) :
    change U W V ≤ mean U - cross U V := by
  unfold change mean cross
  rw [← val_sub]
  exact val_mono U.w fun i =>
    max_le (sub_le_sub (curve_high _ _) le_rfl) (sub_nonneg.mpr (curve_high _ _))

theorem fit_line (V : Sample J) (W : Sample K) (mv : mean V ≤ 1/3)
    (mw : mean W ≤ 1) {c : ℝ} (hc : c = 3 * curve W (1/3)) {x : ℝ} (nx : 0 ≤ x) :
    2 * pp (curve V x - curve W x) ≤
        (1-c) * (1 - curve V x - pp (curve W x - curve V x)) ∧
    pp (curve W x - curve V x) ≤ c*x+(1-c)/3 - curve V x := by
  have n : 0 ≤ c := by linarith [curve_low W (show (0:ℝ) ≤ 1/3 by norm_num)]
  have u : c ≤ 1 := by linarith [curve_high W (1/3)]
  have v := (curve_mean V x).trans mv
  have b : c * curve V x ≤ curve W x ∧ curve W x ≤ c*x+(1-c)/3 := by
    rcases le_total x (1/3 : ℝ) with h | h
    · have a := curve_ratio W nx h
      constructor
      · apply (mul_le_mul_of_nonneg_left (curve_high V x) n).trans
        rw [hc]
        linarith
      · nlinarith [curve_high W x]
    · have a := curve_ratio W (show (0:ℝ) ≤ 1/3 by norm_num) h
      constructor
      · apply (mul_le_mul_of_nonneg_left v n).trans
        linarith [curve_mono W h]
      · rw [hc]; linarith
  have z : curve V x ≤ c*x+(1-c)/3 := by
    linarith [mul_le_mul_of_nonneg_left (curve_high V x) n,
      mul_le_mul_of_nonneg_left v (sub_nonneg.mpr u)]
  refine ⟨?_,max_le (sub_le_sub b.2 le_rfl) (sub_nonneg.mpr z)⟩
  rcases le_total (curve W x) (curve V x) with h | h
  · rw [pp_zero _ (sub_nonpos.mpr h),pp_id _ (sub_nonneg.mpr h)]
    linarith [b.1,mul_le_mul_of_nonneg_left v (sub_nonneg.mpr u)]
  · rw [pp_id _ (sub_nonneg.mpr h),pp_zero _ (sub_nonpos.mpr h)]
    have q := (curve_mean W x).trans mw
    rw [mul_zero]
    exact mul_nonneg (sub_nonneg.mpr u) (by linarith)

theorem fit_side (U : Sample I) (V : Sample J) (W : Sample K)
    (mv : mean V ≤ 1/3) (mw : mean W ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      2*change U V W ≤ (1-c)*(1-cross U V-change U W V) ∧
      change U W V ≤ c*mean U+(1-c)/3-cross U V := by
  let c := 3 * curve W (1/3)
  refine ⟨c,by unfold c; linarith [curve_low W (show (0:ℝ) ≤ 1/3 by norm_num)],
    by unfold c; linarith [curve_high W (1/3)],?_⟩
  have p := val_mono U.w fun i => (fit_line V W mv mw (c := c) rfl (U.nn i)).1
  have q := val_mono U.w fun i => (fit_line V W mv mw (c := c) rfl (U.nn i)).2
  simp only [val_add,val_sub,val_mul,val_const] at p q
  exact ⟨p,q⟩

end Carry

#print axioms Carry.change_other
#print axioms Carry.fit_line
#print axioms Carry.fit_side
