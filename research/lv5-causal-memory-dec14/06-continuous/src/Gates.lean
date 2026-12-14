import Transfer

noncomputable section
namespace Cst
open Real MeasureTheory

theorem ez_mixed_limit {m : ℕ} (C : Code m) (he : 9/10 ≤ eScore C) :
    minority C ≤ 9/140 := by linarith [easy_bound C]

theorem h_three_ceiling {m : ℕ} (C : Code m) (hm : m ≤ 3) : hScore C < 9/10 := by
  have ht := hard_bound C (π/3) (by positivity) (by linarith [pi_pos])
  have hcap := cap_nonneg (π/3) (by positivity) (by linarith [pi_pos])
  have hmr : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  have hs : √3 < 1.733 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  apply lt_of_le_of_lt (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_right hmr hcap) _))
  rw [cap, sin_pi_div_three]
  field_simp
  linarith [pi_gt_d4]

theorem h_four_witness : (9:ℝ)/10 < sectorScore 4 := by
  have hs : (1.4142:ℝ) < √2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2]
  norm_num [sectorScore, sin_pi_div_four]
  field_simp
  linarith [pi_lt_d4]

theorem mixed_seven_ceiling {m : ℕ} (C : Code m) (hm : m ≤ 7) (he : 9/10 ≤ eScore C) :
    hScore C < 896/1000 := by
  have ht := shared_bound C (π/4) (by positivity) (by linarith [pi_pos])
  have hcap := cap_nonneg (π/4) (by positivity) (by linarith [pi_pos])
  have hm7 : (m:ℝ) ≤ 7 := by exact_mod_cast hm
  have hi := mul_le_mul_of_nonneg_left (ez_mixed_limit C he)
    (sub_nonneg.mpr (cos_le_one (π/4)))
  have hb := mul_le_mul_of_nonneg_right hm7 (div_nonneg hcap (by norm_num : (0:ℝ) ≤ 2))
  have h : hScore C ≤ cos (π/4) + 7 * (cap (π/4)/2) + (1-cos (π/4))*(9/140) := by
    linarith
  apply lt_of_le_of_lt h
  rw [cap, sin_pi_div_four, cos_pi_div_four]
  have hs : √2 < 1.4143 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hsp := mul_lt_mul_of_pos_right hs pi_pos
  field_simp
  linarith [pi_gt_d4]

theorem mixed_necessary {m : ℕ} (C : Code m)
    (he : 9/10 ≤ eScore C) (hh : 9/10 ≤ hScore C) : 8 ≤ m := by
  by_contra h
  have h7 : m ≤ 7 := by omega
  linarith [mixed_seven_ceiling C h7 he]

theorem sector_integral (m : ℕ) :
    (m : ℝ)*((∫ x in (-(π/m))..(π/m), cos x)/(2*π)) = sectorScore m := by
  rw [no_cos_bias, sin_neg, sectorScore]
  ring

theorem h_quadratic_defect (m : ℕ) (hm : 0 < m) :
    1 - sectorScore m ≤ π^2 / (6*(m:ℝ)^2) := by
  have h := mul_le_mul_of_nonneg_left
    (sin_ge_sub_cube (show 0 ≤ π/m by positivity)) (Nat.cast_nonneg (α:=ℝ) m)
  rw [sectorScore]
  field_simp at *
  linarith

theorem ez_one (C : Code 1) : eScore C = 0 := by
  have hp : (C.p 0).q = (C.n 0).q := by
    funext x
    simpa using (C.pp x).trans (C.nn x).symm
  simp [eScore, easy, eOne, pr, wt, hp, mu]

theorem easy_needed {m : ℕ} (C : Code m) (he : 9/10 ≤ eScore C) : 2 ≤ m := by
  rcases m with _ | _ | m
  · norm_num [eScore] at he
  · linarith [ez_one C]
  · omega

def contrastE (x : ℝ) := 3/64 * (2/π) * (1 + 2/9 * cos x)
def contrastH (x : ℝ) := 3/64 * cos x

theorem no_sign_flip (x : ℝ) : 1/100 < contrastE x := by
  unfold contrastE
  field_simp
  linarith [neg_one_le_cos x, pi_lt_four]

theorem sign_plus (x y : ℝ) (hx : x ∈ Set.Icc (7*π/24) (9*π/24))
    (hy : y ∈ Set.Icc (7*π/24) (9*π/24)) : 1/100 < contrastH (x-y) := by
  have h : |x-y| ≤ π/3 := abs_le.mpr
    ⟨by linarith [hx.1,hy.2,pi_pos], by linarith [hx.2,hy.1,pi_pos]⟩
  have hl := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) h
  rw [cos_abs,cos_pi_div_three] at hl
  unfold contrastH
  linarith

theorem sign_minus (x y : ℝ) (hx : x ∈ Set.Icc (7*π/24) (9*π/24))
    (hy : y ∈ Set.Icc (7*π/24) (9*π/24)) : contrastH (-x-y) < -(1/100) := by
  have h : π/12 + π/2 ≤ x+y := by linarith [hx.1,hy.1]
  have hu := cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hx.2,hy.2,pi_pos]) h
  rw [cos_add_pi_div_two] at hu
  have hh : (π/12)^3 ≤ (1/3:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (by linarith [pi_lt_four]) 3
  rw [contrastH, show -x-y=-(x+y) by ring, cos_neg]
  linarith [sin_ge_sub_cube (show 0 ≤ π/12 by positivity), pi_gt_d4]

end Cst

