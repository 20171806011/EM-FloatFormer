import CoinOdds

noncomputable section
namespace Needle

/-- Half the gap between adjacent counts, as a function of the lower score. -/
def radius (a : ℤ) := (curve (a+2)-curve a)/2

theorem radius_formula (a : ℤ) :
    radius a = 2*odds a/((1+odds a)*(1+9*odds a)) := by
  have t : odds 2 = 9 := by norm_num [odds]
  have p := odds_pos a
  simp only [radius,curve,posterior,odds_shift a 2,t]
  field_simp
  ring

theorem radius_pos (a : ℤ) : 0 < radius a := by
  rw [radius_formula]
  have := odds_pos a
  positivity

theorem radius_reflect (a : ℤ) : radius (-a-2) = radius a := by
  rw [radius,radius,sub_add_cancel,show -a-2 = -(a+2) by ring,reflect,reflect]
  ring

theorem radius_mono {a b : ℤ} (h : -1 ≤ a) (e : a ≤ b) : radius b ≤ radius a := by
  have p : 1/3 ≤ odds a := by
    have k : odds (-1) ≤ odds a := zpow_le_zpow_right₀ (by norm_num) h
    norm_num [odds] at k ⊢
    linarith only [k]
  have q : odds a ≤ odds b := zpow_le_zpow_right₀ (by norm_num) e
  have x := odds_pos a
  have y := odds_pos b
  have g : 0 ≤ 9*odds a*odds b-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr (p.trans q))]
  rw [radius_formula,radius_formula]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr q) g]

theorem tail_room {a : ℤ} (h : 0 ≤ a) : 3/4-curve (a+2) ≤ radius a := by
  have k : 1 ≤ odds a := one_le_zpow₀ (by norm_num) h
  have t : odds 2 = 9 := by norm_num [odds]
  have p := odds_pos a
  rw [radius_formula,curve,posterior,odds_shift,t]
  field_simp
  nlinarith [sq_nonneg (odds a)]

theorem anchor_values :
    radius (-1) = 1/8 ∧ radius 0 = 1/10 ∧ radius 1 = 3/56 ∧ radius 2 = 9/410 := by
  norm_num [radius_formula,odds]

end Needle

#print axioms Needle.radius_formula
#print axioms Needle.radius_pos
#print axioms Needle.radius_reflect
#print axioms Needle.radius_mono
#print axioms Needle.tail_room
#print axioms Needle.anchor_values
