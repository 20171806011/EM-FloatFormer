import Price
/- The six-bin/two-calibration-read witness. The radical is certified by
   rational isolation; no claim about complex integrals is formalized here. -/
namespace Calibration
set_option maxHeartbeats 3000000

theorem masses : (3/16 : Rat)+(17/48)+(5/16)+(7/48)=1 := by decide +kernel
theorem weight_high : (3/16 : Rat)*(4/9)=1/12 := by decide +kernel
theorem weight_adjacent : (17/48 : Rat)*(4/17)=1/12 := by decide +kernel
theorem weight_side : (5/16 : Rat)*(4/15)=1/12 := by decide +kernel
theorem weight_merged : ((3/16 : Rat)+(5/16))*(1/3)=1/6 := by decide +kernel
theorem charged_reads : (3/16 : Rat)*(1/25)=3/400 := by decide +kernel
theorem coarsened_reads : (17/48 : Rat)*(9/425)=3/400 := by decide +kernel
theorem rate_hi : (0:Rat)<1/25 ∧ (1/25:Rat)<2/3 := by decide +kernel
theorem rate_lo : (0:Rat)<9/425 ∧ (9/425:Rat)<2/3 := by decide +kernel

theorem root_bound (a : Rat) (ha : 0 ≤ a) (hh : a*a=3) :
    (1732/1000 : Rat) < a ∧ a < (1733/1000 : Rat) := by
  constructor
  · by_cases h : (1732/1000 : Rat)<a
    · exact h
    · have hm := Rat.mul_nonneg (show 0 ≤ (1732/1000 : Rat)-a by grind)
        (show 0 ≤ (1732/1000 : Rat)+a by grind)
      grind
  · by_cases h : a < (1733/1000 : Rat)
    · exact h
    · have hm := Rat.mul_nonneg (show 0 ≤ a-(1733/1000 : Rat) by grind)
        (show 0 ≤ a+(1733/1000 : Rat) by grind)
      grind

theorem price_high :
    (4/9:Rat)*dF (3/4) (1/25) = 2303/5625 := by decide +kernel
theorem price_high_gt (a : Rat) (ha : a<(1733/1000:Rat)) :
    (4/17:Rat)*a < 2303/5625 ∧ (4/15:Rat)<2303/5625 := by grind
theorem price_adjacent_gt (a : Rat) (ha : (1732/1000:Rat)<a) :
    (1/3:Rat)<(4/17)*a*dF (3/4) (9/425) := by unfold dF; grind
theorem improvement (a : Rat) (ha : a<(1733/1000:Rat)) :
    a*(F (3/4) (9/425)-1) < F (3/4) (1/25)-1 := by unfold F; grind
theorem full_score (a : Rat) :
    (1/12:Rat)*F (3/4) (1/25)+a/12+1/12 =
      (2+a+2401/62500)/12 := by unfold F; grind
theorem amplitude_full : F (3/4) (1/25)=64901/62500 := by decide +kernel
theorem exact_bin_transfer (a b c x y : Rat) :
    (1+a*x)*((1+b*y)+c) + (1-a*x)*((1-b*y)-c) = 2+2*a*x*(b*y+c) := by grind

end Calibration
