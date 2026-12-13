import CarryTiny

open Finset
open scoped Classical
noncomputable section
namespace Carry

variable {t : ℝ} (w : TinyShift t)

theorem trial_low : tail (trialPair w) 1 (1/2) = 1/2 := by
  rw [tail,three_sum]
  norm_num [trialPair,trialOut,trialSource,threeRow,pp,max_def]
  split_ifs <;> linarith [w.nn,w.lt]

theorem trial_high : tail (trialPair w) (1/2) 1 = 1/8+t := by
  rw [tail,three_sum]
  norm_num [trialPair,trialOut,trialSource,threeRow,pp,max_def]
  split_ifs <;> linarith [w.nn,w.lt]

theorem trial_afford : Afford (trialPair w) halfMirror 0 (1/8+t) := by
  apply (finite_allowance (trial_shared w) one_shared (by linarith [w.nn])).mpr
  apply (mirror_tests _ (show (0:ℝ) < 1/2 by norm_num) (by norm_num) le_rfl).mpr
  rw [trial_low,trial_high]
  constructor <;> linarith [w.nn]

theorem trial_cool {u v : ℝ} (a : 0 ≤ v) (b : v ≤ u) :
    tail (trialPair w) u v ≤ tail halfMirror u v + (1/8+t)*v - v/12 := by
  rw [tail,three_sum,tail,Fintype.sum_bool]
  have q := mul_nonneg a w.nn
  have h := mul_le_mul_of_nonneg_left w.lt.le a
  norm_num [trialPair,trialOut,trialSource,threeRow,halfMirror,mirror,pp,max_def]
  split_ifs <;> linarith

end Carry

#print axioms Carry.trial_low
#print axioms Carry.trial_high
#print axioms Carry.trial_afford
#print axioms Carry.trial_cool
