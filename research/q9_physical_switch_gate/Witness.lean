import Corner

namespace Q9PhysicalSwitch
noncomputable section

def sharedExample (q h theta : ℝ) : ℝ :=
  (3/5 + 2*theta)*q + (h-2*theta)*(1-q)

theorem opposed_direction_common_bound (q h theta : ℝ) (ql : 2/5≤q) (qu : q≤3/5)
    (hh : 1/2≤h) (tl : -1/2≤theta) (tu : theta≤1/2) :
    17/50≤sharedExample q h theta := by
  have hhq : 0≤(h-1/2)*(1-q) := mul_nonneg (by linarith) (by linarith)
  by_cases hq : 1/2≤q
  · have ht : 0≤(theta+1/2)*(2*q-1) := mul_nonneg (by linarith) (by linarith)
    unfold sharedExample
    nlinarith
  · have ht : 0≤(1/2-theta)*(1-2*q) := mul_nonneg (by linarith) (by linarith)
    unfold sharedExample
    nlinarith

theorem opposed_direction_common_exact : sharedExample (2/5) (1/2) (1/2)=17/50 := by
  norm_num [sharedExample]

theorem independent_shifts_witness :
    (3/5+2*(-(1/2:ℝ)))*(2/5) + (1/2-2*(1/2:ℝ))*(3/5) = -(23/50) := by
  norm_num

def jointCorrect (px py yx yy : ℝ) : Prop :=
  |px-yx|≤1 ∧ |py-yy|≤1

theorem identical_squared_gain_opposite_joint_accuracy :
    loss2 0 0 (-1) 1 - loss2 (1/5) (9/10) (-1) 1 = 11/20 ∧
    loss2 0 0 (11/10) (8/15) - loss2 (1/5) (9/10) (11/10) (8/15) = 11/20 ∧
    jointCorrect 0 0 (-1) 1 ∧ ¬jointCorrect (1/5) (9/10) (-1) 1 ∧
    ¬jointCorrect 0 0 (11/10) (8/15) ∧ jointCorrect (1/5) (9/10) (11/10) (8/15) := by
  norm_num [loss2,jointCorrect,abs_of_pos,abs_of_neg]

theorem missing_axis_worlds (y : ℝ) :
    (0 < (3*(1/10:ℝ)+loss2 0 0 (2/5) y-loss2 1 0 (2/5) y)/4) ∧
    ((3*(1/10:ℝ)+loss2 0 0 (1/10) y-loss2 1 0 (1/10) y)/4 < 0) ∧
    loss2 0 0 (2/5) y-loss2 1 0 (2/5) y < 0 ∧ loss2 0 0 (1/10) y-loss2 1 0 (1/10) y < 0 := by
  unfold loss2
  repeat' constructor
  all_goals nlinarith

#print axioms opposed_direction_common_bound
#print axioms opposed_direction_common_exact
#print axioms independent_shifts_witness
#print axioms identical_squared_gain_opposite_joint_accuracy
#print axioms missing_axis_worlds
end
end Q9PhysicalSwitch
