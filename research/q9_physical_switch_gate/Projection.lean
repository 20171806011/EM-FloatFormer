import Mathlib.Analysis.MeanInequalities

namespace Q9PhysicalSwitch
noncomputable section

def loss2 (px py yx yy : ℝ) : ℝ := (px-yx)^2+(py-yy)^2

theorem exact_common_truth_gain (ax ay bx by0 yx yy c : ℝ) :
    loss2 ax ay yx yy - loss2 bx by0 yx yy - c =
    2*(bx-ax)*(yx-(ax+bx)/2) + 2*(by0-ay)*(yy-(ay+by0)/2) - c := by
  unfold loss2
  ring

theorem same_projection_same_gain (ax ay bx by0 yx yy zx zy c : ℝ)
    (h : 2*(bx-ax)*yx+2*(by0-ay)*yy = 2*(bx-ax)*zx+2*(by0-ay)*zy) :
    loss2 ax ay yx yy-loss2 bx by0 yx yy-c =
    loss2 ax ay zx zy-loss2 bx by0 zx zy-c := by
  rw [exact_common_truth_gain,exact_common_truth_gain]
  linear_combination h

def allowedProjection (l u z e p : ℝ) : Prop := l≤p ∧ p≤u ∧ |z-p|≤e

theorem projection_feasible_iff (l u z e p : ℝ) :
    allowedProjection l u z e p ↔ max l (z-e)≤p ∧ p≤min u (z+e) := by
  unfold allowedProjection
  rw [abs_le,max_le_iff,le_min_iff]
  constructor
  · rintro ⟨hl,hu,ha,hb⟩
    exact ⟨⟨hl,by linarith⟩,⟨hu,by linarith⟩⟩
  · rintro ⟨⟨hl,ha⟩,⟨hu,hb⟩⟩
    exact ⟨hl,hu,by linarith,by linarith⟩

theorem projection_read_exact_threshold (l u z e k : ℝ)
    (h : max l (z-e)≤min u (z+e)) :
    (∀ p, allowedProjection l u z e p → k<p) ↔ k<max l (z-e) := by
  constructor
  · intro h'
    apply h'
    rw [projection_feasible_iff]
    exact ⟨le_rfl,h⟩
  · intro h' p hp
    exact lt_of_lt_of_le h' ((projection_feasible_iff _ _ _ _ _).1 hp).1

theorem projection_read_tie_witness (l u z e k : ℝ)
    (h : max l (z-e)≤min u (z+e)) (hk : max l (z-e)=k) :
    allowedProjection l u z e k := by
  rw [projection_feasible_iff,←hk]
  exact ⟨le_rfl,h⟩

theorem sign_identical_different_average (v : ℝ) (h0 : v=1/10 ∨ v=2/5) :
    0 < v ∧
    0 < (3*v - 1/5) / 4 ∧ 0 < (3*(1/10:ℝ) - 1/5) / 4 ∧
    (3*(1/10:ℝ) - 4/5) / 4 < 0 := by
  rcases h0 with rfl|rfl <;> norm_num

theorem four_frame_missing_axis_threshold (x : ℝ) :
    0 < (3*(1/10:ℝ) + (loss2 0 0 x 0-loss2 1 0 x 0))/4 ↔ 7/20 < x := by
  unfold loss2
  constructor <;> intro h <;> nlinarith

#print axioms exact_common_truth_gain
#print axioms same_projection_same_gain
#print axioms projection_feasible_iff
#print axioms projection_read_exact_threshold
#print axioms projection_read_tie_witness
#print axioms sign_identical_different_average
#print axioms four_frame_missing_axis_threshold
end
end Q9PhysicalSwitch
