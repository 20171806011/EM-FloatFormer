import Mathlib.Analysis.Real.Sqrt

namespace IslandCuts

def bit (a b : Bool) : Bool := a != b

theorem pair_difference (a b c d : Bool) :
    bit (bit a b) (bit c d) = bit (bit a c) (bit b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem flip_cut_partition (d t e : ℕ) (h : d ≤ 2*t+e) :
    ∃ s a b : ℕ, s ≤ e ∧ a ≤ t ∧ b ≤ t ∧ d = s+a+b := by
  refine ⟨min d e, min (d-min d e) t, (d-min d e)-min (d-min d e) t, ?_⟩
  omega

theorem disjoint_paths_majority (k t e : ℕ) (h : 2*t+e < k) (erased wrong : ℕ)
    (he : erased ≤ e) (hw : wrong ≤ t) :
    2*wrong < k-erased := by omega

theorem conflict_ball_triangle (d e a b t s : ℕ)
    (hb : d ≤ e+a+b) (ha : a ≤ t) (ha' : b ≤ t) (he : e ≤ s) :
    d ≤ 2*t+s := by omega

end IslandCuts
#print axioms IslandCuts.pair_difference
#print axioms IslandCuts.flip_cut_partition
#print axioms IslandCuts.disjoint_paths_majority
#print axioms IslandCuts.conflict_ball_triangle
