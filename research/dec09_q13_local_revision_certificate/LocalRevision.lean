import Std
set_option autoImplicit false

namespace LocalRevision

def lo (l z r g : Int) : Int := max l (z+g-r)
def hi (u z r g : Int) : Int := min u (z+g+r)
def compatible (l u z r g : Int) : Prop := lo l z r g ≤ hi u z r g

theorem gain_iff (l u z r g : Int) (hc : l ≤ u) (hr : 0 ≤ r) :
    compatible l u z r g ↔ l-z-r ≤ g ∧ g ≤ u-z+r := by
  unfold compatible lo hi
  simp only [Int.le_min, Int.max_le]
  omega

theorem strict_guard (l u z1 z2 r1 r2 g : Int) :
    hi u z2 r2 g < lo l z1 r1 g ↔
      u < l ∨ g < l-z2-r2 ∨ u-z1+r1 < g ∨ r1+r2 < z1-z2 := by
  unfold lo hi
  rw [Int.min_def, Int.max_def]
  split <;> split <;> omega

theorem only_cap_crossing (l u z1 z2 r1 r2 g : Int)
    (overlap : l ≤ u) (raw : z1-z2 ≤ r1+r2) :
    hi u z2 r2 g < lo l z1 r1 g ↔ g < l-z2-r2 ∨ u-z1+r1 < g := by
  rw [strict_guard]
  omega

theorem no_late_strict_equal_caps (l u z1 z2 r1 r2 g : Int)
    (h1 : compatible l u z1 r1 g) (h2 : compatible l u z2 r2 g)
    (hc : l ≤ u) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (raw : z1-z2 ≤ r1+r2) : ¬ (hi u z2 r2 g < lo l z1 r1 g) := by
  have h1' := (gain_iff l u z1 r1 g hc hr1).mp h1
  have h2' := (gain_iff l u z2 r2 g hc hr2).mp h2
  rw [only_cap_crossing l u z1 z2 r1 r2 g hc raw]
  omega

theorem two_strict_signs_require_nesting
    (l1 u1 l2 u2 z1 z2 r1 r2 gp gn : Int)
    (c1 : l1 ≤ u1) (c2 : l2 ≤ u2) (rpos1 : 0 ≤ r1) (rpos2 : 0 ≤ r2)
    (over1 : l1 ≤ u2) (over2 : l2 ≤ u1)
    (raw1 : z1-z2 ≤ r1+r2) (raw2 : z2-z1 ≤ r1+r2)
    (fp1 : compatible l1 u1 z1 r1 gp) (fp2 : compatible l2 u2 z2 r2 gp)
    (fn1 : compatible l1 u1 z1 r1 gn) (fn2 : compatible l2 u2 z2 r2 gn)
    (hp : hi u2 z2 r2 gp < lo l1 z1 r1 gp)
    (hn : hi u1 z1 r1 gn < lo l2 z2 r2 gn) :
    (l1 < l2 ∧ u2 < u1) ∨ (l2 < l1 ∧ u1 < u2) := by
  have ep1 := (gain_iff l1 u1 z1 r1 gp c1 rpos1).mp fp1
  have ep2 := (gain_iff l2 u2 z2 r2 gp c2 rpos2).mp fp2
  have en1 := (gain_iff l1 u1 z1 r1 gn c1 rpos1).mp fn1
  have en2 := (gain_iff l2 u2 z2 r2 gn c2 rpos2).mp fn2
  have p := (only_cap_crossing l1 u2 z1 z2 r1 r2 gp over1 raw1).mp hp
  have n := (only_cap_crossing l2 u1 z2 z1 r2 r1 gn over2 (by omega)).mp hn
  omega

def residualOK (x z r g : Int) : Prop := z+g-r ≤ x ∧ x ≤ z+g+r

theorem unchanged_joint_witness_transport (x z r g k : Int) :
    residualOK x z r g ↔ residualOK x (z-k) r (g+k) := by
  unfold residualOK
  omega

theorem no_caps_difference (z1 z2 r1 r2 g : Int) :
    z1+g-r1-(z2+g+r2)=z1-z2-r1-r2 ∧
    z1+g+r1-(z2+g-r2)=z1-z2+r1+r2 := by omega

-- Tenths of a referenced log-amplitude unit.
theorem same_feedback_opposite_certificates :
    hi 20 (-10) 10 35 < lo 0 (-10) 1 35 ∧
    15 < lo 0 (-10) 1 35 ∧
    hi 30 (-30) 1 35 < lo 10 (-30) 10 35 ∧
    hi 30 (-30) 1 35 < 15 := by decide

theorem weak_metadata_cannot_certify_lineage :
    compatible 0 30 (-10) 1 15 ∧ compatible 10 20 (-10) 10 15 ∧
    ¬ compatible 0 30 (-30) 1 15 := by unfold compatible lo hi; decide

-- Use integral h with exact relation 2g = 2T − a − b.
theorem midpoint_separates (a b r g T : Int)
    (gap : 2*r < b-a) (mid : 2*g = 2*T-a-b) :
    a+g+r < T ∧ T < b+g-r := by omega

#print axioms gain_iff
#print axioms strict_guard
#print axioms only_cap_crossing
#print axioms no_late_strict_equal_caps
#print axioms two_strict_signs_require_nesting
#print axioms unchanged_joint_witness_transport
#print axioms no_caps_difference
#print axioms same_feedback_opposite_certificates
#print axioms weak_metadata_cannot_certify_lineage
#print axioms midpoint_separates

end LocalRevision
