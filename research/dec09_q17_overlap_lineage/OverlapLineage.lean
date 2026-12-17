import Std
set_option autoImplicit false

namespace OverlapLineage

-- Twice the areas under early and late slew-limited ramps.
def early2 (d total slewTime : Int) : Int := d*slewTime+2*(d*(total-slewTime))
def late2 (d slewTime : Int) : Int := d*slewTime

theorem ramp_envelope_center (d total slewTime : Int) :
    early2 d total slewTime + late2 d slewTime = 2*(d*total) := by
  unfold early2 late2
  rw [Int.mul_sub]
  omega

theorem ramp_envelope_spread (d total slewTime : Int) :
    early2 d total slewTime - late2 d slewTime = 2*(d*(total-slewTime)) := by
  unfold early2 late2
  omega

def orderedRelative (pass : Bool) (g q : Int) : Int := if pass then g+q else q-g

theorem mirror_keeps_ordered_relative (pass : Bool) (g q : Int) :
    orderedRelative (!pass) (-g) q = orderedRelative pass g q := by
  cases pass <;> simp [orderedRelative] <;> omega

theorem mirror_keeps_aggregate {S : Type} [Add S] (z : Int → S) (g : Int)
    (h : z (-g)+z g = z g+z (-g)) :
    z (-g)+z (-(-g)) = z g+z (-g) := by
  rw [Int.neg_neg]
  exact h

theorem same_high_report_keeps_low (mean a b ea eb : Int)
    (high : mean+a+ea = mean+b+eb) :
    mean-a-ea = mean-b-eb := by omega

def near (x c r : Int) : Prop := c-r ≤ x ∧ x ≤ c+r

theorem closed_line_overlap (a b r : Int) (hab : a ≤ b) :
    (∃ x, near x a r ∧ near x b r) ↔ b-a ≤ 2*r := by
  unfold near
  constructor
  · intro h
    rcases h with ⟨x,hx,hy⟩
    omega
  · intro h
    exact ⟨b-r,by omega,by omega⟩

theorem signed_contact_common_iff (m eta : Int) (hm : 0≤m) :
    (∃ x, near x (-m) eta ∧ near x m eta) ↔ m≤eta := by
  rw [closed_line_overlap (-m) m eta (by omega)]
  omega

theorem exact_numeric_halfwidths :
    early2 1 4 1-late2 1 1 = 6 ∧ early2 1 2 1-late2 1 1 = 2 := by decide

-- In units 1/32 turn, same contact sign, final high centers 0 and 4.
-- At radius one (true-slew radius) + one (error), both report 2.
theorem equality_of_full_component_reports :
    near 1 0 1 ∧ near 3 4 1 ∧ near 2 1 1 ∧ near 2 3 1 ∧
      1+1=3-1 ∧ (-1:Int)-1=(-3)+1 := by
  unfold near
  decide

theorem strictly_better_full_phase_guard :
    ¬ (∃ x, near x 0 3 ∧ near x 8 3) := by
  rw [closed_line_overlap 0 8 3 (by decide)]
  decide

#print axioms ramp_envelope_center
#print axioms ramp_envelope_spread
#print axioms mirror_keeps_ordered_relative
#print axioms mirror_keeps_aggregate
#print axioms same_high_report_keeps_low
#print axioms closed_line_overlap
#print axioms signed_contact_common_iff
#print axioms exact_numeric_halfwidths
#print axioms equality_of_full_component_reports
#print axioms strictly_better_full_phase_guard

end OverlapLineage
