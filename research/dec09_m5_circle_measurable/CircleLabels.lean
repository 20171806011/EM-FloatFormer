import Std

namespace CircleLabels

def reflect (axis phase : Int) : Int := 2*axis-phase

theorem reflection_involution (a x : Int) :
    reflect a (reflect a x) = x := by unfold reflect; omega

theorem reflection_composition_lift (a b x : Int) :
    reflect b (reflect a x) = x+2*(b-a) := by unfold reflect; omega

theorem reflect_keeps_two_opposite_offsets (a s : Int) :
    reflect a (a+s) = a-s ∧ reflect a (a-s) = a+s := by unfold reflect; omega

theorem two_swaps_leave_color_invariant (c : V → Bool) (a b : V → V)
    (ha : ∀ x,c (a x) = !(c x)) (hb : ∀ x,c (b x) = !(c x)) (x : V) :
    c (b (a x)) = c x := by rw [hb,ha]; simp

theorem complement_collision_identity (ss st ts tt total p : Int)
    (all : total=ss+st+ts+tt) (h1 : p=ss+st) (h2 : p=ss+ts) :
    tt = total-2*p+ss := by omega

theorem fixed_reflection_colour_defect (total size self foldMass : Int)
    (balanced : total-foldMass ≤ 2*size) (ss : self ≤ foldMass) :
    total-2*size+2*self ≤ 3*foldMass := by omega

theorem two_reflection_colour_defect (e01 e12 composed foldMass : Int)
    (a : e01 ≤ 3*foldMass) (b : e12 ≤ 3*foldMass) (tri : composed ≤ e01+e12) :
    composed ≤ 6*foldMass := by omega

theorem finite_net_forces_fold_mass (mass orbitCharge : Int)
    (meanLower : 3*mass ≤ 48*orbitCharge+mass) :
    mass ≤ 24*orbitCharge := by omega

theorem an_interior_reflection_pair_exists_doubled (distance cap : Int)
    (h : 2*cap < distance) :
    2*cap < distance ∧ distance < 2*(distance-cap) := by omega

theorem fixed_tick_reflection_period_core (a b x n : Int) :
    (reflect b (reflect a x)) % n = (x+2*(b-a)) % n := by
  exact congrArg (fun t : Int => t%n) (reflection_composition_lift a b x)

theorem two_colors_cannot_have_odd_return (c : Bool) : c ≠ !c := by
  cases c <;> decide

end CircleLabels

#print axioms CircleLabels.reflection_involution
#print axioms CircleLabels.reflection_composition_lift
#print axioms CircleLabels.reflect_keeps_two_opposite_offsets
#print axioms CircleLabels.two_swaps_leave_color_invariant
#print axioms CircleLabels.complement_collision_identity
#print axioms CircleLabels.fixed_reflection_colour_defect
#print axioms CircleLabels.two_reflection_colour_defect
#print axioms CircleLabels.finite_net_forces_fold_mass
#print axioms CircleLabels.an_interior_reflection_pair_exists_doubled
#print axioms CircleLabels.fixed_tick_reflection_period_core
#print axioms CircleLabels.two_colors_cannot_have_odd_return
