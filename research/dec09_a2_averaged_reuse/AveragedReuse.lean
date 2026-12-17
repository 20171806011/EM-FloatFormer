import Std
namespace AveragedReuse

/-- Primary, partner and global bad-fraction losses, on one mass scale. -/
theorem retained_mass (gamma p q z kept : Int)
    (hp : 32*p≤gamma) (hq : 32*q≤gamma) (hz : 32*z≤4*gamma)
    (hk : gamma-p-q-z≤kept) : 13*gamma≤16*kept := by omega

theorem common_good_grid_gap (P count span : Int) (hP : 2≤P)
    (counted : P+1≤2*count) (spanBound : count-1≤span) :
    P≤4*span := by omega

def targetDiff (z u t : Int) := z-t*u

theorem two_query_subtract (z u t p : Int) :
    targetDiff z u t-targetDiff z u p = (p-t)*u := by
  simp only [targetDiff,Int.sub_mul]
  omega

theorem two_query_error (z u t p e : Int)
    (ht : -e≤targetDiff z u t ∧ targetDiff z u t≤e)
    (hp : -e≤targetDiff z u p ∧ targetDiff z u p≤e) :
    -2*e≤(p-t)*u ∧ (p-t)*u≤2*e := by
  rw [←two_query_subtract z u t p]
  omega

theorem shear_change (s1 s2 v1 v2 a b : Int) :
    ((v2-b*s2)-(v1-b*s1)) =
      (v2-a*s2-(v1-a*s1))+(a-b)*(s2-s1) := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

theorem coarse_to_fine (u sigma weight err : Int)
    (hw : 0<weight) (hu : weight*u≤err) (he : err≤weight*sigma) :
    u≤sigma := by
  have hh : weight*u≤weight*sigma := by omega
  exact Int.le_of_mul_le_mul_left hh hw

theorem likelihood_square (u d : Int) :
    -u*u+4*d*u-2*d*d=-(u-2*d)*(u-2*d)+2*d*d := by
  simp only [Int.neg_mul,Int.sub_mul,Int.mul_sub]
  have e1 : (2*d)*u=2*(d*u) := by ac_rfl
  have e2 : u*(2*d)=2*(d*u) := by ac_rfl
  have e3 : (2*d)*(2*d)=4*(d*d) := by
    calc (2*d)*(2*d)=(2*2)*(d*d) := by ac_rfl
         _=4*(d*d) := rfl
  rw [e1,e2,e3]
  simp only [Int.mul_assoc]
  omega

def matchedSlots (n : Nat) := 2*(n/2)

theorem bin_only_one_unmatched (n : Nat) :
    n≤matchedSlots n+1 ∧ matchedSlots n≤n := by
  unfold matchedSlots
  omega

theorem all_odd_bins_accounted (occupancies : List Nat) :
    occupancies.sum≤(occupancies.map matchedSlots).sum+occupancies.length := by
  induction occupancies with
  | nil => simp
  | cons a xs ih =>
    have h := (bin_only_one_unmatched a).1
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

/-- If the two smallest actions were matched outward, their
two previous partners can now match one another. -/
theorem greedy_exchange (a b c d B : Int)
    (hab : a≤b) (hbc : b≤c) (hbd : b≤d)
    (hac : c-a≤B) (hdd : d-b≤B) :
    -B≤c-d ∧ c-d≤B := by omega

/-- Scaled at denominator 32: κ=1/8, B²/(σ² ln(1/r))=1/2. -/
theorem kappa_eighth_powers :
    32-4*4-4=12 ∧ 0<12 ∧ 0<2 ∧ 2<12 := by decide

#print axioms retained_mass
#print axioms common_good_grid_gap
#print axioms two_query_subtract
#print axioms two_query_error
#print axioms shear_change
#print axioms coarse_to_fine
#print axioms likelihood_square
#print axioms bin_only_one_unmatched
#print axioms all_odd_bins_accounted
#print axioms greedy_exchange
#print axioms kappa_eighth_powers
end AveragedReuse
