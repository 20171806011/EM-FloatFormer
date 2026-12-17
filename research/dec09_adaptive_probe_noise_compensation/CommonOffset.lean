import Std
set_option autoImplicit false

namespace CommonOffset

def clamp (scale x : Int) : Int := max (-scale) (min scale x)

theorem clipped_first_report_moves_by_at_most_eta (d x e eta : Int)
    (hl : -d≤x) (hu : x≤d) (el : -eta≤e) (eu : e≤eta) :
    x-eta≤clamp d (x+e) ∧ clamp d (x+e)≤x+eta := by
  unfold clamp
  simp only [Int.max_def,Int.min_def]
  split <;> split <;> omega

theorem route_error_adds_first_meter_radius (x clipped z rad eta : Int)
    (h1 : x-eta≤clipped) (h2 : clipped≤x+eta)
    (h3 : clipped-rad≤z) (h4 : z≤clipped+rad) :
    x-(eta+rad)≤z ∧ z≤x+(eta+rad) := by omega

theorem difference_offset (x q e1 e2 : Int) :
    (q+e2)-(x+e1) = (q-x)+(e2-e1) := by omega

theorem exact_common_offset_cancellation (x q e gain : Int) :
    gain*((q+e)-(x+e)) = gain*(q-x) := by
  have h : (q+e)-(x+e)=q-x := by omega
  rw [h]

theorem independent_error_adds_to_required_radius (u v rad : Int)
    (hl : -rad≤u-v) (hh : u+v≤rad) :
    -(rad-v)≤u ∧ u≤rad-v := by omega

-- D scales the offset to the units used by a,b. q is the change in y.
theorem same_second_report_under_common_offset (a b D r h y q : Int)
    (cross : b*q=(D-a)*h) :
    a*(r+h)+b*(y+q)-D*h = a*(r-h)+b*(y-q)+D*h := by
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul] at *
  omega

theorem product_gap_for_collision (r h y q : Int) :
    (r+h)*(y+q)-(r-h)*(y-q) = 2*(r*q)+2*(h*y) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  omega

-- Twice the product gap when r=1/2, |y|=1/4 and the signs agree.
theorem common_ambiguity_two_branches (h q eta limit : Int)
    (hh : 0≤h) (hq : 0≤q) (he : eta≤limit) (hit : h=eta ∨ q=limit) :
    eta≤h+2*q := by omega

theorem indistinguishability_forces_half_gap (t1 t2 out eps : Int)
    (h1 : t1-eps≤out) (h2 : out≤t2+eps) : t1-t2≤2*eps := by omega

theorem coordinate_box_inside_unit_disk : (3:Nat)^2+2^2 < 4^2 := by decide

#print axioms clipped_first_report_moves_by_at_most_eta
#print axioms route_error_adds_first_meter_radius
#print axioms difference_offset
#print axioms exact_common_offset_cancellation
#print axioms independent_error_adds_to_required_radius
#print axioms same_second_report_under_common_offset
#print axioms product_gap_for_collision
#print axioms common_ambiguity_two_branches
#print axioms indistinguishability_forces_half_gap
#print axioms coordinate_box_inside_unit_disk

end CommonOffset
