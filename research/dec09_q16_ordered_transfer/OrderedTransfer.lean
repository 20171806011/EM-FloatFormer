import Std

namespace OrderedTransfer

abbrev G := Int × Int
def re (a : Int) : G := (a,0)
def im (a : Int) : G := (0,a)
def conj (z : G) : G := (z.1,-z.2)
def plus (x y : G) : G := (x.1+y.1,x.2+y.2)
def times (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def power (x : G) : Int := x.1*x.1+x.2*x.2

abbrev Field := G × G
def retarder (u : Field) : Field := (u.1,times (im 1) u.2)
def rotator (u : Field) : Field := (times (re (-1)) u.2,u.1)
def linear (a b : Int) (u : Field) : G := plus (times (re a) u.1) (times (re b) u.2)
def handedNum (u : Field) : Int := (times (conj u.1) u.2).2
def energy (u : Field) : Int := power u.1 + power u.2

theorem crossed_orders_phase_times_conjugate (x y : Int) :
    let v := rotator (retarder (re x,re y))
    retarder (rotator (re x,re y)) =
      (times (im 1) (conj v.1), times (im 1) (conj v.2)) := by
  simp [retarder,rotator,re,im,times,conj,Int.mul_neg,Int.neg_mul]

theorem all_linear_crossed_powers_match (x y a b : Int) :
    power (linear a b (rotator (retarder (re x,re y)))) =
      power (linear a b (retarder (rotator (re x,re y)))) := by
  simp [power,linear,retarder,rotator,re,im,times,plus,Int.mul_neg,Int.neg_mul,
        Int.neg_mul_neg,Int.add_comm]

theorem opposite_handed_numerators (x y : Int) :
    handedNum (rotator (retarder (re x,re y))) = x*y ∧
    handedNum (retarder (rotator (re x,re y))) = -(x*y) := by
  simp [handedNum,rotator,retarder,times,conj,re,im,Int.mul_neg,Int.neg_mul,Int.mul_comm]

theorem balanced_line_makes_pure_opposites :
    let v := rotator (retarder (re 1,re 1))
    let w := retarder (rotator (re 1,re 1))
    handedNum v+handedNum v=energy v ∧
    handedNum w+handedNum w= -energy w := by decide

def quad (a b c x : Int) : Int := a*x*x+b*x+c

theorem quad_diff (a b c x y : Int) :
    quad a b c x - quad a b c y = (x-y)*(a*(x+y)+b) := by
  unfold quad
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem quadratic_three_distinct_roots (a b c x y z : Int)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : quad a b c x = 0) (hy : quad a b c y = 0) (hz : quad a b c z = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have hxy : (x-y)*(a*(x+y)+b)=0 := by rw [← quad_diff, hx, hy]; decide
  have hxz : (x-z)*(a*(x+z)+b)=0 := by rw [← quad_diff, hx, hz]; decide
  have u := (Int.mul_eq_zero.mp hxy).resolve_left (by omega)
  have v := (Int.mul_eq_zero.mp hxz).resolve_left (by omega)
  have w : a*(y-z)=0 := by
    simp only [Int.mul_add] at u v
    rw [Int.mul_sub]
    omega
  have az := (Int.mul_eq_zero.mp w).resolve_right (by omega)
  simp [az] at u
  simp [az,u,quad] at hx
  exact ⟨az,u,hx⟩

theorem fourth_ray_mixed_matching_polynomial (a c k r s t : Int)
    (ha : k*a+a= -(k*r+k*s)) (hc : c= -(k*r*s)) :
    k*t*t+(k*a+a)*t-c = k*(t-r)*(t-s) := by
  rw [ha,hc]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem involutive_cross_ratio_map (a c : Int) :
    (a*a+c, a+(-a), c*a+(-a)*c, c+(-a)*(-a)) =
      (a*a+c, 0,0,a*a+c) := by
  simp [Int.neg_mul,Int.mul_neg,Int.neg_mul_neg,Int.mul_comm] <;> omega

theorem stokes_reflection_discrete (c d : Int) (h : c*c=d*d) :
    c=d ∨ c= -d := by
  have w : (c-d)*(c+d)=0 := by
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_comm]
    omega
  rcases Int.mul_eq_zero.mp w with x|x
  · left; omega
  · right; omega

theorem stokes_sphere_integer (a b c d : Int) :
    let u := a*a+b*b
    let v := c*c+d*d
    let x := a*c+b*d
    let y := a*d-b*c
    (u+v)*(u+v) =
      (u-v)*(u-v)+(x+x)*(x+x)+(y+y)*(y+y) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem normalized_loss_sign_requires_strict_separation
    (n e : Int) (hn : 0 ≤ n) (he : 0 ≤ e) :
    (∃ y : Int, 0-e ≤ y ∧ y ≤ e ∧ n-e ≤ y ∧ y ≤ n+e) ↔ n ≤ e+e := by
  constructor
  · intro h; obtain ⟨y,hy1,hy2,hy3,hy4⟩ := h; omega
  · intro h; exact ⟨e, by omega, by omega, by omega, by omega⟩

end OrderedTransfer

#print axioms OrderedTransfer.crossed_orders_phase_times_conjugate
#print axioms OrderedTransfer.all_linear_crossed_powers_match
#print axioms OrderedTransfer.opposite_handed_numerators
#print axioms OrderedTransfer.balanced_line_makes_pure_opposites
#print axioms OrderedTransfer.quad_diff
#print axioms OrderedTransfer.quadratic_three_distinct_roots
#print axioms OrderedTransfer.fourth_ray_mixed_matching_polynomial
#print axioms OrderedTransfer.involutive_cross_ratio_map
#print axioms OrderedTransfer.stokes_reflection_discrete
#print axioms OrderedTransfer.stokes_sphere_integer
#print axioms OrderedTransfer.normalized_loss_sign_requires_strict_separation
