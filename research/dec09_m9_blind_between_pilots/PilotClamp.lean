import Std
set_option autoImplicit false

namespace PilotClamp

theorem move_coeff (a b c : Int) : a*(b*c) = c*(a*b) := by ac_rfl

def leftDouble (a p l : Int) := a*a - 2*(a-p)*(a-p) + 2*(a-p-l)*(a-p-l)

theorem left_closure (a p l : Int) :
    leftDouble a p l = a*a - 2*l*(2*a-2*p-l) := by
  unfold leftDouble
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  simp only [show (2:Int)*2=4 by decide]
  rw [move_coeff a l 4,move_coeff p l 4,move_coeff a l 2,move_coeff p l 2]
  omega

theorem left_derivative (a p l : Int) :
    a - 2*(a-p) + 2*(a-p-l) = a - 2*l := by omega

theorem left_peak (x p : Int) :
    x*x - 2*(x-p)*(x-p) = 2*p*p - (x-2*p)*(x-2*p) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  simp only [show (2:Int)*2=4 by decide]
  rw [move_coeff p p 2,move_coeff p p 4,move_coeff x x 2]
  omega

def rightDouble (x s d : Int) := 2*s*x+x*x-2*(x-d)*(x-d)

theorem right_peak (x s d : Int) :
    rightDouble x s d = s*s+4*s*d+2*d*d - (x-s-2*d)*(x-s-2*d) := by
  unfold rightDouble
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  simp only [show (2:Int)*2=4 by decide]
  rw [move_coeff s d 4,move_coeff d d 2,move_coeff s d 2,move_coeff d d 4,
    move_coeff x s 2,move_coeff x x 2]
  omega

theorem slope_gain (c m p : Int) (h : m ≤ c) (hp : 0 ≤ p) :
    2*m*p-p*p ≤ 2*c*p-p*p := by
  have hz := Int.mul_nonneg (a := 2*(c-m)) (b := p) (by omega) hp
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc] at hz
  rw [Int.mul_assoc 2 m p,Int.mul_assoc 2 c p]
  omega

theorem no_positive_write (m p : Int) (hm : m ≤ 0) (hp : 0 < p) :
    2*m*p-p*p < 0 := by
  have h1 := Int.mul_nonpos_of_nonpos_of_nonneg (a := 2*m) (b := p) (by omega) (by omega)
  have h2 := Int.mul_pos hp hp
  omega

theorem safe_midpoint_guard (m p : Int) (hp : 0 < p) (hm : p < 2*m) :
    0 < 2*m*p-p*p := by
  have h := Int.mul_pos (a := 2*m-p) (b := p) (by omega) hp
  simp only [Int.sub_mul, Int.mul_assoc] at h
  rw [Int.mul_assoc 2 m p]
  omega

-- Fractional comparisons, cleared by their positive denominators.
theorem rational_gate_fixture :
    (7:Nat)^2 < 2*5^2 ∧ (33:Nat)^2*36 < 200^2 ∧
    (9:Nat)^2*36 < 20^2*8 ∧ (169:Nat)*36 > 6016 := by decide

-- The quadratic-field critical a=(1+2√2)/7.
-- Compare a to 11/20 using  (57/40)² > 2, no approximation.
theorem critical_site_before_test_site :
    (57:Nat)^2 > 2*40^2 := by decide

-- Exact identity for monotonicity of the long-left stencil (after clearing
-- denominators). Actual derivative and calculus remain written.
theorem site_difference_identity (a b : Int) :
    8*b*(1+a) - (1+b)*(1+b)*(1+a) -
      (8*a*(1+b) - (1+a)*(1+a)*(1+b)) =
    (b-a)*(8-(1+a)*(1+b)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm, Int.mul_one, Int.one_mul]
  omega

#print axioms left_closure
#print axioms left_derivative
#print axioms left_peak
#print axioms right_peak
#print axioms slope_gain
#print axioms no_positive_write
#print axioms safe_midpoint_guard
#print axioms rational_gate_fixture
#print axioms critical_site_before_test_site
#print axioms site_difference_identity
end PilotClamp
