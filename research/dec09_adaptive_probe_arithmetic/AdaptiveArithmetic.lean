import Std
set_option autoImplicit false

namespace AdaptiveArithmetic

def bound (v e : Int) : Prop := -e ≤ v ∧ v ≤ e

theorem endpoints_force_intercept_and_slope (r z e : Int)
    (h1 : bound (r+z) e) (h2 : bound (r-z) e) : bound r e ∧ bound z e := by
  unfold bound at *
  omega

theorem squared_residual_identity (u v : Int) :
    u*u-v*v=(u+v)*(u+v)-2*((u+v)*v) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm v u,Int.mul_sub,Int.sub_mul]
  omega

theorem bounded_circle_residual (x p q u g : Int) (circle : p*p+q*q=g*g) :
    (x*x)*(x*x)+u*u-(x*x)*(g*g) =
    (x*x)*(x*x-q*q)+(u+x*p)*(u+x*p)-2*((u+x*p)*(x*p)) := by
  rw [← circle, Int.mul_add, Int.mul_sub]
  have hk := squared_residual_identity u (x*p)
  -- Gather the square of the scaled first component.
  have h : (x*p)*(x*p) = (x*x)*(p*p) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h] at hk
  omega

theorem scaled_even_polynomial (x a b c : Int) :
    ((x*x)*(x*x)+a*(x*x)+b*x+c) +
      (((-x)*(-x))*((-x)*(-x))+a*((-x)*(-x))+b*(-x)+c)
     = 2*((x*x)*(x*x)+a*(x*x)+c) := by
  simp only [Int.neg_mul,Int.mul_neg, Int.neg_neg]
  omega

theorem six_sample_quartic_residual (a b : Int) :
    5*(1*1+a*1+b)-8*(4*4+a*4+b)+3*(9*9+a*9+b)=120 := by omega

theorem six_sample_guard_nonzero (p q r e : Int)
    (hp : bound p e) (hq : bound q e) (hr : bound r e)
    (h : 5*p-8*q+3*r=120) : 120≤16*e := by
  unfold bound at *
  omega

theorem common_gain_identity (g p z : Int) (h : p*p+z*z=g*g) :
    (g-p)*(g+p)=z*z := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm p g]
  omega

theorem fixed_affine_update_terms (x y g p z : Int) :
    (p*x+z*y)-g*x = (p-g)*x+z*y := by
  rw [Int.sub_mul]
  omega

#print axioms endpoints_force_intercept_and_slope
#print axioms squared_residual_identity
#print axioms bounded_circle_residual
#print axioms scaled_even_polynomial
#print axioms six_sample_quartic_residual
#print axioms six_sample_guard_nonzero
#print axioms common_gain_identity
#print axioms fixed_affine_update_terms

end AdaptiveArithmetic
