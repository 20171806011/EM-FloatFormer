import Std
set_option autoImplicit false
namespace BalancedBridge

def power (a b : Int) := a*a+b*b

def port (D r k a b c d : Int) :=
  power (D*(a+c)+r*(a-c)-k*(b-d)) (D*(b+d)+r*(b-d)+k*(a-c))

theorem power_rotate (r k x y : Int) :
    power (r*x-k*y) (k*x+r*y) = power r k * power x y := by
  simp only [power,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem two_port_norm (u v x y : Int) :
    power (u+x) (v+y)+power (u-x) (v-y) = 2*(power u v+power x y) := by
  simp only [power,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  rw [show u*(u*2)=2*(u*u) by ac_rfl,
      show v*(v*2)=2*(v*v) by ac_rfl,
      show x*(x*2)=2*(x*x) by ac_rfl,
      show y*(y*2)=2*(y*y) by ac_rfl]
  omega

theorem sq_gap (a b : Int) : (a+b)*(a+b)-(a-b)*(a-b) = 4*(a*b) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_comm a b]
  omega

theorem shared_imag_cancel (D r k u v x y : Int) :
    (D*u-k*y)*(r*x)+(D*v+k*x)*(r*y) = (D*r)*(u*x+v*y) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem diff_dot (a b c d : Int) :
    (a+c)*(a-c)+(b+d)*(b-d) = power a b-power c d := by
  simp only [power,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem unbalanced_gap (D r k a b c d : Int) :
    port D r k a b c d-port D (-r) k a b c d =
      4*((D*r)*(power a b-power c d)) := by
  unfold port power
  rw [show D*(a+c)+r*(a-c)-k*(b-d) =
      (D*(a+c)-k*(b-d))+r*(a-c) by omega]
  rw [show D*(a+c)+(-r)*(a-c)-k*(b-d) =
      (D*(a+c)-k*(b-d))-r*(a-c) by simp [Int.neg_mul]; omega]
  rw [show D*(b+d)+r*(b-d)+k*(a-c) =
      (D*(b+d)+k*(a-c))+r*(b-d) by omega]
  rw [show D*(b+d)+(-r)*(b-d)+k*(a-c) =
      (D*(b+d)+k*(a-c))-r*(b-d) by simp [Int.neg_mul]; omega]
  have g1 := sq_gap (D*(a+c)-k*(b-d)) (r*(a-c))
  have g2 := sq_gap (D*(b+d)+k*(a-c)) (r*(b-d))
  have gs := shared_imag_cancel D r k (a+c) (b+d) (a-c) (b-d)
  rw [diff_dot] at gs
  simp only [power] at gs
  rw [← gs]
  simp only [Int.mul_add 4]
  omega

theorem balanced_invisible (D r k a b c d : Int) (h : power a b = power c d) :
    port D r k a b c d = port D (-r) k a b c d := by
  have g := unbalanced_gap D r k a b c d
  simp [h] at g
  omega

theorem overlap_at_equality (lo hi e : Int) (h : lo ≤ hi) :
    (∃ y : Int, lo-e ≤ y ∧ y ≤ lo+e ∧ hi-e ≤ y ∧ y ≤ hi+e) ↔ hi-lo ≤ 2*e := by
  constructor
  · rintro ⟨y,h0,h1,h2,h3⟩
    omega
  · intro hsep
    exact ⟨hi-e,by omega,by omega,by omega,by omega⟩

theorem rational_worlds : ∀ s : Fin 2,
    let r : Int := if s = 0 then 3 else -3
    power r 4 = 25 ∧ port 5 r 4 2 0 2 0 = 400 ∧
    port 5 r 4 2 0 0 2 = 720 ∧
    (400-port 5 r 4 1 0 2 0 > 150 ↔ s = 0) ∧
    (400-port 5 r 4 2 0 1 0 > 150 ↔ s = 1) := by decide

theorem rational_power_margin :
    port 5 3 4 4 0 3 0 - port 5 (-3) 4 4 0 3 0 = 420 := by decide

#print axioms power_rotate
#print axioms two_port_norm
#print axioms sq_gap
#print axioms shared_imag_cancel
#print axioms diff_dot
#print axioms unbalanced_gap
#print axioms balanced_invisible
#print axioms overlap_at_equality
#print axioms rational_worlds
#print axioms rational_power_margin
end BalancedBridge
