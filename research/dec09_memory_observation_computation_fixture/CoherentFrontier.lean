import Std
set_option autoImplicit false

namespace CoherentFrontier

theorem cross_identity (a b : Int) :
    (a+b)*(a+b)-(a-b)*(a-b)=4*(a*b) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul]
  rw [Int.mul_comm b a]
  omega

theorem signed_hybrid (a b s : Int) :
    (a+s*b)*(a+s*b)-(a-s*b)*(a-s*b)=4*(a*(s*b)) :=
  cross_identity a (s*b)

theorem diagonal_split (a b : Int) :
    (a+b)*(a+b)+(a-b)*(a-b)=2*(a*a)+2*(b*b) := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul]
  rw [Int.mul_comm b a]
  omega

theorem one_small_eigendirection (u v : Int) :
    (u+v)*(u+v)≤u*u+v*v ∨ (u-v)*(u-v)≤u*u+v*v := by
  have h := diagonal_split u v
  omega

theorem one_large_coordinate (u v : Int) :
    u*u+v*v≤2*(u*u) ∨ u*u+v*v≤2*(v*v) := by omega

def accuracy (p t e : Int) : Prop := t-e≤p ∧ p≤t+e

theorem common_score_necessary (p x y e : Int)
    (hx : accuracy p x e) (hy : accuracy p y e) : y-x≤2*e ∧ x-y≤2*e := by
  unfold accuracy at *
  omega

theorem affine_symmetric_corner_floor (c q t m e : Int)
    (h1 : accuracy (c+q) t e) (h2 : accuracy (c-q) t e)
    (h3 : accuracy (c+m) (-t) e) (h4 : accuracy (c-m) (-t) e) :
    t ≤ e := by
  unfold accuracy at *
  omega

theorem rotated_power_midpoint (a b r : Int) (hd : a*a+b*b ≤ r) :
    accuracy (3*((a+b)*(a+b))-2*r) (8*(a*b))
      (2*r-(a+b)*(a+b)) := by
  have h1 := diagonal_split a b
  have h2 : 0 ≤ (a-b)*(a-b) := by
    by_cases h : 0 ≤ a-b
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h3 := cross_identity a b
  unfold accuracy
  omega

theorem fixed_circle_one_read (a b r : Int) (h : a*a+b*b=r) :
    (a+b)*(a+b)-r=2*(a*b) := by
  simp only [Int.mul_add,Int.add_mul,Int.mul_comm b a]
  omega

theorem product_noise_expansion (a b p q : Int) :
    (a+p)*(b+q)-a*b=a*q+p*b+p*q := by
  simp only [Int.mul_add, Int.add_mul]
  omega

def losesOldPair (mask : Nat) : Bool :=
  (List.range 4).any (fun i => ((List.range 4).any fun j =>
    i != j && (mask.testBit i == mask.testBit j)))

theorem two_old_bits_needed : (List.range 16).all losesOldPair = true := by decide

theorem noise_margin_in_256ths : (3:Nat)*8 + 1 < 32 := by decide

#print axioms signed_hybrid
#print axioms diagonal_split
#print axioms one_small_eigendirection
#print axioms one_large_coordinate
#print axioms common_score_necessary
#print axioms affine_symmetric_corner_floor
#print axioms rotated_power_midpoint
#print axioms fixed_circle_one_read
#print axioms product_noise_expansion
#print axioms two_old_bits_needed
#print axioms noise_margin_in_256ths

end CoherentFrontier
