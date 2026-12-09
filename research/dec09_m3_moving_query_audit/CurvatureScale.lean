import Std
set_option autoImplicit false
namespace CurvatureScale

def f (a b c x : Int) : Int := a*x*x+b*x+c
theorem signedQuadraticRectangle (a b c x dx dy : Int) :
    f a b c (x+dx+dy)-f a b c (x+dx)-f a b c (x+dy)+f a b c x
      =2*a*dx*dy := by
  simp only [f, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [show a*(dx*(dy*2))=2*(a*(dx*dy)) by ac_rfl]
  omega

theorem rectangleScaledDown (lambda total side : Nat)
    (h : lambda*side≤total) (hlam : 1≤lambda) : side≤total := by
  have ho : side≤lambda*side := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right side hlam
  exact Nat.le_trans ho h

theorem simpleBipartiteDensity (i j e bound : Nat)
    (he : e≤i*j) (hb : e≤bound) :
    4*(e*e)≤bound*((i+j)*(i+j)) := by
  have hleft := Nat.mul_le_mul he hb
  have s : 4*(i*j)≤(i+j)*(i+j) := by
    by_cases hir : i≤j
    · obtain ⟨k,hj⟩ := Nat.exists_eq_add_of_le hir
      rw [hj]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [show i*(i*4)=4*(i*i) by ac_rfl, show i*(k*4)=4*(i*k) by ac_rfl]
      omega
    · have hji : j≤i := by omega
      obtain ⟨k,hi⟩ := Nat.exists_eq_add_of_le hji
      rw [hi]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [show j*(j*4)=4*(j*j) by ac_rfl, show j*(k*4)=4*(j*k) by ac_rfl]
      omega
  have a := Nat.mul_le_mul_left 4 hleft
  have b := Nat.mul_le_mul_left bound s
  exact Nat.le_trans (by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using a) b

def U (q t l p w : Int) : Int := (q-t)*l+t*p+q*w
def V (q d p w : Int) : Int := q*w+d*p
def Z (q t p w : Int) : Int := q*w+t*p

theorem middleSensor (q t d l p w : Int) :
    q*V q d p w-d*U q t l p w=q*(q-d)*w+d*(q-t)*(p-l) := by
  simp only [U,V,Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem middleTarget (q t l p w : Int) :
    q*Z q t p w-t*U q t l p w=q*(q-t)*w+t*(q-t)*(p-l) := by
  simp only [U,Z,Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem farDecodesWithNuisance (q t d l p w : Int) :
    V q d p w-U q t l p w= (t-q)*l+(d-t)*p := by
  simp only [U,V,Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.neg_mul]
  omega

theorem farTarget (q t l p w : Int) :
    Z q t p w-U q t l p w= -(q-t)*l := by
  simp only [U,Z,Int.mul_sub, Int.sub_mul,Int.neg_mul]
  omega

/-- After clearing the positive denominator for alpha=a/b:
    the affine-density ceiling wins at alpha>=1/2. -/
theorem curvatureCrossover (a b : Nat) :
    3*b≤2*(a+b) ↔ b≤2*a := by omega

#print axioms signedQuadraticRectangle
#print axioms rectangleScaledDown
#print axioms simpleBipartiteDensity
#print axioms middleSensor
#print axioms middleTarget
#print axioms farDecodesWithNuisance
#print axioms farTarget
#print axioms curvatureCrossover
end CurvatureScale
