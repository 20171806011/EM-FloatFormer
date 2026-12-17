import Std
set_option autoImplicit false
namespace PolarizationConditioning

def sq (x : Int) := x*x

theorem squareNonnegative (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem threeProductBound (x y z : Int) :
    x*y + y*z + z*x ≤ sq x + sq y + sq z := by
  have ha := squareNonnegative (x-y)
  have hb := squareNonnegative (y-z)
  have hc := squareNonnegative (z-x)
  simp [sq, Int.sub_mul, Int.mul_sub, Int.mul_comm] at ha hb hc ⊢
  omega

theorem harmonicClearedDenominator (x y z : Int) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    9*(x*y*z) ≤ (x+y+z)*(x*y+y*z+z*x) := by
  have ha := Int.mul_nonneg hx (squareNonnegative (y-z))
  have hb := Int.mul_nonneg hy (squareNonnegative (z-x))
  have hc := Int.mul_nonneg hz (squareNonnegative (x-y))
  simp only [sq, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm] at ha hb hc ⊢
  have hnine : x*(y*(z*9)) = 9*(x*(y*z)) := by ac_rfl
  omega

abbrev Vec3 := Int × Int × Int

def add (a b : Vec3) : Vec3 :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)
def sub (a b : Vec3) : Vec3 :=
  (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)
def normSq (u : Vec3) : Int := sq u.1 + sq u.2.1 + sq u.2.2

theorem blochDistanceEnergy (a b c : Vec3) :
    normSq (sub a b) + normSq (sub b c) + normSq (sub c a) + normSq (add (add a b) c)
      = 3*(normSq a + normSq b + normSq c) := by
  simp [normSq, add, sub, sq, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_comm]
  omega

theorem threeUnitBlochDistanceBound (a b c : Vec3) (R : Int)
    (ha : normSq a = R) (hb : normSq b = R) (hc : normSq c = R) :
    normSq (sub a b) + normSq (sub b c) + normSq (sub c a) ≤ 9*R := by
  have hi := blochDistanceEnergy a b c
  let hsum := add (add a b) c
  have h₁ := squareNonnegative hsum.1
  have h₂ := squareNonnegative hsum.2.1
  have h₃ := squareNonnegative hsum.2.2
  have hn : 0 ≤ normSq hsum := by
    unfold normSq
    omega
  change 0≤normSq (add (add a b) c) at hn
  omega

def quad (a b c x y : Int) := a*x*x+b*x*y+c*y*y

theorem binaryQuadraticInterpolation (a b c s t x y : Int) :
    s*t*quad a b c x y =
      (s*t*x*x-s*s*x*y)*quad a b c 1 0 +
      (s*t*y*y-t*t*x*y)*quad a b c 0 1 +
      (x*y)*quad a b c s t := by
  simp [quad, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

abbrev Vec2 := Int × Int
def shear (s : Int) (u : Vec2) : Vec2 := (u.1+s*u.2,u.2)
def determinant (u v : Vec2) := u.1*v.2-u.2*v.1

theorem shearRaysQuadraticDifference (s t x y : Int) :
    determinant (shear s (x,y)) (shear t (x,y)) = (s-t)*y*y := by
  simp [determinant, shear, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  omega

theorem fixedAnalyzerSymmetricShears (c : Int) :
    sq (1+c) - sq (1-c) = 4*c := by
  simp [sq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_comm]
  omega

theorem fixedAnalyzerGapEnclosure (c r : Int) (hc : 0≤c) (hu : c≤r) :
    c*(sq r+sq c) ≤ 2*c*sq r := by
  have hr : 0≤r := by omega
  have h' := Int.mul_le_mul hu hu hc hr
  unfold sq at *
  rw [Int.mul_add]
  have hh:=Int.mul_le_mul_of_nonneg_left h' hc
  rw [Int.mul_assoc 2 c (r*r)]
  omega

#print axioms squareNonnegative
#print axioms threeProductBound
#print axioms harmonicClearedDenominator
#print axioms blochDistanceEnergy
#print axioms threeUnitBlochDistanceBound
#print axioms binaryQuadraticInterpolation
#print axioms shearRaysQuadraticDifference
#print axioms fixedAnalyzerSymmetricShears
#print axioms fixedAnalyzerGapEnclosure
end PolarizationConditioning
