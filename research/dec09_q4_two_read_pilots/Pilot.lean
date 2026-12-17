import Std

namespace PilotChoice

def quotient (a b : Int) (p0 pa pb : Int) : Int :=
  (a-b)*p0 + b*pa - a*pb

theorem clockCancels (a b alpha theta p0 pa pb : Int) :
    quotient a b (p0+alpha) (pa+alpha+a*theta) (pb+alpha+b*theta) =
    quotient a b p0 pa pb := by
  unfold quotient
  simp only [Int.mul_add, Int.sub_mul, Int.mul_assoc]
  have he : b*(a*theta)=a*(b*theta) := by ac_rfl
  omega

theorem reconstructPrimitive (a b u v x y : Int)
    (cop : u*a+v*b=1) (compat : b*x=a*y) :
    a*(u*x+v*y)=x ∧ b*(u*x+v*y)=y := by
  constructor
  · calc
      a*(u*x+v*y) = (u*a)*x + v*(a*y) := by rw [Int.mul_add]; congr 1 <;> ac_rfl
      _ = (u*a+v*b)*x := by rw [←compat, Int.add_mul]; congr 1; ac_rfl
      _ = x := by simp [cop]
  · calc
      b*(u*x+v*y) = u*(b*x) + (v*b)*y := by rw [Int.mul_add]; congr 1 <;> ac_rfl
      _ = (u*a+v*b)*y := by rw [compat, Int.add_mul]; congr 1; ac_rfl
      _ = y := by simp [cop]

-- Units of pi/4, with phase read from the existing reference at k=0.
def twoPath (k : Int) : Int := if k % 2 = 0 then 0 else -1
def seen (echo : Bool) (slope k : Int) : Int :=
  ((if echo then twoPath k else 0) + slope*k) % 8

theorem eachPilotCanAlias :
    seen true (-1) (-1) = seen false 0 (-1) ∧
    seen true 1 1 = seen false 0 1 ∧
    seen true 0 2 = seen false 0 2 ∧
    seen true 0 12 = seen false 0 12 := by decide

theorem pairsHaveDifferentQuotients :
    quotient (-1) 1 (twoPath 0) (twoPath (-1)) (twoPath 1) % 8 = 6 ∧
    quotient 1 12 (twoPath 0) (twoPath 1) (twoPath 12) % 8 = 4 := by decide

theorem weightedNonOverlap {d r₁ r₂ x y : Int}
    (h : r₁+r₂<d) (hx : x≤r₁) (hy : d-r₂≤y) : x≠y := by omega

#print axioms clockCancels
#print axioms reconstructPrimitive
#print axioms eachPilotCanAlias
#print axioms pairsHaveDifferentQuotients
#print axioms weightedNonOverlap

end PilotChoice
