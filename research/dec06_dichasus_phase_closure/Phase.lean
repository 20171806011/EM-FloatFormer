import Std
namespace Phase
def closure (left center right : Int) : Int := left + right - 2 * center

theorem equally_spaced_cancels (i stride a b : Int) :
    closure (a + b * (i-stride)) (a + b*i) (a + b*(i+stride)) = 0 := by
  simp only [closure, Int.mul_sub, Int.mul_add]
  omega

theorem preserves_closure (x y z i stride a b : Int) :
    closure (x + (a + b*(i-stride))) (y + (a + b*i)) (z + (a + b*(i+stride))) =
      closure x y z := by
  simp only [closure, Int.mul_sub, Int.mul_add]
  omega

#print axioms equally_spaced_cancels
#print axioms preserves_closure
end Phase
