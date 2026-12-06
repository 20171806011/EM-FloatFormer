import Std
namespace PairCertificate

-- The direct size inequality once the reverse-triangle hypotheses are supplied.
theorem diskUpperFromBounds (ax bx zx residual radius : Int)
    (triangle : ax ≤ residual + zx) (contraction : zx ≤ bx)
    (cauchy : residual ≤ radius) :
    ax - bx ≤ radius := by omega

structure Term where
  low : Int
  actual : Int
  high : Int

def intervalSum (ls : List Term) : Term :=
  ls.foldr (fun a b => ⟨a.low+b.low,a.actual+b.actual,a.high+b.high⟩) ⟨0,0,0⟩

theorem sumBounds (ls : List Term)
    (h : ∀ a ∈ ls, a.low ≤ a.actual ∧ a.actual ≤ a.high) :
    (intervalSum ls).low ≤ (intervalSum ls).actual ∧
      (intervalSum ls).actual ≤ (intervalSum ls).high := by
  induction ls with
  | nil => decide
  | cons a tail ih =>
    obtain ⟨al,ah⟩ := h a (by simp)
    obtain ⟨tl,th⟩ := ih (by
      intro v hv
      exact h v (by simp [hv]))
    simp only [intervalSum, List.foldr] at *
    omega

theorem oneReadShrinks (low high a b v : Int)
    (newLow : Int) (newHigh : Int)
    (l : newLow = low + a + v) (u : newHigh = high - b + v) :
    (high-low) - (newHigh-newLow) = a+b := by omega

theorem certifyPositive (lower margin : Int)
    (pos : 0 < lower) (l : lower ≤ margin) :
    0 < margin := by omega

theorem certifyNegative (upper margin : Int)
    (neg : upper < 0) (u : margin ≤ upper) :
    margin < 0 := by omega

theorem phaseDuplicateSquared (x y : Int) :
    x*x + y*y = (-y)*(-y) + x*x := by
  rw [Int.neg_mul_neg, Int.add_comm]

#print axioms diskUpperFromBounds
#print axioms sumBounds
#print axioms oneReadShrinks
#print axioms certifyPositive
#print axioms certifyNegative
#print axioms phaseDuplicateSquared
end PairCertificate
