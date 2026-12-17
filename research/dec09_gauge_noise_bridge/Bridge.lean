import Std

namespace CircularBridge

-- Any positive integer period can represent an exactly scaled phase chart.
theorem uniqueLift {x y m period : Int} (hp : 0 < period)
    (hspan1 : y - x < period) (hspan2 : x - y < period)
    (hy : y = x + m * period) : x = y := by
  by_cases h : m = 0
  · simpa [h] using hy.symm
  by_cases hh : m > 0
  · have hm : 1 ≤ m := by omega
    have he := Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hp)
    simp only [Int.one_mul] at he
    omega
  · have hm : m ≤ -1 := by omega
    have he := Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hp)
    simp only [Int.neg_mul, Int.one_mul] at he
    omega

-- Endpoint inequalities for a half difference of two feasible states.
theorem endpointSlopeNumerator {a b d eta : Int}
    (hl : -eta ≤ a) (hu : a ≤ eta)
    (hrl : -eta ≤ a + d*b) (hru : a + d*b ≤ eta) :
    -(2*eta) ≤ d*b ∧ d*b ≤ 2*eta := by omega

-- The extrapolation penalty is distance from the nearer endpoint times slope.
theorem rightExtrapolation {a b d n eta s : Int}
    (hn : 0 ≤ n) (hsl : -s ≤ b) (hsu : b ≤ s)
    (hl : -eta ≤ a+d*b) (hu : a+d*b ≤ eta) :
    -(eta+n*s) ≤ a+(d+n)*b ∧ a+(d+n)*b ≤ eta+n*s := by
  have e0 := Int.mul_le_mul_of_nonneg_left hsl hn
  have e1 := Int.mul_le_mul_of_nonneg_left hsu hn
  simp only [Int.mul_neg] at e0
  rw [Int.add_mul]
  omega

-- The endpoint-bound geometry has an explicit extremizer.
theorem sharpRightWitness (d n eta s : Int)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (hc : d*s ≤ 2*eta) :
    let a := eta - d*s
    (-eta ≤ a ∧ a ≤ eta) ∧
    (a+d*s = eta) ∧
    (a+(d+n)*s = eta+n*s) := by
  dsimp
  have he := Int.mul_nonneg hd hs
  rw [Int.add_mul]
  omega

def circ32 (x y : Int) : Int := min ((x-y) % 32) ((y-x) % 32)

-- Phase units are π/16: the slope prior is ±7 and pilot error ±1.
-- Two indistinguishable width-two bridges at the same boundary observation.
theorem wideAlias /- actual phase = a + k*b -/ :
    let a := (1 : Int); let b := (7 : Int)
    circ32 a 0 = 1 ∧ circ32 (-a) 0 = 1 ∧
    circ32 (a+2*b) 16 = 1 ∧ circ32 (-a-2*b) 16 = 1 ∧
    circ32 (a+b) (-a-b) = 16 := by decide

theorem adjacentUpperForCase {a b : Int}
    (hl : -1 ≤ a) (hu : a ≤ 1)
    (h1 : -1 ≤ a+b) (h2 : a+b ≤ 1) :
    -3 ≤ a+2*b ∧ a+2*b ≤ 3 := by omega

#print axioms uniqueLift
#print axioms endpointSlopeNumerator
#print axioms rightExtrapolation
#print axioms sharpRightWitness
#print axioms wideAlias
#print axioms adjacentUpperForCase

end CircularBridge
