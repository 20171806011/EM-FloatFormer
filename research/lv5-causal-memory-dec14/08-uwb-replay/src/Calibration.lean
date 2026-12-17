import Std

/-! Integer arithmetic for the two-by-two equal-survey crossover.
    No theorem here verifies the data, the source instrument or the executable. -/
namespace UwbCross

def crossed (f : Int → Int → Int) (x u c v : Int) : Int :=
  f x v + f u c - f x c - f u v

def loss (y z : Int) : Int :=
  min 1000 (if z ≤ y then y-z else z-y)

def gap (x u c v y : Int) : Int :=
  crossed (fun s t => loss y (s+t)) x u c v

theorem independentContributions (f g : Int → Int) (x u c v : Int) :
    crossed (fun s t => f s + g t) x u c v = 0 := by
  simp only [crossed]
  omega

theorem twoSidedSignal (f : Int → Int → Int) (x u c v : Int)
    (h : crossed f x u c v ≠ 0) : x ≠ u ∧ c ≠ v := by
  unfold crossed at *
  constructor
  · intro eq; subst u; omega
  · intro eq; subst v; omega

theorem swapSign (f : Int → Int → Int) (x u c v : Int) :
    crossed f x u v c = -(crossed f x u c v) := by
  unfold crossed
  omega

theorem squaredGap (x u c v y : Int) :
    crossed (fun s t => (s+t-y)^2) x u c v = -2*(x-u)*(c-v) := by
  unfold crossed
  grind

theorem affineSegment (x u c v y : Int)
    (a : y ≤ x+c ∧ x+c ≤ y+1000) (b : y ≤ x+v ∧ x+v ≤ y+1000)
    (d : y ≤ u+c ∧ u+c ≤ y+1000) (e : y ≤ u+v ∧ u+v ≤ y+1000) :
    gap x u c v y = 0 := by
  have t : ∀ z : Int, y ≤ z ∧ z ≤ y+1000 → loss y z = z-y := by
    intro z h; unfold loss; split <;> omega
  simp only [gap, crossed]
  rw [t _ a, t _ b, t _ d, t _ e]
  omega

theorem farTruth (x u c v y : Int)
    (a : x+c ≤ y-1000) (b : x+v ≤ y-1000)
    (d : u+c ≤ y-1000) (e : u+v ≤ y-1000) :
    gap x u c v y = 0 := by
  have t : ∀ z : Int, z ≤ y-1000 → loss y z = 1000 := by
    intro z h; unfold loss; split <;> omega
  simp only [gap, crossed]
  rw [t _ a, t _ b, t _ d, t _ e]
  decide

theorem clippedTruthMatters :
    gap 2000 6000 2000 (-2000) 4000 = 2000 ∧
    gap 2000 6000 2000 (-2000) 12000 = 0 ∧
    gap 2000 6000 2000 (-2000) 8000 = -1000 := by
  decide

#print axioms independentContributions
#print axioms twoSidedSignal
#print axioms swapSign
#print axioms squaredGap
#print axioms affineSegment
#print axioms farTruth
#print axioms clippedTruthMatters
end UwbCross

