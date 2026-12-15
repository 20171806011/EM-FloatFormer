import Std

/- Finite exact algebra of the shared-seed minimax solution. Continuum
   integrals, duality, and the statistical model are proved in PROOF.md. -/
namespace PublicSeedTwoLabels

def pos (x : Int) : Int := max 0 x

def square (x : Int) : Int := x*x

theorem squareNonneg (x : Int) : 0 ≤ square x := by
  unfold square
  rw [← Int.natAbs_mul_self]
  omega

/- z is twice the normalized test threshold; t is the cut. -/
theorem hingeKernel (z t : Int) (ht : 0 ≤ t) :
    z*z - 4*t*pos (z-t) = min (square z) (square (z-2*t)) := by
  by_cases h : z ≤ t
  · have h' : z-t ≤ 0 := by omega
    have hn : 0 ≤ 4*t*(t-z) := Int.mul_nonneg (by omega) (by omega)
    have hr : square z ≤ square (z-2*t) := by unfold square; grind
    have hp : pos (z-t) = 0 := by unfold pos; omega
    have hm : min (square z) (square (z-2*t)) = square z := by omega
    rw [hm, hp]
    simp [square]
  · have h' : 0 ≤ z-t := by omega
    have hn : 0 ≤ 4*t*(z-t) := Int.mul_nonneg (by omega) h'
    have hr : square (z-2*t) ≤ square z := by unfold square; grind
    have hp : pos (z-t) = z-t := by unfold pos; omega
    have hm : min (square z) (square (z-2*t)) = square (z-2*t) := by omega
    rw [hm, hp]
    unfold square
    grind

theorem plateauCancellation (N m v A Q : Int)
    (h : v*A = v*v - (2*N-m)*v + Q) :
    (N-v)*(m-N+v) + v*A = N*(m-N)+Q := by grind

theorem lastTailSquare (N m b v : Int) (h : 2*N-m = 2*b) :
    (N-b)*(m-N+b) - (N-v)*(m-N+v) = square (v-b) := by
  unfold square
  grind

def quad (s d z : Int) : Int := z*z + s*z + d

theorem chordIdentity (s d u z v : Int) :
    (v-z)*quad s d u + (z-u)*quad s d v -
      (v-u)*quad s d z = (v-u)*((z-u)*(v-z)) := by
  unfold quad
  grind

theorem finiteSeedChord {s d u z v h : Int} (uv : u < v)
    (uz : u ≤ z) (zv : z ≤ v) (ul : quad s d u ≤ h) (vl : quad s d v ≤ h) :
    (z-u)*(v-z) ≤ h-quad s d z := by
  have hu : 0 ≤ (v-z)*(h-quad s d u) :=
    Int.mul_nonneg (by omega) (by omega)
  have hv : 0 ≤ (z-u)*(h-quad s d v) :=
    Int.mul_nonneg (by omega) (by omega)
  have ident := chordIdentity s d u z v
  have w : (v-u)*((z-u)*(v-z)) ≤ (v-u)*(h-quad s d z) := by grind
  exact Int.le_of_mul_le_mul_left w (by omega)

theorem symmetricPairRiskSquare (n u : Int) :
    5*(n*n - 4*n*u + 5*u*u)-n*n = square (5*u-2*n) := by
  unfold square
  grind

theorem symmetricPairRiskLower (n u : Int) :
    n*n ≤ 5*(n*n - 4*n*u + 5*u*u) := by
  have h := symmetricPairRiskSquare n u
  have hp := squareNonneg (5*u-2*n)
  omega

theorem symmetricSlopeBudgets (N t : Int) :
    t+(N-t) = N ∧ (N-t)+(N-(N-t)) = N := by omega

theorem cubicTangent (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*y*y*x - 2*y*y*y ≤ x*x*x := by
  have a : 0 ≤ x+2*y := by omega
  have hp := Int.mul_nonneg (squareNonneg (x-y)) a
  unfold square at hp
  grind

#print axioms squareNonneg
#print axioms hingeKernel
#print axioms plateauCancellation
#print axioms lastTailSquare
#print axioms chordIdentity
#print axioms finiteSeedChord
#print axioms symmetricPairRiskSquare
#print axioms symmetricPairRiskLower
#print axioms symmetricSlopeBudgets
#print axioms cubicTangent
end PublicSeedTwoLabels
