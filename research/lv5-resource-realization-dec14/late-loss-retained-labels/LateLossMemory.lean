import Std

/- Exact finite algebraic and combinatorial spine. The ordered-quantile,
   real integration, optimization, and LP reductions in PROOF.md are written. -/
namespace LateLossMemory

def pos (x : Int) : Int := max 0 x

theorem posNonneg (x : Int) : 0 ≤ pos x := by
  unfold pos
  omega

theorem posSubadd (x y : Int) : pos (x+y) ≤ pos x + pos y := by
  unfold pos
  omega

/- A is the unnormalized expected positive part of the raw signal.
   x is its signed first moment about the proposed threshold. -/
def gap (A x : Int) : Int := A - pos x

theorem gapNonneg {A x : Int} (ha : 0 ≤ A) (hx : x ≤ A) : 0 ≤ gap A x := by
  unfold gap pos
  omega

theorem gapSuperadd (A B x y : Int) :
    gap A x + gap B y ≤ gap (A+B) (x+y) := by
  unfold gap
  have h := posSubadd x y
  omega

theorem gapInclusion {A B x y : Int} (h : 0 ≤ gap B y) :
    gap A x ≤ gap (A+B) (x+y) := by
  have h' := gapSuperadd A B x y
  omega

theorem balanceHalf (r l : Int) (h : r-l = 0) : 2*r = r+l := by omega

theorem squareNonneg (x : Int) : 0 ≤ x*x := by
  rw [← Int.natAbs_mul_self]
  omega

/- Integer weights can be obtained by clearing the denominator of all label
   probabilities. S is total mass and C the sum of cubed masses. -/
inductive WeightScan : Nat → Int → Int → Prop
  | nil : WeightScan 0 0 0
  | push {n : Nat} {S C w : Int} (s : WeightScan n S C) (hw : 0 ≤ w) :
      WeightScan (n+1) (S+w) (C+w*w*w)

theorem cubeWitness {n : Nat} {S C : Int} (scan : WeightScan n S C)
    (r k : Int) (hr : 0 ≤ r) (hk : 0 ≤ k) :
    0 ≤ r*r*r*C - 3*r*k*k*S + 2*k*k*k*(n : Int) := by
  induction scan with
  | nil => simp
  | @push n S C w _ hw ih =>
    have hn : 0 ≤ r*w+2*k := by
      have h := Int.mul_nonneg hr hw
      omega
    have hp := Int.mul_nonneg (squareNonneg (r*w-k)) hn
    have z := Int.add_nonneg ih hp
    rw [Int.natCast_succ]
    grind

theorem cubeBudget {n : Nat} {S C : Int} (scan : WeightScan n S C)
    (hn : 0 < (n : Int)) (hS : 0 ≤ S) :
    S*S*S ≤ (n : Int)*(n : Int)*C := by
  have h := cubeWitness scan (n : Int) S (Int.le_of_lt hn) hS
  have hp : (n : Int)*(S*S*S) ≤ (n : Int)*((n : Int)*(n : Int)*C) := by grind
  exact Int.le_of_mul_le_mul_left hp hn

/- An exact shell of lattice distance r has two integer points (apart from the
   origin). The triangular deficiency sum increases by 2*r+1 at each radius. -/
def shell : Nat → Int
  | 0 => 0
  | r+1 => shell r + 2*(r : Int)+1

theorem shellSquare (r : Nat) : shell r = (r : Int)*(r : Int) := by
  induction r with
  | zero => simp [shell]
  | succ r ih =>
    rw [shell, ih, Int.natCast_succ]
    grind

theorem shellDual {R B E W : Int} (h : R*W - B ≤ E) (cap : B ≤ R*R) :
    R*(W-R) ≤ E := by grind

theorem integerPeakEven (r : Int) : r*((2*r)-r) = r*r := by grind

theorem integerPeakOdd (r : Int) : r*((2*r+1)-r) = r*(r+1) := by grind

theorem prefixSwap (x y c d : Int)
    (hx : x ≤ c) (hy : c ≤ y) (hd : 0 ≤ d) : 0 ≤ d*(y-x) := by
  have h : 0 ≤ y-x := by omega
  exact Int.mul_nonneg hd h

/- A general greedy dominance certificate on a finite mass-coordinate grid.
   This formalizes the order argument, not existence of a continuous maximum. -/
def Inclusion (F : Nat → Nat → Prop) : Prop :=
  ∀ {a b c d : Nat}, a ≤ b → b ≤ c → c ≤ d → F a d → F b c

structure Greedy (F : Nat → Nat → Prop) where
  step : Nat → Nat
  startLe : ∀ a, a ≤ step a
  valid : ∀ a, F a (step a)
  maximal : ∀ {a b}, a ≤ b → F a b → b ≤ step a

def advance (g : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => advance g k (g a)

inductive CanCover (F : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | stop {a b : Nat} (h : b ≤ a) : CanCover F 0 a b
  | step {n a b c : Nat} (h : a ≤ c) (valid : F a c)
    (tail : CanCover F n c b) : CanCover F (n+1) a b

theorem greedyMonotone {F : Nat → Nat → Prop} (inc : Inclusion F)
    (g : Greedy F) {a b : Nat} (h : a ≤ b) : g.step a ≤ g.step b := by
  by_cases hb : b ≤ g.step a
  · exact g.maximal hb (inc h hb (Nat.le_refl _) (g.valid a))
  · exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge hb)) (g.startLe b)

theorem advanceMonotone (g : Nat → Nat)
    (gm : ∀ {a b : Nat}, a ≤ b → g a ≤ g b) (n : Nat) {a b : Nat}
    (h : a ≤ b) : advance g n a ≤ advance g n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (gm h)

theorem greedyDominates {F : Nat → Nat → Prop} (inc : Inclusion F)
    (g : Greedy F) {n a b : Nat} (cover : CanCover F n a b) :
    b ≤ advance g.step n a := by
  induction cover with
  | stop h => exact h
  | @step n a b c h v _ ih =>
    have h' := advanceMonotone g.step (greedyMonotone inc g) n (g.maximal h v)
    exact Nat.le_trans ih h'

theorem greedyAchieves {F : Nat → Nat → Prop} (g : Greedy F) (n a : Nat) :
    CanCover F n a (advance g.step n a) := by
  induction n generalizing a with
  | zero => exact CanCover.stop (Nat.le_refl _)
  | succ n ih => exact CanCover.step (g.startLe a) (g.valid a) (ih (g.step a))

#print axioms posNonneg
#print axioms posSubadd
#print axioms gapNonneg
#print axioms gapSuperadd
#print axioms gapInclusion
#print axioms balanceHalf
#print axioms squareNonneg
#print axioms cubeWitness
#print axioms cubeBudget
#print axioms shellSquare
#print axioms shellDual
#print axioms integerPeakEven
#print axioms integerPeakOdd
#print axioms prefixSwap
#print axioms greedyMonotone
#print axioms advanceMonotone
#print axioms greedyDominates
#print axioms greedyAchieves
end LateLossMemory
