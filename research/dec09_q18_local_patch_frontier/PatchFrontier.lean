import Std

def improve (r p : Int) : Int := r*r - (r-p)*(r-p)

theorem improvementFormula (r p : Int) :
    improve r p = r*p+r*p-p*p := by
  simp [improve, Int.sub_mul, Int.mul_sub, Int.mul_comm]
  omega

theorem oppositeResiduals (r p : Int) :
    improve r p + improve (-r) p = -(p*p+p*p) := by
  simp [improvementFormula, Int.neg_mul]
  omega

theorem coordinatePair (u v : Nat → Int) (i j : Nat) :
    (u i * v j) * (u j * v i) = (u i * v i) * (u j * v j) := by ac_rfl

def pathProd (f : Nat → Nat → Int) (start : Nat) : List Nat → Int
  | [] => 1
  | h :: t => f start h * pathProd f h t

def diagProd (f : Nat → Int) : List Nat → Int
  | [] => 1
  | h :: t => f h * diagProd f t

def lastVertex (start : Nat) : List Nat → Nat
  | [] => start
  | h :: t => lastVertex h t

theorem openRankOnePath (u v : Nat → Int) (middle : List Nat) (i j : Nat) :
    pathProd (fun a b => u a * v b) i (middle ++ [j]) =
      (u i * v j) * diagProd (fun a => u a * v a) middle := by
  induction middle generalizing i with
  | nil => simp [pathProd, diagProd]
  | cons h t ih =>
      simp only [List.cons_append, pathProd, diagProd]
      rw [ih]
      ac_rfl

theorem closedRankOnePath (u v : Nat → Int) (middle : List Nat) (i : Nat) :
    pathProd (fun a b => u a * v b) i (middle ++ [i]) =
      diagProd (fun a => u a * v a) (i :: middle) := by
  rw [openRankOnePath]
  rfl

theorem scaledTriangleExclusion (a b c : Int)
    (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) (hc : c.natAbs ≤ 1) :
    a*b*c ≠ 8 := by
  intro he
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  have h' : a.natAbs*b.natAbs*c.natAbs ≤ 1*1*1 :=
    Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  change a.natAbs*b.natAbs*c.natAbs = 8 at h
  omega

-- Numerators of the rank-two attained matrix on the 1/5 lattice.
def attained (i j : Fin 3) : Int :=
  if i = j then 5 else if (i.val + 1) % 3 = j.val then -1 else -4

theorem attainedDiagonal : ∀ i : Fin 3, attained i i = 5 := by decide
theorem attainedRowSum : ∀ i : Fin 3,
    attained i 0 + attained i 1 + attained i 2 = 0 := by decide
theorem attainedTwoMinor :
    attained 0 0 * attained 1 1 - attained 0 1 * attained 1 0 = 21 := by decide
theorem attainedBudgets : ∀ i j : Fin 3, i ≠ j →
    (if (i.val + 1) % 3 = j.val then
      attained i j * attained i j = 1
     else attained i j * attained i j = 16) := by decide

theorem scaleCorner (x : Int) :
    x*x + (x+x+x+x)*(x+x+x+x) = 17*(x*x) := by
  simp [Int.add_mul, Int.mul_add]
  omega

-- Scalar pivot underlying the real max-coordinate kernel argument.
theorem strictRowPivot (d a b x y z : Int)
    (hx : 0 < x.natAbs) (hy : y.natAbs ≤ x.natAbs)
    (hz : z.natAbs ≤ x.natAbs) (hdom : a.natAbs + b.natAbs < d.natAbs) :
    d*x+a*y+b*z ≠ 0 := by
  intro h
  have he : d*x = -(a*y+b*z) := by omega
  have hp := congrArg Int.natAbs he
  rw [Int.natAbs_neg, Int.natAbs_mul] at hp
  have ht := Int.natAbs_add_le (a*y) (b*z)
  rw [Int.natAbs_mul, Int.natAbs_mul] at ht
  have hm : (a.natAbs + b.natAbs)*x.natAbs < d.natAbs*x.natAbs :=
    Nat.mul_lt_mul_of_pos_right hdom hx
  rw [Nat.add_mul] at hm
  have h1 := Nat.mul_le_mul_left a.natAbs hy
  have h2 := Nat.mul_le_mul_left b.natAbs hz
  omega

-- Quarter-unit coordinates for η=3τ/4, certified endpoint θ=±τ.
def readR1 (mu theta : Int) := mu+theta
def readR2 (mu theta : Int) := mu-theta
def readSum (mu : Int) := mu
def readDiff (theta : Int) := theta

theorem directOneCollision :
    (readR1 0 4 - 3 = readR1 2 (-4) + 3) ∧
    improve (readR1 0 4) 0 = 0 ∧ readR1 2 (-4) < 0 := by decide

theorem directTwoCollision :
    (readR2 0 (-4) - 3 = readR2 2 4 + 3) ∧
    readR2 0 (-4) > 0 ∧ readR2 2 4 < 0 := by decide

theorem sumCollision : readSum 1 = readSum 1 ∧
    readR1 1 4 > 0 ∧ readR1 1 (-4) < 0 := by decide

theorem diffStrictSeparation (a e θp θn ep en : Int)
    (he : e < a) (hp : a ≤ θp) (hn : θn ≤ -a)
    (hep : -e ≤ ep ∧ ep ≤ e) (hen : -e ≤ en ∧ en ≤ e) :
    readDiff θn + en < 0 ∧ 0 < readDiff θp + ep := by
  simp only [readDiff]
  omega

theorem endpointHeldBounds (a mu theta : Int)
    (hmu : 0 ≤ mu ∧ 2*mu ≤ a) (ht : a ≤ theta) :
    a ≤ readR1 mu theta ∧ a ≤ 2 * (-readR2 mu theta) := by
  simp only [readR1, readR2]
  omega

theorem twoCoordinateRationalTargets :
    improve 8 1 = 15 ∧ improve 4 3 = 15 ∧ 1*3 = (3 : Int) := by decide

#print axioms improvementFormula
#print axioms oppositeResiduals
#print axioms coordinatePair
#print axioms openRankOnePath
#print axioms closedRankOnePath
#print axioms scaledTriangleExclusion
#print axioms attainedDiagonal
#print axioms attainedRowSum
#print axioms attainedTwoMinor
#print axioms attainedBudgets
#print axioms scaleCorner
#print axioms strictRowPivot
#print axioms directOneCollision
#print axioms directTwoCollision
#print axioms sumCollision
#print axioms diffStrictSeparation
#print axioms endpointHeldBounds
#print axioms twoCoordinateRationalTargets
