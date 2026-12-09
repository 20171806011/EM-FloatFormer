import Std
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
namespace DepthThree

/-- Twice the integer convex lower bound on two overlapping centers. -/
theorem countConvexity (k : Int) : 4*k-6≤k*(k-1) := by
  by_cases h : k≤2
  · have p := Int.mul_nonneg (show 0≤2-k by omega) (show 0≤3-k by omega)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm, Int.mul_one, Int.one_mul] at p ⊢
    omega
  · have p := Int.mul_nonneg (show 0≤k-2 by omega) (show 0≤k-3 by omega)
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm, Int.mul_one, Int.one_mul] at p ⊢
    omega

theorem occupancyAggregate (counts : List Int) :
    4*counts.sum-6*(counts.length : Int)≤(counts.map fun k=>k*(k-1)).sum := by
  induction counts with
  | nil => simp
  | cons k rest h =>
    simp only [List.sum_cons,List.length_cons,List.map_cons,Int.natCast_add,
      Int.cast_ofNat_Int] at h ⊢
    have hk := countConvexity k
    omega

theorem minimumOrderedNearPairs (counts : List Int) (p : Int)
    (hN : counts.length=512) (hm : counts.sum=1280)
    (hp : (counts.map fun k=>k*(k-1)).sum=2*p) :
    1024≤p := by
  have h := occupancyAggregate counts
  rw [hN,hm,hp] at h
  omega

def wt9 (x : Nat) : Nat :=
  x%2+x/2%2+x/4%2+x/8%2+x/16%2+x/32%2+x/64%2+x/128%2+x/256%2
def ball0 : List Nat := [0,1,2,4,8,16,32,64,128,256]
def intersect0 (d : Nat) : Nat :=
  (ball0.filter (fun x=> ball0.contains (x ^^^ d))).length

theorem translatedBallIntersection :
    ∀ d : Fin 512, intersect0 d.val =
      (if d.val=0 then 10 else if wt9 d.val≤2 then 2 else 0) := by decide

def monomials : List Nat := (List.range 512).filter (fun n=>wt9 n≤3)
def kernel (d : Nat) : Int :=
    (monomials.map (fun m=> if wt9 (m &&& d)%2=0 then (1:Int) else -1)).sum

theorem degreeThreeDiagonal : monomials.length=130 ∧ kernel 0=130 := by decide
theorem nearGramKernel : kernel 1=56 ∧ kernel 3=14 := by decide

theorem squaredNearContribution (n1 n2 : Int) (h1 : 0≤n1) (h : 1024≤n1+n2) :
    200704≤(56*56)*n1+(14*14)*n2 := by omega

/-- Multiply the reciprocal expansion by the nonzero common denominator
    a^2 * l. The trace proof over real eigenvalues is written separately. -/
theorem reciprocalRemainderNumerator (a l : Int) :
    a*a = a*l-(l-a)*l+(l-a)*(l-a) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc,
      Int.mul_left_comm, Int.mul_comm]
  omega

theorem strictTraceContradiction :
    128*130*512+200704=4258*2048 ∧
    130*130*512=4225*2048 ∧ (4225:Nat)<4258 := by decide

def bestFour (k : Nat) : Nat := min k (8-k)
theorem fourReadLinearConstruction :
    (∀ q : Fin 128, bestFour (wt9 q.val)≤4) ∧ bestFour (wt9 15)=4 := by decide

#print axioms countConvexity
#print axioms occupancyAggregate
#print axioms minimumOrderedNearPairs
#print axioms translatedBallIntersection
#print axioms degreeThreeDiagonal
#print axioms nearGramKernel
#print axioms squaredNearContribution
#print axioms reciprocalRemainderNumerator
#print axioms strictTraceContradiction
#print axioms fourReadLinearConstruction
end DepthThree
