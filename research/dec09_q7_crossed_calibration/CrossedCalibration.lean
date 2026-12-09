import Std
set_option autoImplicit false

namespace CrossedCalibration

structure Panel where
  q : Int
  v : Int
  c : Int
  u : Int
  r : Int
  s : Int
  w1 : Int
  w2 : Int
  w3 : Int

/-- Covariances of A-Z+, C-Z+, Z- - Z+ with two physical reads,
    common U uncorrelated with original D and witness ζ. -/
def twoGram (p : Panel) : List Int :=
  [p.q+p.u+p.w1,p.v+p.u+p.w1,p.c+p.u+p.w1,
   2*p.u+p.w1,2*p.u+p.w1,4*p.u+p.w1+p.w3]

def twoVary (p : Panel) (d : Int) : Panel :=
  ⟨p.q+d,p.v+d,p.c+d,p.u+d,p.r,p.s,p.w1-2*d,p.w2,p.w3-2*d⟩

theorem twoOppositeShotsHideMargin (p : Panel) (d : Int) :
    twoGram (twoVary p d)=twoGram p := by
  simp [twoGram,twoVary] <;> repeat' (first | constructor | omega)

/-- Covariances in A-Z+₁, C-Z+₁, Z+₂-Z+₁, Z−-Z+₁. -/
def threeGram (p : Panel) : List Int :=
  [p.q+p.u-2*p.r+p.w1, p.v+p.u-2*p.s+p.w1,p.w1+p.w2,4*p.u+p.w1+p.w3,
   p.c+p.u-p.r-p.s+p.w1,p.w1,p.w1,2*p.u-2*p.r+p.w1,2*p.u-2*p.s+p.w1,p.w1]

def threeVary (p : Panel) (d : Int) : Panel :=
  ⟨p.q+d,p.v+d,p.c+d,p.u+d,p.r+d,p.s+d,p.w1,p.w2,p.w3-4*d⟩

theorem threeMixedShotsHideMargin (p : Panel) (d : Int) :
    threeGram (threeVary p d)=threeGram p := by
  simp [threeGram,threeVary] <;> repeat' (first | constructor | omega)

theorem twoShotMarginMoves (p : Panel) (d : Int) :
    (twoVary p d).q-2*(twoVary p d).c=p.q-2*p.c-d := by
  simp [twoVary]; omega

theorem threeShotMarginMoves (p : Panel) (d : Int) :
    (threeVary p d).q-2*(threeVary p d).c=p.q-2*p.c-d := by
  simp [threeVary]; omega

theorem samePolarityUnidentified (q v c u d : Int) :
    (q-d+(u+d),v-d+(u+d),c-d+(u+d))=(q+u,v+u,c+u) := by
  simp; omega

theorem threeCrossedWithOrthogonalBias (q c u : Int) :
    (q+u)+(q-u)=2*q ∧ (c+u)+(c-u)=2*c := by omega

theorem polarityAveraging (state bias private₁ private₂ : Int) :
    (state+bias+private₁)+(state-bias+private₂)=2*state+private₁+private₂ := by omega

theorem fourCrossedWithCoupledBias (q c u r s : Int) :
    (q+u-2*r)+(q+u+2*r)+2*(q-u)=4*q ∧
    (c+u-r-s)+(c+u+r+s)+(c-u+r-s)+(c-u-r+s)=4*c := by omega

theorem cleanCrossObservable (delta d z a b : Int) :
    (delta+d)-(delta+a)=d-a ∧
    (delta+d)-2*(delta+z)+(delta+b)=d-2*z+b ∧
    (delta+d)+2*(delta+z)-3*(delta+b)=d+2*z-3*b := by omega

theorem witnessCovarianceIdentity (q c₁ c₂ v₁ v₂ t : Int) :
    2*(q-c₁-c₂+t)-(2*t) =
    (q-2*c₁+v₁)-v₁+(q-2*c₂+v₂)-v₂ := by omega

/-- Scaled version of q >= k q²/(4v) at equal marginal/residual variance. -/
theorem equalWhiteWitnessMaskLimit (q v k : Int) (hq : 0<q)
    (h : k*q*q≤4*v*q) : k*q≤4*v := by
  by_cases h2 : k*q≤4*v
  · exact h2
  have b := Int.mul_lt_mul_of_pos_right (by omega : 4*v<k*q) hq
  omega

def base : Panel := ⟨4,4,2,4,0,0,8,8,8⟩

theorem explicitChartsFlipSign :
    twoGram (twoVary base 1)=twoGram (twoVary base (-1)) ∧
    threeGram (threeVary base 1)=threeGram (threeVary base (-1)) ∧
    (threeVary base 1).q-2*(threeVary base 1).c=(-1) ∧
    (threeVary base (-1)).q-2*(threeVary base (-1)).c=1 := by decide

def singlePlusGram (p : Panel) : List Int :=
  [p.q+p.u+p.w1-2*p.r,p.v+p.u+p.w1-2*p.s,p.c+p.u+p.w1-p.r-p.s]

def knownVOneVary (p : Panel) (d : Int) : Panel :=
  ⟨p.q+2*d,p.v,p.c+d,p.u,p.r+d,p.s,p.w1,p.w2,p.w3⟩

theorem oneCoupledShotHidesQAndCAtKnownV (p : Panel) (d : Int) :
    singlePlusGram (knownVOneVary p d)=singlePlusGram p ∧
    (knownVOneVary p d).v=p.v := by
  simp [singlePlusGram,knownVOneVary] <;> repeat' (first | constructor | omega)

theorem oneOrthogonalShotAtKnownV (q v c noise : Int) :
    (q+noise)-(v+noise)+v=q ∧
    (c+noise)-(v+noise)+v=c := by omega

theorem twoCoupledShotsAtKnownV (p : Panel) :
    let da := p.q+p.u+p.w1-2*p.r
    let dc := p.v+p.u+p.w1-2*p.s
    let ac := p.c+p.u+p.w1-p.r-p.s
    let az := 2*p.u+p.w1-2*p.r
    let cz := 2*p.u+p.w1-2*p.s
    let u' := p.v+cz-dc
    u'=p.u ∧ u'+da-az=p.q ∧ 2*(u'+ac)-(az+cz)=2*p.c := by
  dsimp
  omega

#print axioms twoOppositeShotsHideMargin
#print axioms threeMixedShotsHideMargin
#print axioms twoShotMarginMoves
#print axioms threeShotMarginMoves
#print axioms samePolarityUnidentified
#print axioms threeCrossedWithOrthogonalBias
#print axioms polarityAveraging
#print axioms fourCrossedWithCoupledBias
#print axioms cleanCrossObservable
#print axioms witnessCovarianceIdentity
#print axioms equalWhiteWitnessMaskLimit
#print axioms explicitChartsFlipSign
#print axioms oneCoupledShotHidesQAndCAtKnownV
#print axioms oneOrthogonalShotAtKnownV
#print axioms twoCoupledShotsAtKnownV

end CrossedCalibration
