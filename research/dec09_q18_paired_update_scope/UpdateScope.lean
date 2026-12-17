import Std
set_option autoImplicit false

namespace UpdateScope

inductive Arm where
  | pp | mm | pm | mp
  deriving DecidableEq

def plusA : Arm → Bool
  | .pp | .pm => true
  | .mm | .mp => false

def plusB : Arm → Bool
  | .pp | .mp => true
  | .mm | .pm => false

def sgn (s : Bool) (a : Int) : Int := if s then a else -a

def contrast (b m d : Int) : Arm → Int
  | .pp => b+2*d
  | .mm => b-2*d
  | .pm => b+2*m
  | .mp => b-2*m

def rawA (a bA m d : Int) (p : Arm) : Int := a+bA+sgn (plusA p) (m+d)
def rawB (a bB m d : Int) (p : Arm) : Int := a+bB+sgn (plusB p) (m-d)

theorem contemporaneousDifference (a bA bB m d : Int) (p : Arm) :
    rawA a bA m d p - rawB a bB m d p = contrast (bA-bB) m d p := by
  cases p <;> simp [rawA, rawB, plusA, plusB, sgn, contrast] <;> omega

theorem rawDifferencesDetermineRelativeEpoch (a₁ a₂ bA m d : Int) (p q : Arm) :
    rawA a₁ bA m d p - rawA a₂ bA m d q
      - sgn (plusA p) (m+d) + sgn (plusA q) (m+d) = a₁-a₂ := by
  simp [rawA]
  omega

theorem epochGauge (a bA bB m d h : Int) (p : Arm) :
    rawA (a+h) (bA-h) m d p = rawA a bA m d p ∧
    rawB (a+h) (bB-h) m d p = rawB a bB m d p := by
  simp [rawA, rawB]
  omega

theorem threeArmIdentifies (b m d b' m' d' : Int) (p q r : Arm)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : contrast b m d p = contrast b' m' d' p)
    (hq : contrast b m d q = contrast b' m' d' q)
    (hr : contrast b m d r = contrast b' m' d' r) :
    b=b' ∧ m=m' ∧ d=d' := by
  cases p <;> cases q <;> cases r <;>
    simp_all [contrast] <;> omega

theorem twoArmCommonNonzeroAlias (t : Int) (ht : t ≠ 0) (p q : Arm) :
    ∃ b m d : Int, (m=0 ∨ d≠0) ∧
      contrast b m d p = contrast 0 t 0 p ∧
      contrast b m d q = contrast 0 t 0 q := by
  cases p <;> cases q <;>
    first
    | (refine ⟨0,0,0,?_⟩; simp [contrast] <;> omega)
    | (refine ⟨0,t,t,?_⟩; simp [contrast,ht] <;> omega)
    | (refine ⟨-2*t,2*t,t,?_⟩; simp [contrast,ht] <;> omega)
    | (refine ⟨-2*t,0,t,?_⟩; simp [contrast,ht] <;> omega)
    | (refine ⟨2*t,2*t,t,?_⟩; simp [contrast,ht] <;> omega)
    | (refine ⟨2*t,0,t,?_⟩; simp [contrast,ht] <;> omega)

theorem fullRowAliasIfEqualDifference (a bA bB m d bA' bB' m' d' : Int) (p : Arm)
    (h : contrast (bA-bB) m d p = contrast (bA'-bB') m' d' p) :
    ∃ a' : Int, rawA a bA m d p = rawA a' bA' m' d' p ∧
                 rawB a bB m d p = rawB a' bB' m' d' p := by
  refine ⟨rawA a bA m d p - bA' - sgn (plusA p) (m'+d'), ?_, ?_⟩
  · simp [rawA]
    omega
  · have ha := contemporaneousDifference a bA bB m d p
    have ha' := contemporaneousDifference
      (rawA a bA m d p - bA' - sgn (plusA p) (m'+d')) bA' bB' m' d' p
    simp only [rawA] at ha ha' ⊢
    omega

theorem pairedErrorScaled (e1 e2 η : Int)
    (h1 : -2*η ≤ e1 ∧ e1 ≤ 2*η) (h2 : -2*η ≤ e2 ∧ e2 ≤ 2*η) :
    -4*η ≤ e1-e2 ∧ e1-e2 ≤ 4*η := by omega

theorem unpairedErrorScaled (e1 e2 e3 η : Int)
    (h1 : -2*η ≤ e1 ∧ e1 ≤ 2*η) (h2 : -2*η ≤ e2 ∧ e2 ≤ 2*η)
    (h3 : -2*η ≤ e3 ∧ e3 ≤ 2*η) :
    -8*η ≤ 2*e3-e1-e2 ∧ 2*e3-e1-e2 ≤ 8*η := by omega

theorem contrastConsistency (b m d : Int) :
    contrast b m d .pp + contrast b m d .mm =
    contrast b m d .pm + contrast b m d .mp := by simp [contrast]; omega

theorem noisyLoopNecessary (e1 e2 e3 e4 η : Int)
    (h1 : -2*η ≤ e1 ∧ e1 ≤ 2*η) (h2 : -2*η ≤ e2 ∧ e2 ≤ 2*η)
    (h3 : -2*η ≤ e3 ∧ e3 ≤ 2*η) (h4 : -2*η ≤ e4 ∧ e4 ≤ 2*η) :
    -8*η ≤ e1+e2-e3-e4 ∧ e1+e2-e3-e4 ≤ 8*η := by omega

theorem noisyLoopConstruction4x (a b c d η : Int)
    (h : -8*η ≤ a+b-c-d ∧ a+b-c-d ≤ 8*η) :
    ∃ w x y z : Int, w+x=y+z ∧
      -8*η ≤ w-4*a ∧ w-4*a ≤ 8*η ∧
      -8*η ≤ x-4*b ∧ x-4*b ≤ 8*η ∧
      -8*η ≤ y-4*c ∧ y-4*c ≤ 8*η ∧
      -8*η ≤ z-4*d ∧ z-4*d ≤ 8*η := by
  let l := a+b-c-d
  exact ⟨4*a-l,4*b-l,4*c+l,4*d+l,by dsimp [l]; omega⟩

def wideWitness (miss : Arm) (η : Int) : Int × Int × Int :=
  match miss with
  | .pp => (η,0,2*η)
  | .mm => (-η,0,2*η)
  | .pm => (η,2*η,0)
  | .mp => (-η,2*η,0)

def center (p : Arm) (m d : Int) : Int :=
  match p with
  | .pp => -m
  | .mm => m
  | .pm => -d
  | .mp => d

def half (p : Arm) (b m d : Int) : Int :=
  match p with
  | .pp => b+d
  | .mm => b-d
  | .pm => b+m
  | .mp => b-m

theorem centeredReports (p : Arm) (b m d : Int) :
    rawA (center p m d) b m d p = half p b m d ∧
    rawB (center p m d) (-b) m d p = -half p b m d := by
  cases p <;> simp [rawA, rawB, center, half, plusA, plusB, sgn] <;> omega

theorem threeArmWideLower (miss p : Arm) (h : p ≠ miss) (η : Int) (hη : 0 ≤ η) :
    let (b,m,d) := wideWitness miss η
    (m=2*η ∨ d=2*η) ∧
       -η ≤ half p b m d ∧ half p b m d ≤ η := by
  cases miss <;> cases p <;>
    simp_all [wideWitness, half] <;> omega

theorem fourArmLower (p : Arm) (η : Int) (hη : 0 ≤ η) :
    -η ≤ half p 0 η 0 ∧ half p 0 η 0 ≤ η := by
  cases p <;> simp [half] <;> omega

#print axioms contemporaneousDifference
#print axioms rawDifferencesDetermineRelativeEpoch
#print axioms epochGauge
#print axioms threeArmIdentifies
#print axioms twoArmCommonNonzeroAlias
#print axioms fullRowAliasIfEqualDifference
#print axioms pairedErrorScaled
#print axioms unpairedErrorScaled
#print axioms contrastConsistency
#print axioms noisyLoopNecessary
#print axioms noisyLoopConstruction4x
#print axioms centeredReports
#print axioms threeArmWideLower
#print axioms fourArmLower

end UpdateScope
