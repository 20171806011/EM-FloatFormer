import Std

namespace CurvatureCertificate

def dd (f : Nat → Int) (k : Nat) : Int :=
  f (k-1) - 2*f k + f (k+1)

-- Exact coarse contrast determines the seven weighted curvature deficits.
theorem tent4 (f : Nat → Int) :
    f 0 - 2*f 4 + f 8 = dd f 1 + 2*dd f 2 + 3*dd f 3 + 4*dd f 4 +
      3*dd f 5 + 2*dd f 6 + dd f 7 := by
  simp [dd]
  omega

theorem midpointLower4 {f : Nat → Int} {K : Int}
    (h1 : dd f 1 ≤ K) (h2 : dd f 2 ≤ K) (h3 : dd f 3 ≤ K) :
    f 0 + f 4 - 4*K ≤ 2*f 2 := by
  simp [dd] at h1 h2 h3
  omega

theorem midpointUpperWithThird4 {f : Nat → Int} {K : Int}
    (h3 : dd f 3 ≤ K) (h4 : dd f 4 ≤ K) (h5 : dd f 5 ≤ K)
    (h6 : dd f 6 ≤ K) (h7 : dd f 7 ≤ K) :
    2*f 2 ≤ 3*f 4 - f 8 + 12*K := by
  simp [dd] at h3 h4 h5 h6 h7
  omega

-- In units of 1/16, the observed triple is (0,0,256), eta=2, K=16.
theorem noisyMidpointInterval4 {f : Nat → Int}
    (h1 : dd f 1 ≤ 16) (h2 : dd f 2 ≤ 16) (h3 : dd f 3 ≤ 16)
    (h4 : dd f 4 ≤ 16) (h5 : dd f 5 ≤ 16) (h6 : dd f 6 ≤ 16)
    (h7 : dd f 7 ≤ 16)
    (e0 : -2 ≤ f 0) (e4l : -2 ≤ f 4) (e4u : f 4 ≤ 2) (e8 : 254 ≤ f 8) :
    -34 ≤ f 2 ∧ f 2 ≤ -28 := by
  have lo := midpointLower4 h1 h2 h3
  have hi := midpointUpperWithThird4 h3 h4 h5 h6 h7
  omega

def lower : Nat → Int
  | 0 => -2 | 1 => -26 | 2 => -34 | 3 => -26 | 4 => -2
  | 5 => 38 | 6 => 94 | 7 => 166 | 8 => 254 | _ => 0

def upper : Nat → Int
  | 0 => 2 | 1 => -19 | 2 => -28 | 3 => -21 | 4 => 2
  | 5 => 41 | 6 => 96 | 7 => 167 | 8 => 254 | _ => 0

def passes (f : Nat → Int) : Prop :=
  (∀ i : Fin 7, -16 ≤ dd f (i.val+1) ∧ dd f (i.val+1) ≤ 16) ∧
  (-2 ≤ f 0 ∧ f 0 ≤ 2) ∧ (-2 ≤ f 4 ∧ f 4 ≤ 2) ∧ (254 ≤ f 8 ∧ f 8 ≤ 258)

theorem bothIntervalEndpointsAttained :
    passes lower ∧ passes upper ∧ lower 2 = -34 ∧ upper 2 = -28 := by
  unfold passes
  decide

def noContrast : Nat → Int
  | 0 => 0 | 1 => -24 | 2 => -32 | 3 => -24 | 4 => 0
  | 5 => 8 | 6 => 16 | 7 => 8 | 8 => 0 | _ => 0

theorem sameAnchorsCanBeUnsafe :
    (∀ i : Fin 7, -16 ≤ dd noContrast (i.val+1) ∧ dd noContrast (i.val+1) ≤ 16) ∧
    noContrast 0 = 0 ∧ noContrast 4 = 0 ∧ noContrast 8 = 0 ∧
    noContrast 2 = -32 := by decide

-- Same exactly saturated bracket through index 8, opposite permitted curvature after.
def saturatingContinuation (sgn : Int) (k : Nat) : Int :=
  if k ≤ 8 then 8*(k : Int)*(k : Int)-32*(k : Int)
  else let t := (k : Int)-8
       256 + 88*t + sgn*8*t*(t+1)

theorem bracketDoesNotCertifyExtrapolation :
    (∀ k : Fin 9, saturatingContinuation 1 k.val = saturatingContinuation (-1) k.val) ∧
    (∀ i : Fin 9, -16 ≤ dd (saturatingContinuation 1) (i.val+1) ∧
      dd (saturatingContinuation 1) (i.val+1) ≤ 16 ∧
      -16 ≤ dd (saturatingContinuation (-1)) (i.val+1) ∧
      dd (saturatingContinuation (-1)) (i.val+1) ≤ 16) ∧
    saturatingContinuation 1 10 - saturatingContinuation (-1) 10 = 96 := by decide

#print axioms tent4
#print axioms midpointLower4
#print axioms midpointUpperWithThird4
#print axioms noisyMidpointInterval4
#print axioms bothIntervalEndpointsAttained
#print axioms sameAnchorsCanBeUnsafe
#print axioms bracketDoesNotCertifyExtrapolation

end CurvatureCertificate
