import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharedSign

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sameAnalog (g r e : K) : (-g)*(-r)+e=g*r+e := by ring

theorem positiveRead {v e eta : K} (hv : eta < v) (he : |e| ≤ eta) :
    0 < v+e := by rw [abs_le] at he; linarith [he.1]

theorem negativeRead {v e eta : K} (hv : eta < v) (he : |e| ≤ eta) :
    -v+e < 0 := by rw [abs_le] at he; linarith [he.2]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem parityInvariant (g s₁ s₂ : K) (h : g*g=1) :
    (g*s₁)*(g*s₂)=s₁*s₂ := by calc
      _=(g*g)*(s₁*s₂) := by ring
      _=_ := by rw [h, one_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem matchedMode (x y r₁ r₂ : K) (h : r₁*r₁=1) :
    x*r₁+y*r₂=r₁*(x+(r₁*r₂)*y) := by
  calc _=x*r₁+y*r₂*(r₁*r₁) := by rw [h, mul_one]
       _=_ := by ring

theorem hullEndpoints {lo hi v : K}
    (a : lo ≤ v) (b : lo ≤ -v) (c : v ≤ hi) (d : -v ≤ hi) :
    lo ≤ -|v| ∧ |v| ≤ hi := by
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv]; exact ⟨b,c⟩
  · rw [abs_of_neg (lt_of_not_ge hv)]; simpa using And.intro a d

theorem widthFloor {lo hi v : K}
    (a : lo ≤ v) (b : lo ≤ -v) (c : v ≤ hi) (d : -v ≤ hi) :
    2*|v| ≤ hi-lo := by
  have h:=hullEndpoints a b c d
  linarith [h.1,h.2]

theorem pilotTouch {q eta : K} (hq : 0 ≤ q) (h : q ≤ eta) :
    |0-q| ≤ eta ∧ |0-(-q)| ≤ eta := by
  constructor <;> simpa [abs_of_nonneg hq] using h

-- Integer old-mode alphabet: in the small band the sharp hull is an
-- unsigned magnitude; outside the band a correctly anchored answer
-- requires the oriented value. Sum tags model the two *different* acts.
def label (t : ℕ) (v : ℤ) : ℕ ⊕ ℤ :=
  if v.natAbs ≤ t then Sum.inl v.natAbs else Sum.inr v

theorem labelCharacterization (t : ℕ) (v w : ℤ) :
    label t v = label t w ↔
    (v.natAbs ≤ t ∧ w.natAbs ≤ t ∧ v.natAbs=w.natAbs) ∨
    (t<v.natAbs ∧ t<w.natAbs ∧ v=w) := by
  by_cases hv : v.natAbs ≤ t <;> by_cases hw : w.natAbs ≤ t
  all_goals simp [label, Nat.not_lt_of_ge, Nat.lt_of_not_ge, *]

theorem smallSignLoss {v : ℤ} {t : ℕ} (h : v.natAbs ≤ t) :
    label t (-v)=label t v := by simp [label,h]

theorem differentValuesAfterAnchor {v w r : ℤ} (h : v ≠ w)
    (hr : r=1 ∨ r= -1) : r*v ≠ r*w := by
  rcases hr with h₁|h₁ <;> subst r <;> simpa using h

def sig (t : ℕ) (a b : ℤ) := (label t a, label t b)

theorem signatureAgree (t : ℕ) (a b c d : ℤ) :
    sig t a b = sig t c d ↔ label t a = label t c ∧
    label t b = label t d := by simp [sig]

-- Same old uncertainty envelopes in both modes, but which new parity is
-- asked changes which lost sign a future anchored answer requires.
theorem fourWay (x y : Bool) :
    sig 1 (if x then (1:ℤ) else -1) (if y then (1:ℤ) else -1)=sig 1 1 1 := by
  cases x <;> cases y <;> decide

theorem twoFutureModes (x y x' y' : Bool)
    (a : (if x then (1:ℤ) else -1)=(if x' then (1:ℤ) else -1))
    (b : (if y then (1:ℤ) else -1)=(if y' then (1:ℤ) else -1)) :
    (x,y)=(x',y') := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp_all

-- The unanchored raw-square invariant loses both a global sign and a
-- possible interchange of the two old samples.
theorem rawSquareOrbit (x y x' y' : ℤ)
    (hs : x+y=x'+y' ∨ x+y= -(x'+y'))
    (hd : x-y=x'-y' ∨ x-y= -(x'-y')) :
    (x=x' ∧ y=y') ∨ (x= -x' ∧ y= -y') ∨
    (x=y' ∧ y=x') ∨ (x= -y' ∧ y= -x') := by
  rcases hs with hs|hs <;> rcases hd with hd|hd <;> omega

theorem wideRepsConflict (x y lo hi t : ℤ)
    (gap : 2*t < y-x) (h₁ : lo ≤ x) (h₂ : y ≤ hi) : 2*t < hi-lo := by omega

theorem bucketLength (a x y t : ℤ) (h₁ : a ≤ x) (h₂ : y ≤ a+2*t) :
    y-x ≤ 2*t := by omega

end SharedSign

#print axioms SharedSign.sameAnalog
#print axioms SharedSign.positiveRead
#print axioms SharedSign.negativeRead
#print axioms SharedSign.parityInvariant
#print axioms SharedSign.matchedMode
#print axioms SharedSign.hullEndpoints
#print axioms SharedSign.widthFloor
#print axioms SharedSign.pilotTouch
#print axioms SharedSign.labelCharacterization
#print axioms SharedSign.smallSignLoss
#print axioms SharedSign.differentValuesAfterAnchor
#print axioms SharedSign.signatureAgree
#print axioms SharedSign.fourWay
#print axioms SharedSign.twoFutureModes
#print axioms SharedSign.rawSquareOrbit

#print axioms SharedSign.wideRepsConflict
#print axioms SharedSign.bucketLength
