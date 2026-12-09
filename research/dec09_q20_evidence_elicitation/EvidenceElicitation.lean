import Std
import Std.Internal.Rat
set_option autoImplicit false

namespace EvidenceElicitation

open Std.Internal

def square (x : Int) : Int := x*x

def coordLoss (n p q : Int) : Int := p*square (q-n)+(n-p)*square q

theorem scaledBrierRegret (n p q : Int) :
    coordLoss n p q-coordLoss n p p = n*square (q-p) := by
  simp only [coordLoss, square, Int.sub_mul, Int.mul_sub,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem weightedNonnegativeRegret
    (a b f p d : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : 0 ≤ f) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    0 ≤ a*f + b*(p+d) :=
  Int.add_nonneg (Int.mul_nonneg ha hf) (Int.mul_nonneg hb (Int.add_nonneg hp hd))

theorem positiveAuditCannotCancel
    (a b f p d : Int) (ha : 0 < a) (hb : 0 ≤ b)
    (hf : 0 < f) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    0 < a*f + b*(p+d) := by
  have h1 := Int.mul_pos ha hf
  have h2 := Int.mul_nonneg hb (Int.add_nonneg hp hd)
  omega

theorem positivePilotGapCannotCancel
    (a b f p d : Int) (ha : 0 ≤ a) (hb : 0 < b)
    (hf : 0 ≤ f) (hp : 0 < p) (hd : 0 ≤ d) :
    0 < a*f + b*(p+d) := by
  have h1 := Int.mul_nonneg ha hf
  have hpd : 0 < p+d := by omega
  have h2 := Int.mul_pos hb hpd
  omega

def prior : Rat := 3/4

def conditionalBrier (p : Rat) : Rat := p*(1-p)

def twoAverage (w a b : Rat) : Rat := w*a+(1-w)*b

def accuracy (p : Rat) : Rat := if p < 1-p then 1-p else p

def gain (w a b : Rat) : Rat :=
    twoAverage w (accuracy a) (accuracy b) - accuracy prior

def bGain (w a b : Rat) : Rat :=
    conditionalBrier prior - twoAverage w (conditionalBrier a) (conditionalBrier b)

theorem commonPriorFixture :
    twoAverage (1/64) (1/4) (191/252) = prior ∧
    twoAverage (1/2) (5/8) (7/8) = prior := by decide

theorem oppositeRoutingRankFixture :
    gain (1/64) (1/4) (191/252) - 1/256 = 1/256 ∧
    gain (1/2) (5/8) (7/8) - 1/256 = -1/256 ∧
    bGain (1/64) (1/4) (191/252) = 1/252 ∧
    bGain (1/2) (5/8) (7/8) = 1/64 ∧
    gain (1/64) (1/4) (191/252) + bGain (1/64) (1/4) (191/252)
     < gain (1/2) (5/8) (7/8) + bGain (1/2) (5/8) (7/8) := by decide

theorem everyPositiveWeightHasScaledReversal (n a b : Int)
    (hn : 33 ≤ n) (hb : 0 < b) (hlarge : 64*b < a*n) :
    32*b*(n-1) < a*n*(n-17) := by
  have ht : 0 < n-17 := by omega
  have hs := Int.mul_lt_mul_of_pos_right hlarge ht
  have hc : n-1 ≤ 2*(n-17) := by omega
  have hp : 0 ≤ 32*b := by omega
  have hm := Int.mul_le_mul_of_nonneg_left hc hp
  have hfac : 32*b*(2*(n-17)) = 64*b*(n-17) := by
    rw [← Int.mul_assoc, Int.mul_comm (32*b) 2, ← Int.mul_assoc]
    congr 2
  exact Int.lt_of_le_of_lt (hfac ▸ hm) hs

def unchosen0 : Bool → Bool → Nat
  | _, true => 96
  | _, false => 32

def unchosen1 : Bool → Bool → Nat
  | false, true => 80
  | false, false => 48
  | true, true => 112
  | true, false => 16

theorem hiddenPilotDifferentJointSameTruth :
    unchosen0 false true ≠ unchosen1 false true ∧
    (∀ y : Bool, unchosen0 false y + unchosen0 true y =
                 unchosen1 false y + unchosen1 true y) := by
  constructor
  · decide
  · intro y
    cases y <;> decide

theorem identicalObjectiveCannotStrictlyElicitBoth
    (x1 x2 y1 y2 : Int) (h1 : x1=y1) (h2 : x2=y2) :
    ¬ (x1>x2 ∧ y2>y1) := by omega

theorem omissionRankingReversal :
    (9/10 : Rat) > ((9/10 : Rat) + (3/5 : Rat))/2 ∧
    ((9/10 : Rat) + (11/20 : Rat))/2 < ((9/10 : Rat)+(3/5 : Rat))/2 ∧
    ((9/10 : Rat) + (13/20 : Rat))/2 > ((9/10 : Rat)+(3/5 : Rat))/2 := by decide

#print axioms scaledBrierRegret
#print axioms weightedNonnegativeRegret
#print axioms positiveAuditCannotCancel
#print axioms positivePilotGapCannotCancel
#print axioms commonPriorFixture
#print axioms oppositeRoutingRankFixture
#print axioms everyPositiveWeightHasScaledReversal
#print axioms hiddenPilotDifferentJointSameTruth
#print axioms identicalObjectiveCannotStrictlyElicitBoth
#print axioms omissionRankingReversal

end EvidenceElicitation
