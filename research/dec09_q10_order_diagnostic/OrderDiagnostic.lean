import Std
set_option autoImplicit false

namespace OrderDiagnostic

def modThenShift (k n d ph : Int) : Int := k*(n+d)+ph
def shiftThenMod (k n ph : Int) : Int := k*n+ph

theorem weylPhaseCount (k n d ph : Int) :
    modThenShift k n d ph = shiftThenMod k n ph + k*d := by
  simp only [modThenShift, shiftThenMod, Int.mul_add]
  omega

theorem wholeWordGaugeAlias (k n d ph a : Int) :
    a+modThenShift k n d ph = (a+k*d)+shiftThenMod k n ph := by
  rw [weylPhaseCount]
  omega

theorem sameWordSlopeDoesNotSeeOrder (k n m d ph pm : Int) :
    modThenShift k n d ph-modThenShift k m d pm =
    shiftThenMod k n ph-shiftThenMod k m pm := by
  rw [weylPhaseCount k n, weylPhaseCount k m]
  omega

theorem relativeGaugeCancel (a plus minus : Int) : (a+plus)-(a+minus)=plus-minus := by omega

theorem pairRelativeMod (M a plus minus : Int) :
    ((a+plus)%M - (a+minus)%M)%M = (plus-minus)%M := by
  rw [← Int.sub_emod (a+plus) (a+minus)]
  congr 1
  omega

theorem amplitudeGuardExclusive (p q y e : Int) (h : 2*e < p-q) :
    ¬ (p-e ≤ y ∧ y ≤ p+e ∧ q-e ≤ y ∧ y ≤ q+e) := by omega

def circleDist (m a b : Nat) := min ((a+m-b)%m) ((b+m-a)%m)

def ternarySep (m t : Nat) :=
  min (circleDist m 0 t) (min (circleDist m 0 (m-t)) (circleDist m t (m-t)))

theorem optimalFiniteTernaryGrid :
    ternarySep 12 4=4 ∧ (∀ k:Fin 12, ternarySep 12 k.val≤4) := by decide

theorem antipodalSignAlias : (6:Int) % 12 = (-6:Int) % 12 := by decide

theorem aSmallestGapAtMostAThird (x y z m : Int) (h : x+y+z=m) :
    3*min x (min y z) ≤ m := by omega

theorem maxMinGuardBalance
    (a b C t g : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : g≤a*t) (h2 : g≤C-b*t) :
    (a+b)*g ≤ a*C := by
  have hleft := Int.mul_le_mul_of_nonneg_left h1 hb
  have hright := Int.mul_le_mul_of_nonneg_left h2 ha
  rw [Int.add_mul]
  simp only [Int.add_mul, Int.mul_sub, Int.mul_assoc,
    Int.mul_comm, Int.mul_left_comm] at hleft hright ⊢
  omega

theorem beforeBalanceFirstControls
    (a b C t : Int) (h : (a+b)*t ≤ C) :
    min (a*t) (C-b*t)=a*t := by
  rw [Int.add_mul] at h
  omega

theorem afterBalanceSecondControls
    (a b C t : Int) (h : C ≤ (a+b)*t) :
    min (a*t) (C-b*t)=C-b*t := by
  rw [Int.add_mul] at h
  omega

theorem equalLaneDriftErodesPairwiseGap (c1 c2 beta p q : Int)
    (hp : c1-beta ≤ p ∧ p ≤ c1+beta)
    (hq : c2-beta ≤ q ∧ q ≤ c2+beta) :
    c2-c1-2*beta ≤ q-p := by omega

theorem driftPairExactGap (c1 c2 beta : Int) (h : 0 ≤ beta) :
    ∃ p q : Int, (c1-beta ≤ p ∧ p ≤ c1+beta) ∧
                 (c2-beta ≤ q ∧ q ≤ c2+beta) ∧ q-p=c2-c1-2*beta := by
  exact ⟨c1+beta,c2-beta,by omega⟩

#print axioms weylPhaseCount
#print axioms wholeWordGaugeAlias
#print axioms sameWordSlopeDoesNotSeeOrder
#print axioms relativeGaugeCancel
#print axioms pairRelativeMod
#print axioms amplitudeGuardExclusive
#print axioms optimalFiniteTernaryGrid
#print axioms antipodalSignAlias
#print axioms aSmallestGapAtMostAThird
#print axioms maxMinGuardBalance
#print axioms beforeBalanceFirstControls
#print axioms afterBalanceSecondControls
#print axioms equalLaneDriftErodesPairwiseGap
#print axioms driftPairExactGap

end OrderDiagnostic
