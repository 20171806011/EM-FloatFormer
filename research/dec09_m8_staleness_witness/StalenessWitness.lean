import Std
set_option autoImplicit false

namespace StalenessWitness

def step (t atTime : Nat) (amp : Int) : Int := if atTime ≤ t then amp else 0

def raw (t sourceTime clockTime : Nat) (gap bias : Int) : Int :=
  step t sourceTime gap + step t clockTime bias

theorem cancellationAllTimes (t a : Nat) (gap : Int) :
    raw t a a gap (-gap) = 0 := by
  unfold raw step
  split <;> omega

theorem noAnticipatingEitherJump (t a b : Nat) (gap bias : Int) (ha : t < a) (hb : t < b) :
    raw t a b gap bias = 0 := by
  have ga : ¬ a ≤ t := by omega
  have gb : ¬ b ≤ t := by omega
  simp [raw, step, ga, gb]

theorem oppositeLifetimeSamePassiveReport (t a b : Nat) (gap : Int) :
    raw t a a gap (-gap) = raw t b b gap (-gap) := by
  simp [cancellationAllTimes]

theorem adjacentLifetimeAnchor (t a : Nat) (h : t ≠ a) (gap : Int) :
    step t a (-gap) = step t (a+1) (-gap) := by
  unfold step
  split <;> split <;> omega

theorem adjacentLifetimeAtSeparatingTime (a : Nat) (gap : Int) (h : gap ≠ 0) :
    step a a (-gap) ≠ step a (a+1) (-gap) := by
  have h' : ¬ a+1 ≤ a := by omega
  simp [step,h',h]

theorem rawEndpointAliasIff (gap B : Int) (hg : 0 ≤ gap) (hB : 0 ≤ B) :
    (∃ safe stale : Int, -B ≤ safe ∧ safe ≤ 0 ∧ -B ≤ stale ∧ stale ≤ 0 ∧
      safe=gap+stale) ↔ gap ≤ B := by
  constructor
  · intro h
    obtain ⟨safe,stale,hh⟩ := h
    omega
  · intro h
    exact ⟨0,-gap,by omega⟩

def sq (x : Int) : Int := x*x

def endpointDistance (p q gap s : Int) : Int := p*sq (gap-s)+q*sq s

theorem scaleEndpointDistance (p q gap s : Int) :
    (p+q)*endpointDistance p q gap s =
      sq ((p+q)*s-p*gap)+p*q*sq gap := by
  simp only [endpointDistance, sq, Int.sub_mul, Int.mul_sub, Int.add_mul,
    Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

theorem nearerGapHasSmallerSquaredDistance (x y : Int)
    (h0 : 0 ≤ x) (hxy : x ≤ y) : sq x ≤ sq y := by
  unfold sq
  have hy : 0 ≤ y := by omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hxy h0)
    (Int.mul_le_mul_of_nonneg_left hxy hy)

theorem leftOfStationarityOptimumAtBoundary
    (p q gap B s : Int) (hpq : 0 < p+q) (hB : (p+q)*B ≤ p*gap)
    (hs : s ≤ B) :
    endpointDistance p q gap B ≤ endpointDistance p q gap s := by
  have hspq := Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt hpq)
  have h0 : 0 ≤ p*gap-(p+q)*B := by omega
  have hle : p*gap-(p+q)*B ≤ p*gap-(p+q)*s := by omega
  have hsq := nearerGapHasSmallerSquaredDistance _ _ h0 hle
  have hc1 := scaleEndpointDistance p q gap B
  have hc2 := scaleEndpointDistance p q gap s
  have sy (a b : Int) : sq (a-b) = sq (b-a) := by
    simp only [sq, Int.sub_mul, Int.mul_sub, Int.mul_comm]
    omega
  rw [sy (p*gap) ((p+q)*B), sy (p*gap) ((p+q)*s)] at hsq
  apply Int.le_of_not_gt
  intro hn
  have hc := Int.mul_lt_mul_of_pos_left hn hpq
  omega

theorem zeroNetBiasUnchangedByIntercept (w q x b r : Int) (h : w+q=0) :
    w*(x+b)+q*(r+b)=w*x+q*r := by
  have hb : (w+q)*b=0 := by simp [h]
  rw [Int.add_mul] at hb
  simp only [Int.mul_add]
  omega

theorem safeLinearScoreBound (w q b : Int) (hw : 0 ≤ w+q) (hb : b≤0) :
    w*b+q*b ≤ 0 := by
  have hh := Int.mul_nonpos_of_nonneg_of_nonpos hw hb
  simpa [Int.add_mul] using hh

theorem earlyAnchorsSameAtLatestJump (t T : Nat) (h : t<T) (gap drift : Int) :
    step t T (0:Int)=step t T drift ∧
    raw t (T+1) (T+1) gap 0 = raw t T T gap drift := by
  have hc : ¬ T ≤ t := by omega
  have hnext : ¬ T+1 ≤ t := by omega
  simp [raw, step, hc, hnext]

theorem maximumGapImpliesBudget (gaps : List Nat) (block : Nat)
    (h : ∀ x ∈ gaps, x≤block) :
    gaps.sum ≤ gaps.length*block := by
  induction gaps with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (by
      intro a ha
      exact h a (by simp [ha]))
    simp [List.sum_cons, Nat.add_mul]
    omega

theorem noThresholdChangeBeforeAnchor (s t a : Nat) (ht : t < a) (hs : s≤t) (gap : Int) :
    step s a (-gap) = 0 := by
  have h : ¬ a≤s := by omega
  simp [step,h]

#print axioms cancellationAllTimes
#print axioms noAnticipatingEitherJump
#print axioms oppositeLifetimeSamePassiveReport
#print axioms adjacentLifetimeAnchor
#print axioms adjacentLifetimeAtSeparatingTime
#print axioms rawEndpointAliasIff
#print axioms scaleEndpointDistance
#print axioms nearerGapHasSmallerSquaredDistance
#print axioms leftOfStationarityOptimumAtBoundary
#print axioms zeroNetBiasUnchangedByIntercept
#print axioms safeLinearScoreBound
#print axioms earlyAnchorsSameAtLatestJump
#print axioms maximumGapImpliesBudget
#print axioms noThresholdChangeBeforeAnchor

end StalenessWitness
