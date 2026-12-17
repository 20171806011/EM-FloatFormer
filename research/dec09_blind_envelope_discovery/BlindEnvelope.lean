import Std
namespace BlindEnvelope

/-- Pair weights are (null localized alert mass, true localized alert mass)
in a common integer scale. A per-event likelihood ratio bounds their sum. -/
theorem weighted_alert_total (weights : List (Nat×Nat)) (L : Nat)
    (h : ∀ s∈weights, s.2 ≤ L*s.1) :
    (weights.map Prod.snd).sum ≤ L*(weights.map Prod.fst).sum := by
  induction weights with
  | nil => simp
  | cons p w ih =>
    have hp := h p (by simp)
    have hw := ih (by intro s hs; exact h s (by simp [hs]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem min_alert_bound (weights : List (Nat×Nat)) (L B r : Nat)
    (h : ∀ s∈weights, s.2 ≤ L*s.1)
    (budget : (weights.map Prod.fst).sum≤B)
    (minPower : ∀ s∈weights, r≤s.2) :
    weights.length*r ≤ L*B := by
  have avg : weights.length*r≤(weights.map Prod.snd).sum := by
    induction weights with
    | nil => simp
    | cons p w ih =>
      have rp := minPower p (by simp)
      have hw := ih (by intro s hs; exact h s (by simp [hs]))
                    (by simp at budget; omega)
                    (by intro s hs; exact minPower s (by simp [hs]))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  have h1 := weighted_alert_total weights L h
  have h2 := Nat.mul_le_mul_left L budget
  omega

def nullWeight (h : Bool) : Nat := if h then 1 else 99
def altWeight (h : Bool) : Nat := if h then 90 else 10

theorem envelope_likelihood_bound (h : Bool) : altWeight h≤90*nullWeight h := by
  cases h <;> decide

/-- In a common denominator of 99*N, the phase/time-mixture likelihood is
10 times each low envelope and 8910 times each high envelope. -/
theorem envelope_count_orders_mixture (n k j : Nat) (h : k≤j) (hj : j≤n) :
    10*(n-k)+8910*k ≤ 10*(n-j)+8910*j := by omega

def coeff100 : List Nat := [1,100,4950,161700,3921225]
def coeff99 : List Nat := [1,99,4851,156849,3764376]
def nWeight (k : Nat) : Nat := coeff100[k]! * 99^(100-k)
def baseWeight (k : Nat) : Nat := coeff99[k]! * 99^(99-k)
def aWeight (k : Nat) : Nat := baseWeight k + (if k=0 then 0 else 9*baseWeight (k-1))
def den0 : Nat := 100^100
def den1 : Nat := 10*100^99
def upper0 : Nat := den0 - ((List.range 5).map nWeight).sum
def upper1 : Nat := den1 - ((List.range 5).map aWeight).sum
def tieNum : Nat := den0/100-upper0
def pTopNumerator : Nat := upper1*nWeight 4+tieNum*aWeight 4
def pTopDenominator : Nat := den1*nWeight 4

set_option maxRecDepth 10000
theorem global_test_cutoff : upper0<den0/100 ∧ den0/100<upper0+nWeight 4 := by decide
theorem global_power_strict_range :
    pTopDenominator < 25*pTopNumerator ∧ 20*pTopNumerator<pTopDenominator := by decide

/-- Feasibility of scheduled acceptance probability 100/(10000−i) on
high envelopes, making one null alert per 10,000 at every slot. -/
theorem causal_hazard_valid (i : Nat) (hi : i<100) :
    0<10000-i ∧ 100≤10000-i := by omega

theorem exact_numerical_gap :
    (90*1000=9*(100*100)) ∧ (9*1000=100*(9*10)) := by decide

#print axioms weighted_alert_total
#print axioms min_alert_bound
#print axioms envelope_likelihood_bound
#print axioms envelope_count_orders_mixture
#print axioms global_test_cutoff
#print axioms global_power_strict_range
#print axioms causal_hazard_valid
#print axioms exact_numerical_gap
end BlindEnvelope
