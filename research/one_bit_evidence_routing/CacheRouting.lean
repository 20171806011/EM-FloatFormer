import Std

/-!
Finite routing with one fixed question and two candidate observations.
Each row stores (probability of this cache stratum) times the conditional
expected loss for each action. Multiplying by a common normalization does
not change the identity. Rational weights cover finite empirical panels
with rational losses. Only the choice of action is restricted: both policies
use the same conditional loss table, including access to the cache at decoding.
-/

namespace EMFloatFormer.CacheRouting

abbrev Row := Rat × Rat

/-- Sum a cost or a regret across cache strata. -/
def total (f : Row → Rat) : List Row → Rat
  | [] => 0
  | row :: rows => f row + total f rows

/-- Expected loss if the action can depend on the cache. -/
def cacheRisk (rows : List Row) : Rat :=
  total (fun r => min r.1 r.2) rows

/-- Expected loss of the better of the two fixed actions. -/
def fixedRisk (rows : List Row) : Rat :=
  min (total Prod.fst rows) (total Prod.snd rows)

/-- Per-stratum excess of always choosing the first or second action. -/
def firstExcess (r : Row) : Rat := max (r.1 - r.2) 0
def secondExcess (r : Row) : Rat := max (r.2 - r.1) 0

private theorem decompose (rows : List Row) :
    total Prod.fst rows = cacheRisk rows + total firstExcess rows ∧
    total Prod.snd rows = cacheRisk rows + total secondExcess rows := by
  induction rows with
  | nil => simp [total, cacheRisk] <;> grind
  | cons row rows ih =>
    simp only [cacheRisk, total] at *
    unfold firstExcess secondExcess at *
    grind

/-- Exact cost of forcing a common action across an arbitrary finite panel. -/
theorem routingGain (rows : List Row) :
    fixedRisk rows - cacheRisk rows =
      min (total firstExcess rows) (total secondExcess rows) := by
  have h := decompose rows
  unfold fixedRisk
  grind

private theorem total_nonneg (f : Row → Rat) (hf : ∀ r, 0 ≤ f r)
    (rows : List Row) : 0 ≤ total f rows := by
  induction rows with
  | nil => simp [total]
  | cons row rows ih =>
    simp only [total]
    have h := hf row
    grind

private theorem total_pos_iff (f : Row → Rat) (hf : ∀ r, 0 ≤ f r)
    (rows : List Row) :
    0 < total f rows ↔ ∃ r ∈ rows, 0 < f r := by
  induction rows with
  | nil => simp [total]
  | cons row rows ih =>
    have hhead := hf row
    have htail := total_nonneg f hf rows
    have hsum : 0 < f row + total f rows ↔ 0 < f row ∨ 0 < total f rows := by
      grind
    simp only [total, hsum, ih, List.mem_cons]
    grind

/-- Strict improvement requires positive mass favoring each action strictly. -/
theorem strictGainIff (rows : List Row) :
    0 < fixedRisk rows - cacheRisk rows ↔
      (∃ r ∈ rows, r.2 < r.1) ∧ (∃ r ∈ rows, r.1 < r.2) := by
  rw [routingGain]
  have hfirst := total_pos_iff firstExcess (by intro r; unfold firstExcess; grind) rows
  have hsecond := total_pos_iff secondExcess (by intro r; unfold secondExcess; grind) rows
  have hf (r : Row) : 0 < firstExcess r ↔ r.2 < r.1 := by unfold firstExcess; grind
  have hs (r : Row) : 0 < secondExcess r ↔ r.1 < r.2 := by unfold secondExcess; grind
  simp only [hf] at hfirst
  simp only [hs] at hsecond
  grind

/-- With opposite preferences in two strata, the smaller weighted margin
is exactly the cost of hiding the cache from the routing policy. -/
theorem twoStrataCrossing (a b c d : Rat) (hab : a ≤ b) (hdc : d ≤ c) :
    fixedRisk [(a,b), (c,d)] - cacheRisk [(a,b), (c,d)] = min (b-a) (c-d) := by
  simp [fixedRisk, cacheRisk, total]
  grind

/-! The following identities use rewards. Subtracting each stratum's reward
for window B only changes the common baseline. The equal-mass strata then
have A-minus-B rewards d and e, and the router picks A with probabilities
p and q in the respective strata. -/

/-- Matched reward relative to always choosing B. -/
def matched (p q d e : Rat) : Rat := (p * d + q * e) / 2

/-- Keep the two marginals and sample the action independently of the stratum. -/
def independent (p q d e : Rat) : Rat := (p + q) * (d + e) / 4

/-- Reward of the better fixed window, relative to always choosing B. -/
def bestFixed (d e : Rat) : Rat := max 0 ((d + e) / 2)

/-- Association with the old waveform changes reward by a covariance.
These polynomial identities also hold without probability range premises. -/
theorem pairedIndependentDifference (p q d e : Rat) :
    matched p q d e - independent p q d e = (p - q) * (d - e) / 4 := by
  unfold matched independent
  grind

/-- An independent resampling is a potentially weaker comparator than
using the best fixed action for this question. -/
theorem independentLeBestFixed (p q d e : Rat)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    independent p q d e ≤ bestFixed d e := by
  unfold independent bestFixed
  have hlo : 0 ≤ p + q := by grind
  have hhi : 0 ≤ 2 - (p + q) := by grind
  by_cases h : 0 ≤ d + e
  · have ht := Rat.mul_nonneg hhi h
    grind
  · have hn : 0 ≤ -(d + e) := by grind
    have ht := Rat.mul_nonneg hlo hn
    grind

/-- A positive swap diagnostic can coexist with underperformance relative to
the best fixed window. Both comparisons use the same matched router. -/
theorem oppositeSignsExample :
    matched 0 1 (1/10) (3/10) - independent 0 1 (1/10) (3/10) = 1/20 ∧
    matched 0 1 (1/10) (3/10) - bestFixed (1/10) (3/10) = -(1/20) := by
  unfold matched independent bestFixed
  grind

#print axioms routingGain
#print axioms strictGainIff
#print axioms twoStrataCrossing
#print axioms pairedIndependentDifference
#print axioms independentLeBestFixed
#print axioms oppositeSignsExample

end EMFloatFormer.CacheRouting
