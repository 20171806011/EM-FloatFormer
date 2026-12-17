import Std

/-!
Finite one-bit routing, with rational row and question weights. The decoder has
two fixed codewords. An encoder observes the sample and chooses the word before
the question is revealed. Each word specifies its action for every question.
-/

namespace EMFloatFormer.OneBit

def magnitude (x : Rat) : Rat := max x (-x)

def weightedSum {α : Type} (w f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => w x * f x + weightedSum w f xs

/-- Score of a fixed encoder, given the two expected codeword utilities at x. -/
def encoded {α : Type} (a b : α → Rat) (e : α → Bool) (x : α) : Rat :=
  if e x then a x else b x

/-- Deterministic optimal encoder for the fixed codebook; ties go to B. -/
def bestBit {α : Type} (a b : α → Rat) (x : α) : Bool := decide (b x < a x)

private theorem bestAt {α : Type} (a b : α → Rat) (x : α) :
    encoded a b (bestBit a b) x = max (a x) (b x) := by
  unfold encoded bestBit
  by_cases h : b x < a x
  · simp [h]; grind
  · simp [h]; grind

/-- The optimal encoder is chosen once per sample, independently of which
question will later be asked. No other encoding beats it at nonnegative weights. -/
theorem bestBitDominates {α : Type} (w a b : α → Rat) (xs : List α)
    (hw : ∀ x, 0 ≤ w x) (e : α → Bool) :
    weightedSum w (encoded a b e) xs ≤ weightedSum w (encoded a b (bestBit a b)) xs := by
  induction xs with
  | nil => simp [weightedSum]
  | cons x xs ih =>
    have hg : encoded a b e x ≤ max (a x) (b x) := by
      unfold encoded
      split <;> grind
    have ht := Rat.mul_nonneg (hw x) (show 0 ≤ max (a x) (b x) - encoded a b e x by grind)
    simp only [weightedSum, bestAt]
    grind

/-- Relative to the arithmetic mean of the two fixed words, choosing the best
word adds exactly half the weighted absolute score difference. -/
theorem bestBitGain {α : Type} (w a b : α → Rat) (xs : List α) :
    weightedSum w (encoded a b (bestBit a b)) xs -
      weightedSum w (fun x => (a x + b x) / 2) xs =
      weightedSum w (fun x => magnitude (a x - b x)) xs / 2 := by
  induction xs with
  | nil => simp only [weightedSum]; grind
  | cons x xs ih =>
    simp only [weightedSum, bestAt]
    have hx : 2 * max (a x) (b x) = a x + b x + magnitude (a x - b x) := by
      unfold magnitude
      grind
    have he := congrArg (fun v : Rat => w x * v) hx
    grind

/-- One coordinate of a fixed codebook. The centered utility is s times the
signed gap, where s is +1 or -1. Weights for the query law, and a factor 1/2
when gap denotes the full A-minus-B reward, can be absorbed into this field. -/
structure Coordinate where
  gap : Rat
  wordA : Bool
  wordB : Bool

def signedScore (positive : Bool) (d : Rat) : Rat := if positive then d else -d

def scoreA (q : Coordinate) : Rat := signedScore q.wordA q.gap
def scoreB (q : Coordinate) : Rat := signedScore q.wordB q.gap
def common (q : Coordinate) : Rat := if q.wordA = q.wordB then scoreA q else 0
def oriented (q : Coordinate) : Rat := if q.wordA = q.wordB then 0 else scoreA q

def scoreSum (f : Coordinate → Rat) : List Coordinate → Rat
  | [] => 0
  | q :: qs => f q + scoreSum f qs

private theorem coordinateSplit (q : Coordinate) :
    scoreA q = common q + oriented q ∧ scoreB q = common q - oriented q := by
  rcases q with ⟨d, a, b⟩
  cases a <;> cases b <;> simp [common, oriented, scoreA, scoreB, signedScore] <;> grind

private theorem wordSplit (qs : List Coordinate) :
    scoreSum scoreA qs = scoreSum common qs + scoreSum oriented qs ∧
    scoreSum scoreB qs = scoreSum common qs - scoreSum oriented qs := by
  induction qs with
  | nil => simp only [scoreSum]; grind
  | cons q qs ih =>
    have h := coordinateSplit q
    simp only [scoreSum]
    grind

/-- For two arbitrary binary codewords, agreement coordinates give a common
score. Only the absolute value of the single oriented sum on disagreement
coordinates contributes the sample-dependent choice between the words. -/
theorem bestOfTwoWords (qs : List Coordinate) :
    max (scoreSum scoreA qs) (scoreSum scoreB qs) =
      scoreSum common qs + magnitude (scoreSum oriented qs) := by
  have h := wordSplit qs
  unfold magnitude
  grind

#print axioms bestBitDominates
#print axioms bestBitGain
#print axioms bestOfTwoWords

end EMFloatFormer.OneBit
