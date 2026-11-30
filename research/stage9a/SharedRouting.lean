import Init

/-! Finite, rational kernels for shared late-query routing. A word is an
entire table of future actions. No question index is supplied to the encoder.
Only the row scores already averaged over the independent query law are
arguments to the maximisation. -/

namespace EMFloatFormer.Stage9A

/-- Return a maximizing member of a nonempty codebook, including its first word. -/
def winner {W : Type} (score : W → Rat) (first : W) : List W → W
  | [] => first
  | a :: rest =>
    if score (winner score first rest) < score a then a else winner score first rest

theorem winnerMember {W : Type} (score : W → Rat) (first : W) (rest : List W) :
    winner score first rest ∈ first :: rest := by
  induction rest with
  | nil => simp [winner]
  | cons w ws ih =>
    unfold winner
    split <;> simp_all only [List.mem_cons] <;> grind

theorem winnerDominates {W : Type} (score : W → Rat) (first a : W)
    (rest : List W) (ha : a ∈ first :: rest) :
    score a ≤ score (winner score first rest) := by
  induction rest with
  | nil => simp_all [winner]
  | cons w ws ih =>
    simp only [List.mem_cons] at ha
    unfold winner
    by_cases h : a = w
    · subst a; split <;> grind
    · have hm : a ∈ first :: ws := by simp only [List.mem_cons]; grind
      have hh := ih hm
      split <;> grind

def weighted {X : Type} (weight value : X → Rat) : List X → Rat
  | [] => 0
  | x :: xs => weight x * value x + weighted weight value xs

private theorem weightedMonotone {X : Type} (weight f g : X → Rat) (xs : List X)
    (hw : ∀ x, 0 ≤ weight x) (hfg : ∀ x, f x ≤ g x) :
    weighted weight f xs ≤ weighted weight g xs := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    have ht := Rat.mul_nonneg (hw x) (show 0 ≤ g x - f x by have := hfg x; grind)
    simp only [weighted]
    grind

def bestScore {X W : Type} (u : X → W → Rat) (first : W) (rest : List W) (x : X) :
    Rat := u x (winner (u x) first rest)

/-- Finite arbitrary-size codebook, with nonnegative rational row weights. -/
theorem optimalSharedEncoder {X W : Type} (u : X → W → Rat) (weight : X → Rat)
    (xs : List X) (first : W) (rest : List W) (encoder : X → W)
    (hw : ∀ x, 0 ≤ weight x) (legal : ∀ x, encoder x ∈ first :: rest) :
    weighted weight (fun x => u x (encoder x)) xs ≤
      weighted weight (bestScore u first rest) xs := by
  exact weightedMonotone _ _ _ _ hw (fun x => winnerDominates _ _ _ _ (legal x))

/-- Inclusion of codebooks cannot decrease optimal expected reward. -/
theorem codebookMonotone {X W : Type} (u : X → W → Rat) (weight : X → Rat)
    (xs : List X) (first next : W) (rest more : List W) (hw : ∀ x, 0 ≤ weight x)
    (inc : ∀ a ∈ first :: rest, a ∈ next :: more) :
    weighted weight (bestScore u first rest) xs ≤
      weighted weight (bestScore u next more) xs := by
  exact optimalSharedEncoder u weight xs next more (fun x => winner (u x) first rest)
    hw (fun x => inc _ (winnerMember _ _ _))

private theorem addRow {X W : Type} (u : X → W → Rat) (first a : W)
    (rest : List W) (x : X) :
    bestScore u first (a :: rest) x =
    bestScore u first rest x + max 0 (u x a - bestScore u first rest x) := by
  simp only [bestScore, winner]
  split <;> grind

/-- Exact marginal value of extending this codebook by the given single word.
For splitting a bit budget, the outer optimisation can redesign all words. -/
theorem codewordMarginal {X W : Type} (u : X → W → Rat) (weight : X → Rat)
    (xs : List X) (first a : W) (rest : List W) :
    weighted weight (bestScore u first (a :: rest)) xs -
    weighted weight (bestScore u first rest) xs =
    weighted weight (fun x => max 0 (u x a - bestScore u first rest x)) xs := by
  induction xs with
  | nil => simp only [weighted]; grind
  | cons x xs ih =>
    have h := congrArg (fun v : Rat => weight x * v) (addRow u first a rest x)
    simp only [weighted]
    grind

/-- Each coordinate packs its query-weighted signed conditional advantage
and the decoder sign chosen for this question. Zero gap is costless. -/
abbrev Coord := Rat × Bool

def signed (q : Coord) : Rat := if q.2 then q.1 else -q.1
def absGap (q : Coord) : Rat := max q.1 (-q.1)
def wrongCost (q : Coord) : Rat := if signed q < 0 then absGap q else 0

def sumCoord (f : Coord → Rat) : List Coord → Rat
  | [] => 0
  | q :: qs => f q + sumCoord f qs

/-- Full-information signed score minus this word's signed score equals twice
the coordinate-weighted mismatch cost, including biased or erased coordinates. -/
theorem oracleWordRegret (qs : List Coord) :
    sumCoord absGap qs - sumCoord signed qs = 2 * sumCoord wrongCost qs := by
  induction qs with
  | nil => simp only [sumCoord]; grind
  | cons q qs ih =>
    have h : absGap q - signed q = 2 * wrongCost q := by
      rcases q with ⟨d,b⟩
      cases b <;> simp [signed, wrongCost, absGap] <;> split <;> grind
    simp only [sumCoord]
    grind

/-- On one old-observation fibre, enumerate one representative of each
antipodal pair. Equal joint masses and opposite absolute gaps cancel. -/
theorem antipodalFibreZero {X : Type} (weight gap : X → Rat) (flip : X → X)
    (reps : List X) (hm : ∀ x, weight (flip x) = weight x)
    (hs : ∀ x, gap (flip x) = -gap x) :
    weighted (fun _ => 1) (fun x => weight x * gap x + weight (flip x) * gap (flip x)) reps = 0 := by
  induction reps with
  | nil => rfl
  | cons x xs ih =>
    simp only [weighted, hm, hs] at *
    grind

abbrev IQ := Rat × Rat
def rot (r z : IQ) : IQ := (r.1*z.1 - r.2*z.2, r.2*z.1 + r.1*z.2)
def relative (u v : IQ) : IQ := (u.1*v.1 + u.2*v.2, u.2*v.1 - u.1*v.2)

/-- Invariance of old cross-window conjugate products under every rational
unit-circle rotation. This verifies the polynomial identity at rational IQ. -/
theorem relativeUnitRotation (r u v : IQ) (hr : r.1*r.1 + r.2*r.2 = 1) :
    relative (rot r u) (rot r v) = relative u v := by
  apply Prod.ext
  · have h := congrArg (fun s : Rat => s * (u.1*v.1 + u.2*v.2)) hr
    simp only [relative, rot]
    grind
  · have h := congrArg (fun s : Rat => s * (u.2*v.1 - u.1*v.2)) hr
    simp only [relative, rot]
    grind

/-- Two independent binary sign flips have odd-parity probability
q₀(1−qᵢ)+(1−q₀)qᵢ. The signed reliability factors multiply. -/
theorem binaryPilotReliability (q₀ qᵢ : Rat) :
    1 - 2*(q₀*(1-qᵢ) + (1-q₀)*qᵢ) = (1-2*q₀)*(1-2*qᵢ) := by grind

#print axioms winnerMember
#print axioms winnerDominates
#print axioms optimalSharedEncoder
#print axioms codebookMonotone
#print axioms codewordMarginal
#print axioms oracleWordRegret
#print axioms antipodalFibreZero
#print axioms relativeUnitRotation
#print axioms binaryPilotReliability

end EMFloatFormer.Stage9A
