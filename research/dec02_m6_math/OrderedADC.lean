import Capacity
import ThresholdUpper

namespace M6.OrderedADC
open ThresholdLower

/-- On the same Reader type, all ranks 0,...,k-1 can be emitted exactly
iff there are enough ordered cells. The k=0 case is included. -/
theorem exactRanks (s T k : Nat) :
    (∃ r : Reader (2^s) Nat Nat, ∀ x < k, read r M6Upper.atLeast x T = x) ↔
      k ≤ Capacity.capacity s T := by
  constructor
  · rintro ⟨r, good⟩
    cases k with
    | zero => omega
    | succ n =>
      rw [← Capacity.closedForm]
      apply ordered_capacity r M6Upper.atLeast id
      · intro c i hi
        simp only [M6Upper.atLeast, id_eq, decide_eq_true_eq] at *
        omega
      · intro i hi
        simp only [id_eq, good i (by omega), good (i+1) (by omega)]
        omega
  · exact M6Upper.reader_attain T s k

/-- Exact height for all F-bit codes with the same clocked comparator. -/
theorem exactLatency (s T F : Nat) :
    (∃ r : Reader (2^s) Nat Nat, ∀ x < 2^F, read r M6Upper.atLeast x T = x) ↔
      Capacity.ticks s F ≤ T :=
  (exactRanks s T (2^F)).trans (Capacity.inverse s T F)

/-- A cut outside the alphabet is a public constant branch. The comparator
may be wired to any legal threshold on this row, including a repeated one. -/
private def guardSide (k c : Nat) (seen : Bool) : Bool :=
  if c = 0 then true else if c < k then seen else false

private theorem guardSide_correct {k c u : Nat} {seen : Bool} (valid : u < k)
    (internal : 0 < c → c < k → seen = M6Upper.atLeast c u) :
    guardSide k c seen = M6Upper.atLeast c u := by
  by_cases hz : c = 0
  · simp [guardSide, hz, M6Upper.atLeast]
  · by_cases h : c < k
    · simp [guardSide, hz, h, internal (by omega) h]
    · simp [guardSide, hz, h, M6Upper.atLeast, show ¬ c ≤ u by omega]

/-- Compile a rank reader into one that tests only physical thresholds and
emits the public reproduction word. No runtime rank input is required. -/
def certifyReader {H : Nat} {Cut Out : Type} (r : Reader H Nat Nat)
    (k : Nat) (physical : Nat → Cut) (label : Nat → Out) : Reader H Cut Out where
  initial := r.initial
  threshold j q := physical (r.threshold j q)
  branch j q observed :=
    (r.branch j q (guardSide k (r.threshold j q) observed)).map id label
  finish q := label (r.finish q)

theorem read_physical {H k : Nat} {Cut Out X : Type} (r : Reader H Nat Nat)
    (physical : Nat → Cut) (label : Nat → Out) (sensor : Cut → X → Bool)
    (rank : X → Nat) (x : X) (valid : rank x < k)
    (internal : ∀ c, 0 < c → c < k →
      sensor (physical c) x = M6Upper.atLeast c (rank x)) (T : Nat) :
    read (certifyReader r k physical label) sensor x T =
      label (read r M6Upper.atLeast (rank x) T) := by
  have state_eq : ∀ j, run (certifyReader r k physical label) sensor x j =
      (run r M6Upper.atLeast (rank x) j).map id label := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [run, ih]
      cases run r M6Upper.atLeast (rank x) j with
      | inr => rfl
      | inl q =>
        simp [certifyReader, guardSide_correct valid (internal (r.threshold j q))]
  simp only [ThresholdLower.read, state_eq]
  cases run r M6Upper.atLeast (rank x) T <;> rfl

/-- Compile any ordered k-bin quantizer, with arbitrary (possibly repeated)
emission labels and an arbitrary observation type. The interface hypothesis
is only threshold calibration for the k-1 internal cuts. -/
theorem physicalAttainment {Cut Out X : Type} (s T k : Nat)
    (fits : k ≤ Capacity.capacity s T) (physical : Nat → Cut) (label : Nat → Out)
    (sensor : Cut → X → Bool) (rank : X → Nat) (valid : ∀ x, rank x < k)
    (internal : ∀ x c, 0 < c → c < k →
      sensor (physical c) x = M6Upper.atLeast c (rank x)) :
    ∃ r : Reader (2^s) Cut Out, ∀ x, read r sensor x T = label (rank x) := by
  obtain ⟨digitizer, correct⟩ := (exactRanks s T k).2 fits
  refine ⟨certifyReader digitizer k physical label, fun x => ?_⟩
  rw [read_physical digitizer physical label sensor rank x (valid x) (internal x),
    correct _ (valid x)]

#print axioms exactRanks
#print axioms exactLatency
#print axioms read_physical
#print axioms physicalAttainment

end M6.OrderedADC
