import Std.Tactic

/-!
# M7. One-window randomized calibration and an indistinguishable-history example

Run with Lean 4.19.0, standard library only. A policy sees only the history
(and can be given a revealed query as part of that history). A trial selects
one window and observes the score for that window alone. Enumeration of the
two fair-coin branches computes a probability law; it is not a requirement
to execute both branches on a deployed episode.
-/
namespace M7.OneWindow

structure Episode (H : Type) where
  history : H
  correct : Bool → Bool

def asInt (b : Bool) : Int := if b then 1 else 0

/-- Heads implements the candidate and tails the training-frozen comparator. -/
def selected {H : Type} (π f : H → Bool) (h : H) (coin : Bool) : Bool :=
  if coin then π h else f h

def observed {H : Type} (π f : H → Bool) (r : Episode H) (coin : Bool) : Bool :=
  r.correct (selected π f r.history coin)

/-- A win means candidate success on heads or comparator failure on tails. -/
def win {H : Type} (π f : H → Bool) (r : Episode H) (coin : Bool) : Bool :=
  coin == observed π f r coin

def gain {H : Type} (π f : H → Bool) (r : Episode H) : Int :=
  asInt (r.correct (π r.history)) - asInt (r.correct (f r.history))

/-- On a disagreement cell, divide this fair-coin sum by two to obtain
P(win | episode) = (1 + gain) / 2. The identity also holds on agreement. -/
theorem fair_wins {H : Type} (π f : H → Bool) (r : Episode H) :
    asInt (win π f r true) + asInt (win π f r false) = 1 + gain π f r := by
  cases hp : r.correct (π r.history) <;> cases hf : r.correct (f r.history) <;>
    simp [win, observed, selected, gain, hp, hf, asInt]

/-- Agreements have zero comparative effect even before their outcome arrives. -/
def signal {H : Type} (π f : H → Bool) (r : Episode H) (coin : Bool) : Int :=
  if π r.history = f r.history then 0 else 2 * asInt (win π f r coin) - 1

theorem fair_signal {H : Type} (π f : H → Bool) (r : Episode H) :
    signal π f r true + signal π f r false = 2 * gain π f r := by
  by_cases h : π r.history = f r.history
  · simp [signal, gain, h]
  · have hw := fair_wins π f r
    simp only [signal, ite_eq_right h]
    omega

/-- Arbitrary finite mixtures, including repeated histories, arbitrary
correlation of the two latent scores, and any frequency of agreements.
Dividing by twice the nonzero list length gives E[signal] = E[gain]. -/
theorem panel_unbiased {H : Type} (π f : H → Bool) (panel : List (Episode H)) :
    (panel.map (fun r => signal π f r true + signal π f r false)).sum =
      2 * (panel.map (gain π f)).sum := by
  induction panel with
  | nil => simp
  | cons r tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, fair_signal]
    omega

/-! Each of the eight triples below has mass 1/8. H is the old bit; Y is
the unseen target; N is independent fair noise. The good window reports Y,
the bad one reports N. A world swap interchanges which window is good.
Both worlds freeze the same decoder, which outputs its one observed bit. -/
private def bits : List Bool := [false, true]

structure State where
  h : Bool
  y : Bool
  n : Bool

def panel8 : List State :=
  bits.flatMap fun h => bits.flatMap fun y => bits.map fun n => ⟨h, y, n⟩

def raw (aligned : Bool) (s : State) (a : Bool) : Bool :=
  if (a == s.h) == aligned then s.y else s.n

def correctCount (aligned : Bool) (policy : Bool → Bool) : Nat :=
  (panel8.filter (fun s => raw aligned s (policy s.h) == s.y)).length

def observationCount (aligned h a x : Bool) : Nat :=
  (panel8.filter (fun s => (s.h == h) && (raw aligned s a == x))).length

theorem eight_states : panel8.length = 8 := by decide

/-- Even the unlabelled observation obtained by a specified action, jointly
with history, has exactly the same law across these worlds. -/
theorem unlabelled_law (h a x : Bool) :
    observationCount true h a x = 2 ∧ observationCount false h a x = 2 := by
  cases h <;> cases a <;> cases x <;> decide

/-- Every constant action has the same marginal error in both worlds. -/
theorem same_fixed_values (a : Bool) :
    correctCount true (fun _ => a) = 6 ∧ correctCount false (fun _ => a) = 6 := by
  cases a <;> decide

/-- Against either training-fixed action the old-bit rule gains 2/8 in the
aligned world and loses 2/8 in the reversed world. -/
theorem opposite_gains (a : Bool) :
    (correctCount true id : Int) - (correctCount true (fun _ => a) : Int) = 2 ∧
    (correctCount false id : Int) - (correctCount false (fun _ => a) : Int) = -2 := by
  cases a <;> decide

#print axioms fair_wins
#print axioms fair_signal
#print axioms panel_unbiased
#print axioms eight_states
#print axioms unlabelled_law
#print axioms same_fixed_values
#print axioms opposite_gains

end M7.OneWindow
