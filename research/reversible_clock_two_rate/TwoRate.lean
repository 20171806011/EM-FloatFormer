import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

noncomputable section
namespace TwoRate

-- u=2m is an odd occupied-memory weight. Ticks are 1/6 energy units
-- and 1/3 units of time. A cut at j switches before event j (zero indexed).
def sh : List Nat := [1,3,5,7,9,11,13,15,17,17,15,13,11,9,7,5,3]
def lg : List Nat := [1,3,3,3,5,7,9,11,13,15,15,13,11,9,7,5,5,5,3]

def active (b : Bool) (cuts : List Nat) (i : Nat) : Bool :=
  match cuts with
  | [] => b
  | j :: js => if j ≤ i then !(active b js i) else active b js i

def charge (u : Nat) (slow : Bool) := if slow then 9+2*u else 18+u
def duration (_u : Nat) (slow : Bool) : Nat := if slow then 2 else 1

def tally (v : Nat → Bool → Nat) (f : Nat → Bool) (i : Nat) : List Nat → Nat
  | [] => 0
  | h :: r => v h (f i) + tally v f (i+1) r

def eng (l : List Nat) (b : Bool) (cuts : List Nat) := tally charge (active b cuts) 0 l
def tim (l : List Nat) (b : Bool) (cuts : List Nat) := tally duration (active b cuts) 0 l
def pointLB (l : List Nat) := (l.map (fun h => min (charge h false) (charge h true))).sum
def floor3 (a b d : Nat) : Nat → Nat | 0 => a | 1 => b | _+2 => d

theorem pointBound (l : List Nat) (f : Nat → Bool) (i : Nat) :
    pointLB l ≤ tally charge f i l := by
  induction l generalizing i with
  | nil => simp [pointLB, tally]
  | cons x xs ih =>
    change min (charge x false) (charge x true) + pointLB xs ≤
      charge x (f i) + tally charge f (i+1) xs
    apply Nat.add_le_add _ (ih _)
    cases f i
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem sh0 (b : Bool) (_ht : tim sh b [] ≤ 36) : 467 ≤ eng sh b [] := by
  cases b <;> decide
private theorem lg0 (b : Bool) (ht : tim lg b [] ≤ 36) : 485 ≤ eng lg b [] := by
  cases b
  · decide
  · simp [lg, tim, tally, active, duration] at ht

private theorem sh1 : ∀ (b : Bool) (j : Fin 17),
    tim sh b [j.val] ≤ 36 → 447 ≤ eng sh b [j.val] := by decide
private theorem lg1 : ∀ (b : Bool) (j : Fin 19),
    tim lg b [j.val] ≤ 36 → 453 ≤ eng lg b [j.val] := by decide

theorem shortAll (b : Bool) (cuts : List Nat) (hp : ∀ j ∈ cuts, j < 17)
    (ht : tim sh b cuts ≤ 36) : floor3 467 447 435 cuts.length ≤ eng sh b cuts := by
  cases cuts with
  | nil => exact sh0 b ht
  | cons j js =>
    cases js with
    | nil => exact sh1 b ⟨j,hp j (by simp)⟩ ht
    | cons h tl =>
      have hl : pointLB sh = 435 := by decide
      exact hl ▸ pointBound sh (active b (j::h::tl)) 0

theorem longAll (b : Bool) (cuts : List Nat) (hp : ∀ j ∈ cuts, j < 19)
    (ht : tim lg b cuts ≤ 36) : floor3 485 453 433 cuts.length ≤ eng lg b cuts := by
  cases cuts with
  | nil => exact lg0 b ht
  | cons j js =>
    cases js with
    | nil => exact lg1 b ⟨j,hp j (by simp)⟩ ht
    | cons h tl =>
      have hl : pointLB lg = 433 := by decide
      exact hl ▸ pointBound lg (active b (j::h::tl)) 0

theorem attainingShort :
    (eng sh false [], tim sh false []) = (467,17) ∧
    (eng sh true [4], tim sh true [4]) = (447,21) ∧
    (eng sh true [4,13], tim sh true [4,13]) = (435,25) := by decide
theorem attainingLong :
    (eng lg false [], tim lg false []) = (485,19) ∧
    (eng lg true [6], tim lg true [6]) = (453,25) ∧
    (eng lg true [6,13], tim lg true [6,13]) = (433,31) := by decide

def envelope (a b d : ℝ) (c : ℝ) := min (a/6) (min (b/6+c) (d/6+2*c))

theorem envBound {a b d : Nat} (k e : Nat) (h : floor3 a b d k ≤ e) (c : ℝ) (hc : 0 ≤ c) :
    envelope a b d c ≤ (e:ℝ)/6+(k:ℝ)*c := by
  have H := (show ((floor3 a b d k:Nat):ℝ) ≤ (e:ℝ) by exact_mod_cast h)
  cases k with
  | zero =>
    simp only [floor3] at H
    exact le_trans (min_le_left _ _) (by push_cast; linarith)
  | succ k =>
    cases k with
    | zero =>
      simp only [floor3] at H
      exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (by push_cast; linarith)
    | succ k =>
      simp only [floor3] at H
      have hkc : 0 ≤ (k:ℝ)*c := mul_nonneg (Nat.cast_nonneg k) hc
      exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (by push_cast; linarith)

def bestS := envelope 467 447 435
def bestL := envelope 485 453 433

set_option linter.unusedTactic false in
theorem compareEnvelopes (c : ℝ) :
    (bestL c < bestS c ↔ c < 7/3) ∧
    (bestL c = bestS c ↔ c = 7/3) ∧
    (bestL c > bestS c ↔ c > 7/3) := by
  unfold bestL bestS envelope
  simp only [min_def]
  split_ifs <;> constructor <;> (try constructor) <;> (try constructor) <;> intro <;> linarith

theorem totals : sh.length = 17 ∧ sh.sum = 161 ∧ lg.length = 19 ∧ lg.sum = 143 := by decide

theorem sharedClock (t : ℝ) (ht : 0 < t) :
    19/t+(143/2)*t < 17/t+(161/2)*t ↔ 2 < 9*t^2 := by
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    field_simp
    nlinarith

theorem fixedHalf :
    (19:ℝ)/(1/2)+(143/2)*(1/2) = 295/4 ∧
    (17:ℝ)/(1/2)+(161/2)*(1/2) = 297/4 := by norm_num

theorem shortBeatsAnyUniform (t : ℝ) (ht : 0 < t) :
    (435:ℝ)/6 < 17/t+(161/2)*t := by
  have h : 0 < (322*t-145)^2 + 871 := by positivity
  field_simp
  nlinarith

#print axioms pointBound
#print axioms shortAll
#print axioms longAll
#print axioms attainingShort
#print axioms attainingLong
#print axioms envBound
#print axioms compareEnvelopes
#print axioms totals
#print axioms sharedClock
#print axioms fixedHalf
#print axioms shortBeatsAnyUniform
end TwoRate
