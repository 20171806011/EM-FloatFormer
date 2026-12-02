import Capacity

/-!
The input x is the ordered bin rank. A program can only compare x with a
threshold specified by the public layer number and its bounded live state.
Fin H is the entire input-dependent live state. An emitted word is final.
-/
namespace M6Upper

inductive Action (H : Nat) where
  | emit (value : Nat)
  | go (state : Fin H)

structure Instruction (H : Nat) where
  cut : Nat
  left : Action H
  right : Action H

inductive Machine (H : Nat) : Nat → Type where
  | done (output : Fin H → Nat) : Machine H 0
  | layer {n : Nat} (code : Fin H → Instruction H) (tail : Machine H n) :
      Machine H (n + 1)

def Machine.run {H n : Nat} (program : Machine H n) (q : Fin H) (x : Nat) :
    Nat × Nat :=
  match program with
  | .done output => (output q, 0)
  | .layer code tail =>
    let i := code q
    match (if x < i.cut then i.left else i.right) with
    | .emit y => (y, 1)
    | .go q' =>
      let r := tail.run q' x
      (r.1, r.2 + 1)

theorem Machine.latency {H n : Nat} (p : Machine H n) (q : Fin H) (x : Nat) :
    (p.run q x).2 ≤ n := by
  induction p generalizing q with
  | done => simp [Machine.run]
  | @layer n code tail ih =>
    simp only [Machine.run]
    split
    next => omega
    next => exact Nat.succ_le_succ (ih _)

/-- Choose a valid state even for unreachable rows of the public code table. -/
def state (s b : Nat) : Fin (2 ^ s) :=
  ⟨b % 2 ^ s, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

theorem state_val {s b : Nat} (h : b < 2 ^ s) : (state s b).val = b :=
  Nat.mod_eq_of_lt h

/-- At public offset j, test for the first as-yet-unemitted bin in the block. -/
def scan (s length : Nat) : (j remaining : Nat) → Machine (2 ^ s) remaining
  | j, 0 => .done (fun q => q.val * length + j)
  | j, n + 1 =>
    .layer (fun q =>
      let y := q.val * length + j
      ⟨y + 1, .emit y, .go q⟩) (scan s length (j + 1) n)

theorem scan_correct (s length j n : Nat) (q : Fin (2 ^ s)) (x : Nat)
    (lo : q.val * length + j ≤ x) (hi : x ≤ q.val * length + j + n) :
    ((scan s length j n).run q x).1 = x := by
  induction n generalizing j with
  | zero => simp [scan, Machine.run]; omega
  | succ n ih =>
    by_cases h : x < q.val * length + j + 1
    · simp [scan, Machine.run, h]; omega
    · simp [scan, Machine.run, h]
      apply ih <;> omega

/-- Prepend k levels of bisection. The state b stores the leftmost possible
block; the number of remaining possible blocks is a public power of two. -/
def bisect {t : Nat} (s length : Nat) (tail : Machine (2 ^ s) t) :
    (k : Nat) → Machine (2 ^ s) (t + k)
  | 0 => tail
  | k + 1 =>
    .layer (fun q =>
      let mid := q.val + 2 ^ k
      ⟨mid * length, .go q, .go (state s mid)⟩) (bisect s length tail k)

theorem bisect_correct {s length t : Nat} (tail : Machine (2 ^ s) t)
    (k x : Nat)
    (finish : ∀ b : Fin (2 ^ s), b.val * length ≤ x → x < (b.val + 1) * length →
      (tail.run b x).1 = x)
    (q : Fin (2 ^ s)) (space : q.val + 2 ^ k ≤ 2 ^ s)
    (lo : q.val * length ≤ x) (hi : x < (q.val + 2 ^ k) * length) :
    ((bisect s length tail k).run q x).1 = x := by
  induction k generalizing q with
  | zero => exact finish q lo (by simpa using hi)
  | succ k ih =>
    have step : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have mid : q.val + 2 ^ k < 2 ^ s := by omega
    by_cases before : x < (q.val + 2 ^ k) * length
    · simp [bisect, Machine.run, before]
      exact ih q (by omega) lo before
    · simp [bisect, Machine.run, before]
      apply ih <;> rw [state_val mid]
      · omega
      · omega
      · simpa [step, Nat.add_assoc] using hi

def converter (t s : Nat) : Machine (2 ^ s) t :=
  let m := min t s
  let d := t - m
  have budget : d + m = t := Nat.sub_add_cancel (Nat.min_le_left t s)
  budget ▸ bisect s (d + 1) (scan s (d + 1) 0 d) m

theorem converter_correct (t s x : Nat) (valid : x < M6.Capacity.capacity s t) :
    ((converter t s).run (state s 0) x).1 = x := by
  let m := min t s
  let d := t - m
  let tail := scan s (d + 1) 0 d
  have budget : d + m = t := Nat.sub_add_cancel (Nat.min_le_left t s)
  have atZero : (state s 0).val = 0 := state_val (Nat.pow_pos (by decide))
  have raw : ((bisect s (d+1) tail m).run (state s 0) x).1 = x := by
    apply bisect_correct
    · intro q hq hq'
      apply scan_correct <;> simp [Nat.add_mul] at * <;> omega
    · rw [atZero, Nat.zero_add]
      exact Nat.pow_le_pow_right (by decide) (Nat.min_le_right t s)
    · simp [atZero]
    · simpa [atZero, M6.Capacity.capacity, m, d, Nat.add_comm 1] using valid
  have cast_run {a b : Nat} (e : a = b) (p : Machine (2 ^ s) a) :
      ((e ▸ p : Machine (2 ^ s) b).run (state s 0) x) = p.run (state s 0) x := by
    cases e
    rfl
  unfold converter
  rw [cast_run]
  exact raw

/-- A smaller alphabet uses the same converter on its valid ranks. -/
theorem attain (t s k : Nat) (fits : k ≤ M6.Capacity.capacity s t) :
    ∃ p : Machine (2 ^ s) t, ∃ q : Fin (2 ^ s),
      ∀ x, x < k → (p.run q x).1 = x ∧ (p.run q x).2 ≤ t :=
  ⟨converter t s, state s 0, fun x hx =>
    ⟨converter_correct t s x (Nat.lt_of_lt_of_le hx fits), Machine.latency _ _ _⟩⟩

/-! Compile the layered syntax to the same reader type as the converse. -/
open M6.ThresholdLower

def atLeast (cut x : Nat) : Bool := decide (cut ≤ x)

private structure Table (H : Nat) where
  code : Nat → Fin H → Instruction H
  terminal : Fin H → Nat

private def Table.prepend {H : Nat} (i : Fin H → Instruction H) (tail : Table H) :
    Table H :=
  ⟨(fun j => match j with | 0 => i | k+1 => tail.code k), tail.terminal⟩

private def Action.result {H : Nat} : Action H → Sum (Fin H) Nat
  | .go s => .inl s
  | .emit y => .inr y

private def Table.reader {H : Nat} (z : Table H) (q : Fin H) : Reader H Nat Nat where
  initial := q
  threshold j s := (z.code j s).cut
  branch j s b := (if b then (z.code j s).right else (z.code j s).left).result
  finish := z.terminal

private def first {H : Nat} (i : Fin H → Instruction H) (q : Fin H) (x : Nat) :
    Action H := if x < (i q).cut then (i q).left else (i q).right

private theorem run_prepend {H : Nat} (z : Table H) (i : Fin H → Instruction H)
    (q : Fin H) (x j : Nat) :
    run ((z.prepend i).reader q) atLeast x (j+1) =
      match first i q x with
      | .go q' => run (z.reader q') atLeast x j
      | .emit y => .inr y := by
  induction j with
  | zero =>
    simp only [run, Table.reader, Table.prepend, atLeast, decide_eq_true_eq, first]
    by_cases h : x < (i q).cut
    · simp only [h, if_true, Nat.not_le_of_lt h, if_false]
      cases (i q).left <;> rfl
    · simp only [h, if_false, Nat.le_of_not_gt h, if_true]
      cases (i q).right <;> rfl
  | succ j ih =>
    rw [run, ih]
    cases h : first i q x with
    | emit => rfl
    | go q' =>
      simp only [run]
      cases run (z.reader q') atLeast x j <;> rfl

private def machineTable {H n : Nat} : Machine H n → Table H
  | .done f => ⟨fun _ s => ⟨0, .go s, .go s⟩, f⟩
  | .layer i tail => (machineTable tail).prepend i

/-- The public threshold, branches and terminal word have no access to the input
outside the one comparator. This is the Reader used by the lower bound. -/
def toReader {H n : Nat} (p : Machine H n) (q : Fin H) : Reader H Nat Nat :=
  (machineTable p).reader q

theorem toReader_correct {H n : Nat} (p : Machine H n) (q : Fin H) (x : Nat) :
    read (toReader p q) atLeast x n = (p.run q x).1 := by
  induction p generalizing q with
  | done => rfl
  | @layer n i tail ih =>
    simp only [M6.ThresholdLower.read, toReader, machineTable, run_prepend, Machine.run]
    change ((match first i q x with
      | .go q' => run ((machineTable tail).reader q') atLeast x n
      | .emit y => .inr y).elim _ _) =
      (match first i q x with
      | .emit y => (y, 1)
      | .go q' => ((tail.run q' x).1, (tail.run q' x).2 + 1)).1
    cases first i q x with
    | emit => rfl
    | go q' => exact ih q'

theorem reader_attain (t s k : Nat) (fits : k ≤ M6.Capacity.capacity s t) :
    ∃ reader : Reader (2 ^ s) Nat Nat, ∀ x, x < k → read reader atLeast x t = x := by
  refine ⟨toReader (converter t s) (state s 0), ?_⟩
  intro x hx
  rw [toReader_correct]
  exact converter_correct t s x (Nat.lt_of_lt_of_le hx fits)

#print axioms Machine.latency
#print axioms state_val
#print axioms scan_correct
#print axioms bisect_correct
#print axioms converter_correct
#print axioms attain
#print axioms toReader_correct
#print axioms reader_attain

end M6Upper
