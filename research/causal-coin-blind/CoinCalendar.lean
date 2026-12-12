import Mathlib.Data.Nat.Find
import CoinPairs

noncomputable section
namespace Needle

def sizeAt (j : ℕ) := j+8
def duration (j : ℕ) := (sizeAt j + sizeAt j) * 2^sizeAt j

def startAt : ℕ → ℕ
  | 0 => 5
  | j+1 => startAt j + duration j

theorem duration_pos (j : ℕ) : 0 < duration j := by
  unfold duration sizeAt
  positivity

theorem start_strict : StrictMono startAt := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [startAt]
  exact Nat.lt_add_of_pos_right (duration_pos i)

theorem time_unbounded (t : ℕ) : ∃ j, t < startAt (j+1) :=
  ⟨t,lt_of_lt_of_le (Nat.lt_succ_self t) (start_strict.id_le _)⟩

def stage (t : ℕ) := Nat.find (time_unbounded t)

theorem stage_of {j t : ℕ} (l : startAt j ≤ t) (u : t < startAt (j+1)) :
    stage t = j := by
  apply (Nat.find_eq_iff _).mpr
  exact ⟨u,fun i h => not_lt_of_ge ((start_strict.monotone h).trans l)⟩

def tuned : Device Tag where
  start := short.start
  write := short.write
  read t s := if t = 3 then pick s (15/56) (3/8) (7/10) else
    if t = 4 then pick s (1/4) (3/5) (3/4) else short.read t s
  valid t s := by
    split
    · cases s <;> norm_num [pick]
    split
    · cases s <;> norm_num [pick]
    exact short.valid _ _

def earlyGate (t : ℕ) : Gate :=
  ⟨tuned.write t,tuned.read (t+1),tuned.valid (t+1)⟩

/-- Public clock only. The stage number is the first whose end exceeds t. -/
def calendar (t : ℕ) : Gate :=
  if t < 5 then earlyGate t else
  let j := stage t
  let m := sizeAt j
  let i := (t-startAt j) % (m+m)
  if i < m then gate true m i else gate false m (i-m)

def lesson : Device Tag where
  start := short.start
  write t := (calendar t).write
  read
    | 0 => short.read 0
    | t+1 => (calendar t).read
  valid t s := by
    cases t with
    | zero => exact short.valid _ _
    | succ t => exact (calendar t).valid s

theorem clock_gate {j m k i : ℕ} (e : m = sizeAt j) (l : k < 2^m) (u : i < m+m) :
    calendar (startAt j + (m+m)*k + i) =
      if i < m then gate true m i else gate false m (i-m) := by
  have a : 5 ≤ startAt j := start_strict.monotone (Nat.zero_le j)
  have b := Nat.mul_le_mul_left (m+m) l
  rw [Nat.mul_succ] at b
  have c : startAt j + (m+m)*k + i < startAt (j+1) := by
    rw [startAt,duration,← e]
    omega
  rw [calendar,ite_eq_right (by omega : ¬startAt j+(m+m)*k+i < 5)]
  have h := stage_of (j := j) (by omega) c
  simp only [h,← e,show startAt j + (m+m)*k + i - startAt j = (m+m)*k+i by omega,
    Nat.mul_add_mod,Nat.mod_eq_of_lt u]

theorem at_pairs (j : ℕ) : Pairs lesson (startAt j) (sizeAt j) (2^sizeAt j) := by
  intro k l
  constructor
  · intro i u
    have h := (clock_gate (j := j) (i := i) rfl l (by omega)).trans (ite_eq_left u)
    exact ⟨congrArg Gate.write h,congrArg Gate.read h⟩
  intro i u
  have h := clock_gate (j := j) (i := sizeAt j+i) rfl l (by omega)
  rw [ite_eq_right (by omega : ¬sizeAt j+i < sizeAt j),Nat.add_sub_cancel_left,
    ← Nat.add_assoc] at h
  exact ⟨congrArg Gate.write h,congrArg Gate.read h⟩

theorem shared_start (x : Word) (l : x.length ≤ 5) : state lesson x = state tuned x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    simp at l
    rw [one_write,one_write,ih (by omega)]
    change (calendar x.length).write _ _ = _
    rw [calendar,ite_eq_left (by omega : x.length < 5)]
    rfl

theorem same_early (x : Word) (l : x.length ≤ 5) : out lesson x = out tuned x := by
  rw [out,out,shared_start x l]
  cases v : x.length with
  | zero => rfl
  | succ t =>
    change (calendar t).read _ = _
    rw [calendar,ite_eq_left (by omega : t < 5)]
    rfl

theorem start_ready : Ready lesson (startAt 0) := by
  intro x l
  change x.length = 5 at l
  rw [same_early _ l.le,shared_start _ l.le,out,l]
  cases state tuned x <;> rfl

theorem early_ceiling {n : ℕ} {x : Word} (u : x.length+n ≤ 5) :
    ceilingCost lesson n x = ceilingCost tuned n x := by
  induction n generalizing x with
  | zero => rw [ceilingCost,ceilingCost,loss,loss,same_early x (by omega)]
  | succ n ih =>
    rw [ceilingCost,ceilingCost,loss,loss,same_early x (by omega),
      ih (x := x++[false]) (by simp;omega),ih (x := x++[true]) (by simp;omega)]

end Needle

#print axioms Needle.duration_pos
#print axioms Needle.start_strict
#print axioms Needle.time_unbounded
#print axioms Needle.stage_of
#print axioms Needle.clock_gate
#print axioms Needle.at_pairs
#print axioms Needle.shared_start
#print axioms Needle.same_early
#print axioms Needle.start_ready
#print axioms Needle.early_ceiling
