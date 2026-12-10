import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Concrete reversible line schedules, midpoint accounting, and the sign of the
closed-form energy difference. Vertices are numbered 1 through n. -/
namespace Pebbles

structure Trace where
  marked : List Nat
  peak : Nat
  /-- Twice the average of the endpoint occupancies of each step. -/
  charges : List Nat
deriving DecidableEq, Repr

/-- Input 0 is always available for vertex 1. An operation toggles a single
vertex with its predecessor present, symmetrically for creation and uncompute. -/
def follow (n : Nat) (s : Trace) : List Nat → Option Trace
  | [] => some s
  | i :: rest =>
    if 0 < i ∧ i ≤ n ∧ (i = 1 ∨ i-1 ∈ s.marked) then
      let m := if i ∈ s.marked then s.marked.erase i else i :: s.marked
      follow n ⟨m, max s.peak m.length, s.charges ++ [s.marked.length + m.length]⟩ rest
    else none

def run (n : Nat) := follow n ⟨[], 0, []⟩

def direct := [1,2,3,4,5,6,7,8,9,8,7,6,5,4,3,2,1]
def checkpoint := [1,2,1,3,4,5,6,7,8,9,8,7,6,5,4,3,1,2,1]

def directCharges := [1,3,5,7,9,11,13,15,17,17,15,13,11,9,7,5,3]
def checkpointCharges := [1,3,3,3,5,7,9,11,13,15,15,13,11,9,7,5,5,5,3]

theorem direct_trace :
    direct.length = 17 ∧ run 9 direct = some ⟨[9], 9, directCharges⟩ := by decide

theorem checkpoint_trace :
    checkpoint.length = 19 ∧ run 9 checkpoint = some ⟨[9], 8, checkpointCharges⟩ := by decide

/-- Exact midpoint histogram difference, tested against *every* real weight
function. With one-step slack cost w(k)=2 sqrt(k/2), this is the energy gap. -/
theorem trace_difference (w : Nat → ℝ) :
    (checkpointCharges.map w).sum - (directCharges.map w).sum =
      2 * (w 3 + w 5 - w 17) := by
  simp only [directCharges, checkpointCharges, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

noncomputable def gap (n : ℕ) : ℝ :=
  4 * (Real.sqrt (3/2) + Real.sqrt (5/2) - Real.sqrt ((n:ℝ)-1/2))

theorem nine_energy_identity :
    (checkpointCharges.map (fun k : Nat => 2 * Real.sqrt ((k:ℝ) / 2))).sum -
    (directCharges.map (fun k : Nat => 2 * Real.sqrt ((k:ℝ) / 2))).sum = gap 9 := by
  rw [trace_difference]
  norm_num [gap]
  ring

/-- The sign threshold for the displayed radical expression holds for every
natural n, including the convention for Real.sqrt at a negative argument. -/
theorem gap_negative_iff (n : ℕ) : gap n < 0 ↔ 9 ≤ n := by
  have a₁ : (6/5:ℝ) < Real.sqrt (3/2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have b₁ : (31/20:ℝ) < Real.sqrt (5/2) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have a₂ : Real.sqrt (3/2) < (5/4:ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b₂ : Real.sqrt (5/2) < (8/5:ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · intro h
    by_contra! hn
    have hn' : n ≤ 8 := by omega
    have hnR : (n:ℝ) ≤ 8 := by exact_mod_cast hn'
    have hroot : Real.sqrt ((n:ℝ)-1/2) < 11/4 :=
      (Real.sqrt_lt' (by norm_num)).2 (by linarith)
    unfold gap at h
    linarith
  · intro hn
    have hnR : 9 ≤ (n:ℝ) := by exact_mod_cast hn
    have hroot : 57/20 < Real.sqrt ((n:ℝ)-1/2) :=
      (Real.lt_sqrt (by norm_num)).2 (by linarith)
    unfold gap
    linarith

/-- A rational upper bound for an unconstrained optimal clock duration at
α=γ=1, certified by one positive-root comparison. -/
noncomputable def duration (k : Nat) : ℝ := 1 / Real.sqrt ((k:ℝ)/2)

private theorem duration_bound (k : Nat) (u : ℝ)
    (hk : 0 < (k:ℝ)/2) (hu : 0 < u) (hsq : (1/u)^2 ≤ (k:ℝ)/2) :
    duration k ≤ u := by
  apply (one_div_le (Real.sqrt_pos.2 hk) hu).2
  exact Real.le_sqrt_of_sq_le hsq

/-- Kernel-checked feasibility of the zero-multiplier clocks for both
clean schedules under the finite deadline 12. -/
theorem clocks_meet_deadline :
    (directCharges.map duration).sum < 12 ∧ (checkpointCharges.map duration).sum < 12 := by
  have b1 : duration 1 ≤ 142/100 := by apply duration_bound <;> norm_num
  have b3 : duration 3 ≤ 82/100 := by apply duration_bound <;> norm_num
  have b5 : duration 5 ≤ 64/100 := by apply duration_bound <;> norm_num
  have b7 : duration 7 ≤ 54/100 := by apply duration_bound <;> norm_num
  have b9 : duration 9 ≤ 48/100 := by apply duration_bound <;> norm_num
  have b11 : duration 11 ≤ 43/100 := by apply duration_bound <;> norm_num
  have b13 : duration 13 ≤ 40/100 := by apply duration_bound <;> norm_num
  have b15 : duration 15 ≤ 37/100 := by apply duration_bound <;> norm_num
  have b17 : duration 17 ≤ 35/100 := by apply duration_bound <;> norm_num
  simp only [directCharges, checkpointCharges, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  constructor <;> linarith

#print axioms clocks_meet_deadline
#print axioms direct_trace
#print axioms checkpoint_trace
#print axioms trace_difference
#print axioms nine_energy_identity
#print axioms gap_negative_iff

end Pebbles
