import CarryLaw

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Positive record ranks are one-based. -/
def run (k : ℕ) := 2^k - 1
def spanN (k : ℕ) := 3*run k

theorem run_step (k : ℕ) : run (k+1) = 2*run k+1 := by
  have : 0 < (2:ℕ)^k := by positivity
  unfold run
  rw [pow_succ]
  omega

theorem run_strict : StrictMono run := by
  exact strictMono_nat_of_lt_succ fun i => by rw [run_step]; omega

variable {k n : ℕ}

def spike (i : Fin k) := run (i.val+1)

theorem spike_pos (i : Fin k) : 0 < spike i := by
  rw [spike,run_step]
  omega

theorem spike_small (i : Fin k) : spike i ≤ run k :=
  run_strict.monotone i.isLt

theorem spike_gap {i j : Fin k} (h : i < j) : 2*spike i < spike j := by
  have v : i.val + 1 < j.val+1 := Nat.succ_lt_succ h
  have w : run ((i.val+1)+1) ≤ run (j.val+1) := run_strict.monotone v
  rw [run_step (i.val + 1)] at w
  unfold spike
  omega

theorem spike_unique {i j : Fin k} (a : spike j ≤ 2*spike i) (b : spike i ≤ 2*spike j) :
    i = j := le_antisymm (le_of_not_gt fun e => b.not_gt (spike_gap e))
      (le_of_not_gt fun e => a.not_gt (spike_gap e))

theorem near_low (m : ℕ) (a : 0 < m) (b : m ≤ 2*run k) :
    ∃ i : Fin k, spike i ≤ m ∧ m ≤ 2*spike i := by
  induction k with
  | zero => simp [run] at b; omega
  | succ k ih =>
    by_cases g : m ≤ 2*run k
    · obtain ⟨i,w⟩ := ih g
      exact ⟨i.castSucc,w⟩
    · refine ⟨Fin.last k,?_,b⟩
      change run (k+1) ≤ m
      rw [run_step]; omega

theorem near_high (m : ℕ) (a : 0 < m) (b : m ≤ run k) :
    ∃ i : Fin k, m ≤ spike i ∧ spike i < 2*m := by
  induction k with
  | zero => simp [run] at b; omega
  | succ k ih =>
    by_cases g : m ≤ run k
    · obtain ⟨i,w⟩ := ih g
      exact ⟨i.castSucc,w⟩
    · refine ⟨Fin.last k,b,?_⟩
      change run (k+1) < 2*m
      rw [run_step]; omega

abbrev Both (k : ℕ) := Sum (Fin k) (Fin k)

def rank (i : Fin n) := i.val+1

def teeth (k : ℕ) : Both k → Fin (spanN k)
  | .inl i => ⟨spike i - 1,by unfold spanN; have := spike_small i; have := spike_pos i; omega⟩
  | .inr i => ⟨spanN k - spike i,by unfold spanN; have := spike_small i; have := spike_pos i; omega⟩

theorem left_rank (i : Fin k) : rank (teeth k (.inl i)) = spike i :=
  Nat.sub_add_cancel (spike_pos i)

theorem right_rank (i : Fin k) : rank (teeth k (.inr i)) = spanN k - spike i + 1 := rfl

def Window (n i x : ℕ) := x ≤ i ∧ i ≤ 2*x ∧ 2*i ≤ n+x

theorem teeth_separated {u v : Both k} {x : ℕ}
    (h : Window (spanN k) (rank (teeth k u)) x)
    (g : Window (spanN k) (rank (teeth k v)) x) : u = v := by
  cases u with
  | inl i =>
    rw [left_rank] at h
    cases v with
    | inl j =>
      rw [left_rank] at g
      unfold Window at *
      exact congrArg Sum.inl (spike_unique (by omega) (by omega))
    | inr j =>
      rw [right_rank] at g
      have := spike_small i
      have t := spike_small j
      unfold Window spanN at *
      omega
  | inr i =>
    rw [right_rank] at h
    have t := spike_small i
    cases v with
    | inl j =>
      rw [left_rank] at g
      have := spike_small j
      unfold Window spanN at *
      omega
    | inr j =>
      rw [right_rank] at g
      have := spike_small j
      unfold Window spanN at *
      exact congrArg Sum.inr (spike_unique (by omega) (by omega))

theorem teeth_cover (i : Fin (spanN k)) :
    ∃ u : Both k, Window (spanN k) (rank i) (rank (teeth k u)) := by
  have a : 0 < rank i := Nat.succ_pos _
  have b : rank i ≤ spanN k := i.isLt
  have width : spanN k = 3*run k := rfl
  by_cases e : rank i ≤ 2*run k
  · obtain ⟨j,p,d⟩ := near_low _ a e
    have := spike_small j
    refine ⟨.inl j,?_⟩
    rw [left_rank]
    unfold Window
    omega
  · obtain ⟨j,p,d⟩ := near_high (k := k) (3*run k - rank i + 1) (by omega) (by omega)
    have := spike_small j
    refine ⟨.inr j,?_⟩
    rw [right_rank]
    unfold Window
    omega

end Carry

#print axioms Carry.run_step
#print axioms Carry.run_strict
#print axioms Carry.spike_pos
#print axioms Carry.spike_small
#print axioms Carry.spike_gap
#print axioms Carry.spike_unique
#print axioms Carry.near_low
#print axioms Carry.near_high
#print axioms Carry.left_rank
#print axioms Carry.right_rank
#print axioms Carry.teeth_separated
#print axioms Carry.teeth_cover
