import Std
namespace ActivePilot

def countOff (off : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => countOff off n + if off (n+1) then 1 else 0

theorem off_at_most_reads (off : Nat → Bool) (n : Nat) : countOff off n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold countOff
    split <;> omega

theorem late_error_count_bound (off : Nat → Bool) (n k : Nat) (hk : 1≤k)
    (cover : ∀ t, k≤t → t≤n → off t=false) : countOff off n ≤ k-1 := by
  induction n with
  | zero => unfold countOff; omega
  | succ n ih =>
    by_cases h : n+1<k
    · have g := off_at_most_reads off (n+1)
      omega
    · have hnow := cover (n+1) (by omega) (by omega)
      have hprev := ih (by intro t ht htn; exact cover t ht (by omega))
      rw [countOff, hnow]
      simpa using hprev

/-- k wrong pilots force a wrong selection at some time at least k. This
allows a tail bound without independence of the selection errors. -/
theorem exists_late_error (off : Nat → Bool) (q k : Nat) (hk : 1≤k)
    (h : k≤countOff off q) : ∃ t, k≤t ∧ t≤q ∧ off t=true := by
  apply Classical.byContradiction
  intro no
  have b := late_error_count_bound off q k hk
      (by intro t ht hq; cases h : off t; rfl; exact False.elim (no ⟨t,ht,hq,h⟩))
  omega

theorem nominal_counts (select : Nat → Bool) (i : Nat) :
    countOff select i + countOff (fun t => !select t) i = i := by
  induction i with
  | zero => rfl
  | succ i h =>
    simp only [countOff]
    have hstep : ∀ b : Bool, (if b then 1 else 0) + (if !b then 1 else 0) = 1 := by
      intro b
      cases b <;> decide
    have hf := hstep (select (i+1))
    omega

theorem least_read_group (select : Nat → Bool) (i : Nat) :
    2*(countOff select i) ≤ i ∨ 2*(countOff (fun t => !select t) i) ≤ i := by
  have h := nominal_counts select i
  omega

def pts := List.range 6
def ok (y c : Nat) : Bool := decide ((y+7-c)%6 ≤ 2)
def even := [0,2,4]
def odd := [1,3,5]

theorem parity_triples_conflict :
    pts.all (fun c => !(even.all (fun y => ok y c)) && !(odd.all (fun y => ok y c))) = true := by decide

def subproblemCenter (y : Nat) (representative : Bool) :=
  if representative then y%2 else y%2+3

theorem correct_two_stage_answer :
    pts.all (fun y => ok y (subproblemCenter y (decide (y<2)))) = true := by decide

def cue (g z : Nat) : Nat := if g==z then 15 else 1
def signal (g a : Nat) (representative : Bool) (w : Nat) : Nat :=
  if g != a then 2 else if representative == (w==1) then 3 else 1
def reportWeight (y a z w : Nat) : Nat := cue (y%2) z * signal (y%2) a (decide (y<2)) w
def bits := [0,1]

theorem full_support_and_mass :
    pts.all (fun y => bits.all (fun a =>
      (bits.all (fun z => bits.all (fun w => decide (0<reportWeight y a z w)))) &&
      (bits.flatMap (fun z => bits.map (fun w => reportWeight y a z w))).sum == 64)) = true := by decide

theorem unidentifiable_pairs :
    bits.all (fun a => bits.all (fun z => bits.all (fun w =>
      reportWeight 2 a z w == reportWeight 4 a z w &&
      reportWeight 3 a z w == reportWeight 5 a z w))) = true := by decide

theorem strict_cue_affinity :
    (0 < 15 ∧ 15 < 48 ∧ 48 < 64) := by decide

#print axioms off_at_most_reads
#print axioms late_error_count_bound
#print axioms exists_late_error
#print axioms nominal_counts
#print axioms least_read_group
#print axioms parity_triples_conflict
#print axioms correct_two_stage_answer
#print axioms full_support_and_mass
#print axioms unidentifiable_pairs
#print axioms strict_cue_affinity
end ActivePilot
