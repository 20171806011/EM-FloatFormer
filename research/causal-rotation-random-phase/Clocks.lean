import Bridge
import Circle

namespace Pulse.Clocks
open RandomPhase Circle

/-- a 1 at zero-based phase c, all other tags zero -/
def marker (c : ℕ) : Tag := fun i => if i%6 = c then 1 else 0
def occurrences (e : Tag) : ℕ → ℕ
  | 0 => 0
  | n+1 => occurrences e n + e n

theorem equal_histogram (q : ℕ) :
    occurrences (marker 3) (2*q) = occurrences (marker 2) (2*q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ, occurrences, occurrences, occurrences, occurrences, ih]
    unfold marker
    split_ifs <;> omega

def repeatable (e : Tag) (T d : ℕ) :=
  d ≤ T ∧ ∃ i, i < d ∧ ∀ l, d+l < T → e (d+l) = e (i+l)

def least (e : Tag) (T d : ℕ) :=
  repeatable e T d ∧ ∀ j, repeatable e T j → d ≤ j

theorem large_clock {T c : ℕ} (ht : 12 ≤ T) (hc : c < 6) :
    least (marker c) T 6 := by
  constructor
  · refine ⟨by omega, 0, by decide, fun l _ => ?_⟩
    unfold marker
    rw [Nat.add_mod_left, Nat.zero_add]
  · rintro j ⟨_, i, hi, agree⟩
    by_contra! hj
    let k := (c+6-j)%6
    have hk : j + k < T := by unfold k; omega
    specialize agree k hk
    unfold marker k at agree
    split_ifs at agree <;> omega

theorem smallest_clock : least (marker 3) 6 4 ∧ least (marker 2) 6 4 := by
  constructor
  · constructor
    · refine ⟨by decide,0,by decide,fun n hn => ?_⟩
      unfold marker; split_ifs <;> omega
    · rintro j ⟨_,i,hi,agree⟩
      by_contra! h
      specialize agree (3-j) (by omega)
      unfold marker at agree
      split_ifs at agree <;> omega
  · constructor
    · refine ⟨by decide,0,by decide,fun n hn => ?_⟩
      unfold marker; split_ifs <;> omega
    · rintro j ⟨_,i,hi,agree⟩
      by_contra! h
      by_cases b : j = 3
      · specialize agree (2-i) (by omega)
        unfold marker at agree
        split_ifs at agree <;> omega
      · specialize agree (2-j) (by omega)
        unfold marker at agree
        split_ifs at agree <;> omega

noncomputable def latch : Rows ℝ Unit Unit Bool Bool where
  start _ _ := false
  put a _ z v _ := if a = 1 ∧ v = 1 then true else z
  stop _ z := z

noncomputable def remember : Rows ℝ Unit Unit Bool (Option Bool) where
  start _ _ := none
  put _ _ z v _ := if z = none then some (decide (v = 0)) else z
  stop _ z := z.getD false

def unit : ℕ → Unit := fun _ => ()

theorem easy (n : ℕ) :
    run latch (marker 2) (pulse 0) () unit (n+3) = false ∧
    run latch (marker 2) (pulse 2) () unit (n+3) = true := by
  induction n with
  | zero => norm_num [run, pulse, latch, marker]
  | succ n ih =>
    rw [show n.succ+3 = (n+3)+1 by omega, run, ih.1, run, ih.2]
    simp [latch, pulse, show n+3 ≠ 2 by omega]

theorem universal (e : Tag) (n : ℕ) :
    run remember e (pulse 0) () unit (n+1) = some false ∧
    run remember e (pulse 2) () unit (n+1) = some true := by
  induction n with
  | zero => norm_num [run, pulse, remember]
  | succ n ih => rw [run, ih.1, run, ih.2]; simp [remember]

#print axioms equal_histogram
#print axioms large_clock
#print axioms smallest_clock
#print axioms easy
#print axioms universal

end Pulse.Clocks
