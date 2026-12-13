import CarryReview
import CarryOpen

open Finset
open scoped Classical
noncomputable section
namespace Carry

theorem three_sum (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl

def threeRow (a b c : ℝ) (l : 0 ≤ a) (m : 0 ≤ b) (h : 0 ≤ c) (s : a+b+c = 1) :
    Law (Fin 3) where
  p i := if i.val = 0 then a else if i.val = 1 then b else c
  nn i := by split_ifs <;> assumption
  total := by rw [three_sum];simpa using s

structure TinyShift (t : ℝ) : Prop where
  nn : 0 ≤ t
  lt : t < 1/8

variable {t : ℝ} (w : TinyShift t)

def trialSource (w : TinyShift t) :=
  threeRow (1/2) (3/8+t) (1/8-t) (by norm_num) (by linarith [w.nn])
    (by linarith [w.lt]) (by ring)

def trialOut := threeRow (1/4) (1/4) (1/2) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

def trialPair (w : TinyShift t) : Pair (Fin 3) := ⟨trialOut,trialSource w⟩

theorem trial_positive (i : Fin 3) : 0 < (trialSource w).p i := by
  simp only [trialSource,threeRow]
  split_ifs <;> linarith [w.nn,w.lt]

theorem trial_shared : Shared (trialPair w) := fun i _ => trial_positive w i

def trialWrite (i : Fin 3) := pureLaw (decide (i.val = 0))

def trialRead (m : Bool) : Law (Fin 3) :=
  if m then threeRow (1/2) (1/2) 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  else pureLaw 2

theorem trial_safe : Safe fare 0 trialWrite trialRead := by
  intro i m j a b
  have k := (pure_pos _ _).mp a
  apply fare_rank.mpr
  cases m
  · have z : (2 : Fin 3) = j := (pure_pos _ _).mp b
    rw [← z]
    exact Nat.succ_le_succ (show i.val ≤ 2 by omega)
  have z := of_decide_eq_true k
  unfold rank
  omega

theorem trial_output : outputLaw (trialSource w) trialWrite trialRead = trialOut := by
  apply law_ext
  intro j
  have g : ∀ i, follow trialWrite trialRead i = trialRead (decide (i.val = 0)) :=
    fun i => pure_mix _ _
  change (∑ i, (trialSource w).p i * (follow trialWrite trialRead i).p j) = trialOut.p j
  rw [three_sum]
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl|rfl|rfl <;>
    norm_num [g,trialSource,trialRead,trialOut,threeRow,pureLaw]

end Carry

#print axioms Carry.three_sum
#print axioms Carry.trial_positive
#print axioms Carry.trial_shared
#print axioms Carry.trial_safe
#print axioms Carry.trial_output
