import TwoChoice
import Mathlib.Data.Fintype.Prod

namespace Q6Provenance
open Finset

variable {A P M : Type*} [Fintype A] [DecidableEq A] [Fintype P] [Fintype M]

theorem no_read_requires_full_binding (enc : P×Equiv.Perm A→M) (profile : M→P) (dec : M→A→A)
    (hp : ∀ z, profile (enc z)=z.1) (ha : ∀ z i, dec (enc z) i=z.2 i) :
    Fintype.card P * (Fintype.card A).factorial ≤ Fintype.card M := by
  have he : Function.Injective enc := by
    intro x y e
    apply Prod.ext
    · exact (hp x).symm.trans ((congrArg profile e).trans (hp y))
    · apply Equiv.ext
      intro i
      exact (ha x i).symm.trans ((congrArg (fun m=>dec m i) e).trans (ha y i))
  simpa [Fintype.card_prod,Fintype.card_perm] using Fintype.card_le_of_injective enc he

theorem one_bit_total_lower (enc : P×Equiv.Perm A→M) (profile : M→P)
    (read : P×Equiv.Perm A→A→Bool) (dec : M→A→Bool→A)
    (hp : ∀ z, profile (enc z)=z.1) (ha : ∀ z i, dec (enc z) i (read z i)=z.2 i) :
    Fintype.card P * (Fintype.card A).factorial ≤
      Fintype.card M * 2^(Fintype.card A/2) := by
  classical
  let fs (m : M) : Finset (P×Equiv.Perm A) := univ.filter (fun z=>enc z=m)
  let ps (m : M) : Finset (Equiv.Perm A) := univ.filter (fun p=>enc (profile m,p)=m)
  have per (m : M) : (fs m).card≤2^(Fintype.card A/2) := by
    have cap : (ps m).card≤2^(Fintype.card A/2) := by
      apply two_choice_family_bound
      apply binary_transcript_two_choices (ps m) (fun p i=>read (profile m,p) i) (dec m)
      intro p hm i
      have em : enc (profile m,p)=m := (mem_filter.mp hm).2
      simpa only [em] using ha (profile m,p) i
    apply le_trans _ cap
    apply card_le_card_of_injOn Prod.snd
    · intro z hz
      have hz' : z∈fs m := hz
      have e : enc z=m := (mem_filter.mp hz').2
      have f : profile m=z.1 := by rw [←e,hp]
      change z.2∈ps m
      exact mem_filter.mpr ⟨mem_univ _,by rw [f]; exact e⟩
    · intro x hx y hy ex
      have ex' : enc x=m := (mem_filter.mp (show x∈fs m from hx)).2
      have ey' : enc y=m := (mem_filter.mp (show y∈fs m from hy)).2
      exact Prod.ext ((hp x).symm.trans ((congrArg profile (ex'.trans ey'.symm)).trans (hp y))) ex
  have cover : Fintype.card (P×Equiv.Perm A) = ∑ m, (fs m).card :=
    card_eq_sum_card_fiberwise (f:=enc) (s:=univ) (t:=univ) (by simp [Set.MapsTo])
  have B : (∑ m, (fs m).card) ≤ ∑ _m : M, 2^(Fintype.card A/2) :=
    sum_le_sum (fun m _ => per m)
  rw [Fintype.card_prod,Fintype.card_perm] at cover
  rw [cover]
  simpa [Finset.sum_const] using B

theorem membership_read_recovers {A : Type*} [DecidableEq A]
    (left right trueAddr : A) (h : trueAddr=left ∨ trueAddr=right) :
    (if trueAddr=left then left else right)=trueAddr := by
  rcases h with e|e
  · simp [e]
  · by_cases el : trueAddr=left
    · simp [el]
    · split
      · contradiction
      · exact e.symm

def futureTruth (old fixed unknown : Bool) : Bool := if fixed then old else unknown

theorem stable_future_uses_old_symbol (old u : Bool) :
    futureTruth old true u=old := by simp [futureTruth]

theorem opposite_future_worlds_identical_old (old : Bool) :
    futureTruth old false false≠futureTruth old false true := by simp [futureTruth]

theorem old_only_forced_future_sign_fails_on_some_fork (old guessed : Bool) :
    ∃ hidden, futureTruth old false hidden≠guessed := by
  cases guessed <;> simp [futureTruth]

#print axioms no_read_requires_full_binding
#print axioms one_bit_total_lower
#print axioms membership_read_recovers
#print axioms stable_future_uses_old_symbol
#print axioms opposite_future_worlds_identical_old
#print axioms old_only_forced_future_sign_fails_on_some_fork

end Q6Provenance
