import Flip
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

namespace Q10Power
open Complex

noncomputable def sample (i : Fin 3) : Five :=
  if i=0 then X else if i=1 then Y else Z

theorem negative_one_signatures (i : Fin 3) :
    evalFive (sample i) (-1)=if i=0 then -1 else if i=1 then 1 else 5 := by
  have ⟨a,b,c⟩ := finite_answers_at_negative_one
  unfold sample
  split_ifs <;> assumption

theorem signed_example_needs_three {A : Type*} [Fintype A] (cache : Fin 3→A) (read : A→ℂ)
    (h : ∀ i,read (cache i)=evalFive (sample i) (-1)) :
    3≤Fintype.card A := by
  rw [←Fintype.card_fin 3]
  apply Fintype.card_le_of_injective cache
  intro i j hij
  have he : evalFive (sample i) (-1)=evalFive (sample j) (-1) :=
    (h i).symm.trans ((congrArg read hij).trans (h j))
  rw [negative_one_signatures,negative_one_signatures] at he
  fin_cases i <;> fin_cases j <;> norm_num at *

theorem power_example_two_are_enough :
    ∃ cache : Fin 3→Bool, ∃ read : Bool→ℂ→ℝ,
      ∀ (i : Fin 3) (z : ℂ),normSq z=1 → read (cache i) z=normSq (evalFive (sample i) z) := by
  refine ⟨fun i => decide (i=2),fun flag z => normSq (evalFive (if flag then Z else X) z),?_⟩
  intro i z hz
  fin_cases i
  · rfl
  · exact scalar_compares z hz
  · rfl

theorem power_example_needs_two {A : Type*} [Fintype A] (cache : Fin 3→A) (read : A→ℝ)
    (h : ∀ i,read (cache i)=normSq (evalFive (sample i) (-1))) :
    2≤Fintype.card A := by
  have hne : cache 0≠cache 2 := by
    intro he
    have w := (h 0).symm.trans ((congrArg read he).trans (h 2))
    change normSq (evalFive X (-1))=normSq (evalFive Z (-1)) at w
    rw [finite_power_at_negative_one.1,finite_power_at_negative_one.2.2] at w
    norm_num at w
  rw [←Fintype.card_bool]
  apply Fintype.card_le_of_injective (fun flag : Bool => if flag then cache 0 else cache 2)
  intro a b hb
  cases a <;> cases b <;> simp_all

#print axioms negative_one_signatures
#print axioms signed_example_needs_three
#print axioms power_example_two_are_enough
#print axioms power_example_needs_two
end Q10Power
