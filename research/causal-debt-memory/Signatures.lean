import Absorb
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {X : Family L} {s r : ℕ}

/-- A question-only tag must identify all possibly queried bits. -/
def patterns (X : Family L) (Q : Finset L) := X.image fun B => B ∩ Q

theorem tag_count (u : Uniform X s) (Q : Finset L) :
    cost X Q 0=(patterns X Q).card := by
  have sub : patterns X Q⊆Q.powerset := by
    intro R g
    obtain ⟨_,_,rfl⟩ := mem_image.mp g
    exact mem_powerset.mpr inter_subset_right
  have e : Q.powerset.filter (fun R => R∈patterns X Q)=patterns X Q := by
    ext R
    rw [mem_filter,and_iff_right_of_imp (fun a => sub a)]
  have a : (patterns X Q).card=∑ _R∈Q.powerset.filter (fun R => R∈patterns X Q), (1:ℕ) := by simp [e]
  rw [cost,a,sum_filter]
  apply sum_congr rfl
  intro R _
  split
  · rename_i h
    obtain ⟨B,m,n⟩ := mem_image.mp h
    exact no_debt (bucket_size u _ _) ⟨B,mem_filter.mpr ⟨m,n⟩⟩
  rename_i h
  have z : bucket X Q R=∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨B,m⟩
    exact h (mem_image.mpr ⟨B,(mem_filter.mp m).1,(mem_filter.mp m).2⟩)
  rw [z,empty_price]

theorem absorb_iff (q : Q⊆U) (space : s≤U.card) :
    cost (U.powersetCard s) Q (s-r)=(patterns (U.powersetCard s) Q).card ↔
      s=U.card ∨ s≤r ∨ U.card-Q.card≤r+1 := by
  rw [←tag_count (slice U s),absorption q space]

#print axioms tag_count
#print axioms absorb_iff
end Flush
