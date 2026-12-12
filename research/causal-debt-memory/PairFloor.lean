import Incidence
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U D : Finset L} {F : Family L} {v : L} {r : ℕ}

theorem other_endpoint (size : D.card=2) (own : v∈D) :
    ∃ j,j≠v ∧ D={v,j} := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp size
  rcases mem_insert.mp own with h|h
  · subst v;exact ⟨b,Ne.symm ne,rfl⟩
  have e := mem_singleton.mp h
  subst v
  exact ⟨a,ne,pair_comm a b⟩

theorem delete_hits (cover : Hits (U.powersetCard (r+1)) 2 F) (m : v∈U) :
    Hits ((U \ closed U F v).powersetCard r) 2 (internal F (U \ closed U F v)) := by
  refine ⟨fun _ g => cover.size _ (mem_filter.mp g).1,?_⟩
  intro A h
  obtain ⟨sub,e⟩ := mem_powersetCard.mp h
  have out : v∉A := fun g => (mem_sdiff.mp (sub g)).2 (mem_insert_self _ _)
  have lifted : insert v A∈U.powersetCard (r+1) := by
    rw [mem_powersetCard,card_insert_of_notMem out,e]
    exact ⟨insert_subset m (sub.trans sdiff_subset),rfl⟩
  obtain ⟨E,j,p⟩ := cover.meets _ lifted
  have no : v∉E := by
    intro a
    obtain ⟨i,ne,eq⟩ := other_endpoint (cover.size _ j) a
    have hit : i∈E := by rw [eq];simp
    have used := sub ((mem_insert.mp (p hit)).resolve_left ne)
    have g := mem_sdiff.mp used
    exact g.2 (mem_insert.mpr (Or.inr
      (mem_filter.mpr ⟨g.1,ne,by rw [←eq];exact j⟩)))
  have keep : E⊆A := by
    intro i a
    rcases mem_insert.mp (p a) with x|x
    · subst i;contradiction
    exact x
  exact ⟨E,mem_filter.mpr ⟨j,keep.trans sub⟩,keep⟩

/-- Tangent bound for pair families, proved by minimum-degree deletion.
No pre-existing extremal graph result is assumed. -/
theorem pair_lower (cover : Hits (U.powersetCard (r+1)) 2 F) (t : ℕ) :
    t*U.card≤F.card+r*(t+1).choose 2 := by
  induction r generalizing U F with
  | zero =>
    have e : U=∅ := by
      by_contra bad
      obtain ⟨v,m⟩ := nonempty_iff_ne_empty.mpr bad
      have h : ({v} : Finset L)∈U.powersetCard (0+1) :=
        mem_powersetCard.mpr ⟨singleton_subset_iff.mpr m,card_singleton _⟩
      obtain ⟨D,g,s⟩ := cover.meets _ h
      have r := card_le_card s
      rw [cover.size _ g,card_singleton] at r
      omega
    simp [e]
  | succ r ih =>
    by_cases empty : U=∅
    · simp [empty]
    obtain ⟨a,m,low⟩ := exists_min_image U (fun v => (neighbors U F v).card)
      (nonempty_iff_ne_empty.mpr empty)
    let N := closed U F a
    have sum : (U \ N).card+N.card=U.card := by
      rw [card_sdiff_of_subset (block_sub F m)]
      have h := card_le_card (block_sub F m)
      unfold N
      omega
    have rest := ih (delete_hits cover m)
    have removed := delete_count cover.size m low
    have part := tangent N.card t
    have total : t*U.card=t*(U \ N).card+t*N.card := by
      rw [←Nat.mul_add,sum]
    rw [Nat.succ_mul]
    unfold N at total part
    omega

#print axioms other_endpoint
#print axioms delete_hits
#print axioms pair_lower
end Flush
