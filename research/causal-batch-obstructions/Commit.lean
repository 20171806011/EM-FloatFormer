import Critical
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {S H : Book J} {k : ℕ} {Q : Board J}
open scoped Classical

/-- A common physical board with at most one dissenter per lit branch. -/
structure Packed (S : Book J) (k : ℕ) (Q : Board J) : Prop where
  count : Q.card=(flats S).card+S.card*k
  harm : ∀ w∈S, (Q \ ideal w).card≤k
  vote : ∀ p∈Q, ∀ u∈S, ∀ v∈S, u≠v → p∈ideal u ∨ p∈ideal v

theorem commit (sub : S⊆H) (enough : ∀ w∈S, k≤(fresh H w).card) :
    ∃ Q, Packed S k Q := by
  have avail (w : Truth J) : ∃ P : Board J, w∈S → P⊆fresh H w ∧ P.card=k := by
    by_cases m : w∈S
    · obtain ⟨p,g,e⟩ := exists_subset_card_eq (enough w m)
      exact ⟨p,fun _ => ⟨g,e⟩⟩
    exact ⟨∅,fun g => (m g).elim⟩
  choose P h using avail
  have rule {w : Truth J} (m : w∈S) {p : J×Bool} (a : p∈P w) :=
    (fresh_rule (sub m)).mp ((h w m).1 a)
  have pair : (↑S : Set (Truth J)).PairwiseDisjoint P := by
    intro u m v n ne
    exact disjoint_left.mpr fun _ x y => (rule n y).1 ((rule m x).2 v (sub n) ne.symm)
  have gap : Disjoint (flats S) (S.biUnion P) := by
    rw [disjoint_biUnion_right]
    intro w m
    exact disjoint_left.mpr fun _ x y => (rule m y).1 (sub_flat m x)
  refine ⟨flats S ∪ S.biUnion P,?_,?_,?_⟩
  · have total : (∑ w ∈ S, (P w).card)=∑ _w ∈ S, k :=
      sum_congr rfl fun w m => (h w m).2
    rw [card_union_of_disjoint gap,card_biUnion pair,total]
    simp
  · intro w m
    apply le_trans _ (h w m).2.le
    apply card_le_card
    intro p g
    obtain ⟨x,n⟩ := mem_sdiff.mp g
    rcases mem_union.mp x with y|y
    · exact (n (sub_flat m y)).elim
    obtain ⟨u,f,l⟩ := mem_biUnion.mp y
    by_cases e : w=u
    · rwa [e]
    exact (n ((rule f l).2 w (sub m) e)).elim
  · intro p g u m v n ne
    rcases mem_union.mp g with y|y
    · exact Or.inl (sub_flat m y)
    obtain ⟨a,f,l⟩ := mem_biUnion.mp y
    by_cases e : u=a
    · exact Or.inr ((rule f l).2 v (sub n) (by grind))
    exact Or.inl ((rule f l).2 u (sub m) e)

theorem packed_limit (many : 2<S.card) (h : Packed S k Q) :
    Q.card≤Fintype.card J := by
  obtain ⟨u,m,v,n,w,l,a,c,d⟩ := two_lt_card.mp many
  apply majority_cap u v w
  intro p g
  have x := h.vote p g u m v n a
  have y := h.vote p g u m w l c
  have z := h.vote p g v n w l d
  grind

theorem packed_cost (h : Packed S k Q) (w : Truth J) (m : w∈S) :
    dist Q (ideal w)+S.card*k≤width S+2*k := by
  have live := balance (show S.Nonempty from ⟨w,m⟩)
  have x := accounting Q (ideal w)
  rw [size,h.count] at x
  have y := h.harm w m
  omega

#print axioms commit
#print axioms packed_limit
#print axioms packed_cost
end Reveal
