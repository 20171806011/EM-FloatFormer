import PairFloor
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U A : Finset L} {F : Family L} {r t : ℕ}

theorem merge_group (cover : Hits ((U \ A).powersetCard (r+1)) 2 F) :
    Hits (U.powersetCard (r+1+1)) 2 (A.powersetCard 2 ∪ F) := by
  constructor
  · intro E m
    rcases mem_union.mp m with h|h
    · exact (mem_powersetCard.mp h).2
    exact cover.size _ h
  intro S h
  obtain ⟨sub,e⟩ := mem_powersetCard.mp h
  by_cases two : 2≤(S ∩ A).card
  · obtain ⟨P,q,b⟩ := exists_subset_card_eq two
    have m : P∈A.powersetCard 2 := mem_powersetCard.mpr ⟨q.trans inter_subset_right,b⟩
    exact ⟨P,mem_union_left _ m,q.trans inter_subset_left⟩
  have g := card_sdiff_add_card_inter S A
  obtain ⟨B,q,b⟩ := exists_subset_card_eq (show r+1≤(S \ A).card by omega)
  have keep : B⊆U \ A := by
    intro j m
    obtain ⟨i,o⟩ := mem_sdiff.mp (q m)
    exact mem_sdiff.mpr ⟨sub i,o⟩
  obtain ⟨D,m,k⟩ := cover.meets _ (mem_powersetCard.mpr ⟨keep,b⟩)
  exact ⟨D,mem_union_right _ m,k.trans (q.trans sdiff_subset)⟩

/-- Split into r groups of size t or t+1 and take all intragroup pairs. -/
theorem balanced (lo : r*t≤U.card) (hi : U.card≤r*(t+1)) :
    ∃ F,Hits (U.powersetCard (r+1)) 2 F ∧ F.card+r*(t+1).choose 2≤t*U.card := by
  induction r generalizing U with
  | zero =>
    refine ⟨∅,⟨fun _ m => False.elim (notMem_empty _ m),?_⟩,by simp⟩
    intro S h
    obtain ⟨p,q⟩ := mem_powersetCard.mp h
    have g := card_le_card p
    rw [Nat.zero_mul] at hi
    omega
  | succ r ih =>
    obtain ⟨h,near,size,a,b⟩ := next_size lo hi
    obtain ⟨A,sub,n⟩ := exists_subset_card_eq size
    have e : (U \ A).card=U.card-h := by rw [card_sdiff_of_subset sub,n]
    obtain ⟨G,g,low⟩ := ih (U:=U \ A) (by rw [e];exact a) (by rw [e];exact b)
    refine ⟨_,merge_group g,?_⟩
    have bound := card_union_le (A.powersetCard 2) G
    rw [card_powersetCard,n] at bound
    have eq := exact_at near
    have total : t*U.card=t*(U \ A).card+t*h := by
      rw [←Nat.mul_add,e,Nat.sub_add_cancel size]
    rw [Nat.succ_mul]
    omega

def pairPrice (n r : ℕ) := (n/r)*n-r*((n/r+1).choose 2)

theorem pair_exact (U : Finset L) (r : ℕ) (pos : 0<r) :
    price (U.powersetCard (r+1)) 2=pairPrice U.card r := by
  let t := U.card/r
  have lo : r*t≤U.card := Nat.mul_div_le _ _
  have hi : U.card≤r*(t+1) := by
    have e := Nat.mod_add_div U.card r
    have f := Nat.mod_lt U.card pos
    unfold t
    rw [Nat.mul_add,Nat.mul_one]
    omega
  obtain ⟨F,h,b⟩ := balanced lo hi
  apply Nat.le_antisymm
  · apply (minimal h).trans
    change F.card≤t*U.card-r*(t+1).choose 2
    omega
  apply lower (slice U (r+1)) (by omega)
  intro G g
  have a := pair_lower g t
  change t*U.card-r*(t+1).choose 2≤G.card
  omega

#print axioms merge_group
#print axioms balanced
#print axioms pair_exact
end Flush
