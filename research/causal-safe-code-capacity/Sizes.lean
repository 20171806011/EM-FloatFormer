import Shapes4
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]
variable {C : Book J} {x a b : Truth J}

def capacity2 (d : ℕ) := if d≤3 then 2^d else if d=4 then 6 else d+1
def capacity3 (d : ℕ) := min (2^d) (max (d+1) 4)

def ranked (x : Truth J) (a : Truth J) := (diff x a).card

omit [DecidableEq J] in
theorem rank_eq (h : Between x b a) (eq : ranked x a=ranked x b) : a=b := by
  have same := eq_of_subset_of_card_le ((between_iff _ _ _).mp h) eq.ge
  funext j
  by_cases e : x j=a j
  · have yes : x j=b j := by
      by_contra no
      have m := (in_diff _ _ _).mpr no
      rw [← same] at m
      exact (in_diff _ _ _).mp m e
    exact e.symm.trans yes
  · have t := (in_diff _ _ _).mpr e
    rw [same] at t
    exact opposite _ _ _ e ((in_diff _ _ _).mp t)

theorem chain_ranks (hx : x∈C) (line : ∀ a∈C, ∀ b∈C, Axis x a b) :
    C.card=(C.image (ranked x)).card ∧ C.image (ranked x) ⊆ range (width C+1) := by
  have inj : Set.InjOn (ranked x) (↑C : Set (Truth J)) := by
    intro a ha b hb eq
    rcases line a ha b hb with h|h
    · exact rank_eq h eq
    · exact (rank_eq h eq.symm).symm
  refine ⟨(card_image_of_injOn inj).symm,?_⟩
  intro i m
  obtain ⟨a,ha,rfl⟩ := mem_image.mp m
  have g := card_le_card (diff_sub hx ha)
  rw [active_card ⟨_,hx⟩] at g
  exact mem_range.mpr (Nat.lt_succ_of_le g)

theorem line_count (line : Chain C) : C.card≤width C+1 := by
  obtain ⟨x,hx,h⟩ := line
  obtain ⟨eq,sub⟩ := chain_ranks hx h
  have n := card_le_card sub
  rwa [card_range,←eq] at n

def CompleteLine (C : Book J) := ∃ x∈C, (∀ a∈C, ∀ b∈C, Axis x a b) ∧
  C.image (ranked x)=range (width C+1)

theorem every_rank : CompleteLine C ↔ Chain C ∧ C.card=width C+1 := by
  constructor
  · rintro ⟨z,hz,h,eq⟩
    exact ⟨⟨_,hz,h⟩,by rw [(chain_ranks hz h).1,eq,card_range]⟩
  · rintro ⟨⟨z,hz,h⟩,num⟩
    obtain ⟨eq,sub⟩ := chain_ranks hz h
    exact ⟨z,hz,h,eq_of_subset_of_card_le sub (by rw [card_range,←eq,num])⟩

theorem rich_cap (live : C.Nonempty) (h : Triple C) : C.card≤capacity3 (width C) := by
  apply le_min (size_bound live)
  rcases normal h live with l|b
  · exact le_trans (line_count l) (le_max_left _ _)
  · exact le_trans b.1.le (le_max_right _ _)

theorem binary_cap (live : C.Nonempty) (h : Wide C) : C.card≤capacity2 (width C) := by
  unfold capacity2
  split
  · exact size_bound live
  split
  · exact six h live (by assumption)
  have top := rich_cap live (tall h live (by omega))
  unfold capacity3 at top
  omega

theorem rich_max4 (live : C.Nonempty) (d : 4≤width C) :
    (Triple C ∧ C.card=width C+1) ↔ CompleteLine C := by
  rw [every_rank]
  constructor
  · rintro ⟨ok,n⟩
    rcases normal ok live with yes|no
    · exact ⟨yes,n⟩
    · have e := no.1
      omega
  · exact fun h => ⟨chain_rule h.1,h.2⟩

theorem binary_max5 (live : C.Nonempty) (d : 5≤width C) :
    (Wide C ∧ C.card=capacity2 (width C)) ↔ CompleteLine C := by
  rw [←rich_max4 live (by omega)]
  have e : capacity2 (width C)=width C+1 := by unfold capacity2;split_ifs <;>omega
  rw [e]
  exact ⟨fun h => ⟨tall h.1 live d,h.2⟩,fun h => ⟨includes_three h.1,h.2⟩⟩

theorem atMostTwo (d : width C≤2) : Triple C := by
  intro u a v b w c
  by_contra! no
  obtain ⟨q,num,small,_⟩ := first_deal no.2.2 no.2.1 no.1
  have t := width_mono (trio_sub a b c)
  rw [width,trio_equal] at t
  omega

theorem atMostThree (d : width C≤3) : Wide C := by
  intro S sub _ big
  have h := width_mono sub
  omega

#print axioms rank_eq
#print axioms chain_ranks
#print axioms line_count
#print axioms every_rank
#print axioms rich_cap
#print axioms binary_cap
#print axioms rich_max4
#print axioms binary_max5
#print axioms atMostTwo
#print axioms atMostThree
end Reveal
