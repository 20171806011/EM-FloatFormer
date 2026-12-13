import Pricing
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {s r d : ℕ}

theorem baseline (U : Finset L) (s : ℕ) :
    price (U.powersetCard s) 0 = if U.card<s then 0 else 1 := by
  rw [small_exact U (Nat.zero_le _) (by decide)]
  simp [smallPrice]

theorem extra (space : s<U.card) (pos : 0<d) (low : d≤s) :
    2≤price (U.powersetCard s) d := by
  apply lower (slice U s) low
  intro F hit
  obtain ⟨B,m⟩ := powersetCard_nonempty.mpr space.le
  obtain ⟨D,h,g⟩ := hit.meets _ m
  obtain ⟨v,a⟩ := card_pos.mp ((hit.size _ h).symm ▸ pos : 0<D.card)
  have b := (mem_powersetCard.mp m).1 (g a)
  have enough : s≤(U.erase v).card := by rw [card_erase_of_mem b];omega
  obtain ⟨C,q⟩ := powersetCard_nonempty.mpr enough
  obtain ⟨sub,size⟩ := mem_powersetCard.mp q
  obtain ⟨E,j,e⟩ := hit.meets C (mem_powersetCard.mpr ⟨sub.trans (erase_subset _ _),size⟩)
  have ne : E≠D := by
    rintro rfl
    exact notMem_erase _ _ (sub (e a))
  have pair : ({E,D} : Family L)⊆F := insert_subset j (singleton_subset_iff.mpr h)
  have z := card_le_card pair
  rwa [card_pair ne] at z

theorem full (U : Finset L) (low : d≤U.card) :
    price (U.powersetCard U.card) d=1 := by
  obtain ⟨D,h,e⟩ := exists_subset_card_eq low
  have hit : Hits (U.powersetCard U.card) d {D} := by
    constructor
    · intro E m;rw [mem_singleton.mp m,e]
    intro B m
    obtain ⟨sub,n⟩ := mem_powersetCard.mp m
    rw [eq_of_subset_of_card_le sub n.ge]
    exact ⟨D,mem_singleton_self _,h⟩
  apply Nat.le_antisymm
  · simpa using minimal hit
  apply lower (slice U _) low
  intro F g
  obtain ⟨E,m,_⟩ := g.meets U (mem_powersetCard.mpr ⟨Subset.rfl,rfl⟩)
  exact card_pos.mpr ⟨E,m⟩

theorem baseline_le (U : Finset L) (low : d≤s) :
    price (U.powersetCard s) 0≤price (U.powersetCard s) d := by
  rw [baseline]
  split
  · exact Nat.zero_le _
  rename_i h
  apply lower (slice U _) low
  intro F g
  obtain ⟨B,m⟩ := powersetCard_nonempty.mpr (le_of_not_gt h)
  obtain ⟨E,a,_⟩ := g.meets B m
  exact card_pos.mpr ⟨E,a⟩

theorem no_extra (low : d≤s) (h : s<U.card → d=0) :
    price (U.powersetCard s) d=price (U.powersetCard s) 0 := by
  rcases lt_trichotomy s U.card with a|a|a
  · rw [h a]
  · subst s
    rw [full U low,full U (Nat.zero_le _)]
  have e : U.powersetCard s=∅ := not_nonempty_iff_eq_empty.mp
    (fun m => not_le_of_gt a (powersetCard_nonempty.mp m))
  rw [e,empty_price,empty_price]

/-- A complete characterization, for all debt sizes, of when restoration
costs no more labels than answering the new coordinate question alone. -/
theorem absorption (q : Q⊆U) (space : s≤U.card) :
    cost (U.powersetCard s) Q (s-r)=cost (U.powersetCard s) Q 0 ↔
      s=U.card ∨ s≤r ∨ U.card-Q.card≤r+1 := by
  rw [signature_sum q (Nat.sub_le _ _),signature_sum q (Nat.zero_le _)]
  have n : (U \ Q).card=U.card-Q.card := card_sdiff_of_subset q
  constructor
  · intro e
    by_contra bad
    push Not at bad
    let t := s+1-(U \ Q).card
    have small : t≤Q.card := by unfold t;omega
    have valid : t<s-r := by unfold t;omega
    have short : s-t<(U \ Q).card := by unfold t;omega
    have g := extra short (by omega : 0<s-r-t) (by omega)
    apply (ne_of_lt _ ) e.symm
    apply sum_lt_sum
    · intro i _
      apply Nat.mul_le_mul_left
      split
      · rw [Nat.zero_sub]
        exact baseline_le _ (by omega)
      exact le_rfl
    refine ⟨t,mem_range.mpr (Nat.lt_succ_of_le small),?_⟩
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.choose_pos small)
    rw [ite_eq_left (by omega : t≤s),ite_eq_left (by omega : t≤s),Nat.zero_sub,
        baseline,ite_eq_right (not_lt_of_ge short.le)]
    exact g
  intro h
  apply sum_congr rfl
  intro i m
  have le := Nat.le_of_lt_succ (mem_range.mp m)
  congr 1
  split
  · rw [Nat.zero_sub]
    apply no_extra (by omega)
    intro a
    omega
  rfl

#print axioms baseline
#print axioms extra
#print axioms full
#print axioms baseline_le
#print axioms no_extra
#print axioms absorption
end Flush
