import Resolve
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {U Q : Finset L} {s d r l M : ℕ}

omit [DecidableEq L] in
theorem collect_sizes (Q : Finset L) (f : ℕ → ℕ) :
    (∑ R∈Q.powerset,f R.card)=∑ t∈range (Q.card+1),Q.card.choose t*f t := by
  have h : ∀ R∈Q.powerset,R.card∈range (Q.card+1) := by
    intro R m
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp m)))
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro t _
  have eq : Q.powerset.filter (fun R => R.card=t)=Q.powersetCard t := by
    ext R
    rw [mem_filter,mem_powerset,mem_powersetCard]
  rw [eq]
  calc
    _ = ∑ _R∈Q.powersetCard t,f t :=
      sum_congr rfl (fun _ m => congrArg f (mem_powersetCard.mp m).2)
    _ = _ := by simp

theorem signature_sum (q : Q⊆U) (valid : d≤s) :
    cost (U.powersetCard s) Q d=
      ∑ t∈range (Q.card+1),Q.card.choose t*
        (if t≤s then price ((U \ Q).powersetCard (s-t)) (d-t) else 0) := by
  let f := fun t => if t≤s then price ((U \ Q).powersetCard (s-t)) (d-t) else 0
  change cost _ _ _=∑ t∈range (Q.card+1),Q.card.choose t*f t
  rw [←collect_sizes]
  exact sum_congr rfl (fun _ h => bucket_exact q (mem_powerset.mp h) valid)

def quota (k s d q : ℕ) :=
  ∑ t∈range (q+1),q.choose t*(if t≤s then smallPrice (k-q) (s-t) (d-t) else 0)

theorem closed_price (q : Q⊆U) (valid : d≤s) (tiny : d≤2) :
    cost (U.powersetCard s) Q d=quota U.card s d Q.card := by
  rw [signature_sum q valid,quota]
  apply sum_congr rfl
  intro t _
  have h : d-t≤s-t := by omega
  rw [small_exact (U \ Q) h (by omega),card_sdiff_of_subset q]

theorem closed_iff (q : Q⊆U) (space : s≤U.card) (few : s-r≤2) :
    Feasible (U.powersetCard s) Q r l M ↔ s-r≤l ∧ quota U.card s (s-r) Q.card≤M := by
  rw [exact (slice U s) (powersetCard_nonempty.mpr space),closed_price q (Nat.sub_le _ _) few]

theorem late_price {X : Family L} (u : Uniform X s) (Q : Finset L) :
    cost X Q s=X.card := by
  have h : Set.MapsTo (fun B : Finset L => B ∩ Q) (↑X : Set (Finset L)) ↑Q.powerset :=
    fun _ _ => mem_powerset.mpr inter_subset_right
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl (fun R _ => entire (bucket_size u Q R))

theorem all_late_any (space : s≤U.card) :
    Feasible (U.powersetCard s) Q 0 l M ↔ s≤l ∧ U.card.choose s≤M := by
  rw [exact (slice U s) (powersetCard_nonempty.mpr space),Nat.sub_zero,
    late_price (slice U s),card_powersetCard]

#print axioms collect_sizes
#print axioms signature_sum
#print axioms closed_price
#print axioms closed_iff
#print axioms late_price
#print axioms all_late_any
end Flush
