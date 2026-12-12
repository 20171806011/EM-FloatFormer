import Outages
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

variable {D : Type} {k f n s : ℕ} {M : Sensorium D k}
variable {u v : Tape D} {i : Addr k}

def thinning (M : Sensorium D k) (u v : Tape D) :=
  ∀ j, j<M.length → ∀ d, u j=some d → v j=some d

theorem cutTime (M : Sensorium D k) : C M=k+M.length := rfl
theorem horizon (M : Sensorium D k) : H M=C M+3 := rfl

theorem belongs_domain (M : Sensorium D k) (i : Addr k) (v : Tape D) (s : ℕ) (d : D) :
    d∈domains M i v s ↔ (∃ j,j<s ∧ v j=some d) ∧ i∈M.mask d := by
  simp [domains,Option.mem_def]

theorem domain_prefix (le : n≤s) : domains M i v n ⊆ domains M i v s := by
  intro d m
  obtain ⟨⟨j,h,e⟩,a⟩ := (belongs_domain _ _ _ _ _).mp m
  exact (belongs_domain _ _ _ _ _).mpr ⟨⟨j,lt_of_lt_of_le h le,e⟩,a⟩

theorem thin_allowed (sub : thinning M u v) (ok : admissible M v) :
    admissible M u := fun j m d e => ok j m d (sub _ m _ e)

theorem thin_protects (sub : thinning M u v) (ok : protects M f i u) :
    protects M f i v := by
  apply le_trans ok (card_le_card ?_)
  intro d m
  obtain ⟨⟨j,h,e⟩,a⟩ := (belongs_domain _ _ _ _ _).mp m
  exact (belongs_domain _ _ _ _ _).mpr ⟨⟨j,h,sub _ h _ e⟩,a⟩

theorem domain_price (M : Sensorium D k) (i : Addr k) (v : Tape D) :
    (domains M i v M.length).card≤count M v := by
  unfold domains count
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro j _
  cases v j <;> simp [charge]

theorem tape_price (M : Sensorium D k) (v : Tape D) : count M v≤M.length := by
  calc
    _ ≤ ∑ _j∈range M.length,(1:ℕ) := by
      apply sum_le_sum
      intro j _
      cases v j <;> simp [charge]
    _ = _ := by simp

theorem successful_domain (ok : protects M f i v) (F : Loss D f) :
    ∃ j, j<M.length ∧ ∃ d, v j=some d ∧ i∈M.mask d ∧ d∉F.val := by
  have h : F.val.card < (domains M i v M.length).card :=
    lt_of_le_of_lt F.property ok
  obtain ⟨d,m,notErased⟩ := exists_mem_notMem_of_card_lt_card h
  obtain ⟨⟨j,g,e⟩,a⟩ := (belongs_domain _ _ _ _ _).mp m
  exact ⟨j,g,d,e,a,notErased⟩

theorem prune (ok : protects M f i v) :
    ∃ u, thinning M u v ∧ protects M f i u ∧ count M u=f+1 := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq ok
  have exists_slot (d : D) : ∃ j, d∈A → j<M.length ∧ v j=some d := by
    by_cases m : d∈A
    · obtain ⟨⟨j,h,e⟩,_⟩ := (belongs_domain _ _ _ _ _).mp (sub m)
      exact ⟨j,fun _ => ⟨h,e⟩⟩
    exact ⟨0,fun a => (m a).elim⟩
  choose atSlot picked using exists_slot
  let J := A.image atSlot
  let u : Tape D := fun j => if j∈J then v j else none
  have good : protects M f i u := by
    apply le_trans sz.ge (card_le_card ?_)
    intro d m
    obtain ⟨h,e⟩ := picked d m
    have a := ((belongs_domain _ _ _ _ _).mp (sub m)).2
    have chosen : atSlot d∈J := mem_image_of_mem _ m
    exact (belongs_domain _ _ _ _ _).mpr
      ⟨⟨atSlot d,h,by simp [u,chosen,e]⟩,a⟩
  refine ⟨u,?_,good,le_antisymm ?_ (le_trans good (domain_price M i u))⟩
  · intro j _ d e
    by_cases h : j∈J
    · simpa [u,h] using e
    simp [u,h] at e
  calc
    _ ≤ ∑ j∈range M.length, (if j∈J then 1 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases h : j∈J <;> cases e : v j <;> simp [u,h,e,charge]
    _ = ((range M.length).filter fun j => j∈J).card := by rw [sum_boole,Nat.cast_id]
    _ ≤ J.card := card_le_card fun _ m => (mem_filter.mp m).2
    _ ≤ A.card := card_image_le
    _ = _ := sz

#print axioms cutTime
#print axioms horizon
#print axioms belongs_domain
#print axioms domain_prefix
#print axioms thin_allowed
#print axioms thin_protects
#print axioms domain_price
#print axioms tape_price
#print axioms successful_domain
#print axioms prune
end Reveal.Acquire.Outage
