import Pricing
namespace Flush
open Finset
open scoped Classical

variable {L : Type} [DecidableEq L] {X : Family L} {Q : Finset L} {s d : ℕ}

def Shares (X : Family L) (Q : Finset L) (d : ℕ) :=
  ∃ B∈X,∃ C∈X,B≠C ∧ B ∩ Q=C ∩ Q ∧ d≤(B ∩ C).card

theorem one_per_input (u : Uniform X s) (valid : d≤s) : price X d≤X.card := by
  have h : Hits X d (X.image fun B => trim B d) := by
    constructor
    · intro E a
      obtain ⟨B,m,rfl⟩ := mem_image.mp a
      rw [(trim_spec _ _).2,u _ m,min_eq_left valid]
    intro B m
    exact ⟨_,mem_image_of_mem _ m,(trim_spec _ _).1⟩
  exact (minimal h).trans card_image_le

theorem merge_two (u : Uniform X s) (valid : d≤s) {B C : Finset L} (b : B∈X) (c : C∈X)
    (diff : B≠C) (joint : d≤(B ∩ C).card) : price X d<X.card := by
  obtain ⟨D,sub,a⟩ := exists_subset_card_eq joint
  let f := fun S => if S=C then D else trim S d
  have h : Hits X d ((X.erase B).image f) := by
    constructor
    · intro E m
      obtain ⟨S,k,rfl⟩ := mem_image.mp m
      unfold f
      split
      · exact a
      rw [(trim_spec _ _).2,u _ (mem_of_mem_erase k),min_eq_left valid]
    intro S m
    by_cases eq : S=B
    · subst S
      have g : f C=D := by simp [f]
      exact ⟨D,mem_image.mpr ⟨C,mem_erase.mpr ⟨Ne.symm diff,c⟩,g⟩,
        sub.trans inter_subset_left⟩
    refine ⟨f S,mem_image_of_mem _ (mem_erase.mpr ⟨eq,m⟩),?_⟩
    unfold f
    split
    · rename_i z
      rw [z];exact sub.trans inter_subset_right
    exact (trim_spec _ _).1
  exact lt_of_le_of_lt ((minimal h).trans card_image_le) (card_erase_lt_of_mem b)

/-- A saving of even one label requires two boards that could pay
the same exact d-set after the flush. -/
theorem extract_two (u : Uniform X s) (valid : d≤s) (save : price X d<X.card) :
    ∃ B∈X,∃ C∈X,B≠C ∧ d≤(B ∩ C).card := by
  obtain ⟨F,h,e⟩ := best u valid
  choose g mem sub using fun x : ↥X => h.meets _ x.property
  have small : Fintype.card ↥F<Fintype.card ↥X := by
    rw [Fintype.card_coe,Fintype.card_coe,e]
    exact save
  let f : ↥X → ↥F := fun x => ⟨g x,mem x⟩
  have bad : ¬Function.Injective f :=
    fun j => (not_le_of_gt small) (Fintype.card_le_of_injective _ j)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨x,y,a,diff⟩ := bad
  have t : g x=g y := congrArg Subtype.val a
  have k : g x⊆x.val ∩ y.val := subset_inter (sub x) (by rw [t];exact sub y)
  exact ⟨x.val,x.property,y.val,y.property,fun eq => diff (Subtype.ext eq),
    (h.size _ (mem x)).ge.trans (card_le_card k)⟩

theorem sharing (u : Uniform X s) (valid : d≤s) :
    cost X Q d<X.card ↔ Shares X Q d := by
  rw [←late_price u Q,cost,cost]
  constructor
  · intro saved
    by_contra no
    apply (not_le_of_gt saved)
    apply sum_le_sum
    intro R _
    have a := bucket_size u Q R
    rw [entire a]
    by_contra small
    obtain ⟨B,b,C,c,diff,j⟩ := extract_two a valid (lt_of_not_ge small)
    obtain ⟨m,e⟩ := mem_filter.mp b
    obtain ⟨n,h⟩ := mem_filter.mp c
    exact no ⟨B,m,C,n,diff,e.trans h.symm,j⟩
  rintro ⟨B,b,C,c,diff,e,j⟩
  apply sum_lt_sum
  · intro R _
    rw [entire (bucket_size u Q R)]
    exact one_per_input (bucket_size u Q R) valid
  refine ⟨B ∩ Q,mem_powerset.mpr inter_subset_right,?_⟩
  have a := bucket_size u Q (B ∩ Q)
  rw [entire a]
  exact merge_two a valid (mem_filter.mpr ⟨b,rfl⟩) (mem_filter.mpr ⟨c,e.symm⟩) diff j

#print axioms one_per_input
#print axioms merge_two
#print axioms extract_two
#print axioms sharing
end Flush
