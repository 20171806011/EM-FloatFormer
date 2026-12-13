import Base
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} [DecidableEq A] [DecidableEq B] {X : Family A B} {h M : ℕ}

theorem profile (Y : Finset ↥X) (h M : ℕ) :
    (Y.biUnion fun x => options x.val h M).card=M*(shadow (Y.image Subtype.val) h).card := by
  have e : (Y.biUnion fun x => options x.val h M)=
      (univ : Finset (Fin M)) ×ˢ shadow (Y.image Subtype.val) h := by
    rw [shadow,image_biUnion]
    ext a
    simp [options]
  rw [e,card_product,card_univ,Fintype.card_fin]

theorem match_iff : Code X h M ↔ Hall X h M := by
  let q := fun x : ↥X => options x.val h M
  change (∃ f,Function.Injective f ∧ ∀ x,f x∈q x) ↔ _
  rw [←all_card_le_biUnion_card_iff_existsInjective' q]
  constructor
  · intro haveAll Y sub
    let Z := X.attach.filter fun x => x.val∈Y
    have e : Z.image Subtype.val=Y := by
      ext x
      constructor
      · intro k
        obtain ⟨z,g,rfl⟩ := mem_image.mp k
        exact (mem_filter.mp g).2
      intro k
      exact mem_image.mpr ⟨⟨x,sub k⟩,mem_filter.mpr ⟨mem_attach _ _,k⟩,rfl⟩
    have card : Z.card=Y.card := by rw [←e,card_image_of_injective _ Subtype.coe_injective]
    have a := haveAll Z
    unfold q at a
    rwa [profile,e,card] at a
  intro all Y
  have sub : Y.image Subtype.val⊆X := by
    intro x k
    obtain ⟨y,_,rfl⟩ := mem_image.mp k
    exact y.property
  have a := all _ sub
  rw [card_image_of_injective _ Subtype.coe_injective] at a
  unfold q
  rwa [profile]

#print axioms profile
#print axioms match_iff
end Rescan
