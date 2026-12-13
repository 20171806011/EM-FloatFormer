import PartialMask
namespace Reveal
open Finset
variable {k : ℕ} {G Y : Finset (Main k)}

theorem guessed_size (G : Finset (Main k)) (e : Case k) :
    (guessed G e).card=G.card := by
  have inj : Function.Injective (fun j : Main k => ((Sum.inl j : Rows k),e.major)) :=
    fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)
  rw [guessed,card_image_of_injective _ inj]

theorem seen_size (Y : Finset (Main k)) (e : Case k) :
    (seenTrue Y e).card=Y.card := by
  have inj : Function.Injective
      (fun j : Main k => ((Sum.inl j : Rows k),direction e (.inl j))) :=
    fun _ _ h => Sum.inl.inj (congrArg Prod.fst h)
  rw [seenTrue,card_image_of_injective _ inj]

theorem with_aux_size (G : Finset (Main k)) (e : Case k) :
    (withAux G e).card=G.card+(4*k+1) := by
  have dis : Disjoint (guessed G e) (rightLit k e.spare) := by
    apply disjoint_left.mpr
    intro p m n
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    obtain ⟨i,_,h⟩ := mem_image.mp n
    simp at h
  rw [withAux,card_union_of_disjoint dis,guessed_size,right_size]

theorem with_mask_size (dis : Disjoint G Y) (e : Case k) :
    (withMask G Y e).card=G.card+(4*k+1)+Y.card := by
  have sep : Disjoint (withAux G e) (seenTrue Y e) := by
    apply disjoint_left.mpr
    intro p m n
    obtain ⟨j,y,rfl⟩ := mem_image.mp n
    rcases mem_union.mp m with left|right
    · obtain ⟨i,g,h⟩ := mem_image.mp left
      have ij : i=j := Sum.inl.inj (congrArg Prod.fst h)
      exact disjoint_left.mp dis (ij ▸ g) y
    obtain ⟨i,_,h⟩ := mem_image.mp right
    simp at h
  rw [withMask,card_union_of_disjoint sep,with_aux_size,seen_size]

theorem with_mask_guard (G Y : Finset (Main k)) (e : Case k) :
    (withMask G Y e \ ideal (direction e)).card≤min k G.card := by
  have inc : withMask G Y e \ ideal (direction e)⊆guessed G e \ ideal (direction e) := by
    intro p m
    obtain ⟨b,n⟩ := mem_sdiff.mp m
    refine mem_sdiff.mpr ⟨?_,n⟩
    rcases mem_union.mp b with a | c
    · rcases mem_union.mp a with g | r
      · exact g
      obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact (n ((belongs _ _ _).mpr rfl)).elim
    obtain ⟨i,_,rfl⟩ := mem_image.mp c
    exact (n ((belongs _ _ _).mpr rfl)).elim
  have truth : guessed G e⊆ideal (optimistic e) := by
    intro p m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact (belongs _ _ _).mpr rfl
  apply (card_le_card inc).trans
  apply le_min ((rise _ _ _ truth).trans (errors_only e))
  exact (card_le_card sdiff_subset).trans (guessed_size G e).le

theorem adding_aux (G : Finset (Main k)) (e : Case k) :
    dist (guessed G e) (withAux G e)≤4*k+1 := by
  have a := accounting (guessed G e) (withAux G e)
  have inc : guessed G e⊆withAux G e := subset_union_left
  rw [sdiff_eq_empty_iff_subset.mpr inc,card_empty,guessed_size,with_aux_size] at a
  omega

theorem adding_mask (dis : Disjoint G Y) (e : Case k) :
    dist (withAux G e) (withMask G Y e)≤Y.card := by
  have a := accounting (withAux G e) (withMask G Y e)
  have inc : withAux G e⊆withMask G Y e := subset_union_left
  rw [sdiff_eq_empty_iff_subset.mpr inc,card_empty,with_aux_size,with_mask_size dis] at a
  omega

theorem correcting (dis : Disjoint G Y)
    (bill : 2*k+2*min k G.card≤G.card+Y.card) (e : Case k) :
    dist (withMask G Y e) (ideal (direction e))≤2*k := by
  have a := accounting (withMask G Y e) (ideal (direction e))
  have b := with_mask_guard G Y e
  rw [with_mask_size dis,size,row_size] at a
  omega

#print axioms guessed_size
#print axioms seen_size
#print axioms with_aux_size
#print axioms with_mask_size
#print axioms with_mask_guard
#print axioms adding_aux
#print axioms adding_mask
#print axioms correcting
end Reveal
