import Saturate
namespace Reveal
open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

def unitWord (i : J) : Truth J := fun j => decide (j=i)
def spokes (J : Type) [Fintype J] [DecidableEq J] : Book J := univ.image unitWord

omit [Fintype J] in
theorem units_inj : Function.Injective (unitWord (J:=J)) := by
  intro i j e
  simpa [unitWord] using congrFun e i

theorem in_spokes (i : J) : unitWord i∈spokes J := mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem unit_width {S : Book J} (sub : S⊆spokes J) (live : S.Nonempty) :
    width S≤S.card := by
  let K := univ.filter fun i => unitWord i∈S
  have small : K.image unitWord ⊆ S := by
    intro w h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp m).2
  have h1 := card_le_card small
  rw [card_image_of_injective _ units_inj] at h1
  let off : J → J × Bool := fun j => (j,false)
  have inj : Function.Injective off := fun _ _ h => congrArg Prod.fst h
  have more : (univ \ K).image off ⊆ flats S := by
    intro p h
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    apply (in_flats _ _).mpr
    intro w g
    obtain ⟨j,_,rfl⟩ := mem_image.mp (sub g)
    have ne : i≠j := by
      intro eq
      subst j
      exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨mem_univ _,g⟩)
    simp [off,belongs,unitWord,ne]
  have h2 := card_le_card more
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),card_univ] at h2
  have h3 := balance live
  omega

theorem unit_full (many : 1<Fintype.card J) : width (spokes J)=Fintype.card J := by
  have clear : flats (spokes J)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,c⟩ h
    obtain ⟨j,_,ne⟩ := exists_mem_ne (s:=(univ : Finset J)) (by rwa [card_univ]) i
    have x := sub_flat (in_spokes i) h
    have y := sub_flat (in_spokes j) h
    simp [belongs,unitWord,ne.symm] at x y
    grind
  simp [width,clear]

theorem unit_bad {b : ℕ} (batch : 2≤b) (d : Fintype.card J=b+1) :
    Bad (spokes J) b := by
  have many : 1<Fintype.card J := by omega
  obtain ⟨i,_⟩ := card_pos.mp (show 0<(univ : Finset J).card by rw [card_univ];omega)
  refine ⟨⟨_,in_spokes i⟩,ideal (fun _ => false),1,?_,by rw [unit_full many];omega⟩
  intro w m
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  have sub : diff (fun _ => false) (unitWord j)⊆{j} := by
    intro k h
    have no := (in_diff _ _ _).mp h
    simpa [unitWord] using no
  have e := card_le_card sub
  rw [card_singleton] at e
  rw [doubled,Nat.mul_one]
  omega

open scoped Classical
variable {X O : Type} [Fintype O] {C : Book J} {P : Process C X O}
variable {b T t : ℕ} {q : Policy X J}

theorem last_size (ok : EndB P b T q) (x : X) (a : t≤T) (last : T-t≤1) :
    (cell P x t).card≤Fintype.card O := by
  have hit (w : Actual (cell P x t)) :
      ∃ y, same P t x y ∧ P.goal y=w.val := (mem_filter.mp w.property).2
  choose f h using hit
  have inj : Function.Injective (fun w => P.signal (f w) t) := by
    intro u v e
    apply Subtype.ext
    rw [←(h u).2,←(h v).2]
    exact last_equal ok a last (h u).1 (h v).1 e
  have z := Fintype.card_le_of_injective _ inj
  unfold Actual at z
  rwa [Fintype.card_coe] at z

theorem few_letters (batch : 2≤b) (d : Fintype.card J=b+1)
    (few : Fintype.card O≤b) : FreeB (spokes J) b O := by
  rintro X P T ⟨q,ok⟩
  apply achieves (by omega)
  obtain ⟨i,_⟩ := card_pos.mp (show 0<(univ : Finset J).card by rw [card_univ];omega)
  obtain ⟨y,_⟩ := P.full _ (in_spokes i)
  refine ⟨budget ok y,?_⟩
  intro x t a
  have live : (cell P x t).Nonempty := ⟨_,member P x t⟩
  by_cases zero : T-t=0
  · have z := one_center ok x a
    rw [zero,Nat.mul_zero] at z ⊢
    exact (zero_center live z).le
  by_cases last : T-t≤1
  · have z := last_size ok x a last
    have h := unit_width (J:=J) (filter_subset _ _) live
    rw [show T-t=1 by omega,Nat.mul_one]
    exact h.trans (z.trans few)
  have many := Nat.mul_le_mul_left b (show 2≤T-t by omega)
  have h := balance live
  omega

theorem sharp_alphabet (batch : 2≤b) :
    FreeB (spokes (Fin (b+1))) b O ↔ Fintype.card O≤b := by
  refine ⟨fun ok => ?_,few_letters batch (Fintype.card_fin _)⟩
  by_contra! enough
  have bad := unit_bad batch (Fintype.card_fin (b+1))
  have all := (finite_saturation batch enough bad.1).mp ok
  have cut := (rounds (by omega)).mpr ((unrestricted (by omega) bad.1).mp all)
  exact no_bad.mp cut _ (Subset.refl _) bad

#print axioms units_inj
#print axioms in_spokes
#print axioms unit_width
#print axioms unit_full
#print axioms unit_bad
#print axioms last_size
#print axioms few_letters
#print axioms sharp_alphabet
end Reveal
