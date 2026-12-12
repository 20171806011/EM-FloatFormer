import Frontier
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

theorem private_units : Singles (spokes J) := by
  intro w h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  refine ⟨(i,false),by simp [belongs,unitWord],?_⟩
  intro v m ne
  obtain ⟨j,_,rfl⟩ := mem_image.mp m
  have diff : i≠j := fun eq => ne (congrArg unitWord eq.symm)
  simp [belongs,unitWord,diff]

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

theorem proper_triples {S : Book J} (sub : S⊆spokes J) (tiny : S.card≤3) :
    NoPrice S Bool := by
  apply bool_frontier.1.mpr
  intro R inside live big
  have r := unit_width (Subset.trans inside sub) live
  have t := card_le_card inside
  omega

omit [Fintype J] in
theorem odd_unit {a b c : J} (x : a≠b) (y : a≠c) :
    ¬Between (unitWord b) (unitWord c) (unitWord a) := by
  intro good
  have eq := good a (by simp [unitWord,x,y])
  simp [unitWord,x] at eq

abbrev A3 := Fin 3
abbrev A4 := Fin 4
def trio3 := trio (unitWord (0:A3)) (unitWord 1) (unitWord 2)
def quad4 := quad (unitWord (0:A4)) (unitWord 1) (unitWord 2) (unitWord 3)

theorem three_safe (C : Book A3) : NoPrice C Bool :=
  small_cube paired_bool (by simp [A3])

theorem three_gap {C : Book A3} (sub : trio3⊆C) :
    ∃ P : Process C (Actual C) (Fin 3), Feasible P 9 1 ∧ ¬Feasible P 9 0 := by
  obtain ⟨tag,inj⟩ := two_tags (show (0:Fin 3)≠1 by decide)
  obtain ⟨p⟩ := ternary_three (a:=unitWord (0:A3)) (b:=unitWord 1) (c:=unitWord 2)
    (u:=(0:Fin 3)) (v:=1) (z:=2) (by decide) (by decide) (by decide)
    (odd_unit (by decide) (by decide)) (odd_unit (by decide) (by decide))
    (odd_unit (by decide) (by decide))
  have h := split_cost inj p sub ⟨unitWord 0,by simp [trio]⟩
  have d : cutoff A3+1+(width trio3-2)=9 := by decide +kernel
  unfold trio3 at d
  rw [d] at h
  exact ⟨_,h⟩

theorem four_gap {C : Book A4} (sub : quad4⊆C) :
    ∃ P : Process C (Actual C) Bool, Feasible P 12 1 ∧ ¬Feasible P 12 0 := by
  obtain ⟨p⟩ := binary_four (tag:=id) Function.injective_id private_units
    (in_spokes (0:A4)) (in_spokes 1) (in_spokes 2) (in_spokes 3)
    (fun h => (by decide : (1:A4)≠0) (units_inj h))
    (fun h => (by decide : (2:A4)≠0) (units_inj h))
    (fun h => (by decide : (2:A4)≠1) (units_inj h))
    (fun h => (by decide : (3:A4)≠0) (units_inj h))
    (fun h => (by decide : (3:A4)≠1) (units_inj h))
    (fun h => (by decide : (3:A4)≠2) (units_inj h))
  have h := split_cost (tag:=id) Function.injective_id p sub ⟨unitWord 0,by simp [quad]⟩
  have d : cutoff A4+1+(width quad4-2)=12 := by decide +kernel
  unfold quad4 at d
  rw [d] at h
  exact ⟨_,h⟩

theorem four_needed :
    (∀ S : Book A4, S⊆quad4 → S.card≤3 → NoPrice S Bool) ∧ ¬OneTest quad4 Bool := by
  constructor
  · intro S incl tiny
    have sub : quad4⊆spokes A4 := insert_subset (in_spokes _)
      (insert_subset (in_spokes _) (insert_subset (in_spokes _)
        (singleton_subset_iff.mpr (in_spokes _))))
    exact proper_triples (Subset.trans incl sub) tiny
  · intro h
    obtain ⟨_,yes,no⟩ := four_gap (Subset.refl _)
    exact no (h _ _ _ yes)

#print axioms units_inj
#print axioms in_spokes
#print axioms private_units
#print axioms unit_width
#print axioms proper_triples
#print axioms odd_unit
#print axioms three_safe
#print axioms three_gap
#print axioms four_gap
#print axioms four_needed
end Reveal
