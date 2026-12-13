import Decode
import Slots
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} [DecidableEq B] {X : Family A B} {P : Finset A} {N : Finset B}
  {M s r l b : ℕ}

theorem install (sub : X⊆layer P N s) (room : admissible X s r l)
    (code : Code X (limit s r l b) M) : Feasible X N s r l b M := by
  obtain ⟨f,inj,mem⟩ := code
  choose K hidden count using fun x : ↥X => exists_subset_card_eq (room.2 _ x.property)
  let result := fun x : ↥X => (x.val.1,x.val.2 \ K x)
  let late := Function.extend f result (fun _ => (∅,∅))
  let old := Function.extend f (fun x => x.val.2) (fun _ => ∅)
  let p : Program X M :=
    ⟨fun x => ((f x).2,K x),fun x => (f x).1,fun m T _ => late (m,T),
      fun m T => reply (old (m,T))⟩
  have h := fun x => tape_mem.mp (mem_product.mp (mem x)).2
  have bound (x : ↥X) : (f x).2.card≤b ∧ (f x).2.card+(K x).card≤r := by
    have a := (h x).2
    have y := room.1
    rw [count]
    unfold limit at a
    omega
  refine ⟨p,?_,?_⟩
  · intro x
    exact ⟨(h x).1,hidden x,(bound x).2⟩
  intro x j _
  have e : old (f x)=x.val.2 := inj.extend_apply _ _ x
  have k : late (f x)=result x := inj.extend_apply _ _ x
  unfold p
  dsimp only
  rw [e,k]
  have sz := (layer_mem.mp (sub x.property)).2.2
  unfold weight at sz
  have a := card_le_card (hidden x)
  have c := count x
  have paid := (bound x).1
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · exact disjoint_left.mpr (fun _ i m => (mem_sdiff.mp m).2 i)
  · exact union_sdiff_of_subset (hidden x)
  · change x.val.1.card+(x.val.2 \ K x).card≤l
    rw [card_sdiff_of_subset (hidden x)]
    omega
  change (f x).2.card+(K x).card+(x.val.1.card+(x.val.2 \ K x).card)≤s+b
  rw [card_sdiff_of_subset (hidden x)]
  omega

variable [DecidableEq A]

theorem exact (sub : X⊆layer P N s) (nonempty : X.Nonempty) :
    Feasible X N s r l b M ↔ admissible X s r l ∧ Hall X (limit s r l b) M := by
  rw [←match_iff]
  exact ⟨extract sub nonempty,fun h => install sub h.1 h.2⟩

#print axioms install
#print axioms exact
end Rescan
