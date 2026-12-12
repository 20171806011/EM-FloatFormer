import World
namespace Reveal
open Finset
variable {J : Type}

def Between (x y z : Truth J) := ∀ j, x j=y j → z j=x j

def Triple (C : Book J) := ∀ x∈C, ∀ y∈C, ∀ z∈C,
  Between x y z ∨ Between x z y ∨ Between y z x

def Spanned (C : Book J) := ∀ S : Book J, S⊆C → S.Nonempty →
  ∃ x∈S, ∃ y∈S, ∀ z∈S, Between x y z

theorem swap {x y z : Truth J} : Between x y z ↔ Between y x z :=
  ⟨fun h j e => (h j e.symm).trans e.symm,fun h j e => (h j e.symm).trans e.symm⟩

variable [Fintype J]

def diff (x y : Truth J) := univ.filter fun j => x j≠y j

theorem in_diff (x y : Truth J) (j : J) : j∈diff x y ↔ x j≠y j := by simp [diff]

theorem diff_symm (x y : Truth J) : diff x y=diff y x := by
  ext j
  simp [in_diff,ne_comm]

theorem between_iff (x y z : Truth J) :
    Between x y z ↔ diff x z⊆diff x y := by
  constructor
  · intro h j m
    exact (in_diff _ _ _).mpr fun eq => ((in_diff _ _ _).mp m) (h j eq).symm
  · intro h j eq
    by_contra no
    exact (in_diff _ _ _).mp (h ((in_diff _ _ _).mpr (Ne.symm no))) eq

theorem longest {x y z : Truth J} (a : Between x z y)
    (b : (diff x z).card≤(diff x y).card) : Between x y z := by
  have eq := eq_of_subset_of_card_le ((between_iff _ _ _).mp a) b
  exact (between_iff _ _ _).mpr eq.ge

theorem diameter {C : Book J} (ok : Triple C) : Spanned C := by
  classical
  intro S sub live
  obtain ⟨⟨x,y⟩,inS,mx⟩ := exists_max_image (S ×ˢ S)
    (fun p => (diff p.1 p.2).card) (live.product live)
  obtain ⟨a,b⟩ := mem_product.mp inS
  refine ⟨x,a,y,b,?_⟩
  intro z g
  rcases ok _ (sub a) _ (sub b) _ (sub g) with yes|first|last
  · exact yes
  · exact longest first (mx (x,z) (mem_product.mpr ⟨a,g⟩))
  · apply swap.mp
    apply longest last
    rw [diff_symm y x]
    exact mx (y,z) (mem_product.mpr ⟨b,g⟩)

variable [DecidableEq J]

theorem missed (x y : Truth J) : (ideal x \ ideal y).card=(diff x y).card := by
  let loc := fun j => (j,x j)
  have inj : Function.Injective loc := fun _ _ h => congrArg Prod.fst h
  have eq : ideal x \ ideal y=(diff x y).image loc := by
    ext ⟨j,b⟩
    rw [mem_sdiff,belongs,belongs,mem_image]
    constructor
    · rintro ⟨rfl,ne⟩
      exact ⟨j,(in_diff _ _ _).mpr (Ne.symm ne),rfl⟩
    · rintro ⟨k,h,g⟩
      have a : k=j := congrArg Prod.fst g
      subst k
      have b0 : x j=b := congrArg Prod.snd g
      exact ⟨b0,fun p => (in_diff _ _ _).mp h (b0.trans p.symm)⟩
  rw [eq,card_image_of_injective _ inj]

theorem doubled (x y : Truth J) :
    dist (ideal x) (ideal y)=2*(diff x y).card := by
  rw [dist,missed,missed,diff_symm y x]
  omega

#print axioms swap
#print axioms in_diff
#print axioms diff_symm
#print axioms between_iff
#print axioms longest
#print axioms diameter
#print axioms missed
#print axioms doubled
end Reveal
