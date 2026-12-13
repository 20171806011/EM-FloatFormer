import Frontier
import Shape
namespace Reveal
open Finset
variable {J : Type} [Fintype J] {C S H : Book J} {x y z : Truth J}

def active (C : Book J) : Finset J := univ.filter fun j => ∃ a∈C, ∃ b∈C, a j≠b j

def Covers (C : Book J) (u v : Truth J) := ∀ w∈C, Between u v w

theorem in_active (j : J) : j∈active C ↔ ∃ a∈C, ∃ b∈C, a j≠b j := by
  simp [active]

theorem fixed_at {j : J} (h : j∉active C) (a : x∈C) (b : y∈C) : x j=y j := by
  by_contra e
  exact h ((in_active _).mpr ⟨x,a,y,b,e⟩)

theorem active_mono (sub : S⊆C) : active S⊆active C := by
  intro j h
  obtain ⟨a,m,b,g,e⟩ := (in_active _).mp h
  exact (in_active _).mpr ⟨a,sub m,b,sub g,e⟩

theorem diff_sub (a : x∈C) (b : y∈C) : diff x y ⊆ active C :=
  fun _ m => (in_active _).mpr ⟨x,a,y,b,(in_diff _ _ _).mp m⟩

theorem covers_diff (h : Covers C x y) : active C⊆diff x y := by
  intro i m
  obtain ⟨a,g,b,f,e⟩ := (in_active _).mp m
  exact (in_diff _ _ _).mpr fun v => e ((h _ g i v).trans (h _ f i v).symm)

theorem active_eq (a : x∈C) (b : y∈C) (h : Covers C x y) :
    active C=diff x y := Subset.antisymm (covers_diff h) (diff_sub a b)

theorem active_bound (C : Book J) : C.card≤2^(active C).card := by
  classical
  let f : Truth J → (↥(active C) → Bool) := fun w j => w j.val
  have inj : Set.InjOn f (↑C : Set (Truth J)) := by
    intro u hu v hv e
    funext i
    by_cases m : i∈active C
    · exact congrFun e ⟨i,m⟩
    exact fixed_at m hu hv
  have g := card_le_univ (C.image f)
  rw [card_image_of_injOn inj,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at g
  exact g

variable [DecidableEq J]

theorem active_card (live : C.Nonempty) : (active C).card=width C := by
  obtain ⟨w,m⟩ := live
  let loc := fun j => (j,w j)
  have inj : Function.Injective loc := fun _ _ h => congrArg Prod.fst h
  have eq : flats C=(univ \ active C).image loc := by
    ext ⟨i,b⟩
    rw [in_flats,mem_image]
    constructor
    · intro h
      have wb := (belongs _ _ _).mp (h _ m)
      refine ⟨i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,Prod.ext rfl wb⟩
      intro ch
      obtain ⟨a,g,c,f,e⟩ := (in_active _).mp ch
      exact e (((belongs _ _ _).mp (h _ g)).trans ((belongs _ _ _).mp (h _ f)).symm)
    · rintro ⟨j,p,e⟩ v g
      have ji : j=i := congrArg Prod.fst e
      subst j
      exact (belongs _ _ _).mpr ((fixed_at (mem_sdiff.mp p).2 g m).trans (congrArg Prod.snd e))
  have total := balance (show C.Nonempty from ⟨w,m⟩)
  rw [eq,card_image_of_injective _ inj] at total
  have n := card_sdiff_add_card_eq_card (subset_univ (active C))
  rw [card_univ] at n
  omega

theorem size_bound (live : C.Nonempty) : C.card≤2^width C := by
  rw [←active_card live]
  exact active_bound C

theorem width_mono (sub : S⊆C) : width S ≤ width C :=
  Nat.sub_le_sub_left (card_le_card (smaller sub)) _

theorem dimension (a : x∈C) (b : y∈C) (h : Covers C x y) :
    (diff x y).card=width C := by
  rw [←active_eq a b h,active_card ⟨_,a⟩]

theorem lift_cover (sub : S⊆C) (live : S.Nonempty) (eq : width C≤width S)
    (h : Covers S x y) : Covers C x y := by
  have activeEq := eq_of_subset_of_card_le (active_mono sub) (by
    rw [active_card (live.mono sub),active_card live]
    exact eq)
  obtain ⟨z,m⟩ := live
  intro w k j e
  have outside : j∉active C := by
    rw [←activeEq]
    exact fun g => (in_diff _ _ _).mp (covers_diff h g) e
  exact (fixed_at outside k (sub m)).trans (h _ m j e)

#print axioms in_active
#print axioms fixed_at
#print axioms active_mono
#print axioms diff_sub
#print axioms covers_diff
#print axioms active_eq
#print axioms active_bound
#print axioms active_card
#print axioms size_bound
#print axioms width_mono
#print axioms dimension
#print axioms lift_cover
end Reveal
