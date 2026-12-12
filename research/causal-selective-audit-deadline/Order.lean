import Record
namespace Patch
open Finset
variable {I J : Type} [Fintype I]

abbrev OrderOf (I : Type) [Fintype I] := I ≃ Fin (Fintype.card I)

/-- Ties in an arbitrary key can be broken without changing weak inequalities. -/
theorem ordered (f : I → ℕ) :
    ∃ p : OrderOf I, ∀ i j, (p i).val ≤ (p j).val → f i ≤ f j := by
  classical
  let t := Fintype.equivFin I
  let R := fun i j => f i<f j ∨ f i=f j ∧ (t i).val<(t j).val
  let prev := fun j => univ.filter (fun i => R i j)
  have no (i : I) : i∉prev i := by simp [prev,R]
  let rank := fun i => (prev i).card
  have small (i : I) : rank i<Fintype.card I := by
    apply (card_lt_iff_ne_univ _).mpr
    intro h
    exact no i (h.symm ▸ mem_univ i)
  have lt (i j : I) (h : R i j) : rank i < rank j := by
    apply card_lt_card
    have sub : prev i⊆prev j := by
      intro k m
      have x := (mem_filter.mp m).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold R at x h ⊢
      omega
    exact (ssubset_iff_of_subset sub).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,no i⟩
  let q := fun i => (⟨rank i,small i⟩ : Fin (Fintype.card I))
  have inj : Function.Injective q := by
    intro i j g
    have eq : rank i=rank j := congrArg Fin.val g
    have a : ¬R i j := fun h => (lt i j h).ne eq
    have b : ¬R j i := fun h => (lt j i h).ne eq.symm
    apply t.injective
    apply Fin.ext
    unfold R at a b
    omega
  have bij := (Fintype.bijective_iff_injective_and_card q).mpr ⟨inj,by simp⟩
  refine ⟨Equiv.ofBijective q bij,?_⟩
  intro i j b
  by_contra! h
  exact (lt j i (Or.inl h)).not_ge b

def early (p : OrderOf I) (k : ℕ) := univ.filter (fun i => (p i).val<k)
def late (p : OrderOf I) (k : ℕ) := univ.filter (fun i => k≤(p i).val)

theorem mem_early (p : OrderOf I) (k : ℕ) (i : I) : i∈early p k ↔ (p i).val<k := by
  simp [early]
theorem mem_late (p : OrderOf I) (k : ℕ) (i : I) : i∈late p k ↔ k≤(p i).val := by
  simp [late]

theorem early_size (p : OrderOf I) {k : ℕ} (b : k≤Fintype.card I) :
    (early p k).card=k := by
  classical
  let val := fun i => (p i).val
  have inj : Function.Injective val := fun _ _ h => p.injective (Fin.ext h)
  have eq : (early p k).image val=range k := by
    ext r
    simp only [mem_image,mem_early,mem_range]
    constructor
    · rintro ⟨i,h,rfl⟩
      exact h
    · intro h
      obtain ⟨i,q⟩ := p.surjective ⟨r,by omega⟩
      exact ⟨i,by simpa [q],by simp [val,q]⟩
  rw [← card_image_of_injective _ inj,eq,card_range]

theorem late_size (p : OrderOf I) {k : ℕ} (b : k≤Fintype.card I) :
    (late p k).card=Fintype.card I-k := by
  classical
  have eq : late p k=(early p k)ᶜ := by ext; simp [mem_late,mem_early]
  rw [eq,card_compl,early_size p b]

variable [DecidableEq J]

def debt (A : I → Finset J) (p : OrderOf I) (k : ℕ) := (late p k).biUnion A
def Deadline (A : I → Finset J) (e T : ℕ) (p : OrderOf I) :=
  ∀ k, k<Fintype.card I → (k+1)*need e + (debt A p k).card ≤ T+1
def Achievable (A : I → Finset J) (e T : ℕ) := ∃ p, Deadline A e T p

#print axioms ordered
#print axioms mem_early
#print axioms mem_late
#print axioms early_size
#print axioms late_size
end Patch
