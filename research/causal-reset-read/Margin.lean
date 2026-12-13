import Scan
namespace Reset
open Finset
open scoped Classical

variable {L X M : Type} [DecidableEq L] {k q w : ℕ}

/-- Unlike Feasible, the physical encoder E is fixed in advance. -/
def Readable (E : X → Finset L) (M : Type) (q w : ℕ) :=
  ∃ (tag : X → M) (probe : M → Plan L X),∀ x,
    Runs (probe (tag x)) (terminal q w) (E x) ∅ x ∧
    paid (probe (tag x)) (E x) ∅≤w

theorem fixed_bound [Fintype L] [Fintype X] [Fintype M] {E : X → Finset L}
    (size : Fintype.card L=k+k) (wt : ∀ x,(E x).card=k)
    (r : Readable E M q w) : Fintype.card X≤Fintype.card M*volume (min k w) k q := by
  obtain ⟨f,p,ok⟩ := r
  have g : Set.MapsTo f ↑(univ : Finset X) ↑(univ : Finset M) :=
    fun _ _ => mem_univ _
  rw [←terminal_capacity]
  calc
    _ = ∑ m : M,(univ.filter fun x => f x=m).card := by
      simpa using card_eq_sum_card_fiberwise g
    _ ≤ ∑ _m : M,capacity k k w (terminal q w) := by
      apply sum_le_sum
      intro m _
      apply node_bound E (p m) _ univ ∅
      · rw [card_univ,size]
      · intro x _;simp [wt]
      · intro _ _ _ _ a h;exact False.elim (h (mem_univ a))
      intro x h
      rw [←(mem_filter.mp h).2]
      exact ⟨(ok x).1,(settled (ok x).1).symm.le.trans (ok x).2⟩
    _ = _ := by simp

theorem misses_all_hits (room : q≤k) (few : w<q) : volume (min k w) k q<2^q := by
  unfold volume
  rw [min_eq_left (by omega : q≤min k w+k)]
  have sub : patterns (min k w) k q ⊂ univ := by
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    refine ⟨univ,mem_univ _,?_⟩
    rw [in_patterns,card_univ,Fintype.card_fin]
    omega
  have h := card_lt_card sub
  rwa [card_univ,Fintype.card_finset,Fintype.card_fin] at h

theorem misses_middle (room : q≤k) (few : w<q/2) : 2*volume (min k w) k q<2^q := by
  let A := patterns (min k w) k q
  let flip : Finset (Fin q) → Finset (Fin q) := fun u => uᶜ
  have inj : Function.Injective flip := by
    intro a b h
    have e := congrArg flip h
    simpa [flip] using e
  have small : ∀ a∈A,a.card≤w := fun a h => ((in_patterns _).mp h).1.trans (min_le_right _ _)
  have big : ∀ a∈A.image flip,q≤a.card+w := by
    intro a h
    obtain ⟨b,u,rfl⟩ := mem_image.mp h
    have e := small b u
    have g := card_compl_add_card b
    rw [Fintype.card_fin] at g
    unfold flip
    omega
  have dis : Disjoint A (A.image flip) := by
    apply disjoint_left.mpr
    intro a h r
    have f := small a h
    have g := big a r
    omega
  have m : w+1≤(univ : Finset (Fin q)).card := by rw [card_univ,Fintype.card_fin];omega
  obtain ⟨a,_,h⟩ := exists_subset_card_eq m
  have strict : A ∪ A.image flip ⊂ univ := by
    apply (ssubset_iff_of_subset (subset_univ _)).mpr
    refine ⟨a,mem_univ _,?_⟩
    intro u
    rcases mem_union.mp u with v|v
    · have e := small a v;omega
    have e := big a v;omega
  have g := card_lt_card strict
  rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,
    Fintype.card_finset,Fintype.card_fin] at g
  unfold volume
  rw [min_eq_left (by omega : q≤min k w+k),Nat.two_mul]
  exact g

theorem bit_bound (s z q : ℕ) : volume s z q≤2^q := by
  have h := card_le_univ (patterns s z (min q (s+z)))
  rw [Fintype.card_finset,Fintype.card_fin] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (min_le_left _ _))

#print axioms fixed_bound
#print axioms misses_all_hits
#print axioms misses_middle
#print axioms bit_bound
end Reset
