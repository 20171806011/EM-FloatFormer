import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Flush
open Finset
open scoped Classical

abbrev Family (L : Type) := Finset (Finset L)

variable {L : Type} [DecidableEq L] {X F : Family L} {s d : ℕ}

def Uniform (X : Family L) (s : ℕ) := ∀ B∈X,B.card=s

structure Hits (X : Family L) (d : ℕ) (F : Family L) : Prop where
  size : Uniform F d
  meets : ∀ B∈X,∃ D∈F,D⊆B

def Sized (X : Family L) (d n : ℕ) := ∃ F : Family L,Hits X d F ∧ F.card=n

noncomputable def price (X : Family L) (d : ℕ) :=
  if h : ∃ n,Sized X d n then Nat.find h else 0

theorem exists_hits (u : Uniform X s) (low : d≤s) : ∃ n,Sized X d n := by
  let F := X.biUnion (fun B => B.powersetCard d)
  refine ⟨F.card,F,⟨?_,?_⟩,rfl⟩
  · intro D h
    obtain ⟨B,_,m⟩ := mem_biUnion.mp h
    exact (mem_powersetCard.mp m).2
  intro B h
  obtain ⟨D,sub,e⟩ := exists_subset_card_eq (show d≤B.card from low.trans (u _ h).ge)
  exact ⟨D,mem_biUnion.mpr ⟨B,h,mem_powersetCard.mpr ⟨sub,e⟩⟩,sub⟩

theorem best (u : Uniform X s) (low : d≤s) :
    ∃ F : Family L,Hits X d F ∧ F.card=price X d := by
  rw [price,dite_eq_left (exists_hits u low)]
  exact Nat.find_spec (exists_hits u low)

omit [DecidableEq L] in
theorem minimal (h : Hits X d F) : price X d≤F.card := by
  have g : Sized X d F.card := ⟨F,h,rfl⟩
  have e : ∃ n,Sized X d n := ⟨_,g⟩
  rw [price,dite_eq_left e]
  exact Nat.find_min' e g

theorem lower {n : ℕ} (u : Uniform X s) (low : d≤s)
    (bound : ∀ F,Hits X d F → n≤F.card) : n≤price X d := by
  obtain ⟨F,h,e⟩ := best u low
  rw [←e]
  exact bound _ h

omit [DecidableEq L] in
theorem slice (U : Finset L) (s : ℕ) : Uniform (U.powersetCard s) s :=
  fun _ m => (mem_powersetCard.mp m).2

theorem entire (u : Uniform X s) : price X s=X.card := by
  apply Nat.le_antisymm
  · exact minimal (show Hits X s X from ⟨u,fun B h => ⟨B,h,Subset.rfl⟩⟩)
  apply lower u le_rfl
  intro F h
  apply card_le_card
  intro B m
  obtain ⟨D,g,sub⟩ := h.meets _ m
  have e : D=B := eq_of_subset_of_card_le sub (by rw [u _ m,h.size _ g])
  rwa [←e]

theorem no_debt (u : Uniform X s) (h : X.Nonempty) : price X 0=1 := by
  apply Nat.le_antisymm
  · have ok : Hits X 0 {∅} := by
      constructor
      · intro D m;rw [mem_singleton.mp m,card_empty]
      exact fun B _ => ⟨∅,mem_singleton_self _,empty_subset B⟩
    simpa using minimal ok
  apply lower u (Nat.zero_le _)
  intro F g
  obtain ⟨B,m⟩ := h
  obtain ⟨D,t,_⟩ := g.meets _ m
  exact card_pos.mpr ⟨D,t⟩

#print axioms exists_hits
#print axioms best
#print axioms minimal
#print axioms lower
#print axioms slice
#print axioms entire
#print axioms no_debt
end Flush
