import Build
namespace Reset
open Finset
open scoped Classical

structure Code (X M : Type) (H : ℕ) where
  board : X → Finset (Fin H)
  label : X → M
  probe : M → Plan (Fin H) X

variable {X M : Type} {H s w : ℕ} {cs : List ℕ}

/-- The charge is the actual number of restored positions, not a charge
on mere permission to restore or an average over names. -/
structure Fits (c : Code X M H) (s w : ℕ) (cs : List ℕ) : Prop where
  room : s≤H
  initial : ∀ x,(c.board x).card=s
  final : ∀ x,Runs (c.probe (c.label x)) cs (c.board x) ∅ x
  budget : ∀ x,paid (c.probe (c.label x)) (c.board x) ∅≤w

def Feasible (X M : Type) (H s w : ℕ) (cs : List ℕ) :=
  ∃ c : Code X M H,Fits c s w cs

theorem settled {L : Type} [DecidableEq L] {p : Plan L X} {B : Finset L} {x : X}
    (leg : Runs p cs B ∅ x) : paid p B ∅=hits p B ∅ := by
  simpa using (ledger leg).1

variable [Fintype X] [Fintype M]

theorem calendar_bound {c : Code X M H} (ok : Fits c s w cs) :
    Fintype.card X≤Fintype.card M*capacity s (H-s) w cs := by
  have g : Set.MapsTo c.label ↑(univ : Finset X) ↑(univ : Finset M) :=
    fun _ _ => mem_univ _
  calc
    _ = ∑ m : M,(univ.filter fun x => c.label x=m).card := by
      simpa using card_eq_sum_card_fiberwise g
    _ ≤ ∑ _m : M,capacity s (H-s) w cs := by
      apply sum_le_sum
      intro m _
      apply node_bound c.board (c.probe m) _ univ ∅
      · rw [card_univ,Fintype.card_fin,Nat.add_sub_of_le ok.room]
      · intro x _;simp [ok.initial]
      · intro _ _ _ _ a h;exact False.elim (h (mem_univ a))
      intro x h
      rw [←(mem_filter.mp h).2]
      exact ⟨ok.final x,(settled (ok.final x)).symm.le.trans (ok.budget x)⟩
    _ = _ := by simp

variable [Nonempty X]

theorem install (room : s≤H) (cap : Fintype.card X≤Fintype.card M*capacity s (H-s) w cs) :
    Feasible X M H s w cs := by
  let n := capacity s (H-s) w cs
  have h : Fintype.card X≤Fintype.card (M × Fin n) := by
    rw [Fintype.card_prod,Fintype.card_fin];exact cap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let fiber := fun m => univ.filter (fun x => (e x).1=m)
  have bound : ∀ m,(fiber m).card≤n := by
    intro m
    have inj : Set.InjOn (fun x => (e x).2) ↑(fiber m) := by
      intro i a j b r
      exact e.injective (Prod.ext ((mem_filter.mp a).2.trans (mem_filter.mp b).2.symm) r)
    have b := card_le_univ ((fiber m).image (fun x => (e x).2))
    rwa [card_image_iff.mpr inj,Fintype.card_fin] at b
  have typ : (univ : Finset (Fin H)).card=s+(H-s) := by
    rw [card_univ,Fintype.card_fin,Nat.add_sub_of_le room]
  choose E p eval using (fun m => pack (fiber m) _ ∅ ∅ s (H-s) w cs typ (by simp)
    (by simp) (by simp) (bound m))
  let c : Code X M H := ⟨fun x => E (e x).1 x,fun x => (e x).1,p⟩
  have works (x : X) : (c.board x).card=s ∧
      Good (c.probe (c.label x)) cs (c.board x) ∅ x w := by
    have h := (eval (e x).1 x (mem_filter.mpr ⟨mem_univ _,rfl⟩)).2
    rw [empty_union] at h
    exact h
  refine ⟨c,room,fun x => (works x).1,fun x => (works x).2.1,?_⟩
  intro x
  rw [settled (works x).2.1]
  exact (works x).2.2

theorem calendar_exact : Feasible X M H s w cs ↔
    s≤H ∧ Fintype.card X≤Fintype.card M*capacity s (H-s) w cs := by
  constructor
  · rintro ⟨_,h⟩;exact ⟨h.room,calendar_bound h⟩
  exact fun h => install h.1 h.2

#print axioms settled
#print axioms calendar_bound
#print axioms install
#print axioms calendar_exact
end Reset
