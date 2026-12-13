import Full
namespace Rescan
open Finset
open scoped Classical

variable {A B : Type} {P : Finset A} {N : Finset B} {X : Family A B}
  {s r l h b M : ℕ}

theorem population (P : Finset A) (N : Finset B) (s : ℕ) :
    (layer P N s).card=Nat.choose (P.card+N.card) s := by
  let f := fun x : Board A B => x.1.disjSum x.2
  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨a,c⟩ := disjSum_inj.mp e
    exact Prod.ext a c
  have z : (layer P N s).image f=(P.disjSum N).powersetCard s := by
    ext U
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨x,m,rfl⟩
      obtain ⟨a,c,w⟩ := layer_mem.mp m
      exact ⟨disjSum_mono a c,(card_disjSum _ _).trans w⟩
    rintro ⟨sub,sz⟩
    obtain ⟨a,c⟩ := subset_disjSum.mp sub
    exact ⟨(U.toLeft,U.toRight),layer_mem.mpr
      ⟨a,c,card_toLeft_add_card_toRight.trans sz⟩,toLeft_disjSum_toRight⟩
  rw [←card_image_of_injective _ inj,z,card_powersetCard,card_disjSum]

theorem no_paid_hits (V : Finset A) : tapes V 0={∅} := by
  ext T
  rw [tape_mem,mem_singleton]
  constructor
  · intro g
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero g.2)
  rintro rfl
  exact ⟨empty_subset _,le_rfl⟩

variable [DecidableEq A]

theorem empty_tape (x : X.Nonempty) : shadow X 0={∅} := by
  ext T
  rw [shadow,mem_biUnion]
  simp only [no_paid_hits]
  obtain ⟨y,m⟩ := x
  exact ⟨fun g => by obtain ⟨_,_,a⟩ := g;exact a,fun a => ⟨y,m,a⟩⟩

theorem hall_zero (x : X.Nonempty) : Hall X 0 M ↔ X.card≤M := by
  constructor
  · intro a
    simpa [empty_tape x] using a X Subset.rfl
  intro h Y sub
  by_cases k : Y.Nonempty
  · rw [empty_tape k,card_singleton,Nat.mul_one]
    exact (card_le_card sub).trans h
  rw [not_nonempty_iff_eq_empty.mp k,card_empty]
  exact Nat.zero_le _

variable [DecidableEq B]

theorem no_signal (room : s≤P.card+N.card) (z : limit s r l b=0) :
    Feasible (layer P N s) N s r l b M ↔
      s-l≤r ∧ min P.card s≤l ∧ Nat.choose (P.card+N.card) s≤M := by
  rw [exact Subset.rfl (has_worlds room),room_iff room,z,hall_zero (has_worlds room),
    population,and_assoc]

theorem tight (room : s≤P.card+N.card) (money : r+l=s) :
    Feasible (layer P N s) N s r l b M ↔
      min P.card s≤l ∧ Nat.choose (P.card+N.card) s≤M := by
  rw [no_signal room (by unfold limit;omega),and_iff_right (by omega : s-l≤r)]

#print axioms population
#print axioms no_paid_hits
#print axioms empty_tape
#print axioms hall_zero
#print axioms no_signal
#print axioms tight
end Rescan
