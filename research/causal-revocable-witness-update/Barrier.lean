import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Dominating
import Interface
namespace Revise
open Finset

def region (D : Five → Report) (j : Group) :=
  univ.filter fun u => group (D u).2=j

theorem disjoint_regions (D : Five → Report) {a b : Group} (e : a≠b) :
    Disjoint (region D a) (region D b) := by
  rw [disjoint_left]
  exact fun _ x y => e (((mem_filter.mp x).2).symm.trans (mem_filter.mp y).2)

theorem all_regions (D : Five → Report) :
    (∑ j, (region D j).card)=32 := by
  simp only [region,card_filter]
  rw [sum_comm]
  simp [Five,Row]

theorem full {E : Raw → Five} {T : Five → Group → Five} {D : Five → Report}
    {d : Five → Five → ℕ} {h : ℕ} (ok : revised d h E T D) :
    Function.Surjective (fun x => E (record x)) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨separates (visible_of_revised ok), rfl⟩).2

theorem forced_cover {E : Raw → Five} {T : Five → Group → Five}
    {D : Five → Report} (ok : revised d5 1 E T D) (j : Group) :
    dominates (region D j) := by
  intro u
  obtain ⟨x,rfl⟩ := full ok u
  exact ⟨_,mem_filter.mpr ⟨mem_univ _,(ok x j).2.2.1⟩,(ok x j).1⟩

/-- This argument does not use the initial decoder at all. -/
theorem impossible (E : Raw → Five) (T : Five → Group → Five) (D : Five → Report) :
    ¬revised d5 1 E T D := by
  intro ok
  have g := sum_le_sum (s:=univ) (fun j _ => no_six _ (forced_cover ok j))
  rw [sum_const,card_univ,all_regions] at g
  have k : Fintype.card Group=5 := by decide
  rw [k] at g
  exact (by decide : ¬(5 • (7:ℕ)≤32)) g

theorem status_from_slot (A : Raw) (z : Report) (j : Group)
    (old : A z.2=some z.1.1 ∧ group z.2=j) :
    valid A j ((z.1.1,(group z.2).isSome),z.2) :=
  ⟨old.1,old.2,congrArg Option.isSome old.2⟩

/-- Drop the flag entirely. The true shared bit and surviving address alone
still force the same obstruction, with no pre-update query required. -/
theorem stable_bit_alone (E : Raw → Five) (T : Five → Group → Five)
    (D : Five → Bool × Addr) :
    ¬∀ x j, let u := E (record x)
      d5 u (T u j)≤1 ∧ record x (D (T u j)).2=some (D (T u j)).1 ∧
      group (D (T u j)).2=j := by
  intro ok
  apply impossible E T (fun u => (((D u).1,(group (D u).2).isSome),(D u).2))
  intro x j
  exact ⟨(ok x j).1, (ok x j).2.1, (ok x j).2.2, congrArg Option.isSome (ok x j).2.2⟩

theorem no_phase_five (E : Raw → Five) (T : Five → Group → Five)
    (D : Five → Report) (h : ℕ) (old : before E D) :
    ¬revised d5 h E T D := by
  intro ok
  let x : Five := (false,0)
  obtain ⟨y,g⟩ := full ok (T (E (record x)) none)
  have a := (old y).2
  have b := (ok x none).2.2.2
  dsimp only at g
  rw [g] at a
  exact Bool.noConfusion (a.symm.trans b)

#print axioms disjoint_regions
#print axioms all_regions
#print axioms full
#print axioms forced_cover
#print axioms impossible
#print axioms status_from_slot
#print axioms stable_bit_alone
#print axioms no_phase_five
end Revise
