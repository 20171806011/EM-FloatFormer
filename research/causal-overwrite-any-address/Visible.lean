import Nested
import Mathlib.Data.Fintype.Option
namespace Revise
open Finset
noncomputable section
variable {d r : ℕ} {U : Type} {F : Driver d U} {q : U → Tree d} {p : State d U}
  {u v w : U} {k : ℕ}

/-- The zero-path set is chosen once, *at the return label*. -/
theorem distinguish (ok : correct F q p) (reach : seen F p (u,∅))
    (back : returnable F (front d k) (u,∅))
    (short : via F (front d k) (u,∅) (v,front d k \ zeroPath (q u)))
    (i : Fin d) (safe : i∉zeroPath (q u)) (le : k≤i.val)
    (long : via F (front d (i.val+1)) (u,∅) (w,front d (i.val+1) \ zeroPath (q u))) :
    v≠w := by
  intro same
  subst w
  let P := zeroPath (q u)
  let B := front d k \ P
  let C := front d (i.val+1) \ P
  let Y := C \ B
  have sub : B⊆C := fun j hj => mem_sdiff.mpr
    ⟨front_mono (by omega : k≤i.val+1) (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
  have outside : ∀ j∈Y, j∉front d k := by
    intro j hj mem
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    exact b (mem_sdiff.mpr ⟨mem,(mem_sdiff.mp a).2⟩)
  have extra_return := transport (back _ short) outside
  have a : extra (v,B) Y=(v,C) := by
    exact Prod.ext rfl (union_sdiff_of_subset sub)
  have b : extra (u,∅) Y=(u,Y) := by simp [extra]
  change via F _ (extra (v,B) Y) _ at extra_return
  rw [a,b] at extra_return
  have collision := after (after reach long) extra_return
  have yes : Y.Nonempty := by
    refine ⟨i,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(front_iff ..).mpr (Nat.lt_succ_self _),safe⟩,?_⟩⟩
    exact fun f => (not_lt.mpr le) ((front_iff ..).mp (mem_sdiff.mp f).1)
  exact separated ok reach collision yes (fun j h => (mem_sdiff.mp (mem_sdiff.mp h).1).2)

theorem visible_lower [Fintype U] (ok : correct F q p) (cap : budget q r) :
    d-r+1≤Fintype.card U := by
  obtain ⟨u,reach,rev⟩ := common_zero F p
  let P := zeroPath (q u)
  have len : P.card≤r := (path_bound _).trans (cap _)
  have reps (k : ℕ) : ∃ v, via F (front d k) (u,∅) (v,front d k \ P) := by
    obtain ⟨v,h⟩ := from_empty F u (front d k \ P)
    exact ⟨v,widen h sdiff_subset⟩
  choose rep use_rep using reps
  let g : Option (↥(Pᶜ)) → U
    | none => rep 0
    | some i => rep (i.val.val+1)
  have sep (a : ↥(Pᶜ)) (k : ℕ) (small : k≤a.val.val) : rep k ≠ rep (a.val.val+1) :=
    distinguish ok reach (rev k (by omega)) (use_rep k) _ (mem_compl.mp a.property)
      small (use_rep _)
  have injective : Function.Injective g := by
    intro a b e
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact (sep b 0 (Nat.zero_le _) e).elim
    | some a =>
      cases b with
      | none => exact (sep a 0 (Nat.zero_le _) e.symm).elim
      | some b =>
        by_cases h : a.val.val=b.val.val
        · exact congrArg some (Subtype.ext (Fin.ext h))
        rcases lt_or_gt_of_ne h with c|c
        · exact (sep b _ c e).elim
        · exact (sep a _ c e.symm).elim
  have enough := Fintype.card_le_of_injective g injective
  rw [Fintype.card_option,Fintype.card_coe,card_compl,Fintype.card_fin] at enough
  omega

#print axioms distinguish
#print axioms visible_lower
end
end Revise
