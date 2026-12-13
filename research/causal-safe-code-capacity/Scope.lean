import PairVC
namespace Reveal
open Finset
variable {J K : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {C : Book J}

/-- Pointwise equivalence outside the two exceptional widths. In the
exceptional widths both agreeing and disagreeing codebooks exist. -/
theorem agreement (live : C.Nonempty) (not3 : width C≠3) (not4 : width C≠4) :
    NoPrice C Bool ↔ NoPrice C (Fin 3) := by
  by_cases big : 5≤width C
  · exact tall_iff live big
  rw [bool_frontier.1,ternary_frontier.1]
  exact ⟨fun _ => atMostTwo (by omega),includes_three⟩

theorem exceptional {d : ℕ} (fits : d≤Fintype.card J) :
    (∃ C : Book J, C.Nonempty ∧ width C=d ∧ NoPrice C Bool ∧ ¬NoPrice C (Fin 3)) ↔
      d=3 ∨ d=4 := by
  constructor
  · rintro ⟨S,live,eq,yes,no⟩
    by_contra! miss
    exact no ((agreement live (by omega) (by omega)).mp yes)
  intro hit
  obtain ⟨S,live,eq,yes,count⟩ := (exact2 fits).2
  refine ⟨S,live,eq,yes,?_⟩
  intro h
  have bound := (exact3 fits).1 S live eq h
  have gap : capacity3 d<capacity2 d := by rcases hit with rfl|rfl <;> decide
  omega

/-- Even repetitions are allowed here because the stronger property
is inherited before the projection. -/
theorem all_views_tall (ok : NoPrice C Bool) (live : C.Nonempty) (big : 5≤width C)
    (f : K → J) : NoPrice (C.image (view f)) (Fin 3) := by
  apply ternary_frontier.1.mpr
  exact maps_triples (keeps_view f) (tall (bool_frontier.1.mp ok) live big)

theorem four_vc (ok : NoPrice C Bool) (dim : width C=4) (n : C.card=6) :
    (∃ g : Fin 2 → J, Shattered C g) ∧
    (∀ f : K → J, Shattered C f → Fintype.card K≤2) := by
  have live : C.Nonempty := card_pos.mp (by omega)
  refine ⟨maximal_four_vc (bool_frontier.1.mp ok) live dim n,?_⟩
  intro f sh
  have k := card_image_le (s:=C) (f:=view f)
  rw [sh.2,cube_size] at k
  by_contra! high
  have t := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤Fintype.card K by omega)
  omega

theorem maximal_tall_vc (ok : NoPrice C Bool) (live : C.Nonempty) (big : 5≤width C)
    (n : C.card=capacity2 (width C)) (f : K → J) (sh : Shattered C f) :
    Fintype.card K≤1 := by
  have complete := (binary_max5 live big).mp ⟨bool_frontier.1.mp ok,n⟩
  exact vc_chain (every_rank.mp complete).1 sh

#print axioms agreement
#print axioms exceptional
#print axioms all_views_tall
#print axioms four_vc
#print axioms maximal_tall_vc
end Reveal
