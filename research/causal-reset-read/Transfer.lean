import Replan
namespace Reset
open Finset
open scoped Classical

variable {L X : Type} [DecidableEq L]
variable {V B D : Finset L} {x : X} {p : Plan L X}
variable {c d a b : ℕ} {cs ds : List ℕ}

theorem step_credit (ord : Covers (d::ds) (c::cs))
    (credit : min a (rank (c::cs))≤min b (rank (d::ds)))
    {hit got : Bool} (can : bit hit≤min a (c+cs.sum)) (saved : bit got≤bit hit) :
    bit got≤min b (d+ds.sum) ∧
    min (min a (c+cs.sum)-bit hit) (rank cs)≤
      min (min b (d+ds.sum)-bit got) (rank ds) := by
  have t : rank cs≤rank ds := tail_order ord 0
  have one : bit hit≤1 := by cases hit <;> decide
  rw [rank,rank] at credit
  omega

/-- The new calendar can replay the old successful behavior, in every
world on which it was correct. No new world-dependent input is supplied. -/
theorem transfer (ok : Good p cs B D x a) (sub : V⊆B)
    (room : V.card+min b ds.sum≤ds.sum)
    (ord : Covers ds cs) (credit : min a (rank cs)≤min b (rank ds)) :
    Good (replan p ds D V) ds B V x b := by
  induction p generalizing cs ds D V a b with
  | done y =>
    cases cs with
    | cons _ _ => exact False.elim ok.1
    | nil =>
      have h : y=x := ok.1.1
      rw [replan,h]
      exact finish_ok _ _ _ _ _ (by omega)
  | tick l R next ih =>
    cases cs with
    | nil => exact False.elim ok.1
    | cons c cs =>
      cases ds with
      | nil =>
        rw [rank,rank] at credit
        have z := hit_budget ok.1 ok.2
        rw [List.sum_cons] at z
        have e := no_hits ok.1 (by omega)
        have empty : V=∅ := by simpa using room
        exact ⟨⟨e,empty⟩,Nat.zero_le _⟩
      | cons d ds =>
        let j := port D V l
        let f := answer B V j
        let G := mark V j f
        have m : feed D V l f=answer B D l ∧ bit f≤bit (answer B D l) := mimic sub _ _
        obtain ⟨can,old⟩ := descend ok (b:=answer B D l) rfl
        obtain ⟨price,tail⟩ := step_credit ord credit can m.2
        obtain ⟨leg,sz⟩ := scoop_spec G d
        have newSub : G \ scoop G d ⊆ B := legal_damage sub j _
        have u : G.card=V.card+bit f := mark_size B V j
        rw [List.sum_cons] at room
        have carryDebt := carry G d ds.sum (min b (d+ds.sum)-bit f) (by omega)
        have go := ih (answer B D l) old newSub carryDebt (tail_order ord) tail
        rw [replan]
        apply assemble (b:=f) rfl leg (sz.le.trans (min_le_left _ _)) price
        dsimp only
        rw [m.1]
        exact go

theorem replay_success (ord : Covers ds cs) (ok : Runs p cs B ∅ x) :
    Runs (replan p ds ∅ ∅) ds B ∅ x ∧
    paid (replan p ds ∅ ∅) B ∅≤paid p B ∅ := by
  have h := transfer (a:=hits p B ∅) (b:=hits p B ∅) (p:=p) (x:=x) (B:=B) (D:=∅) (V:=∅)
    ⟨ok,le_rfl⟩ (empty_subset _) (by simp) ord (min_le_min le_rfl (ord 0))
  exact ⟨h.1,by rw [settled h.1,settled ok];exact h.2⟩

#print axioms step_credit
#print axioms transfer
#print axioms replay_success
end Reset
