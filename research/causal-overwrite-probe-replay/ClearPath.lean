import Adaptive
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r h : ℕ} {U : Type}
  {F : Table d U} {q : U → Tree d} {p : State d U}
  {u v : U} {X Y H S : Bits d}

/-- Clear the original positive positions once each, in any order.
The final arguments are the reached summary and the union of actual reads. -/
inductive Clear (F : Table d U) : U → Bits d → U → Bits d → Prop
  | stop {u : U} : Clear F u ∅ u ∅
  | more {u : U} {X : Bits d} {v : U} {S : Bits d} {i : Fin d} (here : i∈X)
      (tail : Clear F (result (F u i false) X) (X.erase i) v S) :
      Clear F u X v (touches (F u i false) X∪S)

theorem clear_exists (F : Table d U) (u : U) (X : Bits d) :
    ∃ v S, Clear F u X v S := by
  induction X using Finset.induction_on generalizing u with
  | empty => exact ⟨u,∅,.stop⟩
  | @insert i X ni ih =>
    obtain ⟨v,S,a⟩ := ih (result (F u i false) (insert i X))
    exact ⟨v,_,.more (mem_insert_self ..) (by rwa [erase_insert ni])⟩

theorem clear_actual (c : Clear F u X v S) (a : Reach F p u X) : Reach F p v ∅ := by
  induction c with
  | stop => exact a
  | @more w Y z B i _ _ ih => exact ih (a.step i false)

theorem init_zero (F : Table d U) (p : State d U) : ∃ v, Reach F p v ∅ := by
  obtain ⟨v,S,c⟩ := clear_exists F p.1 p.2
  exact ⟨v,clear_actual c .initial⟩

theorem clear_extra (c : Clear F u X v S) (cap : outside F p h) (a : Reach F p u X) :
    (S\X).card≤X.card*h := by
  induction c with
  | stop => simp
  | @more w Y z B i m _ ih =>
    have rest := ih (a.step i false)
    have one := cap _ _ a i m
    have s : (touches (F w i false) Y∪B)\Y ⊆
        (touches (F w i false) Y\Y) ∪ (B\Y.erase i) := by
      intro j g
      simp only [mem_sdiff,mem_union,mem_erase] at *
      tauto
    refine (card_le_card s).trans ((card_union_le ..).trans ?_)
    rw [←card_erase_add_one m,Nat.succ_mul]
    omega

/-- Replay exactly the same clear instructions. The entire update trace, not
just its last return value, is stable on a disjoint extra support. -/
theorem clear_replay (c : Clear F u X v S)
    (fresh : Disjoint H X) (avoid : Disjoint H S)
    (a : Reach F p u (X∪H)) : Reach F p v H := by
  induction c with
  | stop => simpa using a
  | @more w Y z B i m _ ih =>
    have only : Disjoint H (touches (F w i false) Y) :=
      disjoint_left.mpr fun _ j k => disjoint_left.mp avoid j (mem_union_left _ k)
    have same := (replay_choice _ _ _ only).1
    have hi : i∉H := fun e => disjoint_left.mp fresh e m
    have post : (Y∪H).erase i=Y.erase i ∪ H := by ext j;simp;grind
    apply ih
    · exact disjoint_left.mpr fun _ j k => disjoint_left.mp fresh j (mem_erase.mp k).2
    · exact disjoint_left.mpr fun _ j k => disjoint_left.mp avoid j (mem_union_right _ k)
    · have a' := a.step i false
      rw [same,write] at a'
      simpa [post] using a'

/-- Only the distinct addresses external to the original support are charged. -/
def footprint (X S : Bits d) (tree : Tree d) := (S ∪ zeroPath tree) \ X

theorem footprint_bound (c : Clear F u X v S) (cap : outside F p h) (a : Reach F p u X)
    (b : budget q r) : (footprint X S (q v)).card≤X.card*h+r := by
  have sub : footprint X S (q v) ⊆ (S\X)∪zeroPath (q v) := by
    intro i m
    simp only [footprint,mem_sdiff,mem_union] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (clear_extra c cap a) ((path_bound _).trans (b v))))

theorem footprint_separates (c : Clear F u X v S) (ok : solves F q p) (a : Reach F p u X)
    (yes : H.Nonempty) (fresh : Disjoint H X) (miss : Disjoint H (footprint X S (q v))) :
    ¬Reach F p u (X∪H) := by
  intro y
  have no : Disjoint H (S∪zeroPath (q v)) := by
    apply disjoint_left.mpr
    intro i e m
    exact disjoint_left.mp miss e (mem_sdiff.mpr ⟨m,disjoint_left.mp fresh e⟩)
  have low := clear_actual c a
  have high := clear_replay c fresh
    (disjoint_left.mpr fun _ e m => disjoint_left.mp no e (mem_union_left _ m)) y
  have val := (ok _ _ high).mpr yes
  rw [path_same _ _ (fun _ e m => disjoint_left.mp no e (mem_union_right _ m))] at val
  exact not_nonempty_empty ((ok _ _ low).mp val)

theorem guard (ok : solves F q p) (cap : outside F p h) (b : budget q r)
    (a : Reach F p u X) :
    ∃ B : Bits d, B.card≤X.card*h+r ∧
      ∀ H, H.Nonempty → Disjoint H X → Disjoint H B → ¬Reach F p u (X∪H) := by
  obtain ⟨v,S,c⟩ := clear_exists F u X
  exact ⟨footprint X S (q v),footprint_bound c cap a b,
    fun _ => footprint_separates c ok a⟩

#print axioms clear_exists
#print axioms clear_actual
#print axioms init_zero
#print axioms clear_extra
#print axioms clear_replay
#print axioms footprint_bound
#print axioms footprint_separates
#print axioms guard
end
end Revise.Replay
