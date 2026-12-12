import Matched
namespace Sealed
open Finset
noncomputable section
variable {I U : Type} {m : ℕ}

/-- A local three-history obstruction is sufficient and necessary. -/
def triples (P : Domain I) (e : Encoder I U) :=
  ∀ u i, ∀ s⊆fiber P e u i, s.card≤3 → ∃ v : Slot, s⊆v.val

theorem triples_iff (P : Domain I) (e : Encoder I U) :
    triples P e ↔ common P e := by
  rw [common_iff]
  constructor
  · intro t u i
    by_contra! large
    obtain ⟨s,sub,size⟩ := exists_subset_card_eq (show 3≤(fiber P e u i).card by omega)
    obtain ⟨v,g⟩ := t u i s sub (by omega)
    have c := (card_le_card g).trans_eq v.property
    omega
  · intro h u i s sub _
    exact extend_pair _ ((card_le_card sub).trans (h u i))

theorem triple_test [Nonempty I] (P : Domain I) (e : Encoder I U) (a : ∃ D, answers P e D) :
    (∃ D, audited P e D) ↔ triples P e := by
  rw [same_record,triples_iff]
  exact and_iff_right a

/-- The first coordinate is observable from erasure status at one named old
slot *when the raw row is available*, not from a retained answer-only label. -/
def firstMark (a : Archive I) (i : I) :=
  (a i (vertical true)).isSome

theorem recover_first (θ : Bool) (x : Pattern I) (i : I) :
    firstMark (logbook θ x) i=(x i).1 := by
  cases c : (x i).1 <;> simp [firstMark,logbook,row,vertical_iff,c]

def pairedWindow (i j : Fin m) : Window m := ⟨{i,j},by simp⟩

theorem parity_pair (z : Seed m) (i j : Fin m) (ne : i≠j) :
    parity z (pairedWindow i j)=(z i ^^ z j) := by
  have two : (pairedWindow i j).val.toList.length=2 := by
    rw [length_toList];exact card_pair ne
  obtain ⟨a,b,w⟩ := List.length_eq_two.mp two
  have left : i=a ∨ i=b := by
    have h : i∈(pairedWindow i j).val.toList := by simp [pairedWindow]
    simpa [w] using h
  have right : j=a ∨ j=b := by
    have h : j∈(pairedWindow i j).val.toList := by simp [pairedWindow]
    simpa [w] using h
  rw [parity,w]
  rcases left with rfl|rfl <;> rcases right with rfl|rfl <;>
    first | contradiction | simp [parityList,Bool.xor_comm]

def checkThree (i j : Fin m) (a : Archive (Window m)) : Prop :=
  firstMark a (pairedWindow i j)=(firstMark a (basis i) ^^ firstMark a (basis j))

theorem code_obeys (i j : Fin m) (ne : i≠j) (θ : Bool)
    (x : Pattern (Window m)) (p : coded m x) : checkThree i j (logbook θ x) := by
  obtain ⟨z,g⟩ := p
  simp only [checkThree,recover_first,g,singleton_parity,parity_pair z i j ne]

theorem free_can_violate (i j : Fin m) (θ : Bool) (η : Tape m) :
    ¬checkThree i j (logbook θ (freePattern (fun _ => true) η)) := by
  simp [checkThree,recover_first,freePattern]

#print axioms triples_iff
#print axioms triple_test
#print axioms recover_first
#print axioms parity_pair
#print axioms code_obeys
#print axioms free_can_violate
end
end Sealed
