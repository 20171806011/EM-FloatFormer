import Sealed
namespace Sealed
open Finset
noncomputable section
variable {I U : Type} {P : Domain I} {e : Encoder I U} {D : Decoder I U}

def knows (P : Domain I) (e : Encoder I U) :=
  ∃ val : U → Bool, ∀ θ x, P x → val (e (logbook θ x))=θ

def common (P : Domain I) (e : Encoder I U) :=
  ∃ book : U → I → Slot, ∀ θ x, P x → ∀ i, x i∈(book (e (logbook θ x)) i).val

def direct (val : U → Bool) (book : U → I → Slot) : Decoder I U where
  port := fun _ i => .fresh i
  report := fun u i b => (val u ^^ b.getD false,book u i)

theorem answer_iff [Nonempty I] :
    (∃ D, answers P e D) ↔ knows P e := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨fun u => (D.report u i (some false)).1,?_⟩
    intro θ x p
    have g := h θ x p (fun _ => false) i
    rw [transcript h θ x p] at g
    simpa using g
  · rintro ⟨val,h⟩
    refine ⟨direct val (fun _ _ => vertical false),?_⟩
    intro θ x p B i
    simp [output,direct,observe,h θ x p]

/-- Upgrade a given, unchanged encoder exactly when all the histories in
each fiber have a common witness at each late challenge. -/
theorem same_record [Nonempty I] :
    (∃ D, audited P e D) ↔ (∃ D, answers P e D) ∧ common P e := by
  constructor
  · rintro ⟨D,h⟩
    have g := audit_answers h
    refine ⟨⟨D,g⟩,fun u i => (D.report u i (some false)).2,?_⟩
    intro θ x p i
    have w := ((authentic ..).mp (h θ x p (fun _ => false) i)).2
    rw [transcript g θ x p] at w
    exact w
  · rintro ⟨a,book,hit⟩
    obtain ⟨val,h⟩ := answer_iff.mp a
    refine ⟨direct val book,?_⟩
    intro θ x p B i
    apply (authentic ..).mpr
    exact ⟨by simp [output,direct,observe,h θ x p],hit θ x p i⟩

/- Semantic set of possible old points under a fixed label at an index. -/
open scoped Classical in
def fiber (P : Domain I) (e : Encoder I U) (u : U) (i : I) :=
  univ.filter fun p => ∃ θ x, P x ∧ e (logbook θ x)=u ∧ x i=p

theorem extend_pair (s : Finset Point) (size : s.card≤2) :
    ∃ v : Slot, s⊆v.val := by
  by_cases full : s.card=2
  · exact ⟨⟨s,full⟩,Subset.rfl⟩
  by_cases non : s.Nonempty
  · obtain ⟨x,hit⟩ := non
    refine ⟨vertical x.1,?_⟩
    intro y h
    have eq := card_le_one.mp (show s.card≤1 by omega) y h x hit
    simp [eq,vertical_iff]
  · exact ⟨vertical false,fun _ m => (non ⟨_,m⟩).elim⟩

theorem common_iff : common P e ↔ ∀ u i, (fiber P e u i).card≤2 := by
  classical
  constructor
  · rintro ⟨book,h⟩ u i
    have sub : fiber P e u i⊆(book u i).val := by
      intro p a
      obtain ⟨θ,x,g,rfl,rfl⟩ := (mem_filter.mp a).2
      exact h θ x g i
    exact (card_le_card sub).trans_eq (book u i).property
  · intro h
    choose book hit using fun u i => extend_pair _ (h u i)
    refine ⟨book,?_⟩
    intro θ x p i
    exact hit _ _ (mem_filter.mpr ⟨mem_univ _,θ,x,p,rfl,rfl⟩)

theorem upgrade [Nonempty I] (ok : ∃ D, answers P e D) :
    (∃ D, audited P e D) ↔ ∀ u i, (fiber P e u i).card≤2 := by
  rw [same_record,common_iff]
  exact and_iff_right ok

/-- A named table of pointers; this is a counting description, not free metadata. -/
def covers (P : Domain I) (val : U → Bool) (book : U → I → Slot) :=
  ∀ θ x, P x → ∃ u, val u=θ ∧ ∀ i, x i∈(book u i).val

theorem from_audit [Nonempty I] (h : audited P e D) :
    ∃ val : U → Bool, ∃ book : U → I → Slot, covers P val book := by
  obtain ⟨a,book,hit⟩ := same_record.mp ⟨D,h⟩
  obtain ⟨val,kn⟩ := answer_iff.mp a
  exact ⟨val,book,fun θ x p => ⟨e (logbook θ x),kn θ x p,hit θ x p⟩⟩

/-- The encoder searches for a matching codeword using only archived cells.
Neither θ nor the latent points are arguments of the encoder. -/
theorem to_audit [Nonempty U] [Nonempty I] (val : U → Bool) (book : U → I → Slot)
    (cover : covers P val book) : ∃ e : Encoder I U, ∃ D, audited P e D := by
  classical
  let good (a : Archive I) (u : U) := ∀ i, a i (book u i)=some (val u)
  let e : Encoder I U := fun a => if h : ∃ u, good a u then Classical.choose h
                                  else Classical.choice ‹Nonempty U›
  have pick : ∀ θ x, P x → good (logbook θ x) (e (logbook θ x)) := by
    intro θ x p
    obtain ⟨u,c,g⟩ := cover θ x p
    have h : ∃ u, good (logbook θ x) u :=
      ⟨u,fun i => by simp [logbook,row,g i,c]⟩
    dsimp only [e]
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨e,direct val book,?_⟩
  intro θ x p B i
  have h := pick θ x p i
  simp only [verify,output,direct,observe,Option.getD_some]
  simpa using h

#print axioms answer_iff
#print axioms same_record
#print axioms extend_pair
#print axioms common_iff
#print axioms upgrade
#print axioms from_audit
#print axioms to_audit
end
end Sealed
