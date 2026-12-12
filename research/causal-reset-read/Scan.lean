import Terminal
namespace Reset
open Finset
open scoped Classical

variable {L X : Type} [DecidableEq L]

/-- A list of predetermined sites. The debt set is reconstructed from
actual answers, never supplied as a new observation. -/
def scan (f : Finset L → X) : List L → Finset L → Plan L X
  | [],D => .done (f D)
  | [a],D =>
    let R := mark D (some a)
    .tick (some a) R (fun b => .done (f (R b)))
  | a::a'::l,D =>
    .tick (some a) (fun _ => ∅) (fun b => scan f (a'::l) (mark D (some a) b))

theorem advance (a : L) (D B U : Finset L) :
    mark D (some a) (answer B D (some a)) ∪ (U ∩ B)=D ∪ (insert a U ∩ B) := by
  by_cases g : a∈B
  · rw [insert_inter_of_mem g,union_insert]
    by_cases h : a∈D
    · rw [insert_eq_of_mem (mem_union_left _ h)]
      simp [mark,answer,h]
    simp [mark,answer,g,h]
  have e : insert a U ∩ B=U ∩ B := by
    ext j
    by_cases u : j=a
    · subst j;simp [g]
    simp [u]
  rw [e]
  simp [mark,answer,g]

theorem scan_ledger (f : Finset L → X) (l : List L) (B D : Finset L) (w : ℕ)
    (clean : l=[] → D=∅) (budget : (D ∪ (l.toFinset ∩ B)).card≤w) :
    Runs (scan f l D) (terminal l.length w) B D (f (D ∪ (l.toFinset ∩ B))) ∧
      paid (scan f l D) B D=(D ∪ (l.toFinset ∩ B)).card := by
  induction l generalizing D with
  | nil =>
    rw [clean rfl]
    simp [scan,Runs,terminal,paid,tally]
  | cons a l ih =>
    rw [List.toFinset_cons,←advance] at budget ⊢
    cases l with
    | nil =>
      simp only [List.toFinset_nil,empty_inter,union_empty] at budget ⊢
      rw [scan,show terminal [a].length w=[w] from rfl,Runs]
      constructor
      · exact ⟨Subset.rfl,budget,rfl,by simp⟩
      rw [paid_step]
      rfl
    | cons a' l =>
      obtain ⟨leg,g⟩ := ih _ (by simp) budget
      rw [scan,List.length_cons,List.length_cons,terminal,Runs,paid_step]
      simp only [sdiff_empty,card_empty,zero_add]
      exact ⟨⟨empty_subset _,le_rfl,leg⟩,g⟩

theorem fixed_list (f : Finset L → X) (T B : Finset L) (w : ℕ) (x : X)
    (budget : (T ∩ B).card≤w) (out : f (T ∩ B)=x) :
    Runs (scan f T.toList ∅) (terminal T.card w) B ∅ x ∧
    paid (scan f T.toList ∅) B ∅≤w := by
  have h := scan_ledger f T.toList B ∅ w (fun _ => rfl) (by simpa using budget)
  rw [length_toList,toList_toFinset,empty_union,out] at h
  exact ⟨h.1,h.2.le.trans budget⟩

#print axioms advance
#print axioms scan_ledger
#print axioms fixed_list
end Reset
