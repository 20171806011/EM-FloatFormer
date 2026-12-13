import Transfer
namespace Reset
open Finset
open scoped Classical

variable {L X M : Type} [DecidableEq L]
variable {B D V : Finset L} {x : X} {p : Plan L X} {cs ds : List ℕ}

def slip (B D : Finset L) : Option L → List (L × Bool)
  | none => []
  | some j => [(j,answer B D (some j))]

def receipts : Plan L X → Finset L → Finset L → List (L × Bool)
  | .done _,_,_ => []
  | .tick a R next,B,D =>
    let b := answer B D a
    slip B D a ++ receipts (next b) B (mark D a b \ R b)

theorem slip_sub (B D V : Finset L) (a : Option L) :
    (slip B V (port D V a)).Sublist (slip B D a) := by
  cases a with
  | none => exact List.nil_sublist _
  | some j =>
    by_cases h : j∈D ∨ j∈V
    · rw [port,ite_eq_left h]
      exact List.nil_sublist _
    push Not at h
    simp [port,slip,h.1,h.2,answer]

theorem no_new_reads (B V : Finset L) (ds : List ℕ) (x : X) :
    receipts (finish x V ds) B V=[] := by
  induction ds generalizing V with
  | nil => rfl
  | cons d ds ih =>
    rw [finish,receipts]
    exact ih (V \ scoop V d)

/-- The real coordinate/answer sequence is obtained by deleting
entries from the old one, with no new sensor data. -/
theorem receipt_sub (p : Plan L X) (D V B : Finset L) (ds : List ℕ) (sub : V⊆B) :
    (receipts (replan p ds D V) B V).Sublist (receipts p B D) := by
  induction p generalizing ds D V with
  | done x =>
    rw [replan,no_new_reads]
    exact List.nil_sublist _
  | tick a R next ih =>
    cases ds with
    | nil => exact List.nil_sublist _
    | cons d ds =>
      rw [replan,receipts,receipts]
      apply List.Sublist.append (slip_sub B D V a)
      dsimp only
      rw [(mimic sub D a).1]
      exact ih _ _ _ ds (legal_damage sub _ _)

def Compiles (ds cs : List ℕ) :=
  ∀ (L X : Type) [DecidableEq L] (p : Plan L X),∃ t : Plan L X,∀ B x,
    Runs p cs B ∅ x →
    Runs t ds B ∅ x ∧ paid t B ∅≤paid p B ∅ ∧
      (receipts t B ∅).Sublist (receipts p B ∅)

theorem physical_compile (ord : Covers ds cs) : Compiles ds cs := by
  intro L X _ p
  refine ⟨replan p ds ∅ ∅,?_⟩
  intro B x h
  obtain ⟨e,w⟩ := replay_success ord h
  exact ⟨e,w,receipt_sub _ _ _ _ _ (empty_subset _)⟩

theorem preserve_code (a : Compiles ds cs) {H s w : ℕ} {c : Code X M H}
    (ok : Fits c s w cs) :
    ∃ t : Code X M H,t.board=c.board ∧ t.label=c.label ∧ Fits t s w ds := by
  choose Q h using fun m => a (Fin H) X (c.probe m)
  refine ⟨⟨c.board,c.label,Q⟩,rfl,rfl,ok.room,ok.initial,?_,?_⟩
  · intro x
    exact (h _ _ _ (ok.final x)).1
  intro x
  exact (h _ _ _ (ok.final x)).2.1.trans (ok.budget x)

/-- Operational upgrade, with quantifiers over old programs before
worlds. The code and label need not be redesigned. -/
theorem compiler_exact : Compiles ds cs ↔ Covers ds cs := by
  refine ⟨?_,physical_compile⟩
  intro a
  apply universal_order.mp
  intro X M _ _ _ H s w h
  obtain ⟨_,ok⟩ := h
  obtain ⟨t,_,_,g⟩ := preserve_code a ok
  exact ⟨t,g⟩

theorem compiler_iff_value : Compiles ds cs ↔ Simulates ds cs := by
  rw [compiler_exact,universal_order]

#print axioms slip_sub
#print axioms no_new_reads
#print axioms receipt_sub
#print axioms physical_compile
#print axioms preserve_code
#print axioms compiler_exact
#print axioms compiler_iff_value
end Reset
