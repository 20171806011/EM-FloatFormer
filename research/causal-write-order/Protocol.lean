import Converse
namespace Timing
open Finset
open scoped Classical

/-- At the handoff, only the partial permanent board and an M-label survive.
A query leaf selects one external port; there is no fresh address input. -/
structure Code (X M : Type) (H : ℕ) where
  board : X → Finset (Fin H)
  label : X → M
  probe : M → Tree (Fin H) X

variable {X M : Type} {H s q : ℕ}

def chosen (c : Code X M H) (x : X) :=
  (c.probe (c.label x)).out (sense (c.board x))

def bill (c : Code X M H) (x : X) :=
  (c.probe (c.label x)).cost (sense (c.board x))

def cleanup (c : Code X M H) (x : X) := univ \ c.board (chosen c x)

def static (c : Code X M H) := ∀ m, (c.probe m).Batch

def response [DecidableEq X] (x : X) (b : Bool) : Option X → Bool
  | none => false
  | some j => if j=x then b else false

theorem must_query [DecidableEq X] {x : X} {a : Option X} (decode : Bool → Bool)
    (ok : ∀ b,decode (response x b a)=b) : a=some x := by
  have no : response x false a≠response x true a :=
    fun e => Bool.false_ne_true ((ok false).symm.trans ((congrArg decode e).trans (ok true)))
  cases a with
  | none => exact False.elim (no rfl)
  | some j =>
    by_cases e : j=x
    · rw [e]
    simp [response,e] at no

structure Fits (c : Code X M H) (s q : ℕ) : Prop where
  room : s≤H
  cut : ∀ x,(c.board x).card=s
  price : ∀ x,bill c x≤q
  route : ∀ x,chosen c x=x

def Feasible (X M : Type) (H s q : ℕ) := ∃ c : Code X M H,Fits c s q
def Preselected (X M : Type) (H s q : ℕ) := ∃ c : Code X M H,static c ∧ Fits c s q

variable {c : Code X M H}

theorem report [DecidableEq X] (ok : Fits c s q) (x : X) (b : Bool) :
    response x b (some (chosen c x))=b := by simp [response,ok.route]

theorem finish (ok : Fits c s q) (x : X) :
    Disjoint (c.board x) (cleanup c x) ∧
    (cleanup c x).card=H-s ∧ c.board x ∪ cleanup c x=univ := by
  unfold cleanup
  rw [ok.route]
  refine ⟨?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ m h => (mem_sdiff.mp h).2 m
  · rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,ok.cut]
  ext j
  simp

theorem records_separate (ok : Fits c s q) {x y : X} (label : c.label x=c.label y)
    (same : c.board x=c.board y) : x=y := by
  have h : chosen c x=chosen c y := by simp only [chosen,label,same]
  rwa [ok.route,ok.route] at h

theorem board_separates {c : Code X Unit H} (ok : Fits c s q) :
    Function.Injective c.board := fun _ _ h => records_separate ok (Subsingleton.elim _ _) h

theorem upper [Fintype X] [Fintype M] (ok : Fits c s q) :
    Fintype.card X≤Fintype.card M*volume s (H-s) q := by
  have g : Set.MapsTo c.label ↑(univ : Finset X) ↑(univ : Finset M) :=
    fun _ _ => mem_univ _
  calc
    _ = ∑ m : M,(univ.filter fun x => c.label x=m).card := by
      simpa using card_eq_sum_card_fiberwise g
    _ ≤ ∑ _m : M,volume s (H-s) q := by
      apply sum_le_sum
      intro m _
      apply node_bound c.board (c.probe m) _ univ
      · rw [card_univ,Fintype.card_fin,Nat.add_sub_of_le ok.room]
      · intro x _;simp [ok.cut]
      · intro _ _ _ _ a h;exact False.elim (h (mem_univ a))
      · intro x h
        have e := ok.route x
        unfold chosen at e
        rwa [(mem_filter.mp h).2] at e
      intro x h
      have e := ok.price x
      unfold bill at e
      rwa [(mem_filter.mp h).2] at e
    _ = _ := by simp

theorem any_queries [Fintype X] [Fintype M] (ok : Fits c s q) :
    Fintype.card X≤Fintype.card M*2^q := by
  have sep : Function.Injective (chosen c) := by
    intro x y e
    rwa [ok.route,ok.route] at e
  exact Tree.capacity c.probe c.label (fun x => sense (c.board x)) sep _ ok.price

#print axioms must_query
#print axioms report
#print axioms finish
#print axioms records_separate
#print axioms board_separates
#print axioms upper
#print axioms any_queries
end Timing
