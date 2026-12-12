import Overwrite
namespace Revise.Replay
open Finset
noncomputable section
variable {d t r h : ℕ} {U : Type}

/-- Internal nodes perform exactly one read from the current, unchanged vector.
Every leaf returns the new summary without retaining the transcript. -/
inductive Choice (d : ℕ) (U : Type)
  | done (u : U)
  | ask (i : Fin d) (zero one : Choice d U)

open Choice

def result : Choice d U → Bits d → U
  | done u,_ => u
  | ask i l q,X => if i∈X then result q X else result l X

def cost : Choice d U → Bits d → ℕ
  | done _,_ => 0
  | ask i l q,X => (if i∈X then cost q X else cost l X)+1

def touches : Choice d U → Bits d → Bits d
  | done _,_ => ∅
  | ask i l q,X => insert i (if i∈X then touches q X else touches l X)

theorem touch_count (c : Choice d U) (X : Bits d) :
    (touches c X).card≤cost c X := by
  induction c with
  | done u => simp [touches,cost]
  | ask i l q left right =>
    rw [touches,cost]
    exact (card_insert_le ..).trans (Nat.succ_le_succ (by split <;> assumption))

theorem replay_choice (c : Choice d U) (X H : Bits d)
    (miss : Disjoint H (touches c X)) :
    result c (X∪H)=result c X ∧ touches c (X∪H)=touches c X ∧ cost c (X∪H)=cost c X := by
  induction c with
  | done u => simp [result,touches,cost]
  | ask i l q left right =>
    have h : i∉H := fun m => disjoint_left.mp miss m (by simp [touches])
    by_cases b : i∈X
    · have tail : Disjoint H (touches q X) :=
        disjoint_left.mpr fun a m j => disjoint_left.mp miss m (by simp [touches,b,j])
      obtain ⟨v,z,w⟩ := right tail
      simp [result,touches,cost,b,v,z,w]
    · have tail : Disjoint H (touches l X) :=
        disjoint_left.mpr fun a m j => disjoint_left.mp miss m (by simp [touches,b,j])
      obtain ⟨v,z,w⟩ := left tail
      simp [result,touches,cost,b,h,v,z,w]

abbrev Table (d : ℕ) (U : Type) := U → Fin d → Bool → Choice d U

/-- Arbitrary finite histories, generated one true overwrite at a time. -/
inductive Reach (F : Table d U) (p : State d U) : U → Bits d → Prop
  | initial : Reach F p p.1 p.2
  | step {u X} (now : Reach F p u X) (i : Fin d) (b : Bool) :
      Reach F p (result (F u i b) X) (write X i b)

def solves (F : Table d U) (q : U → Tree d) (p : State d U) :=
  ∀ u X, Reach F p u X → (read (q u) X=true ↔ X.Nonempty)

def paid (F : Table d U) (p : State d U) (t : ℕ) :=
  ∀ u X, Reach F p u X → ∀ i b, cost (F u i b) X≤t

/-- Only a real 1-to-0 deletion is constrained in this assumption. -/
def ownOnClear (F : Table d U) (p : State d U) :=
  ∀ u X, Reach F p u X → ∀ i∈X, i∈touches (F u i false) X

/-- Only a real 0-to-1 edit needs to be nondecreasing. -/
def rising [PartialOrder U] (F : Table d U) (p : State d U) :=
  ∀ u X, Reach F p u X → ∀ i, i∉X → u≤result (F u i true) X

/-- Locations not occupied *before this deletion*. The eventual guard can be
smaller, as earlier-removed locations are also excluded from its charge. -/
def outside (F : Table d U) (p : State d U) (h : ℕ) :=
  ∀ u X, Reach F p u X → ∀ i∈X, (touches (F u i false) X \ X).card≤h

variable {F : Table d U} {p : State d U}

theorem raw_bound (cap : paid F p t) : outside F p t := by
  intro u X ok i _
  exact (card_le_card sdiff_subset).trans
    ((touch_count _ _).trans (cap _ _ ok i false))

theorem own_bound (cap : paid F p t) (own : ownOnClear F p) : outside F p (t-1) := by
  intro u X ok i a
  have c := (touch_count _ _).trans (cap _ _ ok i false)
  have sub : touches (F u i false) X \ X ⊆ (touches (F u i false) X).erase i := by
    intro j g
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp g).2 (e.symm ▸ a),(mem_sdiff.mp g).1⟩
  exact (card_le_card sub).trans (by rw [card_erase_of_mem (own _ _ ok i a)];omega)

theorem maintains (F : Table d U) (q : U → Tree d) (enc : Bits d → U)
    (step : ∀ X i b, result (F (enc X) i b) X=enc (write X i b))
    (test : ∀ X, read (q (enc X)) X=true ↔ X.Nonempty) (X₀ : Bits d) :
    solves F q (enc X₀,X₀) := by
  intro u X reached
  have same : u=enc X := by
    induction reached with
    | initial => rfl
    | step _ i b ih => rw [ih,step]
  rw [same]
  exact test _

#print axioms touch_count
#print axioms replay_choice
#print axioms raw_bound
#print axioms own_bound
#print axioms maintains
end
end Revise.Replay
