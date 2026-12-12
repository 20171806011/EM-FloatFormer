import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
namespace Sealed
open Finset
noncomputable section
variable {I U : Type}

abbrev Point := Bool × Bool
abbrev Slot := {s : Finset Point // s.card=2}
abbrev Archive (I : Type) := I → Slot → Option Bool
abbrev Pattern (I : Type) := I → Point
abbrev Domain (I : Type) := Pattern I → Prop

def row (θ : Bool) (x : Point) (s : Slot) : Option Bool :=
  if x∈s.val then some θ else none

def logbook (θ : Bool) (x : Pattern I) : Archive I := fun i => row θ (x i)

def vertical (b : Bool) : Slot :=
  ⟨{(b,false),(b,true)},card_pair (by simp)⟩

theorem vertical_iff (p : Point) (a : Bool) :
    p∈(vertical a).val ↔ p.1=a := by
  rcases p with ⟨x,y⟩
  cases y <;> simp [vertical]

theorem six : Fintype.card Slot=6 := by decide

theorem tied : ∀ x : Point, (univ.filter (fun s : Slot => x∈s.val)).card=3 := by
  decide

theorem two_together (x y : Point) : ∃ s : Slot, x∈s.val ∧ y∈s.val := by
  by_cases e : x=y
  · subst y;exact ⟨vertical x.1,by simp [vertical_iff]⟩
  · exact ⟨⟨{x,y},card_pair e⟩,by simp⟩

theorem all_pairs (x y : Pattern I) : ∃ book : I → Slot,
    ∀ i, x i∈(book i).val ∧ y i∈(book i).val := by
  choose s h using fun i => two_together (x i) (y i)
  exact ⟨s,h⟩

/-- The verifier sees one sealed address value and the independently obtained new bit.
Neither the compressed label nor the latent point is an input. -/
def verify (a : Archive I) (i : I) (newBit claim : Bool) (s : Slot) :=
  a i s=some (claim ^^ newBit)

theorem authentic (θ : Bool) (x : Pattern I) (i : I) (b y : Bool) (s : Slot) :
    verify (logbook θ x) i b y s ↔ y=(θ ^^ b) ∧ x i∈s.val := by
  by_cases m : x i∈s.val <;> cases θ <;> cases b <;> cases y <;>
    simp [verify,logbook,row,m]

/-- All old observations enter only through the address-indexed logbook.
A voluntary old reread is included as a competitor to one fresh observation. -/
inductive Port (I : Type)
  | skip
  | fresh (j : I)
  | old (j : I) (s : Slot)

def observe (a : Archive I) (B : I → Bool) : Port I → Option Bool
  | .skip => none
  | .fresh j => some (B j)
  | .old j s => a j s

structure Decoder (I U : Type) where
  port : U → I → Port I
  report : U → I → Option Bool → Bool × Slot

abbrev Encoder (I U : Type) := Archive I → U

def output (e : Encoder I U) (D : Decoder I U) (a : Archive I) (B : I → Bool) (i : I) :=
  D.report (e a) i (observe a B (D.port (e a) i))

def answers (P : Domain I) (e : Encoder I U) (D : Decoder I U) :=
  ∀ θ x, P x → ∀ B i, (output e D (logbook θ x) B i).1=(θ ^^ B i)

def audited (P : Domain I) (e : Encoder I U) (D : Decoder I U) :=
  ∀ θ x, P x → ∀ B i, let t := output e D (logbook θ x) B i
    verify (logbook θ x) i (B i) t.1 t.2

variable {P : Domain I} {e : Encoder I U} {D : Decoder I U}

theorem audit_answers (h : audited P e D) : answers P e D := by
  intro θ x p B i
  exact ((authentic ..).mp (h θ x p B i)).1

theorem must_read (h : answers P e D) (θ : Bool) (x : Pattern I) (p : P x) (i : I) :
    D.port (e (logbook θ x)) i=.fresh i := by
  classical
  by_contra wrong
  let B : I → Bool := fun _ => false
  let C : I → Bool := fun j => decide (j=i)
  have same : observe (logbook θ x) B (D.port (e (logbook θ x)) i)=
      observe (logbook θ x) C (D.port (e (logbook θ x)) i) := by
    cases g : D.port (e (logbook θ x)) i with
    | skip => rfl
    | old j s => rfl
    | fresh j =>
      have ne : j≠i := fun a => wrong (g.trans (congrArg Port.fresh a))
      simp [observe,B,C,ne]
  have z := h θ x p B i
  have w := h θ x p C i
  unfold output at z w
  rw [same,w] at z
  cases θ <;> simp [B,C] at z

theorem transcript (h : answers P e D) (θ : Bool) (x : Pattern I) (p : P x)
    (B : I → Bool) (i : I) :
    output e D (logbook θ x) B i=D.report (e (logbook θ x)) i (some (B i)) := by
  rw [output,must_read h θ x p i,observe]

#print axioms vertical_iff
#print axioms six
#print axioms tied
#print axioms two_together
#print axioms all_pairs
#print axioms authentic
#print axioms audit_answers
#print axioms must_read
#print axioms transcript
end
end Sealed
