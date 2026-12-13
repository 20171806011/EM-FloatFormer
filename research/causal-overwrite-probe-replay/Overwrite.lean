import Verifier
namespace Revise
open Finset
noncomputable section
variable {d r : ℕ} {U : Type}

/-- (index, old value, new value); the true old value is supplied by the semantics. -/
abbrev Driver (d : ℕ) (U : Type) := U → Fin d → Bool → Bool → U
abbrev Blind (d : ℕ) (U : Type) := U → Fin d → Bool → U
abbrev State (d : ℕ) (U : Type) := U × Bits d
abbrev Edits (d : ℕ) := List (Fin d × Bool)

def forget (f : Blind d U) : Driver d U := fun u i _ b => f u i b
def write (X : Bits d) (i : Fin d) (b : Bool) := if b then insert i X else X.erase i
def put (F : Driver d U) (p : State d U) (i : Fin d) (b : Bool) : State d U :=
  (F p.1 i (decide (i∈p.2)) b,write p.2 i b)
def run (F : Driver d U) (p : State d U) : Edits d → State d U
  | [] => p
  | (i,b)::w => run F (put F p i b) w

def within (S : Bits d) (w : Edits d) := ∀ a∈w, a.1∈S
def via (F : Driver d U) (S : Bits d) (p q : State d U) :=
  ∃ w, within S w ∧ run F p w=q
def seen (F : Driver d U) (p q : State d U) := via F univ p q

/-- Any finite history, including the empty one, may be the last. -/
def correct (F : Driver d U) (q : U → Tree d) (p : State d U) :=
  ∀ t, seen F p t → (read (q t.1) t.2=true ↔ t.2.Nonempty)
def budget (q : U → Tree d) (r : ℕ) := ∀ u, depth (q u)≤r

variable {F : Driver d U} {S B : Bits d} {p x y z : State d U} {q : U → Tree d}

theorem joined (F : Driver d U) (p : State d U) (a b : Edits d) :
    run F p (a++b)=run F (run F p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons e t ih => rcases e with ⟨i,v⟩; exact ih (put F p i v)

theorem empty_path (F : Driver d U) (S : Bits d) (p : State d U) : via F S p p :=
  ⟨[],by simp [within],rfl⟩

theorem via_one (F : Driver d U) (p : State d U) (i : Fin d) (b : Bool) (u : i∈S) :
    via F S p (put F p i b) :=
  ⟨[(i,b)],by simp [within,u],rfl⟩

theorem chain (u : via F S x y) (v : via F S y z) : via F S x z := by
  obtain ⟨a,ha,ea⟩ := u
  obtain ⟨b,hb,eb⟩ := v
  refine ⟨a++b,?_,by rw [joined,ea,eb]⟩
  intro c h
  exact (List.mem_append.mp h).elim (ha c) (hb c)

theorem widen (u : via F S x y) (le : S⊆B) : via F B x y := by
  obtain ⟨a,ha,q⟩ := u
  exact ⟨a,fun c h => le (ha c h),q⟩

theorem after (u : seen F p x) (v : via F S x y) : seen F p y :=
  chain u (widen v (subset_univ _))

theorem separated (ok : correct F q p) {v : U} (zero : seen F p (v,∅))
    (other : seen F p (v,B)) (yes : B.Nonempty) (avoid : ∀ i∈B, i∉zeroPath (q v)) : False := by
  have a : read (q v) B=true := (ok _ other).mpr yes
  rw [path_same _ _ avoid] at a
  exact not_nonempty_empty ((ok _ zero).mp a)

def paint (S : Bits d) (b : Bool) : Edits d := S.toList.map fun i => (i,b)
theorem in_paint (S : Bits d) (b : Bool) : within S (paint S b) := by
  intro a h
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp h
  exact mem_toList.mp u

theorem written (F : Driver d U) (x : State d U) (l : List (Fin d)) (b : Bool) :
    (run F x (l.map fun i => (i,b))).2 =
      if b then x.2 ∪ l.toFinset else x.2 \ l.toFinset := by
  induction l generalizing x with
  | nil => simp [run]
  | cons i t ih =>
    rw [List.map_cons,run,ih]
    ext k
    cases b <;> simp [put,write] ; grind

theorem painted (F : Driver d U) (x : State d U) (S : Bits d) (b : Bool) :
    (run F x (paint S b)).2=if b then x.2∪S else x.2\S := by
  rw [paint,written,toList_toFinset]

theorem to_empty (F : Driver d U) (p : State d U) : ∃ u, seen F p (u,∅) := by
  refine ⟨(run F p (paint univ false)).1,paint univ false,in_paint _ _,?_⟩
  refine Prod.ext rfl ?_
  simp [painted]

theorem from_empty (F : Driver d U) (s : U) (B : Bits d) :
    ∃ u, via F B (s,∅) (u,B) := by
  refine ⟨(run F (s,∅) (paint B true)).1,paint B true,in_paint _ _,?_⟩
  refine Prod.ext rfl ?_
  simp [painted]

#print axioms joined
#print axioms empty_path
#print axioms via_one
#print axioms chain
#print axioms widen
#print axioms after
#print axioms separated
#print axioms in_paint
#print axioms written
#print axioms painted
#print axioms to_empty
#print axioms from_empty
end
end Revise
