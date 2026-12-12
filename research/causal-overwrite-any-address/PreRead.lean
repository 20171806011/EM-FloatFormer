import Exact
namespace Revise
open Finset
noncomputable section
variable {d r W : ℕ} {U : Type}

/-- One addressed bit of X *before* the raw write. Ignoring the answer costs at most one.
The visible arguments to the selector are just summary, edit index, and new value. -/
structure Probe (d : ℕ) (U : Type) where
  addr : U → Fin d → Bool → Fin d
  next : U → Fin d → Bool → Bool → U

def update (F : Probe d U) (u : U) (X : Bits d) (i : Fin d) (b : Bool) :=
  F.next u i b (decide (F.addr u i b ∈ X))

def stepP (F : Probe d U) (p : State d U) (i : Fin d) (b : Bool) : State d U :=
  (update F p.1 p.2 i b,write p.2 i b)

def execP (F : Probe d U) (p : State d U) : Edits d → State d U
  | [] => p
  | (i,b)::t => execP F (stepP F p i b) t

def reaches (F : Probe d U) (p : State d U) (u : U) (X : Bits d) :=
  ∃ w, execP F p w=(u,X)

def soundP (F : Probe d U) (q : U → Tree d) (p : State d U) :=
  ∀ u X, reaches F p u X → (read (q u) X=true ↔ X.Nonempty)

def canProbe (X : Bits d) (r W : ℕ) :=
  ∃ U : Type, ∃ _ : Fintype U, ∃ F : Probe d U, ∃ q : U → Tree d, ∃ u : U,
    Fintype.card U≤W ∧ budget q r ∧ soundP F q (u,X)

variable {F : Probe d U} {q : U → Tree d} {p : State d U} {u v : U} {X Y : Bits d}

theorem exec_join (F : Probe d U) (p : State d U) (w z : Edits d) :
    execP F p (w++z)=execP F (execP F p w) z := by
  induction w generalizing p with
  | nil => rfl
  | cons e t ih => rcases e with ⟨i,b⟩;exact ih (stepP F p i b)

theorem move (h : reaches F p u X) (i : Fin d) (b : Bool) :
    reaches F p (update F u X i b) (write X i b) := by
  obtain ⟨w,z⟩ := h
  exact ⟨w++[(i,b)],by rw [exec_join,z];rfl⟩

theorem erase_same (x : reaches F p u X) (y : reaches F p u Y) (i : Fin d)
    (eq : F.addr u i false ∈ X ↔ F.addr u i false ∈ Y) :
    ∃ z, reaches F p z (X.erase i) ∧ reaches F p z (Y.erase i) := by
  have step : update F u X i false=update F u Y i false := by simp [update,eq]
  exact ⟨_,move x i false,by rw [step];exact move y i false⟩

theorem exec_paint (F : Probe d U) (p : State d U) (l : List (Fin d)) (b : Bool) :
    (execP F p (l.map fun i => (i,b))).2 =
      if b then p.2 ∪ l.toFinset else p.2 \ l.toFinset := by
  induction l generalizing p with
  | nil => simp [execP]
  | cons i t ih =>
    rw [List.map_cons,execP,ih]
    ext k
    cases b <;> simp [stepP,write];grind

theorem any_raw (F : Probe d U) (p : State d U) (X : Bits d) :
    ∃ u, reaches F p u X := by
  let w := paint (univ : Bits d) false ++ paint X true
  refine ⟨(execP F p w).1,w,Prod.ext rfl ?_⟩
  simp [w,exec_join,paint,exec_paint]

theorem zero_hidden (ok : soundP F q p) (zero : reaches F p u ∅)
    (other : reaches F p u X) (yes : X.Nonempty)
    (avoid : ∀ i∈X, i∉zeroPath (q u)) : False := by
  have a := (ok _ _ other).mpr yes
  rw [path_same _ _ avoid] at a
  exact not_nonempty_empty ((ok _ _ zero).mp a)

theorem invariantP (F : Probe d U) (q : U → Tree d) (enc : Bits d → U)
    (step : ∀ X i b, update F (enc X) X i b=enc (write X i b))
    (test : ∀ X, read (q (enc X)) X=true ↔ X.Nonempty) (X : Bits d) :
    soundP F q (enc X,X) := by
  intro u Y h
  obtain ⟨w,e⟩ := h
  induction w generalizing X with
  | nil =>
    simp [execP] at e
    obtain ⟨rfl,rfl⟩ := e
    exact test _
  | cons a w ih =>
    rcases a with ⟨i,b⟩
    have g : stepP F (enc X,X) i b=(enc (write X i b),write X i b) := Prod.ext (step ..) rfl
    rw [execP,g] at e
    exact ih _ e

def addressed (A : Driver d U) : Probe d U :=
  ⟨fun _ i _ => i,fun u i b a => A u i a b⟩

theorem sim_addressed (A : Driver d U) (p : State d U) (w : Edits d) :
    execP (addressed A) p w=run A p w := by
  induction w generalizing p with
  | nil => rfl
  | cons e t ih => rcases e with ⟨i,b⟩;exact ih (put A p i b)

theorem addressed_iff (A : Driver d U) (q : U → Tree d) (p : State d U) :
    soundP (addressed A) q p ↔ correct A q p := by
  constructor
  · rintro g ⟨u,Y⟩ ⟨w,_,e⟩
    exact g _ _ ⟨w,(sim_addressed ..).trans e⟩
  · rintro g u Y ⟨w,e⟩
    exact g (u,Y) ⟨w,fun _ _ => mem_univ _,(sim_addressed ..).symm.trans e⟩

theorem addressed_upper (X : Bits d) (h : d-r+1≤W) : canProbe X r W := by
  obtain ⟨V,l,A,q,u,c,b,g⟩ := (price_visible X).mpr h
  exact ⟨V,l,addressed A,q,u,c,b,(addressed_iff ..).mpr g⟩

#print axioms exec_join
#print axioms move
#print axioms erase_same
#print axioms exec_paint
#print axioms any_raw
#print axioms zero_hidden
#print axioms invariantP
#print axioms sim_addressed
#print axioms addressed_iff
#print axioms addressed_upper
end
end Revise
