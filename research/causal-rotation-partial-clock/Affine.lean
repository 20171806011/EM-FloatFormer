import Std

/-! A structural two-name realization theorem, independent of geometry.
A key is the currently visible pair of phase and input symbol. -/
namespace PhaseCost.Affine

variable {K : Type}

def live (row : Bool → K → Bool) (k : K) : Bool := row false k ^^ row true k

def offset (row : Bool → K → Bool) (s : Bool) : Option K → Bool
  | none => s
  | some k => row false k

def assemble (active : K → Bool) (v : Option K → Bool) (s : Bool) (k : K) :=
  v (some k) ^^ (active k && s)

theorem row_identity (row : Bool → K → Bool) (s : Bool) :
    assemble (live row) (offset row s) = row := by
  funext b k
  cases b <;> simp [assemble,offset,live]

/-- A reset discards the old linear form. A permutation adds a key.
The list stores the keys with repetitions, implicitly modulo two. -/
def push (active : K → Bool) (h : List (Option K)) (k : K) :=
  if active k then some k :: h else [some k]

def form (active : K → Bool) (w : List K) : List (Option K) :=
  w.foldl (push active) [none]

def eval (v : Option K → Bool) (h : List (Option K)) : Bool :=
  h.foldr (fun k b => v k ^^ b) false

theorem step (active : K → Bool) (v : Option K → Bool) (h : List (Option K)) (k : K) :
    eval v (push active h k) = assemble active v (eval v h) k := by
  cases e : active k <;> simp [push,assemble,e,eval]

theorem eval_form (active : K → Bool) (v : Option K → Bool) (w : List K) :
    eval v (form active w) = w.foldl (assemble active v) (v none) := by
  suffices ∀ h, eval v (w.foldl (push active) h) = w.foldl (assemble active v) (eval v h) by
    simpa [form,eval] using this [none]
  induction w with
  | nil => intro; rfl
  | cons k w ih => intro h; rw [List.foldl_cons, List.foldl_cons, ih,step]

theorem actual (row : Bool → K → Bool) (s : Bool) (w : List K) :
    w.foldl row s = eval (offset row s) (form (live row) w) := by
  rw [eval_form,row_identity]
  rfl

theorem criterion (goal : (List K → Bool) → Prop) :
    (∃ (row : Bool → K → Bool) (s : Bool), goal (fun w => w.foldl row s)) ↔
      ∃ (active : K → Bool) (v : Option K → Bool), goal (fun w => eval v (form active w)) := by
  constructor
  · rintro ⟨row,s,ok⟩
    exact ⟨live row,offset row s,by simpa only [← actual] using ok⟩
  · rintro ⟨active,v,ok⟩
    exact ⟨assemble active v,v none,by simpa only [eval_form] using ok⟩

/-- Any common suffix that must distinguish its inputs uses permutations only. -/
theorem forced_suffix (row : Bool → K → Bool) (w : List K) {s t : Bool}
    (ne : w.foldl row s ≠ w.foldl row t) :
    ∀ k ∈ w, live row k = true := by
  induction w generalizing s t with
  | nil => simp
  | cons k w ih =>
    rw [List.foldl_cons,List.foldl_cons] at ne
    have diff : row s k ≠ row t k := fun h => ne (congrArg (fun b => w.foldl row b) h)
    have used : live row k = true := by
      have h : row false k ≠ row true k := by
        cases s <;> cases t <;> first | exact diff | exact Ne.symm diff | exact False.elim (diff rfl)
      unfold live
      rw [Bool.eq_not_of_ne h]
      simp
    intro l hl
    rcases List.mem_cons.mp hl with eq | rest
    · exact eq ▸ used
    · exact ih ne l rest

#print axioms row_identity
#print axioms step
#print axioms eval_form
#print axioms actual
#print axioms criterion
#print axioms forced_suffix

end PhaseCost.Affine
