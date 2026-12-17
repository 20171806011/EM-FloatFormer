import Std

/-! Boolean semantics of clean XOR code generated from a legal live-set schedule.
Fix any primary input assignment. Its values are constants in each gate's eval
function. The derived ideals are the source DAG evaluated on that input. -/
namespace GateCompiler

universe u
variable {W : Type u} [DecidableEq W]

/-- Gates can use fixed primary inputs. Among the derived wires, applying a
truth table only depends on the declared parents. -/
structure Gate (W : Type u) where
  parent : W → Prop
  eval : (W → Bool) → Bool
  local_eval : ∀ (a b : W → Bool), (∀ j, parent j → a j = b j) → eval a = eval b

def toggle (live : W → Bool) (i : W) (j : W) : Bool :=
  if j = i then !(live j) else live j

def xorStep (g : W → Gate W) (m : W → Bool) (i : W) (j : W) : Bool :=
  if j = i then Bool.xor (m j) ((g i).eval m) else m j

def Represents (ideal live m : W → Bool) : Prop :=
  ∀ i, m i = if live i then ideal i else false

/-- A single legal toggle preserves the representation of every derived wire. -/
theorem xor_preserves (g : W → Gate W) (ideal live m : W → Bool) (i : W)
    (truth : ∀ j, (g j).eval ideal = ideal j) (rep : Represents ideal live m)
    (ready : ∀ j, (g i).parent j → live j = true) :
    Represents ideal (toggle live i) (xorStep g m i) := by
  have eqv : (g i).eval m = ideal i := ((g i).local_eval m ideal
    (fun j hj => by simpa only [ready j hj, Bool.true_eq, ite_true] using rep j)).trans (truth i)
  intro j
  by_cases hit : j = i
  · subst j
    simp only [xorStep, toggle, eqv, rep i]
    cases live i <;> cases ideal i <;> rfl
  · simpa only [xorStep, toggle, ite_eq_right hit] using rep j

inductive Legal (g : W → Gate W) : (W → Bool) → List W → (W → Bool) → Prop where
  | nil (live) : Legal g live [] live
  | cons {live i rest final} (ready : ∀ j, (g i).parent j → live j = true)
      (tail : Legal g (toggle live i) rest final) : Legal g live (i :: rest) final

def run (g : W → Gate W) (m : W → Bool) (program : List W) : W → Bool :=
  program.foldl (xorStep g) m

theorem program_sound (g : W → Gate W) (ideal : W → Bool)
    (truth : ∀ j, (g j).eval ideal = ideal j) {live final : W → Bool} {program : List W}
    (legal : Legal g live program final) (m : W → Bool) (rep : Represents ideal live m) :
    Represents ideal final (run g m program) := by
  induction legal generalizing m with
  | nil => exact rep
  | cons ready _ ih =>
    exact ih _ (xor_preserves g ideal _ m _ truth rep ready)

/-- Starting with zeroed derived wires and ending at a singleton yields the
source output on that wire and zero on every other derived wire. -/
theorem clean_output (g : W → Gate W) (ideal : W → Bool) (out : W)
    (truth : ∀ j, (g j).eval ideal = ideal j) {program : List W}
    (legal : Legal g (fun _ => false) program (fun j => decide (j = out))) :
    ∀ j, run g (fun _ => false) program j = if j = out then ideal out else false := by
  have initial : Represents ideal (fun _ => false) (fun _ => false) := by
    intro i
    rfl
  have rep := program_sound g ideal truth legal _ initial
  intro j
  by_cases hit : j = out
  · subst j
    simpa using rep out
  · simpa [hit] using rep j

#print axioms xor_preserves
#print axioms program_sound
#print axioms clean_output
end GateCompiler
