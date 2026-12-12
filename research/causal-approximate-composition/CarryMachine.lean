import CarrySingle
import CarryBoard

open Finset
open scoped Classical
noncomputable section
namespace Carry

/-- Each task fixes the entire routing tree, the hidden laws and their
calibrating grids. The controller only chooses settings. Node identities
contain the public history of output labels. -/
inductive Machine (X J : Type) [Fintype X] [Fintype J] where
  | finish (loss : ℝ)
  | ask (box : Pair J) (G : Grid box.left X) (next : J → Machine X J)

variable {X J : Type} [Fintype X] [Fintype J]

def template : Machine X J → Play J
  | .finish s => .stop s
  | .ask A _ k => .see A fun j => template (k j)

def Policy : Machine X J → Type
  | .finish _ => Unit
  | .ask _ _ k => Setting X J × (∀ j, Policy (k j))

def allowed : (T : Machine X J) → Policy T → Prop
  | .finish _, _ => True
  | .ask A G k, π => Legal A G π.1 ∧ ∀ j, allowed (k j) (π.2 j)

def forgets : (T : Machine X J) → Policy T → Prop
  | .finish _, _ => True
  | .ask _ _ k, π => Blind π.1 ∧ ∀ j, forgets (k j) (π.2 j)

def use : (T : Machine X J) → Policy T → Play J
  | .finish s, _ => .stop s
  | .ask A G k, π => .see (output A G π.1) (fun j => use (k j) (π.2 j))

def pay (T : Machine X J) (π : Policy T) : ℝ := rightLoss (use T π)

def copy : (T : Machine X J) → Policy T
  | .finish _ => ()
  | .ask _ _ k => (pureLaw,fun j => copy (k j))

def refill : (T : Machine X J) → Policy T
  | .finish _ => ()
  | .ask _ G k => (fun _ => blank G,fun j => refill (k j))

def compile : (T : Machine X J) → Policy T → Policy T
  | .finish _, _ => ()
  | .ask _ G k, π => (fun _ => mix (blank G) π.1,fun j => compile (k j) (π.2 j))

def sound : Machine X J → Prop
  | .finish _ => True
  | .ask A _ k => Shared A ∧ ∀ j, sound (k j)

def tiled (X : Type) [Fintype X] : Plan J → Prop
  | .stop => True
  | .take B t => Nonempty (Grid B.left X) ∧ tiled X t
  | .fork l r => tiled X l ∧ tiled X r

theorem copy_works (T : Machine X J) :
    allowed T (copy T) ∧ use T (copy T) = template T := by
  induction T with
  | finish s => exact ⟨trivial,rfl⟩
  | ask A G k ih =>
    refine ⟨⟨fits_identity G,fun j => (ih j).1⟩,?_⟩
    simp only [use,copy,template,faithful]
    exact congrArg _ (funext fun j => (ih j).2)

theorem refill_works (T : Machine X J) :
    allowed T (refill T) ∧ forgets T (refill T) := by
  induction T with
  | finish s => exact ⟨trivial,trivial⟩
  | ask A G k ih =>
    exact ⟨⟨fits_fresh G,fun j => (ih j).1⟩,⟨⟨blank G,fun _ => rfl⟩,fun j => (ih j).2⟩⟩

theorem compile_works {T : Machine X J} (s : sound T) (π : Policy T) (h : allowed T π) :
    allowed T (compile T π) ∧ forgets T (compile T π) := by
  induction T with
  | finish _ => exact ⟨trivial,trivial⟩
  | ask A G k ih =>
    obtain ⟨a,b⟩ := single_lowers s.1 h.1
    have v (j) := ih j (s.2 j) (π.2 j) (h.2 j)
    exact ⟨⟨a,fun j => (v j).1⟩,⟨b,fun j => (v j).2⟩⟩

theorem compiled_left {T : Machine X J} (s : sound T) (π : Policy T) (h : allowed T π) :
    leftLoss (use T π) = leftLoss (template T) := by
  induction T with
  | finish _ => rfl
  | ask A G k ih =>
    simp only [use,template,leftLoss,fixed_repair s.1 h.1]
    exact congrArg (value _) (funext fun j => ih j (s.2 j) (π.2 j) (h.2 j))

theorem forced_pay {T : Machine X J} (s : sound T) (π : Policy T)
    (h : allowed T π) (e : forgets T π) :
    pay T π = leftLoss (template T) := by
  induction T with
  | finish _ => rfl
  | ask A G k ih =>
    simp only [pay,use,template,rightLoss,leftLoss,erased_law s.1 h.1 e.1]
    exact congrArg (value _) (funext fun j => ih j (s.2 j) (π.2 j) (h.2 j) (e.2 j))

end Carry

#print axioms Carry.copy_works
#print axioms Carry.refill_works
#print axioms Carry.compile_works
#print axioms Carry.compiled_left
#print axioms Carry.forced_pay
