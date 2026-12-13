import Stream
namespace Select
open Finset
variable {I U : Type} [DecidableEq I]

abbrev Port := Fin 6
abbrev Center := Fin 16
abbrev Five := Bool × Center

def owner (c : Center) : Port :=
  ([5,4,0,2,1,0,2,0,1,1,4,5,2,3,3,3] : List Port).getD c.val 0

def alternate (c : Center) : Center :=
  ([2,0,3,1,5,1,4,15,0,1,14,3,13,9,14,11] : List Center).getD c.val 0

def hop (c : Center) (j : Port) := if j=owner c then alternate c else c

def usable (S : Finset Port) (c : Center) : Prop :=
  owner c∈S ∧ (S.erase (owner c)=∅ ∨ owner (alternate c)∈S.erase (owner c))

instance (S : Finset Port) (c : Center) : Decidable (usable S c) := by
  unfold usable;infer_instance

def selectCenter (S : Finset Port) : Center :=
  ((List.finRange 16).find? (fun c => decide (usable S c))).getD 0

def localMachine : Machine Port Five where
  start x := (x.1,selectCenter x.2)
  step q j := (q.1,hop q.2 j)
  read q := (q.1,owner q.2)

def delta (b c : Bool) : ℕ := if b=c then 0 else 1
def low (a b : Center) (i : ℕ) := delta (a.val.testBit i) (b.val.testBit i)
def dist5 (x y : Five) :=
  delta x.1 y.1 + low x.2 y.2 0 + low x.2 y.2 1 + low x.2 y.2 2 + low x.2 y.2 3

theorem five_cost : paid localMachine dist5 1 := by
  unfold paid
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6000 in
theorem have_center : ∀ S : Finset Port, S.Nonempty → usable S (selectCenter S) := by
  decide +kernel

theorem act_once {S : Finset Port} {c : Center} (h : usable S c) (j : Port)
    (ok : (S.erase j).Nonempty) : owner (hop c j)∈S.erase j := by
  by_cases e : j=owner c
  · subst j
    simp only [hop,ite_true]
    exact h.2.resolve_left (nonempty_iff_ne_empty.mp ok)
  · rw [hop,ite_eq_right e]
    exact mem_erase.mpr ⟨Ne.symm e,h.1⟩

theorem five_once : bounded localMachine 1 := by
  rw [local_test]
  exact ⟨fun x g => ⟨rfl,(have_center x.2 g).1⟩,
    fun x j ok => ⟨rfl,act_once (have_center x.2 (earlier_one ok)) j ok⟩⟩

def witness : World Port := (false,{0,1,2})

theorem concrete_failure :
    (run localMachine witness []).2=2 ∧
    (run localMachine witness [0]).2=3 ∧
    (run localMachine witness [0,2]).2=1 ∧
    (after witness [0,2]).2={1} ∧
    (localMachine.read (run localMachine witness [0,2])).2=4 := by decide +kernel

#print axioms five_cost
#print axioms have_center
#print axioms act_once
#print axioms five_once
#print axioms concrete_failure
end Select
