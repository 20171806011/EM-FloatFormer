import Mathlib.Tactic

namespace ProbeRecovery
/-- Exact rational version of the m=2, h=3/10, g=1/10 controller. -/
def query (state : ℕ × ℕ) : ℕ := if state.1<4 then state.1 else state.1/2

def move (state : ℕ × ℕ) (y : ℚ) : ℕ × ℕ :=
  let (node,chain) := state
  if node<4 then
    if y < -(3/10:ℚ) then (2*node,0)
    else if (3/10:ℚ)<y then (2*node+1,0)
    else if node==1 then (1,0) else (node/2,0)
  else
    let sign : ℚ := if node%2==0 then -1 else 1
    if 1/10 < sign*y then (node,chain+1)
    else if chain==0 then (node/2,0) else (node,chain-1)

def means : List ℚ := [1,-1,0,0,-1,-1,-1,-1]
def walk (ys : List ℚ) : ℕ × ℕ := ys.foldl move (1,0)

def queries : List ℚ → (ℕ × ℕ) → List ℕ
  | [], _ => []
  | y::ys, s => query s :: queries ys (move s y)

/-- The first leaf reached is the wrong leaf indexed 2, not the true leaf indexed 0. -/
theorem wrong_first_leaf : walk [1]= (3,0) ∧ walk [1,-1]=(6,0) := by decide +kernel

/-- Continuing the SAME trajectory ends two virtual edges below the true leaf. -/
theorem recovery : walk means = (4,2) := by decide +kernel

/-- Every validation remains an original internal-node probe, including wrong chains. -/
theorem legal_query_trace : queries means (1,0)=[1,3,3,3,1,2,2,2] ∧
    ∀v∈queries means (1,0), 1≤v ∧ v<4 := by decide +kernel

/-- Three raw samples per displayed batch, including all validations. -/
theorem exact_trace_budget : means.length*3=24 := by decide +kernel

end ProbeRecovery
#print axioms ProbeRecovery.wrong_first_leaf
#print axioms ProbeRecovery.recovery
#print axioms ProbeRecovery.legal_query_trace
#print axioms ProbeRecovery.exact_trace_budget
