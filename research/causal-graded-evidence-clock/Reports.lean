import Premium

noncomputable section
namespace Grade
open Finset

/-- Integer likelihoods per 720. Reports H0,H1,M0,M1,W0,W1. -/
def table : Tick → Fin 6 → ℕ × ℕ
  | .s => ![(225,15),(15,225),(200,40),(40,200),(150,90),(90,150)]
  | .l => ![(225,15),(15,225),(200,40),(40,200),(168,72),(72,168)]

def graded : Kernel 6 := fun t i => ((table t i).1/720,(table t i).2/720)
def unit (x : ℕ) : ℝ := (x:ℝ)/3110400
def leaf (a b : ℕ) : ℕ := min (min (3*b) (3*a)) (a+b)
def now (t : Tick) (i : Fin 6) : ℕ := leaf (720*(table t i).1) (720*(table t i).2)
def term (a b : ℕ) (v : ℕ × ℕ) : ℕ := leaf (a*v.1) (b*v.2)
def readCost (u : Tick) (a b : ℕ) : ℕ :=
  term a b (table u 0) + term a b (table u 1) + term a b (table u 2) +
  term a b (table u 3) + term a b (table u 4) + term a b (table u 5)
def raw (t : Tick) (i : Fin 6) : Next → ℕ
  | none => now t i
  | some u => readCost u (table t i).1 (table t i).2

def expected : Tick → Next → Fin 6 → ℕ
  | .s, none => ![32400,32400,86400,86400,172800,172800]
  | .l, none => ![32400,32400,86400,86400,155520,155520]
  | .s, some .s => ![29025,29025,60400,60400,90900,90900]
  | .s, some .l => ![29025,29025,60400,60400,84960,84960]
  | .l, some .s => ![29025,29025,60400,60400,84960,84960]
  | .l, some .l => ![29025,29025,60400,60400,79344,79344]

theorem graded_proper : proper graded := by
  intro t
  cases t <;> norm_num [graded,table,Fin.sum_univ_six,Fin.forall_fin_succ]

theorem graded_weight (t : Tick) (i : Fin 6) : weight (first graded t i) = 1/6 := by
  cases t <;> fin_cases i <;> norm_num [weight,first,graded,table]

theorem unit_loss (a b : ℕ) :
    bayes ((a:ℝ)/1036800,(b:ℝ)/1036800) = unit (leaf a b) := by
  unfold bayes unit leaf
  simp only [Nat.cast_min,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 3110400),
      ← min_div_div_right (by norm_num : (0:ℝ) ≤ 3110400)]
  congr 1
  · congr 1 <;> ring
  ring

theorem integer_table (t : Tick) (i : Fin 6) (u : Next) :
    raw t i u = expected t u i := by
  cases t <;> fin_cases i <;> cases u with
  | none => decide
  | some v => cases v <;> decide

theorem unit_step (t u : Tick) (i j : Fin 6) :
    bayes (step (first graded t i) (graded u j)) =
      unit (term (table t i).1 (table t i).2 (table u j)) := by
  unfold term
  rw [← unit_loss]
  unfold step first graded
  simp only [Nat.cast_mul]
  congr 2 <;> ring

theorem graded_risk (t : Tick) (i : Fin 6) (u : Next) :
    branchRisk graded t i u = unit (expected t u i) := by
  rw [← integer_table]
  cases u with
  | none =>
    rw [branchRisk,raw,now,← unit_loss]
    unfold first graded
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    congr 2 <;> ring
  | some v =>
    rw [branchRisk,raw,Fin.sum_univ_six,readCost]
    simp only [unit_step,unit,Nat.cast_add]
    ring

theorem graded_energy (t : Tick) (i : Fin 6) (u : Tick) :
    branchEnergy graded t i (some u) = 1/6*bill u := by
  rw [branchEnergy,graded_weight]

end Grade
#print axioms Grade.graded_proper
#print axioms Grade.graded_weight
#print axioms Grade.unit_loss
#print axioms Grade.integer_table
#print axioms Grade.unit_step
#print axioms Grade.graded_risk
#print axioms Grade.graded_energy
