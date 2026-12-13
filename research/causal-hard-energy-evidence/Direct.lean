import Lab

namespace Hard

abbrev V := ℕ × ℕ

/-- false = short; true = long. Columns sum to 96.
    Order H0,H1,W0,W1. -/
def raw : Bool → List V
  | false => [(60,4),(4,60),(20,12),(12,20)]
  | true => [(60,4),(4,60),(29,3),(3,29)]

def tick (u : Bool) := if u then 3 else 2
def debit (u : Bool) := if u then 4 else 3

def terminal (n : ℕ) (v : V) :=
  min (min (3*v.1) (3*v.2)) (v.1+v.2) * 96^n

def runRead (u : Bool) (v : V) (f : V → ℕ) :=
  ((raw u).map fun w => f (v.1*w.1,v.2*w.2)).sum

/-- One fixed word, but stop rights at *every* history. An unaffordable
    signalled read is dropped, along with the rest of the suffix. -/
def book : List Bool → ℕ → ℕ → V → ℕ
  | [],_,_,v => terminal 0 v
  | u::us,t,e,v =>
    if tick u ≤ t ∧ debit u ≤ e then
      min (terminal (us.length+1) v)
        (runRead u v (book us (t-tick u) (e-debit u)))
    else terminal (us.length+1) v

def menu : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (menu n).flatMap fun us => [false::us,true::us]

def advance (n t e : ℕ) (v : V) :=
  (menu n).foldl (fun z w => min z (book w t e v)) (terminal n v)

/-- Feedback minimization takes place before this stage's read, not inside it. -/
def feedback : ℕ → ℕ → ℕ → V → ℕ
  | 0,_,_,v => terminal 0 v
  | n+1,t,e,v =>
    min (terminal (n+1) v)
      (min (if 2 ≤ t ∧ 3 ≤ e then runRead false v (feedback n (t-2) (e-3)) else terminal (n+1) v)
           (if 3 ≤ t ∧ 4 ≤ e then runRead true v (feedback n (t-3) (e-4)) else terminal (n+1) v))

def base : ℕ := 6 * 96^3
def A (e : ℕ) := advance 3 7 e (1,1)
def F (e : ℕ) := feedback 3 7 e (1,1)

/-- Short first, two shorts after H and one long after W. -/
def actual :=
  runRead false (1,1) (fun v =>
    if v.1+v.2 = 64 then runRead false v (fun u => runRead false u (terminal 0))
    else runRead true v (terminal 1))

set_option maxHeartbeats 2400000

theorem experiment :
    ∀ u : Bool, ((raw u).map Prod.fst).sum = 96 ∧ ((raw u).map Prod.snd).sum = 96 ∧
      (raw u).all (fun z => 0 < z.1 && 0 < z.2 && z.1 != z.2) = true := by decide +kernel

theorem root_calculation :
    13824*A 9 = 649*base ∧ 6912*F 9 = 311*base ∧ F 9 + base/512 = A 9 ∧
    A 9 = book [false,false,false] 7 9 (1,1) ∧ F 9 = actual ∧
    A 10 = book [false,false,true] 7 10 (1,1) ∧ 5184*A 10 = 175*base := by decide +kernel

theorem energy_floor :
    ∀ e : Fin 11,
    (6912 * F e.val ≤ 311 * base ↔ 9 ≤ e.val) ∧
    (6912 * A e.val ≤ 311 * base ↔ 10 ≤ e.val) := by decide +kernel

theorem budget_interval :
    ∀ e : Fin 13, ∀ t : Fin 10,
    (feedback 3 t.val e.val (1,1) < advance 3 t.val e.val (1,1) ↔
      6 ≤ t.val ∧ 9 ≤ e.val ∧ (t.val < 7 ∨ e.val < 10)) := by decide +kernel

end Hard
#print axioms Hard.experiment
#print axioms Hard.root_calculation
#print axioms Hard.energy_floor
#print axioms Hard.budget_interval
