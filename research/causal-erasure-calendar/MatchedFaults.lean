import FullScan
import Mathlib.Data.Fintype.Option
namespace Reveal.Acquire.Outage
open Finset
open scoped Classical

abbrev ID := Fin 4
abbrev Fault := Option ID

/-- false: 0,1,2,2,3,3; true: 2,2,0,1,3,3. -/
def epoch (shared : Bool) (j : ℕ) : ID :=
  if j<2 then (if shared then 2 else if j=0 then 0 else 1)
  else if j<4 then (if shared then (if j=2 then 0 else 1) else 2)
  else 3

def tag (shared : Bool) (d : ID) : Bool :=
  if shared then decide (d≠2) else decide (2≤d.val)

def pair (shared : Bool) : Sensorium ID 1 :=
  ⟨6,fun j d => d=epoch shared j,fun d => univ.filter fun i => i 0=tag shared d⟩

def scan (shared : Bool) : Tape ID := fun j => some (epoch shared j)
def fullScan (shared : Bool) : Control ID 1 1 :=
  strategy (pair shared) 1 (fun _ => scan shared) true

def outage (z : Fault) : Loss ID 1 := ⟨z.toFinset,by cases z <;> simp⟩

theorem support_exact : Function.Bijective outage := by
  constructor
  · intro x y eq
    have e := congrArg Subtype.val eq
    cases x <;> cases y <;> simp [outage] at e ⊢
    exact e
  intro F
  have a := F.property
  by_cases h : F.val.card=0
  · exact ⟨none,Subtype.ext (card_eq_zero.mp h).symm⟩
  obtain ⟨d,e⟩ := card_eq_one.mp (show F.val.card=1 by omega)
  exact ⟨some d,Subtype.ext e.symm⟩

theorem domain_label (shared : Bool) (d : ID) (i : Addr 1) :
    i∈(pair shared).mask d ↔ i 0=tag shared d := by
  simp [pair]

theorem scan_valid (shared : Bool) : admissible (pair shared) (scan shared) := by
  intro j _ d e
  exact (Option.some.inj e).symm

theorem scan_count (shared : Bool) : count (pair shared) (scan shared)=6 := by
  simp [count,scan,pair,charge]

theorem scan_bill (shared : Bool) (x : Scene ID 1 1) :
    bill (fullScan shared) x 0 (H (pair shared))=9 := by
  rw [fullScan,strategy_bill,scan_count]
  rfl

theorem same_mask : ∀ (shared : Bool) (j : Fin 6),
    tag shared (epoch shared j.val)=decide (2≤j.val) := by decide

theorem same_gate_output (shared : Bool) (j : Fin 6) (x : World 1) (z : Fault) :
    (receive (pair shared) (fullScan shared)).signal (x,outage z) (1+j.val)=
    if z=some (epoch shared j.val) then none
    else some (decide (x.1 0=decide (2≤j.val)) && x.2.1) := by
  change receipt (pair shared) _ (x,outage z) (fullScan shared (x,outage z) (1+j.val))=_
  have t : 1+j.val<C (pair shared) := by change 1+j.val<1+6;omega
  simp [fullScan,strategy,t,scan,receipt,outage,Option.mem_def,domain_label,same_mask]

def missing (shared : Bool) (z : Fault) :=
  ∑ j∈range 6, if z=some (epoch shared j) then 1 else 0

theorem equal_marginals (shared : Bool) (j : Fin 6) :
    Fintype.card Fault=5 ∧
    (univ.filter fun z : Fault => z=some (epoch shared j.val)).card=1 := by
  constructor
  · decide
  have eq : (univ.filter fun z : Fault => z=some (epoch shared j.val))={some (epoch shared j.val)} := by ext z; simp
  rw [eq,card_singleton]

theorem coupled_totals : ∀ z : Fault, missing false z=missing true z := by decide

theorem paired_event :
    (univ.filter fun z : Fault =>
      z=some (epoch false 0) ∧ z=some (epoch false 1)).card=0 ∧
    (univ.filter fun z : Fault =>
      z=some (epoch true 0) ∧ z=some (epoch true 1)).card=1 := by decide

#print axioms support_exact
#print axioms domain_label
#print axioms scan_valid
#print axioms scan_count
#print axioms scan_bill
#print axioms same_mask
#print axioms same_gate_output
#print axioms equal_marginals
#print axioms coupled_totals
#print axioms paired_event
end Reveal.Acquire.Outage
