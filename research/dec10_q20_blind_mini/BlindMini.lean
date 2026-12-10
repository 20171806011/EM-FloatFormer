import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
Q20 tiny blind test. A fork pair has identical pre-read input, opposite
label worlds, identical control receipt, and a unique resolving matched
bit. Nothing in this logical model certifies a physical new acquisition.
-/

noncomputable section
open scoped BigOperators
namespace Q20

inductive Read where
  | none
  | matched
  | control
  deriving DecidableEq

def receipt (r : Read) (nuisance y : Bool) : Option Bool :=
  match r with
  | .none => none
  | .matched => some y
  | .control => some nuisance

def hit (a : Option Bool) (y : Bool) : Nat :=
  if a=some y then 1 else 0

def cost (p : Read) : Nat :=
  if p=.none then 0 else 1

def matched_paid (p : Read) : Nat :=
  if p=.matched then 1 else 0

theorem matching_cost (p : Read) : matched_paid p ≤ cost p := by
  cases p <;> decide

theorem opposite_answers_one (a : Option Bool) : hit a false+hit a true≤1 := by
  cases a with
  | none => decide
  | some z => cases z <;> decide

theorem split_equal_nonmatch (p : Read) (n : Bool) (h : p≠.matched) :
    receipt p n false=receipt p n true := by
  cases p with
  | none => rfl
  | control => rfl
  | matched => exact False.elim (h rfl)

def pairedHits (p : Read) (n : Bool) (decode : Option Bool→Option Bool) : Nat :=
  hit (decode (receipt p n false)) false + hit (decode (receipt p n true)) true

theorem split_hit_upper (p : Read) (n : Bool) (decode : Option Bool→Option Bool) :
    pairedHits p n decode ≤ 1+matched_paid p := by
  by_cases h : p=.matched
  · have H (q : Option Bool) (z : Bool) : hit q z ≤ 1 := by
      unfold hit
      split <;> omega
    unfold pairedHits
    rw [h]
    change _ ≤ 2
    have aa := H (decode (receipt Read.matched n false)) false
    have bb := H (decode (receipt Read.matched n true)) true
    omega
  · have hh := split_equal_nonmatch p n h
    unfold pairedHits
    rw [hh]
    simpa [matched_paid,h] using opposite_answers_one (decode (receipt p n true))

def forkCertified (p : Read) (n : Bool) (dec : Option Bool→Option Bool) : Nat :=
  matched_paid p * pairedHits p n dec

theorem split_grounded_upper (p : Read) (n : Bool) (decode : Option Bool→Option Bool) :
    forkCertified p n decode ≤ 2*matched_paid p := by
  by_cases h : p=.matched
  · have hh := split_hit_upper p n decode
    rw [h] at hh ⊢
    simpa [forkCertified,matched_paid] using hh
  · simp [forkCertified,matched_paid,h]

theorem split_paid_attains (n : Bool) :
    pairedHits .matched n id=2 ∧ forkCertified .matched n id=2 := by
  cases n <;> decide

theorem split_unpaid_guess_attains (n : Bool) :
    pairedHits .none n (fun _ => some true)=1 ∧
    forkCertified .none n (fun _ => some true)=0 := by
  cases n <;> decide

def brier (p : ℝ) (y : Bool) : ℝ :=
  (p - if y then 1 else 0)^2

theorem fork_brier_identity (p : ℝ) :
    (brier p false+brier p true)/2=(p-1/2)^2+1/4 := by
  unfold brier
  norm_num
  ring

theorem fork_brier_min (p : ℝ) : 1/4≤(brier p false+brier p true)/2 := by
  rw [fork_brier_identity]
  linarith only [sq_nonneg (p-1/2)]

theorem mixed_brier_min (forecast_link forecast_fork : ℝ) (y : Bool) :
    1/8≤(brier forecast_link y+(brier forecast_fork false+brier forecast_fork true)/2)/2 := by
  have h := fork_brier_min forecast_fork
  have hp : 0≤brier forecast_link y := sq_nonneg _
  linarith

theorem mixed_brier_attains (y : Bool) :
    (brier (if y then 1 else 0) y+(brier (1/2) false+brier (1/2) true)/2)/2=1/8 := by
  cases y <;> norm_num [brier]

theorem sum_fork_upper {ι : Type*} (cases : Finset ι)
    (p : ι→Read) (n : ι→Bool) (dec : ι→Option Bool→Option Bool) :
    (∑ i ∈ cases, pairedHits (p i) (n i) (dec i)) ≤
      cases.card+(∑ i ∈ cases, matched_paid (p i)) := by
  calc
    _ ≤ (∑ i ∈ cases, (1+matched_paid (p i))) :=
      Finset.sum_le_sum (fun i _ => split_hit_upper _ _ _)
    _ = _ := by simp [Finset.sum_add_distrib]

theorem sum_fork_grounded_upper {ι : Type*} (cases : Finset ι)
    (p : ι→Read) (n : ι→Bool) (dec : ι→Option Bool→Option Bool) :
    (∑ i ∈ cases, forkCertified (p i) (n i) (dec i)) ≤
      2*(∑ i ∈ cases, matched_paid (p i)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => split_grounded_upper _ _ _)

theorem pooled_cost_accuracy (L C reads resolved : ℝ)
    (hL : 0<L) (hR : resolved≤reads) (hC : C≤3*L+resolved) :
    C/(4*L) ≤ 3/4 + (reads/(2*L))/2 := by
  have h : 0<4*L := by linarith
  calc
    _ ≤ (3*L+reads)/(4*L) := (div_le_div_iff_of_pos_right h).2 (by linarith)
    _ = _ := by field_simp [ne_of_gt hL]; ring

theorem pooled_cost_grounding (L C reads resolved : ℝ)
    (hL : 0<L) (hR : resolved≤reads) (hC : C≤2*L+2*resolved) :
    C/(4*L) ≤ 1/2 + reads/(2*L) := by
  have h : 0<4*L := by linarith
  calc
    _ ≤ (2*L+2*reads)/(4*L) := (div_le_div_iff_of_pos_right h).2 (by linarith)
    _ = _ := by field_simp [ne_of_gt hL]; ring

theorem matching_selective_expected_frontier (c : ℝ) :
    (1+(2*c*1+(1-2*c)*(1/2)))/2=3/4+c/2 ∧
    (1+2*c)/2=1/2+c := by
  constructor <;> ring

#print axioms matching_cost
#print axioms opposite_answers_one
#print axioms split_equal_nonmatch
#print axioms split_hit_upper
#print axioms split_grounded_upper
#print axioms split_paid_attains
#print axioms split_unpaid_guess_attains
#print axioms fork_brier_identity
#print axioms fork_brier_min
#print axioms mixed_brier_min
#print axioms mixed_brier_attains
#print axioms sum_fork_upper
#print axioms sum_fork_grounded_upper
#print axioms pooled_cost_accuracy
#print axioms pooled_cost_grounding
#print axioms matching_selective_expected_frontier
end Q20
