import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra of a genuine noisy routing cue, masking away any missing pad,
ordinary no-leakage intervention substitution, and the forcing margin. -/
noncomputable section
namespace SequentialNoise

def quality (n : ℕ) : ℝ := (3/4)^n

def jointMatch : List Bool → ℝ
  | [] => 1
  | h::rest => (if h then 3/4 else 1/4)*jointMatch rest

def beaconCount : List Bool → ℕ
  | [] => 0
  | h::rest => (if h then 0 else 1)+beaconCount rest

theorem match_formula (w : List Bool) :
    jointMatch w = quality w.length * (1/3)^(beaconCount w) := by
  induction w with
  | nil => simp [jointMatch,quality,beaconCount]
  | cons b w ih =>
    rw [jointMatch,ih,List.length_cons,beaconCount]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,Nat.one_add,pow_succ',quality] <;> ring

theorem positive_quality (n : ℕ) : 0 < quality n := by
  unfold quality
  positivity

theorem quality_bound (n : ℕ) : quality n ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem match_nonnegative (w : List Bool) : 0 ≤ jointMatch w := by
  rw [match_formula]
  exact mul_nonneg (le_of_lt (positive_quality _)) (by positivity)

theorem match_ceiling (w : List Bool) : jointMatch w ≤ quality w.length := by
  rw [match_formula]
  have h := mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : 0 ≤ (1:ℝ)/3) (by norm_num : (1:ℝ)/3 ≤ 1) (n:=beaconCount w))
    (le_of_lt (positive_quality w.length))
  simpa using h

theorem bad_positive (w : List Bool) (h : false ∈ w) : 0 < beaconCount w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    cases b
    · simp [beaconCount]
    · simp only [List.mem_cons, Bool.false_eq_true,false_or] at h
      simp only [beaconCount,ite_true,zero_add]
      exact ih h

theorem match_bad (w : List Bool) (h : false ∈ w) :
    jointMatch w ≤ quality w.length / 3 := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (bad_positive w h))
  rw [match_formula,hj,pow_succ]
  have hd : (1/3:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he := mul_le_mul_of_nonneg_left hd (le_of_lt (positive_quality w.length))
  linarith only [he]

def goodV (w : List Bool) : ℝ := 3/4-quality w.length/8+jointMatch w/8

theorem beacon_physical (R : ℕ) (right : Bool) :
    5/8 ≤ (3/4-quality R/8+(if right then 1/8 else 0) : ℝ) ∧
      (3/4-quality R/8+(if right then 1/8 else 0) : ℝ) ≤ 7/8 := by
  have lo := positive_quality R
  have hi := quality_bound R
  cases right <;> norm_num <;> constructor <;> linarith only [lo,hi]

theorem observedV_bounds (w : List Bool) : 5/8 ≤ goodV w ∧ goodV w ≤ 3/4 := by
  unfold goodV
  constructor <;> linarith only [quality_bound w.length,match_nonnegative w,match_ceiling w]

theorem missed_beacon (w : List Bool) (h : false ∈ w) :
    3/4-goodV w ≥ quality w.length/12 := by
  unfold goodV
  linarith only [match_bad w h]

def response (u y : Bool) : ℝ := if u=y then 3/4 else 1/4

theorem pad_cancellation (target other : Bool) :
    response target (other ^^ false)+response target (other ^^ true)=1 := by
  cases target <;> cases other <;> norm_num [response]

theorem discarded_pad (target other other' : Bool) (f : ℝ) :
    f*response target (other ^^ false)+f*response target (other ^^ true)=
      f*response target (other' ^^ false)+f*response target (other' ^^ true) := by
  rw [←mul_add,←mul_add,pad_cancellation,pad_cancellation]

def regretU (canonical report : Bool) : ℝ := 3/4-response canonical report

theorem U_penalty (canonical report : Bool) :
    regretU canonical report = if canonical=report then 0 else 1/2 := by
  unfold regretU response
  split <;> norm_num

def localV (w : List Bool) (canonical report : Bool) : ℝ :=
  (3/4:ℝ)-(if canonical=report then goodV w else 1-goodV w)

theorem lateV_best (w : List Bool) (canonical report : Bool) :
    (3/4:ℝ)-goodV w ≤ localV w canonical report := by
  unfold localV
  split
  · rfl
  linarith only [(observedV_bounds w).1]

theorem wrong_V_guess (w : List Bool) (canonical report : Bool) (h : canonical≠report) :
    (1/4:ℝ) ≤ localV w canonical report := by
  rw [localV,ite_eq_right h]
  linarith only [(observedV_bounds w).1]

theorem no_loss_route (R : ℕ) : goodV (List.replicate R true) = 3/4 := by
  have h : jointMatch (List.replicate R true)=quality R := by
    induction R with
    | zero => norm_num [jointMatch,quality]
    | succ k ih => simp [List.replicate_succ,jointMatch,ih,quality,pow_succ']
  simp [goodV,h]

/-- Pathwise substitution under the same causal ordering: if an entire
  open-loop table agrees at every action transcript, so does its restriction
  to any feedback path. This does not use a proper-subset marginal. -/
theorem entire_law_feedback {Raw Acts X : Type} (u v : Acts → X → Raw → ℝ)
    (equal : ∀ a x y, u a x y=v a x y) (action_path : Raw → Acts) :
    ∀ x y, u (action_path y) x y=v (action_path y) x y :=
  fun x y => equal (action_path y) x y

end SequentialNoise
