import Mathlib.Data.List.Dedup
import Costs

/-! Distinct label counts are path increments in a normalized table.
Proof of the exact tolerance expansion for continuous ordered bands. -/
noncomputable section
namespace ModeMetrics

variable {S : Type} [PartialOrder S] [DecidableEq S]

def runsAfter (a : S) : List S → ℕ
  | [] => 1
  | b::rest => (if a=b then 0 else 1)+runsAfter b rest

def runs : List S → ℕ
  | [] => 0
  | a::rest => runsAfter a rest

theorem runs_exact (w : List S) (pw : w.Pairwise (· ≤ ·)) :
    runs w = w.dedup.length := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => simp [runs,runsAfter]
    | cons b bs =>
      have ht := (List.pairwise_cons.mp pw).2
      have hh : a≤b := (List.pairwise_cons.mp pw).1 b (by simp)
      by_cases he : a=b
      · have ha : a ∈ b :: bs := by simp [he]
        rw [List.dedup_cons_of_mem ha,←ih ht]
        simp [runs,runsAfter,he]
      have notMem : a ∉ b::bs := by
        intro hm
        rw [List.mem_cons] at hm
        rcases hm with e|hm
        · exact he e
        have hb := (List.pairwise_cons.mp ht).1 a hm
        exact he (le_antisymm hh hb)
      rw [List.dedup_cons_of_notMem notMem,List.length_cons,←ih ht]
      simp [runs,runsAfter,he,Nat.add_comm]

def distance (l u b : ℝ) := max 0 (max (l-b) (b-u))

theorem distance_expand {l u b η : ℝ} (hη : 0 ≤ η) :
    distance l u b ≤ η ↔ l-η ≤ b ∧ b ≤ u+η := by
  simp only [distance,max_le_iff,hη,true_and]
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem finite_margin_band {l u b κ ε : ℝ} (hκ : 0 < κ) (hε : 0 ≤ ε) (hs : ε < 3/64) :
    min (1/8) (κ*distance l u b)/2 ≤ ε ↔
      l-2*ε/κ ≤ b ∧ b ≤ u+2*ε/κ := by
  have hη : 0 ≤ 2*ε/κ := by positivity
  rw [←distance_expand hη,le_div_iff₀ hκ]
  constructor
  · intro h
    by_cases hb : κ*distance l u b ≤ 1/8
    · rw [min_eq_right hb] at h
      linarith only [h]
    rw [min_eq_left (le_of_lt (not_le.mp hb))] at h
    exfalso
    linarith only [h,hs]
  intro h
  have hu : min (1/8) (κ*distance l u b) ≤ κ*distance l u b := min_le_right _ _
  linarith only [h,hu]

end ModeMetrics
