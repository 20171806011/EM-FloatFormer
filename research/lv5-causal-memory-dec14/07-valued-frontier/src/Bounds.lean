import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Cost rounding is additive, and exact two-budget tables can be
exponential even with only unary factors. -/
noncomputable section
namespace ValuedBounds

open scoped BigOperators

theorem rounding_sum {I : Type} (S : Finset I) (c r : I → ℝ) (h : ℝ)
    (hf : ∀ i ∈ S, c i ≤ r i ∧ r i ≤ c i+h) :
    (∑ i ∈ S,c i) ≤ (∑ i ∈ S,r i) ∧
      (∑ i ∈ S,r i) ≤ (∑ i ∈ S,c i) + S.card*h := by
  refine ⟨Finset.sum_le_sum (fun i hi => (hf i hi).1),?_⟩
  calc
    (∑ i ∈ S,r i) ≤ ∑ i ∈ S,(c i+h) :=
      Finset.sum_le_sum (fun i hi => (hf i hi).2)
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem perfect_report_of_gap {c low high T δ e : ℝ}
    (hl : low ≤ c) (hr : c ≤ high)
    (h₀ : c-low ≤ e) (h₁ : high-c ≤ e) (he : e<δ) :
    (high ≤ T → c ≤ T) ∧ (T < low → T < c) ∧
      (c ≤ T-δ → high < T) ∧ (T+δ ≤ c → T < low) := by
  exact ⟨fun h => hr.trans h,fun h => h.trans_le hl,
    by intro h; linarith only [h,h₁,he],
    by intro h; linarith only [h,h₀,he]⟩

def leftLoad : List (ℕ × Bool) → ℕ
  | [] => 0
  | (w,b)::s => (if b then w else 0)+leftLoad s

def rightLoad : List (ℕ × Bool) → ℕ
  | [] => 0
  | (w,b)::s => (if b then 0 else w)+rightLoad s

def mass : List (ℕ × Bool) → ℕ
  | [] => 0
  | (w,_)::s => w+mass s

theorem loads_total (s : List (ℕ × Bool)) :
    leftLoad s+rightLoad s=mass s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    obtain ⟨w,b⟩ := p
    cases b <;> simp [leftLoad,rightLoad,mass] <;> omega

theorem balanced_budget (s : List (ℕ × Bool)) (k : ℕ) (h : mass s=2*k) :
    leftLoad s≤k ∧ rightLoad s≤k ↔ leftLoad s=k := by
  have hf := loads_total s
  omega

def binValue : List Bool → ℕ
  | [] => 0
  | b::s => (if b then 1 else 0)+2*binValue s

theorem binary_range (s : List Bool) : binValue s<2^s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    cases b <;> simp only [List.length_cons,pow_succ,binValue,ite_true,ite_false,
      Bool.false_eq_true,zero_add] <;> omega

theorem binary_unique (s t : List Bool) (h : s.length=t.length) (e : binValue s=binValue t) :
    s=t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      have hh : s.length=t.length := by simpa only [List.length_cons,Nat.add_right_cancel_iff] using h
      have hab : a=b := by
        cases a <;> cases b <;> simp [binValue] at e ⊢ <;> omega
      subst b
      have hf : binValue s=binValue t := by
        cases a <;> simp [binValue] at e <;> omega
      exact congrArg (List.cons a) (ih t hh hf)

theorem no_dominance {M a b : ℕ} (ha : a≤M) (hb : b≤M)
    (h₁ : a≤b) (h₂ : M-a≤M-b) : a=b := by omega

theorem binary_frontier {s t : List Bool} (h : s.length=t.length)
    (h₁ : binValue s≤binValue t)
    (h₂ : (2^s.length-1)-binValue s ≤ (2^s.length-1)-binValue t) :
    s=t := by
  have hs : binValue s≤2^s.length-1 := by
    have h := binary_range s
    omega
  have ht : binValue t≤2^s.length-1 := by
    rw [h]
    have hh := binary_range t
    omega
  exact binary_unique s t h (no_dominance hs ht h₁ h₂)

end ValuedBounds
