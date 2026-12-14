import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional Bayes branch margins and exact enumeration of one
non-separable action-label Pareto boundary. -/
noncomputable section
namespace ModeCosts

def successU : ℝ := 3/4
def successW (right : Bool) : ℝ := if right then 11/16 else 9/16
def successV (relevant right good : Bool) : ℝ :=
  if relevant && right then if good then 3/4 else 5/8 else 1/2

def term (ref success : ℝ) (reportRight : Bool) : ℝ :=
  (ref-(if reportRight then success else 1-success))/8

theorem cell_floor {ref s : ℝ} (hs : 1/2 ≤ s) (b : Bool) :
    (ref-s)/8 ≤ term ref s b := by
  cases b
  · norm_num [term]
    linarith only [hs]
  rfl

theorem reference_values :
    1-successU = 1/4 ∧ 1-successW true = 5/16 ∧
      1-(successV true true true + successV false true true)/2=3/8 := by
  norm_num [successU,successW,successV]

theorem wrong_route_cell (b : Bool) : (1:ℝ)/64 ≤ term (successW true) (successW false) b := by
  cases b <;> norm_num [term,successW]

theorem wrong_route_four (t₀ t₁ t₂ t₃ : Bool) :
    (1:ℝ)/16 ≤ term (successW true) (successW false) t₀ +
      term (successW true) (successW false) t₁ +
      term (successW true) (successW false) t₂ +
      term (successW true) (successW false) t₃ := by
  linarith only [wrong_route_cell t₀,wrong_route_cell t₁,wrong_route_cell t₂,wrong_route_cell t₃]

theorem wrong_mode_cell (b : Bool) : (1:ℝ)/64 ≤ term (successV true true true) (successV true true false) b := by
  cases b <;> norm_num [term,successV]

theorem wrong_mode_four (t₀ t₁ t₂ t₃ : Bool) :
    (1:ℝ)/16 ≤ term (successV true true true) (successV true true false) t₀ +
      term (successV true true true) (successV true true false) t₁ +
      term (successV true true true) (successV true true false) t₂ +
      term (successV true true true) (successV true true false) t₃ := by
  linarith only [wrong_mode_cell t₀,wrong_mode_cell t₁,wrong_mode_cell t₂,wrong_mode_cell t₃]

theorem late_must_preserve :
    term successU successU false = 1/16 ∧
    term (successW true) (successW true) false = 3/64 ∧
    term (successV true true true) (successV true true true) false = 1/16 := by
  norm_num [term,successU,successW,successV]

def value (p : Bool) := if p then 1 else 0

def branch0 : List ℕ := [0,0,1,1,2,2]
def branch1 (b c d e : Bool) : List ℕ := [0,value b,value c,1+value d,1+value e,2]
def old (b c d e : Bool) := (branch0.zip (branch1 b c d e)).eraseDups.length
def mid (b c d e : Bool) := branch0.eraseDups.length + (branch1 b c d e).eraseDups.length

theorem pareto_lower (b c d e : Bool) :
    (3 ≤ old b c d e ∧ 6 ≤ mid b c d e) ∨ (4 ≤ old b c d e ∧ 5 ≤ mid b c d e) := by
  cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem use_three : old false true false true = 3 ∧ mid false true false true = 6 := by decide

theorem use_five : old false false true true = 4 ∧ mid false false true true = 5 := by decide

theorem lower_endpoint_uses_five : old false false false false = 5 ∧ mid false false false false = 6 := by decide

theorem literal_intervals {a b c d : ℕ} (hb : a≤1) (hc : b≤1)
    (hd : 1≤c ∧ c≤2) (he : 1≤d ∧ d≤2) :
    ∃ p q r s : Bool, [0,a,b,c,d,2] = branch1 p q r s := by
  have h₁ : ∃ z : Bool, a=value z := by
    by_cases h : a=0
    · exact ⟨false,h⟩
    exact ⟨true,by change a=1; omega⟩
  have h₂ : ∃ z : Bool, b=value z := by
    by_cases h : b=0
    · exact ⟨false,h⟩
    exact ⟨true,by change b=1; omega⟩
  have h₃ : ∃ z : Bool, c=1+value z := by
    by_cases h : c=1
    · exact ⟨false,h⟩
    exact ⟨true,by change c=2; omega⟩
  have h₄ : ∃ z : Bool, d=1+value z := by
    by_cases h : d=1
    · exact ⟨false,h⟩
    exact ⟨true,by change d=2; omega⟩
  obtain ⟨p,rfl⟩ := h₁
  obtain ⟨q,rfl⟩ := h₂
  obtain ⟨r,rfl⟩ := h₃
  obtain ⟨s,rfl⟩ := h₄
  exact ⟨p,q,r,s,rfl⟩

end ModeCosts
