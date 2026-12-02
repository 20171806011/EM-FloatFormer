import Assignment

/-! A scalar integer output of a fixed in-band pilot filter is thresholded
before storage. Once it is discarded, only the old sign bit is available. -/
namespace M7.Quantized

def bit (x : Int) : Bool := decide (0 < x)

/-- Interval of possible old pilot values intersects the quantizer cell. -/
def edge (η : Nat) (h : Bool) (t : Int) : Bool :=
  if h then decide (0 < t + (η : Int)) else decide (t - (η : Int) ≤ 0)

theorem noise_compat_iff (η : Nat) (h : Bool) (t : Int) :
    edge η h t = true ↔
    ∃ e : Int, -(η : Int) ≤ e ∧ e ≤ (η : Int) ∧ bit (t + e) = h := by
  cases h
  · simp only [edge, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro near
      exact ⟨-(η : Int), by omega, by omega, by simp [bit]; omega⟩
    · rintro ⟨e, _, _, he⟩
      simp [bit] at he
      omega
  · simp only [edge, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro near
      exact ⟨(η : Int), by omega, by omega, by simpa [bit] using near⟩
    · rintro ⟨e, _, _, he⟩
      simp [bit] at he
      omega

def histories := [false, false, false, true, true, true]
def library : List Int := [-6, -4, -1, 1, 4, 6]

/-- Fixed action zero. When the stored bit is one, the router changes action.
The profile of a positive template rewards window one, a negative template
rewards window zero. All six calibrated profiles occur exactly once. -/
def gain (h : Bool) (t : Int) : Int := if h then (if t > 0 then 1 else -1) else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem two_units : Assignment.bounds (edge 2) gain histories library = some (1, 3) := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem five_units : Assignment.bounds (edge 5) gain histories library = some (-1, 3) := by decide

end M7.Quantized

#print axioms M7.Quantized.noise_compat_iff
#print axioms M7.Quantized.two_units
#print axioms M7.Quantized.five_units
