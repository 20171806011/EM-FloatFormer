module
public import StepFourierBase
public import RidgeFourier

/-! High-pass bounds for the ordinary real-line Fourier transform. -/
public section
namespace M6.StepFourier
open MeasureTheory FourierTransform
noncomputable section

theorem ordinary_plancherel : SquareLaw := by
  intro f b hf hm bound regular
  exact ⟨RidgeFourier.integrable_spectrum_square hf bound,
    RidgeFourier.parseval_square hf hm bound regular⟩

theorem shell_energy {f : ℝ → ℂ} (hf : Integrable f) (hm : Measurable f)
    (bounded : ∀ x, ‖f x‖ ≤ 1) (reg : ∀ᵐ x, ContinuousAt f x) (B : ℝ) (hB : 0 < B) :
    (∫ ξ in shell B, ‖𝓕 f ξ‖^2) ≤ ∫ x, ‖increment f (4*B)⁻¹ x‖^2 :=
  shell_of_plancherel ordinary_plancherel hf hm bounded reg B hB

theorem tail_energy {f : ℝ → ℂ} (hf : Integrable f) (hm : Measurable f)
    (bounded : ∀ x, ‖f x‖ ≤ 1) (reg : ∀ᵐ x, ContinuousAt f x)
    (B : ℝ) (hB : 0 < B) (C : ℝ)
    (increments : ∀ h > 0, (∫ x, ‖increment f h x‖^2) ≤ C*h) :
    (∫ ξ in {x : ℝ | B ≤ |x|}, ‖𝓕 f ξ‖^2) ≤ C/(2*B) :=
  tail_of_plancherel ordinary_plancherel hf hm bounded reg B hB C increments

theorem step_tail (ts : List ℝ) (out : Fin (ts.length+1) → ℂ)
    (bounded : ∀ i, ‖out i‖ ≤ 1) (B : ℝ) (hB : 0 < B)
    (hf : Integrable (fun x => out (GaussianBins.bin ts x)))
    (hm : Measurable (fun x => out (GaussianBins.bin ts x)))
    (reg : ∀ᵐ x, ContinuousAt (fun y => out (GaussianBins.bin ts y)) x) :
    (∫ ξ in {x : ℝ | B ≤ |x|}, ‖𝓕 (fun y => out (GaussianBins.bin ts y)) ξ‖^2) ≤
      4*ts.length/B :=
  step_tail_of_plancherel ordinary_plancherel ts out bounded B hB hf hm reg

theorem window_tail (a b : ℝ) (ts : List ℝ) (label : ℕ → ℂ) (bd : ∀ n, ‖label n‖ ≤ 1)
    (B : ℝ) (hB : 0 < B) : (∫ ξ in {x : ℝ | B ≤ |x|}, ‖𝓕 (windowStep a b ts label) ξ‖^2) ≤
      4*(ts.length+2)/B :=
  window_tail_of_plancherel ordinary_plancherel a b ts label bd B hB

#print axioms shell_energy
#print axioms tail_energy
#print axioms step_tail
#print axioms window_tail
#print axioms ordinary_plancherel
end
end M6.StepFourier
