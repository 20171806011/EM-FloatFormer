import Std
set_option autoImplicit false

namespace FeedbackScope

inductive Tone where
  | low | center | high
  deriving DecidableEq

def freq : Tone → Int
  | .low => -1 | .center => 0 | .high => 1

inductive Cause where
  | episode | device | transferable

def residual (e d t : Int) (onA old : Bool) (f : Tone) : Int :=
  (if onA && old then e else 0) + (if onA then d else 0) + freq f*t

def sparse (c : Cause) (onA old : Bool) (f : Tone) : Int :=
  match c with
  | .episode => residual 1 0 0 onA old f
  | .device => residual 0 1 0 onA old f
  | .transferable => residual 0 0 1 onA old f

def separates (onA old : Bool) (f : Tone) : Prop :=
  sparse .episode onA old f ≠ sparse .device onA old f ∧
  sparse .episode onA old f ≠ sparse .transferable onA old f ∧
  sparse .device onA old f ≠ sparse .transferable onA old f

theorem identicalFeedback (c : Cause) : sparse c true true .high = 1 := by
  cases c <;> decide

theorem uniqueThreeWayProbe (onA old : Bool) (f : Tone) :
    separates onA old f ↔ onA = true ∧ old = false ∧ f = .low := by
  cases onA <;> cases old <;> cases f <;>
    simp [separates, sparse, residual, freq]

def safe (a r : Int) : Prop := min r (-r) ≤ r-a ∧ r-a ≤ max r (-r)

theorem noNonzeroUniformUpdate (a Δ : Int) (hΔ : 0 < Δ) :
    safe a Δ ∧ safe a (-Δ) ↔ a=0 := by
  unfold safe
  omega

theorem sparseReportBandsDisjoint (y η₀ η₁ : Int)
    (h₀ : 0 ≤ η₀) (h₁ : 0 ≤ η₁) (hy : η₀ ≤ y) :
    (¬ ∃ z : Int, -η₁ ≤ z ∧ z ≤ η₁ ∧
      ((y-η₀-η₁ ≤ z ∧ z ≤ y+η₀+η₁) ∨
       (-y-η₀-η₁ ≤ z ∧ z ≤ -y+η₀+η₁)))
      ↔ η₀ + 2*η₁ < y := by
  constructor
  · intro h
    by_cases hg : η₀ + 2*η₁ < y
    · exact hg
    · exfalso
      apply h
      refine ⟨η₁, ?_⟩
      omega
  · intro hg h
    obtain ⟨z,hz⟩ := h
    omega

def curvature (low mid high : Int) : Int := low - 2*mid + high

theorem curvaturePreserved (lo mid hi e d t : Int) (onA old : Bool) :
    curvature (lo - residual e d t onA old .low)
              (mid - residual e d t onA old .center)
              (hi - residual e d t onA old .high) = curvature lo mid hi := by
  cases onA <;> cases old <;> simp [curvature, residual, freq] <;> omega

theorem heldCurrentNotEnoughForTransfer (e d t s : Int) :
    residual (e-2*s) (d+s) (t+s) true true .high = residual e d t true true .high ∧
    residual (e-2*s) (d+s) (t+s) true false .low = residual e d t true false .low ∧
    residual (e-2*s) (d+s) (t+s) false false .high =
      residual e d t false false .high + s := by
  simp [residual, freq]
  omega

theorem mixedInverse (e d t : Int) (f : Tone) :
    let y := residual e d t true true .high
    let v := residual e d t true false f
    let w := residual e d t false false .high
    t = w ∧ d = v - freq f*w ∧ e = y-v+(freq f-1)*w := by
  cases f <;> simp [residual, freq] <;> omega

theorem heldSameToneErrorBound (u v w η : Int)
    (hu : -η ≤ u ∧ u ≤ η) (hv : -η ≤ v ∧ v ≤ η) (hw : -η ≤ w ∧ w ≤ η) :
    -2*η ≤ u-v ∧ u-v ≤ 2*η ∧ -2*η ≤ v-w ∧ v-w ≤ 2*η := by omega

theorem heldOppositeToneEpisodeErrorBound (u v w η : Int)
    (hu : -η ≤ u ∧ u ≤ η) (hv : -η ≤ v ∧ v ≤ η) (hw : -η ≤ w ∧ w ≤ η) :
    -4*η ≤ u-v-2*w ∧ u-v-2*w ≤ 4*η := by omega

theorem amplificationWitness (η : Int) :
    (η)-(-η)=2*η ∧ (η)-(-η)-2*(-η)=4*η := by omega

#print axioms identicalFeedback
#print axioms uniqueThreeWayProbe
#print axioms noNonzeroUniformUpdate
#print axioms sparseReportBandsDisjoint
#print axioms curvaturePreserved
#print axioms heldCurrentNotEnoughForTransfer
#print axioms mixedInverse
#print axioms heldSameToneErrorBound
#print axioms heldOppositeToneEpisodeErrorBound
#print axioms amplificationWitness
end FeedbackScope
