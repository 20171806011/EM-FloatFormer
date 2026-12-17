import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared evidence routing on general measurable observation spaces

The observation type can be a vector of complex samples. The leaves are real
posterior scores of deterministic action tables, and may be dependent. The
tree is indexed by the exact number of shared bits. At depth two each of the
four action tables is independent of the queried coordinate at encoding.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace EMFloatFormer.U1Routing

variable {X : Type*}

inductive Book (X : Type*) : ℕ → Type _
  | leaf (score : X → ℝ) : Book X 0
  | fork {b : ℕ} (left right : Book X b) : Book X (b + 1)

/-- A cached word of exactly the given length, most significant bit first. -/
def Word : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

def score : {b : ℕ} → Book X b → Word b → X → ℝ
  | _, .leaf f, _, x => f x
  | _, .fork l r, w, x => if w.1 then score l w.2 x else score r w.2 x

noncomputable def envelope : {b : ℕ} → Book X b → X → ℝ
  | _, .leaf f => f
  | _, .fork l r => fun x => max (envelope l x) (envelope r x)

noncomputable def encode : {b : ℕ} → Book X b → X → Word b
  | _, .leaf _, _ => ()
  | _, .fork l r, x => if envelope r x ≤ envelope l x then (true, encode l x)
    else (false, encode r x)

theorem score_le_envelope {b : ℕ} (t : Book X b) (w : Word b) (x : X) :
    score t w x ≤ envelope t x := by
  induction t with
  | leaf => exact le_rfl
  | fork l r il ir =>
    change (if w.1 then score l w.2 x else score r w.2 x) ≤ max _ _
    split
    · exact (il w.2).trans (le_max_left _ _)
    · exact (ir w.2).trans (le_max_right _ _)

theorem encode_attains {b : ℕ} (t : Book X b) (x : X) :
    score t (encode t x) x = envelope t x := by
  induction t with
  | leaf => rfl
  | fork l r il ir =>
    by_cases h : envelope r x ≤ envelope l x
    · simp [encode, score, envelope, h, il]
    · simp [encode, score, envelope, h, max_eq_right (le_of_not_ge h), ir]

section Measurability

variable [MeasurableSpace X]

def AllScores (P : (X → ℝ) → Prop) : {b : ℕ} → Book X b → Prop
  | _, .leaf f => P f
  | _, .fork l r => AllScores P l ∧ AllScores P r

theorem measurable_envelope {b : ℕ} (t : Book X b) (h : AllScores Measurable t) :
    Measurable (envelope t) := by
  induction t with
  | leaf => exact h
  | fork l r il ir => exact (il h.1).max (ir h.2)

/-- Each inverse image of a word is measurable, so the selector is an
admissible encoder into the discrete finite alphabet. -/
theorem measurable_word_event {b : ℕ} (t : Book X b) (h : AllScores Measurable t)
    (w : Word b) : MeasurableSet {x | encode t x = w} := by
  induction t with
  | leaf =>
    cases w
    simp [encode]
  | fork l r il ir =>
    have hm := measurableSet_le (measurable_envelope r h.2) (measurable_envelope l h.1)
    rcases w with ⟨bit, tail⟩
    cases bit
    · convert hm.compl.inter (ir h.2 tail) using 1
      ext x
      by_cases hh : envelope r x ≤ envelope l x <;> simp [encode, hh]
      · intro e
        have bad : true = false := congrArg Prod.fst e
        cases bad
      · exact ⟨fun e => congrArg Prod.snd e, fun e => congrArg (Prod.mk false) e⟩
    · convert hm.inter (il h.1 tail) using 1
      ext x
      by_cases hh : envelope r x ≤ envelope l x <;> simp [encode, hh]
      · exact ⟨fun e => congrArg Prod.snd e, fun e => congrArg (Prod.mk true) e⟩
      · intro e
        have bad : false = true := congrArg Prod.fst e
        cases bad

theorem integrable_envelope {b : ℕ} (μ : Measure X) (t : Book X b)
    (h : AllScores (fun f => Integrable f μ) t) : Integrable (envelope t) μ := by
  induction t with
  | leaf => exact h
  | fork l r il ir => exact (il h.1).sup (ir h.2)

/-- A common encoder maximizes the expected posterior score for every fixed
codebook, with arbitrary dependence between all its leaf scores. -/
theorem expected_book_optimal {b : ℕ} (μ : Measure X) (t : Book X b)
    (h : AllScores (fun f => Integrable f μ) t) (e : X → Word b)
    (he : Integrable (fun x => score t (e x) x) μ) :
    (∫ x, score t (e x) x ∂μ) ≤ ∫ x, score t (encode t x) x ∂μ := by
  simp only [encode_attains]
  exact integral_mono he (integrable_envelope μ t h) (fun x => score_le_envelope t (e x) x)

/-- Gain over the midpoint of two codewords equals half the absolute score
difference. This identity holds pointwise before integration. -/
theorem binary_advantage (p q : ℝ) :
    max p q - (p + q)/2 = |p - q|/2 := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end Measurability

/-- Averaging over the sign of an additional coordinate cannot decrease the
one-bit advantage. Sign-flip invariance of the observation law suffices after
integration; independence of the posterior magnitudes is unnecessary. -/
theorem add_sign_coordinate (s d : ℝ) :
    |s| ≤ (|s+d| + |s-d|)/2 := by
  have ht := abs_add_le (s + d) (s - d)
  have ha : s+d+(s-d) = 2*s := by ring
  rw [ha, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith

/-- The conditional payoff of a unit-modulus action is bounded by the
posterior first-harmonic magnitude. -/
theorem unit_action_bound (a q : ℂ) (ha : ‖a‖ = 1) :
    (conj a * q).re ≤ ‖q‖ := by
  calc
    _ ≤ ‖conj a * q‖ := Complex.re_le_norm _
    _ = _ := by simp [ha]

/-- The bound is attained even at a vanishing posterior first harmonic. -/
theorem unit_action_attains (q : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (conj a * q).re = ‖q‖ := by
  by_cases h : q = 0
  · exact ⟨1, by simp, by simp [h]⟩
  let a : ℂ := q / (‖q‖ : ℂ)
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr h
  have hc : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : ‖a‖ = 1 := by
    simp [a, Complex.norm_real, hn]
  have he : q = (‖q‖ : ℂ) * a := by dsimp [a]; field_simp
  refine ⟨a, ha, ?_⟩
  calc
    (conj a * q).re = (conj a * ((‖q‖ : ℂ) * a)).re :=
      congrArg (fun z : ℂ => (conj a * z).re) he
    _ = ((‖q‖ : ℂ) * (a * conj a)).re := by congr 1; ring
    _ = ‖q‖ := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]

/-- Both squared pilot-reference products contain the identical random
positive factor. This calculation uses exact complex multiplication. -/
theorem shared_power_product (pilot x y : ℂ) :
    ‖conj pilot * x‖ ^ 2 * ‖conj pilot * y‖ ^ 2 =
      ‖pilot‖ ^ 4 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  simp only [norm_mul, Complex.norm_conj]
  ring

/-- Moment identity for the covariance of the two product powers. The
factorizations are the three independence moment identities for pilot
power, first business power and second business power. -/
theorem common_power_covariance
    (p p₂ u v eu ev euv : ℝ) (hu : eu = p*u) (hv : ev = p*v)
    (huv : euv = p₂*u*v) :
    euv - eu*ev = (p₂ - p^2)*u*v := by
  rw [hu, hv, huv]
  ring

/-- Substituting the complex-Gaussian power moments yields a strictly
positive covariance for all nonnegative pilot and business energies. -/
theorem gaussian_power_covariance_pos (g₀ g₁ g₂ : ℝ)
    (h₀ : 0 ≤ g₀) (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    0 < ((g₀^2 + 4*g₀ + 2) - (1+g₀)^2) * (1+g₁) * (1+g₂) := by
  have hp : (g₀^2 + 4*g₀ + 2) - (1+g₀)^2 = 1+2*g₀ := by ring
  rw [hp]
  positivity

#print axioms score_le_envelope
#print axioms encode_attains
#print axioms measurable_envelope
#print axioms measurable_word_event
#print axioms integrable_envelope
#print axioms expected_book_optimal
#print axioms binary_advantage
#print axioms add_sign_coordinate
#print axioms unit_action_bound
#print axioms unit_action_attains
#print axioms shared_power_product
#print axioms common_power_covariance
#print axioms gaussian_power_covariance_pos

end EMFloatFormer.U1Routing
