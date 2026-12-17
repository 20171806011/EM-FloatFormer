import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Localization under the genuine Gaussian law. The same estimate with
j=0 and j=1 controls the smoothed reader and its Gaussian score. -/
namespace M2BayesBoundary
open MeasureTheory ProbabilityTheory

local notation "γ" => gaussianReal 0 1

noncomputable def moment (j : ℕ) : ℝ := ∫ g : ℝ, |g|^j ∂γ

theorem integrable_abs_pow (j : ℕ) :
    Integrable (fun g : ℝ => |g|^j) γ :=
  integrable_pow_abs_of_mem_interior_integrableExpSet (by simp) j

/-- All s' in the anchor share the same exact v-section near the true
mean, for every possible query before any Gaussian averaging. -/
theorem full_v_section {s s' t v x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : |s'-s| ≤ 1/256) (hv : 5/32 ≤ v) (hv' : v ≤ 7/32)
    (hx : |x-(v-t*s)| ≤ 4/256) : 1/8 ≤ x+t*s' ∧ x+t*s' ≤ 1/4 := by
  have ha : |t*(s'-s)| ≤ 1/256 := by
    rw [abs_mul, abs_of_nonneg ht]
    have h := mul_le_mul_of_nonneg_left hs ht
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hx
  constructor <;> nlinarith

/-- Ratio perturbation uses lower mass only for the actual denominator,
and a bound on the ideal posterior ratio rather than its numerator. -/
theorem ratio_stability {v z v₀ z₀ c K : ℝ} (hc : 0 < c)
    (hz : c ≤ z) (hz₀ : z₀ ≠ 0) (hK : |v₀/z₀| ≤ K) :
    |v/z-v₀/z₀| ≤ (|v-v₀| + K*|z-z₀|)/c := by
  have zpos := hc.trans_le hz
  have alg : z*(v/z-v₀/z₀)=(v-v₀)-(v₀/z₀)*(z-z₀) := by
    field_simp
    ring
  apply (le_div_iff₀ hc).2
  calc
    _ ≤ |v/z-v₀/z₀| *z := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    _ = |(v-v₀)-(v₀/z₀)*(z-z₀)| := by rw [← alg, abs_mul, abs_of_pos zpos, mul_comm]
    _ ≤ |v-v₀|+|(v₀/z₀)*(z-z₀)| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; gcongr

/-- Central approximation plus a global affine growth allowance gives a
polynomial Gaussian tail of every fixed order, even for the score weight. -/
theorem weighted_envelope (j n : ℕ) {u C ε g b : ℝ}
    (hu : 0 ≤ u) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (near : u*|g| ≤ 1 → |b| ≤ ε) (growth : |b| ≤ C*(1+|g|)) :
    |g^j*b| ≤ ε*|g|^j +
      C*u^n*(|g|^(j+n) + |g|^(j+n+1)) := by
  rw [abs_mul, abs_pow]
  by_cases h : u*|g| ≤ 1
  · have central := mul_le_mul_of_nonneg_left (near h) (pow_nonneg (abs_nonneg g) j)
    have hn : 0 ≤ C*u^n*(|g|^(j+n)+|g|^(j+n+1)) := by positivity
    linarith
  · have hpow : 1 ≤ (u*|g|)^n := one_le_pow₀ (le_of_lt (lt_of_not_ge h))
    have hprod := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ |g|^j * (C*(1+|g|)) by positivity)
    have hmain := mul_le_mul_of_nonneg_left growth (pow_nonneg (abs_nonneg g) j)
    have hid : |g|^j * (C*(1+|g|)) * (u*|g|)^n =
        C*u^n*(|g|^(j+n)+|g|^(j+n+1)) := by
      rw [mul_pow, pow_succ, pow_add]
      ring
    rw [hid, mul_one] at hprod
    have e := mul_nonneg hε (pow_nonneg (abs_nonneg g) j)
    linarith

theorem localized_integral (j n : ℕ) {u C ε : ℝ}
    (hu : 0 ≤ u) (hC : 0 ≤ C) (hε : 0 ≤ ε) (b : ℝ → ℝ)
    (near : ∀ g, u*|g| ≤ 1 → |b g| ≤ ε)
    (growth : ∀ g, |b g| ≤ C*(1+|g|)) :
    |∫ g, g^j*b g ∂γ| ≤ ε*moment j +
      C*u^n*(moment (j+n)+moment (j+n+1)) := by
  have hi := (integrable_abs_pow j).const_mul ε
  have hs : Integrable (fun g : ℝ => |g|^(j+n)+|g|^(j+n+1)) γ :=
    (integrable_abs_pow (j+n)).add (integrable_abs_pow (j+n+1))
  have htot := hi.add (hs.const_mul (C*u^n))
  calc
    _ ≤ ∫ g, |g^j*b g| ∂γ := abs_integral_le_integral_abs
    _ ≤ ∫ g : ℝ, ε*|g|^j + C*u^n*(|g|^(j+n)+|g|^(j+n+1)) ∂γ :=
      integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) htot
        (ae_of_all _ (fun g => weighted_envelope j n hu hC hε (near g) (growth g)))
    _ = _ := by
      rw [integral_add hi (hs.const_mul _), integral_const_mul, integral_const_mul,
        integral_add (integrable_abs_pow _) (integrable_abs_pow _)]
      rfl

#print axioms integrable_abs_pow
#print axioms full_v_section
#print axioms ratio_stability
#print axioms weighted_envelope
#print axioms localized_integral
end M2BayesBoundary
