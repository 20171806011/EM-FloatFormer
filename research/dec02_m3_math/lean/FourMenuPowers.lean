import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real power bookkeeping in the four-query argument. The one-pass
estimates use x = n^(1/24), so all powers below are natural powers. -/
namespace M3FourMenu

/-- The inherited fifth moment on a far band below the vertex cutoff. -/
theorem small_band {x C A E : ℝ} (hc : 0 ≤ C)
    (ha : 0 ≤ A) (he : 0 ≤ E) (cut : A ≤ x^13)
    (moment : E^5 ≤ C^5 * x^24 * A^7) : E ≤ C * x^10 * A := by
  apply (pow_le_pow_iff_left₀ he (by positivity) (by decide : 5 ≠ 0)).mp
  calc
    E^5 ≤ C^5 * x^24 * A^7 := moment
    _ = (C^5 * x^24 * A^5) * A^2 := by ring
    _ ≤ (C^5 * x^24 * A^5) * (x^13)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha cut 2) (by positivity)
    _ = (C * x^10 * A)^5 := by ring

/-- The number of dense intervals and their local square-root cost. -/
theorem dense_intervals {x H K : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ K)
    (hH : H ≤ x^5) (hK : K ≤ x^5) : H * K ≤ x^10 := by
  calc
    H * K ≤ x^5 * x^5 := mul_le_mul hH hK hk (by positivity)
    _ = x^10 := by ring

/-- The sparse-band corner inequality gives the claimed power even when
the two terms on the right have very different sizes. -/
theorem sparse_band {x C D E : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ C)
    (hd : 0 ≤ D) (cap : E ≤ x^24)
    (walk : D^4 ≤ C * E * (D*x^6 + x^16)) : D ≤ (2*C)*x^10 := by
  have hc0 : 0 ≤ C := by linarith
  have htwo : 1 ≤ 2*C := by linarith
  have hscale := mul_nonneg hc0 (pow_nonneg hx 24)
  have hsum := add_nonneg (mul_nonneg hd (pow_nonneg hx 6)) (pow_nonneg hx 16)
  have h : D^4 ≤ C*x^24*(D*x^6+x^16) :=
    walk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap hc0) hsum)
  rcases le_total (D*x^6) (x^16) with hsmall | hlarge
  · have hstep : D*x^6 + x^16 ≤ x^16 + x^16 := add_le_add hsmall le_rfl
    apply (pow_le_pow_iff_left₀ hd (by positivity) (by decide : 4 ≠ 0)).mp
    calc
      D^4 ≤ C*x^24*(D*x^6+x^16) := h
      _ ≤ C*x^24*(x^16+x^16) :=
        mul_le_mul_of_nonneg_left hstep hscale
      _ = (2*C)*x^40 := by ring
      _ ≤ (2*C)^4*x^40 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ htwo (by decide : 4 ≠ 0)) (by positivity)
      _ = ((2*C)*x^10)^4 := by ring
  · by_cases hz : D = 0
    · rw [hz]
      positivity
    have hpos : 0 < D := lt_of_le_of_ne hd (Ne.symm hz)
    have hstep : D*x^6 + x^16 ≤ D*x^6 + D*x^6 := add_le_add le_rfl hlarge
    have hd3 : D^3 ≤ (2*C)*x^30 := (mul_le_mul_iff_of_pos_right hpos).mp (by
      calc
        D^3*D = D^4 := by ring
        _ ≤ C*x^24*(D*x^6+x^16) := h
        _ ≤ C*x^24*(D*x^6+D*x^6) :=
          mul_le_mul_of_nonneg_left hstep hscale
        _ = ((2*C)*x^30)*D := by ring)
    apply (pow_le_pow_iff_left₀ hd (by positivity) (by decide : 3 ≠ 0)).mp
    calc
      D^3 ≤ (2*C)*x^30 := hd3
      _ ≤ (2*C)^3*x^30 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ htwo (by decide : 3 ≠ 0)) (by positivity)
      _ = ((2*C)*x^10)^3 := by ring

/-- The threshold update is a contraction towards its fixed point. -/
theorem threshold_contraction (γ a : ℝ) :
    (16*γ-6) - (16*γ-6+2*a)/3 = (2/3)*((16*γ-6)-a) := by ring

/-- At every gamma above 7/17 the limiting available cutoff is strictly
larger than the threshold needed for the unrestricted final band count. -/
theorem threshold_room {γ : ℝ} (h : 7/17 < γ) :
    (9-19*γ)/2 < 16*γ-6 := by linarith

#print axioms small_band
#print axioms dense_intervals
#print axioms sparse_band
#print axioms threshold_contraction
#print axioms threshold_room
end M3FourMenu
