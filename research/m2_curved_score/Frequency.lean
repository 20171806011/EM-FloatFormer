import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace M2CurvedFrequency
open MeasureTheory intervalIntegral
noncomputable section

/-- Fourier of the actual pair of noiseless oracle coordinates before the two
independent Gaussian multipliers. Verified for either orientation k. -/
theorem frequency_shear (s v z t b k g yfreq qfreq F : ℝ) :
    qfreq*((z-t*F)-g*(v-(b+k*t)*s)) + yfreq*(v-(b+k*t)*s)
    = (yfreq-g*qfreq)*v + qfreq*z-b*(yfreq-g*qfreq)*s
      - t*(k*yfreq*s + qfreq*(F-(k*g)*s)) := by ring

/-- Nonstationary Jacobian comparison valid with either sign of k*xi. -/
theorem nonstationary {c Δ : ℝ} (h : 2*|Δ| ≤ |c|) :
    |c|/2 ≤ |c+Δ| := by
  have hh : |c| ≤ |c+Δ| + |Δ| := by
    simpa using abs_sub (c+Δ) Δ
  linarith

/-- Both physical phases are differentiated on the true exponential chart. -/
theorem phase_derivative (k ξ η d s : ℝ) :
    HasDerivAt (fun u : ℝ => k*ξ*u + η*(u+Real.exp u-d*u))
      (k*ξ+η*(1+Real.exp s-d)) s := by
  convert
    (((hasDerivAt_id s).const_mul (k*ξ)).add
      ((((hasDerivAt_id s).add (Real.hasDerivAt_exp s)).sub
        ((hasDerivAt_id s).const_mul d)).const_mul η)) using 1
  · ext u; simp
  · simp

theorem phase_second (k ξ η d s : ℝ) :
    HasDerivAt (fun u : ℝ => k*ξ+η*(1+Real.exp u-d)) (η*Real.exp s) s := by
  convert ((((Real.hasDerivAt_exp s).const_add 1).sub_const d).const_mul η).const_add (k*ξ)
    using 1

/-- The actual singular Schur row is integrable with a uniform constant on
the compact query interval, including both endpoint rows. -/
theorem half_primitive (v : ℝ) :
    (∫ u in (0:ℝ)..v, u^(-(1/2):ℝ)) = 2*Real.sqrt v := by
  rw [integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.sqrt_eq_rpow]
  ring

theorem schur_halves (t : ℝ) :
    (∫ u in (0:ℝ)..t, (t-u)^(-(1/2):ℝ)) +
    (∫ u in t..(1:ℝ), (u-t)^(-(1/2):ℝ)) =
      2*(Real.sqrt t+Real.sqrt (1-t)) := by
  rw [integral_comp_sub_left (fun x : ℝ => x^(-(1/2):ℝ)),
      integral_comp_sub_right (fun x : ℝ => x^(-(1/2):ℝ))]
  rw [sub_self, sub_zero, half_primitive, half_primitive]
  ring

theorem schur_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∫ u in (0:ℝ)..t, (t-u)^(-(1/2):ℝ)) +
    (∫ u in t..(1:ℝ), (u-t)^(-(1/2):ℝ)) ≤ 4 := by
  rw [schur_halves]
  have a := Real.sqrt_le_sqrt ht'
  have b := Real.sqrt_le_sqrt (show 1-t ≤ 1 by linarith)
  simp only [Real.sqrt_one] at a b
  linarith

/-- Polynomialized choices x = r^(1/25) for the stationary cone and tube. -/
theorem balance (x : ℝ) : (x^7)^4*(x^25)^2=(x^26)^3 ∧
    (x^25)^2=x^39*x^7*x^4 ∧ (x^25)^2*x^2=x^52 := by
  constructor <;> [ring; constructor <;> ring]

end
end M2CurvedFrequency
#print axioms M2CurvedFrequency.frequency_shear
#print axioms M2CurvedFrequency.nonstationary
#print axioms M2CurvedFrequency.phase_derivative
#print axioms M2CurvedFrequency.phase_second
#print axioms M2CurvedFrequency.half_primitive
#print axioms M2CurvedFrequency.schur_halves
#print axioms M2CurvedFrequency.schur_bound
#print axioms M2CurvedFrequency.balance
