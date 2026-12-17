import TwoReads
import Gaussian

/-! Integer and real kernels of the finite rational-query construction.
The continuous-query problem is not asserted solved by these lemmas. -/
namespace RationalGrid

/-- Unequal residue moduli suffice: K for z and Q*K for the other operand. -/
theorem residue_identity (Q p K jz ju : ℤ) :
    Q*jz-p*ju-(Q*(jz%K)-p*(ju%(Q*K))) =
      (Q*K)*(jz/K-p*(ju/(Q*K))) := by
  have hz : jz-jz%K=K*(jz/K) := by linarith [Int.emod_add_mul_ediv jz K]
  have hu : ju-ju%(Q*K)=(Q*K)*(ju/(Q*K)) := by
    linarith [Int.emod_add_mul_ediv ju (Q*K)]
  calc
    _ = Q*(jz-jz%K)-p*(ju-ju%(Q*K)) := by ring
    _ = _ := by rw [hz,hu]; ring

/-- The target candidates form an H=Delta*K lattice, not H/Q. -/
theorem lattice_identity {Q : ℝ} (hQ : Q ≠ 0)
    (Δ p K az au nz nu : ℝ) :
    Δ*((az+K*nz)-(p/Q)*(au+Q*K*nu)) =
      (Δ/Q)*(Q*az-p*au)+(Δ*K)*(nz-p*nu) := by
  field_simp
  <;> ring

theorem target_quantization {z u zq uq t Δ : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : |zq-z| ≤ Δ) (hu : |uq-u| ≤ Δ) :
    |(zq-t*uq)-(z-t*u)| ≤ 2*Δ := by
  apply A2Gaussian.ignore_sensor_error ht <;> first | simpa using hz | simpa using hu

/-- The prescribed guard is conservative and strict, so ties do not matter. -/
theorem coarse_guard {target qt e c σ n T H r : ℝ}
    (hr : 0 < r) (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (he : |e| ≤ σ) (hc : |c| ≤ 3) (hn : |n| ≤ T)
    (hq : |qt-target| ≤ r/2)
    (hH : 4*(σ+r)+12*σ*T ≤ H) :
    |(target+e+c*σ*n)-qt| < H/2 := by
  have hterm : |c*σ*n| ≤ 3*σ*T := by
    rw [abs_mul, abs_mul, abs_of_nonneg hσ]
    have h₁ := mul_le_mul_of_nonneg_right hc hσ
    have h₂ := mul_le_mul h₁ hn (abs_nonneg n) (by positivity : 0 ≤ 3*σ)
    exact h₂
  have htq : |target-qt| ≤ r/2 := by simpa [abs_sub_comm] using hq
  have htri : |(target+e+c*σ*n)-qt| ≤ |target-qt|+|e|+|c*σ*n| := by
    calc
      _ = |((target-qt)+e)+c*σ*n| := by ring_nf
      _ ≤ |(target-qt)+e|+|c*σ*n| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (target-qt) e]
  nlinarith [mul_nonneg hσ hT]

theorem tail_risk_budget {p e r : ℝ} (hp : p ≤ r^2/64)
    (he : e ≤ r^2/4+16*p) : e ≤ r^2/2 := by linarith

theorem bit_count_algebra (σ r Q : ℝ) :
    -(3/2:ℝ)*Real.log σ+2*(Real.log σ-Real.log r)+Real.log Q =
      -2*Real.log r+(1/2:ℝ)*Real.log σ+Real.log Q := by ring

/-- Reuse the inherited nearest-lattice theorem rather than another decoder
assumption: every other candidate is farther away on the strict guard. -/
theorem selected_candidate {q q' B H : ℝ} (hgap : H ≤ |q'-q|)
    (hgood : |B-q| < H/2) : |B-q| < |B-q'| :=
  TwoReads.nearest_unique hgap hgood
end RationalGrid

#print axioms RationalGrid.residue_identity
#print axioms RationalGrid.lattice_identity
#print axioms RationalGrid.target_quantization
#print axioms RationalGrid.coarse_guard
#print axioms RationalGrid.tail_risk_budget
#print axioms RationalGrid.bit_count_algebra
#print axioms RationalGrid.selected_candidate
