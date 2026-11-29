import Curvature
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-! Kernels for a modulo cache with two fresh readings. Entropy and Gaussian
tail assembly are written separately, not assumed as custom axioms here. -/
namespace TwoReads
open A2Curvature

theorem endpoint_difference (s v σ n₀ n₁ : ℝ) :
    (sensor 0 s v+σ*n₀)-(sensor 1 s v+σ*n₁)=s+σ*(n₀-n₁) := by
  unfold sensor
  ring

theorem same_residue {j k K : ℤ} (h : j % K=k % K) :
    ∃ n : ℤ, j-k=K*n := by
  refine ⟨j/K-k/K, ?_⟩
  have hj := Int.emod_add_mul_ediv j K
  have hk := Int.emod_add_mul_ediv k K
  rw [h] at hj
  nlinarith

theorem lattice_separation {H : ℝ} (hH : 0 ≤ H) {n : ℤ} (hn : n ≠ 0) :
    H ≤ |H*(n:ℝ)| := by
  have hi := Int.one_le_abs hn
  have hr : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast hi
  rw [abs_mul, abs_of_nonneg hH]
  nlinarith

theorem nearest_unique {q q' o H : ℝ} (hgap : H ≤ |q'-q|)
    (hclose : |o-q| < H/2) : |o-q| < |o-q'| := by
  have htri : |q'-q| ≤ |o-q'|+|o-q| := by
    calc
      _ = |(q'-o)+(o-q)| := by ring_nf
      _ ≤ |q'-o|+|o-q| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm q' o]
  linarith

theorem guard_condition {s sq n Δ H : ℝ}
    (hq : |s-sq| ≤ Δ) (hn : |n| < H/2-Δ) : |(s+n)-sq| < H/2 := by
  have ht : |(s+n)-sq| ≤ |s-sq|+|n| := by
    convert abs_add_le (s-sq) n using 1 <;> congr 1 <;> ring
  linarith

theorem decoder_error {t z zq s sq r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hz : |zq-z| ≤ r/8) (hs : |F 1 sq-F 1 s| ≤ 5*r/16) :
    |(zq-t*F 1 sq)-(z-t*F 1 s)| ≤ r/2 := by
  have hsq : 0 ≤ 5*r/16 := (abs_nonneg _).trans hs
  have htprod : |t*(F 1 sq-F 1 s)| ≤ 5*r/16 := by
    rw [abs_mul, abs_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (F 1 sq-F 1 s))
    nlinarith
  calc
    _ = |(zq-z)-t*(F 1 sq-F 1 s)| := by ring_nf
    _ ≤ |zq-z|+|t*(F 1 sq-F 1 s)| := abs_sub _ _
    _ ≤ r/2 := by linarith

theorem good_bad_budget {r p e : ℝ} (hp : p ≤ r^2/32)
    (he : e ≤ r^2/4+16*p) : e ≤ (3/4:ℝ)*r^2 := by linarith

/-- Conditional scalar variance budget after revealing a sigma-wide bin.
The information-theoretic use of this inequality is written, not formalized. -/
theorem bounded_gain_width {a σ : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hσ : 0 ≤ σ) :
    (a*σ)^2/4 ≤ σ^2/4 := by
  have hlo : 0 ≤ a*σ := mul_nonneg ha.1 hσ
  have hhi : a*σ ≤ σ := by simpa using mul_le_mul_of_nonneg_right ha.2 hσ
  have hsq : (a*σ)^2 ≤ σ^2 := (sq_le_sq₀ hlo hσ).mpr hhi
  linarith

theorem information_budget_algebra {b hprior hpost hobs natsPerBit : ℝ}
    (hc : 0 < natsPerBit)
    (hchain : hprior-hpost ≤ b*natsPerBit+hobs) :
    (hprior-hpost-hobs)/natsPerBit ≤ b := by
  apply (div_le_iff₀ hc).mpr
  linarith

theorem three_quarters_identity (u : ℝ) :
    -2*Real.log (u^4)+Real.log (u^2) =
      (3/4:ℝ)*(-Real.log (u^8)) := by
  simp only [Real.log_pow]
  ring

/-- Integral over z in [0,1] of squared error equals this quadratic;
the polynomial identity supplies its uniform positive minimum. -/
theorem noisy_encoder_quadratic (d : ℝ) :
    d^2-d+(1/3:ℝ)=(d-1/2)^2+1/12 := by ring

theorem noisy_encoder_floor_kernel (d : ℝ) :
    (1/12:ℝ) ≤ d^2-d+1/3 := by nlinarith [sq_nonneg (d-1/2)]
end TwoReads

#print axioms TwoReads.endpoint_difference
#print axioms TwoReads.same_residue
#print axioms TwoReads.lattice_separation
#print axioms TwoReads.nearest_unique
#print axioms TwoReads.guard_condition
#print axioms TwoReads.decoder_error
#print axioms TwoReads.good_bad_budget
#print axioms TwoReads.bounded_gain_width
#print axioms TwoReads.information_budget_algebra
#print axioms TwoReads.three_quarters_identity
#print axioms TwoReads.noisy_encoder_quadratic
#print axioms TwoReads.noisy_encoder_floor_kernel
