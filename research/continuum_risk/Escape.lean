import Curvature
import Mathlib.Tactic

namespace ContinuumRisk
open A2Curvature

/-- The branch-pair chart preserves the actual entire quantizer input. -/
theorem branch_coordinates (u z w D c : ℝ) (hc : c≠0) :
    (u+D)-D=u ∧ (z+D/2)-D/2=z ∧
    (z+D/2)-c*((z+D/2-w)/c)=w := by
  constructor
  · ring
  constructor
  · ring
  field_simp
  <;> ring

theorem branch_target {s s' z D t : ℝ} (hF : F 1 s'-F 1 s=D) :
    target 1 t s' (z+D/2)-target 1 t s z=(1/2-t)*D := by
  unfold target
  nlinarith [congrArg (fun x : ℝ => t*x) hF]

/-- Choosing a=0 separates the branch means at every future query. -/
theorem zero_action_separation (z w D c : ℝ) (hc : 0<c) (hD : 0≤D) :
    |(z+D/2-w)/c-(z-w)/c|=D/(2*c) := by
  have hi : (z+D/2-w)/c-(z-w)/c=D/(2*c) := by field_simp <;> ring
  rw [hi,abs_of_nonneg (by positivity)]

/-- Small quantization errors and Gaussian noise below half the gap select the actual branch. -/
theorem nearest_branch {y μ₀ μ₁ e : ℝ} (he : 0≤e)
    (hgap : 2*e < |μ₁-μ₀|) (hy : |y-μ₀|≤e) : |y-μ₀| < |y-μ₁| := by
  have ht : |μ₁-μ₀|≤|μ₁-y|+|y-μ₀| := abs_sub_le _ _ _
  rw [abs_sub_comm μ₁ y] at ht
  linarith

theorem target_quantized {z zq u uq t Δ : ℝ}
    (ht : t∈Set.Icc (0:ℝ) 1) (hz : |zq-z|≤Δ/2) (hu : |uq-u|≤Δ/2) :
    |(zq-t*uq)-(z-t*u)|≤Δ := by
  have hi : (zq-t*uq)-(z-t*u)=(zq-z)-t*(uq-u) := by ring
  rw [hi]
  have hb : |t*(uq-u)|≤Δ/2 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    have hΔ : 0≤Δ/2 := (abs_nonneg (uq-u)).trans hu
    nlinarith [mul_le_mul_of_nonneg_left hu ht.1,ht.2]
  exact (abs_sub _ _).trans (by linarith)
/-- One explicitly shared query hits ALL branch pairs, although D varies by anchor. -/
theorem synchronized_query {h σ D : ℝ} (hh : 0<h) (hσ : 0<σ)
    (hsmall : σ≤h) (hD : h≤D) (hD' : D≤3*h/2) :
    (1/2+σ/(2*h):ℝ)∈Set.Icc 0 1 ∧
    σ/2≤|(1/2-(1/2+σ/(2*h)))*D| ∧
    |(1/2-(1/2+σ/(2*h)))*D|≤σ := by
  have ht : (1/2+σ/(2*h):ℝ)∈Set.Icc 0 1 := by
    constructor
    · positivity
    · have he : σ/(2*h)≤(1:ℝ)/2 := by
        apply (div_le_iff₀ (by positivity : 0<2*h)).mpr
        linarith
      linarith
  have hd : 0<D := lt_of_lt_of_le hh hD
  have hi : |(1/2-(1/2+σ/(2*h)))*D|=σ*D/(2*h) := by
    rw [show (1/2-(1/2+σ/(2*h)))*D= -(σ*D/(2*h)) by ring,
      abs_neg,abs_of_pos (by positivity)]
  rw [hi]
  refine ⟨ht,?_,?_⟩
  · apply (le_div_iff₀ (by positivity : 0<2*h)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0<2*h)).mpr
    nlinarith
end ContinuumRisk

#print axioms ContinuumRisk.branch_coordinates
#print axioms ContinuumRisk.branch_target
#print axioms ContinuumRisk.zero_action_separation
#print axioms ContinuumRisk.nearest_branch
#print axioms ContinuumRisk.target_quantized

#print axioms ContinuumRisk.synchronized_query
