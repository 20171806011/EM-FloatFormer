import Curvature
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

namespace ContinuumRisk
open A2Curvature ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

/-- Both endpoint readers use exactly the same observed y in the proof coupling. -/
theorem endpoint_band {f₀ f₁ z s E : ℝ}
    (h₀ : |f₀-z|≤E) (h₁ : |f₁-target 1 1 s z|≤E) :
    |F 1 s-(f₀-f₁)|≤2*E := by
  have hi : F 1 s-(f₀-f₁)=(f₁-target 1 1 s z)-(f₀-z) := by
    unfold target
    ring
  rw [hi]
  exact (abs_sub _ _).trans (by linarith)

/-- The true curved target, not a replacement linear source. -/
theorem endpoint_slice {s s' z z' f₀ f₁ E : ℝ}
    (h₀ : |f₀-z|≤E) (h₁ : |f₁-target 1 1 s z|≤E)
    (h₀' : |f₀-z'|≤E) (h₁' : |f₁-target 1 1 s' z'|≤E) :
    |s'-s|≤4*E ∧ |z'-z|≤2*E := by
  have hs:=endpoint_band h₀ h₁
  have hs':=endpoint_band h₀' h₁'
  have hF : |F 1 s'-F 1 s|≤4*E := by
    calc
      _ ≤ |F 1 s'-(f₀-f₁)|+|(f₀-f₁)-F 1 s| := abs_sub_le _ _ _
      _ ≤ 4*E := by rw [abs_sub_comm (f₀-f₁)]; linarith
  refine ⟨(expanding (show (0:ℝ)≤1 by norm_num)).trans hF,?_⟩
  calc
    _ ≤ |z'-f₀|+|f₀-z| := abs_sub_le _ _ _
    _ ≤ 2*E := by rw [abs_sub_comm z']; linarith

/-- Reused Gaussian reflection kernel: the bounded nuisance domain may be enlarged. -/
theorem nuisance_reflection (y v a s : ℝ) (ν : ℝ≥0) :
    gaussianPDFReal (v-a*s) ν y=gaussianPDFReal (y+a*s) ν v := by
  have he : (y-(v-a*s))^2=(v-(y+a*s))^2 := by ring
  simp only [gaussianPDFReal,he]

theorem nuisance_integral (y a s : ℝ) (ν : ℝ≥0) (hν : ν≠0) :
    (∫⁻ v : ℝ, ENNReal.ofReal (gaussianPDFReal (v-a*s) ν y))=1 := by
  simp_rw [nuisance_reflection]
  exact lintegral_gaussianPDFReal_eq_one (y+a*s) hν

theorem bounded_observation {v s a Z σ L : ℝ}
    (hv : v∈Set.Icc (0:ℝ) L) (hs : s∈Set.Icc (0:ℝ) L)
    (ha : a∈Set.Icc (0:ℝ) 1) (hσ : 0≤σ) (hZ : |Z|≤4) :
    v-a*s+σ*Z∈Set.Icc (-L-4*σ) (L+4*σ) := by
  have hp : 0≤a*s := mul_nonneg ha.1 hs.1
  have hup : a*s≤L := (mul_le_mul_of_nonneg_right ha.2 hs.1).trans (by simpa using hs.2)
  have hn:=abs_le.mp hZ
  constructor <;> nlinarith [hv.1,hv.2,hn.1,hn.2]

/-- Exact algebra for the good-mass/message-volume bound in the written theorem. -/
theorem shared_action_count {N r L σ good : ℝ}
    (hgood : 13/16≤good)
    (hcover : good≤N*(512*(2*L+8*σ)*r^2)) :
    (13:ℝ)≤8192*N*(2*L+8*σ)*r^2 := by nlinarith

/-- A common-observation submeasure handles endpoint actions within C sigma. -/
theorem overlap_good_mass {κ mass bad₀ bad₁ good E r : ℝ}
    (hmass : mass=κ) (hb₀ : bad₀≤r^2/E^2) (hb₁ : bad₁≤r^2/E^2)
    (hg : mass-bad₀-bad₁≤good) (hE : E^2=16*r^2/κ)
    (hκ : 0<κ) (hr : 0<r) : 7*κ/8≤good := by
  have hratio : r^2/E^2=κ/16 := by rw [hE]; field_simp <;> ring
  rw [hratio] at hb₀ hb₁
  nlinarith
/-- Message-dependent endpoint actions induce this mean gap at the actual state. -/
theorem action_mean_distance {s v a₀ a₁ L C σ : ℝ}
    (hs : s∈Set.Icc (0:ℝ) L) (hC : 0≤C) (hσ : 0≤σ)
    (ha : |a₁-a₀|≤C*σ) :
    |sensor a₁ s v-sensor a₀ s v|≤L*C*σ := by
  have hi : sensor a₁ s v-sensor a₀ s v= -(a₁-a₀)*s := by unfold sensor; ring
  rw [hi,abs_mul,abs_neg,abs_of_nonneg hs.1]
  calc
    _ ≤ (C*σ)*L := mul_le_mul ha hs.2 hs.1 (by positivity)
    _ = _ := by ring

/-- The same argument quantifies the mass of messages with a small endpoint spread. -/
theorem small_spread_mass_budget {N J κ p E r good : ℝ}
    (hN : 0≤N) (hJ : 0≤J) (hκ : 0<κ) (hp : 0<p)
    (hgood : 7*κ*p/8≤good) (hcover : good≤32*N*J*E^2)
    (hE : E^2=16*r^2/(κ*p)) :
    7*κ^2*p^2≤4096*N*J*r^2 := by
  have hh := hgood.trans hcover
  rw [hE] at hh
  have hm := mul_le_mul_of_nonneg_right hh (show 0≤κ*p by positivity)
  have he : (32*N*J*(16*r^2/(κ*p)))*(κ*p)=512*N*J*r^2 := by
    field_simp <;> ring
  rw [he] at hm
  nlinarith
end ContinuumRisk

#print axioms ContinuumRisk.endpoint_band
#print axioms ContinuumRisk.endpoint_slice
#print axioms ContinuumRisk.nuisance_reflection
#print axioms ContinuumRisk.nuisance_integral
#print axioms ContinuumRisk.bounded_observation
#print axioms ContinuumRisk.shared_action_count
#print axioms ContinuumRisk.overlap_good_mass

#print axioms ContinuumRisk.action_mean_distance
#print axioms ContinuumRisk.small_spread_mass_budget
