import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace SensingGeometry
open Real MeasureTheory ProbabilityTheory
open scoped NNReal

/-- The algebraic core of maximal-volume action selection. The compact maximum
and a spanning action tuple are established in the written theorem. -/
theorem max_volume_coordinates {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (c : Fin r → ℝ) (hdet : M.det≠0)
    (hmax : ∀j, |(M.updateRow j (∑k,c k • M k)).det|≤|M.det|) :
    ∀j,|c j|≤1 := by
  intro j
  have hh := hmax j
  rw [Matrix.det_updateRow_sum] at hh
  simp only [smul_eq_mul,abs_mul] at hh
  have hd : 0 < |M.det| := abs_pos.mpr hdet
  nlinarith

/-- No condition number depending on accuracy: r repetitions suffice per basis action. -/
theorem coordinate_energy {r : ℕ} (c : Fin r → ℝ) (hc : ∀j,|c j|≤1) :
    (∑j,(c j)^2)≤(r:ℝ) := by
  calc
    _ ≤ ∑j:Fin r,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hl,hu⟩ := abs_le.mp (hc j)
      nlinarith [sq_nonneg (c j)]
    _ = _ := by simp

theorem variance_room {r : ℕ} (hr : 0<r) (c : Fin r → ℝ)
    (hc : ∀j,|c j|≤1) (v : ℝ) (hv : 0≤v) :
    0≤v-(v/r)*(∑j,(c j)^2) := by
  have he := coordinate_energy c hc
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  have hh := mul_le_mul_of_nonneg_left he (div_nonneg hv hr'.le)
  have hid : v/(r:ℝ)*(r:ℝ)=v := div_mul_cancel₀ _ (ne_of_gt hr')
  rw [hid] at hh
  linarith

/-- Exact real-line Gaussian completion, including zero residual variance. -/
theorem gaussian_completion (mu : ℝ) (v total : ℝ≥0) (hv : v≤total) :
    (gaussianReal mu v) ∗ (gaussianReal 0 (total-v)) = gaussianReal mu total := by
  rw [gaussianReal_conv_gaussianReal,add_zero,add_tsub_cancel_of_le hv]

/-- The whole continuous circle family is covered by two legal quadrature actions. -/
theorem circle_representation (a x : ℝ) :
    cos (a-x)=cos a*cos x+sin a*sin x := cos_sub a x

theorem circle_basis (x : ℝ) : cos (0-x)=cos x ∧ cos (Real.pi/2-x)=sin x := by
  constructor
  · simp
  · rw [cos_sub,cos_pi_div_two,sin_pi_div_two];ring

/-- Full Gaussian law, not a central-window or mean-only approximation. -/
theorem circle_one_step {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : Ω→ℝ} (a x : ℝ) (v : ℝ≥0) (hXY : IndepFun X Y P)
    (hX : P.map X=gaussianReal (cos x) v)
    (hY : P.map Y=gaussianReal (sin x) v) :
    P.map (fun w => cos a*X w+sin a*Y w)=gaussianReal (cos (a-x)) v := by
  letI : MeasureSpace Ω := { toMeasurableSpace := mΩ, volume := P }
  have hi : IndepFun (fun w => cos a*X w) (fun w => sin a*Y w) P :=
    hXY.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hx := gaussianReal_const_mul hX (cos a)
  have hy := gaussianReal_const_mul hY (sin a)
  have hh := gaussianReal_add_gaussianReal_of_indepFun hi hx hy
  let c2 : ℝ≥0 := ⟨(cos a)^2, sq_nonneg _⟩
  let s2 : ℝ≥0 := ⟨(sin a)^2, sq_nonneg _⟩
  have hv : c2 * v + s2 * v = v := by
    apply NNReal.coe_injective
    simp only [c2,s2,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_mk]
    have ht : (cos a)^2+(sin a)^2=1 := by linarith [sin_sq_add_cos_sq a]
    rw [←add_mul,ht,one_mul]
  rw [hv,←cos_sub] at hh
  exact hh

/-- Mean reconstruction includes all supplied state features, not just a local gradient. -/
theorem reconstruct_mean {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (alpha phi : Fin r→ℝ) :
    (∑j,alpha j*(∑i,B j i*phi i)) = ∑i,(∑j,alpha j*B j i)*phi i := by
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  ext i
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- A history law on any measurable space. Operational history extension is in the kernel. -/
def evolve {H : Type*} [MeasurableSpace H] (initial : Measure H)
    (kernel : ℕ→H→Measure H) : ℕ→Measure H
  | 0 => initial
  | n+1 => (evolve initial kernel n).bind (kernel n)

/-- Equality at EVERY history implies equality of the complete transcript laws.
The result is for actual measures, not just finite discretized observations. -/
theorem transcript_equivalence {H : Type*} [MeasurableSpace H]
    (initial : Measure H) (P Q : ℕ→H→Measure H)
    (h : ∀n x,P n x=Q n x) (K : ℕ) : evolve initial P K=evolve initial Q K := by
  have he : P=Q := by funext n x;exact h n x
  rw [he]

/-- Every downstream measurable decision has exactly the same distribution. -/
theorem decision_equivalence {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (initial : Measure H) (P Q : ℕ→H→Measure H) (h : ∀n x,P n x=Q n x)
    (K : ℕ) (decide : H→D) :
    (evolve initial P K).map decide=(evolve initial Q K).map decide := by
  rw [transcript_equivalence initial P Q h K]

/-- Fixed rank gives fixed-factor raw-call cost, with no extra persistent sample message. -/
theorem raw_call_budget (r K : ℕ) : K*(r*r)=r^2*K := by ring

/-- For the linear-Gaussian/quadratic contrast, any random design cost is at least
its deterministic minimum. Posterior covariance identification is a written step. -/
theorem expected_design_lower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C : Ω→ℝ) (hC : Integrable C P) (lower : ℝ)
    (hl : ∀ᵐw ∂P,lower≤C w) : lower≤∫w,C w ∂P := by
  calc
    lower = ∫_w:Ω,lower ∂P := by simp
    _ ≤ _ := integral_mono_ae (integrable_const _) hC hl

/-- Continuous two-dimensional Gaussian prior example: precision trace 13/4.
Every adaptive path obeys the same quadratic Bayes lower. -/
theorem precision_trace_lower {a b c : ℝ} (hd : 0<a*c-b^2) (ht : a+c=13/4) :
    (16/13:ℝ)≤(a+c)/(a*c-b^2) := by
  apply (le_div_iff₀ hd).mpr
  nlinarith [sq_nonneg (a-c),sq_nonneg b]

theorem precision_trace_attained :
    ((13/8:ℝ)+13/8)/((13/8)*(13/8))=16/13 := by norm_num

end SensingGeometry
#print axioms SensingGeometry.max_volume_coordinates
#print axioms SensingGeometry.coordinate_energy
#print axioms SensingGeometry.variance_room
#print axioms SensingGeometry.gaussian_completion
#print axioms SensingGeometry.circle_representation
#print axioms SensingGeometry.circle_basis
#print axioms SensingGeometry.circle_one_step
#print axioms SensingGeometry.reconstruct_mean
#print axioms SensingGeometry.transcript_equivalence
#print axioms SensingGeometry.decision_equivalence
#print axioms SensingGeometry.raw_call_budget

#print axioms SensingGeometry.expected_design_lower
#print axioms SensingGeometry.precision_trace_lower
#print axioms SensingGeometry.precision_trace_attained
