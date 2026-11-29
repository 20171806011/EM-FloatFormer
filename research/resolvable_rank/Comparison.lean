import GaussianProbe
import Geometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ResolvableComparison
open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Actual equal-variance Gaussian log density ratio on the entire real line. -/
theorem gaussian_log_ratio (a b y : ℝ) (v : ℝ≥0) (hv : 0<v) :
    log (gaussianPDFReal a v y / gaussianPDFReal b v y) =
      ((a-b)/(v:ℝ))*y+(b^2-a^2)/(2*(v:ℝ)) := by
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hc : (sqrt (2*Real.pi*(v:ℝ)))⁻¹≠0 := by positivity
  rw [log_div (ne_of_gt (gaussianPDFReal_pos a v y (ne_of_gt hv)))
    (ne_of_gt (gaussianPDFReal_pos b v y (ne_of_gt hv)))]
  simp only [gaussianPDFReal,log_mul hc (ne_of_gt (exp_pos _)),log_exp]
  field_simp
  <;> ring

/-- The one-step relative entropy integral, rather than only a bound on means. -/
theorem gaussian_relative_entropy (a b : ℝ) (v : ℝ≥0) (hv : 0<v) :
    (∫y:ℝ,log (gaussianPDFReal a v y / gaussianPDFReal b v y) ∂gaussianReal a v)
      =(a-b)^2/(2*(v:ℝ)) := by
  have hi : Integrable (fun y:ℝ => y) (gaussianReal a v) := by
    simpa using (memLp_id_gaussianReal (μ:=a) (v:=v) 1).integrable (by norm_num)
  simp_rw [gaussian_log_ratio a b _ v hv]
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul]
  simp only [integral_id_gaussianReal,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul]
  have hv' : (v:ℝ)≠0 := by exact_mod_cast ne_of_gt hv
  field_simp
  <;> ring

theorem one_step_kl_bound {a b e : ℝ} (he : 0≤e) (hab : |a-b|≤e)
    (v : ℝ≥0) (hv : 0<v) :
    (∫y:ℝ,log (gaussianPDFReal a v y / gaussianPDFReal b v y) ∂gaussianReal a v)
      ≤e^2/(2*(v:ℝ)) := by
  rw [gaussian_relative_entropy a b v hv]
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<2*(v:ℝ))).mpr
  obtain ⟨hl,hu⟩ := abs_le.mp hab
  nlinarith

def overlap (a b : ℝ) (v : ℝ≥0) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (sqrt (gaussianPDFReal a v y * gaussianPDFReal b v y))

/-- Integral of the full Gaussian square-root densities, not a discretized kernel. -/
theorem overlap_integral (a b : ℝ) (v : ℝ≥0) (hv : v≠0) :
    (∫⁻y:ℝ,overlap a b v y)=ENNReal.ofReal (exp (-(a-b)^2/(8*(v:ℝ)))) := by
  have hi : Integrable (fun y:ℝ => sqrt (gaussianPDFReal a v y*gaussianPDFReal b v y)) := by
    simp_rw [ProbeGaussian.gaussian_affinity_density a b _ v hv]
    exact (integrable_gaussianPDFReal ((a+b)/2) v).const_mul _
  unfold overlap
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y => sqrt_nonneg _))]
  rw [ProbeGaussian.gaussian_affinity_integral a b v hv]

/-- Recursive nonnegative affinity integral over actual real-valued observation histories. -/
def historyAffinity (m0 m1 : List ℝ→ℝ) (v : ℝ≥0) : ℕ→List ℝ→ℝ≥0∞
  | 0,_ => 1
  | n+1,h => ∫⁻y:ℝ,overlap (m0 h) (m1 h) v y * historyAffinity m0 m1 v n (y::h)

theorem overlap_floor {a b e : ℝ} (he : 0≤e) (hab : |a-b|≤e)
    (v : ℝ≥0) (hv : 0<v) :
    ENNReal.ofReal (exp (-e^2/(8*(v:ℝ)))) ≤ ∫⁻y:ℝ,overlap a b v y := by
  rw [overlap_integral a b v (ne_of_gt hv)]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hs : (a-b)^2≤e^2 := by obtain ⟨hl,hu⟩ := abs_le.mp hab;nlinarith
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<8*(v:ℝ))).mpr
  linarith

/-- All real histories, arbitrary history-dependent means. The measurability/Tonelli
identification with a policy transcript's density is explicitly written in PROOF.md. -/
theorem real_history_affinity_lower (m0 m1 : List ℝ→ℝ) (e : ℝ) (he : 0≤e)
    (herr : ∀h,|m0 h-m1 h|≤e) (v : ℝ≥0) (hv : 0<v) (K : ℕ) (h : List ℝ) :
    (ENNReal.ofReal (exp (-e^2/(8*(v:ℝ)))))^K≤historyAffinity m0 m1 v K h := by
  induction K generalizing h with
  | zero => simp [historyAffinity]
  | succ K ih =>
    let c := ENNReal.ofReal (exp (-e^2/(8*(v:ℝ))))
    calc
      c^(K+1)=c*c^K := by rw [pow_succ];ring
      _ ≤ (∫⁻y:ℝ,overlap (m0 h) (m1 h) v y)*c^K :=
        mul_le_mul_right' (overlap_floor he (herr h) v hv) _
      _ = ∫⁻y:ℝ,overlap (m0 h) (m1 h) v y*c^K := by
        symm
        apply lintegral_mul_const'
        simp [c]
      _ ≤ historyAffinity m0 m1 v (K+1) h := by
        apply lintegral_mono
        intro y
        exact mul_le_mul_left' (ih (y::h)) _

/-- Hellinger-to-TV scalar conclusion after the density Cauchy--Schwarz inequality.
The hypothesis is identified with actual transcript affinity in the written proof. -/
theorem affinity_tv_bridge {A tv z : ℝ} (hz : 0≤z) (htv : 0≤tv)
    (hA : exp (-z/2)≤A) (hCS : tv^2+A^2≤1) : tv≤sqrt z := by
  have he : (exp (-z/2))^2=exp (-z) := by rw [pow_two,←exp_add];congr 1;ring
  have hA0 : 0≤A := (exp_pos _).le.trans hA
  have hs : exp (-z)≤A^2 := by rw [←he];nlinarith [exp_pos (-z/2)]
  have hl := add_one_le_exp (-z)
  have hzsqrt := sq_sqrt hz
  have hsn := sqrt_nonneg z
  nlinarith

/-- The conditional KL chain rule's arithmetic consequence, without an iid assumption. -/
theorem kl_accumulation (D : ℕ→ℝ) (c : ℝ) (h0 : D 0=0)
    (hs : ∀n,D (n+1)≤D n+c) (K : ℕ) : D K≤K*c := by
  induction K with
  | zero => simpa using h0.le
  | succ K ih =>
    have hh := hs K
    push_cast
    nlinarith

/-- The L=d^2 K physical comparison must pay d in total variation. -/
theorem two_comparison_budget {tv first second K d e nu : ℝ}
    (htri : tv≤first+second)
    (hfirst : first≤sqrt K*e/(2*nu))
    (hsecond : second≤d*sqrt K*e/(2*nu)) :
    tv≤(1+d)*sqrt K*e/(2*nu) := by
  calc
    tv ≤ first+second := htri
    _ ≤ sqrt K*e/(2*nu)+d*sqrt K*e/(2*nu) := add_le_add hfirst hsecond
    _ = _ := by ring

/-- Direct physical replay reaches the same error budget. No derivatives of the
unknown state are measured for free: errors at the actual legal basis probes enter. -/
theorem replay_mean_error {r : ℕ} (c ef eg : Fin r→ℝ) (target approx e : ℝ)
    (he : 0≤e) (hc : ∀j,|c j|≤1) (hb : ∀j,|ef j-eg j|≤e)
    (ha : |target-approx|≤e) (hrep : ∑j,c j*eg j=approx) :
    |(∑j,c j*ef j)-target|≤((r:ℝ)+1)*e := by
  have hsplit : (∑j,c j*ef j)-target=(∑j,c j*(ef j-eg j))+(approx-target) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,hrep]
    ring
  rw [hsplit]
  calc
    _ ≤ |∑j,c j*(ef j-eg j)|+|approx-target| := abs_add_le _ _
    _ ≤ (∑j,|c j*(ef j-eg j)|)+e := by
      apply add_le_add (Finset.abs_sum_le_sum_abs _ _)
      simpa [abs_sub_comm] using ha
    _ ≤ (∑j:Fin r,e)+e := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact (mul_le_mul (hc j) (hb j) (abs_nonneg _) (by norm_num)).trans (by simp)
    _ = _ := by simp;ring

/-- The target risk budget cannot silently double. -/
theorem risk_budget {adaptive preselected eta : ℝ}
    (ha : adaptive≤eta/2) (hcomparison : preselected≤adaptive+eta/2) :
    preselected≤eta := by linarith

/-- A concrete arithmetic witness that using K in place of d^2 K is unsafe.
The Gaussian sample-mean/Chebyshev specialization is given in REGRESSIONS.md. -/
theorem missing_length_counter :
    1-2/(10000*(1/20:ℝ)^2)=23/25 ∧ (1/20:ℝ)<23/25 := by norm_num

end ResolvableComparison

#print axioms ResolvableComparison.gaussian_log_ratio
#print axioms ResolvableComparison.gaussian_relative_entropy
#print axioms ResolvableComparison.one_step_kl_bound
#print axioms ResolvableComparison.overlap_integral
#print axioms ResolvableComparison.overlap_floor
#print axioms ResolvableComparison.real_history_affinity_lower
#print axioms ResolvableComparison.affinity_tv_bridge
#print axioms ResolvableComparison.kl_accumulation
#print axioms ResolvableComparison.two_comparison_budget
#print axioms ResolvableComparison.replay_mean_error
#print axioms ResolvableComparison.risk_budget
#print axioms ResolvableComparison.missing_length_counter
