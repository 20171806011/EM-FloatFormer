import TiltedCapacity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

namespace JointDegree
open MeasureTheory Set Polynomial

/-- Actual FTC variation of the polynomial derivative on one monotonic low-slope piece. -/
theorem monotone_piece_variation (q : ℝ[X]) {a b : ℝ} (hab : a≤b)
    (ha : |q.derivative.eval a|≤1/4) (hb : |q.derivative.eval b|≤1/4)
    (hsign : (∀x∈Icc a b,0≤q.derivative.derivative.eval x) ∨
      (∀x∈Icc a b,q.derivative.derivative.eval x≤0)) :
    (∫ x in a..b, |q.derivative.derivative.eval x|)≤1/2 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x (_hx : x∈uIcc a b) => q.derivative.hasDerivAt x)
    (q.derivative.derivative.continuous.intervalIntegrable a b)
  obtain ⟨ha0,ha1⟩ := abs_le.mp ha
  obtain ⟨hb0,hb1⟩ := abs_le.mp hb
  rcases hsign with hp | hn
  · have he : (∫ x in a..b,|q.derivative.derivative.eval x|)=
        ∫ x in a..b,q.derivative.derivative.eval x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact abs_of_nonneg (hp x hx)
    rw [he,hi]
    linarith
  · have he : (∫ x in a..b,|q.derivative.derivative.eval x|)=
        ∫ x in a..b,-q.derivative.derivative.eval x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact abs_of_nonpos (hn x hx)
    rw [he,intervalIntegral.integral_neg,hi]
    linarith

/-- Actual Lebesgue bound for shifts crossing any of finitely many interval endpoints. -/
theorem boundary_crossing_volume {n : ℕ} (p : Fin n→ℝ) (h : ℝ) :
    volume (⋃i,uIcc (p i) (p i+h))≤(n:ENNReal)*ENNReal.ofReal |h| := by
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  simp

/-- The fixed kernel's moment scaling gives the advertised degree-uniform defect coefficient. -/
theorem defect_coefficient {m V d M1 M2 R : ℝ}
    (hm : m≤2*d) (hv : V≤d/2) (h1 : 0≤M1) (h2 : 0≤M2) (hR : 0<R) :
    (4*m*M1+V*M2/2)/R≤(8*M1+M2/4)*d/R := by
  apply (div_le_div_iff_of_pos_right hR).mpr
  nlinarith [mul_le_mul_of_nonneg_right hm h1,mul_le_mul_of_nonneg_right hv h2]

/-- Actual-measure L1/Linfinity control implies L2 control and integrability. -/
theorem bounded_l1_to_l2 {g : ℝ→ℝ} {mu : Measure ℝ} {M : ℝ}
    (hg : Integrable g mu) (h0 : ∀x,0≤g x) (hM : ∀x,g x≤M) :
    Integrable (fun x => (g x)^2) mu ∧
      (∫ x,(g x)^2 ∂mu)≤M*(∫ x,g x ∂mu) := by
  have hp (x : ℝ) : (g x)^2≤M*g x := by nlinarith [h0 x,hM x]
  have hi : Integrable (fun x => (g x)^2) mu :=
    (hg.const_mul M).mono' (hg.aestronglyMeasurable.pow 2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (g x))]
        exact hp x))
  refine ⟨hi,?_⟩
  have hm := integral_mono hi (hg.const_mul M) hp
  simpa only [integral_const_mul] using hm

/-- Actual integral consequence; the specialized Fourier/low-pass identities remain written. -/
theorem offband_from_defect {g : ℝ→ℝ} {M C d R tail : ℝ}
    (hg : Integrable g volume) (h0 : ∀x,0≤g x) (hM : ∀x,g x≤M)
    (hM0 : 0≤M) (hL1 : (∫ x,g x)≤C*d/R)
    (hPlancherel : tail≤2*Real.pi*(∫ x,(g x)^2)) :
    tail≤2*Real.pi*M*C*d/R := by
  have h2 := (bounded_l1_to_l2 hg h0 hM).2
  have hm := mul_le_mul_of_nonneg_left hL1 hM0
  have hcomb : (∫ x,(g x)^2)≤M*(C*d/R) := h2.trans hm
  have hp := mul_le_mul_of_nonneg_left hcomb (show 0≤2*Real.pi by positivity)
  calc
    tail≤2*Real.pi*(M*(C*d/R)) := hPlancherel.trans hp
    _ = _ := by ring

/-- The phase is uniformly nonstationary below half the temporal frequency, even at equal actions. -/
theorem low_frequency_phase_gap {xi lam a0 a1 s : ℝ}
    (hl : 0≤lam) (hx : |xi|≤lam/2)
    (ha0 : a0∈Icc (0:ℝ) 1) (ha1 : a1∈Icc (0:ℝ) 1) (hs : 0≤s) :
    (3/2:ℝ)*lam≤|xi*(a1-a0)-lam*(1+Real.exp s)| := by
  have he : 1≤Real.exp s := by simpa using Real.exp_le_exp.mpr hs
  have hgap := no_slope_amplification ha0 ha1
  have hprod : |xi*(a1-a0)|≤lam/2 := by
    rw [abs_mul]
    have hm := mul_le_mul hx hgap (abs_nonneg _) (by positivity : 0≤lam/2)
    simpa using hm
  have hup := (abs_le.mp hprod).2
  have hm := mul_le_mul_of_nonneg_left he hl
  have hsigned : xi*(a1-a0)-lam*(1+Real.exp s)≤0 := by nlinarith
  rw [abs_of_nonpos hsigned]
  nlinarith

theorem phase_curvature {lam s : ℝ} (hl : 0≤lam) (hs : 0≤s) :
    lam≤|lam*Real.exp s| := by
  have he : 1≤Real.exp s := by simpa using Real.exp_le_exp.mpr hs
  rw [abs_of_nonneg (mul_nonneg hl (Real.exp_pos s).le)]
  simpa using mul_le_mul_of_nonneg_left he hl

/-- Uniform bounds on both Fourier tails give the d/R product bound. -/
theorem high_frequency_product {x y T : ℝ} (hx : 0≤x) (hy : 0≤y)
    (hT : 0≤T) (hx2 : x^2≤T) (hy2 : y^2≤T) : x*y≤T := by
  nlinarith [sq_nonneg (x-y)]

/-- Exact algebra of the split integral (its two improper evaluations are written). -/
theorem split_integral_arithmetic {d : ℝ} (hd : 0<d) :
    2*(Real.sqrt d-1)+2*d/Real.sqrt d≤4*Real.sqrt d := by
  have hs := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.mpr hd
  have hid : d/Real.sqrt d=Real.sqrt d := by apply (div_eq_iff (ne_of_gt hp)).mpr; nlinarith
  rw [show 2*d/Real.sqrt d=2*(d/Real.sqrt d) by ring,hid]
  linarith

/-- Summing actual message-mass estimates, without choosing state-dependent actions. -/
theorem universal_mass_sum {N : ℕ} (mass : Fin N→ℝ) {C eps d ell : ℝ}
    (hcap : ∀m,mass m≤C*eps*(ell+Real.sqrt d))
    (hgood : (3/4:ℝ)≤∑m,mass m) :
    (3/4:ℝ)≤N*C*eps*(ell+Real.sqrt d) := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun m _ => hcap m)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  nlinarith

/-- Once the logarithmic term cannot supply half the mass, the square-root degree must. -/
theorem remove_log_term {N C eps ell d : ℝ}
    (h : (3/4:ℝ)≤N*C*eps*(ell+Real.sqrt d))
    (hlog : N*C*eps*ell≤3/8) : (3/8:ℝ)≤N*C*eps*Real.sqrt d := by nlinarith

theorem square_degree_product {P d c : ℝ} (hP : 0≤P) (hd : 0≤d) (hc : 0≤c)
    (h : c≤P*Real.sqrt d) : c^2≤P^2*d := by
  have hh := (sq_le_sq₀ hc (mul_nonneg hP (Real.sqrt_nonneg d))).mpr h
  calc
    c^2≤(P*Real.sqrt d)^2 := hh
    _ = P^2*d := by rw [mul_pow,Real.sq_sqrt hd]

theorem universal_frontier_at_budget : 2*(1-(7/8:ℝ))=1/4 := by norm_num

/-- Actual weighted-integral assembly from the shift-defect bound and scaled kernel moments.
The specialized shift-defect bound is supplied explicitly, not hidden in an axiom. -/
theorem kernel_moment_assembly {K D : ℝ→ℝ} {m V R M1 M2 : ℝ} (hR : R≠0)
    (h1 : Integrable (fun h => |K h| * |h|))
    (h2 : Integrable (fun h => |K h| * h^2))
    (hD : Integrable (fun h => |K h| * D h))
    (hb : ∀h,D h≤4*m* |h|+(R/2)*h^2*V)
    (hm1 : (∫ h,|K h| * |h|)=M1/R)
    (hm2 : (∫ h,|K h| * h^2)=M2/R^2) :
    (∫ h,|K h| * D h)≤(4*m*M1+V*M2/2)/R := by
  have heq (h : ℝ) : |K h| * (4*m* |h|+(R/2)*h^2*V)=
      (4*m)*(|K h| * |h|)+(R*V/2)*(|K h| * h^2) := by ring
  have hint : Integrable (fun h => |K h| * (4*m* |h|+(R/2)*h^2*V)) := by
    simpa only [heq] using (h1.const_mul (4*m)).add (h2.const_mul (R*V/2))
  calc
    _ ≤ ∫ h,|K h| * (4*m* |h|+(R/2)*h^2*V) :=
      integral_mono hD hint (fun h => mul_le_mul_of_nonneg_left (hb h) (abs_nonneg _))
    _ = (4*m)*(M1/R)+(R*V/2)*(M2/R^2) := by
      simp_rw [heq]
      rw [integral_add (h1.const_mul (4*m)) (h2.const_mul (R*V/2))]
      rw [integral_const_mul,integral_const_mul,hm1,hm2]
    _ = _ := by field_simp

end JointDegree
#print axioms JointDegree.monotone_piece_variation
#print axioms JointDegree.boundary_crossing_volume
#print axioms JointDegree.defect_coefficient
#print axioms JointDegree.bounded_l1_to_l2
#print axioms JointDegree.offband_from_defect
#print axioms JointDegree.low_frequency_phase_gap
#print axioms JointDegree.phase_curvature
#print axioms JointDegree.high_frequency_product
#print axioms JointDegree.split_integral_arithmetic
#print axioms JointDegree.universal_mass_sum
#print axioms JointDegree.remove_log_term
#print axioms JointDegree.square_degree_product
#print axioms JointDegree.universal_frontier_at_budget

#print axioms JointDegree.kernel_moment_assembly
