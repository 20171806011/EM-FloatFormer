import QuadraticCapacity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

namespace PolynomialReadout
open MeasureTheory ProbabilityTheory Polynomial Set
open QuadraticReadout A2Curvature
open scoped NNReal

/-- Every real polynomial is integrable under the actual standard Gaussian. -/
theorem polynomial_integrable (p : ℝ[X]) :
    Integrable (fun z : ℝ => p.eval z) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [Polynomial.eval_monomial] using (normal_pow_integrable n).const_mul a

theorem pdf_weight_integrable {f : ℝ→ℝ} (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun z => gaussianPDFReal 0 1 z * f z) := by
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:ℝ≥0)≠0)] at hf
  have h := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp hf
  simpa [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using h

theorem normal_pdf_derivative (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  unfold gaussianPDFReal
  simp only [sub_zero,NNReal.coe_one,mul_one]
  convert ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹) using 1 <;>
      simp only [Pi.pow_apply,Pi.neg_apply,id_eq] <;> ring

/-- Genuine Gaussian integration by parts for arbitrary polynomial degree. -/
theorem polynomial_stein (p : ℝ[X]) :
    (∫ z : ℝ, z*p.eval z ∂gaussianReal 0 1)=
      ∫ z : ℝ, p.derivative.eval z ∂gaussianReal 0 1 := by
  have hp := pdf_weight_integrable (polynomial_integrable p)
  have hd := pdf_weight_integrable (polynomial_integrable p.derivative)
  have hx := pdf_weight_integrable (polynomial_integrable (X*p))
  simp only [eval_mul,eval_X] at hx
  have hleft : Integrable ((fun z : ℝ => p.eval z)*(fun z => -z*gaussianPDFReal 0 1 z)) := by
    convert hx.neg using 1
    funext z
    simp only [Pi.mul_apply,Pi.neg_apply]
    ring
  have hright : Integrable ((fun z : ℝ => p.derivative.eval z)*gaussianPDFReal 0 1) := by
    convert hd using 1
    funext z
    simp only [Pi.mul_apply]
    ring
  have hprod : Integrable ((fun z : ℝ => p.eval z)*gaussianPDFReal 0 1) := by
    convert hp using 1
    funext z
    simp only [Pi.mul_apply]
    ring
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x => p.hasDerivAt x) normal_pdf_derivative hleft hright hprod
  have hL : (∫ z : ℝ, p.eval z*(-z*gaussianPDFReal 0 1 z)) =
      -(∫ z : ℝ, z*p.eval z ∂gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0),← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp only [smul_eq_mul]; ring)
  have hR : (∫ z : ℝ, p.derivative.eval z*gaussianPDFReal 0 1 z) =
      (∫ z : ℝ, p.derivative.eval z ∂gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp only [smul_eq_mul]; ring)
  rw [hL,hR] at hibp
  linarith

/-- Orthogonal residual for any square-integrable reader with the displayed integrability. -/
theorem gaussian_projection_identity (f : ℝ→ℝ) (A B : ℝ)
    (hf : Integrable f (gaussianReal 0 1))
    (hf2 : Integrable (fun z => (f z)^2) (gaussianReal 0 1))
    (hzf : Integrable (fun z => z*f z) (gaussianReal 0 1))
    (hA : (∫ z, f z ∂gaussianReal 0 1)=A)
    (hB : (∫ z, z*f z ∂gaussianReal 0 1)=B) :
    (∫ z, (f z-A-B*z)^2 ∂gaussianReal 0 1)=
      (∫ z, (f z)^2 ∂gaussianReal 0 1)-A^2-B^2 := by
  have h1 := hf.const_mul (2*A)
  have h2 := hzf.const_mul (2*B)
  have hc : Integrable (fun _ : ℝ => A^2) (gaussianReal 0 1) := integrable_const _
  have h3 : Integrable (fun z : ℝ => (2*A*B)*z) (gaussianReal 0 1) := by
    simpa using (normal_pow_integrable 1).const_mul (2*A*B)
  have h4 := (normal_pow_integrable 2).const_mul (B^2)
  have hs1 := integral_sub hf2 h1
  have hs2 := integral_sub (hf2.sub h1) h2
  have hs3 := integral_add ((hf2.sub h1).sub h2) hc
  have hs4 := integral_add (((hf2.sub h1).sub h2).add hc) h3
  have hs5 := integral_add ((((hf2.sub h1).sub h2).add hc).add h3) h4
  simp only [Pi.add_apply,Pi.sub_apply] at hs1 hs2 hs3 hs4 hs5
  have hlin : (∫ z : ℝ, (2*A*B)*z ∂gaussianReal 0 1)=0 := by
    rw [integral_const_mul]
    simp
  calc
    _ = ∫ z, (f z)^2-(2*A)*f z-(2*B)*(z*f z)+A^2+(2*A*B)*z+B^2*z^2
        ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by ring)
    _ = _ := by
      rw [hs5,hs4,hs3,hs2,hs1,hlin]
      simp only [integral_const_mul,hA,hB,normal_second,integral_id_gaussianReal]
      simp
      <;> ring

theorem gaussian_projection_lower (f : ℝ→ℝ) (A B : ℝ)
    (hf : Integrable f (gaussianReal 0 1))
    (hf2 : Integrable (fun z => (f z)^2) (gaussianReal 0 1))
    (hzf : Integrable (fun z => z*f z) (gaussianReal 0 1))
    (hA : (∫ z, f z ∂gaussianReal 0 1)=A)
    (hB : (∫ z, z*f z ∂gaussianReal 0 1)=B) :
    A^2+B^2≤∫ z, (f z)^2 ∂gaussianReal 0 1 := by
  have hpos : 0≤∫ z, (f z-A-B*z)^2 ∂gaussianReal 0 1 :=
    integral_nonneg (fun z => sq_nonneg _)
  rw [gaussian_projection_identity f A B hf hf2 hzf hA hB] at hpos
  linarith

noncomputable def levelPolynomial (p : ℝ[X]) (a v c : ℝ) : ℝ[X] :=
  p.derivative.comp (C v-C a*X)-C c

theorem level_degree (p : ℝ[X]) (a v c : ℝ) {d : ℕ} (hp : p.natDegree≤d) :
    (levelPolynomial p a v c).natDegree≤d-1 := by
  have hlin : (C v-C a*X : ℝ[X]).natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  have hcomp := (natDegree_comp_le (p:=p.derivative) (q:=C v-C a*X)).trans
    (Nat.mul_le_mul_left _ hlin)
  simp only [mul_one] at hcomp
  have hd := hcomp.trans ((natDegree_derivative_le p).trans (Nat.sub_le_sub_right hp 1))
  exact (natDegree_sub_le _ _).trans (max_le hd (by simp))

theorem level_eval (p : ℝ[X]) (a v c s : ℝ) :
    (levelPolynomial p a v c).eval s=p.derivative.eval (v-a*s)-c := by
  simp [levelPolynomial]

noncomputable def cuts (p0 p1 p2 p3 : ℝ[X]) : Finset ℝ :=
  p0.roots.toFinset ∪ p1.roots.toFinset ∪ p2.roots.toFinset ∪ p3.roots.toFinset

theorem four_root_bound (p0 p1 p2 p3 : ℝ[X]) {n : ℕ}
    (h0 : p0.natDegree≤n) (h1 : p1.natDegree≤n)
    (h2 : p2.natDegree≤n) (h3 : p3.natDegree≤n) :
    (cuts p0 p1 p2 p3).card≤4*n := by
  have hb (p : ℝ[X]) : p.roots.toFinset.card≤p.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' p)
  have hb0 := hb p0
  have hb1 := hb p1
  have hb2 := hb p2
  have hb3 := hb p3
  dsimp [cuts]
  have hu1 := Finset.card_union_le p0.roots.toFinset p1.roots.toFinset
  have hu2 := Finset.card_union_le (p0.roots.toFinset∪p1.roots.toFinset) p2.roots.toFinset
  have hu3 := Finset.card_union_le
    (p0.roots.toFinset∪p1.roots.toFinset∪p2.roots.toFinset) p3.roots.toFinset
  omega

/-- Zero level polynomials are handled separately, not by pretending they have finitely many zeros. -/
theorem zero_or_root (p : ℝ[X]) (s : ℝ) (hs : p.eval s=0) :
    p=0 ∨ s∈p.roots.toFinset := by
  by_cases hp : p=0
  · exact Or.inl hp
  · exact Or.inr (by simpa [Polynomial.IsRoot] using (mem_roots hp).mpr hs)

theorem component_count {d n : ℕ} (hd : 1≤d) (hn : n≤4*(d-1)) :
    n+1≤4*d-3 := by omega

/-- A convex slope-valid component gives the required prediction secants. -/
theorem interval_secant {f : ℝ→ℝ} {S : Set ℝ} (hc : Convex ℝ S)
    (hf : ∀x∈S,DifferentiableAt ℝ f x) (hb : ∀x∈S,|deriv f x|≤1/4)
    {x y : ℝ} (hx : x∈S) (hy : y∈S) : |f x-f y|≤|x-y|/4 := by
  have h := hc.norm_image_sub_le_of_norm_deriv_le hf
    (fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx) hy hx
  simpa only [Real.norm_eq_abs,one_div,mul_comm,mul_inv_rev] using h

/-- The per-component geometry is independent of polynomial degree. -/
theorem component_diameters {f0 f1 : ℝ→ℝ} {δ E s s' z z' : ℝ}
    (hδ : 0≤δ)
    (h0 : |f0 s-f0 s'|≤|s-s'|/4) (h1 : |f1 s-f1 s'|≤|s-s'|/4)
    (e0 : |f0 s-z|≤E) (e1 : |f1 s-(z-F δ s)|≤E)
    (e0' : |f0 s'-z'|≤E) (e1' : |f1 s'-(z'-F δ s')|≤E) :
    |s-s'|≤8*E ∧ |z-z'|≤4*E := by
  have hexp := expanding (x:=s) (y:=s') hδ
  have he0 := abs_sub (f0 s-z) (f0 s'-z')
  have he1 := abs_sub (f1 s-(z-F δ s)) (f1 s'-(z'-F δ s'))
  have ht := abs_sub ((f0 s-z)-(f0 s'-z')) ((f1 s-(z-F δ s))-(f1 s'-(z'-F δ s')))
  have hp := abs_sub (f0 s-f0 s') (f1 s-f1 s')
  have hsum := abs_sub ((f0 s-f0 s')-(f1 s-f1 s'))
    (((f0 s-z)-(f0 s'-z'))-((f1 s-(z-F δ s))-(f1 s'-(z'-F δ s'))))
  have hid : ((f0 s-f0 s')-(f1 s-f1 s'))-
    (((f0 s-z)-(f0 s'-z'))-((f1 s-(z-F δ s))-(f1 s'-(z'-F δ s'))))=F δ s-F δ s' := by ring
  rw [hid] at hsum
  have hs : |s-s'|≤8*E := by linarith
  refine ⟨hs,?_⟩
  have hz := abs_sub_le z (f0 s) z'
  have hz' := abs_sub_le (f0 s) (f0 s') z'
  rw [abs_sub_comm z (f0 s)] at hz
  linarith

/-- Actual two-dimensional area of one slope-valid component, with arbitrary holes. -/
theorem component_area (f0 f1 : ℝ→ℝ) (S : Set ℝ) (δ E : ℝ)
    (hδ : 0≤δ) (hE : 0≤E)
    (h0 : ∀s∈S,∀s'∈S,|f0 s-f0 s'|≤|s-s'|/4)
    (h1 : ∀s∈S,∀s'∈S,|f1 s-f1 s'|≤|s-s'|/4) :
    (volume.prod volume) {x : ℝ×ℝ | x.1∈S ∧
      |f0 x.1-x.2|≤E ∧ |f1 x.1-(x.2-F δ x.1)|≤E}≤
        ENNReal.ofReal (32*E^2) := by
  let G : Set (ℝ×ℝ) := {x | x.1∈S ∧
    |f0 x.1-x.2|≤E ∧ |f1 x.1-(x.2-F δ x.1)|≤E}
  have hd (x y : ℝ×ℝ) (hx : x∈G) (hy : y∈G) :
      |x.1-y.1|≤8*E ∧ |x.2-y.2|≤4*E :=
    component_diameters hδ (h0 x.1 hx.1 y.1 hy.1) (h1 x.1 hx.1 y.1 hy.1)
      hx.2.1 hx.2.2 hy.2.1 hy.2.2
  have hS : volume (Prod.fst '' G)≤ENNReal.ofReal (8*E) := by
    apply (Real.volume_le_diam _).trans
    apply EMetric.diam_le
    rintro s ⟨x,hx,rfl⟩ t ⟨y,hy,rfl⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hd x y hx hy).1
  have hZ : volume (Prod.snd '' G)≤ENNReal.ofReal (4*E) := by
    apply (Real.volume_le_diam _).trans
    apply EMetric.diam_le
    rintro s ⟨x,hx,rfl⟩ t ⟨y,hy,rfl⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hd x y hx hy).2
  have hsub : G⊆(Prod.fst '' G)×ˢ(Prod.snd '' G) := by
    intro x hx
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  calc
    _ ≤ (volume.prod volume) ((Prod.fst '' G)×ˢ(Prod.snd '' G)) := measure_mono hsub
    _ = volume (Prod.fst '' G)*volume (Prod.snd '' G) := Measure.prod_prod _ _
    _ ≤ ENNReal.ofReal (8*E)*ENNReal.ofReal (4*E) := mul_le_mul' hS hZ
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Actual finite-union area; root-complement coverage remains a written step. -/
theorem finite_union_area {J : ℕ} (G : Fin J→Set (ℝ×ℝ)) {E : ℝ}
    (hG : ∀i,(volume.prod volume) (G i)≤ENNReal.ofReal (32*E^2)) :
    (volume.prod volume) (⋃i,G i)≤(J:ENNReal)*ENNReal.ofReal (32*E^2) := by
  apply (measure_iUnion_le G).trans
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Fin J, ENNReal.ofReal (32*E^2) := Finset.sum_le_sum (fun i _ => hG i)
    _ = _ := by simp

/-- Finite root partitions cost a factor linear in d in message capacity. -/
theorem degree_message_count {N J L r : ℝ} (hL : 0<L) (hr : 0<r) (hJ : 0<J)
    (hgood : (3/4:ℝ)≤N*(2048*L*J*r^2)) :
    3/(8192*L*J*r^2)≤N := by
  apply (div_le_iff₀ (by positivity : 0<8192*L*J*r^2)).mpr
  nlinarith

theorem degree_memory_product {N J L r : ℝ} (hL : 0<L)
    (hgood : (3/4:ℝ)≤N*(2048*L*J*r^2)) :
    3/(8192*L)≤N*J*r^2 := by
  apply (div_le_iff₀ (by positivity : 0<8192*L)).mpr
  nlinarith

theorem degree_product_simplified {N L r : ℝ} {d : ℕ}
    (hN : 0≤N) (hL : 0<L)
    (hgood : (3/4:ℝ)≤N*(2048*L*(4*(d:ℝ)-3)*r^2)) :
    3/(32768*L)≤N*(d:ℝ)*r^2 := by
  have h := degree_memory_product hL hgood
  have hp := mul_nonneg hN (sq_nonneg r)
  apply (div_le_iff₀ (by positivity : 0<32768*L)).mpr
  have hh := (div_le_iff₀ (by positivity : 0<8192*L)).mp h
  nlinarith

/-- The quadratic endpoint-slope shortcut fails already for a cubic. -/
theorem cubic_endpoint_counterexample :
    (3*(-(1/4:ℝ))^2-3/16=0) ∧ (3*(1/4:ℝ)^2-3/16=0) ∧
    ((-(1/4:ℝ))^3-(3/16)*(-(1/4:ℝ)))-((1/4:ℝ)^3-(3/16)*(1/4))=1/16 := by
  norm_num

end PolynomialReadout

#print axioms PolynomialReadout.polynomial_integrable
#print axioms PolynomialReadout.pdf_weight_integrable
#print axioms PolynomialReadout.normal_pdf_derivative
#print axioms PolynomialReadout.polynomial_stein
#print axioms PolynomialReadout.gaussian_projection_identity
#print axioms PolynomialReadout.gaussian_projection_lower
#print axioms PolynomialReadout.level_degree
#print axioms PolynomialReadout.level_eval
#print axioms PolynomialReadout.four_root_bound
#print axioms PolynomialReadout.zero_or_root
#print axioms PolynomialReadout.component_count
#print axioms PolynomialReadout.interval_secant
#print axioms PolynomialReadout.component_diameters
#print axioms PolynomialReadout.degree_message_count
#print axioms PolynomialReadout.degree_memory_product
#print axioms PolynomialReadout.cubic_endpoint_counterexample

#print axioms PolynomialReadout.degree_product_simplified

#print axioms PolynomialReadout.component_area
#print axioms PolynomialReadout.finite_union_area
