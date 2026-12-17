import JointDegree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace JointDegree
open MeasureTheory Set Polynomial

/-- The actual shear used for the new slicing has determinant one. -/
theorem sensor_shear_det (b : ℝ) : Matrix.det !![(1:ℝ),0;-b,1]=1 := by
  rw [Matrix.det_fin_two_of]
  ring

theorem sensor_shear_inverse (s v b : ℝ) : (v-b*s)+b*s=v := by ring

theorem tilted_sensor_mean (u b a s : ℝ) : (u+b*s)-a*s=u+(b-a)*s := by ring

theorem no_slope_amplification {a b : ℝ} (ha : a∈Icc (0:ℝ) 1)
    (hb : b∈Icc (0:ℝ) 1) : |b-a|≤1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem tilted_hasDeriv (p : ℝ[X]) (u b a s : ℝ) :
    HasDerivAt (fun x => p.eval (u+(b-a)*x))
      (p.derivative.eval (u+(b-a)*s)*(b-a)) s := by
  have h := (p.hasDerivAt (u+(b-a)*s)).comp s
    ((hasDerivAt_const s u).add ((hasDerivAt_id s).const_mul (b-a)))
  simpa only [zero_add,mul_one] using h

theorem tilted_lipschitz (p : ℝ[X]) {u b a : ℝ} {S : Set ℝ}
    (hc : Convex ℝ S) (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1)
    (hs : ∀x∈S,|p.derivative.eval (u+(b-a)*x)|≤1/4)
    {x y : ℝ} (hx : x∈S) (hy : y∈S) :
    |p.eval (u+(b-a)*x)-p.eval (u+(b-a)*y)|≤|x-y|/4 := by
  apply PolynomialReadout.interval_secant hc
    (fun z _ => (tilted_hasDeriv p u b a z).differentiableAt) ?_ hx hy
  intro z hz
  rw [(tilted_hasDeriv p u b a z).deriv,abs_mul]
  have hm := mul_le_mul (hs z hz) (no_slope_amplification ha hb)
    (abs_nonneg (b-a)) (by norm_num : (0:ℝ)≤1/4)
  simpa using hm

/-- Actual two-dimensional slice area, arbitrary holes, arbitrary permitted tilt. -/
theorem tilted_component_area (p0 p1 : ℝ[X]) (S : Set ℝ) (u b a0 a1 E : ℝ)
    (hc : Convex ℝ S) (hb : b∈Icc (0:ℝ) 1)
    (ha0 : a0∈Icc (0:ℝ) 1) (ha1 : a1∈Icc (0:ℝ) 1)
    (hE : 0≤E)
    (hs0 : ∀s∈S,|p0.derivative.eval (u+(b-a0)*s)|≤1/4)
    (hs1 : ∀s∈S,|p1.derivative.eval (u+(b-a1)*s)|≤1/4) :
    (volume.prod volume) {x : ℝ×ℝ | x.1∈S ∧
      |p0.eval (u+(b-a0)*x.1)-x.2|≤E ∧
      |p1.eval (u+(b-a1)*x.1)-(x.2-A2Curvature.F 1 x.1)|≤E}≤
        ENNReal.ofReal (32*E^2) := by
  apply PolynomialReadout.component_area
    (fun s => p0.eval (u+(b-a0)*s)) (fun s => p1.eval (u+(b-a1)*s))
    S 1 E (by norm_num) hE
  · intro x hx y hy
    exact tilted_lipschitz p0 hc ha0 hb hs0 hx hy
  · intro x hx y hy
    exact tilted_lipschitz p1 hc ha1 hb hs1 hx hy

/-- Degree remains <=d-1 even when a=b, or the line coefficient changes sign. -/
theorem tilted_level_degree (p : ℝ[X]) (a b u c : ℝ) {d : ℕ}
    (hp : p.natDegree≤d) :
    (PolynomialReadout.levelPolynomial p (a-b) u c).natDegree≤d-1 :=
  PolynomialReadout.level_degree p (a-b) u c hp

/-- Genuine product-measure carrier integration; no projection measurability assumption. -/
theorem carrier_volume {G : Set (ℝ×(ℝ×ℝ))} {U : Set ℝ} {C : ENNReal}
    (hG : MeasurableSet G) (hU : MeasurableSet U)
    (hsub : ∀x∈G,x.1∈U)
    (hslice : ∀u∈U,(volume.prod volume) (Prod.mk u ⁻¹' G)≤C) :
    (volume.prod (volume.prod volume)) G≤volume U*C := by
  rw [Measure.prod_apply hG]
  calc
    _ ≤ ∫⁻u,U.indicator (fun _ => C) u := by
      apply lintegral_mono
      intro u
      by_cases hu : u∈U
      · simpa [hu] using hslice u hu
      · have hempty : Prod.mk u ⁻¹' G=∅ := by
          apply Set.eq_empty_iff_forall_not_mem.mpr
          intro x hx
          exact hu (hsub (u,x) hx)
        simp [hu,hempty]
    _ = volume U*C := by rw [lintegral_indicator hU]; simp [mul_comm]

theorem carrier_capacity_arithmetic {P d A r ell : ℝ}
    (hp : P≤4*(128*d*(A*r)^2)*ell) : P≤512*d*A^2*r^2*ell := by nlinarith

theorem thin_exponent_at_one_eighth (eta : ℝ) :
    1-(7/8:ℝ)-1/8+eta=eta := by ring

theorem patch_exponent (gamma kappa : ℝ) :
    1-(7/8:ℝ)-gamma+1/4-kappa=3/8-gamma-kappa := by ring

theorem positive_patch_exponent {gamma kappa : ℝ} (h : gamma+kappa<3/8) :
    0<1-(7/8:ℝ)-gamma+1/4-kappa := by linarith

theorem fragmentation_examples :
    (3/8:ℝ)-0=3/8 ∧ (3/8:ℝ)-1/8=1/4 ∧ (3/8:ℝ)-1/4=1/8 := by norm_num

end JointDegree
#print axioms JointDegree.sensor_shear_det
#print axioms JointDegree.sensor_shear_inverse
#print axioms JointDegree.tilted_sensor_mean
#print axioms JointDegree.no_slope_amplification
#print axioms JointDegree.tilted_hasDeriv
#print axioms JointDegree.tilted_lipschitz
#print axioms JointDegree.tilted_component_area
#print axioms JointDegree.tilted_level_degree
#print axioms JointDegree.carrier_volume
#print axioms JointDegree.carrier_capacity_arithmetic
#print axioms JointDegree.thin_exponent_at_one_eighth
#print axioms JointDegree.patch_exponent
#print axioms JointDegree.positive_patch_exponent
#print axioms JointDegree.fragmentation_examples
