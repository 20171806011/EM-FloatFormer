import QuadraticGaussian
import Curvature
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

namespace QuadraticReadout
open MeasureTheory Set A2Curvature
open scoped ENNReal

/-- The exact quadratic secant identity removes all cell-shape assumptions. -/
theorem secant_identity (p : Quad) (x y : ℝ) :
    p.eval x-p.eval y=(x-y)*(p.slope x+p.slope y)/2 := by
  dsimp [Quad.eval,Quad.slope]
  ring

theorem secant_bound {p : Quad} {x y K : ℝ}
    (hx : |p.slope x|≤K) (hy : |p.slope y|≤K) :
    |p.eval x-p.eval y|≤K*|x-y| := by
  rw [secant_identity,abs_div,abs_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsum := abs_add_le (p.slope x) (p.slope y)
  have hm := mul_le_mul_of_nonneg_left (show |p.slope x+p.slope y|≤2*K by linarith)
    (abs_nonneg (x-y))
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  nlinarith

/-- Includes zero, equal and arbitrarily close actions. -/
theorem prediction_difference {p : Quad} {a v s s' : ℝ}
    (ha : a∈Icc (0:ℝ) 1)
    (hs : |p.slope (v-a*s)|≤1/4) (hs' : |p.slope (v-a*s')|≤1/4) :
    |p.eval (v-a*s)-p.eval (v-a*s')|≤|s-s'|/4 := by
  have hp := secant_bound hs hs'
  have hid : (v-a*s)-(v-a*s')= -a*(s-s') := by ring
  rw [hid,abs_mul,abs_neg,abs_of_nonneg ha.1] at hp
  have hm := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (s-s'))
  nlinarith

noncomputable def Good (p0 p1 : Quad) (a0 a1 v δ E : ℝ) (x : ℝ×ℝ) : Prop :=
  |p0.eval (v-a0*x.1)-x.2|≤E ∧
  |p1.eval (v-a1*x.1)-(x.2-F δ x.1)|≤E ∧
  |p0.slope (v-a0*x.1)|≤1/4 ∧ |p1.slope (v-a1*x.1)|≤1/4

theorem good_strip {p0 p1 : Quad} {a0 a1 v δ E : ℝ} {x : ℝ×ℝ}
    (hx : Good p0 p1 a0 a1 v δ E x) :
    |p0.eval (v-a0*x.1)-p1.eval (v-a1*x.1)-F δ x.1|≤2*E := by
  have he : p0.eval (v-a0*x.1)-p1.eval (v-a1*x.1)-F δ x.1=
      (p0.eval (v-a0*x.1)-x.2)-(p1.eval (v-a1*x.1)-(x.2-F δ x.1)) := by ring
  rw [he]
  exact (abs_sub _ _).trans (by rcases hx with ⟨h0,h1,_,_⟩; linarith)

/-- Both coordinates of any two genuinely good states are close.
No assumption that the encoder cell, or a slope sublevel set, is an interval. -/
theorem good_diameters {p0 p1 : Quad} {a0 a1 v δ E : ℝ} {x y : ℝ×ℝ}
    (hδ : 0≤δ) (ha0 : a0∈Icc (0:ℝ) 1) (ha1 : a1∈Icc (0:ℝ) 1)
    (hx : Good p0 p1 a0 a1 v δ E x) (hy : Good p0 p1 a0 a1 v δ E y) :
    |x.1-y.1|≤8*E ∧ |x.2-y.2|≤4*E := by
  have hp0 := prediction_difference ha0 hx.2.2.1 hy.2.2.1
  have hp1 := prediction_difference ha1 hx.2.2.2 hy.2.2.2
  have hxstrip := good_strip hx
  have hystrip := good_strip hy
  let U := p0.eval (v-a0*x.1)-p1.eval (v-a1*x.1)-F δ x.1
  let U' := p0.eval (v-a0*y.1)-p1.eval (v-a1*y.1)-F δ y.1
  have hU : |U-U'|≤4*E := (abs_sub _ _).trans (by dsimp [U,U']; linarith)
  have hid : F δ x.1-F δ y.1 =
      (p0.eval (v-a0*x.1)-p0.eval (v-a0*y.1))-
      (p1.eval (v-a1*x.1)-p1.eval (v-a1*y.1))-(U-U') := by dsimp [U,U']; ring
  have hF := expanding (x:=x.1) (y:=y.1) hδ
  have ht := abs_sub (p0.eval (v-a0*x.1)-p0.eval (v-a0*y.1))
    (p1.eval (v-a1*x.1)-p1.eval (v-a1*y.1))
  have ht' := abs_sub
    ((p0.eval (v-a0*x.1)-p0.eval (v-a0*y.1))-
      (p1.eval (v-a1*x.1)-p1.eval (v-a1*y.1))) (U-U')
  have hs : |x.1-y.1|≤8*E := by rw [← hid] at ht'; linarith
  refine ⟨hs,?_⟩
  have hz := abs_sub_le x.2 (p0.eval (v-a0*x.1)) y.2
  have hz' := abs_sub_le (p0.eval (v-a0*x.1)) (p0.eval (v-a0*y.1)) y.2
  rw [abs_sub_comm x.2 (p0.eval (v-a0*x.1))] at hz
  linarith [hx.1,hy.1]

/-- Genuine continuous two-dimensional area, enlarged beyond the actual assigned cell. -/
theorem good_area (p0 p1 : Quad) (a0 a1 v δ E : ℝ)
    (hδ : 0≤δ) (hE : 0≤E)
    (ha0 : a0∈Icc (0:ℝ) 1) (ha1 : a1∈Icc (0:ℝ) 1) :
    (volume.prod volume) {x : ℝ×ℝ | Good p0 p1 a0 a1 v δ E x}≤
      ENNReal.ofReal (32*E^2) := by
  let G : Set (ℝ×ℝ) := {x | Good p0 p1 a0 a1 v δ E x}
  let S : Set ℝ := Prod.fst '' G
  let Z : Set ℝ := Prod.snd '' G
  have hS : volume S≤ENNReal.ofReal (8*E) := by
    apply (Real.volume_le_diam S).trans
    apply EMetric.diam_le
    intro s hs t ht
    rcases hs with ⟨x,hx,rfl⟩
    rcases ht with ⟨y,hy,rfl⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (good_diameters hδ ha0 ha1 hx hy).1
  have hZ : volume Z≤ENNReal.ofReal (4*E) := by
    apply (Real.volume_le_diam Z).trans
    apply EMetric.diam_le
    intro z hz w hw
    rcases hz with ⟨x,hx,rfl⟩
    rcases hw with ⟨y,hy,rfl⟩
    rw [edist_dist,Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (good_diameters hδ ha0 ha1 hx hy).2
  have hsub : G⊆S×ˢ Z := by intro x hx; exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  calc
    _ ≤ (volume.prod volume) (S×ˢ Z) := measure_mono hsub
    _ = volume S*volume Z := Measure.prod_prod S Z
    _ ≤ ENNReal.ofReal (8*E)*ENNReal.ofReal (4*E) := mul_le_mul' hS hZ
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- The v-slices have actual product Lebesgue measure, not a zero-measure axis. -/
theorem good_slab_volume (p0 p1 : Quad) (a0 a1 δ E L : ℝ)
    (hδ : 0≤δ) (hE : 0≤E) (hL : 0≤L)
    (ha0 : a0∈Icc (0:ℝ) 1) (ha1 : a1∈Icc (0:ℝ) 1) :
    ((volume.restrict (Icc (0:ℝ) L)).prod (volume.prod volume))
      {x : ℝ×(ℝ×ℝ) | Good p0 p1 a0 a1 x.1 δ E x.2}≤
      ENNReal.ofReal (32*L*E^2) := by
  have hmeas : MeasurableSet {x : ℝ×(ℝ×ℝ) | Good p0 p1 a0 a1 x.1 δ E x.2} := by
    have h0 : Measurable (fun x : ℝ×(ℝ×ℝ) =>
        |p0.eval (x.1-a0*x.2.1)-x.2.2|) := by
      unfold Quad.eval
      fun_prop
    have h1 : Measurable (fun x : ℝ×(ℝ×ℝ) =>
        |p1.eval (x.1-a1*x.2.1)-(x.2.2-F δ x.2.1)|) := by
      unfold Quad.eval F
      fun_prop
    have h2 : Measurable (fun x : ℝ×(ℝ×ℝ) =>
        |p0.slope (x.1-a0*x.2.1)|) := by
      unfold Quad.slope
      fun_prop
    have h3 : Measurable (fun x : ℝ×(ℝ×ℝ) =>
        |p1.slope (x.1-a1*x.2.1)|) := by
      unfold Quad.slope
      fun_prop
    exact (measurableSet_le h0 measurable_const).inter
      ((measurableSet_le h1 measurable_const).inter
        ((measurableSet_le h2 measurable_const).inter
          (measurableSet_le h3 measurable_const)))
  rw [Measure.prod_apply hmeas]
  calc
    _ ≤ ∫⁻ _v, ENNReal.ofReal (32*E^2) ∂volume.restrict (Icc (0:ℝ) L) := by
      apply lintegral_mono
      intro v
      exact good_area p0 p1 a0 a1 v δ E hδ hE ha0 ha1
    _ = _ := by
      simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Original continuous source density bound on its compact s,v domain. -/
theorem source_density_bound {s v : ℝ} (hs : s≤Real.log 2) (hv : v≤Real.log 2) :
    Real.exp (s+v)≤4 := by
  have hs' := Real.exp_le_exp.mpr hs
  have hv' := Real.exp_le_exp.mpr hv
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hs' hv'
  rw [Real.exp_add]
  have hm := mul_le_mul hs' hv' (Real.exp_pos v).le (by norm_num : (0:ℝ)≤2)
  norm_num at hm
  exact hm

theorem markov_noise_budget {r σ : ℝ} (hr : 0<r) (hσ : 16*r≤σ) :
    16*r^2/σ^2≤(1/16:ℝ) := by
  have hp : 0<σ := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
  have hs := (sq_le_sq₀ (by positivity : 0≤16*r) hp.le).mpr hσ
  nlinarith

theorem good_event_mass {p0 p1 q0 q1 : ℝ}
    (h0 : p0≤1/16) (h1 : p1≤1/16) (h2 : q0≤1/16) (h3 : q1≤1/16) :
    (3/4:ℝ)≤1-(p0+p1+q0+q1) := by linarith

theorem message_capacity_arithmetic {P V L r : ℝ}
    (hV : V≤32*L*(4*r)^2) (hP : P≤4*V) : P≤2048*L*r^2 := by nlinarith

theorem message_count {N L r : ℝ} (hL : 0<L) (hr : 0<r)
    (hgood : (3/4:ℝ)≤N*(2048*L*r^2)) : 3/(8192*L*r^2)≤N := by
  apply (div_le_iff₀ (by positivity : 0<8192*L*r^2)).mpr
  nlinarith
/-- Actual nearest-grid quantizer, including boundary and negative inputs. -/
theorem nearest_quantization (x : ℝ) {Δ : ℝ} (hΔ : 0<Δ) :
    |(⌊x/Δ+1/2⌋ : ℤ)*Δ-x|≤Δ/2 := by
  have hlo := Int.floor_le (x/Δ+1/2)
  have hhi := Int.lt_floor_add_one (x/Δ+1/2)
  have hl := mul_le_mul_of_nonneg_right hlo hΔ.le
  have hh := mul_lt_mul_of_pos_right hhi hΔ
  have hid : (x/Δ)*Δ=x := div_mul_cancel₀ x (ne_of_gt hΔ)
  rw [abs_le]
  constructor <;> nlinarith

/-- Constant readouts attain the upper bound uniformly over every real question. -/
theorem target_from_coordinates {z zq u uq t r : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hz : |zq-z|≤r/4) (hu : |uq-u|≤r/4) :
    |(zq-t*uq)-(z-t*u)|≤r/2 := by
  have hid : (zq-t*uq)-(z-t*u)=(zq-z)-t*(uq-u) := by ring
  rw [hid]
  have htri := abs_sub (zq-z) (t*(uq-u))
  rw [abs_mul,abs_of_nonneg ht.1] at htri
  have hm := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg (uq-u))
  linarith

end QuadraticReadout

#print axioms QuadraticReadout.secant_identity
#print axioms QuadraticReadout.secant_bound
#print axioms QuadraticReadout.prediction_difference
#print axioms QuadraticReadout.good_strip
#print axioms QuadraticReadout.good_diameters
#print axioms QuadraticReadout.good_area
#print axioms QuadraticReadout.good_slab_volume
#print axioms QuadraticReadout.source_density_bound
#print axioms QuadraticReadout.markov_noise_budget
#print axioms QuadraticReadout.good_event_mass
#print axioms QuadraticReadout.message_capacity_arithmetic
#print axioms QuadraticReadout.message_count

#print axioms QuadraticReadout.nearest_quantization
#print axioms QuadraticReadout.target_from_coordinates
