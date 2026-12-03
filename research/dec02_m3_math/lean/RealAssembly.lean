import Degree
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal

namespace M3Assembly

/-- Coordinates are ((s,z),v), so the last component is the translated fiber. -/
abbrev State := (ℝ × ℝ) × ℝ

def shear (a : ℝ) (x : State) : State := (x.1, x.2 + (-(a*x.1.1)))

theorem shear_preserves_volume (a : ℝ) : MeasurePreserving (shear a) volume volume := by
  apply (MeasurePreserving.id (volume : Measure (ℝ × ℝ))).skew_product
      (g := fun x v ↦ v + (-(a*x.1)))
  · change Measurable (fun x : State ↦ x.2 + (-(a*x.1.1)))
    fun_prop
  · exact ae_of_all _ fun x ↦ (measurePreserving_add_right volume (-(a*x.1))).map_eq

def box (p : State) (h k w : ℝ) : Set State :=
  (Icc p.1.1 (p.1.1+h) ×ˢ Icc p.1.2 (p.1.2+k)) ×ˢ Icc p.2 (p.2+w)

private theorem box_meas (p : State) (h k w : ℝ) : MeasurableSet (box p h k w) :=
  (measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc

theorem shear_box_mass (μ : Measure State) (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (a : ℝ) (p : State) {h k w : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hw : 0 ≤ w) :
    μ.real (shear a ⁻¹' box p h k w) ≤ M*h*k*w := by
  have hs := shear_preserves_volume a
  have hb := box_meas p h k w
  have cap := density _ (hs.measurable hb)
  rw [hs.measure_preimage hb.nullMeasurableSet] at cap
  simp only [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    add_sub_cancel_left] at cap
  have hr := ENNReal.toReal_mono (by finiteness) cap
  simpa [box, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal, hM, hh, hk, hw,
    mul_assoc] using hr

/-- Markov on the joint loss of three tests. Below the threshold every individual
nonnegative loss lies below that threshold as well. -/
theorem retained_mass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (risk : Ω → ℝ) (hm : Measurable risk) (hi : Integrable risk μ)
    (hn : ∀ x, 0 ≤ risk x) {r : ℝ} (hr : 0 < r) (budget : ∫ x, risk x ∂μ ≤ 3*r^2) :
    (7/8 : ℝ) ≤ μ.real {x | risk x < 24*r^2} := by
  have bad := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi (24*r^2)).trans budget
  have hbad : μ.real {x | 24*r^2 ≤ risk x} ≤ 1/8 := by
    apply le_of_mul_le_mul_left (a := 24*r^2) _ (by positivity)
    linarith
  have hs : {x | risk x < 24*r^2} = {x | 24*r^2 ≤ risk x}ᶜ := by ext; simp
  rw [hs, probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)]
  linarith

/-- A source-density bound and a cover by finitely many sheared boxes.
The boxes can overlap, be empty of retained states, or use different shears. -/
theorem mass_from_cover (μ : Measure State) [IsProbabilityMeasure μ]
    (M : ℝ) (hM : 0 ≤ M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    {N : ℕ} (count : Fin N → ℕ) (a : Fin N → ℝ) (p : (i : Fin N) → Fin (count i) → State)
    {h k w : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hw : 0 ≤ w) {S : Set State}
    (cover : S ⊆ ⋃ i, ⋃ j, shear (a i) ⁻¹' box (p i j) h k w) {B : ℝ}
    (capacity : ∀ i, (count i : ℝ) ≤ B) :
    μ.real S ≤ N*(B*(M*h*k*w)) := by
  have cell (i : Fin N) :
      μ.real (⋃ j, shear (a i) ⁻¹' box (p i j) h k w) ≤ B*(M*h*k*w) := by
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _j : Fin (count i), M*h*k*w := Finset.sum_le_sum fun j _ ↦
        shear_box_mass μ M hM density (a i) (p i j) hh hk hw
      _ = (count i : ℝ)*(M*h*k*w) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (capacity i) (by positivity)
  apply (measureReal_mono cover).trans
  apply (measureReal_iUnion_fintype_le _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ cell i)

/-- The natural-number walk/degree hypotheses are those of the finite band theorem.
Here they imply the real seventh-root estimate used in the box sum. -/
theorem band_real (e E I J D n A C K T : ℕ) (he : 0 < e) (hij : 0 < min I J)
    (walk : e^6 ≤ C*n*D*(I*J)^4) (degrees : D*min I J ≤ 2*K*e)
    (hI : I ≤ A) (hJ : J ≤ A) (sel : E ≤ K*e) (far : E ≤ T*n) :
    (E : ℝ) ≤ (2*(C:ℝ)*K^6*T^2*n^3)^((7:ℝ)⁻¹) * A := by
  have hp := M3Degree.band_power e E I J D n A C K T he hij walk degrees hI hJ sel far
  let c : ℝ := 2*(C:ℝ)*K^6*T^2*n^3
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he' : (E:ℝ)^7 ≤ c*(A:ℝ)^7 := by dsimp [c]; exact_mod_cast hp
  have root := Real.rpow_le_rpow (by positivity) he' (by positivity : 0 ≤ (7:ℝ)⁻¹)
  rw [Real.mul_rpow hc (by positivity)] at root
  have seventh (x : ℝ) (hx : 0 ≤ x) : (x^7)^((7:ℝ)⁻¹) = x :=
    Real.pow_rpow_inv_natCast (n := 7) hx (by decide)
  rw [seventh _ (Nat.cast_nonneg E), seventh _ (Nat.cast_nonneg A)] at root
  exact root

/-- Triple assembly in explicit finite-scale form. Each message has a finite
height-band incidence budget. The scale factor is the one supplied by band_real. -/
theorem triple_lower (μ : Measure State) [IsProbabilityMeasure μ]
    (M h k σ r : ℝ) (hM : 0 ≤ M) (hh : 0 ≤ h) (hk : 0 ≤ k) (hw : 0 ≤ σ) (hr : 0 < r)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    (risk : State → ℝ) (hm : Measurable risk) (hi : Integrable risk μ)
    (hn : ∀ x, 0 ≤ risk x) (budget : ∫ x, risk x ∂μ ≤ 3*r^2)
    {N bands : ℕ} (count : Fin N → ℕ) (a : Fin N → ℝ)
    (p : (i : Fin N) → Fin (count i) → State)
    (cover : {x | risk x < 24*r^2} ⊆ ⋃ i, ⋃ j, shear (a i) ⁻¹' box (p i j) h k σ)
    (E A : Fin N → Fin bands → ℕ) (V c : ℝ) (hc : 0 ≤ c)
    (counted : ∀ i, count i ≤ ∑ q, E i q)
    (band : ∀ i q, (E i q : ℝ) ≤ c^((7:ℝ)⁻¹) * A i q)
    (vertices : ∀ i, (∑ q, (A i q : ℝ)) ≤ V)
    (pos : 0 < (c^((7:ℝ)⁻¹)*V)*(M*h*k*σ)) :
    (7/8 : ℝ) / ((c^((7:ℝ)⁻¹)*V)*(M*h*k*σ)) ≤ N := by
  apply (div_le_iff₀ pos).mpr
  apply (retained_mass μ risk hm hi hn hr budget).trans
  apply mass_from_cover μ M hM density count a p hh hk hw cover
  intro i
  calc
    (count i : ℝ) ≤ ∑ q, (E i q : ℝ) := by exact_mod_cast counted i
    _ ≤ ∑ q, c^((7:ℝ)⁻¹)*(A i q : ℝ) := Finset.sum_le_sum fun q _ ↦ band i q
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (vertices i) (Real.rpow_nonneg hc _)

/-- Uniform-grid assembly with the rectangle count from the sublevel estimate.
The retained mass and occupied-rectangle estimate are explicit parameters. -/
theorem grid_lower (μ : Measure State) [IsProbabilityMeasure μ]
    (M h k σ H C ρ : ℝ) (hM : 0 ≤ M) (hh : 0 < h) (hk : 0 < k)
    (hw : 0 < σ) (hH : 0 < H) (hC : 0 < C) (hD : 0 < M)
    (density : ∀ S, MeasurableSet S → μ S ≤ ENNReal.ofReal M * volume S)
    {N : ℕ} (count : Fin N → ℕ) (a : Fin N → ℝ) (p : (i : Fin N) → Fin (count i) → State)
    {S : Set State} (mass : ρ ≤ μ.real S)
    (cover : S ⊆ ⋃ i, ⋃ j, shear (a i) ⁻¹' box (p i j) h k σ)
    (occupied : ∀ i, (count i : ℝ) ≤ C/(σ*Real.sqrt H)) :
    ρ*Real.sqrt H/(C*M*h*k) ≤ N := by
  have h := mass.trans (mass_from_cover μ M hM density count a p hh.le hk.le hw.le cover occupied)
  have hs : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH
  field_simp at h ⊢
  nlinarith [mul_pos hw hs]

#print axioms shear_preserves_volume
#print axioms shear_box_mass
#print axioms retained_mass
#print axioms mass_from_cover
#print axioms band_real
#print axioms triple_lower
#print axioms grid_lower
end M3Assembly
