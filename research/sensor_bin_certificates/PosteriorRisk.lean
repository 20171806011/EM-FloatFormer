import BinCertificates
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-! Exact, non-discrete probability-measure identities. Their application to
the Gaussian posterior family is written separately, not assumed checked. -/
namespace SensorBins
open MeasureTheory

theorem loss_expansion {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : X→ℝ) (g : ℝ)
    (hT : Integrable T P) (hT2 : Integrable (fun x => (T x)^2) P) :
    (∫ x, (g-T x)^2 ∂P) = g^2-2*g*(∫ x, T x ∂P)+(∫ x, (T x)^2 ∂P) := by
  calc
    _ = ∫ x, (g^2-(2*g)*T x)+(T x)^2 ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by ring)
    _ = _ := by
      have hc : Integrable (fun _ : X => g^2) P := integrable_const _
      have hl : Integrable (fun x => (2*g)*T x) P := hT.const_mul _
      have hadd := integral_add (hc.sub hl) hT2
      have hsub := integral_sub hc hl
      simp only [Pi.sub_apply] at hadd hsub
      rw [hadd,hsub,integral_const_mul]
      simp
      <;> ring

/-- Two independent replicas of an ACTUAL posterior, not grid points. -/
theorem replica_energy {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : X→ℝ)
    (hT : Integrable T P) (hT2 : Integrable (fun x => (T x)^2) P) :
    (∫ x, (∫ y, (T x-T y)^2 ∂P) ∂P) =
      2*((∫ x, (T x)^2 ∂P)-(∫ x, T x ∂P)^2) := by
  calc
    _ = ∫ x, (T x)^2-2*(T x)*(∫ y, T y ∂P)+(∫ y, (T y)^2 ∂P) ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => loss_expansion P T (T x) hT hT2)
    _ = _ := by
      have hc : Integrable (fun _ : X => (∫ y, (T y)^2 ∂P)) P := integrable_const _
      have hl : Integrable (fun x => 2*T x*(∫ y, T y ∂P)) P :=
        (hT.const_mul 2).mul_const _
      have hadd := integral_add (hT2.sub hl) hc
      have hsub := integral_sub hT2 hl
      simp only [Pi.sub_apply] at hadd hsub
      rw [hadd,hsub,integral_mul_const,integral_const_mul]
      simp
      <;> ring

/-- Exact separation of posterior information loss and reader mismatch. -/
theorem exact_reader_decomposition {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : X→ℝ) (g : ℝ)
    (hT : Integrable T P) (hT2 : Integrable (fun x => (T x)^2) P) :
    (∫ x, (g-T x)^2 ∂P) =
      (∫ x, (∫ y, (T x-T y)^2 ∂P) ∂P)/2+(g-(∫ x, T x ∂P))^2 := by
  rw [loss_expansion P T g hT hT2,replica_energy P T hT hT2]
  ring

theorem replica_energy_nonneg {X : Type*} [MeasurableSpace X]
    (P : Measure X) (T : X→ℝ) :
    0≤(∫ x, (∫ y, (T x-T y)^2 ∂P) ∂P) := by
  apply integral_nonneg
  intro x
  exact integral_nonneg (fun y => sq_nonneg _)

theorem optimal_posterior_mean {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (T : X→ℝ) (g : ℝ)
    (hT : Integrable T P) (hT2 : Integrable (fun x => (T x)^2) P) :
    (∫ x, ((∫ y, T y ∂P)-T x)^2 ∂P) ≤ ∫ x, (g-T x)^2 ∂P := by
  rw [exact_reader_decomposition P T g hT hT2,
    exact_reader_decomposition P T (∫ y, T y ∂P) hT hT2]
  nlinarith [sq_nonneg (g-(∫ y, T y ∂P))]

/-- A fixed sensor-bin boundary can separate two genuinely overlapping laws. -/
theorem bin_boundary_geometry {σ η μminus μplus : ℝ}
    (hσ : 0<σ) (hη : 0≤η) (hsmall : η≤σ/32)
    (hm : |μminus+σ/4|≤η) (hp : |μplus-σ/4|≤η) :
    (-σ<μminus ∧ μminus<0) ∧ (0<μplus ∧ μplus<σ) ∧
      |μplus-μminus|≤3*σ := by
  have hm' := abs_le.mp hm
  have hp' := abs_le.mp hp
  refine ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- Strong target separation survives positive-width source boxes. -/
theorem boundary_target_gap {zm zp ρ : ℝ} (hρ : 0≤ρ) (hsmall : ρ≤1/40)
    (hm : |zm-2/5|≤ρ) (hp : |zp-3/5|≤ρ) : 3/20≤|zp-zm| := by
  have hm' := abs_le.mp hm
  have hp' := abs_le.mp hp
  have h := le_abs_self (zp-zm)
  linarith
/-- At a fixed available-information value, two possible mechanisms split
squared loss into state uncertainty, mechanism uncertainty, and reader error.
The mechanism prior/likelihood is a model assumption, not inferred by algebra. -/
theorem two_posterior_decomposition {X : Type*} [MeasurableSpace X]
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (T0 T1 : X→ℝ) (w g : ℝ)
    (h0 : Integrable T0 P0) (h02 : Integrable (fun x => (T0 x)^2) P0)
    (h1 : Integrable T1 P1) (h12 : Integrable (fun x => (T1 x)^2) P1) :
    w*(∫ x, (g-T0 x)^2 ∂P0)+(1-w)*(∫ x, (g-T1 x)^2 ∂P1) =
      w*(∫ x, (∫ y, (T0 x-T0 y)^2 ∂P0) ∂P0)/2+
      (1-w)*(∫ x, (∫ y, (T1 x-T1 y)^2 ∂P1) ∂P1)/2+
      w*(1-w)*((∫ x, T0 x ∂P0)-(∫ x, T1 x ∂P1))^2+
      (g-(w*(∫ x, T0 x ∂P0)+(1-w)*(∫ x, T1 x ∂P1)))^2 := by
  rw [exact_reader_decomposition P0 T0 g h0 h02,
    exact_reader_decomposition P1 T1 g h1 h12]
  ring

/-- Nonnegativity of the mechanism term requires actual probability weights. -/
theorem mechanism_term_nonneg {w m0 m1 : ℝ} (hw : w∈Set.Icc (0:ℝ) 1) :
    0≤w*(1-w)*(m0-m1)^2 := by
  exact mul_nonneg (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)) (sq_nonneg _)

end SensorBins

#print axioms SensorBins.loss_expansion
#print axioms SensorBins.replica_energy
#print axioms SensorBins.exact_reader_decomposition
#print axioms SensorBins.replica_energy_nonneg
#print axioms SensorBins.optimal_posterior_mean
#print axioms SensorBins.bin_boundary_geometry
#print axioms SensorBins.boundary_target_gap

#print axioms SensorBins.two_posterior_decomposition
#print axioms SensorBins.mechanism_term_nonneg
