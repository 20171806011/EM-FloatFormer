import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! The pairing is built from ACTUAL measures. No uniform density, positive
minimum component mass, translation, or hole-count premise is used. -/
namespace SensorBins
open MeasureTheory Set
open scoped ENNReal

/-- Restrict a normalized product to any measurable good-pair set.
Both projections are dominated by the original finite measure. -/
theorem normalized_product_marginals {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (G : Set (X×X))
    (hν : ν univ ≠ 0) :
    Measure.map Prod.fst (((ν univ)⁻¹ • ν.prod ν).restrict G) ≤ ν ∧
    Measure.map Prod.snd (((ν univ)⁻¹ • ν.prod ν).restrict G) ≤ ν := by
  have htop : ν univ ≠ ∞ := measure_ne_top ν univ
  have hl := Measure.map_mono
    (Measure.restrict_le_self (μ := (ν univ)⁻¹ • ν.prod ν) (s := G)) measurable_fst
  have hr := Measure.map_mono
    (Measure.restrict_le_self (μ := (ν univ)⁻¹ • ν.prod ν) (s := G)) measurable_snd
  simpa only [Measure.map_smul, Measure.map_fst_prod, Measure.map_snd_prod,
    smul_smul, ENNReal.inv_mul_cancel hν htop, one_smul] using And.intro hl hr

/-- Zero-mass bins produce no pairs; they need not be normalized. -/
theorem zero_bin (G : Set (X×X)) [MeasurableSpace X] :
    ((0 : Measure X).prod 0).restrict G = 0 := by simp

noncomputable def pairWeight {n : ℕ} (w : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G] (i j : Fin n) : ℝ :=
  if G i j then w i*w j/(∑ k, w k) else 0

theorem weight_nonneg {n : ℕ} (w : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G]
    (hw : ∀ i, 0≤w i) (i j : Fin n) : 0≤pairWeight w G i j := by
  have hs : 0≤∑ k, w k := Finset.sum_nonneg (fun k _ => hw k)
  unfold pairWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (hw i) (hw j)) hs
  · exact le_rfl

theorem weight_le_product {n : ℕ} (w : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G]
    (hw : ∀ i, 0≤w i) (i j : Fin n) :
    pairWeight w G i j ≤ w i*w j/(∑ k, w k) := by
  have hs : 0≤∑ k, w k := Finset.sum_nonneg (fun k _ => hw k)
  unfold pairWeight
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (hw i) (hw j)) hs

theorem weight_row {n : ℕ} (w : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G]
    (hw : ∀ i, 0≤w i) (hB : 0<∑ k, w k) (i : Fin n) :
    (∑ j, pairWeight w G i j) ≤ w i := by
  calc
    _ ≤ ∑ j, w i*w j/(∑ k, w k) :=
      Finset.sum_le_sum (fun j _ => weight_le_product w G hw i j)
    _ = w i := by rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp

theorem weight_col {n : ℕ} (w : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G]
    (hw : ∀ i, 0≤w i) (hB : 0<∑ k, w k) (j : Fin n) :
    (∑ i, pairWeight w G i j) ≤ w j := by
  calc
    _ ≤ ∑ i, w i*w j/(∑ k, w k) :=
      Finset.sum_le_sum (fun i _ => weight_le_product w G hw i j)
    _ = w j := by rw [← Finset.sum_div, ← Finset.sum_mul]; field_simp

/-- Bad-neighbour mass, not the count of holes, controls how much pairing survives. -/
theorem weight_mass {n : ℕ} (w : Fin n → ℝ)
    (G : Fin n → Fin n → Prop) [DecidableRel G] (q : ℝ)
    (hw : ∀ i, 0≤w i) (hB : 0<∑ k, w k)
    (hnear : ∀ i, (∑ j, if G i j then 0 else w j)≤q) :
    (∑ k, w k)-q ≤ ∑ i, ∑ j, pairWeight w G i j := by
  have hrow : ∀ i, w i*((∑ k, w k)-q)/(∑ k, w k) ≤
      ∑ j, pairWeight w G i j := by
    intro i
    have hs : (∑ j, if G i j then w j else 0) +
        (∑ j, if G i j then 0 else w j) = ∑ k, w k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> ring
    have hid : (∑ j, pairWeight w G i j) =
        w i*(∑ j, if G i j then w j else 0)/(∑ k, w k) := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      unfold pairWeight
      split_ifs <;> ring
    rw [hid]
    apply div_le_div_of_nonneg_right _ hB.le
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith [hnear i]
  calc
    (∑ k, w k)-q = ∑ i, w i*((∑ k, w k)-q)/(∑ k, w k) := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
      field_simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hrow i)

/-- Even wildly unequal, missing, or zero components are allowed. -/
theorem unequal_components {n : ℕ} (w : Fin n → ℝ) (wmax : ℝ)
    (hw : ∀ i, 0≤w i) (hB : 0<∑ k, w k) (hmax : ∀ i, w i≤wmax) :
    (∑ k, w k)-wmax ≤ ∑ i, ∑ j, pairWeight w (fun i j => i≠j) i j := by
  apply weight_mass w (fun i j => i≠j) wmax hw hB
  intro i
  simpa [eq_comm] using hmax i
end SensorBins

#print axioms SensorBins.normalized_product_marginals
#print axioms SensorBins.zero_bin
#print axioms SensorBins.weight_nonneg
#print axioms SensorBins.weight_le_product
#print axioms SensorBins.weight_row
#print axioms SensorBins.weight_col
#print axioms SensorBins.weight_mass
#print axioms SensorBins.unequal_components
