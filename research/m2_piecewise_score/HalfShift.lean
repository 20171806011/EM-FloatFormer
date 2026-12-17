import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace M2HalfShift
open MeasureTheory Set
noncomputable section

def exchange (a h x : ℝ) : ℝ :=
  if x ≤ a+h then x+h else x-h

theorem measurable_exchange (a h : ℝ) : Measurable (exchange a h) := by
  unfold exchange
  exact Measurable.ite measurableSet_Iic (measurable_id.add_const h) (measurable_id.sub_const h)

theorem plus_preimage (a h : ℝ) :
    (fun x : ℝ => x+h) ⁻¹' Ioc (a+h) (a+2*h) = Ioc a (a+h) := by
  ext x
  change (a+h < x+h ∧ x+h ≤ a+2*h) ↔ (a < x ∧ x ≤ a+h)
  constructor <;> (intro hx; constructor <;> linarith [hx.1,hx.2])

theorem minus_preimage (a h : ℝ) :
    (fun x : ℝ => x-h) ⁻¹' Ioc a (a+h) = Ioc (a+h) (a+2*h) := by
  ext x
  change (a < x-h ∧ x-h ≤ a+h) ↔ (a+h < x ∧ x ≤ a+2*h)
  constructor <;> (intro hx; constructor <;> linarith [hx.1,hx.2])

/-- A physical change of query depending on one observed message may only be
used when each marginal distribution is preserved. This is actual Lebesgue
measure preservation, including intervals of length zero. -/
theorem exchange_preserves (a h : ℝ) (hh : 0 ≤ h) :
    MeasurePreserving (exchange a h) (volume.restrict (Ioc a (a+2*h)))
      (volume.restrict (Ioc a (a+2*h))) := by
  let left := Ioc a (a+h)
  let right := Ioc (a+h) (a+2*h)
  have hl : MeasurableSet left := measurableSet_Ioc
  have hr : MeasurableSet right := measurableSet_Ioc
  have u : left ∪ right = Ioc a (a+2*h) := Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)
  have dj : Disjoint left right := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    exact (not_lt_of_ge hx.2) hx'.1
  have hp : MeasurePreserving (fun x : ℝ => x+h) volume volume :=
    measurePreserving_add_right volume h
  have hm : MeasurePreserving (fun x : ℝ => x-h) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
  have hp' := hp.restrict_preimage hr
  have hm' := hm.restrict_preimage hl
  change MeasurePreserving (fun x : ℝ => x+h)
    (volume.restrict ((fun x : ℝ => x+h) ⁻¹' Ioc (a+h) (a+2*h)))
    (volume.restrict right) at hp'
  change MeasurePreserving (fun x : ℝ => x-h)
    (volume.restrict ((fun x : ℝ => x-h) ⁻¹' Ioc a (a+h)))
    (volume.restrict left) at hm'
  rw [plus_preimage] at hp'
  rw [minus_preimage] at hm'
  have he := measurable_exchange a h
  have hleft : MeasurePreserving (exchange a h) (volume.restrict left) (volume.restrict right) := by
    refine hp'.congr he ?_
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict left, x+h = exchange a h x
    rw [ae_restrict_iff' hl]
    exact ae_of_all _ fun x (hx : x ∈ left) => (ite_eq_left hx.2).symm
  have hright : MeasurePreserving (exchange a h) (volume.restrict right) (volume.restrict left) := by
    refine hm'.congr he ?_
    change ∀ᵐ x ∂(volume : Measure ℝ).restrict right, x-h = exchange a h x
    rw [ae_restrict_iff' hr]
    exact ae_of_all _ fun x (hx : x ∈ right) => (ite_eq_right (not_le.mpr hx.1)).symm
  refine ⟨he, ?_⟩
  rw [← u, Measure.restrict_union dj hr, Measure.map_add _ _ he,
    hleft.map_eq, hright.map_eq, add_comm]

/-- Gluing through a finite sum of segment measures does not alter the marginal. -/
theorem partition_marginal {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    {f : ℝ → ℝ} (hf : Measurable f)
    (byPiece : ∀ j ∈ s, MeasurePreserving f (μ j) (μ j)) :
    MeasurePreserving f (∑ j ∈ s, μ j) (∑ j ∈ s, μ j) := by
  classical
  refine ⟨hf, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Measure.map_add _ _ hf,
      (byPiece j (Finset.mem_insert_self j s)).map_eq]
    rw [ih (fun k hk => byPiece k (Finset.mem_insert_of_mem hk))]

/-- Distinct but coupled questions see a relative action gap, not just an
absolute one. This is the stronger collision parameter used in the proof. -/
theorem relative_gap (a h x k c : ℝ) (hh : 0 ≤ h) :
    |exchange a h x-x| = h ∧
    |(c+k*exchange a h x)-(c+k*x)| = |k| *h := by
  unfold exchange
  split <;> constructor
  · rw [show x+h-x=h by ring, abs_of_nonneg hh]
  · rw [show c+k*(x+h)-(c+k*x)=k*h by ring, abs_mul, abs_of_nonneg hh]
  · rw [show x-h-x=(-h) by ring, abs_neg, abs_of_nonneg hh]
  · rw [show c+k*(x-h)-(c+k*x)= -(k*h) by ring, abs_neg, abs_mul, abs_of_nonneg hh]
end
end M2HalfShift
#print axioms M2HalfShift.measurable_exchange
#print axioms M2HalfShift.plus_preimage
#print axioms M2HalfShift.minus_preimage
#print axioms M2HalfShift.exchange_preserves
#print axioms M2HalfShift.partition_marginal
#print axioms M2HalfShift.relative_gap
