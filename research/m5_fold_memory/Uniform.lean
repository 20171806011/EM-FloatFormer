import Scalar
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! The fixed (continuous) prior, integrated in the observed coordinate.
The definitions use the four equiprobable branch/sign densities (or the
two sign densities for the known sheet) in Scalar.lean.  The lower
integral agrees with expectation for measurable decoding rules.
The measure is mathlib's Stieltjes measure for the identity function.
Mathlib's Real.volume_eq_stieltjes_id identifies it with Lebesgue volume. -/
noncomputable section
namespace M5.Uniform
open M5.Scalar MeasureTheory Set
open scoped ENNReal
local notation "leb" => StieltjesFunction.id.measure

/-- Integral of an arbitrary nonnegative half-open rectangular density. -/
theorem rectangle (l r c : ℝ) (hc : 0≤c) :
    (∫⁻ y : ℝ, ENNReal.ofReal (if l ≤ y ∧ y < r then c else 0) ∂leb) =
      ENNReal.ofReal (c*(r-l)) := by
  classical
  calc
    _ = ∫⁻ y : ℝ, (Ico l r).indicator (fun _ => ENNReal.ofReal c) y ∂leb := by
      apply lintegral_congr
      intro y
      by_cases h : y ∈ Ico l r
      · have h' : l≤y ∧ y<r := h
        rw [ite_eq_left h', indicator_of_mem h]
      · have h' : ¬(l≤y ∧ y<r) := h
        rw [ite_eq_right h', indicator_of_not_mem h, ENNReal.ofReal_zero]
    _ = _ := by
      simp only [lintegral_indicator measurableSet_Ico, setLIntegral_const,
        StieltjesFunction.measure_Ico, StieltjesFunction.id_leftLim, ENNReal.ofReal_mul hc]

/-- The source law for each of the finitely many branch/noise atoms:
translating the unit-uniform residual gives uniform density on [a,a+1). -/
theorem shifted_uniform (a : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ico (0:ℝ) 1, f (a+t) ∂leb) = ∫⁻ y in Ico a (a+1), f y ∂leb := by
  classical
  letI : Measure.IsAddLeftInvariant leb :=
    ⟨fun a => Eq.symm (Real.measure_ext_Ioo_rat fun p q => by
      simp only [Measure.map_apply (measurable_const_add a) measurableSet_Ioo,
        StieltjesFunction.measure_Ioo, StieltjesFunction.id_leftLim, StieltjesFunction.id_apply,
        id, preimage_const_add_Ioo, sub_sub_sub_cancel_right])⟩
  rw [← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico]
  rw [← lintegral_add_left_eq_self (μ:=leb) ((Ico a (a+1)).indicator f) a]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Ico (0:ℝ) 1
  · have ht : a+t ∈ Ico a (a+1) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_mem h, indicator_of_mem ht]
  · have ht : a+t ∉ Ico a (a+1) := by
      intro bad
      exact h ⟨by linarith [bad.1], by linarith [bad.2]⟩
    rw [indicator_of_not_mem h, indicator_of_not_mem ht]

/-- Expected sheet error under the two-sheet local experiment. -/
def branchRisk (s : ℝ) (d : ℝ → Bool) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal ((branchDensity s y (d y) : ℝ)/4) ∂leb

/-- Mean squared error in the local coordinate when the sheet is known. -/
def coordinateRisk (s : ℝ) (d : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : ℝ, ENNReal.ofReal (coordinateDensity s y (d y)/2) ∂leb

/-- The two attaining decoders are Borel measurable. -/
theorem measurable_threshold : Measurable threshold := by
  have eq : threshold = (fun y : ℝ => if 1≤y then true else false) := by
    funext y
    by_cases h : 1≤y <;> simp [threshold, h]
  rw [eq]
  exact Measurable.ite (measurableSet_Ici (a := (1:ℝ))) measurable_const measurable_const

theorem measurable_midpoint (s : ℝ) : Measurable (midpoint s) :=
  Measurable.ite (measurableSet_Iio (a := 2*s)) measurable_id
    (Measurable.ite (measurableSet_Iio (a := (1:ℝ)))
      (measurable_id.sub measurable_const) (measurable_id.sub measurable_const))

theorem threshold_risk (s : ℝ) (hs : 0≤s) (small : 2*s≤1) :
    branchRisk s threshold = ENNReal.ofReal (s/2) := by
  unfold branchRisk
  calc
    _ = ∫⁻ y : ℝ, ENNReal.ofReal (if 1≤y ∧ y<1+2*s then (1/4 : ℝ) else 0) ∂leb := by
      apply lintegral_congr
      intro y
      rw [threshold_density s y hs small]
      by_cases h : 1≤y ∧ y<1+2*s <;> simp [hit, h]
    _ = _ := by rw [rectangle _ _ _ (by norm_num)]; congr 1; ring

/-- No decoder can beat s/2. Monotonicity even covers arbitrary
pointwise functions when interpreted through the lower integral. -/
theorem branch_risk_lower (s : ℝ) (hs : 0≤s) (small : 2*s≤1) (d : ℝ → Bool) :
    ENNReal.ofReal (s/2) ≤ branchRisk s d := by
  rw [←threshold_risk s hs small]
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  rw [threshold_density s y hs small]
  have bound : (hit 1 (1+2*s) y : ℝ) ≤ (branchDensity s y (d y) : ℝ) := by
    exact_mod_cast branch_density_lower s y small (d y)
  linarith

theorem midpoint_risk (s : ℝ) (hs : 0≤s) :
    coordinateRisk s (midpoint s) = ENNReal.ofReal ((1-2*s)*s^2) := by
  unfold coordinateRisk
  calc
    _ = ∫⁻ y : ℝ, ENNReal.ofReal (if 2*s≤y ∧ y<1 then s^2 else 0) ∂leb := by
      apply lintegral_congr
      intro y
      rw [midpoint_density s y hs]
      by_cases h : 2*s≤y ∧ y<1 <;> simp [h]
    _ = _ := by rw [rectangle _ _ _ (sq_nonneg _)]; congr 1; ring

theorem coordinate_risk_lower (s : ℝ) (hs : 0≤s) (d : ℝ → ℝ) :
    ENNReal.ofReal ((1-2*s)*s^2) ≤ coordinateRisk s d := by
  rw [←midpoint_risk s hs]
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  rw [midpoint_density s y hs]
  have bound := coordinate_density_lower s y (d y) hs
  linarith

/-- A component of a finite mixture, with its prior weight included in
the nonnegative loss f. The start and signed-noise offset are added before
the decoder reads the observation. -/
def sourceAtom (a : ℝ) (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Ico (0:ℝ) 1, f (a+t) ∂leb

def atomDensity (a : ℝ) (f : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (Ico a (a+1)).indicator f

theorem source_atom (a : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y, atomDensity a f y ∂leb) = sourceAtom a f := by
  rw [atomDensity, lintegral_indicator measurableSet_Ico, sourceAtom, shifted_uniform]

/-- On a known sheet, the two summands below are the loss averaged
directly over the true uniform residual, once at each signed noise. -/
def halfSquare (a : ℝ) (d : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((d y-(y-a))^2)/2)

theorem coordinate_source (s : ℝ) (d : ℝ → ℝ) (hd : Measurable d) :
    coordinateRisk s d =
      sourceAtom 0 (halfSquare 0 d) + sourceAtom (2*s) (halfSquare (2*s) d) := by
  unfold coordinateRisk
  calc
    _ = ∫⁻ y, atomDensity 0 (halfSquare 0 d) y +
           atomDensity (2*s) (halfSquare (2*s) d) y ∂leb := by
      apply lintegral_congr
      intro y
      have h₀ : 0 ≤ ((d y-y)^2)/2 := by positivity
      have h₁ : 0 ≤ ((d y-(y-2*s))^2)/2 := by positivity
      by_cases l : 0≤y ∧ y<1 <;> by_cases r : 2*s≤y ∧ y<1+2*s <;>
        simp [coordinateDensity, atomDensity, halfSquare, indicator_apply, mem_Ico,
          add_comm (2*s) 1, l, r, add_div, ENNReal.ofReal_add h₀ h₁]
    _ = _ := by
      have meas : Measurable (halfSquare 0 d) :=
        (((hd.sub (measurable_id.sub measurable_const)).pow_const 2).div_const _).ennreal_ofReal
      have ma : Measurable (atomDensity 0 (halfSquare 0 d)) := meas.indicator measurableSet_Ico
      rw [lintegral_add_left ma]
      simp only [source_atom]

/-- Weighted 0-1 loss for one of the four equally likely atoms. -/
def quarterMiss (label : Bool) (d : ℝ → Bool) (y : ℝ) : ℝ≥0∞ :=
  if d y=label then 0 else ENNReal.ofReal (1/4)

theorem branch_source (s : ℝ) (d : ℝ → Bool) (hd : Measurable d) :
    branchRisk s d =
      sourceAtom 0 (quarterMiss false d) + (sourceAtom (2*s) (quarterMiss false d) +
      (sourceAtom 1 (quarterMiss true d) + sourceAtom (1+2*s) (quarterMiss true d))) := by
  unfold branchRisk
  calc
    _ = ∫⁻ y, atomDensity 0 (quarterMiss false d) y +
      (atomDensity (2*s) (quarterMiss false d) y +
      (atomDensity 1 (quarterMiss true d) y +
        atomDensity (1+2*s) (quarterMiss true d) y)) ∂leb := by
      apply lintegral_congr
      intro y
      have one : (1:ℝ)+1=2 := by norm_num
      have endRight : 1+2*s+1=2+2*s := by ring
      have midEnd : 2*s+1=1+2*s := add_comm _ _
      cases gd : d y <;> simp only [branchDensity, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          atomDensity, indicator_apply, mem_Ico, quarterMiss, gd, zero_add, one, midEnd, endRight,
          hit, Nat.cast_add, add_div]
      all_goals split_ifs <;> norm_num [← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 1/4)]
    _ = _ := by
      have meas (b : Bool) : Measurable (quarterMiss b d) :=
        Measurable.ite ((measurableSet_singleton b).preimage hd) measurable_const measurable_const
      have ma (a : ℝ) (b : Bool) : Measurable (atomDensity a (quarterMiss b d)) :=
        (meas b).indicator measurableSet_Ico
      rw [lintegral_add_left (ma 0 false), lintegral_add_left (ma (2*s) false),
          lintegral_add_left (ma 1 true)]
      simp only [source_atom]

#print axioms source_atom
#print axioms coordinate_source
#print axioms branch_source
#print axioms shifted_uniform
#print axioms rectangle
#print axioms measurable_threshold
#print axioms measurable_midpoint
#print axioms threshold_risk
#print axioms branch_risk_lower
#print axioms midpoint_risk
#print axioms coordinate_risk_lower
end M5.Uniform
