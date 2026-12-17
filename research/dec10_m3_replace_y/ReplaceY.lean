import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory BigOperators Set
namespace ReplaceY

theorem readSlope (Y Y' z vCorr : ℝ) :
    (Y'+z-vCorr)-(Y+z-vCorr)=Y'-Y := by ring

theorem readRange (T H vloc corr : ℝ)
    (hv : 0 ≤ vloc ∧ vloc ≤ T) (hc : 0 ≤ corr ∧ corr ≤ 3*H/2)
    (hT : T = 16*H) :
    -T ≤ vloc-corr ∧ vloc-corr ≤ T := by constructor <;> linarith [hv.1,hv.2,hc.1,hc.2]

theorem sameMeanConflict (U z z' Q : ℝ) (hq : 0 ≤ Q) (hd : Q ≤ |z-z'|) :
    Q^2/2 ≤ (U-z)^2+(U-z')^2 := by
  have h := abs_nonneg (z-z')
  have H := mul_le_mul hd hd hq h
  rw [← pow_two, ← pow_two, sq_abs] at H
  nlinarith [sq_nonneg (2*U-z-z')]

/-- Uniform separation across distinct hidden heights, including arbitrary
faulty choices of p in the other height row. -/
theorem differentW (d s pDiff wDiff : ℝ) (hd : 0 ≤ d)
    (hs : s ≤ 199/200) (hw : 1 ≤ |wDiff|) (hp : |s*pDiff| ≤ 1/200) :
    d*s ≤ |d*(wDiff+s*pDiff)| := by
  have h : |wDiff| ≤ |wDiff+s*pDiff|+|s*pDiff| := by
    calc
      _ = |(wDiff+s*pDiff)-s*pDiff| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  rw [abs_mul, abs_of_nonneg hd]
  apply mul_le_mul_of_nonneg_left _ hd
  linarith

theorem sameWDifferentP (d s pDiff : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : 1 ≤ |pDiff|) : d*s ≤ |d*(s*pDiff)| := by
  rw [abs_mul, abs_of_nonneg hd, abs_mul, abs_of_nonneg hs]
  nlinarith [mul_nonneg hd (mul_nonneg hs (sub_nonneg.mpr hp))]

theorem farTarget (zA uA X Z : ℝ) : (zA+Z)-(uA+X+Z)=zA-uA-X := by ring

theorem farSpread (g delta r C lDiff : ℝ) (hd : 0 < delta) (hg : delta/2 ≤ g)
    (h : |g*lDiff| ≤ C*r) : |lDiff| ≤ 2*C*r/delta := by
  have hg' : 0 ≤ g := by linarith
  rw [abs_mul, abs_of_nonneg hg'] at h
  apply (le_div_iff₀ hd).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (abs_nonneg lDiff)]

/-- Quotient starts meeting a window have span at most (width+b)/(K*b),
even if some source stripes have been clipped by arbitrary labels. -/
theorem stripeStartsSpread (K b width c y y' e e' J J' : ℝ)
    (hK : 0 < K) (hb : 0 < b)
    (hy : y = K*b*J+c+e) (hy' : y' = K*b*J'+c+e')
    (he : e ≤ b) (he' : 0 ≤ e') (hw : y'-y ≤ width) :
    J'-J ≤ (width+b)/(K*b) := by
  apply (le_div_iff₀ (mul_pos hK hb)).2
  nlinarith

theorem integerSlots (A : Finset ℤ) (lo hi : ℤ)
    (h : ∀ j ∈ A, lo ≤ j ∧ j ≤ hi) : A.card ≤ (hi+1-lo).toNat := by
  have hs : A ⊆ Finset.Icc lo hi := fun _ hp => Finset.mem_Icc.2 (h _ hp)
  simpa [Int.card_Icc] using Finset.card_le_card hs

theorem stripeLength (n K b width : ℝ)
    (hK : 1 ≤ K) (hb : 0 < b) (h : n ≤ 1+(width+b)/(K*b)) :
    n*b ≤ 2*b+width/K := by
  have hK' : 0 < K := by linarith
  have hm := mul_le_mul_of_nonneg_right h hb.le
  have he : (1+(width+b)/(K*b))*b = b+width/K+b/K := by
    field_simp
    ring
  rw [he] at hm
  have h' : b/K ≤ b := (div_le_iff₀ hK').2 (by nlinarith)
  linarith

/-- Continuous packing in an actual observation window. Restricting to
sets with a given label may produce arbitrary measurable fragments. -/
theorem translatedDisjointBudget {ι : Type*} [Fintype ι] (A : ι → Set ℝ)
    (c : ι → ℝ) (I : Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint
      ((fun y : ℝ => y + (-c i)) ⁻¹' A i)
      ((fun y : ℝ => y + (-c j)) ⁻¹' A j)))
    (hsub : ∀ i, (fun y : ℝ => y + (-c i)) ⁻¹' A i ⊆ I) :
    ∑ i, volume (A i) ≤ volume I := by
  let B : ι → Set ℝ := fun i => (fun y => y + (-c i)) ⁻¹' A i
  have hv (i : ι) : volume (B i) = volume (A i) := by
    simpa only [B] using measure_preimage_add_right (volume : Measure ℝ) (-c i) (A i)
  have hm (i : ι) : MeasurableSet (B i) :=
    (hA i).preimage (measurable_id.add_const _)
  calc
    _ = ∑ i, volume (B i) := by simp only [hv]
    _ = volume (⋃ i, B i) := by rw [measure_iUnion hdisj hm, tsum_fintype]
    _ ≤ volume I := measure_mono (iUnion_subset hsub)

theorem middleCount (K width b T sigma : ℝ)
    (hK : K ≠ 0) (hw : width ≠ 0) (hT : T ≠ 0) :
    (K * (T/width) * (2*b+width/K) * sigma^4 / T) =
        sigma^4*(2*K*b/width+1) := by field_simp

theorem jointBoxCount (K delta sigma b : ℝ)
    (hK : K ≠ 0) (hd : delta ≠ 0) (hs : sigma ≠ 0)
     :
    (K*delta/sigma^2)*(1+sigma/delta)*(2*b+sigma/K) =
      (1+delta/sigma)*(1+2*K*b/sigma) := by
  field_simp
  ring

end ReplaceY
#print axioms ReplaceY.readSlope
#print axioms ReplaceY.readRange
#print axioms ReplaceY.sameMeanConflict
#print axioms ReplaceY.differentW
#print axioms ReplaceY.sameWDifferentP
#print axioms ReplaceY.farTarget
#print axioms ReplaceY.farSpread
#print axioms ReplaceY.stripeStartsSpread
#print axioms ReplaceY.integerSlots
#print axioms ReplaceY.stripeLength
#print axioms ReplaceY.translatedDisjointBudget
#print axioms ReplaceY.middleCount
#print axioms ReplaceY.jointBoxCount
