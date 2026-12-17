import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Closed reference-error intervals and paired squared-loss contrasts
We fix the selected and comparator answers before changing any truth. All
values here are real-valued x coordinates or losses. Radius boxes are a
stated hypothesis, not something learned from DICHASUS interpolation age.
-/

namespace Q8
open scoped BigOperators

def gain (chosen comparator y : ℝ) : ℝ :=
  (comparator - y)^2 - (chosen - y)^2

theorem gain_change (a b y0 y : ℝ) :
    gain a b y - gain a b y0 = 2 * (a - b) * (y - y0) := by
  unfold gain
  ring

theorem gain_uncertainty (a b y0 y rad : ℝ) (h : |y - y0| ≤ rad) :
    |gain a b y - gain a b y0| ≤ 2 * |a - b| * rad := by
  rw [gain_change, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem gain_between (a b y0 y rad : ℝ) (h : |y - y0| ≤ rad) :
    gain a b y0 - 2 * |a - b| * rad ≤ gain a b y ∧
    gain a b y ≤ gain a b y0 + 2 * |a - b| * rad := by
  obtain ⟨hl, hu⟩ := abs_le.mp (gain_uncertainty a b y0 y rad h)
  exact ⟨by linarith, by linarith⟩

noncomputable def lowTruth (a b y0 rad : ℝ) : ℝ :=
  if 0 ≤ a - b then y0 - rad else y0 + rad

noncomputable def highTruth (a b y0 rad : ℝ) : ℝ :=
  if 0 ≤ a - b then y0 + rad else y0 - rad

theorem low_attained (a b y0 rad : ℝ) (hr : 0 ≤ rad) :
    |lowTruth a b y0 rad - y0| ≤ rad ∧
    gain a b (lowTruth a b y0 rad) = gain a b y0 - 2 * |a - b| * rad := by
  have h := gain_change a b y0 (lowTruth a b y0 rad)
  by_cases hp : 0 ≤ a - b
  · rw [lowTruth, ite_eq_left hp] at h ⊢
    rw [show y0 - rad - y0 = -rad by ring, abs_neg, abs_of_nonneg hr]
    rw [abs_of_nonneg hp]
    exact ⟨le_rfl, by linarith⟩
  · have hn := le_of_lt (lt_of_not_ge hp)
    rw [lowTruth, ite_eq_right hp] at h ⊢
    rw [show y0 + rad - y0 = rad by ring, abs_of_nonneg hr, abs_of_nonpos hn]
    exact ⟨le_rfl, by linarith⟩

theorem high_attained (a b y0 rad : ℝ) (hr : 0 ≤ rad) :
    |highTruth a b y0 rad - y0| ≤ rad ∧
    gain a b (highTruth a b y0 rad) = gain a b y0 + 2 * |a - b| * rad := by
  have h := gain_change a b y0 (highTruth a b y0 rad)
  by_cases hp : 0 ≤ a - b
  · rw [highTruth, ite_eq_left hp] at h ⊢
    rw [show y0 + rad - y0 = rad by ring, abs_of_nonneg hr, abs_of_nonneg hp]
    exact ⟨le_rfl, by linarith⟩
  · have hn := le_of_lt (lt_of_not_ge hp)
    rw [highTruth, ite_eq_right hp] at h ⊢
    rw [show y0 - rad - y0 = -rad by ring, abs_neg, abs_of_nonneg hr, abs_of_nonpos hn]
    exact ⟨le_rfl, by linarith⟩

theorem panel_between {ι : Type*} (rows : Finset ι)
    (chosen comparator y0 y rad : ι → ℝ)
    (h : ∀ i ∈ rows, |y i - y0 i| ≤ rad i) :
    (∑ i ∈ rows, gain (chosen i) (comparator i) (y0 i)) -
       (∑ i ∈ rows, 2 * |chosen i - comparator i| * rad i) ≤
      (∑ i ∈ rows, gain (chosen i) (comparator i) (y i)) ∧
    (∑ i ∈ rows, gain (chosen i) (comparator i) (y i)) ≤
      (∑ i ∈ rows, gain (chosen i) (comparator i) (y0 i)) +
       (∑ i ∈ rows, 2 * |chosen i - comparator i| * rad i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · exact Finset.sum_le_sum (fun i hi =>
      (gain_between (chosen i) (comparator i) (y0 i) (y i) (rad i) (h i hi)).1)
  · exact Finset.sum_le_sum (fun i hi =>
      (gain_between (chosen i) (comparator i) (y0 i) (y i) (rad i) (h i hi)).2)

theorem panel_lo_hi_attained {ι : Type*} (rows : Finset ι)
    (chosen comparator y0 rad : ι → ℝ) (hr : ∀ i ∈ rows, 0 ≤ rad i) :
    ∃ lo hi : ι → ℝ,
      (∀ i ∈ rows, |lo i - y0 i| ≤ rad i ∧ |hi i - y0 i| ≤ rad i) ∧
      (∑ i ∈ rows, gain (chosen i) (comparator i) (lo i)) =
        (∑ i ∈ rows, gain (chosen i) (comparator i) (y0 i)) -
          (∑ i ∈ rows, 2 * |chosen i - comparator i| * rad i) ∧
      (∑ i ∈ rows, gain (chosen i) (comparator i) (hi i)) =
        (∑ i ∈ rows, gain (chosen i) (comparator i) (y0 i)) +
          (∑ i ∈ rows, 2 * |chosen i - comparator i| * rad i) := by
  refine ⟨fun i => lowTruth (chosen i) (comparator i) (y0 i) (rad i),
    fun i => highTruth (chosen i) (comparator i) (y0 i) (rad i), ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨(low_attained (chosen i) (comparator i) (y0 i) (rad i) (hr i hi)).1,
       (high_attained (chosen i) (comparator i) (y0 i) (rad i) (hr i hi)).1⟩
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi =>
      (low_attained (chosen i) (comparator i) (y0 i) (rad i) (hr i hi)).2)
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i hi =>
      (high_attained (chosen i) (comparator i) (y0 i) (rad i) (hr i hi)).2)

theorem same_position_truth_irrelevant (a y : ℝ) : gain a a y = 0 := by
  simp [gain]

theorem three_reference_support (l u a b c : ℝ)
    (hl : l≤a ∧ l≤b ∧ l≤c) (hu : a≤u ∧ b≤u ∧ c≤u) :
    l ≤ (a+b+c)/3 ∧ (a+b+c)/3 ≤ u := by
  obtain ⟨ha,hb,hc⟩ := hl
  obtain ⟨ha',hb',hc'⟩ := hu
  exact ⟨by linarith, by linarith⟩

theorem interval_sq_floor (l u y p : ℝ) (hl : l≤p) (hu : p≤u) :
    (max 0 (max (l-y) (y-u)))^2 ≤ (p-y)^2 := by
  have hpos : 0 ≤ max 0 (max (l-y) (y-u)) := le_max_left _ _
  have hle : max 0 (max (l-y) (y-u)) ≤ |p-y| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (sub_le_sub_right hl y).trans (le_abs_self _)
    · exact (sub_le_sub_left hu y).trans (by simpa [neg_sub] using neg_le_abs (p-y))
  calc
    _ ≤ |p-y|^2 := pow_le_pow_left₀ hpos hle 2
    _ = _ := sq_abs (p-y)

theorem interval_sq_floor_attained (l u y : ℝ) (h : l≤u) :
    ∃ p : ℝ, l≤p ∧ p≤u ∧
      (p-y)^2 = (max 0 (max (l-y) (y-u)))^2 := by
  by_cases hy : y<l
  · have h1 : y-u ≤ l-y := by linarith
    have h2 : 0 ≤ l-y := by linarith
    refine ⟨l,le_rfl,h,?_⟩
    rw [max_eq_left h1,max_eq_right h2]
  · have hy1 : l≤y := le_of_not_gt hy
    by_cases hy2 : y≤u
    · have h' : max (l-y) (y-u) ≤ 0 := max_le (by linarith) (by linarith)
      refine ⟨y,hy1,hy2,?_⟩
      rw [max_eq_left h', sub_self]
    · have h1 : l-y ≤ y-u := by linarith
      have h2 : 0 ≤ y-u := by linarith
      refine ⟨u,h,le_rfl,?_⟩
      rw [max_eq_right h1,max_eq_right h2]
      ring

theorem interval_panel_floor {ι : Type*} (rows : Finset ι)
    (l u : ℝ) (actual estimate : ι → ℝ)
    (hl : ∀ i ∈ rows,l ≤ estimate i) (hu : ∀ i ∈ rows,estimate i ≤ u) :
    (∑ i ∈ rows, (max 0 (max (l-actual i) (actual i-u)))^2) ≤
      (∑ i ∈ rows, (estimate i-actual i)^2) :=
  Finset.sum_le_sum (fun i hi => interval_sq_floor l u (actual i) (estimate i) (hl i hi) (hu i hi))

#print axioms gain_change
#print axioms gain_uncertainty
#print axioms gain_between
#print axioms low_attained
#print axioms high_attained
#print axioms panel_between
#print axioms panel_lo_hi_attained
#print axioms same_position_truth_irrelevant
#print axioms three_reference_support
#print axioms interval_sq_floor
#print axioms interval_sq_floor_attained
#print axioms interval_panel_floor
end Q8
