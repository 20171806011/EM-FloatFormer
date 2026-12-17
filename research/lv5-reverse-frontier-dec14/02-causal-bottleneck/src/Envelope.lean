import NullTree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The old scalar bottleneck, with no assumption of contiguous or hard cells.
The soft assignment w on [-1,1] is extended by zero on [-2,2]. -/
noncomputable section
namespace Packet
open MeasureTheory
open intervalIntegral
open Finset

def gain (x : ℝ) := ((4 + |x|) / 8)^2

def slope (c : ℝ) := if 0 ≤ c then (4+c)/32 else (c-4)/32

theorem gain_tangent (x c : ℝ) :
    (x-c)^2 / 64 + slope c * (x-c) ≤ gain x - gain c := by
  unfold gain slope
  split
  · rename_i h
    rw [abs_of_nonneg h]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonpos hx]; linarith
  · rename_i h
    rw [abs_of_nonpos (le_of_not_ge h)]
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_nonpos hx]; linarith

theorem gain_exact (x c : ℝ) (h : (0 ≤ c ∧ 0 ≤ x) ∨ (c < 0 ∧ x ≤ 0)) :
    (x-c)^2 / 64 + slope c * (x-c) = gain x - gain c := by
  unfold gain slope
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · rw [ite_eq_left h,abs_of_nonneg h,abs_of_nonneg h']; ring
  · rw [ite_eq_right h.not_ge,abs_of_nonpos h.le,abs_of_nonpos h']; ring

theorem centered_integral (c u : ℝ) :
    (∫ x in c-u..c+u, (x-c)^2 - u^2) = -4*u^3/3 := by
  let F := fun x : ℝ => (x-c)^3 * (1/3:ℝ) - x*u^2
  have hd : ∀ x, HasDerivAt F ((x-c)^2-u^2) x := by
    intro x
    have h := ((((hasDerivAt_id' x).sub_const c).pow 3).mul_const
        (1/3:ℝ)).sub ((hasDerivAt_id' x).mul_const (u^2))
    convert h using 1
    norm_num
    ring
  have hi : Continuous (fun x : ℝ => (x-c)^2-u^2) :=
    ((continuous_id.sub continuous_const).pow 2).sub continuous_const
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hd x) (hi.intervalIntegrable _ _)]
  unfold F
  ring

theorem density_variance (w : ℝ → ℝ)
    (hw : ∀ a b, IntervalIntegrable w volume a b)
    (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (c u : ℝ)
    (hc : -1 ≤ c ∧ c ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hm : (∫ x in (-2:ℝ)..2, w x) = 2*u) :
    2*u^3/3 ≤ ∫ x in (-2:ℝ)..2, w x*(x-c)^2 := by
  let f := fun x : ℝ => (x-c)^2-u^2
  let g := fun x : ℝ => w x * f x
  have hf : Continuous f := ((continuous_id.sub continuous_const).pow 2).sub continuous_const
  have hg : ∀ a b, IntervalIntegrable g volume a b :=
    fun a b => (hw a b).mul_continuousOn hf.continuousOn
  have h1 : 0 ≤ ∫ x in (-2:ℝ)..c-u, g x := by
    apply integral_nonneg (by linarith)
    intro x hx
    exact mul_nonneg (hb x).1 (by
      unfold f
      nlinarith [hx.2, mul_nonneg (show 0 ≤ c-u-x by linarith [hx.2])
        (show 0 ≤ c+u-x by linarith [hx.2])])
  have h3 : 0 ≤ ∫ x in c+u..(2:ℝ), g x := by
    apply integral_nonneg (by linarith)
    intro x hx
    exact mul_nonneg (hb x).1 (by
      unfold f
      nlinarith [hx.1, mul_nonneg (show 0 ≤ x-(c+u) by linarith [hx.1])
        (show 0 ≤ x-(c-u) by linarith [hx.1])])
  have h2 : (∫ x in c-u..c+u, f x) ≤ ∫ x in c-u..c+u, g x := by
    apply intervalIntegral.integral_mono_on (by linarith)
      (hf.intervalIntegrable _ _) (hg _ _)
    intro x hx
    have hx' : f x ≤ 0 := by
      unfold f
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
    change f x ≤ w x * f x
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hb x).2) hx']
  have h4 : -4*u^3/3 ≤ ∫ x in (-2:ℝ)..2, g x := by
    rw [← integral_add_adjacent_intervals (hg (-2) (c-u)) (hg (c-u) 2),
        ← integral_add_adjacent_intervals (hg (c-u) (c+u)) (hg (c+u) 2)]
    unfold f at h2
    rw [centered_integral] at h2
    linarith
  have h5 : IntervalIntegrable (fun x => w x * (x-c)^2) volume (-2) 2 :=
    (hw _ _).mul_continuousOn ((continuous_id.sub continuous_const).pow 2).continuousOn
  unfold g f at h4
  simp only [mul_sub] at h4
  rw [intervalIntegral.integral_sub h5 ((hw _ _).mul_const _),
    intervalIntegral.integral_mul_const, hm] at h4
  linarith

theorem soft_cell (w : ℝ → ℝ)
    (hw : ∀ a b, IntervalIntegrable w volume a b)
    (hb : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (c u : ℝ)
    (hc : -1 ≤ c ∧ c ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hm : (∫ x in (-2:ℝ)..2, w x) = 2*u)
    (hμ : (∫ x in (-2:ℝ)..2, w x*(x-c)) = 0) :
    u^3 / 192 ≤ (∫ x in (-2:ℝ)..2, w x * (gain x - gain c)) / 2 := by
  have hs : IntervalIntegrable (fun x => w x * (x-c)^2) volume (-2) 2 :=
    (hw _ _).mul_continuousOn ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hl : IntervalIntegrable (fun x => w x * (x-c)) volume (-2) 2 :=
    (hw _ _).mul_continuousOn (continuous_id.sub continuous_const).continuousOn
  have hg : Continuous gain :=
    ((continuous_const.add continuous_id.abs).div_const _).pow _
  have h : (∫ x in (-2:ℝ)..2, (w x*(x-c)^2)*(1/64) + w x*(x-c)*slope c) ≤
            ∫ x in (-2:ℝ)..2, w x * (gain x - gain c) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hs.mul_const _).add (hl.mul_const _))
      ((hw _ _).mul_continuousOn (hg.sub continuous_const).continuousOn)
    intro x _
    change _ ≤ w x * (gain x - gain c)
    linarith [mul_le_mul_of_nonneg_left (gain_tangent x c) (hb x).1]
  rw [intervalIntegral.integral_add (hs.mul_const _) (hl.mul_const _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hμ] at h
  linarith [density_variance w hw hb c u hc hu hm]

theorem cubes (u t : ℝ) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    3*t^2*u - 2*t^3 ≤ u^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (u-t)) (show 0 ≤ u+2*t by linarith)]

theorem memory_converse {M : ℕ} (hM : 0 < M) (w : Fin M → ℝ → ℝ)
    (hw : ∀ i a b, IntervalIntegrable (w i) volume a b)
    (hb : ∀ i x, 0 ≤ w i x ∧ w i x ≤ 1) (c u : Fin M → ℝ)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (hm : ∀ i, (∫ x in (-2:ℝ)..2, w i x) = 2*u i)
    (hμ : ∀ i, (∫ x in (-2:ℝ)..2, w i x*(x-c i)) = 0)
    (hs : ∑ i, u i = 1) :
    1 / (192 * (M:ℝ)^2) ≤
      ∑ i, (∫ x in (-2:ℝ)..2, w i x * (gain x - gain (c i))) / 2 := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  let t : ℝ := 1 / M
  have ht : 0 ≤ t := (one_div_pos.mpr hp).le
  calc
    _ = ∑ i, (3*t^2*u i - 2*t^3)/192 := by
      rw [← sum_div, sum_sub_distrib, ← mul_sum, hs, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold t
      field_simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      linarith [cubes (u i) t (hu i).1 ht, soft_cell (w i) (hw i) (hb i)
        (c i) (u i) (hc i) (hu i) (hm i) (hμ i)]

end Packet
