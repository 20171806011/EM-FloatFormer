module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform scalar quantization with an arbitrary finite real codebook.
The nearest-codeword cells use the least index to resolve ties. A compactly
supported quadratic minorant argument integrates the loss directly, even
for repeated or out-of-range reconstruction levels. -/

public section

open MeasureTheory Set Finset
open scoped BigOperators Interval

namespace M6.RealContinuum

noncomputable section

variable {n : ℕ} [NeZero n]

/-- Squared loss to the closest codeword. -/
def nearestLoss (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun i => (x - c i)^2)

theorem nearestLoss_le (c : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    nearestLoss c x ≤ (x - c i)^2 :=
  inf'_le _ (mem_univ i)

theorem continuous_nearestLoss (c : Fin n → ℝ) : Continuous (nearestLoss c) :=
  Continuous.finset_inf'_apply univ_nonempty
    (fun i _ => (continuous_id.sub (continuous_const (y := c i))).pow 2)

private def minimizers (c : Fin n → ℝ) (x : ℝ) : Finset (Fin n) :=
  univ.filter (fun i => nearestLoss c x = (x - c i)^2)

private theorem minimizers_nonempty (c : Fin n → ℝ) (x : ℝ) : (minimizers c x).Nonempty := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' (s := (univ : Finset (Fin n))) univ_nonempty
    (fun i => (x - c i)^2)
  exact ⟨i, mem_filter.mpr ⟨hi, he⟩⟩

/-- Choose the least minimizing index, also for duplicate levels. -/
def nearest (c : Fin n → ℝ) (x : ℝ) : Fin n :=
  (minimizers c x).min' (minimizers_nonempty c x)

theorem nearest_spec (c : Fin n → ℝ) (x : ℝ) :
    nearestLoss c x = (x - c (nearest c x))^2 :=
  (mem_filter.mp ((minimizers c x).min'_mem (minimizers_nonempty c x))).2

/-- The Voronoi partition of the actual input interval. -/
def cell (c : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  {x | x ∈ Set.Icc (0:ℝ) 1 ∧ nearest c x = i}

theorem cell_partition (c : Fin n → ℝ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃! i, x ∈ cell c i := ⟨nearest c x, ⟨hx, rfl⟩, fun _ h => h.2.symm⟩

theorem nearest_eq_iff (c : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    nearest c x = i ↔
      (∀ j < i, (x-c i)^2 < (x-c j)^2) ∧ (∀ j, (x-c i)^2 ≤ (x-c j)^2) := by
  constructor
  · rintro rfl
    refine ⟨fun j hj => ?_, fun j => (nearest_spec c x).symm.le.trans (nearestLoss_le c x j)⟩
    apply lt_of_le_of_ne ((nearest_spec c x).symm.le.trans (nearestLoss_le c x j))
    intro h
    have hm : j ∈ minimizers c x := mem_filter.mpr ⟨mem_univ _, (nearest_spec c x).trans h⟩
    exact (not_le_of_gt hj) ((minimizers c x).min'_le j hm)
  · rintro ⟨hlt, hle⟩
    have he : nearestLoss c x = (x-c i)^2 :=
      le_antisymm (nearestLoss_le c x i) ((hle _).trans_eq (nearest_spec c x).symm)
    have hm : i ∈ minimizers c x := mem_filter.mpr ⟨mem_univ _, he⟩
    apply le_antisymm ((minimizers c x).min'_le i hm)
    by_contra! h
    exact (hlt (nearest c x) h).ne (he.symm.trans (nearest_spec c x))

private theorem loss_diff_le_end {l x u : ℝ} (hl : l ≤ x) (hu : x ≤ u) (a b : ℝ) :
    (x-a)^2-(x-b)^2 ≤ max ((l-a)^2-(l-b)^2) ((u-a)^2-(u-b)^2) := by
  rcases le_total a b with hab | hba
  · apply le_trans _ (le_max_right _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hab)]
  · apply le_trans _ (le_max_left _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hba)]

/-- Between any two inputs mapped to i, every intermediate input also maps
to i. Thus even with arbitrary indexing, each nonempty cell is an interval. -/
theorem cell_ordConnected (c : Fin n → ℝ) (i : Fin n) : OrdConnected (cell c i) := by
  constructor
  intro l hl u hu x hx
  obtain ⟨hl₀, hli⟩ := hl
  obtain ⟨hu₀, hui⟩ := hu
  refine ⟨⟨hl₀.1.trans hx.1, hx.2.trans hu₀.2⟩, (nearest_eq_iff c x i).mpr ?_⟩
  obtain ⟨hlt₁, hle₁⟩ := (nearest_eq_iff c l i).mp hli
  obtain ⟨hlt₂, hle₂⟩ := (nearest_eq_iff c u i).mp hui
  constructor
  · intro j hj
    exact sub_neg.mp ((loss_diff_le_end hx.1 hx.2 (c i) (c j)).trans_lt
      (max_lt (sub_neg.mpr (hlt₁ j hj)) (sub_neg.mpr (hlt₂ j hj))))
  · intro j
    exact sub_nonpos.mp ((loss_diff_le_end hx.1 hx.2 (c i) (c j)).trans
      (max_le (sub_nonpos.mpr (hle₁ j)) (sub_nonpos.mpr (hle₂ j))))

theorem measurableSet_cell (c : Fin n → ℝ) (i : Fin n) : MeasurableSet (cell c i) :=
  (cell_ordConnected c i).measurableSet

private def bump (c r x : ℝ) := max 0 (r^2 - (x-c)^2)

private theorem continuous_bump (c r : ℝ) : Continuous (bump c r) :=
  continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))

private theorem bump_zero_left {c r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ c-r) : bump c r x = 0 := by
  apply max_eq_left
  nlinarith [mul_nonneg (show 0 ≤ c-r-x by linarith) (show 0 ≤ c-x+r by linarith)]

private theorem bump_zero_right {c r x : ℝ} (hr : 0 ≤ r) (hx : c+r ≤ x) : bump c r x = 0 := by
  apply max_eq_left
  nlinarith [mul_nonneg (show 0 ≤ x-c-r by linarith) (show 0 ≤ x-c+r by linarith)]

theorem integral_cell_error (a b c : ℝ) :
    (∫ x in a..b, (x-c)^2) = ((b-c)^3-(a-c)^3)/3 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t-c)^3/3) ((x-c)^2) x := by
    have h : HasDerivAt (fun t : ℝ => (t-c)^3/3) ((3 * (x-c)^2 * 1)/3) x :=
      HasDerivAt.div_const (((hasDerivAt_id x).sub_const c).pow 3) 3
    convert h using 1 <;> ring
  calc
    _ = (b-c)^3/3 - (a-c)^3/3 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _)
    _ = _ := by ring

private theorem integral_bump (c r : ℝ) (hr : 0 ≤ r) :
    (∫ x in (0:ℝ)..1, bump c r x) ≤ 4*r^3/3 := by
  let l := min 0 (c-r)
  let u := max 1 (c+r)
  have hl : l ≤ c-r := min_le_right _ _
  have hu : c+r ≤ u := le_max_right _ _
  have hb : c-r ≤ c+r := by linarith
  have hi (a b : ℝ) := (continuous_bump c r).intervalIntegrable (μ := volume) a b
  have hz₁ : (∫ x in l..(c-r), bump c r x) = 0 := by
    calc
      _ = ∫ _ in l..(c-r), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hl] at hx
        exact bump_zero_left hr hx.2
      _ = _ := by simp
  have hz₂ : (∫ x in (c+r)..u, bump c r x) = 0 := by
    calc
      _ = ∫ _ in (c+r)..u, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hu] at hx
        exact bump_zero_right hr hx.1
      _ = _ := by simp
  calc
    _ ≤ ∫ x in l..u, bump c r x :=
      intervalIntegral.integral_mono_interval (min_le_left _ _) zero_le_one (le_max_left _ _)
        (Filter.Eventually.of_forall fun _ => le_max_left _ _) (hi _ _)
    _ = ∫ x in (c-r)..(c+r), bump c r x := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi l (c+r)) (hi (c+r) u),
        ← intervalIntegral.integral_add_adjacent_intervals (hi l (c-r)) (hi (c-r) (c+r)),
        hz₁, hz₂, zero_add, add_zero]
    _ = ∫ x in (c-r)..(c+r), r^2 - (x-c)^2 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb] at hx
      apply max_eq_right
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
    _ = _ := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ => r^2) (g := fun x : ℝ => (x-c)^2)
        intervalIntegrable_const
        (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _),
        integral_cell_error, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring

/-- The loss of any real codebook with n entries under uniform Lebesgue input.
At radius 1/(2n), each codeword can reduce the truncated squared loss by at
most the integral of one translated quadratic cap. -/
theorem nearest_mse_lower (c : Fin n → ℝ) :
    1/(12*(n:ℝ)^2) ≤ ∫ x in (0:ℝ)..1, nearestLoss c x := by
  let r : ℝ := 1/(2*n)
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hp (x : ℝ) : r^2 - ∑ i, bump (c i) r x ≤ nearestLoss c x := by
    have h := single_le_sum (s := univ) (f := fun i => bump (c i) r x)
      (fun i _ => le_max_left _ _) (mem_univ (nearest c x))
    have h' : r^2 - (x - c (nearest c x))^2 ≤ bump (c (nearest c x)) r x := le_max_right _ _
    linarith [nearest_spec c x]
  have hi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (f := fun x => r^2 - ∑ i, bump (c i) r x) (g := nearestLoss c)
    ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_bump (c i) r)).intervalIntegrable _ _)
    ((continuous_nearestLoss c).intervalIntegrable _ _) (fun x _ => hp x)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((continuous_finsetSum _ fun i _ => continuous_bump (c i) r).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (fun i _ => (continuous_bump (c i) r).intervalIntegrable _ _),
    intervalIntegral.integral_const] at hi
  have hs := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => integral_bump (c i) r hr)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  simp only [sub_zero, smul_eq_mul, one_mul] at hi
  calc
    _ = r^2 - n*(4*r^3/3) := by dsimp [r]; field_simp; ring
    _ ≤ _ := by linarith

/-- An arbitrary measurable decoder into a global output alphabet can only
increase the distortion. Interval integrability suffices. -/
theorem decoder_mse_lower (c : Fin n → ℝ) (decoder : ℝ → Fin n)
    (hi : IntervalIntegrable (fun x => (x-c (decoder x))^2) volume 0 1) :
    1/(12*(n:ℝ)^2) ≤ ∫ x in (0:ℝ)..1, (x-c (decoder x))^2 :=
  (nearest_mse_lower c).trans (intervalIntegral.integral_mono_on zero_le_one
    ((continuous_nearestLoss c).intervalIntegrable _ _) hi (fun x _ => nearestLoss_le c x _))

theorem output_word_mse_lower (w : ℕ) (c : Fin (2^w) → ℝ) (decoder : ℝ → Fin (2^w))
    (hi : IntervalIntegrable (fun x => (x-c (decoder x))^2) volume 0 1) :
    1/(12*(2:ℝ)^(2*w)) ≤ ∫ x in (0:ℝ)..1, (x-c (decoder x))^2 := by
  simpa [Nat.cast_pow, pow_mul, Nat.mul_comm 2 w] using decoder_mse_lower c decoder hi

/-- Midpoints of n equal subintervals attain the Lebesgue lower bound. -/
def midpointCode (n : ℕ) (i : Fin n) : ℝ := ((i.val:ℝ) + 1/2) / n

theorem midpoint_mse_exact (n : ℕ) [NeZero n] :
    (∫ x in (0:ℝ)..1, nearestLoss (midpointCode n) x) = 1/(12*(n:ℝ)^2) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let f := nearestLoss (midpointCode n)
  have hf : Continuous f := continuous_nearestLoss _
  have hstep (j : ℕ) (hj : j < n) :
      (∫ x in ((j:ℝ)/n)..(((j:ℝ)+1)/n), f x) ≤ 1/(12*(n:ℝ)^3) := by
    let i : Fin n := ⟨j, hj⟩
    calc
      _ ≤ ∫ x in ((j:ℝ)/n)..(((j:ℝ)+1)/n), (x-midpointCode n i)^2 := by
        apply intervalIntegral.integral_mono_on (by gcongr <;> linarith)
          (hf.intervalIntegrable _ _) (((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _)
        exact fun x _ => nearestLoss_le _ x i
      _ = _ := by
        rw [integral_cell_error]
        dsimp [midpointCode, i]
        field_simp
        ring
  have hprefix (j : ℕ) (hj : j ≤ n) :
      (∫ x in (0:ℝ)..((j:ℝ)/n), f x) ≤ (j:ℝ)/(12*(n:ℝ)^3) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 ((j:ℝ)/n))
        (hf.intervalIntegrable (μ := volume) ((j:ℝ)/n) (((j:ℝ)+1)/n))]
      calc
        _ ≤ (j:ℝ)/(12*(n:ℝ)^3) + 1/(12*(n:ℝ)^3) :=
          add_le_add (ih (by omega)) (hstep j (by omega))
        _ = _ := by ring
  apply le_antisymm _ (nearest_mse_lower _)
  have hu := hprefix n le_rfl
  rw [div_self hn.ne'] at hu
  calc
    _ ≤ (n:ℝ)/(12*(n:ℝ)^3) := hu
    _ = _ := by field_simp

#print axioms nearest_spec
#print axioms cell_partition
#print axioms cell_ordConnected
#print axioms measurableSet_cell
#print axioms integral_cell_error
#print axioms nearest_mse_lower
#print axioms decoder_mse_lower
#print axioms output_word_mse_lower
#print axioms midpoint_mse_exact

end
end M6.RealContinuum
