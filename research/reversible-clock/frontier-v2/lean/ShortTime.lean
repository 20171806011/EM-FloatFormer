import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Deadline-uniform upper/lower bounds for a path with arbitrary positive
switching amplitudes wᵢ = √αᵢ. All clocks have real positive duration. -/
namespace FrontierClock

open scoped BigOperators
variable {n : ℕ}

def lengthWeight (w : Fin n → ℝ) : ℝ := ∑ i, w i
def elapsed (t : Fin n → ℝ) : ℝ := ∑ i, t i
noncomputable def cost (w b t : Fin n → ℝ) : ℝ := ∑ i, (w i ^ 2 / t i + b i * t i)

private theorem tangent (w z : ℝ) {t : ℝ} (ht : 0 < t) :
    w^2 / t = (w-z*t)^2/t + 2*z*w - z^2*t := by
  field_simp
  ring

/-- The price W/D linearizes inverse-time switching work; all three terms
on the right are nonnegative under admissibility. -/
theorem short_time_gap {D : ℝ} (hD : 0 < D) (w b t : Fin n → ℝ)
    (ht : ∀ i, 0 < t i) :
    cost w b t - lengthWeight w ^ 2 / D =
      (∑ i, b i * t i) +
      (∑ i, (w i - (lengthWeight w / D)*t i)^2 / t i) +
      (lengthWeight w / D)^2 * (D - elapsed t) := by
  let z := lengthWeight w / D
  have hsc : (2*z) * lengthWeight w - z^2*D = lengthWeight w ^ 2 / D := by
    dsimp [z]
    field_simp
    ring
  have hsum : cost w b t = (∑ i, b i * t i) + (∑ i, (w i-z*t i)^2/t i)
      + (2*z)*lengthWeight w - z^2*elapsed t := by
    unfold cost lengthWeight elapsed
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [tangent (w i) z (ht i)]
    ring
  change cost w b t - lengthWeight w ^ 2 / D = _ + _ + z^2 * (D - elapsed t)
  linarith

theorem work_lower {D : ℝ} (hD : 0 < D) (w b t : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (ht : ∀ i, 0 < t i) (hbudget : elapsed t ≤ D) :
    lengthWeight w ^ 2 / D ≤ cost w b t := by
  have h1 : 0 ≤ ∑ i, b i * t i := Finset.sum_nonneg (fun i _ => mul_nonneg (hb i) (ht i).le)
  have h2 : 0 ≤ ∑ i, (w i - (lengthWeight w / D)*t i)^2/t i :=
    Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (ht i).le)
  have h3 := mul_nonneg (sq_nonneg (lengthWeight w / D)) (sub_nonneg.mpr hbudget)
  linarith [short_time_gap hD w b t ht]

noncomputable def share (w : Fin n → ℝ) (d : ℝ) (i : Fin n) : ℝ :=
  d * w i / lengthWeight w

noncomputable def weightedPower (w b : Fin n → ℝ) : ℝ :=
  (∑ i, b i * w i) / lengthWeight w

theorem proportional_clock (w b : Fin n → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ i, 0 < w i) (hW : 0 < lengthWeight w) :
    (∀ i, 0 < share w d i) ∧ elapsed (share w d) = d ∧
      cost w b (share w d) = lengthWeight w ^ 2 / d + d * weightedPower w b := by
  constructor
  · intro i
    exact div_pos (mul_pos hd (hw i)) hW
  constructor
  · unfold elapsed share
    have hform (i : Fin n) : d * w i / lengthWeight w = (d / lengthWeight w) * w i := by ring
    simp_rw [hform]
    rw [← Finset.mul_sum]
    change d / lengthWeight w * lengthWeight w = d
    field_simp
  · unfold cost
    have point (i : Fin n) : w i ^ 2 / share w d i + b i * share w d i =
        (lengthWeight w / d)*w i + (d / lengthWeight w)*(b i*w i) := by
      unfold share
      field_simp [ne_of_gt (hw i), ne_of_gt hW, ne_of_gt hd]
    simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold weightedPower
    change (lengthWeight w / d)*lengthWeight w + _ = _
    ring

/-- Comparison of any feasible challenger to the proportional-time incumbent.
The strictly heavier switching work must exceed the incumbent's work
by more than the allowed retention contribution. -/
theorem exclude_heavier {m : ℕ} (w b : Fin n → ℝ) (v c t : Fin m → ℝ)
    {D : ℝ} (hD : 0 < D) (hw : ∀ i, 0 < w i) (hW : 0 < lengthWeight w)
    (hc : ∀ i, 0 ≤ c i) (ht : ∀ i, 0 < t i) (hbudget : elapsed t ≤ D)
    (margin : lengthWeight w ^ 2 + D^2 * weightedPower w b < lengthWeight v ^ 2) :
    cost w b (share w D) < cost v c t := by
  rw [(proportional_clock w b hD hw hW).2.2]
  apply lt_of_lt_of_le _ (work_lower hD v c t hc ht hbudget)
  apply (lt_div_iff₀ hD).2
  have eqn : (lengthWeight w ^ 2 / D + D * weightedPower w b) * D =
      lengthWeight w ^ 2 + D^2 * weightedPower w b := by
    field_simp
  rwa [eqn]

/-- A feasible horizon for every D>0, including the large-deadline regime. -/
theorem all_deadlines_clock (w b : Fin n → ℝ) {D r : ℝ} (hD : 0 < D)
    (hw : ∀ i, 0 < w i) (hW : 0 < lengthWeight w) (hr : 0 ≤ r)
    (hpower : weightedPower w b ≤ r^2) :
    ∃ t : Fin n → ℝ, (∀ i, 0 < t i) ∧ elapsed t ≤ D ∧
      cost w b t ≤ lengthWeight w ^ 2 / D + 2 * lengthWeight w * r := by
  let W := lengthWeight w
  have H : 0 < W + D*r := add_pos_of_pos_of_nonneg hW (mul_nonneg hD.le hr)
  let d := D*W/(W+D*r)
  have hd : 0 < d := div_pos (mul_pos hD hW) H
  have hdD : d ≤ D := by
    apply (div_le_iff₀ H).2
    nlinarith [mul_nonneg (sq_nonneg D) hr]
  have hdr : d*r ≤ W := by
    dsimp [d]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ H).2
    nlinarith [sq_nonneg W]
  have heq : W ^ 2 / d = W^2 / D + W*r := by
    dsimp [d]
    field_simp [ne_of_gt hW, ne_of_gt hD, ne_of_gt H]
  obtain ⟨ht, he, hv⟩ := proportional_clock w b hd hw hW
  refine ⟨share w d, ht, he.le.trans hdD, ?_⟩
  rw [hv]
  change W ^ 2 / d + _ ≤ W^2/D + 2*W*r
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left hpower hd.le, mul_le_mul_of_nonneg_right hdr hr]

/-- A retention floor controls the other end of the deadline range. -/
theorem retention_floor (w b t : Fin n → ℝ) {r : ℝ} (hp : ∀ i, r^2 ≤ b i)
    (ht : ∀ i, 0 < t i) : 2*r*lengthWeight w ≤ cost w b t := by
  unfold lengthWeight cost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hmul := mul_le_mul_of_nonneg_right (hp i) (ht i).le
  have hsq := div_nonneg (sq_nonneg (w i-r*t i)) (ht i).le
  linarith [tangent (w i) r (ht i)]

/-- The full-deadline witness gives a relative error of order D² as D tends
to zero. The result is stated for two explicit clocks and is directly usable
with the energy-optimal admissible t. -/
theorem ratio_certificate (w b t : Fin n → ℝ) {D : ℝ} (hD : 0 < D)
    (hw : ∀ i, 0 < w i) (hW : 0 < lengthWeight w) (hp : ∀ i, 0 ≤ b i)
    (ht : ∀ i, 0 < t i) (hbudget : elapsed t ≤ D) :
    cost w b (share w D) / cost w b t ≤
      1 + D^2 * weightedPower w b / lengthWeight w ^ 2 := by
  let W := lengthWeight w
  have hW2 : 0 < W ^ 2 := sq_pos_of_pos hW
  have hlow := work_lower hD w b t hp ht hbudget
  have hct : 0 < cost w b t := lt_of_lt_of_le (div_pos hW2 hD) hlow
  have hB : 0 ≤ weightedPower w b := by
    exact div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (hw i).le)) hW.le
  have hf : 0 ≤ 1 + D^2 * weightedPower w b / W^2 := by positivity
  apply (div_le_iff₀ hct).2
  rw [(proportional_clock w b hD hw hW).2.2]
  change W^2 / D + D * weightedPower w b ≤ (1 + D^2 * weightedPower w b/W^2) * cost w b t
  calc
    _ = (1 + D^2 * weightedPower w b/W^2) * (W^2/D) := by
      have hW0 : W ≠ 0 := ne_of_gt hW
      field_simp [hW0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hf

/-- Translate a pointwise power cap into the average needed in the upper bound. -/
theorem weightedPower_le (w b : Fin n → ℝ) {B : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < lengthWeight w) (hcap : ∀ i, b i ≤ B) : weightedPower w b ≤ B := by
  apply (div_le_iff₀ hW).2
  unfold lengthWeight
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hcap i) (hw i))

/-- Unit switching coefficients on a nonempty path, as in the normalized line. -/
theorem homogeneous_bounds (b t : Fin n → ℝ) {D r : ℝ} (hn : 0 < n)
    (hD : 0 < D) (hr : 0 ≤ r) (hb : ∀ i, 0 ≤ b i) (hcap : ∀ i, b i ≤ r^2)
    (ht : ∀ i, 0 < t i) (hbudget : elapsed t ≤ D) :
    (n:ℝ)^2 / D ≤ cost (fun _ => 1) b t ∧
    ∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧ elapsed s ≤ D ∧
      cost (fun _ => 1) b s ≤ (n:ℝ)^2 / D + 2*(n:ℝ)*r := by
  let w : Fin n → ℝ := fun _ => 1
  have hW : lengthWeight w = (n:ℝ) := by simp [lengthWeight, w]
  have hp : 0 < lengthWeight w := by rw [hW]; exact_mod_cast hn
  have hB := weightedPower_le w b (fun _ => zero_le_one) hp hcap
  simpa only [← hW] using And.intro (work_lower hD w b t hb ht hbudget)
    (all_deadlines_clock w b hD (fun _ => zero_lt_one) hp hr hB)

#print axioms weightedPower_le
#print axioms homogeneous_bounds

#print axioms retention_floor
#print axioms ratio_certificate

#print axioms short_time_gap
#print axioms work_lower
#print axioms proportional_clock
#print axioms exclude_heavier
#print axioms all_deadlines_clock
end FrontierClock
