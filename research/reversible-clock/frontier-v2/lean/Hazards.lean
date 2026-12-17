import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed-path certificates with two additive resource budgets. -/
namespace HazardClock

open scoped BigOperators
variable {n : ℕ}

def time (t : Fin n → ℝ) : ℝ := ∑ i, t i
def exposure (h t : Fin n → ℝ) : ℝ := ∑ i, h i * t i
noncomputable def energy (a b t : Fin n → ℝ) : ℝ := ∑ i, (a i / t i + b i*t i)

private theorem scalar_gap {a b c s t : ℝ} (_hs : 0 < s) (ht : 0 < t)
    (h : (b+c)*s^2 = a) :
    a/t+b*t-(a/s+b*s) = (b+c)*(t-s)^2/t + c*(s-t) := by
  rw [← h]
  field_simp [ne_of_gt _hs, ne_of_gt ht]
  ring

/-- A pair of trial multipliers together with a stationary clock gives an exact
energy difference even for linearly dependent resource constraints. -/
theorem joint_gap (a b h s t : Fin n → ℝ) (price μ : ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (stat : ∀ i, (b i + (price+μ*h i)) * (s i)^2 = a i) :
    energy a b t - energy a b s =
      (∑ i, (b i + (price+μ*h i))*(t i - s i)^2/t i) +
      price*(time s - time t) + μ*(exposure h s - exposure h t) := by
  unfold energy time exposure
  rw [← Finset.sum_sub_distrib]
  have split (i : Fin n) : (price+μ*h i)*(s i-t i) =
      price*(s i-t i) + μ*(h i*s i-h i*t i) := by ring
  simp_rw [scalar_gap (hs _) (ht _) (stat _), split, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

private theorem slack {p B X Y : ℝ} (hp : 0 ≤ p) (hy : Y ≤ B)
    (hc : p * (B-X) = 0) : 0 ≤ p*(X-Y) := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hy)]

theorem joint_strict (a b h s t : Fin n → ℝ) {D H price μ : ℝ}
    (hp : 0 ≤ price) (hμ : 0 ≤ μ) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (heff : ∀ i, 0 < b i + (price + μ*h i))
    (stat : ∀ i, (b i + (price+μ*h i))*(s i)^2 = a i)
    (feasT : time t ≤ D) (feasH : exposure h t ≤ H)
    (compT : price*(D-time s) = 0) (compH : μ*(H-exposure h s) = 0)
    (diff : ∃ i, t i ≠ s i) : energy a b s < energy a b t := by
  obtain ⟨j, hj⟩ := diff
  have hsum : 0 < ∑ i, (b i + (price+μ*h i))*(t i - s i)^2/t i := by
    apply Finset.sum_pos'
    · exact fun i _ => div_nonneg (mul_nonneg (heff i).le (sq_nonneg _)) (ht i).le
    · exact ⟨j, Finset.mem_univ j, div_pos (mul_pos (heff j)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))) (ht j)⟩
  linarith [joint_gap a b h s t price μ hs ht stat, slack hp feasT compT, slack hμ feasH compH]

theorem positive_root {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < Real.sqrt (a/c) ∧ c*(Real.sqrt (a/c))^2 = a := by
  constructor
  · exact Real.sqrt_pos.2 (div_pos ha hc)
  · rw [Real.sq_sqrt (div_pos ha hc).le]
    field_simp

/-- A concrete instance in which both budgets matter. -/
noncomputable def pair (l r : ℝ) (i : Fin 2) : ℝ := if i = 0 then l else r

theorem example_joint :
    let s := pair 1 (1/2)
    let h := pair 0 3
    let a := fun _ : Fin 2 => (1:ℝ)
    let b := fun _ : Fin 2 => (0:ℝ)
    time s = 3/2 ∧ exposure h s = 3/2 ∧ energy a b s = 3 ∧
      (∀ t : Fin 2 → ℝ, (∀ i, 0 < t i) → time t ≤ 3/2 → exposure h t ≤ 3/2 →
        (∃ i, t i ≠ s i) → 3 < energy a b t) ∧
      (time (pair (3/4) (3/4)) = 3/2 ∧ energy a b (pair (3/4) (3/4)) = 8/3) ∧
      (exposure h (pair 2 (1/2)) = 3/2 ∧ energy a b (pair 2 (1/2)) = 5/2) := by
  dsimp only
  have Ht : time (pair 1 (1/2)) = 3/2 := by norm_num [time, pair, Fin.sum_univ_two]
  have Hh : exposure (pair 0 3) (pair 1 (1/2)) = 3/2 := by
    norm_num [exposure, pair, Fin.sum_univ_two]
  have He : energy (fun _ => 1) (fun _ => 0) (pair 1 (1/2)) = 3 := by
    norm_num [energy, pair, Fin.sum_univ_two]
  refine ⟨Ht, Hh, He, ?_, ?_, ?_⟩
  · intro t ht hD hH diff
    rw [← He]
    apply joint_strict (fun _ => 1) (fun _ => 0) (pair 0 3) (pair 1 (1/2)) t
      (price := 1) (μ := 1) (by norm_num) (by norm_num) _ ht _ _ hD hH _ _ diff
    · intro i; fin_cases i <;> norm_num [pair]
    · intro i; fin_cases i <;> norm_num [pair]
    · intro i; fin_cases i <;> norm_num [pair]
    · rw [Ht]; norm_num
    · rw [Hh]; norm_num
  · norm_num [time, energy, pair, Fin.sum_univ_two]
  · norm_num [exposure, energy, pair, Fin.sum_univ_two]

#print axioms example_joint

#print axioms joint_gap
#print axioms joint_strict
#print axioms positive_root
end HazardClock
