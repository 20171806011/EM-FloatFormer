import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real-valued fixed-path optimization certificates for a finite clock vector. -/
namespace ReversibleClock

open scoped BigOperators

variable {n : ℕ}

noncomputable def energy (a b t : Fin n → ℝ) : ℝ := ∑ i, (a i / t i + b i * t i)
def duration (t : Fin n → ℝ) : ℝ := ∑ i, t i

theorem sqrt_stationary {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    0 < Real.sqrt (a / c) ∧ c * (Real.sqrt (a / c)) ^ 2 = a := by
  constructor
  · exact Real.sqrt_pos.2 (div_pos ha hc)
  · rw [Real.sq_sqrt (le_of_lt (div_pos ha hc))]
    field_simp

theorem scalar_gap {a b p s t : ℝ} (_hs : 0 < s) (ht : 0 < t)
    (h : (b + p) * s ^ 2 = a) :
    (a / t + b * t) - (a / s + b * s)
      = (b + p) * (t - s) ^ 2 / t + p * (s - t) := by
  rw [← h]
  field_simp [ne_of_gt _hs, ne_of_gt ht]
  ring

theorem path_gap {a b s t : Fin n → ℝ} {p : ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (h : ∀ i, (b i + p) * s i ^ 2 = a i) :
    energy a b t - energy a b s =
      (∑ i, (b i + p) * (t i - s i) ^ 2 / t i) +
        p * (duration s - duration t) := by
  unfold energy duration
  rw [← Finset.sum_sub_distrib]
  simp_rw [scalar_gap (hs _) (ht _) (h _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

theorem complementary_time {p D S T : ℝ} (hp : 0 ≤ p) (ht : T ≤ D)
    (hc : p * (D - S) = 0) : 0 ≤ p * (S - T) := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr ht)]

/-- The gap is strictly positive when any admissible coordinate differs. -/
theorem clock_strict {a b s t : Fin n → ℝ} {p D : ℝ}
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hc : ∀ i, 0 < b i + p) (h : ∀ i, (b i + p) * s i ^ 2 = a i)
    (hp : 0 ≤ p) (htD : duration t ≤ D) (hcomp : p * (D - duration s) = 0)
    (hdiff : ∃ i, t i ≠ s i) : energy a b s < energy a b t := by
  obtain ⟨j, hj⟩ := hdiff
  have hterm : 0 < (b j + p) * (t j - s j) ^ 2 / t j :=
    div_pos (mul_pos (hc j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj))) (ht j)
  have hsum : 0 < ∑ i, (b i + p) * (t i - s i) ^ 2 / t i := by
    exact Finset.sum_pos' (fun i _ => div_nonneg (mul_nonneg (hc i).le
      (sq_nonneg _)) (ht i).le) ⟨j, Finset.mem_univ j, hterm⟩
  linarith [path_gap hs ht h, complementary_time hp htD hcomp]

/-- For a feasible clock with a complementarity certificate, the uniform-clock
    tie criterion includes the deadline-binding and zero-base-power cases. -/
theorem uniform_tie_iff {a b s : Fin n → ℝ} {p D u : ℝ}
    (hs : ∀ i, 0 < s i) (hu : 0 < u)
    (hc : ∀ i, 0 < b i + p) (h : ∀ i, (b i + p) * s i ^ 2 = a i)
    (hp : 0 ≤ p) (hut : duration (fun _ : Fin n => u) ≤ D)
    (hcomp : p * (D - duration s) = 0) :
    energy a b (fun _ => u) = energy a b s ↔ ∀ i, u = s i := by
  constructor
  · intro he i
    by_contra hi
    have hlt := clock_strict hs (t := fun _ => u) (fun _ => hu) hc h hp hut hcomp ⟨i, hi⟩
    linarith
  · intro same
    have funEq : (fun _ : Fin n => u) = s := funext same
    rw [funEq]

/-- Finite multiplier brackets can be certified without a differentiable solver. -/
noncomputable def T (a b : Fin n → ℝ) (p : ℝ) : ℝ :=
  duration (fun i => Real.sqrt (a i / (b i + p)))

theorem price_exists_in_bracket {a b : Fin n → ℝ} {l u D : ℝ} (hlu : l ≤ u)
    (hpos : ∀ i, 0 < b i + l) (hlo : D ≤ T a b l) (hhi : T a b u ≤ D) :
    ∃ p ∈ Set.Icc l u, T a b p = D := by
  have hcont : ContinuousOn (T a b) (Set.Icc l u) := by
    unfold T duration
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.sqrt
    apply ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le (hpos i) (add_le_add_right hx.1 _))
  exact intermediate_value_Icc' hlu hcont ⟨hhi, hlo⟩

theorem price_strict [Nonempty (Fin n)] {a b : Fin n → ℝ} {l u : ℝ}
    (ha : ∀ i, 0 < a i) (hpos : ∀ i, 0 < b i + l) (hlu : l < u) :
    T a b u < T a b l := by
  unfold T duration
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  apply Real.sqrt_lt_sqrt
  · exact div_nonneg (ha i).le (le_of_lt (lt_trans (hpos i) (by linarith)))
  · exact div_lt_div_of_pos_left (ha i) (hpos i) (by linarith)

/-- AM-GM including zero augmented holding power. -/
theorem scalar_price_bound {a c t : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 < t) :
    2 * Real.sqrt (a * c) ≤ a / t + c * t := by
  rw [Real.sqrt_mul ha]
  have hnum : a / t + c * t = (a + c * t ^ 2) / t := by
    field_simp
  rw [hnum, le_div_iff₀ ht]
  calc
    _ = (Real.sqrt a)^2 + (Real.sqrt c)^2 * t^2 -
        (Real.sqrt a - Real.sqrt c * t)^2 := by ring
    _ ≤ _ := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hc]
      linarith [sq_nonneg (Real.sqrt a - Real.sqrt c * t)]

theorem trial_price_bound {a b t : Fin n → ℝ} {x D : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ b i + x) (ht : ∀ i, 0 < t i)
    (hx : 0 ≤ x) (htD : duration t ≤ D) :
    2 * (∑ i, Real.sqrt (a i * (b i + x))) - x * D ≤ energy a b t := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => scalar_price_bound (ha i) (hc i) (ht i))
  have haug : (∑ i, (a i / t i + (b i + x) * t i)) = energy a b t + x * duration t := by
    unfold energy duration
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [← Finset.mul_sum, haug] at hsum
  linarith [mul_le_mul_of_nonneg_left htD hx]

/-- A computable price certificate for how much a common clock can lose.
`hstat` and `hcomp` are the scalar optimality conditions of that common clock. -/
theorem uniform_savings_bound {a b t : Fin n → ℝ} {u x D : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ b i + x) (ht : ∀ i, 0 < t i)
    (hu : 0 < u) (hx : 0 ≤ x) (htD : duration t ≤ D)
    (hstat : (∑ i, a i) = (∑ i, (b i + x)) * u ^ 2)
    (hcomp : x * (D - duration (fun _ : Fin n => u)) = 0) :
    energy a b (fun _ => u) - energy a b t ≤
    2 * (Real.sqrt ((∑ i, a i) * ∑ i, (b i + x)) -
        ∑ i, Real.sqrt (a i * (b i + x))) := by
  let Q := ∑ i, (b i + x)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => hc i)
  have hrad : Real.sqrt ((∑ i, a i) * Q) = Q * u := by
    rw [hstat, show (∑ i, (b i + x)) * u^2 * Q = (Q * u)^2 by dsimp [Q]; ring]
    exact Real.sqrt_sq (mul_nonneg hQ hu.le)
  have hU : energy a b (fun _ => u) + x * duration (fun _ : Fin n => u) =
      (∑ i, a i) / u + Q * u := by
    unfold energy duration
    dsimp [Q]
    simp_rw [div_eq_mul_inv]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hU' : energy a b (fun _ => u) + x * D = 2 * (Q * u) := by
    rw [hstat] at hU
    change _ = Q * u ^ 2 / u + Q * u at hU
    have hcancel : Q * u ^ 2 / u = Q * u := by field_simp
    rw [hcancel] at hU
    linarith
  change _ ≤ 2 * (Real.sqrt ((∑ i, a i) * Q) - _)
  rw [hrad]
  linarith [trial_price_bound ha hc ht hx htD]

#print axioms scalar_price_bound
#print axioms trial_price_bound
#print axioms uniform_savings_bound

#print axioms price_exists_in_bracket
#print axioms price_strict

#print axioms sqrt_stationary
#print axioms scalar_gap
#print axioms path_gap
#print axioms complementary_time
#print axioms clock_strict
#print axioms uniform_tie_iff

end ReversibleClock
