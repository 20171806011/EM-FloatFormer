import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! Finite posterior variance, stability of translated unit features
and an anti-concentration estimate for an unannounced stopping pair. -/
noncomputable section
open Finset
namespace RandomClock.Posterior

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {A B H : Type} [Fintype A] [Fintype H]

/-- a includes the old state, coarse bin and fresh innovation.
h is its hidden old history.  The joint law factors as k a b * μ a h.
No reversibility or deterministic update is assumed. -/
theorem posterior_step (k : A → B → ℝ) (μ : A → H → ℝ)
    (X : A → H → V) (u : A → V) (v : B → V)
    (old : ∀ a, (∑ h, μ a h • X a h) = u a)
    (next : ∀ b, (∑ a, ∑ h, (k a b * μ a h) • X a h) =
      (∑ a, k a b) • v b) :
    ∀ b, (∑ a, k a b • u a) = (∑ a, k a b) • v b := by
  intro b
  rw [← next]
  apply sum_congr rfl
  intro a _
  rw [← old, smul_sum]
  exact sum_congr rfl (fun i _ => (mul_smul _ _ _).symm)

/-- Finite conditional squared-error identity with the actual incoming
and outgoing weights, including zero-mass states. -/
theorem loss_identity [Fintype B] (k : A → B → ℝ) (u : A → V) (v : B → V)
    (bayes : ∀ b, (∑ a, k a b • u a) = (∑ a, k a b) • v b) :
    (∑ b, ∑ a, k a b * ‖u a - v b‖^2) =
    (∑ a, (∑ b, k a b) * ‖u a‖^2) - (∑ b, (∑ a, k a b) * ‖v b‖^2) := by
  have outer : (∑ a, (∑ b, k a b) * ‖u a‖^2) =
      ∑ b, ∑ a, k a b * ‖u a‖^2 := by
    simp only [sum_mul]
    exact sum_comm
  rw [outer, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  have cross := congrArg (fun x => inner ℝ x (v b)) (bayes b)
  simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at cross
  calc
    _ = ∑ a, (k a b * ‖u a‖^2 - 2 * (k a b * inner ℝ (u a) (v b)) +
        k a b * ‖v b‖^2) := by
          apply sum_congr rfl
          intro a _
          rw [norm_sub_sq_real]
          ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, cross, ← sum_mul]
      ring

theorem energy_cap (n : ℕ) (cost e : ℕ → ℝ)
    (step : ∀ i ∈ range n, cost i = e i - e (i+1))
    (initial : e 0 ≤ 1) (final : 0 ≤ e n) :
    (∑ i ∈ range n, cost i) ≤ 1 := by
  rw [sum_congr rfl step, sum_range_sub']
  linarith

theorem average_bad (n : ℕ) (cost bad : ℕ → ℝ) {d : ℝ}
    (scale : d^2 * n = 10000)
    (loss : (∑ i ∈ range n, cost i) ≤ 1)
    (cut : ∀ i ∈ range n, d^2 * bad i ≤ cost i) :
    10000 * (∑ i ∈ range n, bad i) ≤ n := by
  have hs := (sum_le_sum cut).trans loss
  rw [← mul_sum] at hs
  rw [← scale]
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

theorem feature_bound (x y p : V) {d : ℝ} (h : ‖x - y‖ ≤ d) (unit : ‖p‖ = 1) :
    |inner ℝ x p - inner ℝ y p| ≤ d := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (by rwa [unit, mul_one])

/-- The translated prior agrees on the appropriate pair of probes.
Both images were sent to the same posterior. -/
theorem two_innovations (z a b x y : V) {d : ℝ}
    (ha : ‖z-a‖ ≤ d) (hb : ‖z-b‖ ≤ d) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (translate : inner ℝ a x = inner ℝ b y) :
    |inner ℝ z x - inner ℝ z y| ≤ 2*d := by
  have l := abs_le.mp (feature_bound _ _ _ ha hx)
  have r := abs_le.mp (feature_bound _ _ _ hb hy)
  apply abs_le.mpr
  constructor <;> linarith

theorem hits (s : Finset ℕ) {D h : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ h)
    (near : ∀ i ∈ s, ∀ j ∈ s, ((i:ℝ) - j) * D ≤ 2*h) :
    (s.card:ℝ) * D ≤ D + 2*h := by
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    let r := s.max' hs
    have sub : s ⊆ Icc l r := by
      intro i hi
      exact mem_Icc.mpr ⟨min'_le _ _ hi, le_max' _ _ hi⟩
    have c := card_le_card sub
    rw [Nat.card_Icc] at c
    have e : (s.card:ℝ) + l ≤ (r:ℝ) + 1 := by
      have lr : l ≤ r := min'_le _ _ (max'_mem _ hs)
      exact_mod_cast (show s.card + l ≤ r+1 by omega)
    have d := near r (max'_mem _ hs) l (min'_mem _ hs)
    nlinarith [mul_le_mul_of_nonneg_right e hd]
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp
    linarith

/-- Along a translation of max-coordinate increment D, every kernel
bump supported within h contributes on at most 1+2h/D sites. -/
theorem overlap_sum (p : A → ℝ) (K : A → ℕ → ℝ)
    {D h : ℝ} (hd : 0 ≤ D) (hh : 0 ≤ h)
    (hp : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
    (cap : ∀ a i, K a i ≤ 1)
    (locality : ∀ a i j, K a i ≠ 0 → K a j ≠ 0 → ((i:ℝ)-j)*D ≤ 2*h)
    (n : ℕ) :
    (∑ i ∈ range n, ∑ a, p a * K a i) * D ≤ D + 2*h := by
  have row : ∀ a, (∑ i ∈ range n, K a i) * D ≤ D + 2*h := by
    intro a
    let s := (range n).filter fun i => K a i ≠ 0
    have crop : (∑ i ∈ s, K a i) = ∑ i ∈ range n, K a i :=
      sum_subset (filter_subset _ _) (by
        intro i hi hn
        by_contra h0
        exact hn (mem_filter.mpr ⟨hi,h0⟩))
    rw [← crop]
    have hs := sum_le_card_nsmul s (K a) 1 (fun i _ => cap a i)
    simp only [nsmul_eq_mul, mul_one] at hs
    exact (mul_le_mul_of_nonneg_right hs hd).trans
      (hits s hd hh (fun i hi j hj => locality a i j
        (mem_filter.mp hi).2 (mem_filter.mp hj).2))
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ a, p a * (D + 2*h) := by
      apply sum_le_sum
      intro a _
      rw [← mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (row a) (hp a)
    _ = _ := by rw [← sum_mul,total,one_mul]

theorem drift (f : ℕ → ℝ) {d : ℝ}
    (close : ∀ i, |f (i+1) - f i| ≤ 2*d) (i : ℕ) :
    f 0 - i*(2*d) ≤ f i := by
  induction i with
  | zero => simp
  | succ i ih =>
    push_cast
    linarith [(abs_le.mp (close i)).1]

/-- A nontrivial bump and small drift force a microscopic translation.
The estimate is uniform in the number of modes in the posterior. -/
theorem diameter (f : ℕ → ℝ) {D h d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hD : 0 ≤ D) (small : 64*d ≤ r^2)
    (peak : r/2 ≤ f 0) (close : ∀ i, |f (i+1) - f i| ≤ 2*d)
    (overlap : ∀ n, (∑ i ∈ range n, f i) * D ≤ D+2*h) :
    r^2 * D ≤ 128*h*d := by
  let n := ⌊r/(8*d)⌋₊ + 1
  have more : r ≤ n*(8*d) := by
    apply (div_le_iff₀ (by positivity : 0 < 8*d)).mp
    simp only [n, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have level : (n:ℝ) * (r/4) ≤ ∑ i ∈ range n, f i := by
    rw [show (n:ℝ) * (r/4) = ∑ _ ∈ range n, r/4 by simp]
    apply sum_le_sum
    intro i hi
    have low : (i:ℝ) ≤ r/(8*d) :=
      le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
        (Nat.floor_le (by positivity))
    have m := (le_div_iff₀ (by positivity : 0 < 8*d)).mp low
    linarith [drift f close i]
  have q : (n:ℝ) * (r/4) * D ≤ D + 2*h :=
    (mul_le_mul_of_nonneg_right level hD).trans (overlap n)
  have a := mul_le_mul_of_nonneg_right more (mul_nonneg hr.le hD)
  have b := mul_le_mul_of_nonneg_right q hd.le
  have c := mul_le_mul_of_nonneg_right small hD
  linarith only [show r^2 * D ≤ 32 * ((n:ℝ)*(r/4)*D*d) by nlinarith only [a],
    show 32 * ((n:ℝ)*(r/4)*D*d) ≤ 32*d*D + 64*h*d by nlinarith only [b],
    show 64*d*D ≤ r^2*D by linarith only [c]]

/-- After the old-history restriction, the fresh-symbol restriction is
applied before drawing the successor, never under its posterior law. -/
theorem old_then_fresh (w : A → ℝ) (s : Finset A) (v : A → ℝ)
    {p q : ℝ} (pos : ∀ a, 0 ≤ w a) (hq : 0 ≤ q)
    (old : ∑ a ∈ s, w a ≤ p)
    (outside : ∀ a, a ∉ s → v a = 0)
    (each : ∀ a ∈ s, v a ≤ q) :
    (∑ a, w a * v a) ≤ p*q := by
  have crop : (∑ a ∈ s, w a * v a) = ∑ a, w a * v a :=
    sum_subset (subset_univ _) (by intro a _ ha; rw [outside a ha,mul_zero])
  rw [← crop]
  calc
    _ ≤ ∑ a ∈ s, w a * q :=
      sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (each a ha) (pos a))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right old hq


theorem update_loss [Fintype B] (k : A → B → ℝ) (μ : A → H → ℝ)
    (X : A → H → V) (u : A → V) (v : B → V)
    (old : ∀ a, (∑ h, μ a h • X a h) = u a)
    (next : ∀ b, (∑ a, ∑ h, (k a b * μ a h) • X a h) =
      (∑ a, k a b) • v b) :
    (∑ b, ∑ a, k a b * ‖u a - v b‖^2) =
    (∑ a, (∑ b, k a b) * ‖u a‖^2) - (∑ b, (∑ a, k a b) * ‖v b‖^2) :=
  loss_identity _ _ _ (posterior_step k μ X u v old next)

/-- Combine the conditional kernel representation, matching translates
and the line-of-bumps count to bound all admissible last innovations. -/
theorem last_innovation (p : A → ℝ) (K : A → ℕ → ℝ)
    (z a b : V) (probe : ℕ → V) {D h d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hD : 0 ≤ D) (hh : 0 ≤ h)
    (small : 64*d ≤ r^2) (peak : r/2 ≤ inner ℝ z (probe 0))
    (unit : ∀ i, ‖probe i‖ = 1)
    (ha : ‖z-a‖ ≤ d) (hb : ‖z-b‖ ≤ d)
    (trans : ∀ i, inner ℝ a (probe (i+1)) = inner ℝ b (probe i))
    (law : ∀ i, inner ℝ z (probe i) = ∑ x, p x * K x i)
    (hp : ∀ x, 0 ≤ p x) (total : ∑ x, p x = 1)
    (cap : ∀ x i, K x i ≤ 1)
    (locality : ∀ x i j, K x i ≠ 0 → K x j ≠ 0 → ((i:ℝ)-j)*D ≤ 2*h) :
    r^2 * D ≤ 128*h*d := by
  apply diameter (fun i => inner ℝ z (probe i)) hd hr hD small peak
  · exact fun i => two_innovations _ _ _ _ _ ha hb (unit _) (unit _) (trans i)
  · intro n
    simp only [law]
    exact overlap_sum p K hD hh hp total cap locality n

/-- The unannounced last index costs a further 1/n in the joint atom. -/
theorem joint_scale {x T n C k : ℝ} (hx : 0 ≤ x)
    (tt : 0 < T) (kk : 0 < k)
    (scale : T ≤ 16*k*n)
    (mass : x*n^3*T^2 ≤ C) :
    x*T^5 ≤ 16^3*C*k^3 := by
  have r := pow_le_pow_left₀ tt.le scale 3
  calc
    _ = (x*T^2)*T^3 := by ring
    _ ≤ (x*T^2)*(16*k*n)^3 := mul_le_mul_of_nonneg_left r (by positivity)
    _ = 16^3*(x*n^3*T^2)*k^3 := by ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left mass (by norm_num)) (by positivity)

end RandomClock.Posterior

#print axioms RandomClock.Posterior.posterior_step
#print axioms RandomClock.Posterior.loss_identity
#print axioms RandomClock.Posterior.energy_cap
#print axioms RandomClock.Posterior.average_bad
#print axioms RandomClock.Posterior.feature_bound
#print axioms RandomClock.Posterior.two_innovations
#print axioms RandomClock.Posterior.hits
#print axioms RandomClock.Posterior.overlap_sum
#print axioms RandomClock.Posterior.drift
#print axioms RandomClock.Posterior.diameter
#print axioms RandomClock.Posterior.old_then_fresh
#print axioms RandomClock.Posterior.update_loss
#print axioms RandomClock.Posterior.last_innovation
#print axioms RandomClock.Posterior.joint_scale
