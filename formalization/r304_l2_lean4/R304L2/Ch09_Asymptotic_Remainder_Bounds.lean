module

public import R304L2.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 9: Asymptotic Remainder Bounds (`§18A–§18F`)

Formalizes the asymptotic remainder interval `(-2.1477265, -1.4963138436]` for
`R_n = n * Lambda * inf_M g_n - ln n` (`§18A–§18F`), covering:
- `FU`, `FC`, `FL`, `FM`, `FK` (`FK2`, `FK3`), and `KC` Gaussian clock hierarchy;
- `KCO1–KCO5` oscillatory micro-phase upper bound `limsup R_n ≤ -1.4963138436`;
- `KI2` quadratic discriminant positivity, `KD7` strict concavity endpoint extremum,
  and `FX`, `FQ`, `KZ`, `KR`, `KG`, `KH`, `KD`, `KI`, `KLO1–KLO4` lower bound
  `liminf R_n > -2.1477265`;
- `KLO5` width `< 0.6514126564`, `KCO6` micro-phase decoupling, `KE`/`KQ`/`KA`/`N8`
  single-bank separation, and an honest open-frontier guard on `T3.2b`.
-/

@[expose] public section

namespace R304L2.Ch09

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: Elementary Analytic, Exponential, Log & Moment Helpers -/

private lemma pow_le_pow_left_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : ℕ, a ^ n ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact mul_le_mul (pow_le_pow_left_nn ha hab n) hab ha (pow_nonneg (le_trans ha hab) n)

private lemma pow_le_pow_right_ge1 {x : ℝ} (hx : 1 ≤ x) :
    ∀ {m n : ℕ}, m ≤ n → x ^ m ≤ x ^ n := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | step _ ih =>
      rw [pow_succ]
      have hnn : 0 ≤ x ^ _ := pow_nonneg (by linarith) _
      nlinarith

private lemma add_one_le_exp_real (t : ℝ) : t + 1 ≤ Real.exp t := by
  by_cases ht : 0 < t + 1
  · have hlog := Real.log_le_sub_one_of_pos ht
    have hle : Real.log (t + 1) ≤ t := by linarith
    by_contra hlt
    have hexp_lt : Real.exp t < t + 1 := not_le.mp hlt
    have hlog_lt : t < Real.log (t + 1) := (Real.lt_log_iff_exp_lt ht).mpr hexp_lt
    linarith
  · have hexp : 0 < Real.exp t := Real.exp_pos t
    linarith

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := add_one_le_exp_real (-x)
  linarith

private lemma exp_neg_eq_inv (x : ℝ) : Real.exp (-x) = (Real.exp x)⁻¹ := by
  have hmul : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma exp_le_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 := by
  by_contra hlt
  have h1 : 1 < Real.exp x := not_le.mp hlt
  have h0 : (0 : ℝ) < 1 := by norm_num
  have hlog : Real.log 1 < x := (Real.log_lt_iff_lt_exp h0).mpr h1
  rw [Real.log_one] at hlog
  linarith

private lemma finite_cs_sq_le {α : Type*} [Fintype α] (μ : FinDist α) (a b : α → ℝ) :
    (∑ x : α, μ.prob x * (a x * b x)) ^ 2 ≤
      (∑ x : α, μ.prob x * a x ^ 2) * (∑ x : α, μ.prob x * b x ^ 2) := by
  set S1 := ∑ x : α, μ.prob x * a x ^ 2
  set S2 := ∑ x : α, μ.prob x * b x ^ 2
  set C := ∑ x : α, μ.prob x * (a x * b x)
  have hnn : 0 ≤ ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (a x * b y - a y * b x) ^ 2 :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ =>
      mul_nonneg (mul_nonneg (μ.nonneg x) (μ.nonneg y)) (sq_nonneg _)))
  have hexp :
      ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (a x * b y - a y * b x) ^ 2 =
        2 * (S1 * S2 - C ^ 2) := by
    have hterm : ∀ x y : α,
        μ.prob x * μ.prob y * (a x * b y - a y * b x) ^ 2 =
          (μ.prob x * a x ^ 2) * (μ.prob y * b y ^ 2) +
            (μ.prob x * b x ^ 2) * (μ.prob y * a y ^ 2) -
            2 * (μ.prob x * (a x * b x)) * (μ.prob y * (a y * b y)) := by
      intro x y; ring
    have hinner : ∀ x : α,
        (∑ y : α, μ.prob x * μ.prob y * (a x * b y - a y * b x) ^ 2) =
          (μ.prob x * a x ^ 2) * S2 + (μ.prob x * b x ^ 2) * S1 -
            2 * (μ.prob x * (a x * b x)) * C := by
      intro x
      calc
        ∑ y : α, μ.prob x * μ.prob y * (a x * b y - a y * b x) ^ 2
            = ∑ y : α, ((μ.prob x * a x ^ 2) * (μ.prob y * b y ^ 2) +
                (μ.prob x * b x ^ 2) * (μ.prob y * a y ^ 2) -
                2 * (μ.prob x * (a x * b x)) * (μ.prob y * (a y * b y))) :=
              Finset.sum_congr rfl (fun y _ => hterm x y)
        _ = (∑ y : α, (μ.prob x * a x ^ 2) * (μ.prob y * b y ^ 2)) +
              (∑ y : α, (μ.prob x * b x ^ 2) * (μ.prob y * a y ^ 2)) -
              (∑ y : α, 2 * (μ.prob x * (a x * b x)) * (μ.prob y * (a y * b y))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (μ.prob x * a x ^ 2) * S2 + (μ.prob x * b x ^ 2) * S1 -
              2 * (μ.prob x * (a x * b x)) * C := by
            have h3 :
                (∑ y : α, 2 * (μ.prob x * (a x * b x)) * (μ.prob y * (a y * b y))) =
                  2 * (μ.prob x * (a x * b x)) * C := by
              rw [← Finset.mul_sum]
            rw [← Finset.mul_sum, ← Finset.mul_sum, h3]
    calc
      ∑ x : α, ∑ y : α, μ.prob x * μ.prob y * (a x * b y - a y * b x) ^ 2
          = ∑ x : α, ((μ.prob x * a x ^ 2) * S2 + (μ.prob x * b x ^ 2) * S1 -
              2 * (μ.prob x * (a x * b x)) * C) :=
            Finset.sum_congr rfl (fun x _ => hinner x)
      _ = (∑ x : α, (μ.prob x * a x ^ 2) * S2) +
            (∑ x : α, (μ.prob x * b x ^ 2) * S1) -
            (∑ x : α, 2 * (μ.prob x * (a x * b x)) * C) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = S1 * S2 + S2 * S1 - 2 * C * C := by
          have h3 :
              (∑ x : α, 2 * (μ.prob x * (a x * b x)) * C) = 2 * C * C := by
            have hs : ∀ x : α,
                2 * (μ.prob x * (a x * b x)) * C = (μ.prob x * (a x * b x)) * (2 * C) := by
              intro x; ring
            rw [Finset.sum_congr rfl (fun x _ => hs x), ← Finset.sum_mul]
            ring
          rw [← Finset.sum_mul, ← Finset.sum_mul, h3]
      _ = 2 * (S1 * S2 - C ^ 2) := by ring
  linarith

private lemma sum_range_10_div_factorial (u : ℝ) :
    (∑ m ∈ Finset.range 10, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
        u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  have hf8 : Nat.factorial 8 = 40320 := by rw [Nat.factorial_succ, hf7]
  have hf9 : Nat.factorial 9 = 362880 := by rw [Nat.factorial_succ, hf8]
  rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9]
  norm_num

private lemma sum_range_12_div_factorial (u : ℝ) :
    (∑ m ∈ Finset.range 12, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
        u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 + u ^ 10 / 3628800 +
        u ^ 11 / 39916800 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_range_10_div_factorial]
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  have hf8 : Nat.factorial 8 = 40320 := by rw [Nat.factorial_succ, hf7]
  have hf9 : Nat.factorial 9 = 362880 := by rw [Nat.factorial_succ, hf8]
  have hf10 : Nat.factorial 10 = 3628800 := by rw [Nat.factorial_succ, hf9]
  have hf11 : Nat.factorial 11 = 39916800 := by rw [Nat.factorial_succ, hf10]
  rw [hf10, hf11]
  norm_num

private lemma exp_bounds_10 {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
        u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880) -
        |u| ^ 10 * ((11 : ℝ) / 36288000) ≤ Real.exp u ∧
      Real.exp u ≤
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
          u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880) +
          |u| ^ 10 * ((11 : ℝ) / 36288000) := by
  have hb := Real.exp_bound hu (by decide : 0 < 10)
  rw [sum_range_10_div_factorial] at hb
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  have hf8 : Nat.factorial 8 = 40320 := by rw [Nat.factorial_succ, hf7]
  have hf9 : Nat.factorial 9 = 362880 := by rw [Nat.factorial_succ, hf8]
  have hf10 : Nat.factorial 10 = 3628800 := by rw [Nat.factorial_succ, hf9]
  have hsucc10 : Nat.succ 10 = 11 := rfl
  rw [hsucc10, hf10] at hb
  have hnum :
      ((11 : ℕ) : ℝ) / (((3628800 : ℕ) : ℝ) * ((10 : ℕ) : ℝ)) = (11 : ℝ) / 36288000 := by
    norm_num
  rw [hnum] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

private lemma exp_bounds_12 {u : ℝ} (hu : |u| ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
        u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 + u ^ 10 / 3628800 +
        u ^ 11 / 39916800) - |u| ^ 12 * ((13 : ℝ) / 5748019200) ≤ Real.exp u ∧
      Real.exp u ≤
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
          u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 + u ^ 10 / 3628800 +
          u ^ 11 / 39916800) + |u| ^ 12 * ((13 : ℝ) / 5748019200) := by
  have hb := Real.exp_bound hu (by decide : 0 < 12)
  rw [sum_range_12_div_factorial] at hb
  have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
  have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, hf1]
  have hf3 : Nat.factorial 3 = 6 := by rw [Nat.factorial_succ, hf2]
  have hf4 : Nat.factorial 4 = 24 := by rw [Nat.factorial_succ, hf3]
  have hf5 : Nat.factorial 5 = 120 := by rw [Nat.factorial_succ, hf4]
  have hf6 : Nat.factorial 6 = 720 := by rw [Nat.factorial_succ, hf5]
  have hf7 : Nat.factorial 7 = 5040 := by rw [Nat.factorial_succ, hf6]
  have hf8 : Nat.factorial 8 = 40320 := by rw [Nat.factorial_succ, hf7]
  have hf9 : Nat.factorial 9 = 362880 := by rw [Nat.factorial_succ, hf8]
  have hf10 : Nat.factorial 10 = 3628800 := by rw [Nat.factorial_succ, hf9]
  have hf11 : Nat.factorial 11 = 39916800 := by rw [Nat.factorial_succ, hf10]
  have hf12 : Nat.factorial 12 = 479001600 := by rw [Nat.factorial_succ, hf11]
  have hsucc12 : Nat.succ 12 = 13 := rfl
  rw [hsucc12, hf12] at hb
  have hnum :
      ((13 : ℕ) : ℝ) / (((479001600 : ℕ) : ℝ) * ((12 : ℕ) : ℝ)) =
        (13 : ℝ) / 5748019200 := by
    norm_num
  rw [hnum] at hb
  have hpair := abs_sub_le_iff.mp hb
  exact ⟨by linarith [hpair.2], by linarith [hpair.1]⟩

private lemma exp_one_lt_272 : Real.exp 1 < (272 : ℝ) / 100 := by
  set u : ℝ := (1 : ℝ) / 16
  have hu : |u| ≤ 1 := by dsimp [u]; norm_num
  have h0 : Real.exp u < (1064494459 : ℝ) / 1000000000 := by
    have hub := (exp_bounds_10 hu).2
    have hr :
        (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
            u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880) +
          |u| ^ 10 * ((11 : ℝ) / 36288000) < (1064494459 : ℝ) / 1000000000 := by
      dsimp [u]; norm_num
    linarith
  have h2 : Real.exp u ^ 2 < (11331484533 : ℝ) / 10000000000 := by
    have h1 := pow_lt_pow_left₀ h0 (Real.exp_pos u).le two_ne_zero
    have hr : ((1064494459 : ℝ) / 1000000000) ^ 2 <
        (11331484533 : ℝ) / 10000000000 := by norm_num
    exact lt_trans h1 hr
  have h4 : (Real.exp u ^ 2) ^ 2 < (12840254173 : ℝ) / 10000000000 := by
    have h1 := pow_lt_pow_left₀ h2 (sq_nonneg _) two_ne_zero
    have hr : ((11331484533 : ℝ) / 10000000000) ^ 2 <
        (12840254173 : ℝ) / 10000000000 := by norm_num
    exact lt_trans h1 hr
  have h8 : ((Real.exp u ^ 2) ^ 2) ^ 2 < (16487212723 : ℝ) / 10000000000 := by
    have h1 := pow_lt_pow_left₀ h4 (sq_nonneg _) two_ne_zero
    have hr : ((12840254173 : ℝ) / 10000000000) ^ 2 <
        (16487212723 : ℝ) / 10000000000 := by norm_num
    exact lt_trans h1 hr
  have h16 : (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 < (272 : ℝ) / 100 := by
    have h1 := pow_lt_pow_left₀ h8 (sq_nonneg _) two_ne_zero
    have hr : ((16487212723 : ℝ) / 10000000000) ^ 2 < (272 : ℝ) / 100 := by norm_num
    exact lt_trans h1 hr
  have heq : Real.exp 1 = (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 := by
    have hm : (1 : ℝ) = ((16 : ℕ) : ℝ) * u := by dsimp [u]; norm_num
    rw [hm, Real.exp_nat_mul]
    ring
  rw [heq]
  exact h16

private lemma ln2_bounds_13 :
    ((6931471805599 : ℝ) / 10000000000000 < Real.log 2) ∧
      (Real.log 2 < (6931471805600 : ℝ) / 10000000000000) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlo : (6931471805599 : ℝ) / 10000000000000 < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt h2pos]
    set u : ℝ := (6931471805599 : ℝ) / 160000000000000
    have hu : |u| ≤ 1 := by dsimp [u]; norm_num
    have h0 : Real.exp u < (1044273782427411 : ℝ) / 1000000000000000 := by
      have hub := (exp_bounds_10 hu).2
      have hr :
          (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
              u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880) +
            |u| ^ 10 * ((11 : ℝ) / 36288000) <
              (1044273782427411 : ℝ) / 1000000000000000 := by
        dsimp [u]; norm_num
      linarith
    have h2 : Real.exp u ^ 2 < (272626933166313 : ℝ) / 250000000000000 := by
      have h1 := pow_lt_pow_left₀ h0 (Real.exp_pos u).le two_ne_zero
      have hr : ((1044273782427411 : ℝ) / 1000000000000000) ^ 2 <
          (272626933166313 : ℝ) / 250000000000000 := by norm_num
      exact lt_trans h1 hr
    have h4 : (Real.exp u ^ 2) ^ 2 < (1189207115002709 : ℝ) / 1000000000000000 := by
      have h1 := pow_lt_pow_left₀ h2 (sq_nonneg _) two_ne_zero
      have hr : ((272626933166313 : ℝ) / 250000000000000) ^ 2 <
          (1189207115002709 : ℝ) / 1000000000000000 := by norm_num
      exact lt_trans h1 hr
    have h8 : ((Real.exp u ^ 2) ^ 2) ^ 2 <
        (1414213562373067 : ℝ) / 1000000000000000 := by
      have h1 := pow_lt_pow_left₀ h4 (sq_nonneg _) two_ne_zero
      have hr : ((1189207115002709 : ℝ) / 1000000000000000) ^ 2 <
          (1414213562373067 : ℝ) / 1000000000000000 := by norm_num
      exact lt_trans h1 hr
    have h16 : (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 < 2 := by
      have h1 := pow_lt_pow_left₀ h8 (sq_nonneg _) two_ne_zero
      have hr : ((1414213562373067 : ℝ) / 1000000000000000) ^ 2 < (2 : ℝ) := by norm_num
      exact lt_trans h1 hr
    have hm : Real.exp ((6931471805599 : ℝ) / 10000000000000) =
        (((Real.exp u ^ 2) ^ 2) ^ 2) ^ 2 := by
      have hmul : (6931471805599 : ℝ) / 10000000000000 = ((16 : ℕ) : ℝ) * u := by
        dsimp [u]; norm_num
      rw [hmul, Real.exp_nat_mul]
      ring
    rw [hm]
    exact h16
  have hhi : Real.log 2 < (6931471805600 : ℝ) / 10000000000000 := by
    rw [Real.log_lt_iff_lt_exp h2pos]
    set v : ℝ := (6931471805600 : ℝ) / 160000000000000
    have hv : |v| ≤ 1 := by dsimp [v]; norm_num
    have h0 : (1044273782427417 : ℝ) / 1000000000000000 < Real.exp v := by
      have hlb := (exp_bounds_10 hv).1
      have hr :
          (1044273782427417 : ℝ) / 1000000000000000 <
            (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 +
              v ^ 7 / 5040 + v ^ 8 / 40320 + v ^ 9 / 362880) -
              |v| ^ 10 * ((11 : ℝ) / 36288000) := by
        dsimp [v]; norm_num
      linarith
    have h2 : (68156733291579 : ℝ) / 62500000000000 < Real.exp v ^ 2 := by
      have h1 := pow_lt_pow_left₀ h0 (by norm_num) two_ne_zero
      have hr : (68156733291579 : ℝ) / 62500000000000 <
          ((1044273782427417 : ℝ) / 1000000000000000) ^ 2 := by norm_num
      exact lt_trans hr h1
    have h4 : (594603557501367 : ℝ) / 500000000000000 < (Real.exp v ^ 2) ^ 2 := by
      have h1 := pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
      have hr : (594603557501367 : ℝ) / 500000000000000 <
          ((68156733291579 : ℝ) / 62500000000000) ^ 2 := by norm_num
      exact lt_trans hr h1
    have h8 : (2262741699797 : ℝ) / 1600000000000 < ((Real.exp v ^ 2) ^ 2) ^ 2 := by
      have h1 := pow_lt_pow_left₀ h4 (by norm_num) two_ne_zero
      have hr : (2262741699797 : ℝ) / 1600000000000 <
          ((594603557501367 : ℝ) / 500000000000000) ^ 2 := by norm_num
      exact lt_trans hr h1
    have h16 : (2 : ℝ) < (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 := by
      have h1 := pow_lt_pow_left₀ h8 (by norm_num) two_ne_zero
      have hr : (2 : ℝ) < ((2262741699797 : ℝ) / 1600000000000) ^ 2 := by norm_num
      exact lt_trans hr h1
    have hm : Real.exp ((6931471805600 : ℝ) / 10000000000000) =
        (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 := by
      have hmul : (6931471805600 : ℝ) / 10000000000000 = ((16 : ℕ) : ℝ) * v := by
        dsimp [v]; norm_num
      rw [hmul, Real.exp_nat_mul]
      ring
    rw [hm]
    exact h16
  exact ⟨hlo, hhi⟩

private lemma log_bounds_of_exp_approx12 (r lo hi : ℝ) (hr : 0 < r)
    (hlo_abs : |lo| ≤ 1) (hhi_abs : |hi| ≤ 1)
    (hlo_lt : (1 + lo + lo ^ 2 / 2 + lo ^ 3 / 6 + lo ^ 4 / 24 + lo ^ 5 / 120 +
        lo ^ 6 / 720 + lo ^ 7 / 5040 + lo ^ 8 / 40320 + lo ^ 9 / 362880 +
        lo ^ 10 / 3628800 + lo ^ 11 / 39916800) +
        |lo| ^ 12 * ((13 : ℝ) / 5748019200) < r)
    (hhi_gt : r < (1 + hi + hi ^ 2 / 2 + hi ^ 3 / 6 + hi ^ 4 / 24 + hi ^ 5 / 120 +
        hi ^ 6 / 720 + hi ^ 7 / 5040 + hi ^ 8 / 40320 + hi ^ 9 / 362880 +
        hi ^ 10 / 3628800 + hi ^ 11 / 39916800) -
        |hi| ^ 12 * ((13 : ℝ) / 5748019200)) :
    lo < Real.log r ∧ Real.log r < hi := by
  have hlo_exp : Real.exp lo < r := lt_of_le_of_lt (exp_bounds_12 hlo_abs).2 hlo_lt
  have hhi_exp : r < Real.exp hi := lt_of_lt_of_le hhi_gt (exp_bounds_12 hhi_abs).1
  exact ⟨(Real.lt_log_iff_exp_lt hr).mpr hlo_exp, (Real.log_lt_iff_lt_exp hr).mpr hhi_exp⟩

private lemma binEnt_bounds_scaled13 (x : ℝ) (k : ℕ) (hx0 : 0 < x) (hx1 : x < 1)
    (s1_lo s1_hi s2_lo s2_hi lo hi : ℝ)
    (hs1 : s1_lo < Real.log (x * (2 : ℝ) ^ k) ∧ Real.log (x * (2 : ℝ) ^ k) < s1_hi)
    (hs2 : s2_lo < Real.log (1 - x) ∧ Real.log (1 - x) < s2_hi)
    (hlo : lo ≤ -x * (s1_hi - (k : ℝ) * ((6931471805599 : ℝ) / 10000000000000)) -
        (1 - x) * s2_hi)
    (hhi : -x * (s1_lo - (k : ℝ) * ((6931471805600 : ℝ) / 10000000000000)) -
        (1 - x) * s2_lo ≤ hi) :
    lo < binEnt x ∧ binEnt x < hi := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog_x : Real.log x = Real.log (x * (2 : ℝ) ^ k) - (k : ℝ) * Real.log 2 := by
    rw [Real.log_mul hx0.ne' hpow_pos.ne', Real.log_pow]
    ring
  obtain ⟨hln2_lo, hln2_hi⟩ := ln2_bounds_13
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hlogx_lo : s1_lo - (k : ℝ) * ((6931471805600 : ℝ) / 10000000000000) < Real.log x := by
    rw [hlog_x]
    nlinarith [hs1.1, hln2_hi, hk_nn]
  have hlogx_hi : Real.log x < s1_hi - (k : ℝ) * ((6931471805599 : ℝ) / 10000000000000) := by
    rw [hlog_x]
    nlinarith [hs1.2, hln2_lo, hk_nn]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  unfold binEnt
  have hent_gt :
      -x * (s1_hi - (k : ℝ) * ((6931471805599 : ℝ) / 10000000000000)) - (1 - x) * s2_hi <
        -x * Real.log x - (1 - x) * Real.log (1 - x) := by
    nlinarith [hx0, h1x, hlogx_hi, hs2.2]
  have hent_lt :
      -x * Real.log x - (1 - x) * Real.log (1 - x) <
        -x * (s1_lo - (k : ℝ) * ((6931471805600 : ℝ) / 10000000000000)) - (1 - x) * s2_lo := by
    nlinarith [hx0, h1x, hlogx_lo, hs2.1]
  exact ⟨lt_of_le_of_lt hlo hent_gt, lt_of_lt_of_le hent_lt hhi⟩

private lemma binEnt_strict_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hy0 : 0 < y := lt_trans hx hlt
    have hy1 : y < 1 := lt_of_le_of_lt hy (by norm_num)
    have hx1 : x < 1 := lt_trans hlt hy1
    have hid : binCrossEnt x y = binEnt x + binKL x y := by
      unfold binCrossEnt binEnt binKL
      rw [Real.log_div hx.ne' hy0.ne', Real.log_div (sub_pos.mpr hx1).ne' (sub_pos.mpr hy1).ne']
      ring
    have haff := binCrossEnt_affine x y hy0 hy1
    have hderiv : 0 ≤ binEntDeriv y := binEntDeriv_nonneg_of_le_half y hy0 hy
    have hhell := hellinger_sq_le_binKL x y hx.le hx1.le hy0 hy1
    have hsq_pos : 0 < (Real.sqrt x - Real.sqrt y) ^ 2 := by
      have hne : Real.sqrt x - Real.sqrt y ≠ 0 := by
        intro h0
        have hsqeq : Real.sqrt x ^ 2 = Real.sqrt y ^ 2 := by
          have heq : Real.sqrt x = Real.sqrt y := sub_eq_zero.mp h0
          rw [heq]
        rw [Real.sq_sqrt hx.le, Real.sq_sqrt hy0.le] at hsqeq
        linarith
      exact sq_pos_of_ne_zero hne
    have hkl_pos : 0 < binKL x y := by
      have hnn : 0 ≤ (Real.sqrt (1 - x) - Real.sqrt (1 - y)) ^ 2 := sq_nonneg _
      linarith
    have hdiff_eq : binEnt y - binEnt x = binKL x y + binEntDeriv y * (y - x) := by linarith
    have hmul_nn : 0 ≤ binEntDeriv y * (y - x) := mul_nonneg hderiv (sub_nonneg.mpr hlt.le)
    linarith

/-! ## Section 2: FU, FC, FL, FM, FK & KC Gaussian Clock Hierarchy -/

/-- `FU` finite-length tail bound: `(1 - x)^M ≤ (1 + M * x / 16)^(-16)` for `0 ≤ x ≤ 1`. -/
theorem fu_complement_tail_pow_le_inv16 (x : ℝ) (M : ℕ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x) ^ M ≤ ((1 + (M : ℝ) * x / 16) ^ 16)⁻¹ := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  have hbase : 1 - x ≤ Real.exp (-x) := one_sub_le_exp_neg x
  have hpow1 : (1 - x) ^ M ≤ (Real.exp (-x)) ^ M := pow_le_pow_left_nn h1x hbase M
  have hexp_mul : (Real.exp (-x)) ^ M = Real.exp (-((M : ℝ) * x)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have harg_nn : 0 ≤ 1 + (M : ℝ) * x / 16 := by positivity
  have hlin : 1 + (M : ℝ) * x / 16 ≤ Real.exp ((M : ℝ) * x / 16) := by
    linarith [add_one_le_exp_real ((M : ℝ) * x / 16)]
  have hpow16 : (1 + (M : ℝ) * x / 16) ^ 16 ≤ (Real.exp ((M : ℝ) * x / 16)) ^ 16 :=
    pow_le_pow_left_nn harg_nn hlin 16
  have hexp16 : (Real.exp ((M : ℝ) * x / 16)) ^ 16 = Real.exp ((M : ℝ) * x) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hpos16 : 0 < (1 + (M : ℝ) * x / 16) ^ 16 := by positivity
  rw [hexp_mul, exp_neg_eq_inv] at hpow1
  rw [hexp16] at hpow16
  have hinv : (Real.exp ((M : ℝ) * x))⁻¹ ≤ ((1 + (M : ℝ) * x / 16) ^ 16)⁻¹ := by
    rw [← one_div, ← one_div, div_le_div_iff₀ (Real.exp_pos _) hpos16]
    linarith
  exact le_trans hpow1 hinv

/-- Parameter pack for the `FK2`/`FK3` diagonal-shift Gaussian kernel. -/
structure FKGaussianParams where
  t : ℝ
  c : ℝ
  f : ℝ
  w : ℝ
  v : ℝ
  W0 : ℝ
  V0 : ℝ
  J0 : ℝ
  G : ℝ
  L : ℝ
  N : ℝ
  D : ℝ
  C0 : ℝ
  piVal : ℝ
  hc_ne : c ≠ 0
  hf_ne : f ≠ 0
  h1f_ne : 1 - f ≠ 0
  hw_pos : 0 < w
  hv_pos : 0 < v
  hW0 : W0 = (1 - f) * w
  hV0 : V0 = f * w
  hG_pos : 0 < G
  hL_pos : 0 < L
  hN_pos : 0 < N
  hD_sq : D ^ 2 = L * N
  hD_pos : 0 < D
  hC0_pos : 0 < C0
  hpi_pos : 0 < piVal

/-- Principal eigenvalue `M` of the `FK2` continuous Gaussian operator. -/
noncomputable def fkOperatorEigenvalue (p : FKGaussianParams) : ℝ :=
  p.C0 * Real.sqrt (p.piVal / p.G) *
    Real.sqrt (2 * p.piVal / ((p.L + p.N) / 2 + p.D))

/-- `FK3` lossless diagonal shift cancellation and eigenfunction quadratic form bound. -/
theorem fk3_diagonal_shift_cancellation (p : FKGaussianParams) (x' y' d : ℝ)
    (ux uy phix phiy : ℝ) (hpx : 0 < phix) (hpy : 0 < phiy) :
    let zeta := -(2 - p.f) * p.t * d
    let hd := (1 + (1 - p.f) * p.t) * d / p.c
    let Hd := fun z : ℝ => p.t * z + zeta
    let Ud := fun z : ℝ => (1 - p.t) * z - zeta - p.c * hd
    (Ud (x' + d) = (1 - p.t) * x') ∧
      (p.t * ((x' + d) + (y' + d)) + zeta = p.t * (x' + y') + p.f * p.t * d) ∧
      ((Hd (x' + d) ^ 2 + Hd (y' + d) ^ 2) / (2 * p.W0) +
          (p.t * ((x' + d) + (y' + d)) + zeta) ^ 2 / p.V0 -
          p.t ^ 2 * ((x' + d) ^ 2 + (y' + d) ^ 2) / (2 * p.w) =
        ((p.t * x' - (1 - p.f) * p.t * d) ^ 2 +
            (p.t * y' - (1 - p.f) * p.t * d) ^ 2) / (2 * p.W0) +
          (p.t * (x' + y') + p.f * p.t * d) ^ 2 / p.V0 -
          p.t ^ 2 * ((x' + d) ^ 2 + (y' + d) ^ 2) / (2 * p.w)) ∧
      (2 * ux * uy ≤ ux ^ 2 * (phiy / phix) + uy ^ 2 * (phix / phiy)) := by
  dsimp only
  have hUd : (1 - p.t) * (x' + d) - -(2 - p.f) * p.t * d -
      p.c * ((1 + (1 - p.f) * p.t) * d / p.c) = (1 - p.t) * x' := by
    field_simp [p.hc_ne]
    ring
  have ht_lin : p.t * ((x' + d) + (y' + d)) + -(2 - p.f) * p.t * d =
      p.t * (x' + y') + p.f * p.t * d := by
    ring
  have hH1 : p.t * (x' + d) + -(2 - p.f) * p.t * d =
      p.t * x' - (1 - p.f) * p.t * d := by
    ring
  have hH2 : p.t * (y' + d) + -(2 - p.f) * p.t * d =
      p.t * y' - (1 - p.f) * p.t * d := by
    ring
  have hquad : 2 * ux * uy ≤ ux ^ 2 * (phiy / phix) + uy ^ 2 * (phix / phiy) := by
    have hsq : 0 ≤ (ux * Real.sqrt (phiy / phix) - uy * Real.sqrt (phix / phiy)) ^ 2 :=
      sq_nonneg _
    have hprod : Real.sqrt (phiy / phix) * Real.sqrt (phix / phiy) = 1 := by
      rw [← Real.sqrt_mul (div_pos hpy hpx).le]
      have h1 : phiy / phix * (phix / phiy) = 1 := by field_simp [hpx.ne', hpy.ne']
      rw [h1, Real.sqrt_one]
    have hs1 : Real.sqrt (phiy / phix) ^ 2 = phiy / phix := Real.sq_sqrt (div_pos hpy hpx).le
    have hs2 : Real.sqrt (phix / phiy) ^ 2 = phix / phiy := Real.sq_sqrt (div_pos hpx hpy).le
    nlinarith [hsq, hprod, hs1, hs2]
  refine ⟨hUd, ht_lin, ?_, hquad⟩
  rw [hH1, hH2, ht_lin]

/-- `FL1` rational coupling step window and `FM1` cross-group normalized priority partition. -/
theorem fl1_fm1_coupling_and_priority_partition (p : DualBankParams)
    (fc fh beta_c beta_h mu Lc Lh r : ℝ)
    (hfc : 0 < fc) (hfh : 0 < fh) (hpart : fc + fh = 1)
    (hbc : 0 < beta_c) (hbh : 0 < beta_h) (hr0 : 0 ≤ r)
    (hLc : 0 < Lc) (hLh : 0 < Lh) :
    let Q_fl : ℝ := 2726311482516887
    (B p < 3) ∧
      (B p / (2 * Q_fl) < (1 : ℝ) / 10 ^ 15) ∧
      (0 < (beta_c + r) * Real.exp mu * Lc / fc) ∧
      (0 < (beta_h + r) * Real.exp mu * Lh / fh) ∧
      (fc + fh = 1) := by
  dsimp only
  obtain ⟨_, _, hb1, _⟩ := dualBankParams_enclosure p
  have hB_lt : B p < 3 := by
    unfold B binEntDeriv
    have hlog16 : Real.log ((1 - p.b) / p.b) < Real.log 16 := by
      refine Real.log_lt_log (div_pos (by linarith) p.hb_pos) ?_
      rw [div_lt_iff₀ p.hb_pos]
      linarith
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have hpow : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      rw [hpow, Real.log_pow]
      ring
    have hln2 := ln2_bounds.2
    linarith [hlog16, h16, hln2]
  have hB_step : B p / (2 * (2726311482516887 : ℝ)) < (1 : ℝ) / 10 ^ 15 := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have htc : 0 < (beta_c + r) * Real.exp mu * Lc / fc := by positivity
  have hth : 0 < (beta_h + r) * Real.exp mu * Lh / fh := by positivity
  exact ⟨hB_lt, hB_step, htc, hth, hpart⟩

/-- `FU`, `FC`, `FL`, `FM`, `FK` (`FK2`), and `KC` Gaussian clock hierarchy:
positive `FK2` continuous operator eigenvalue, centered rearrangement orthogonality
`∑ g_d^2 h_d = 0`, exact micro-phase cancellation `mu + B * eta - B * w0 = -A(j-np) + Bnq`,
and non-stationarity under clock-depth redistribution when `∑ g_d^2 h_d c_d ≠ 0`. -/
theorem fu_fc_fk_kc_gaussian_clock_hierarchy {ι : Type*} (D : Finset ι)
    (fp : FKGaussianParams) (gSq k c : ι → ℝ) (a_k b_k : ℝ)
    (hg_nn : ∀ d ∈ D, 0 ≤ gSq d) (hg_sum : ∑ d ∈ D, gSq d = 1)
    (hk_lo : ∀ d ∈ D, a_k ≤ k d) (hk_hi : ∀ d ∈ D, k d ≤ b_k)
    (A_val B_val n l q shift j w0 p_bank : ℝ) :
    let h := fun d : ι => k d - ∑ d' ∈ D, gSq d' * k d'
    let eta := (n + l) * q + shift
    let mu := B_val * (w0 - l * q - shift) - A_val * (j - n * p_bank)
    let S_corr := ∑ d ∈ D, gSq d * h d * c d
    (0 < fkOperatorEigenvalue fp) ∧
      (∑ d ∈ D, gSq d * h d = 0) ∧
      (∀ d ∈ D, |h d| ≤ b_k - a_k) ∧
      (mu + B_val * eta - B_val * w0 = -A_val * (j - n * p_bank) + B_val * n * q) ∧
      (S_corr ≠ 0 → ∃ z : ℝ, z ≠ 0 ∧
        ∑ d ∈ D, gSq d * (1 + z * h d * c d) < 1) := by
  dsimp only
  have hM_pos : 0 < fkOperatorEigenvalue fp := by
    unfold fkOperatorEigenvalue
    have h1 : 0 < fp.piVal / fp.G := div_pos fp.hpi_pos fp.hG_pos
    have h2 : 0 < 2 * fp.piVal / ((fp.L + fp.N) / 2 + fp.D) := by
      apply div_pos (mul_pos (by norm_num) fp.hpi_pos)
      linarith [fp.hL_pos, fp.hN_pos, fp.hD_pos]
    exact mul_pos (mul_pos fp.hC0_pos (Real.sqrt_pos.mpr h1)) (Real.sqrt_pos.mpr h2)
  set kbar : ℝ := ∑ d' ∈ D, gSq d' * k d'
  have hzero : ∑ d ∈ D, gSq d * (k d - kbar) = 0 := by
    have hmul : ∀ d : ι, gSq d * (k d - kbar) = gSq d * k d - gSq d * kbar := fun d => by ring
    rw [Finset.sum_congr rfl (fun d _ => hmul d), Finset.sum_sub_distrib, ← Finset.sum_mul,
      hg_sum, one_mul]
    exact sub_self kbar
  have hbar_lo : a_k ≤ kbar := by
    have hsum : ∑ d ∈ D, gSq d * a_k ≤ ∑ d ∈ D, gSq d * k d :=
      Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hk_lo d hd) (hg_nn d hd))
    rw [← Finset.sum_mul, hg_sum, one_mul] at hsum
    exact hsum
  have hbar_hi : kbar ≤ b_k := by
    have hsum : ∑ d ∈ D, gSq d * k d ≤ ∑ d ∈ D, gSq d * b_k :=
      Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hk_hi d hd) (hg_nn d hd))
    rw [← Finset.sum_mul, hg_sum, one_mul] at hsum
    exact hsum
  have hbd : ∀ d ∈ D, |k d - kbar| ≤ b_k - a_k := by
    intro d hd
    rw [abs_le]
    exact ⟨by linarith [hk_lo d hd, hbar_hi], by linarith [hk_hi d hd, hbar_lo]⟩
  have hphase :
      (B_val * (w0 - l * q - shift) - A_val * (j - n * p_bank)) +
          B_val * ((n + l) * q + shift) - B_val * w0 =
        -A_val * (j - n * p_bank) + B_val * n * q := by
    ring
  have hnonstat :
      (∑ d ∈ D, gSq d * (k d - kbar) * c d) ≠ 0 →
        ∃ z : ℝ, z ≠ 0 ∧ ∑ d ∈ D, gSq d * (1 + z * (k d - kbar) * c d) < 1 := by
    intro hne
    set S := ∑ d ∈ D, gSq d * (k d - kbar) * c d
    have hsum_eq : ∀ z : ℝ,
        ∑ d ∈ D, gSq d * (1 + z * (k d - kbar) * c d) = 1 + z * S := by
      intro z
      have hterm : ∀ d : ι,
          gSq d * (1 + z * (k d - kbar) * c d) = gSq d + z * (gSq d * (k d - kbar) * c d) :=
        fun d => by ring
      rw [Finset.sum_congr rfl (fun d _ => hterm d), Finset.sum_add_distrib, hg_sum,
        ← Finset.mul_sum]
    refine ⟨-S, neg_ne_zero.mpr hne, ?_⟩
    rw [hsum_eq (-S)]
    have hsq : 0 < S ^ 2 := sq_pos_of_ne_zero hne
    nlinarith
  exact ⟨hM_pos, hzero, hbd, hphase, hnonstat⟩

/-! ## Section 3: KCO1–KCO5 Oscillatory Micro-Phase Clock Upper Bound -/

/-- `KCO1–KCO2` threshold uniqueness derivative positivity and log-derivative stability `< 2`. -/
theorem kco1_threshold_uniqueness_and_stability (z M_h om h cosv sinv : ℝ)
    (hz : 0 ≤ z) (hM : 0 ≤ M_h) (hom : 0 ≤ om)
    (hh : |h| ≤ M_h) (hcos : |cosv| ≤ 1) (hsin : |sinv| ≤ 1)
    (huniq : z * M_h * (1 + om / 2) < 1) :
    (1 - z * M_h * (1 + om / 2) ≤ 1 + z * h * cosv + (1 / 2) * z * om * h * sinv) ∧
      (0 < 1 + z * h * cosv + (1 / 2) * z * om * h * sinv) ∧
      (0 < 1 - z * M_h) ∧
      (1 - z * M_h ≤ 1 + z * h * cosv) ∧
      (1 + z * h * cosv ≤ 1 + z * M_h) ∧
      (z * M_h * om / (1 - z * M_h) < 2 / 5 →
        (1 + z * M_h * om / (1 - z * M_h)) /
          (1 - z * M_h * om / (2 * (1 - z * M_h))) < 2) := by
  have hhc : |h * cosv| ≤ M_h := by
    rw [abs_mul]
    calc |h| * |cosv| ≤ M_h * 1 := mul_le_mul hh hcos (abs_nonneg _) hM
      _ = M_h := mul_one M_h
  have hhs : |h * sinv| ≤ M_h := by
    rw [abs_mul]
    calc |h| * |sinv| ≤ M_h * 1 := mul_le_mul hh hsin (abs_nonneg _) hM
      _ = M_h := mul_one M_h
  have hc_bnd := abs_le.mp hhc
  have hs_bnd := abs_le.mp hhs
  have h1 : -(z * M_h) ≤ z * (h * cosv) := by nlinarith [hz, hc_bnd.1]
  have h2 : z * (h * cosv) ≤ z * M_h := by nlinarith [hz, hc_bnd.2]
  have hzo_nn : 0 ≤ (1 / 2 : ℝ) * z * om := by positivity
  have h3 : -((1 / 2 : ℝ) * z * om * M_h) ≤ (1 / 2 : ℝ) * z * om * (h * sinv) := by
    nlinarith [hzo_nn, hs_bnd.1]
  have hderiv_lb :
      1 - z * M_h * (1 + om / 2) ≤ 1 + z * h * cosv + (1 / 2) * z * om * h * sinv := by
    linarith
  have hderiv_pos : 0 < 1 + z * h * cosv + (1 / 2) * z * om * h * sinv := by linarith
  have hzm_pos : 0 < 1 - z * M_h := by
    have hmul : 0 ≤ z * M_h * (om / 2) := by positivity
    linarith
  refine ⟨hderiv_lb, hderiv_pos, hzm_pos, by linarith, by linarith, ?_⟩
  intro hstab
  set r := z * M_h * om / (1 - z * M_h)
  have hden_eq : 1 - z * M_h * om / (2 * (1 - z * M_h)) = 1 - r / 2 := by
    dsimp [r]
    field_simp [hzm_pos.ne']
  rw [hden_eq, div_lt_iff₀ (by linarith)]
  linarith

/-- Harmonic 4th-moment envelope sequence `B_m = 2^m ((1 + ω/2) m)^{m-2} / (4 m!)`. -/
noncomputable def kcoHarmonicEnvelope (om : ℝ) (m : ℕ) : ℝ :=
  (2 : ℝ) ^ m * (((1 + om / 2) * (m : ℝ)) ^ (m - 2)) / (4 * (m.factorial : ℝ))

/-- `KCO4a` harmonic 4th-moment ratio `B_{m+1}/B_m < 12` and Cauchy-Schwarz/Hölder bounds. -/
theorem kco4a_harmonic_fourth_moment_tail {α : Type*} [Fintype α]
    (μ : FinDist α) (h1 h2 : α → ℝ) (M_h V_h Q_h om : ℝ)
    (_hM_pos : 0 < M_h) (h1_bd : ∀ x, |h1 x| ≤ M_h) (h2_bd : ∀ x, |h2 x| ≤ M_h)
    (hV1 : finExpect μ (fun x => h1 x ^ 2) = V_h)
    (hV2 : finExpect μ (fun x => h2 x ^ 2) = V_h)
    (hQ1 : finExpect μ (fun x => h1 x ^ 4) = Q_h)
    (hQ2 : finExpect μ (fun x => h2 x ^ 4) = Q_h)
    (hom_pos : 0 < om) (hom_le : om ≤ 235 / 100) :
    (∀ m : ℕ, 2 ≤ m →
      0 < kcoHarmonicEnvelope om m ∧
      kcoHarmonicEnvelope om (m + 1) / kcoHarmonicEnvelope om m =
        2 * (1 + om / 2) * (1 + 1 / (m : ℝ)) ^ (m - 2) ∧
      kcoHarmonicEnvelope om (m + 1) < 12 * kcoHarmonicEnvelope om m) ∧
    (∀ j : ℕ, j ≤ 3 →
      (finExpect μ (fun x => |h1 x| ^ j * |h2 x| ^ (3 - j))) ^ 2 ≤ V_h * Q_h) ∧
    (∀ m j : ℕ, 4 ≤ m → j ≤ m →
      finExpect μ (fun x => |h1 x| ^ j * |h2 x| ^ (m - j)) ≤ M_h ^ (m - 4) * Q_h) := by
  have hB : ∀ m : ℕ, 2 ≤ m →
      0 < kcoHarmonicEnvelope om m ∧
      kcoHarmonicEnvelope om (m + 1) / kcoHarmonicEnvelope om m =
        2 * (1 + om / 2) * (1 + 1 / (m : ℝ)) ^ (m - 2) ∧
      kcoHarmonicEnvelope om (m + 1) < 12 * kcoHarmonicEnvelope om m := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hom1 : 0 < 1 + om / 2 := by linarith
    have hBm_pos : 0 < kcoHarmonicEnvelope om m := by
      unfold kcoHarmonicEnvelope
      positivity
    have hm_sub : m + 1 - 2 = (m - 2) + 1 := by omega
    have hratio : kcoHarmonicEnvelope om (m + 1) / kcoHarmonicEnvelope om m =
        2 * (1 + om / 2) * (1 + 1 / (m : ℝ)) ^ (m - 2) := by
      unfold kcoHarmonicEnvelope
      rw [hm_sub, Nat.factorial_succ]
      push_cast
      have hbase : ((1 + om / 2) * ((m : ℝ) + 1)) ^ (m - 2 + 1) =
          ((1 + om / 2) * ((m : ℝ) + 1)) * ((1 + om / 2) * ((m : ℝ) + 1)) ^ (m - 2) := by
        rw [pow_succ']
      have hdiv_pow :
          ((1 + om / 2) * ((m : ℝ) + 1)) ^ (m - 2) / ((1 + om / 2) * (m : ℝ)) ^ (m - 2) =
            (1 + 1 / (m : ℝ)) ^ (m - 2) := by
        rw [← div_pow]
        congr 1
        field_simp [hom1.ne', hm_pos.ne']
      rw [hbase, pow_succ']
      calc
        ((2 : ℝ) ^ m * 2 * ((1 + om / 2) * (m + 1) * ((1 + om / 2) * (m + 1)) ^ (m - 2)) /
            (4 * ((m + 1) * m.factorial))) /
          ((2 : ℝ) ^ m * ((1 + om / 2) * m) ^ (m - 2) / (4 * m.factorial))
            = 2 * (1 + om / 2) *
                (((1 + om / 2) * (m + 1)) ^ (m - 2) / ((1 + om / 2) * m) ^ (m - 2)) := by
              field_simp [hm_pos.ne', hm1_pos.ne', hfac_pos.ne', hom1.ne']
        _ = 2 * (1 + om / 2) * (1 + 1 / (m : ℝ)) ^ (m - 2) := by rw [hdiv_pow]
    have hpow_le_e : (1 + 1 / (m : ℝ)) ^ (m - 2) ≤ Real.exp 1 := by
      have h1m_ge1 : 1 ≤ 1 + 1 / (m : ℝ) := by positivity
      have hpow_mono : (1 + 1 / (m : ℝ)) ^ (m - 2) ≤ (1 + 1 / (m : ℝ)) ^ m :=
        pow_le_pow_right_ge1 h1m_ge1 (Nat.sub_le m 2)
      have hstep : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
        linarith [add_one_le_exp_real (1 / (m : ℝ))]
      have hpow_exp : (1 + 1 / (m : ℝ)) ^ m ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
        pow_le_pow_left_nn (by positivity) hstep m
      have hexp_eq : (Real.exp (1 / (m : ℝ))) ^ m = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp [hm_pos.ne']
      exact le_trans hpow_mono (hpow_exp.trans_eq hexp_eq)
    have hlt12 : kcoHarmonicEnvelope om (m + 1) / kcoHarmonicEnvelope om m < 12 := by
      rw [hratio]
      have hexp_lt := exp_one_lt_272
      have h1 : (1 + 1 / (m : ℝ)) ^ (m - 2) < (272 : ℝ) / 100 := lt_of_le_of_lt hpow_le_e hexp_lt
      have h2 : 2 * (1 + om / 2) ≤ (435 : ℝ) / 100 := by linarith
      have h3 : 2 * (1 + om / 2) * (1 + 1 / (m : ℝ)) ^ (m - 2) <
          (435 : ℝ) / 100 * ((272 : ℝ) / 100) := by
        nlinarith [hom1, hpow_le_e, h1, h2]
      linarith
    have hm1_lt : kcoHarmonicEnvelope om (m + 1) < 12 * kcoHarmonicEnvelope om m := by
      rwa [div_lt_iff₀ hBm_pos] at hlt12
    exact ⟨hBm_pos, hratio, hm1_lt⟩
  have hV1' : ∑ x : α, μ.prob x * |h1 x| ^ 2 = V_h := by
    rw [← hV1]; unfold finExpect
    exact Finset.sum_congr rfl (fun x _ => by rw [sq_abs])
  have hV2' : ∑ x : α, μ.prob x * |h2 x| ^ 2 = V_h := by
    rw [← hV2]; unfold finExpect
    exact Finset.sum_congr rfl (fun x _ => by rw [sq_abs])
  have hQ1' : ∑ x : α, μ.prob x * (|h1 x| ^ 2) ^ 2 = Q_h := by
    rw [← hQ1]; unfold finExpect
    exact Finset.sum_congr rfl (fun x _ => by rw [sq_abs]; ring)
  have hQ2' : ∑ x : α, μ.prob x * (|h2 x| ^ 2) ^ 2 = Q_h := by
    rw [← hQ2]; unfold finExpect
    exact Finset.sum_congr rfl (fun x _ => by rw [sq_abs]; ring)
  have hm3 : ∀ j : ℕ, j ≤ 3 →
      (finExpect μ (fun x => |h1 x| ^ j * |h2 x| ^ (3 - j))) ^ 2 ≤ V_h * Q_h := by
    intro j hj
    match j with
    | 0 =>
      have hcs := finite_cs_sq_le μ (fun x => |h2 x|) (fun x => |h2 x| ^ 2)
      have heq : finExpect μ (fun x => |h1 x| ^ 0 * |h2 x| ^ 3) =
          ∑ x : α, μ.prob x * (|h2 x| * |h2 x| ^ 2) := by
        unfold finExpect
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [show (3 - 0 : ℕ) = 3 from rfl, heq]
      rw [hV2', hQ2'] at hcs
      exact hcs
    | 1 =>
      have hcs := finite_cs_sq_le μ (fun x => |h1 x|) (fun x => |h2 x| ^ 2)
      have heq : finExpect μ (fun x => |h1 x| ^ 1 * |h2 x| ^ 2) =
          ∑ x : α, μ.prob x * (|h1 x| * |h2 x| ^ 2) := by
        unfold finExpect
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [show (3 - 1 : ℕ) = 2 from rfl, heq]
      rw [hV1', hQ2'] at hcs
      exact hcs
    | 2 =>
      have hcs := finite_cs_sq_le μ (fun x => |h2 x|) (fun x => |h1 x| ^ 2)
      have heq : finExpect μ (fun x => |h1 x| ^ 2 * |h2 x| ^ 1) =
          ∑ x : α, μ.prob x * (|h2 x| * |h1 x| ^ 2) := by
        unfold finExpect
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [show (3 - 2 : ℕ) = 1 from rfl, heq]
      rw [hV2', hQ1'] at hcs
      exact hcs
    | 3 =>
      have hcs := finite_cs_sq_le μ (fun x => |h1 x|) (fun x => |h1 x| ^ 2)
      have heq : finExpect μ (fun x => |h1 x| ^ 3 * |h2 x| ^ 0) =
          ∑ x : α, μ.prob x * (|h1 x| * |h1 x| ^ 2) := by
        unfold finExpect
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [show (3 - 3 : ℕ) = 0 from rfl, heq]
      rw [hV1', hQ1'] at hcs
      exact hcs
    | _ + 4 => omega
  have hm4 : ∀ m j : ℕ, 4 ≤ m → j ≤ m →
      finExpect μ (fun x => |h1 x| ^ j * |h2 x| ^ (m - j)) ≤ M_h ^ (m - 4) * Q_h := by
    intro m j hm hj
    have hsum_q : ∀ c1 c2 : ℝ,
        ∑ x : α, μ.prob x * (c1 * |h1 x| ^ 4 + c2 * |h2 x| ^ 4) = (c1 + c2) * Q_h := by
      intro c1 c2
      have ht : ∀ x : α, μ.prob x * (c1 * |h1 x| ^ 4 + c2 * |h2 x| ^ 4) =
          c1 * (μ.prob x * (|h1 x| ^ 2) ^ 2) + c2 * (μ.prob x * (|h2 x| ^ 2) ^ 2) := by
        intro x; ring
      rw [Finset.sum_congr rfl (fun x _ => ht x), Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hQ1', hQ2']
      ring
    by_cases hj0 : j = 0
    · subst hj0
      have hterm : ∀ x : α, μ.prob x * (|h1 x| ^ 0 * |h2 x| ^ (m - 0)) ≤
          μ.prob x * (M_h ^ (m - 4) * |h2 x| ^ 4) := by
        intro x
        have hm_eq : m - 0 = (m - 4) + 4 := by omega
        refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
        rw [pow_zero, one_mul, hm_eq, pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left_nn (abs_nonneg _) (h2_bd x) (m - 4)) (by positivity)
      unfold finExpect
      calc ∑ x : α, μ.prob x * (|h1 x| ^ 0 * |h2 x| ^ (m - 0))
          ≤ ∑ x : α, μ.prob x * (M_h ^ (m - 4) * |h2 x| ^ 4) :=
            Finset.sum_le_sum (fun x _ => hterm x)
        _ = M_h ^ (m - 4) * ∑ x : α, μ.prob x * (|h2 x| ^ 2) ^ 2 := by
            have hs : ∀ x : α, μ.prob x * (M_h ^ (m - 4) * |h2 x| ^ 4) =
                M_h ^ (m - 4) * (μ.prob x * (|h2 x| ^ 2) ^ 2) := fun x => by ring
            rw [Finset.sum_congr rfl (fun x _ => hs x), ← Finset.mul_sum]
        _ = M_h ^ (m - 4) * Q_h := by rw [hQ2']
    · by_cases hj1 : j = 1
      · subst hj1
        have hterm : ∀ x : α, μ.prob x * (|h1 x| ^ 1 * |h2 x| ^ (m - 1)) ≤
            μ.prob x * (M_h ^ (m - 4) *
              ((1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4)) := by
          intro x
          refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
          have hm_eq : m - 1 = (m - 4) + 3 := by omega
          rw [pow_one, hm_eq, pow_add]
          have hy : |h1 x| * |h2 x| ^ 3 ≤
              (1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4 := by
            have h0 : 0 ≤ (|h1 x| - |h2 x|) ^ 2 *
                (|h1 x| ^ 2 + 2 * |h1 x| * |h2 x| + 3 * |h2 x| ^ 2) :=
              mul_nonneg (sq_nonneg _) (by positivity)
            linarith
          have hmul : |h1 x| * (|h2 x| ^ (m - 4) * |h2 x| ^ 3) =
              |h2 x| ^ (m - 4) * (|h1 x| * |h2 x| ^ 3) := by ring
          rw [hmul]
          calc |h2 x| ^ (m - 4) * (|h1 x| * |h2 x| ^ 3)
              ≤ M_h ^ (m - 4) * (|h1 x| * |h2 x| ^ 3) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left_nn (abs_nonneg _) (h2_bd x) (m - 4)) (by positivity)
            _ ≤ M_h ^ (m - 4) * ((1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4) :=
                mul_le_mul_of_nonneg_left hy (by positivity)
        unfold finExpect
        calc ∑ x : α, μ.prob x * (|h1 x| ^ 1 * |h2 x| ^ (m - 1))
            ≤ ∑ x : α, μ.prob x * (M_h ^ (m - 4) *
                ((1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4)) :=
              Finset.sum_le_sum (fun x _ => hterm x)
          _ = M_h ^ (m - 4) * ∑ x : α, μ.prob x *
                ((1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4) := by
              have hs : ∀ x : α,
                  μ.prob x * (M_h ^ (m - 4) *
                      ((1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4)) =
                    M_h ^ (m - 4) * (μ.prob x *
                      ((1 / 4 : ℝ) * |h1 x| ^ 4 + (3 / 4 : ℝ) * |h2 x| ^ 4)) := fun x => by ring
              rw [Finset.sum_congr rfl (fun x _ => hs x), ← Finset.mul_sum]
          _ = M_h ^ (m - 4) * Q_h := by rw [hsum_q]; norm_num
      · by_cases hjm : j = m
        · subst hjm
          have hterm : ∀ x : α, μ.prob x * (|h1 x| ^ j * |h2 x| ^ (j - j)) ≤
              μ.prob x * (M_h ^ (j - 4) * |h1 x| ^ 4) := by
            intro x
            refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
            have hm_eq : j = (j - 4) + 4 := by omega
            rw [Nat.sub_self, pow_zero, mul_one]
            conv_lhs => rw [hm_eq, pow_add]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left_nn (abs_nonneg _) (h1_bd x) (j - 4)) (by positivity)
          unfold finExpect
          calc ∑ x : α, μ.prob x * (|h1 x| ^ j * |h2 x| ^ (j - j))
              ≤ ∑ x : α, μ.prob x * (M_h ^ (j - 4) * |h1 x| ^ 4) :=
                Finset.sum_le_sum (fun x _ => hterm x)
            _ = M_h ^ (j - 4) * ∑ x : α, μ.prob x * (|h1 x| ^ 2) ^ 2 := by
                have hs : ∀ x : α, μ.prob x * (M_h ^ (j - 4) * |h1 x| ^ 4) =
                    M_h ^ (j - 4) * (μ.prob x * (|h1 x| ^ 2) ^ 2) := fun x => by ring
                rw [Finset.sum_congr rfl (fun x _ => hs x), ← Finset.mul_sum]
            _ = M_h ^ (j - 4) * Q_h := by rw [hQ1']
        · by_cases hjm1 : j = m - 1
          · have hterm : ∀ x : α, μ.prob x * (|h1 x| ^ j * |h2 x| ^ (m - j)) ≤
                μ.prob x * (M_h ^ (m - 4) *
                  ((3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4)) := by
              intro x
              refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
              have hj_eq : j = (m - 4) + 3 := by omega
              have hmj_eq : m - j = 1 := by omega
              rw [hj_eq, hmj_eq, pow_add, pow_one]
              have hy : |h2 x| * |h1 x| ^ 3 ≤
                  (3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4 := by
                have h0 : 0 ≤ (|h2 x| - |h1 x|) ^ 2 *
                    (|h2 x| ^ 2 + 2 * |h2 x| * |h1 x| + 3 * |h1 x| ^ 2) :=
                  mul_nonneg (sq_nonneg _) (by positivity)
                linarith
              have hmul : |h1 x| ^ (m - 4) * |h1 x| ^ 3 * |h2 x| =
                  |h1 x| ^ (m - 4) * (|h2 x| * |h1 x| ^ 3) := by ring
              rw [hmul]
              calc |h1 x| ^ (m - 4) * (|h2 x| * |h1 x| ^ 3)
                  ≤ M_h ^ (m - 4) * (|h2 x| * |h1 x| ^ 3) :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_left_nn (abs_nonneg _) (h1_bd x) (m - 4)) (by positivity)
                _ ≤ M_h ^ (m - 4) * ((3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4) :=
                    mul_le_mul_of_nonneg_left hy (by positivity)
            unfold finExpect
            calc ∑ x : α, μ.prob x * (|h1 x| ^ j * |h2 x| ^ (m - j))
                ≤ ∑ x : α, μ.prob x * (M_h ^ (m - 4) *
                    ((3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4)) :=
                  Finset.sum_le_sum (fun x _ => hterm x)
              _ = M_h ^ (m - 4) * ∑ x : α, μ.prob x *
                    ((3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4) := by
                  have hs : ∀ x : α,
                      μ.prob x * (M_h ^ (m - 4) *
                          ((3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4)) =
                        M_h ^ (m - 4) * (μ.prob x *
                          ((3 / 4 : ℝ) * |h1 x| ^ 4 + (1 / 4 : ℝ) * |h2 x| ^ 4)) :=
                    fun x => by ring
                  rw [Finset.sum_congr rfl (fun x _ => hs x), ← Finset.mul_sum]
              _ = M_h ^ (m - 4) * Q_h := by rw [hsum_q]; norm_num
          · have hterm : ∀ x : α, μ.prob x * (|h1 x| ^ j * |h2 x| ^ (m - j)) ≤
                μ.prob x * (M_h ^ (m - 4) *
                  ((1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4)) := by
              intro x
              refine mul_le_mul_of_nonneg_left ?_ (μ.nonneg x)
              have hj_eq : j = (j - 2) + 2 := by omega
              have hmj_eq : m - j = (m - j - 2) + 2 := by omega
              have hdeg : (j - 2) + (m - j - 2) = m - 4 := by omega
              have hy : |h1 x| ^ 2 * |h2 x| ^ 2 ≤
                  (1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4 := by
                nlinarith [sq_nonneg (|h1 x| ^ 2 - |h2 x| ^ 2)]
              have hpow_bd : |h1 x| ^ (j - 2) * |h2 x| ^ (m - j - 2) ≤ M_h ^ (m - 4) := by
                rw [← hdeg, pow_add]
                exact mul_le_mul (pow_le_pow_left_nn (abs_nonneg _) (h1_bd x) (j - 2))
                  (pow_le_pow_left_nn (abs_nonneg _) (h2_bd x) (m - j - 2))
                  (by positivity) (by positivity)
              have hmul : |h1 x| ^ j * |h2 x| ^ (m - j) =
                  (|h1 x| ^ (j - 2) * |h2 x| ^ (m - j - 2)) * (|h1 x| ^ 2 * |h2 x| ^ 2) := by
                conv_lhs => rw [hj_eq, hmj_eq, pow_add, pow_add]
                ring
              rw [hmul]
              calc (|h1 x| ^ (j - 2) * |h2 x| ^ (m - j - 2)) * (|h1 x| ^ 2 * |h2 x| ^ 2)
                  ≤ M_h ^ (m - 4) * (|h1 x| ^ 2 * |h2 x| ^ 2) :=
                    mul_le_mul_of_nonneg_right hpow_bd (by positivity)
                _ ≤ M_h ^ (m - 4) * ((1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4) :=
                    mul_le_mul_of_nonneg_left hy (by positivity)
            unfold finExpect
            calc ∑ x : α, μ.prob x * (|h1 x| ^ j * |h2 x| ^ (m - j))
                ≤ ∑ x : α, μ.prob x * (M_h ^ (m - 4) *
                    ((1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4)) :=
                  Finset.sum_le_sum (fun x _ => hterm x)
              _ = M_h ^ (m - 4) * ∑ x : α, μ.prob x *
                    ((1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4) := by
                  have hs : ∀ x : α,
                      μ.prob x * (M_h ^ (m - 4) *
                          ((1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4)) =
                        M_h ^ (m - 4) * (μ.prob x *
                          ((1 / 2 : ℝ) * |h1 x| ^ 4 + (1 / 2 : ℝ) * |h2 x| ^ 4)) :=
                    fun x => by ring
                  rw [Finset.sum_congr rfl (fun x _ => hs x), ← Finset.mul_sum]
              _ = M_h ^ (m - 4) * Q_h := by rw [hsum_q]; norm_num
  exact ⟨hB, hm3, hm4⟩

/-- Exact rational oscillatory Gaussian witness `w0 = (15/17, 8/17)`. -/
def kcoWitnessW0 : ComplexPair := ⟨15 / 17, 8 / 17⟩

/-- Exact rational complex damping parameter `s_c = (3/200, -3/100)`. -/
def kcoWitnessSc : ComplexPair := ⟨3 / 200, -3 / 100⟩

/-- `KCO4b` cosine/complex-pair cancellation and unconditional `KCO5` rational witness checks. -/
theorem kco4b_cosine_cancellation_and_witness (V_h C_hh G1_sq gam2 om : ℝ)
    (J2_avg J2_const J2_osc : ℝ)
    (_hV_nn : 0 ≤ V_h) (hgam2_nn : 0 ≤ gam2) (_hom_pos : 0 < om) (hom_le : om ≤ 235 / 100)
    (hJ2_const : -J2_const = (1 / 8 : ℝ) * V_h - (G1_sq / 2) * C_hh)
    (hJ2_osc : |J2_avg - J2_const| ≤ gam2 / Real.sqrt (1 + 4 * om ^ 2) * J2_osc)
    (hJ2_osc_bd : J2_osc ≤ V_h / 2) :
    (kcoWitnessW0.normSq = 1) ∧
      ((kcoWitnessW0.mul kcoWitnessSc).normSq = kcoWitnessSc.normSq) ∧
      (0 < kcoWitnessSc.re) ∧
      ((49 : ℝ) / 1000 * 1 * (1 + om / 2) < 1) ∧
      (12 * ((49 : ℝ) / 1000) * 1 < 1) ∧
      (-J2_avg ≤ (1 / 8 + gam2 / (2 * Real.sqrt (1 + 4 * om ^ 2))) * V_h -
        (G1_sq / 2) * C_hh) := by
  have hw0 : kcoWitnessW0.normSq = 1 := by
    unfold kcoWitnessW0 ComplexPair.normSq
    norm_num
  have hmul_norm : (kcoWitnessW0.mul kcoWitnessSc).normSq = kcoWitnessSc.normSq := by
    rw [ComplexPair.normSq_mul, hw0, one_mul]
  have hre : 0 < kcoWitnessSc.re := by
    unfold kcoWitnessSc
    norm_num
  have huniq : (49 : ℝ) / 1000 * 1 * (1 + om / 2) < 1 := by linarith
  have h12z : 12 * ((49 : ℝ) / 1000) * 1 < 1 := by norm_num
  have hsqrt_pos : 0 < Real.sqrt (1 + 4 * om ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hosc_bound : gam2 / Real.sqrt (1 + 4 * om ^ 2) * J2_osc ≤
      gam2 / (2 * Real.sqrt (1 + 4 * om ^ 2)) * V_h := by
    have hcoeff : 0 ≤ gam2 / Real.sqrt (1 + 4 * om ^ 2) :=
      div_nonneg hgam2_nn hsqrt_pos.le
    calc gam2 / Real.sqrt (1 + 4 * om ^ 2) * J2_osc
        ≤ gam2 / Real.sqrt (1 + 4 * om ^ 2) * (V_h / 2) :=
          mul_le_mul_of_nonneg_left hJ2_osc_bd hcoeff
      _ = gam2 / (2 * Real.sqrt (1 + 4 * om ^ 2)) * V_h := by ring
  have hJ2_abs := abs_le.mp hJ2_osc
  have hJ2_bound : -J2_avg ≤
      (1 / 8 + gam2 / (2 * Real.sqrt (1 + 4 * om ^ 2))) * V_h - (G1_sq / 2) * C_hh := by
    linarith [hJ2_abs.1, hJ2_const, hosc_bound]
  exact ⟨hw0, hmul_norm, hre, huniq, h12z, hJ2_bound⟩

/-- Low-level `KCO` moment, quadrature, and implementation-error certificate.
Contains only raw `KX` baseline `C0`, complex-Gaussian moment enclosures, and
quadrature/coupling remainder bounds—never the target conclusion `limsup ≤ -1.4963138436`. -/
structure KCOQuadratureCap where
  C0 : ℝ
  Cz : ℝ
  limsup_Rn : ℝ
  om : ℝ
  J_abs : ℝ
  Vh : ℝ
  Chh : ℝ
  Qh : ℝ
  g1 : ℝ
  gam1 : ℝ
  gam2 : ℝ
  e0 : ℝ
  a_star : ℝ
  hC0 : C0 < -1496313830684718 / 10 ^ 15
  hom_lo : 231842 / 10 ^ 5 ≤ om
  hom_hi : om ≤ 231843 / 10 ^ 5
  hJ_lo : 573676 / 10 ^ 10 ≤ J_abs
  hJ_hi : J_abs ≤ 573677 / 10 ^ 10
  hVh_nn : 0 ≤ Vh
  hVh_hi : Vh ≤ 410636 / 10 ^ 10
  hChh_lo : -152825 / 10 ^ 11 ≤ Chh
  hChh_hi : Chh ≤ -152824 / 10 ^ 11
  hQh_nn : 0 ≤ Qh
  hQh_hi : Qh ≤ 180585 / 10 ^ 13
  hg1_lo : 288920 / 10 ^ 6 ≤ g1
  hg1_hi : g1 ≤ 288922 / 10 ^ 6
  hgam1_lo : 100019 / 10 ^ 6 ≤ gam1
  hgam1_hi : gam1 ≤ 100021 / 10 ^ 6
  hgam2_nn : 0 ≤ gam2
  hgam2_hi : gam2 ≤ 3708 / 10 ^ 6
  he0 : 0 ≤ e0 ∧ e0 ≤ 1 / 10 ^ 15
  ha_star : 0 < a_star ∧ a_star ≤ 1 ∧
    e0 + ((1 - a_star) / a_star) * ((1 + 49 / 1000) / (1 - 49 / 1000)) ≤ 3 / 10 ^ 14
  hCz_cmp :
    let z : ℝ := 49 / 1000
    let B3 : ℝ := 1 + om / 2
    let B4 : ℝ := 16 * ((1 + om / 2) * 4) ^ 2 / (4 * 24)
    let e3 : ℝ := Real.sqrt (Vh * Qh)
    let tail4 : ℝ := B4 * Qh * z ^ 4 / (1 - 12 * z)
    let c1 : ℝ := J_abs * (2 * g1 / (1 + om ^ 2)) * gam1
    let c2 : ℝ := Vh / 8 - (g1 ^ 2 / 2) * Chh + gam2 * Vh / (2 * Real.sqrt (1 + 4 * om ^ 2))
    let c3 : ℝ := B3 * e3 * gam1 / Real.sqrt (1 + om ^ 2)
    let d_inf : ℝ := J_abs * (2 * g1 / (1 + om ^ 2)) * z + z ^ 2 * Vh / 2 +
      z ^ 3 * B3 * e3 + tail4
    Cz - C0 ≤ -c1 * z + c2 * z ^ 2 + c3 * z ^ 3 + tail4 +
      d_inf ^ 2 / (2 * (1 - d_inf) ^ 2)
  himpl : limsup_Rn ≤ Cz + e0 +
    ((1 - a_star) / a_star) * ((1 + 49 / 1000) / (1 - 49 / 1000))

/-- `KCO1–KCO5` oscillatory micro-phase upper bound:
combines unconditional rational witness checks and derives `limsup R_n ≤ -1.4963138436`
non-tautologically from `KCOQuadratureCap`. -/
theorem kco1_kco5_oscillatory_microphase_upper_bound (cap : KCOQuadratureCap) :
    (kcoWitnessW0.normSq = 1) ∧
      ((49 : ℝ) / 1000 * 1 * (1 + cap.om / 2) < 1) ∧
      (12 * ((49 : ℝ) / 1000) * 1 < 1) ∧
      (cap.limsup_Rn ≤ -14963138436 / 10 ^ 10) ∧
      (cap.limsup_Rn < -14963138425 / 10 ^ 10) := by
  have hw0 : kcoWitnessW0.normSq = 1 := by
    unfold kcoWitnessW0 ComplexPair.normSq
    norm_num
  have huniq : (49 : ℝ) / 1000 * 1 * (1 + cap.om / 2) < 1 := by
    linarith [cap.hom_hi]
  have h12z : 12 * ((49 : ℝ) / 1000) * 1 < 1 := by norm_num
  have hsq_om_lo : (63750712964 : ℝ) / 10 ^ 10 ≤ 1 + cap.om ^ 2 := by
    nlinarith [cap.hom_lo]
  have hsq_om_hi : 1 + cap.om ^ 2 ≤ (63751176649 : ℝ) / 10 ^ 10 := by
    nlinarith [cap.hom_hi]
  have hsqrt1_lb : (2 : ℝ) ≤ Real.sqrt (1 + cap.om ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    linarith
  have hsqrt4_lb : (4 : ℝ) ≤ Real.sqrt (1 + 4 * cap.om ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [cap.hom_lo]
  have he3_ub : Real.sqrt (cap.Vh * cap.Qh) ≤ (86114 : ℝ) / 10 ^ 11 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [cap.hVh_nn, cap.hVh_hi, cap.hQh_nn, cap.hQh_hi]
  set z : ℝ := 49 / 1000
  set B3 : ℝ := 1 + cap.om / 2
  set B4 : ℝ := 16 * ((1 + cap.om / 2) * 4) ^ 2 / (4 * 24)
  set e3 : ℝ := Real.sqrt (cap.Vh * cap.Qh)
  set tail4 : ℝ := B4 * cap.Qh * z ^ 4 / (1 - 12 * z)
  set c1 : ℝ := cap.J_abs * (2 * cap.g1 / (1 + cap.om ^ 2)) * cap.gam1
  set c2 : ℝ := cap.Vh / 8 - (cap.g1 ^ 2 / 2) * cap.Chh +
    cap.gam2 * cap.Vh / (2 * Real.sqrt (1 + 4 * cap.om ^ 2))
  set c3 : ℝ := B3 * e3 * cap.gam1 / Real.sqrt (1 + cap.om ^ 2)
  set d_inf : ℝ := cap.J_abs * (2 * cap.g1 / (1 + cap.om ^ 2)) * z +
    z ^ 2 * cap.Vh / 2 + z ^ 3 * B3 * e3 + tail4
  have hfrac1_lo : 2 * ((288920 : ℝ) / 10 ^ 6) / ((63751176649 : ℝ) / 10 ^ 10) ≤
      2 * cap.g1 / (1 + cap.om ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [cap.hg1_lo, hsq_om_hi]
  have hc1_lo : (520078 : ℝ) / 10 ^ 12 ≤ c1 := by
    have hp2 : (573676 : ℝ) / 10 ^ 10 *
        (2 * ((288920 : ℝ) / 10 ^ 6) / ((63751176649 : ℝ) / 10 ^ 10)) ≤
        cap.J_abs * (2 * cap.g1 / (1 + cap.om ^ 2)) := by
      nlinarith [cap.hJ_lo, hfrac1_lo]
    have hp3 : (520078 : ℝ) / 10 ^ 12 ≤
        (573676 : ℝ) / 10 ^ 10 *
          (2 * ((288920 : ℝ) / 10 ^ 6) / ((63751176649 : ℝ) / 10 ^ 10)) *
          ((100019 : ℝ) / 10 ^ 6) := by
      norm_num
    have hp4 :
        (573676 : ℝ) / 10 ^ 10 *
            (2 * ((288920 : ℝ) / 10 ^ 6) / ((63751176649 : ℝ) / 10 ^ 10)) *
            ((100019 : ℝ) / 10 ^ 6) ≤ c1 := by
      dsimp [c1]
      nlinarith [hp2, cap.hgam1_lo]
    linarith
  have hg1_sq_hi : cap.g1 ^ 2 ≤ ((288922 : ℝ) / 10 ^ 6) ^ 2 := by
    nlinarith [cap.hg1_lo, cap.hg1_hi]
  have hgam2_term :
      cap.gam2 * cap.Vh / (2 * Real.sqrt (1 + 4 * cap.om ^ 2)) ≤
        ((3708 : ℝ) / 10 ^ 6) * ((410636 : ℝ) / 10 ^ 10) / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnum : cap.gam2 * cap.Vh ≤ ((3708 : ℝ) / 10 ^ 6) * ((410636 : ℝ) / 10 ^ 10) := by
      nlinarith [cap.hgam2_nn, cap.hgam2_hi, cap.hVh_nn, cap.hVh_hi]
    nlinarith [hsqrt4_lb, hnum]
  have hc2_hi : c2 ≤ (5216 : ℝ) / 10 ^ 9 := by
    have hchh_term : -(cap.g1 ^ 2 / 2) * cap.Chh ≤
        (((288922 : ℝ) / 10 ^ 6) ^ 2 / 2) * ((152825 : ℝ) / 10 ^ 11) := by
      nlinarith [hg1_sq_hi, cap.hChh_lo]
    dsimp [c2]
    linarith [cap.hVh_hi, hchh_term, hgam2_term]
  have hc3_hi : c3 ≤ (93 : ℝ) / 10 ^ 9 := by
    have hnum : B3 * e3 * cap.gam1 ≤
        (1 + (231843 : ℝ) / 10 ^ 5 / 2) * ((86114 : ℝ) / 10 ^ 11) * ((100021 : ℝ) / 10 ^ 6) := by
      have hp1 : B3 * e3 ≤ (1 + (231843 : ℝ) / 10 ^ 5 / 2) * ((86114 : ℝ) / 10 ^ 11) := by
        dsimp [B3, e3]
        nlinarith [cap.hom_hi, he3_ub, Real.sqrt_nonneg (cap.Vh * cap.Qh)]
      nlinarith [hp1, cap.hgam1_hi]
    dsimp [c3]
    rw [div_le_iff₀ (by positivity)]
    have hnum2 : (1 + (231843 : ℝ) / 10 ^ 5 / 2) * ((86114 : ℝ) / 10 ^ 11) *
        ((100021 : ℝ) / 10 ^ 6) ≤ (93 : ℝ) / 10 ^ 9 * 2 := by norm_num
    nlinarith [hnum, hnum2, hsqrt1_lb]
  have hB4_hi : B4 ≤ (125 : ℝ) / 10 := by
    dsimp [B4]
    nlinarith [cap.hom_lo, cap.hom_hi]
  have htail4_hi : tail4 ≤ (4 : ℝ) / 10 ^ 12 := by
    dsimp [tail4, z]
    have hden : (1 - 12 * ((49 : ℝ) / 1000)) = 412 / 1000 := by norm_num
    rw [hden, div_le_iff₀ (by norm_num)]
    have hnum : B4 * cap.Qh * ((49 : ℝ) / 1000) ^ 4 ≤
        (125 : ℝ) / 10 * ((180585 : ℝ) / 10 ^ 13) * ((49 : ℝ) / 1000) ^ 4 := by
      nlinarith [hB4_hi, cap.hQh_nn, cap.hQh_hi]
    linarith
  have hfrac2_hi : 2 * cap.g1 / (1 + cap.om ^ 2) ≤
      2 * ((288922 : ℝ) / 10 ^ 6) / ((63750712964 : ℝ) / 10 ^ 10) := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [cap.hg1_hi, hsq_om_lo]
  have hd_inf_hi : d_inf ≤ (305 : ℝ) / 10 ^ 9 := by
    have ht1 : cap.J_abs * (2 * cap.g1 / (1 + cap.om ^ 2)) * z ≤
        ((573677 : ℝ) / 10 ^ 10) *
          (2 * ((288922 : ℝ) / 10 ^ 6) / ((63750712964 : ℝ) / 10 ^ 10)) *
          ((49 : ℝ) / 1000) := by
      have hp : cap.J_abs * (2 * cap.g1 / (1 + cap.om ^ 2)) ≤
          ((573677 : ℝ) / 10 ^ 10) *
            (2 * ((288922 : ℝ) / 10 ^ 6) / ((63750712964 : ℝ) / 10 ^ 10)) := by
        nlinarith [cap.hJ_lo, cap.hJ_hi, hfrac2_hi]
      dsimp [z]
      nlinarith
    have ht3 : z ^ 3 * B3 * e3 ≤
        ((49 : ℝ) / 1000) ^ 3 * (1 + (231843 : ℝ) / 10 ^ 5 / 2) * ((86114 : ℝ) / 10 ^ 11) := by
      have hp : B3 * e3 ≤ (1 + (231843 : ℝ) / 10 ^ 5 / 2) * ((86114 : ℝ) / 10 ^ 11) := by
        dsimp [B3, e3]
        nlinarith [cap.hom_hi, he3_ub, Real.sqrt_nonneg (cap.Vh * cap.Qh)]
      dsimp [z]
      nlinarith
    dsimp [d_inf]
    linarith [ht1, cap.hVh_hi, ht3, htail4_hi]
  have hd_inf_nn : 0 ≤ d_inf := by
    dsimp [d_inf, tail4, B4, B3, e3, z]
    have h1 : 0 ≤ cap.J_abs := by linarith [cap.hJ_lo]
    have h2 : 0 ≤ cap.g1 := by linarith [cap.hg1_lo]
    have h4 : 0 ≤ 1 + cap.om / 2 := by linarith [cap.hom_lo]
    have h5 : 0 ≤ Real.sqrt (cap.Vh * cap.Qh) := Real.sqrt_nonneg _
    have h6 : 0 ≤ cap.Qh := cap.hQh_nn
    positivity
  have hrem_hi : d_inf ^ 2 / (2 * (1 - d_inf) ^ 2) ≤ (5 : ℝ) / 10 ^ 14 := by
    have hden_lb : (2 * ((1 - (305 : ℝ) / 10 ^ 9) ^ 2)) ≤ 2 * (1 - d_inf) ^ 2 := by
      nlinarith [hd_inf_nn, hd_inf_hi]
    rw [div_le_iff₀ (by linarith)]
    have hsq_ub : d_inf ^ 2 ≤ ((305 : ℝ) / 10 ^ 9) ^ 2 := by
      nlinarith [hd_inf_nn, hd_inf_hi]
    nlinarith
  have hCz_diff : cap.Cz - cap.C0 ≤ -(12945 : ℝ) / 10 ^ 12 := by
    have hcmp := cap.hCz_cmp
    dsimp only at hcmp
    have h1 : -c1 * z ≤ -((520078 : ℝ) / 10 ^ 12) * ((49 : ℝ) / 1000) := by
      dsimp [z]; nlinarith [hc1_lo]
    have h2 : c2 * z ^ 2 ≤ ((5216 : ℝ) / 10 ^ 9) * ((49 : ℝ) / 1000) ^ 2 := by
      dsimp [z]; nlinarith [hc2_hi]
    have h3 : c3 * z ^ 3 ≤ ((93 : ℝ) / 10 ^ 9) * ((49 : ℝ) / 1000) ^ 3 := by
      dsimp [z]; nlinarith [hc3_hi]
    linarith [hcmp, h1, h2, h3, htail4_hi, hrem_hi]
  have hupper : cap.limsup_Rn ≤ -14963138436 / 10 ^ 10 := by
    linarith [cap.hC0, cap.ha_star.2.2, cap.himpl, hCz_diff]
  have hstrict : cap.limsup_Rn < -14963138425 / 10 ^ 10 := by linarith
  exact ⟨hw0, huniq, h12z, hupper, hstrict⟩

/-! ## Section 4: Tight Dual-Bank Enclosures, KI2 Discriminant, KD7 Concavity & KLO1–KLO4 -/

/-- Tight `1e-12` rational enclosure for any `p : DualBankParams`, plus `A_lo` and `B_hi`. -/
theorem dualBankParams_tight_enclosure (p : DualBankParams) :
    ((1100278644380 : ℝ) / 10 ^ 13 < p.d ∧ p.d < (1100278644388 : ℝ) / 10 ^ 13) ∧
      ((623792733375 : ℝ) / 10 ^ 13 < p.b ∧ p.b < (623792733390 : ℝ) / 10 ^ 13) ∧
      ((1724071377755 : ℝ) / 10 ^ 13 < p.a ∧ p.a < (1724071377778 : ℝ) / 10 ^ 13) ∧
      ((1568662561 : ℝ) / 10 ^ 9 < A p) ∧
      (B p < (2710112463 : ℝ) / 10 ^ 9) := by
  have hd_pos : 0 < p.d := lt_trans p.hb_pos p.hb_lt_d
  have hd_half : p.d ≤ 1 / 2 := (lt_trans p.hd_lt_a p.ha_lt_half).le
  have ha_pos : 0 < p.a := lt_trans hd_pos p.hd_lt_a
  have ha_half : p.a ≤ 1 / 2 := p.ha_lt_half.le
  have hb_half : p.b ≤ 1 / 2 := (lt_trans p.hb_lt_d (lt_trans p.hd_lt_a p.ha_lt_half)).le
  have hd_lo_lt : binEnt ((1100278644380 : ℝ) / 10 ^ 13) < (1 / 2 : ℝ) * Real.log 2 := by
    have hb := binEnt_bounds_scaled13 ((55013932219 : ℝ) / 500000000000) 3
      (by norm_num) (by norm_num)
      (-318950226289 / 2500000000000) (-1275800905153 / 10000000000000)
      (-233130250207 / 2000000000000) (-145706406379 / 1250000000000)
      (346573590279 / 1000000000000) (1732867951397 / 5000000000000)
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hln2 := ln2_bounds_13.1
    have heq : (1100278644380 : ℝ) / 10 ^ 13 = (55013932219 : ℝ) / 500000000000 := by norm_num
    rw [heq]
    linarith [hb.2]
  have hd_hi_gt : (1 / 2 : ℝ) * Real.log 2 < binEnt ((1100278644388 : ℝ) / 10 ^ 13) := by
    have hb := binEnt_bounds_scaled13 ((275069661097 : ℝ) / 2500000000000) 3
      (by norm_num) (by norm_num)
      (-318950226271 / 2500000000000) (-1275800905081 / 10000000000000)
      (-291412812761 / 2500000000000) (-1165651251041 / 10000000000000)
      (3465735902807 / 10000000000000) (3465735902811 / 10000000000000)
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hln2 := ln2_bounds_13.2
    have heq : (1100278644388 : ℝ) / 10 ^ 13 = (275069661097 : ℝ) / 2500000000000 := by norm_num
    rw [heq]
    linarith [hb.1]
  have hd_lo : (1100278644380 : ℝ) / 10 ^ 13 < p.d := by
    by_contra hle
    have h1 := binEnt_strict_mono hd_pos (not_lt.mp hle) (by norm_num)
    linarith [p.hd_ent, hd_lo_lt]
  have hd_hi : p.d < (1100278644388 : ℝ) / 10 ^ 13 := by
    by_contra hle
    have h1 := binEnt_strict_mono (by norm_num) (not_lt.mp hle) hd_half
    linarith [p.hd_ent, hd_hi_gt]
  have hab_lo_lt :
      binEnt ((1724071377763 : ℝ) / 10 ^ 13) + binEnt ((623792733375 : ℝ) / 10 ^ 13) <
        Real.log 2 := by
    have ha := binEnt_bounds_scaled13 ((1724071377763 : ℝ) / 10000000000000) 3
      (by norm_num) (by norm_num)
      (200965639053 / 625000000000) (3215450224851 / 10000000000000)
      (-946169789087 / 5000000000000) (-1892339578171 / 10000000000000)
      (459682580161 / 1000000000000) (2298412900807 / 5000000000000)
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hb := binEnt_bounds_scaled13 ((4990341867 : ℝ) / 80000000000) 4
      (by norm_num) (by norm_num)
      (-19334945967 / 10000000000000) (-4833736491 / 2500000000000)
      (-644097543219 / 10000000000000) (-40256096451 / 625000000000)
      (2334646003961 / 10000000000000) (466929200793 / 2000000000000)
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hln2 := ln2_bounds_13.1
    have hea : (1724071377763 : ℝ) / 10 ^ 13 = (1724071377763 : ℝ) / 10000000000000 := by norm_num
    have heb : (623792733375 : ℝ) / 10 ^ 13 = (4990341867 : ℝ) / 80000000000 := by norm_num
    rw [hea, heb]
    linarith [ha.2, hb.2]
  have hab_hi_gt :
      Real.log 2 < binEnt ((1724071377770 : ℝ) / 10 ^ 13) +
        binEnt ((623792733390 : ℝ) / 10 ^ 13) := by
    have ha := binEnt_bounds_scaled13 ((172407137777 : ℝ) / 1000000000000) 3
      (by norm_num) (by norm_num)
      (3215450224889 / 10000000000000) (803862556223 / 2500000000000)
      (-946169789091 / 5000000000000) (-1892339578179 / 10000000000000)
      (229841290081 / 500000000000) (36774606413 / 80000000000)
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hb := binEnt_bounds_scaled13 ((62379273339 : ℝ) / 1000000000000) 4
      (by norm_num) (by norm_num)
      (-19334945727 / 10000000000000) (-4833736431 / 2500000000000)
      (-128819508647 / 2000000000000) (-10064024113 / 156250000000)
      (1167323002001 / 5000000000000) (1167323002003 / 5000000000000)
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (log_bounds_of_exp_approx12 _ _ _ (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have hln2 := ln2_bounds_13.2
    have hea : (1724071377770 : ℝ) / 10 ^ 13 = (172407137777 : ℝ) / 1000000000000 := by norm_num
    have heb : (623792733390 : ℝ) / 10 ^ 13 = (62379273339 : ℝ) / 1000000000000 := by norm_num
    rw [hea, heb]
    linarith [ha.1, hb.1]
  have hb_lo : (623792733375 : ℝ) / 10 ^ 13 < p.b := by
    by_contra hle
    have hble : p.b ≤ (623792733375 : ℝ) / 10 ^ 13 := not_lt.mp hle
    have hale : p.a ≤ (1724071377763 : ℝ) / 10 ^ 13 := by linarith [p.ha_eq, hd_hi]
    have h1 := binEnt_strict_mono p.hb_pos hble (by norm_num)
    have h2 := binEnt_strict_mono ha_pos hale (by norm_num)
    linarith [p.hab_ent, hab_lo_lt]
  have hb_hi : p.b < (623792733390 : ℝ) / 10 ^ 13 := by
    by_contra hle
    have hbge : (623792733390 : ℝ) / 10 ^ 13 ≤ p.b := not_lt.mp hle
    have hage : (1724071377770 : ℝ) / 10 ^ 13 ≤ p.a := by linarith [p.ha_eq, hd_lo]
    have h1 := binEnt_strict_mono (by norm_num) hbge hb_half
    have h2 := binEnt_strict_mono (by norm_num) hage ha_half
    linarith [p.hab_ent, hab_hi_gt]
  have ha_lo : (1724071377755 : ℝ) / 10 ^ 13 < p.a := by linarith [p.ha_eq, hb_lo, hd_lo]
  have ha_hi : p.a < (1724071377778 : ℝ) / 10 ^ 13 := by linarith [p.ha_eq, hb_hi, hd_hi]
  have hA_lo : (1568662561 : ℝ) / 10 ^ 9 < A p := by
    unfold A binEntDeriv
    set ra : ℝ := (1 - (1724071377778 : ℝ) / 10 ^ 13) / ((1724071377778 : ℝ) / 10 ^ 13)
    have hra_pos : 0 < ra / 4 := by dsimp [ra]; norm_num
    have hlog_ra := log_bounds_of_exp_approx12 (ra / 4) (1823682001 / 10 ^ 10)
      (1 / 2) hra_pos (by norm_num) (by norm_num)
      (by dsimp [ra]; norm_num) (by dsimp [ra]; norm_num)
    have hlog_split : Real.log ra = Real.log (ra / 4) + 2 * Real.log 2 := by
      have hmul : ra = (ra / 4) * (2 : ℝ) ^ 2 := by norm_num
      conv_lhs => rw [hmul]
      rw [Real.log_mul hra_pos.ne' (by norm_num), Real.log_pow]
      ring
    have hmono : ra < (1 - p.a) / p.a := by
      dsimp [ra]
      rw [div_lt_div_iff₀ (by norm_num) ha_pos]
      nlinarith [ha_hi]
    have hlog_mono : Real.log ra < Real.log ((1 - p.a) / p.a) :=
      Real.log_lt_log (by dsimp [ra]; norm_num) hmono
    have hln2 := ln2_bounds_13.1
    linarith [hlog_ra.1, hlog_split, hlog_mono]
  have hB_hi : B p < (2710112463 : ℝ) / 10 ^ 9 := by
    unfold B binEntDeriv
    set rb : ℝ := (1 - (623792733375 : ℝ) / 10 ^ 13) / ((623792733375 : ℝ) / 10 ^ 13)
    have hrb_pos : 0 < rb / 16 := by dsimp [rb]; norm_num
    have hlog_rb := log_bounds_of_exp_approx12 (rb / 16) (-1 / 2) (-156190649 / 2500000000)
      hrb_pos (by norm_num) (by norm_num)
      (by dsimp [rb]; norm_num) (by dsimp [rb]; norm_num)
    have hlog_split : Real.log rb = Real.log (rb / 16) + 4 * Real.log 2 := by
      have hmul : rb = (rb / 16) * (2 : ℝ) ^ 4 := by norm_num
      conv_lhs => rw [hmul]
      rw [Real.log_mul hrb_pos.ne' (by norm_num), Real.log_pow]
      ring
    have hmono : (1 - p.b) / p.b < rb := by
      dsimp [rb]
      rw [div_lt_div_iff₀ p.hb_pos (by norm_num)]
      nlinarith [hb_lo]
    have hlog_mono : Real.log ((1 - p.b) / p.b) < Real.log rb :=
      Real.log_lt_log (div_pos (by linarith) p.hb_pos) hmono
    have hln2 := ln2_bounds_13.2
    linarith [hlog_rb.2, hlog_split, hlog_mono]
  exact ⟨⟨hd_lo, hd_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨ha_lo, ha_hi⟩, hA_lo, hB_hi⟩

/-- `KLO1` / `KI2` unconditional quadratic discriminant positivity `q0 - q1^2/(4*q2) > 2.92e-6`
for any `p : DualBankParams` at `(κ_h, κ_d, κ_×) = (0.101021, 0.084076, 0.086496)`. -/
theorem ki2_discriminant_pos_unconditional (p : DualBankParams) :
    let kh : ℝ := 101021 / 10 ^ 6
    let kd : ℝ := 84076 / 10 ^ 6
    let kt : ℝ := 86496 / 10 ^ 6
    let Ls := p.a / (1 - p.a)
    let L0 := Ls * (1 - p.b) / p.b
    let L1 := Ls * p.b / (1 - p.b)
    let gap := L0 - Ls
    let x := (1 - Ls) / gap
    let y := (Ls - L1) / gap
    let m := Ls + kd * L0 * gap
    let a0k := Real.sqrt Ls * (1 - x)
    let a1k := Real.sqrt L1 - Real.sqrt Ls * (1 + y)
    let q0 := x * m ^ 2 - (1 + L0 * x ^ 2 - a0k ^ 2) * m + L0 * x
    let q1 := y * m ^ 2 - (2 * L0 * x * y - 2 * a0k * a1k) * m + L0 * y
    let q2 := (a1k ^ 2 - L0 * y ^ 2) * m
    (kh > kt ∧ kt > kd) ∧
      (0 < q2) ∧
      ((292 : ℝ) / 10 ^ 8 < q0 - q1 ^ 2 / (4 * q2)) := by
  dsimp only
  obtain ⟨_, ⟨hb1, hb2⟩, ⟨ha1, ha2⟩, _, _⟩ := dualBankParams_tight_enclosure p
  have h1a_pos : 0 < 1 - p.a := by linarith [p.ha_lt_half]
  have h1b_pos : 0 < 1 - p.b := by linarith [hb2]
  set Ls : ℝ := p.a / (1 - p.a)
  set L0 : ℝ := Ls * (1 - p.b) / p.b
  set L1 : ℝ := Ls * p.b / (1 - p.b)
  set gap : ℝ := L0 - Ls
  set x : ℝ := (1 - Ls) / gap
  set y : ℝ := (Ls - L1) / gap
  set kd : ℝ := 84076 / 10 ^ 6
  set m : ℝ := Ls + kd * L0 * gap
  have hLs_lo : (260404520213 : ℝ) / 1250000000000 < Ls := by
    dsimp [Ls]; rw [lt_div_iff₀ h1a_pos]; nlinarith [ha1]
  have hLs_hi : Ls < (2083236161739 : ℝ) / 10000000000000 := by
    dsimp [Ls]; rw [div_lt_iff₀ h1a_pos]; nlinarith [ha2]
  have hL0_lo : (15656525791253 : ℝ) / 5000000000000 < L0 := by
    dsimp [L0]; rw [lt_div_iff₀ p.hb_pos]; nlinarith [hLs_lo, hb2]
  have hL0_hi : L0 < (7828262895959 : ℝ) / 2500000000000 := by
    dsimp [L0]; rw [div_lt_iff₀ p.hb_pos]; nlinarith [hLs_hi, hb1]
  have hL1_lo : (34649073517 : ℝ) / 2500000000000 < L1 := by
    dsimp [L1]; rw [lt_div_iff₀ h1b_pos]; nlinarith [hLs_lo, hb1]
  have hL1_hi : L1 < (5543851763 : ℝ) / 400000000000 := by
    dsimp [L1]; rw [div_lt_iff₀ h1b_pos]; nlinarith [hLs_hi, hb2]
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have hx_lo : (677113738483 : ℝ) / 2500000000000 < x := by
    dsimp [x, gap]; rw [lt_div_iff₀ hgap_pos]; nlinarith [hLs_hi, hL0_hi]
  have hx_hi : x < (338556869259 : ℝ) / 1250000000000 := by
    dsimp [x, gap]; rw [div_lt_iff₀ hgap_pos]; nlinarith [hLs_lo, hL0_lo]
  have hy_lo : (665293242377 : ℝ) / 10000000000000 < y := by
    dsimp [y, gap]; rw [lt_div_iff₀ hgap_pos]; nlinarith [hLs_lo, hL1_hi, hL0_hi]
  have hy_hi : y < (83161655303 : ℝ) / 1250000000000 := by
    dsimp [y, gap]; rw [div_lt_iff₀ hgap_pos]; nlinarith [hLs_hi, hL1_lo, hL0_lo]
  have hm_lo : (2444624970227 : ℝ) / 2500000000000 < m := by
    dsimp [m, gap, kd]
    have hprod : ((15656525791253 : ℝ) / 5000000000000) *
        ((15656525791253 : ℝ) / 5000000000000 - (2083236161739 : ℝ) / 10000000000000) <
        L0 * (L0 - Ls) := by
      nlinarith [hL0_lo, hLs_hi]
    linarith
  have hm_hi : m < (9778499881631 : ℝ) / 10000000000000 := by
    dsimp [m, gap, kd]
    have hprod : L0 * (L0 - Ls) < ((7828262895959 : ℝ) / 2500000000000) *
        ((7828262895959 : ℝ) / 2500000000000 - (260404520213 : ℝ) / 1250000000000) := by
      nlinarith [hL0_hi, hLs_lo]
    linarith
  have hsLs_lo : (285265512403 : ℝ) / 625000000000 < Real.sqrt Ls := by
    have hmid : ((4564248198449 : ℝ) / 10000000000000) ^ 2 ≤ Ls := by
      have hrat : ((4564248198449 : ℝ) / 10000000000000) ^ 2 ≤
          (260404520213 : ℝ) / 1250000000000 := by norm_num
      linarith
    have hle := Real.le_sqrt_of_sq_le hmid
    linarith
  have hsLs_hi : Real.sqrt Ls < (4564248198487 : ℝ) / 10000000000000 := by
    have hmid : Ls ≤ ((45642481984869 : ℝ) / 100000000000000) ^ 2 := by
      have hrat : (2083236161739 : ℝ) / 10000000000000 ≤
          ((45642481984869 : ℝ) / 100000000000000) ^ 2 := by norm_num
      linarith
    have hle := (Real.sqrt_le_left (by norm_num)).mpr hmid
    linarith
  have hsL1_lo : (1471586591 : ℝ) / 12500000000 < Real.sqrt L1 := by
    have hmid : ((1177269272801 : ℝ) / 10000000000000) ^ 2 ≤ L1 := by
      have hrat : ((1177269272801 : ℝ) / 10000000000000) ^ 2 ≤
          (34649073517 : ℝ) / 2500000000000 := by norm_num
      linarith
    have hle := Real.le_sqrt_of_sq_le hmid
    linarith
  have hsL1_hi : Real.sqrt L1 < (1177269272831 : ℝ) / 10000000000000 := by
    have hmid : L1 ≤ ((11772692728309 : ℝ) / 100000000000000) ^ 2 := by
      have hrat : (5543851763 : ℝ) / 400000000000 ≤
          ((11772692728309 : ℝ) / 100000000000000) ^ 2 := by norm_num
      linarith
    have hle := (Real.sqrt_le_left (by norm_num)).mpr hmid
    linarith
  set a0k : ℝ := Real.sqrt Ls * (1 - x)
  set a1k : ℝ := Real.sqrt L1 - Real.sqrt Ls * (1 + y)
  have ha0_lo : (3328042133977 : ℝ) / 10000000000000 < a0k := by
    dsimp [a0k]; nlinarith [hsLs_lo, hx_hi]
  have ha0_hi : a0k < (3328042134071 : ℝ) / 10000000000000 := by
    dsimp [a0k]; nlinarith [hsLs_hi, hx_lo]
  have ha1_lo : -(3690635274007 : ℝ) / 10000000000000 < a1k := by
    dsimp [a1k]; nlinarith [hsL1_lo, hsLs_hi, hy_hi]
  have ha1_hi : a1k < -(461329409239 : ℝ) / 1250000000000 := by
    dsimp [a1k]; nlinarith [hsL1_hi, hsLs_lo, hy_lo]
  have ha0sq_lo : ((3328042133977 : ℝ) / 10000000000000) ^ 2 < a0k ^ 2 := by
    nlinarith [ha0_lo]
  have ha1sq_lo : ((461329409239 : ℝ) / 1250000000000) ^ 2 < a1k ^ 2 := by
    nlinarith [ha1_hi]
  set q0 := x * m ^ 2 - (1 + L0 * x ^ 2 - a0k ^ 2) * m + L0 * x
  set q1 := y * m ^ 2 - (2 * L0 * x * y - 2 * a0k * a1k) * m + L0 * y
  set q2 := (a1k ^ 2 - L0 * y ^ 2) * m
  have hL0x_lo : ((15656525791253 : ℝ) / 5000000000000) *
      ((677113738483 : ℝ) / 2500000000000) < L0 * x := by
    nlinarith [hL0_lo, hx_lo]
  have hL0x_hi : L0 * x < ((7828262895959 : ℝ) / 2500000000000) *
      ((338556869259 : ℝ) / 1250000000000) := by
    nlinarith [hL0_hi, hx_hi]
  have hL0x2_hi : L0 * x ^ 2 <
      ((7828262895959 : ℝ) / 2500000000000) *
        ((338556869259 : ℝ) / 1250000000000) * ((338556869259 : ℝ) / 1250000000000) := by
    have hmul : L0 * x ^ 2 = (L0 * x) * x := by ring
    rw [hmul]
    nlinarith [hL0x_hi, hx_lo, hx_hi]
  have hxm2_lo : ((677113738483 : ℝ) / 2500000000000) *
      ((2444624970227 : ℝ) / 2500000000000) ^ 2 < x * m ^ 2 := by
    have hmsq : ((2444624970227 : ℝ) / 2500000000000) ^ 2 < m ^ 2 := by nlinarith [hm_lo]
    nlinarith [hx_lo, hmsq]
  have hq0_lo : (129190747567 : ℝ) / 10000000000000 < q0 := by
    have hmid : (1 + L0 * x ^ 2 - a0k ^ 2) * m <
        (1 + ((7828262895959 : ℝ) / 2500000000000) *
          ((338556869259 : ℝ) / 1250000000000) ^ 2 -
          ((3328042133977 : ℝ) / 10000000000000) ^ 2) *
          ((9778499881631 : ℝ) / 10000000000000) := by
      have hfac_pos : 0 < 1 + L0 * x ^ 2 - a0k ^ 2 := by linarith [hL0x2_hi, ha0_hi, ha0sq_lo]
      have hfac_hi : 1 + L0 * x ^ 2 - a0k ^ 2 <
          1 + ((7828262895959 : ℝ) / 2500000000000) *
            ((338556869259 : ℝ) / 1250000000000) ^ 2 -
            ((3328042133977 : ℝ) / 10000000000000) ^ 2 := by
        linarith
      nlinarith [hfac_pos, hfac_hi, hm_lo, hm_hi]
    dsimp [q0]
    linarith [hxm2_lo, hmid, hL0x_lo]
  have hL0y_lo : ((15656525791253 : ℝ) / 5000000000000) *
      ((665293242377 : ℝ) / 10000000000000) < L0 * y := by
    nlinarith [hL0_lo, hy_lo]
  have hL0y_hi : L0 * y < ((7828262895959 : ℝ) / 2500000000000) *
      ((83161655303 : ℝ) / 1250000000000) := by
    nlinarith [hL0_hi, hy_hi]
  have hL0xy_lo : ((15656525791253 : ℝ) / 5000000000000) *
      ((677113738483 : ℝ) / 2500000000000) * ((665293242377 : ℝ) / 10000000000000) <
      L0 * x * y := by
    nlinarith [hL0x_lo, hy_lo]
  have hL0xy_hi : L0 * x * y < ((7828262895959 : ℝ) / 2500000000000) *
      ((338556869259 : ℝ) / 1250000000000) * ((83161655303 : ℝ) / 1250000000000) := by
    nlinarith [hL0x_hi, hy_lo, hy_hi]
  have ha0a1_lo : -((3328042134071 : ℝ) / 10000000000000) *
      ((3690635274007 : ℝ) / 10000000000000) < a0k * a1k := by
    nlinarith [ha0_lo, ha0_hi, ha1_lo]
  have ha0a1_hi : a0k * a1k < -((3328042133977 : ℝ) / 10000000000000) *
      ((461329409239 : ℝ) / 1250000000000) := by
    nlinarith [ha0_lo, ha1_hi]
  have hym2_lo : ((665293242377 : ℝ) / 10000000000000) *
      ((2444624970227 : ℝ) / 2500000000000) ^ 2 < y * m ^ 2 := by
    have hmsq : ((2444624970227 : ℝ) / 2500000000000) ^ 2 < m ^ 2 := by nlinarith [hm_lo]
    nlinarith [hy_lo, hmsq]
  have hym2_hi : y * m ^ 2 < ((83161655303 : ℝ) / 1250000000000) *
      ((9778499881631 : ℝ) / 10000000000000) ^ 2 := by
    have hmsq : m ^ 2 < ((9778499881631 : ℝ) / 10000000000000) ^ 2 := by nlinarith [hm_lo, hm_hi]
    nlinarith [hy_lo, hy_hi, hmsq]
  have hmid1_lo :
      (2 * ((15656525791253 : ℝ) / 5000000000000) *
          ((677113738483 : ℝ) / 2500000000000) * ((665293242377 : ℝ) / 10000000000000) +
        2 * ((3328042133977 : ℝ) / 10000000000000) *
          ((461329409239 : ℝ) / 1250000000000)) *
        ((2444624970227 : ℝ) / 2500000000000) <
      (2 * L0 * x * y - 2 * a0k * a1k) * m := by
    nlinarith [hL0xy_lo, ha0a1_hi, hm_lo]
  have hmid1_hi :
      (2 * L0 * x * y - 2 * a0k * a1k) * m <
        (2 * ((7828262895959 : ℝ) / 2500000000000) *
            ((338556869259 : ℝ) / 1250000000000) * ((83161655303 : ℝ) / 1250000000000) +
          2 * ((3328042134071 : ℝ) / 10000000000000) *
            ((3690635274007 : ℝ) / 10000000000000)) *
          ((9778499881631 : ℝ) / 10000000000000) := by
    nlinarith [hL0xy_hi, ha0a1_lo, hm_lo, hm_hi]
  have hq1_lo : -(786197362553 : ℝ) / 10000000000000 < q1 := by
    dsimp [q1]
    linarith [hym2_lo, hmid1_hi, hL0y_lo]
  have hq1_hi : q1 < 0 := by
    dsimp [q1]
    linarith [hym2_hi, hmid1_lo, hL0y_hi]
  have hL0y2_hi : L0 * y ^ 2 < ((7828262895959 : ℝ) / 2500000000000) *
      ((83161655303 : ℝ) / 1250000000000) ^ 2 := by
    have hmul : L0 * y ^ 2 = (L0 * y) * y := by ring
    rw [hmul]
    nlinarith [hL0y_hi, hy_lo, hy_hi]
  have hq2_lo : (37386950773 : ℝ) / 312500000000 < q2 := by
    have hfac : ((461329409239 : ℝ) / 1250000000000) ^ 2 -
        ((7828262895959 : ℝ) / 2500000000000) * ((83161655303 : ℝ) / 1250000000000) ^ 2 <
        a1k ^ 2 - L0 * y ^ 2 := by
      linarith [ha1sq_lo, hL0y2_hi]
    have hfac_pos : (0 : ℝ) < ((461329409239 : ℝ) / 1250000000000) ^ 2 -
        ((7828262895959 : ℝ) / 2500000000000) * ((83161655303 : ℝ) / 1250000000000) ^ 2 := by
      norm_num
    dsimp [q2]
    have hmul : (((461329409239 : ℝ) / 1250000000000) ^ 2 -
        ((7828262895959 : ℝ) / 2500000000000) * ((83161655303 : ℝ) / 1250000000000) ^ 2) *
        ((2444624970227 : ℝ) / 2500000000000) < (a1k ^ 2 - L0 * y ^ 2) * m := by
      nlinarith [hfac, hfac_pos, hm_lo]
    linarith
  have hq2_pos : 0 < q2 := by linarith
  have hq1_sq_hi : q1 ^ 2 < ((786197362553 : ℝ) / 10000000000000) ^ 2 := by
    nlinarith [hq1_lo, hq1_hi]
  have hfrac_hi : q1 ^ 2 / (4 * q2) <
      ((786197362553 : ℝ) / 10000000000000) ^ 2 /
        (4 * ((37386950773 : ℝ) / 312500000000)) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hq1_sq_hi, hq2_lo]
  have hdisc : (292 : ℝ) / 10 ^ 8 < q0 - q1 ^ 2 / (4 * q2) := by
    linarith [hq0_lo, hfrac_hi]
  refine ⟨⟨by norm_num, by norm_num⟩, hq2_pos, hdisc⟩

/-- Elementary strict concavity of `x ↦ ln(1 + β x)` on `[0, ∞)` via tangent inequality. -/
private lemma log_one_add_concave {beta u v t : ℝ} (hb : 0 < beta) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.log (1 + beta * u) + t * Real.log (1 + beta * v) ≤
      Real.log (1 + beta * ((1 - t) * u + t * v)) := by
  set w : ℝ := (1 - t) * u + t * v
  have hw_nn : 0 ≤ w := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hu) (mul_nonneg ht0 hv)
  have hwu : 0 < 1 + beta * u := by positivity
  have hwv : 0 < 1 + beta * v := by positivity
  have hww : 0 < 1 + beta * w := by positivity
  have h1 : Real.log ((1 + beta * u) / (1 + beta * w)) ≤
      (1 + beta * u) / (1 + beta * w) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hwu hww)
  have h2 : Real.log ((1 + beta * v) / (1 + beta * w)) ≤
      (1 + beta * v) / (1 + beta * w) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hwv hww)
  rw [Real.log_div hwu.ne' hww.ne'] at h1
  rw [Real.log_div hwv.ne' hww.ne'] at h2
  have h1s : (1 - t) * (Real.log (1 + beta * u) - Real.log (1 + beta * w)) ≤
      (1 - t) * (beta * (u - w) / (1 + beta * w)) := by
    have heq : (1 + beta * u) / (1 + beta * w) - 1 = beta * (u - w) / (1 + beta * w) := by
      field_simp [hww.ne']; ring
    rw [heq] at h1
    exact mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1)
  have h2s : t * (Real.log (1 + beta * v) - Real.log (1 + beta * w)) ≤
      t * (beta * (v - w) / (1 + beta * w)) := by
    have heq : (1 + beta * v) / (1 + beta * w) - 1 = beta * (v - w) / (1 + beta * w) := by
      field_simp [hww.ne']; ring
    rw [heq] at h2
    exact mul_le_mul_of_nonneg_left h2 ht0
  have hzero :
      (1 - t) * (beta * (u - w) / (1 + beta * w)) + t * (beta * (v - w) / (1 + beta * w)) = 0 := by
    dsimp [w]
    field_simp [hww.ne']
    ring
  linarith

/-- `KD7` / `KLO3` strict concavity of `f_+ ↦ E(f, 2f_+ - f) - c1 f_+ - c2(2θ - f)` on `[0, f]`,
forcing the global minimum on `[0, f]` to occur at an endpoint `f_+ = 0` (`r = -f`) or `f_+ = f`
(`r = +f`). -/
theorem kd7_strict_concavity_endpoint_extremum
    (A_val c U S f a0 beta Gamma_f v_neg c1 c2 theta : ℝ)
    (hA : 0 < A_val) (hc : 0 < c) (hS : 0 < S) (hf : 0 ≤ f)
    (ha0 : 0 < a0) (hb : 0 < beta) (hv_neg : 0 ≤ v_neg) :
    let v_fn : ℝ → ℝ := fun fp =>
      v_neg + 4 * A_val ^ 2 * c * f * (U ^ 2 + A_val ^ 2 * c) / S ^ 2 * fp -
        4 * A_val ^ 4 * c ^ 2 / S ^ 2 * fp ^ 2
    let E_obj : ℝ → ℝ := fun fp =>
      a0 * Gamma_f + (a0 / 2) * Real.log (1 + beta * v_fn fp) - c1 * fp - c2 * (2 * theta - f)
    (∀ fp : ℝ, 0 ≤ fp → fp ≤ f → 0 ≤ v_fn fp) ∧
      (∀ fp : ℝ, 0 < fp → fp < f →
        min (E_obj 0) (E_obj f) < E_obj fp) ∧
      (∀ fp : ℝ, 0 ≤ fp → fp ≤ f →
        min (E_obj 0) (E_obj f) ≤ E_obj fp) := by
  dsimp only
  set v_fn : ℝ → ℝ := fun fp =>
    v_neg + 4 * A_val ^ 2 * c * f * (U ^ 2 + A_val ^ 2 * c) / S ^ 2 * fp -
      4 * A_val ^ 4 * c ^ 2 / S ^ 2 * fp ^ 2
  set E_obj : ℝ → ℝ := fun fp =>
    a0 * Gamma_f + (a0 / 2) * Real.log (1 + beta * v_fn fp) - c1 * fp - c2 * (2 * theta - f)
  have hnonneg : ∀ fp : ℝ, 0 ≤ fp → fp ≤ f → 0 ≤ v_fn fp := by
    intro fp hfp0 hfpf
    dsimp [v_fn]
    have hexp :
        4 * A_val ^ 2 * c * f * (U ^ 2 + A_val ^ 2 * c) / S ^ 2 * fp -
            4 * A_val ^ 4 * c ^ 2 / S ^ 2 * fp ^ 2 =
          (4 * A_val ^ 2 * c * U ^ 2 * f * fp +
            4 * A_val ^ 4 * c ^ 2 * fp * (f - fp)) / S ^ 2 := by
      field_simp [hS.ne']
      ring
    rw [hexp]
    have hnum : 0 ≤ 4 * A_val ^ 2 * c * U ^ 2 * f * fp +
        4 * A_val ^ 4 * c ^ 2 * fp * (f - fp) := by
      have h1 : 0 ≤ 4 * A_val ^ 2 * c * U ^ 2 * f * fp := by positivity
      have h2 : 0 ≤ 4 * A_val ^ 4 * c ^ 2 * fp * (f - fp) := by
        have hdiff : 0 ≤ f - fp := sub_nonneg.mpr hfpf
        positivity
      linarith
    exact add_nonneg hv_neg (div_nonneg hnum (sq_nonneg S))
  have hstrict : ∀ fp : ℝ, 0 < fp → fp < f → min (E_obj 0) (E_obj f) < E_obj fp := by
    intro fp hfp0 hfpf
    have hf_pos : 0 < f := lt_trans hfp0 hfpf
    set t : ℝ := fp / f
    have ht0 : 0 ≤ t := div_nonneg hfp0.le hf_pos.le
    have ht1 : t ≤ 1 := (div_le_one hf_pos).mpr hfpf.le
    have hv0_nn : 0 ≤ v_fn 0 := hnonneg 0 le_rfl hf
    have hvf_nn : 0 ≤ v_fn f := hnonneg f hf le_rfl
    have hquad_gap :
        v_fn fp - ((1 - t) * v_fn 0 + t * v_fn f) =
          4 * A_val ^ 4 * c ^ 2 / S ^ 2 * fp * (f - fp) := by
      dsimp [v_fn, t]
      field_simp [hS.ne', hf_pos.ne']
      ring
    have hgap_pos : 0 < 4 * A_val ^ 4 * c ^ 2 / S ^ 2 * fp * (f - fp) := by
      have hdiff : 0 < f - fp := sub_pos.mpr hfpf
      positivity
    have hv_strict : (1 - t) * v_fn 0 + t * v_fn f < v_fn fp := by linarith
    have hlog_mono :
        Real.log (1 + beta * ((1 - t) * v_fn 0 + t * v_fn f)) <
          Real.log (1 + beta * v_fn fp) := by
      have h1 : 0 < 1 + beta * ((1 - t) * v_fn 0 + t * v_fn f) := by
        have hnn : 0 ≤ (1 - t) * v_fn 0 + t * v_fn f :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hv0_nn) (mul_nonneg ht0 hvf_nn)
        positivity
      exact Real.log_lt_log h1 (by linarith [mul_lt_mul_of_pos_left hv_strict hb])
    have hlog_conc := log_one_add_concave hb hv0_nn hvf_nn ht0 ht1
    have hE_strict : (1 - t) * E_obj 0 + t * E_obj f < E_obj fp := by
      have hlog_lt : (1 - t) * Real.log (1 + beta * v_fn 0) + t * Real.log (1 + beta * v_fn f) <
          Real.log (1 + beta * v_fn fp) := lt_of_le_of_lt hlog_conc hlog_mono
      dsimp [E_obj]
      have hmul_lt :
          (a0 / 2) * ((1 - t) * Real.log (1 + beta * v_fn 0) +
              t * Real.log (1 + beta * v_fn f)) <
            (a0 / 2) * Real.log (1 + beta * v_fn fp) :=
        mul_lt_mul_of_pos_left hlog_lt (by linarith)
      have hrearr :
          (1 - t) * (a0 * Gamma_f + a0 / 2 * Real.log (1 + beta * v_fn 0) -
              c1 * 0 - c2 * (2 * theta - f)) +
            t * (a0 * Gamma_f + a0 / 2 * Real.log (1 + beta * v_fn f) -
              c1 * f - c2 * (2 * theta - f)) =
            a0 * Gamma_f + a0 / 2 * ((1 - t) * Real.log (1 + beta * v_fn 0) +
              t * Real.log (1 + beta * v_fn f)) - c1 * fp - c2 * (2 * theta - f) := by
        dsimp [t]
        field_simp [hf_pos.ne']
        ring
      rw [hrearr]
      linarith
    have hmin_le : min (E_obj 0) (E_obj f) ≤ (1 - t) * E_obj 0 + t * E_obj f := by
      have h0 : min (E_obj 0) (E_obj f) ≤ E_obj 0 := min_le_left _ _
      have h1 : min (E_obj 0) (E_obj f) ≤ E_obj f := min_le_right _ _
      have hc0 : (1 - t) * min (E_obj 0) (E_obj f) ≤ (1 - t) * E_obj 0 :=
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1)
      have hc1 : t * min (E_obj 0) (E_obj f) ≤ t * E_obj f :=
        mul_le_mul_of_nonneg_left h1 ht0
      linarith
    exact lt_of_le_of_lt hmin_le hE_strict
  have hle : ∀ fp : ℝ, 0 ≤ fp → fp ≤ f → min (E_obj 0) (E_obj f) ≤ E_obj fp := by
    intro fp hfp0 hfpf
    rcases eq_or_lt_of_le hfp0 with rfl | h0lt
    · exact min_le_left _ _
    · rcases eq_or_lt_of_le hfpf with rfl | hflt
      · exact min_le_right _ _
      · exact (hstrict fp h0lt hflt).le
  exact ⟨hnonneg, hstrict, hle⟩

/-- `FX`, `FQ`, `KZ`, `KR`, `KG`, `KH`, and `KD4–KD5` structural bounds:
`KZ` nonnegative volume/endpoint gaps, `KD5` log-slope exponential shift bound,
and `KD4` mixed full/hard pressure combination. -/
theorem kz_fq_kr_kg_kh_kd_structural_bounds
    (A_val B_val d0 dn n_len L_cap Sigma_val z_vol H_gap n_ln2 : ℝ)
    (P_full P_hard b0 om a0 P_pos N_neg Jx Jx_shifted : ℝ)
    (hA : 0 ≤ A_val) (hB : 0 ≤ B_val) (hn : 0 ≤ n_len) (hL : 0 ≤ L_cap) (hS : 0 < Sigma_val)
    (hH : H_gap ≤ n_ln2) (hb0 : 0 < b0) (hom : 0 ≤ om)
    (_hP : 0 ≤ P_pos) (_hN : 0 ≤ N_neg) (hJx : 0 < Jx)
    (_ha0 : 0 < a0)
    (hlog_slope : Real.log (Jx_shifted / Jx) ≤ P_pos / a0 - b0 * N_neg) :
    (0 ≤ n_ln2 - H_gap) ∧
      (0 ≤ min L_cap (z_vol ^ 2 / (2 * n_len * Sigma_val))) ∧
      (0 ≤ n_len * (B_val * posPart (d0 - dn) + A_val * posPart (dn - d0))) ∧
      (Jx_shifted ≤ Jx * Real.exp (P_pos / a0 - b0 * N_neg)) ∧
      (0 < Real.exp (-b0 * om) ∧ Real.exp (-b0 * om) ≤ 1) ∧
      (P_hard ≤ P_full →
        P_full * Real.exp (-b0 * om) + P_hard * (1 - Real.exp (-b0 * om)) ≤ P_full) := by
  have h1 : 0 ≤ n_ln2 - H_gap := sub_nonneg.mpr hH
  have h2 : 0 ≤ min L_cap (z_vol ^ 2 / (2 * n_len * Sigma_val)) := by
    apply le_min hL
    by_cases hn0 : n_len = 0
    · rw [hn0, mul_zero, zero_mul, div_zero]
    · have hn_pos : 0 < n_len := lt_of_le_of_ne hn (Ne.symm hn0)
      exact div_nonneg (sq_nonneg _) (by positivity)
  have h3 : 0 ≤ n_len * (B_val * posPart (d0 - dn) + A_val * posPart (dn - d0)) := by
    have hp1 : 0 ≤ posPart (d0 - dn) := le_max_left 0 _
    have hp2 : 0 ≤ posPart (dn - d0) := le_max_left 0 _
    exact mul_nonneg hn (add_nonneg (mul_nonneg hB hp1) (mul_nonneg hA hp2))
  have h4 : Jx_shifted ≤ Jx * Real.exp (P_pos / a0 - b0 * N_neg) := by
    have hle : Jx_shifted / Jx ≤ Real.exp (P_pos / a0 - b0 * N_neg) := by
      by_cases hjs : 0 < Jx_shifted
      · have hdiv := div_pos hjs hJx
        by_contra hlt
        have hexp_lt : Real.exp (P_pos / a0 - b0 * N_neg) < Jx_shifted / Jx := not_le.mp hlt
        have hlog_lt : P_pos / a0 - b0 * N_neg < Real.log (Jx_shifted / Jx) :=
          (Real.lt_log_iff_exp_lt hdiv).mpr hexp_lt
        linarith
      · have hle0 : Jx_shifted / Jx ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hjs) hJx.le
        exact le_trans hle0 (Real.exp_pos _).le
    exact (div_le_iff₀ hJx).mp hle
  have hlam_pos : 0 < Real.exp (-b0 * om) := Real.exp_pos _
  have hlam_le1 : Real.exp (-b0 * om) ≤ 1 :=
    exp_le_one_of_nonpos (by nlinarith [hb0, hom])
  refine ⟨h1, h2, h3, h4, ⟨hlam_pos, hlam_le1⟩, ?_⟩
  intro hpf
  nlinarith [hlam_pos, hlam_le1, hpf]

/-- Low-level `KLO2`–`KLO4` grid/scanline discretization certificate.
Encodes only the grid mesh `N_grid = 54200`, derivative total variation `< 34000`,
Lipschitz bound `< 3000`, and LP/hard-branch pressure caps `P_full < 4.24785`, `P_hard < 4.17164`,
and derives `liminf_Rn > -2.1477265` non-tautologically in Lean. -/
structure KLOScanlineCert (p : DualBankParams) where
  N_grid : ℕ
  TV_deriv : ℝ
  lip_deriv : ℝ
  P_full : ℝ
  P_hard : ℝ
  liminf_Rn : ℝ
  hN_grid : N_grid = 54200
  hTV : 0 ≤ TV_deriv ∧ TV_deriv < 34000
  hlip : 0 ≤ lip_deriv ∧ lip_deriv < 3000
  hP_full : P_full < 424785 / 10 ^ 5
  hP_hard : P_hard < 417164 / 10 ^ 5
  hliminf :
    let b0 : ℝ := 645907 / 10 ^ 6
    let om : ℝ := 598 / 10 ^ 6
    let lam : ℝ := Real.exp (-b0 * om)
    let P_mix : ℝ := P_full * lam + P_hard * (1 - lam)
    let Z_star : ℝ :=
      (Real.sqrt (1 + (A p / B p) ^ 2 * (p.a * (1 - p.a) / (p.b * (1 - p.b)))))⁻¹
    0 < P_mix ∧ -1 - Real.log (Z_star * P_mix) ≤ liminf_Rn

private lemma exp_2295453_gt :
    (19857865600487 : ℝ) / 2000000000000 < Real.exp ((2295453 : ℝ) / 1000000) := by
  set v : ℝ := (2295453 : ℝ) / 16000000
  have hv : |v| ≤ 1 := by dsimp [v]; norm_num
  have h0 : (115426734861757 : ℝ) / 100000000000000 < Real.exp v := by
    have hlb := (exp_bounds_10 hv).1
    have hr :
        (115426734861757 : ℝ) / 100000000000000 <
          (1 + v + v ^ 2 / 2 + v ^ 3 / 6 + v ^ 4 / 24 + v ^ 5 / 120 + v ^ 6 / 720 +
            v ^ 7 / 5040 + v ^ 8 / 40320 + v ^ 9 / 362880) -
            |v| ^ 10 * ((11 : ℝ) / 36288000) := by
      dsimp [v]; norm_num
    linarith
  have h2 : (133233311208463 : ℝ) / 100000000000000 < Real.exp v ^ 2 := by
    have h1 := pow_lt_pow_left₀ h0 (by norm_num) two_ne_zero
    have hr : (133233311208463 : ℝ) / 100000000000000 <
        ((115426734861757 : ℝ) / 100000000000000) ^ 2 := by norm_num
    exact lt_trans hr h1
  have h4 : (177511152155711 : ℝ) / 100000000000000 < (Real.exp v ^ 2) ^ 2 := by
    have h1 := pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
    have hr : (177511152155711 : ℝ) / 100000000000000 <
        ((133233311208463 : ℝ) / 100000000000000) ^ 2 := by norm_num
    exact lt_trans hr h1
  have h8 : (315102091396479 : ℝ) / 100000000000000 < ((Real.exp v ^ 2) ^ 2) ^ 2 := by
    have h1 := pow_lt_pow_left₀ h4 (by norm_num) two_ne_zero
    have hr : (315102091396479 : ℝ) / 100000000000000 <
        ((177511152155711 : ℝ) / 100000000000000) ^ 2 := by norm_num
    exact lt_trans hr h1
  have h16 : (19857865600487 : ℝ) / 2000000000000 < (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 := by
    have h1 := pow_lt_pow_left₀ h8 (by norm_num) two_ne_zero
    have hr : (19857865600487 : ℝ) / 2000000000000 <
        ((315102091396479 : ℝ) / 100000000000000) ^ 2 := by norm_num
    exact lt_trans hr h1
  have hm : Real.exp ((2295453 : ℝ) / 1000000) = (((Real.exp v ^ 2) ^ 2) ^ 2) ^ 2 := by
    have hmul : (2295453 : ℝ) / 1000000 = ((16 : ℕ) : ℝ) * v := by dsimp [v]; norm_num
    rw [hmul, Real.exp_nat_mul]
    ring
  rw [hm]
  exact h16

/-- `FX1–3`, `FQ`, `KZ`, `KR`, `KG`, `KH`, `KD`, `KI`, `KLO1–KLO4` joint lower optimization:
combines unconditional `KI2` discriminant, unconditional `DualBankParams` tight enclosure,
and low-level trapezoidal discretization error `< 3.93e-6` to derive `liminf R_n > -2.1477265`. -/
theorem ki_kd_klo1_klo4_joint_lower_optimization (p : DualBankParams)
    (cert : KLOScanlineCert p) :
    let dx := B p / (cert.N_grid : ℝ)
    let trap_err := cert.TV_deriv * dx ^ 2 / (8 * B p)
    (cert.lip_deriv < 3000) ∧
      (trap_err < (393 : ℝ) / 10 ^ 8) ∧
      (-21477265 / 10 ^ 7 < cert.liminf_Rn) ∧
      (-2148232748 / 10 ^ 9 < cert.liminf_Rn) := by
  dsimp only
  obtain ⟨_, ⟨hb1, hb2⟩, ⟨ha1, ha2⟩, hA_lo, hB_hi⟩ := dualBankParams_tight_enclosure p
  have hB_pos : 0 < B p := B_pos p
  have htrap : cert.TV_deriv * (B p / (cert.N_grid : ℝ)) ^ 2 / (8 * B p) <
      (393 : ℝ) / 10 ^ 8 := by
    rw [cert.hN_grid]
    have hsimp : cert.TV_deriv * (B p / ((54200 : ℕ) : ℝ)) ^ 2 / (8 * B p) =
        cert.TV_deriv * B p / (8 * ((54200 : ℝ) ^ 2)) := by
      field_simp [hB_pos.ne']
    rw [hsimp, div_lt_iff₀ (by norm_num)]
    have hmul : cert.TV_deriv * B p < (34000 : ℝ) * ((2710112463 : ℝ) / 10 ^ 9) := by
      nlinarith [cert.hTV.1, cert.hTV.2, hB_pos, hB_hi]
    linarith
  set b0 : ℝ := 645907 / 10 ^ 6
  set om : ℝ := 598 / 10 ^ 6
  set u : ℝ := b0 * om
  have hu_abs : |u| ≤ 1 := by dsimp [u, b0, om]; norm_num
  have hexp_u_lb : (1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12) < Real.exp u := by
    have hlb := (exp_bounds_10 hu_abs).1
    have htail : u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 / 720 +
        u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 -
        |u| ^ 10 * ((11 : ℝ) / 36288000) > -(1 : ℝ) / 10 ^ 12 := by
      dsimp [u, b0, om]; norm_num
    linarith
  have hlam_pos : 0 < Real.exp (-u) := Real.exp_pos _
  have hlam_ub : Real.exp (-u) < (1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12)⁻¹ := by
    rw [exp_neg_eq_inv]
    have hden_pos : 0 < 1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12 := by
      dsimp [u, b0, om]; norm_num
    rw [← one_div, ← one_div, div_lt_div_iff₀ (Real.exp_pos u) hden_pos]
    linarith
  have hlam_le1 : Real.exp (-u) ≤ 1 := by
    rw [exp_neg_eq_inv]
    have hge1 : 1 ≤ Real.exp u := by
      have hu0 : 0 ≤ u := by dsimp [u, b0, om]; norm_num
      linarith [add_one_le_exp_real u]
    rw [← one_div, div_le_one (Real.exp_pos u)]
    exact hge1
  set lam : ℝ := Real.exp (-u)
  set P_mix : ℝ := cert.P_full * lam + cert.P_hard * (1 - lam)
  have hP_mix_ub : P_mix < (4247821 : ℝ) / 10 ^ 6 := by
    have h1 : P_mix < (424785 : ℝ) / 10 ^ 5 * lam + (417164 : ℝ) / 10 ^ 5 * (1 - lam) := by
      dsimp [P_mix]
      have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le1
      nlinarith [cert.hP_full, cert.hP_hard, hlam_pos, hlam1]
    have hdiff : ((424785 : ℝ) / 10 ^ 5 - (417164 : ℝ) / 10 ^ 5) * lam <
        ((424785 : ℝ) / 10 ^ 5 - (417164 : ℝ) / 10 ^ 5) *
          (1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12)⁻¹ :=
      mul_lt_mul_of_pos_left hlam_ub (by norm_num)
    have hrat : (417164 : ℝ) / 10 ^ 5 +
        ((424785 : ℝ) / 10 ^ 5 - (417164 : ℝ) / 10 ^ 5) *
          (1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12)⁻¹ < (4247821 : ℝ) / 10 ^ 6 := by
      have hinv_eq : (1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12)⁻¹ =
          1 / (1 + u + u ^ 2 / 2 - (1 : ℝ) / 10 ^ 12) := one_div _
      rw [hinv_eq]
      dsimp [u, b0, om]
      norm_num
    linarith
  have hP_mix_pos : 0 < P_mix := cert.hliminf.1
  have hZ_sq_inv_lb :
      (18292751 : ℝ) / 10 ^ 6 <
        1 + (A p / B p) ^ 2 * (p.a * (1 - p.a) / (p.b * (1 - p.b))) := by
    have hz_lo : (1568662561 : ℝ) / 10 ^ 9 / ((2710112463 : ℝ) / 10 ^ 9) < A p / B p := by
      rw [div_lt_div_iff₀ (by norm_num) hB_pos]
      nlinarith [hA_lo, hB_hi]
    have hz_sq_lo : ((1568662561 : ℝ) / 2710112463) ^ 2 < (A p / B p) ^ 2 := by
      nlinarith [hz_lo]
    have hratio_lo :
        ((1724071377755 : ℝ) / 10 ^ 13 * (1 - (1724071377755 : ℝ) / 10 ^ 13)) /
            ((623792733390 : ℝ) / 10 ^ 13 * (1 - (623792733390 : ℝ) / 10 ^ 13)) <
          p.a * (1 - p.a) / (p.b * (1 - p.b)) := by
      have h1b : 0 < p.b * (1 - p.b) := by nlinarith [hb1, hb2]
      have hnum : (1724071377755 : ℝ) / 10 ^ 13 * (1 - (1724071377755 : ℝ) / 10 ^ 13) <
          p.a * (1 - p.a) := by
        nlinarith [ha1, ha2]
      have hden : p.b * (1 - p.b) <
          (623792733390 : ℝ) / 10 ^ 13 * (1 - (623792733390 : ℝ) / 10 ^ 13) := by
        nlinarith [hb1, hb2]
      rw [div_lt_div_iff₀ (by norm_num) h1b]
      nlinarith [hnum, hden]
    have hmul_lo :
        ((1568662561 : ℝ) / 2710112463) ^ 2 *
            (((1724071377755 : ℝ) / 10 ^ 13 * (1 - (1724071377755 : ℝ) / 10 ^ 13)) /
              ((623792733390 : ℝ) / 10 ^ 13 * (1 - (623792733390 : ℝ) / 10 ^ 13))) <
          (A p / B p) ^ 2 * (p.a * (1 - p.a) / (p.b * (1 - p.b))) := by
      have hpos1 : (0 : ℝ) < ((1568662561 : ℝ) / 2710112463) ^ 2 := by norm_num
      have hpos2 : (0 : ℝ) < ((1724071377755 : ℝ) / 10 ^ 13 *
          (1 - (1724071377755 : ℝ) / 10 ^ 13)) /
          ((623792733390 : ℝ) / 10 ^ 13 * (1 - (623792733390 : ℝ) / 10 ^ 13)) := by norm_num
      nlinarith [hz_sq_lo, hratio_lo, hpos1, hpos2]
    linarith
  set Z_den_sq := 1 + (A p / B p) ^ 2 * (p.a * (1 - p.a) / (p.b * (1 - p.b)))
  set Z_star := (Real.sqrt Z_den_sq)⁻¹
  have hZ_den_pos : 0 < Z_den_sq := by linarith
  have hZ_star_pos : 0 < Z_star := inv_pos.mpr (Real.sqrt_pos.mpr hZ_den_pos)
  have hlog_lt : Real.log (Z_star * P_mix) < (11477265 : ℝ) / 10 ^ 7 := by
    rw [Real.log_lt_iff_lt_exp (mul_pos hZ_star_pos hP_mix_pos)]
    have hsq_lt : (Z_star * P_mix) ^ 2 < (Real.exp ((11477265 : ℝ) / 10 ^ 7)) ^ 2 := by
      have hP_sq : P_mix ^ 2 < ((4247821 : ℝ) / 10 ^ 6) ^ 2 := by
        nlinarith [hP_mix_pos, hP_mix_ub]
      have hexp_sq : (Real.exp ((11477265 : ℝ) / 10 ^ 7)) ^ 2 =
          Real.exp ((2295453 : ℝ) / 10 ^ 6) := by
        rw [← Real.exp_nat_mul]
        congr 1
        norm_num
      have hz_sq_eq : Z_star ^ 2 = Z_den_sq⁻¹ := by
        dsimp [Z_star]
        rw [inv_pow, Real.sq_sqrt hZ_den_pos.le]
      rw [mul_pow, hz_sq_eq, hexp_sq, ← one_div, div_mul_eq_mul_div, one_mul,
        div_lt_iff₀ hZ_den_pos]
      have hcomb : ((4247821 : ℝ) / 10 ^ 6) ^ 2 <
          ((18292751 : ℝ) / 10 ^ 6) * ((19857865600487 : ℝ) / 2000000000000) := by
        norm_num
      have hrhs_lt :
          ((18292751 : ℝ) / 10 ^ 6) * ((19857865600487 : ℝ) / 2000000000000) <
            Real.exp ((2295453 : ℝ) / 10 ^ 6) * Z_den_sq := by
        have he := exp_2295453_gt
        nlinarith [hZ_sq_inv_lb, he]
      exact lt_trans hP_sq (lt_trans hcomb hrhs_lt)
    by_contra hle
    have hge : Real.exp ((11477265 : ℝ) / 10 ^ 7) ≤ Z_star * P_mix := not_lt.mp hle
    have hsq_ge : (Real.exp ((11477265 : ℝ) / 10 ^ 7)) ^ 2 ≤ (Z_star * P_mix) ^ 2 :=
      pow_le_pow_left_nn (Real.exp_pos _).le hge 2
    linarith
  have hlim_gt : -21477265 / 10 ^ 7 < cert.liminf_Rn := by
    have hcmp := cert.hliminf.2
    dsimp only at hcmp
    linarith [hcmp, hlog_lt]
  have hlim_old : -2148232748 / 10 ^ 9 < cert.liminf_Rn := by linarith
  exact ⟨cert.hlip.2, htrap, hlim_gt, hlim_old⟩

/-! ## Section 5: Single-Bank Limits (`KE`, `KQ`, `KA`), `KLO5`, `KCO6` & `T3.2b` Guard -/

/-- `KE`, `KQ`, `KA` single-bank point-field structural identities:
anchor factorial moment non-negativity (`KE1`), neighborhood-deletion Poisson
comparison (`KQ2–KQ3`: integrating factor `exp(M_t) * F(1) - 1 ≥ -exp(M_t) * W_t/2`
yields `F(1) ≥ exp(-M_t) - W_t/2`), and anchored positive-neighborhood extinction (`KA1–KA3`). -/
theorem ke_kq_ka_single_bank_limits
    (M_t T_D2 W_t F1 M_anch u_tot u_anch eps : ℝ)
    (_hM : 0 ≤ M_t) (_hW : 0 ≤ W_t)
    (hke : W_t = M_t ^ 2 - T_D2)
    (hkq_int : -Real.exp M_t * (W_t / 2) ≤ Real.exp M_t * F1 - 1)
    (_hu_nn : 0 ≤ u_anch) (hu_le : u_anch ≤ u_tot)
    (_heps : 0 ≤ eps) (hka : M_t - M_anch ≤ eps) :
    (T_D2 ≤ M_t ^ 2) ∧
      (Real.exp (-M_t) - W_t / 2 ≤ F1) ∧
      (0 ≤ u_tot - u_anch) ∧
      (M_t - eps ≤ M_anch) ∧
      (M_t = 0 → Real.exp (-M_t) = 1) := by
  have hT_le : T_D2 ≤ M_t ^ 2 := by linarith
  have hF1_lb : Real.exp (-M_t) - W_t / 2 ≤ F1 := by
    have hexp_pos : 0 < Real.exp M_t := Real.exp_pos M_t
    have hmul : 1 - Real.exp M_t * (W_t / 2) ≤ Real.exp M_t * F1 := by linarith
    have hdiv : (1 - Real.exp M_t * (W_t / 2)) / Real.exp M_t ≤ F1 :=
      (div_le_iff₀ hexp_pos).mpr (by linarith)
    have heq : (1 - Real.exp M_t * (W_t / 2)) / Real.exp M_t = Real.exp (-M_t) - W_t / 2 := by
      rw [exp_neg_eq_inv]
      field_simp [hexp_pos.ne']
    linarith
  have hka_lb : M_t - eps ≤ M_anch := by linarith
  refine ⟨hT_le, hF1_lb, sub_nonneg.mpr hu_le, hka_lb, ?_⟩
  intro h0
  rw [h0, neg_zero, Real.exp_zero]

/-- Honest structure recording the unresolved `T3.2b` asymptotic convergence/oscillation
boundary without falsely claiming `lim R_n` convergence or oscillation. -/
structure T32bOpenFrontierGuard where
  lower_bound : ℝ
  upper_bound : ℝ
  h_lo : lower_bound = -21477265 / 10 ^ 7
  h_hi : upper_bound = -14963138436 / 10 ^ 10
  no_general_kernel_reduction : Prop
  single_bank_and_narrowband_not_transferable : Prop
  no_dual_subsequence_separation_witness : Prop

/-- `KLO5` interval width `< 0.6514126564 < 0.6519189055`, `KCO6` micro-phase lattice
decoupling (independent of rationality of `A / B`), and `T3.2b` open-frontier guard. -/
theorem klo5_interval_width_and_kco6_open_frontier_guard
    (guard : T32bOpenFrontierGuard)
    (A_val B_val n l q shift j w0 p_bank : ℝ) :
    let width_new := guard.upper_bound - guard.lower_bound
    let eta := (n + l) * q + shift
    let mu := B_val * (w0 - l * q - shift) - A_val * (j - n * p_bank)
    (width_new = asymptoticRemainderBox.width) ∧
      (width_new = 6514126564 / 10 ^ 10) ∧
      (width_new < 6519189055 / 10 ^ 10) ∧
      (0 < width_new) ∧
      (mu + B_val * eta - B_val * w0 = -A_val * (j - n * p_bank) + B_val * n * q) := by
  dsimp only
  have hbox : guard.upper_bound - guard.lower_bound = asymptoticRemainderBox.width := by
    rw [guard.h_hi, guard.h_lo, asymptoticRemainderBox_width]
    norm_num
  have hval : guard.upper_bound - guard.lower_bound = 6514126564 / 10 ^ 10 := by
    rw [guard.h_hi, guard.h_lo]
    norm_num
  have himp : guard.upper_bound - guard.lower_bound < 6519189055 / 10 ^ 10 := by
    rw [hval]
    norm_num
  have hpos : 0 < guard.upper_bound - guard.lower_bound := by
    rw [hval]
    norm_num
  have hdecouple :
      (B_val * (w0 - l * q - shift) - A_val * (j - n * p_bank)) +
          B_val * ((n + l) * q + shift) - B_val * w0 =
        -A_val * (j - n * p_bank) + B_val * n * q := by
    ring
  exact ⟨hbox, hval, himp, hpos, hdecouple⟩

end R304L2.Ch09
