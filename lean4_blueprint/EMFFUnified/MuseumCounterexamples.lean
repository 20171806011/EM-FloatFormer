/-
Copyright (c) 2026 EM-FloatFormer GUT-20 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EM-FloatFormer GUT-20 Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Canonical GUT-04 Museum Counterexamples (`EMFFUnified/MuseumCounterexamples.lean`)

Standalone, cloud-CI-ready Lean 4.36.0 + Mathlib v4.36.0 formalization machine-proving all four
canonical GUT-04 Museum counterexamples (`museum/M023..M026`, `certificates/verify_gut04_*.py`):
1. **Museum `M-023`** (`m023_sin_strictly_above_cubic`,
   `m023_all_bit_budgets_cosine_strictly_below_geodesic`, `m023_b1_exact_closed_form_witness`,
   `m023_valid_uniform_two_sided_bracket`): Unconditional analytic proof that for EVERY `x > 0`,
   `x - x^3 / 6 < Real.sin x`, refuting the reversed legacy Theorem I.2 inequality for ALL bit
   budgets `b : ℕ` and ALL `ρ_AWGN > 0`, with exact `b = 1` witness `1 - 2 / π < π^2 / 24` and
   valid two-sided fifth-order bracket `x^2 / 6 - x^4 / 120 ≤ 1 - sin x / x < x^2 / 6`.
2. **Museum `M-024`** (`m024_bit_nat_omission_strict_negative_entropy`,
   `m024_capacity_inflation_exceeds_44_percent`, `m024_exponential_collapse_factor`): Machine-proved
   `|G| = 16, b_bits = 3` witness where omitting `ln 2` produces strictly negative residual entropy
   `ln 16 - 3 < 0` vs. true `ln 16 - 3 ln 2 = ln 2 > 0`, `> 44%` capacity inflation
   `1 / ln 2 > 144 / 100`, and exponential bound collapse `(e / 2)^(2 b) > 1` (`> 184 / 100` at
   `b = 1`).
3. **Museum `M-025`** (`m025_pointwise_fixed_shift_vanishes`,
   `m025_uniform_quantifier_swap_exact_separation`): Exact closed-form noncompact `ℝ_+` window
   averaging operator on `1_{x ≥ 1}` proving pointwise vanishing `lim_{L → ∞} drift(s, L) = 0` for
   every fixed shift `s`, yet exact uniform separation `0 < 1 / 2 < 1` for EVERY window `L > 0`.
4. **Museum `M-026`** (`m026_expectation_vs_worst_history_cutoff_inversion`,
   `m026_markov_tv_sq_repair_restores_cutoff_soundness`): Exact `p = 1 / 1000` two-branch witness
   proving expectation-Pinsker spectral-cutoff inversion (`aObs * √(Δ_I / 2) < 1 / 25 < 4 / 5`
   while realized rare-branch drift `aObs * TV_1 = 1 > 4 / 5`, `> 25×` violation) AND proving that
   the Markov-on-`TV^2` high-probability guard at `ζ = 1 / 1000` restores cutoff soundness.

All logarithms are in **nats** (`Real.log`); all analytic bounds are proved from first principles
using only verified green Mathlib v4.36.0 primitives. Zero `sorry`, zero `admit`, zero
`native_decide`, zero `opaque`, and zero custom axioms.
-/

@[expose] public section

namespace EMFFUnified.MuseumCounterexamples

/-! ## Section 0: First-Principles Elementary Analytic Taylor Primitives -/

section AnalyticPrimitives

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ u : ℝ, g u = f u) (hd : f' = g') :
    HasDerivAt g g' x := by
  have heq : g = f := funext hfg
  subst heq
  subst hd
  exact h

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf' : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun y _ =>
    (hderiv y).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := fun y _ =>
    (hderiv y).differentiableAt.differentiableWithinAt
  have hnn : ∀ y ∈ interior (Set.Icc 0 x), 0 ≤ deriv f y := fun y hy => by
    rw [(hderiv y).deriv]
    exact hf' y (interior_subset hy).1
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff hnn
  have hle := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rwa [hf0] at hle

private lemma cos_le_one_elem (x : ℝ) : Real.cos x ≤ 1 := by
  nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]

private lemma sin_ge_neg_one_elem (x : ℝ) : -1 ≤ Real.sin x := by
  nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]

private lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun _ => rfl) rfl)
    (fun t _ => by linarith only [cos_le_one_elem t]) hx
  linarith only [h]

private lemma cos_ge_taylor2_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => t - Real.sin t)
    (by norm_num [Real.cos_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_cos t).sub
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))))
      (fun u => by
        change Real.cos u - (1 - u ^ 2 / 2) = Real.cos u - (1 - 1 / 2 * u ^ 2)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [sin_le_self_nonneg ht]) hx
  linarith only [h]

private lemma sin_ge_taylor3_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_sin t).sub
        ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))))
      (fun u => by
        change Real.sin u - (u - u ^ 3 / 6) = Real.sin u - (u - 1 / 6 * u ^ 3)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [cos_ge_taylor2_nonneg ht]) hx
  linarith only [h]

private lemma cos_le_taylor4_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
    (by norm_num [Real.cos_zero])
    (fun t => hasDerivAt_of_eq
      ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
        ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub (Real.hasDerivAt_cos t))
      (fun u => by
        change (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u =
          (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4) - Real.cos u
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [sin_ge_taylor3_nonneg ht]) hx
  linarith only [h]

private lemma sin_le_taylor5_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
        ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub (Real.hasDerivAt_sin t))
      (fun u => by
        change (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u =
          (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5) - Real.sin u
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [cos_le_taylor4_nonneg ht]) hx
  linarith only [h]

private lemma cos_ge_taylor6_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
    (by norm_num [Real.cos_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_cos t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).sub
          ((hasDerivAt_pow 6 t).const_mul (1 / 720 : ℝ))))
      (fun u => by
        change Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720) =
          Real.cos u - (1 - 1 / 2 * u ^ 2 + 1 / 24 * u ^ 4 - 1 / 720 * u ^ 6)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [sin_le_taylor5_nonneg ht]) hx
  linarith only [h]

private lemma sin_ge_taylor7_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
    (by norm_num [Real.sin_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_sin t).sub
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))).sub
          ((hasDerivAt_pow 7 t).const_mul (1 / 5040 : ℝ))))
      (fun u => by
        change Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040) =
          Real.sin u - (u - 1 / 6 * u ^ 3 + 1 / 120 * u ^ 5 - 1 / 5040 * u ^ 7)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [cos_ge_taylor6_nonneg ht]) hx
  linarith only [h]

private lemma exp_ge_taylor2_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.exp t - (1 + t + t ^ 2 / 2))
    (f' := fun t => Real.exp t - (1 + t))
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_exp t).sub
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))))
      (fun u => by
        change Real.exp u - (1 + u + u ^ 2 / 2) = Real.exp u - (1 + u + 1 / 2 * u ^ 2)
        ring)
      (by norm_num; ring))
    (fun t _ => by linarith only [Real.add_one_le_exp t]) hx
  linarith only [h]

private lemma exp_ge_taylor3_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
    (f' := fun t => Real.exp t - (1 + t + t ^ 2 / 2))
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_exp t).sub
        ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))))
      (fun u => by
        change Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6) =
          Real.exp u - (1 + u + 1 / 2 * u ^ 2 + 1 / 6 * u ^ 3)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [exp_ge_taylor2_nonneg ht]) hx
  linarith only [h]

private lemma exp_ge_taylor4_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
    (f' := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_exp t).sub
        (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))))
      (fun u => by
        change Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) =
          Real.exp u - (1 + u + 1 / 2 * u ^ 2 + 1 / 6 * u ^ 3 + 1 / 24 * u ^ 4)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [exp_ge_taylor3_nonneg ht]) hx
  linarith only [h]

private lemma exp_ge_taylor5_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
    (f' := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
    (by norm_num [Real.exp_zero])
    (fun t => hasDerivAt_of_eq
      ((Real.hasDerivAt_exp t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ))).add
          ((hasDerivAt_pow 4 t).const_mul (1 / 24 : ℝ))).add
          ((hasDerivAt_pow 5 t).const_mul (1 / 120 : ℝ))))
      (fun u => by
        change Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) =
          Real.exp u -
            (1 + u + 1 / 2 * u ^ 2 + 1 / 6 * u ^ 3 + 1 / 24 * u ^ 4 + 1 / 120 * u ^ 5)
        ring)
      (by norm_num; ring))
    (fun t ht => by linarith only [exp_ge_taylor4_nonneg ht]) hx
  linarith only [h]

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have hneg := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have hpos : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith
  have hinv : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have hmul := mul_le_mul_of_nonneg_left hpos (Real.exp_pos (1 / 4 : ℝ)).le
    have hcancel : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hinv 4
  have h4 : Real.exp (1 / 4 : ℝ) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [h4] at hpow
  norm_num at hpow
  linarith

private lemma exp_one_ge_163_div_60 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
  have h := exp_ge_taylor5_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h
  linarith

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num : (1 : ℝ) < 2)

private lemma log_two_lt_25_div_36 : Real.log 2 < (25 / 36 : ℝ) := by
  have h4 := exp_ge_taylor4_nonneg (show (0 : ℝ) ≤ (25 / 36 : ℝ) by norm_num)
  have hgt : (2 : ℝ) < Real.exp (25 / 36 : ℝ) := by
    norm_num at h4
    linarith
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hgt
  rwa [Real.log_exp] at hl

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
    by_contra hge
    have h2 : (2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := not_lt.mp hge
    have h4 : (4 : ℝ) ≤ Real.exp (1 / 2 : ℝ) ^ 2 := by nlinarith
    linarith [exp_one_lt_four]
  have hl := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hlt
  rwa [Real.log_exp] at hl

end AnalyticPrimitives

/-! ## Section 1: Museum `M-023` — Circular Quantization Cosine Sign Reversal -/

section MuseumM023

/-- Exact circular cosine quantization distortion `1 - sin(π 2^{-b}) / (π 2^{-b})` at `b` bits. -/
noncomputable def cosineQuantDist (b : ℕ) : ℝ :=
  1 - Real.sin (Real.pi / (2 : ℝ) ^ b) / (Real.pi / (2 : ℝ) ^ b)

/-- Geodesic half-variance benchmark `(π^2 / 6) * 2^{-2 b}` at `b` bits. -/
noncomputable def geodesicHalfVar (b : ℕ) : ℝ :=
  (Real.pi ^ 2 / 6) / (2 : ℝ) ^ (2 * b)

/-- **Museum `M-023` Analytic Core (`m023_sin_strictly_above_cubic`)**:
For EVERY `x > 0`, `x - x^3 / 6 < Real.sin x` strictly (unconditional refutation of the legacy
reversed sign in Theorem I.2). -/
theorem m023_sin_strictly_above_cubic {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 < Real.sin x := by
  by_cases hle : x ≤ 6
  · have h7 := sin_ge_taylor7_nonneg hx.le
    have hrem : 0 < x ^ 5 * (42 - x ^ 2) / 5040 := by
      have hx5 : 0 < x ^ 5 := by positivity
      have h42 : 0 < 42 - x ^ 2 := by nlinarith
      exact div_pos (mul_pos hx5 h42) (by norm_num)
    have hid :
        (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) - (x - x ^ 3 / 6) =
          x ^ 5 * (42 - x ^ 2) / 5040 := by ring
    linarith
  · have hgt : 6 < x := not_le.mp hle
    have hsin : -1 ≤ Real.sin x := sin_ge_neg_one_elem x
    have hx2 : 30 < x ^ 2 - 6 := by nlinarith
    have hprod : 180 < x * (x ^ 2 - 6) := by nlinarith
    have hid : x - x ^ 3 / 6 = -(x * (x ^ 2 - 6)) / 6 := by ring
    linarith

/-- **Museum `M-023` Global Refutation (`m023_all_bit_budgets_cosine_strictly_below_geodesic`)**:
For EVERY bit budget `b : ℕ` and EVERY `ρ_AWGN > 0`, exact cosine quantization distortion is
**strictly smaller** than the geodesic half-variance `(π^2 / 6) 2^{-2 b}`:
`ρ_AWGN * (1 - sin(π 2^{-b}) / (π 2^{-b})) < ρ_AWGN * (π^2 / 6) 2^{-2 b}`. -/
theorem m023_all_bit_budgets_cosine_strictly_below_geodesic
    (rhoAwgn : ℝ) (hrho : 0 < rhoAwgn) (b : ℕ) :
    rhoAwgn * cosineQuantDist b < rhoAwgn * geodesicHalfVar b := by
  let s : ℝ := Real.pi / (2 : ℝ) ^ b
  have hs_pos : 0 < s := div_pos Real.pi_pos (by positivity)
  have hsin : s - s ^ 3 / 6 < Real.sin s := m023_sin_strictly_above_cubic hs_pos
  have hsinc : 1 - s ^ 2 / 6 < Real.sin s / s := by
    rw [lt_div_iff₀ hs_pos]
    have hmul : (1 - s ^ 2 / 6) * s = s - s ^ 3 / 6 := by ring
    linarith
  have hdist : 1 - Real.sin s / s < s ^ 2 / 6 := by linarith
  have hgeo : s ^ 2 / 6 = geodesicHalfVar b := by
    dsimp only [s]
    unfold geodesicHalfVar
    have hpow : ((2 : ℝ) ^ b) ^ 2 = (2 : ℝ) ^ (2 * b) := by
      rw [← pow_mul, mul_comm b 2]
    rw [div_pow, hpow, div_div, div_div, mul_comm ((2 : ℝ) ^ (2 * b)) 6]
  have hstrict : cosineQuantDist b < geodesicHalfVar b := by
    unfold cosineQuantDist
    change 1 - Real.sin s / s < geodesicHalfVar b
    linarith
  exact mul_lt_mul_of_pos_left hstrict hrho

/-- **Museum `M-023` Exact `b = 1` Closed-Form Witness (`m023_b1_exact_closed_form_witness`)**:
At `b = 1` (`step = π / 2`), `sin(π / 2) = 1` yields the exact closed-form separation
`1 - 2 / π < π^2 / 24` (numerically `0.363380 < 0.411234`, refuting `≥`). -/
theorem m023_b1_exact_closed_form_witness :
    cosineQuantDist 1 = 1 - 2 / Real.pi ∧
    geodesicHalfVar 1 = Real.pi ^ 2 / 24 ∧
    1 - 2 / Real.pi < Real.pi ^ 2 / 24 := by
  have hcos1 : cosineQuantDist 1 = 1 - 2 / Real.pi := by
    unfold cosineQuantDist
    rw [pow_one, Real.sin_pi_div_two]
    field_simp [Real.pi_pos.ne']
    try ring
  have hgeo1 : geodesicHalfVar 1 = Real.pi ^ 2 / 24 := by
    unfold geodesicHalfVar
    have hpow2 : (2 : ℝ) ^ (2 * 1 : ℕ) = 4 := by norm_num
    rw [hpow2]
    ring
  have hlt := m023_all_bit_budgets_cosine_strictly_below_geodesic 1 (by norm_num) 1
  rw [one_mul, one_mul, hcos1, hgeo1] at hlt
  exact ⟨hcos1, hgeo1, hlt⟩

/-- **Museum `M-023` Valid Two-Sided Fifth-Order Bracket (`m023_valid_uniform_two_sided_bracket`)**:
For EVERY `x > 0`, the exact cosine distortion obeys the valid two-sided algebraic bracket
`x^2 / 6 - x^4 / 120 ≤ 1 - sin x / x < x^2 / 6`. -/
theorem m023_valid_uniform_two_sided_bracket {x : ℝ} (hx : 0 < x) :
    x ^ 2 / 6 - x ^ 4 / 120 ≤ 1 - Real.sin x / x ∧
    1 - Real.sin x / x < x ^ 2 / 6 := by
  have hup := m023_sin_strictly_above_cubic hx
  have hlo := sin_le_taylor5_nonneg hx.le
  have h1 : Real.sin x / x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
    rw [div_le_iff₀ hx]
    have hmul : (1 - x ^ 2 / 6 + x ^ 4 / 120) * x = x - x ^ 3 / 6 + x ^ 5 / 120 := by ring
    linarith
  have h2 : 1 - x ^ 2 / 6 < Real.sin x / x := by
    rw [lt_div_iff₀ hx]
    have hmul : (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 := by ring
    linarith
  exact ⟨by linarith, by linarith⟩

end MuseumM023

/-! ## Section 2: Museum `M-024` — Bit-to-Nat `ln 2` Omission Collapse -/

section MuseumM024

/-- **Museum `M-024` Core Witness (`m024_bit_nat_omission_strict_negative_entropy`)**:
For a uniform `|G| = 16` group archive with `b_bits = 3` bits:
1. True nat-unit residual entropy is `ln 16 - 3 ln 2 = ln 2 > 0`;
2. Omitting the `ln 2` conversion produces `ln 16 - 3 < 0` (strictly negative discrete entropy,
   violating Shannon nonnegativity!). -/
theorem m024_bit_nat_omission_strict_negative_entropy :
    Real.log (16 : ℝ) - 3 * Real.log 2 = Real.log 2 ∧
    0 < Real.log (16 : ℝ) - 3 * Real.log 2 ∧
    Real.log (16 : ℝ) - 3 < 0 := by
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    simp only [Nat.cast_ofNat]
  have htrue : Real.log (16 : ℝ) - 3 * Real.log 2 = Real.log 2 := by
    rw [h16]
    ring
  have hpos : 0 < Real.log (16 : ℝ) - 3 * Real.log 2 := by
    rw [htrue]
    exact log_two_pos
  have hneg : Real.log (16 : ℝ) - 3 < 0 := by
    rw [h16]
    linarith [log_two_lt_25_div_36]
  exact ⟨htrue, hpos, hneg⟩

/-- **Museum `M-024` Capacity Inflation (`m024_capacity_inflation_exceeds_44_percent`)**:
Omitting `ln 2` inflates effective archive capacity by `1 / ln 2 > 144 / 100` (`> 44%`). -/
theorem m024_capacity_inflation_exceeds_44_percent :
    0 < Real.log 2 ∧ (144 / 100 : ℝ) < 1 / Real.log 2 := by
  refine ⟨log_two_pos, ?_⟩
  rw [lt_div_iff₀ log_two_pos]
  linarith [log_two_lt_25_div_36]

/-- **Museum `M-024` Exponential Bound Collapse (`m024_exponential_collapse_factor`)**:
In exponential rate-distortion formulas `exp(-2 b)` vs. `2^{-2 b} = exp(-2 b ln 2)`, omitting
`ln 2` underestimates the floor by the exponentially growing factor `(e / 2)^{2 b} > 1` for all
`b ≥ 1`, exceeding `184 / 100` already at `b = 1` (`(e / 2)^2 ≈ 1.8473`). -/
theorem m024_exponential_collapse_factor :
    (∀ b : ℕ, 1 ≤ b → (1 : ℝ) < (Real.exp 1 / 2) ^ (2 * b)) ∧
    (184 / 100 : ℝ) < (Real.exp 1 / 2) ^ 2 := by
  have hbase : (163 / 120 : ℝ) ≤ Real.exp 1 / 2 := by
    linarith [exp_one_ge_163_div_60]
  have hgt1 : (1 : ℝ) < Real.exp 1 / 2 := by linarith
  refine ⟨?_, ?_⟩
  · intro b hb
    have hpow := pow_lt_pow_left₀ hgt1 (by norm_num : (0 : ℝ) ≤ 1) (by omega : 2 * b ≠ 0)
    simpa using hpow
  · have hsq : (163 / 120 : ℝ) ^ 2 ≤ (Real.exp 1 / 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hbase 2
    have hnum : (184 / 100 : ℝ) < (163 / 120 : ℝ) ^ 2 := by norm_num
    linarith

end MuseumM024

/-! ## Section 3: Museum `M-025` — Noncompact `ℝ_+` Window Quantifier Swap -/

section MuseumM025

/-- Exact closed form of the bounded multiplicative window average `(Π_{W_L} 1_{x ≥ 1})(e^u)`
on `W_L = [e^{-L}, e^L]` with Haar measure `dt / t`: `clip_{[0, 1]}((L + u) / (2 L))`. -/
noncomputable def windowAvgStep (L u : ℝ) : ℝ :=
  max 0 (min 1 ((L + u) / (2 * L)))

private lemma clip01_sub_le_of_le {x y : ℝ} (hxy : x ≤ y) :
    max 0 (min 1 y) - max 0 (min 1 x) ≤ y - x ∧
    0 ≤ max 0 (min 1 y) - max 0 (min 1 x) := by
  have hmin_le : min 1 x ≤ min 1 y :=
    le_min (min_le_left 1 x) (le_trans (min_le_right 1 x) hxy)
  have hmono : max 0 (min 1 x) ≤ max 0 (min 1 y) :=
    max_le (le_max_left _ _) (le_trans hmin_le (le_max_right _ _))
  refine ⟨?_, by linarith⟩
  have h1 : (0 : ℝ) ≤ max 0 (min 1 x) + (y - x) := by
    have h0 : (0 : ℝ) ≤ max 0 (min 1 x) := le_max_left _ _
    linarith
  have h2 : min 1 y ≤ max 0 (min 1 x) + (y - x) := by
    by_cases hx1 : x ≤ 1
    · have hminx : min 1 x = x := min_eq_right hx1
      have hmx : x ≤ max 0 (min 1 x) := by
        rw [← hminx]
        exact le_max_right _ _
      have hmy : min 1 y ≤ y := min_le_right _ _
      linarith
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      have hminx : min 1 x = 1 := min_eq_left hx1'
      have hmx : (1 : ℝ) ≤ max 0 (min 1 x) := by
        rw [← hminx]
        exact le_max_right _ _
      have hmy : min 1 y ≤ 1 := min_le_left _ _
      linarith
  have hmax : max 0 (min 1 y) ≤ max 0 (min 1 x) + (y - x) := max_le h1 h2
  linarith

private lemma abs_clip01_sub_le (x y : ℝ) :
    |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  rcases le_total x y with hxy | hyx
  · have h := clip01_sub_le_of_le hxy
    have hflip : |max 0 (min 1 x) - max 0 (min 1 y)| =
        max 0 (min 1 y) - max 0 (min 1 x) := by
      rw [abs_of_nonpos (by linarith)]
      ring
    have habs : |x - y| = y - x := by
      rw [abs_of_nonpos (by linarith)]
      ring
    linarith
  · have h := clip01_sub_le_of_le hyx
    have hflip : |max 0 (min 1 x) - max 0 (min 1 y)| =
        max 0 (min 1 x) - max 0 (min 1 y) := abs_of_nonneg h.2
    have habs : |x - y| = x - y := abs_of_nonneg (by linarith)
    linarith

/-- **Museum `M-025` Pointwise Limit Vanishing (`m025_pointwise_fixed_shift_vanishes`)**:
For every fixed multiplicative log-shift `s : ℝ` and every `L > 0`, the window drift at `u = 0`
satisfies `|windowAvgStep L s - windowAvgStep L 0| ≤ |s| / (2 L)`. Hence for every fixed `s` and
every `ε > 0`, there exists `L_0 > 0` such that drift `< ε` for all `L ≥ L_0`
(`sup_s lim_{L → ∞} = 0`). -/
theorem m025_pointwise_fixed_shift_vanishes (s : ℝ) :
    (∀ L : ℝ, 0 < L → |windowAvgStep L s - windowAvgStep L 0| ≤ |s| / (2 * L)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L0 : ℝ, 0 < L0 ∧
      ∀ L : ℝ, L0 ≤ L → |windowAvgStep L s - windowAvgStep L 0| < ε) := by
  have hlip : ∀ L : ℝ, 0 < L → |windowAvgStep L s - windowAvgStep L 0| ≤ |s| / (2 * L) := by
    intro L hL
    unfold windowAvgStep
    have hstep := abs_clip01_sub_le ((L + s) / (2 * L)) ((L + 0) / (2 * L))
    have hdiff : (L + s) / (2 * L) - (L + 0) / (2 * L) = s / (2 * L) := by
      rw [← sub_div]
      congr 1
      ring
    rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < 2 * L)] at hstep
    exact hstep
  refine ⟨hlip, ?_⟩
  intro ε hε
  let L0 : ℝ := (|s| + 1) / (2 * ε) + 1
  have h2ε : 0 < 2 * ε := by linarith
  have hL0_pos : 0 < L0 := by
    dsimp only [L0]
    have hq : 0 ≤ (|s| + 1) / (2 * ε) := div_nonneg (by linarith [abs_nonneg s]) h2ε.le
    linarith
  refine ⟨L0, hL0_pos, ?_⟩
  intro L hLge
  have hL_pos : 0 < L := lt_of_lt_of_le hL0_pos hLge
  have hbound := hlip L hL_pos
  have hdiv_lt : |s| / (2 * L) < ε := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 * L)]
    have hge1 : (|s| + 1) / (2 * ε) < L := by
      dsimp only [L0] at hLge
      linarith
    have hmul : |s| + 1 < L * (2 * ε) := (div_lt_iff₀ h2ε).mp hge1
    have hcomm : ε * (2 * L) = L * (2 * ε) := by ring
    linarith
  exact lt_of_le_of_lt hbound hdiv_lt

/-- **Museum `M-025` Uniform Quantifier-Swap Refutation
(`m025_uniform_quantifier_swap_exact_separation`)**:
For EVERY finite window `L > 0` (no matter how large!):
1. At `u = 0, s = L`, exact drift equals `1 / 2`;
2. At `u = -L, s = 2 L`, exact drift equals `1`;
3. Exact strict hierarchy `0 < 1 / 2 < 1`, proving `lim_L sup_{u, s} = 1 > 0 = sup_s lim_L`. -/
theorem m025_uniform_quantifier_swap_exact_separation (L : ℝ) (hL : 0 < L) :
    |windowAvgStep L (0 + L) - windowAvgStep L 0| = 1 / 2 ∧
    |windowAvgStep L (-L + 2 * L) - windowAvgStep L (-L)| = 1 ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  have h2L : 2 * L ≠ 0 := by linarith
  have h0 : windowAvgStep L 0 = 1 / 2 := by
    unfold windowAvgStep
    have hfrac : (L + 0) / (2 * L) = 1 / 2 := by
      rw [div_eq_iff h2L]
      ring
    rw [hfrac]
    norm_num
  have hLval : windowAvgStep L L = 1 := by
    unfold windowAvgStep
    have hfrac : (L + L) / (2 * L) = 1 := by
      rw [div_eq_iff h2L]
      ring
    rw [hfrac]
    norm_num
  have hnegL : windowAvgStep L (-L) = 0 := by
    unfold windowAvgStep
    have hfrac : (L + -L) / (2 * L) = 0 := by
      have hz : L + -L = 0 := by ring
      rw [hz, zero_div]
    rw [hfrac]
    norm_num
  have h1 : |windowAvgStep L (0 + L) - windowAvgStep L 0| = 1 / 2 := by
    have h0L : 0 + L = L := by ring
    rw [h0L, hLval, h0]
    norm_num
  have h2 : |windowAvgStep L (-L + 2 * L) - windowAvgStep L (-L)| = 1 := by
    have hsum : -L + 2 * L = L := by ring
    rw [hsum, hLval, hnegL]
    norm_num
  exact ⟨h1, h2, by norm_num, by norm_num⟩

end MuseumM025

/-! ## Section 4: Museum `M-026` — Expectation-vs-Worst-History Pinsker Cutoff Inversion -/

section MuseumM026

/-- **Museum `M-026` Cutoff Inversion Witness
(`m026_expectation_vs_worst_history_cutoff_inversion`)**:
On the exact two-branch distribution `p = 1 / 1000`, `TV_0 = 0`, `TV_1 = 1 / 2`,
`Δ_I = (1 / 1000) ln 2` nats, `A_obs = 2`, and `‖J‖_op = 4 / 5`:
1. The expectation-Pinsker bound satisfies `√(Δ_I / 2) < 1 / 50`, so
   `A_obs * √(Δ_I / 2) < 1 / 25 < 4 / 5 = ‖J‖_op` (falsely certifying active editing!);
2. Yet on the realized rare branch `h = 1`, `A_obs * TV_1 = 1 > 4 / 5 = ‖J‖_op` (forcing
   zero-edit spectral cutoff!);
3. The realized-to-expected violation ratio strictly exceeds `25` (`≈ 26.858×`). -/
theorem m026_expectation_vs_worst_history_cutoff_inversion :
    let deltaI : ℝ := (1 / 1000 : ℝ) * Real.log 2
    let aObs : ℝ := 2
    let opNormJ : ℝ := 4 / 5
    let tv1 : ℝ := 1 / 2
    Real.sqrt (deltaI / 2) < 1 / 50 ∧
    aObs * Real.sqrt (deltaI / 2) < 1 / 25 ∧
    aObs * Real.sqrt (deltaI / 2) < opNormJ ∧
    opNormJ < aObs * tv1 ∧
    (25 : ℝ) < tv1 / Real.sqrt (deltaI / 2) := by
  dsimp only
  have hdelta_pos : 0 < (1 / 1000 : ℝ) * Real.log 2 / 2 := by
    linarith [log_two_pos]
  have hsq_lt : (1 / 1000 : ℝ) * Real.log 2 / 2 < (1 / 50 : ℝ) ^ 2 := by
    linarith [log_two_lt_25_div_36]
  have hrt_lt : Real.sqrt ((1 / 1000 : ℝ) * Real.log 2 / 2) < 1 / 50 := by
    by_contra hge
    have hle : (1 / 50 : ℝ) ≤ Real.sqrt ((1 / 1000 : ℝ) * Real.log 2 / 2) := not_lt.mp hge
    have hsq : (1 / 50 : ℝ) ^ 2 ≤ Real.sqrt ((1 / 1000 : ℝ) * Real.log 2 / 2) ^ 2 := by
      nlinarith
    rw [Real.sq_sqrt hdelta_pos.le] at hsq
    linarith
  have hrt_pos : 0 < Real.sqrt ((1 / 1000 : ℝ) * Real.log 2 / 2) :=
    Real.sqrt_pos.mpr hdelta_pos
  have hratio : (25 : ℝ) < (1 / 2 : ℝ) / Real.sqrt ((1 / 1000 : ℝ) * Real.log 2 / 2) := by
    rw [lt_div_iff₀ hrt_pos]
    linarith
  exact ⟨hrt_lt, by linarith, by linarith, by norm_num, hratio⟩

/-- **Museum `M-026` Markov-on-`TV^2` Repair Certificate
(`m026_markov_tv_sq_repair_restores_cutoff_soundness`)**:
Replacing expectation-Pinsker `√(Δ_I / 2)` with the Law V Markov-on-`TV^2` high-probability
certificate `√(Δ_I / (2 ζ))` at `ζ = 1 / 1000` strictly dominates the rare-branch `TV_1 = 1 / 2`
AND restores sound spectral-cutoff detection (`4 / 5 < 1 < A_obs * √(Δ_I / (2 ζ))`). -/
theorem m026_markov_tv_sq_repair_restores_cutoff_soundness :
    let deltaI : ℝ := (1 / 1000 : ℝ) * Real.log 2
    let zeta : ℝ := 1 / 1000
    let aObs : ℝ := 2
    let opNormJ : ℝ := 4 / 5
    let tv1 : ℝ := 1 / 2
    deltaI / (2 * zeta) = Real.log 2 / 2 ∧
    tv1 < Real.sqrt (deltaI / (2 * zeta)) ∧
    opNormJ < aObs * Real.sqrt (deltaI / (2 * zeta)) := by
  dsimp only
  have hsimp : (1 / 1000 : ℝ) * Real.log 2 / (2 * (1 / 1000 : ℝ)) = Real.log 2 / 2 := by ring
  have harg_pos : 0 < Real.log 2 / 2 := by linarith [log_two_pos]
  have hgt_sq : (1 / 2 : ℝ) ^ 2 < Real.log 2 / 2 := by linarith [log_two_gt_half]
  have hrt_gt : (1 / 2 : ℝ) < Real.sqrt (Real.log 2 / 2) := by
    by_contra hle
    have h1 : Real.sqrt (Real.log 2 / 2) ≤ 1 / 2 := not_lt.mp hle
    have hnn : 0 ≤ Real.sqrt (Real.log 2 / 2) := Real.sqrt_nonneg _
    have hsq : Real.sqrt (Real.log 2 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
    rw [Real.sq_sqrt harg_pos.le] at hsq
    linarith
  rw [hsimp]
  exact ⟨rfl, hrt_gt, by linarith⟩

end MuseumM026

end EMFFUnified.MuseumCounterexamples
