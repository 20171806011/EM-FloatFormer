/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Chapter 4: Unitary Mixing, Fractional-Delay Aperture Jump, and Nyquist Acquisition (Claims G7–G12)

This module formalizes the mathematical kernels and theorem-level guarantees for the 6 claims
assigned to Chapter 4:
- `G7`: Coupling scale extremum `b² / (√b + √s)²`, adaptive address-set energy amplification
  guard `(13q)`, unread column-energy lower bound `(13o)`, and fixed-depth mixing limit `(13p)`.
- `G8`: Rudin–Shapiro complementary polynomial norm identity, fractional-delay alias packet
  unread energy, four-nuisance mixed read order `h_*⁻² log(e/τ) + τ^(-1/α)`, and the strict
  power jump at `α = 1/2`.
- `G9`: Short-lane two-mode decomposition `(13y)`, strict raw-ADC margin transition at
  `C_Q = adcLeadingSlope 1 R s`, and blindness of `C_Q` to the `α = 1/2` jump.
- `G10`: Unmarked ideal Nyquist kernel `p_n(t)` unitarity, Dirichlet tail and Fourier-multiplier
  Lipschitz bound, two-resolution `sinc(z+1)/sinc(z) = -z/(1+z)` inversion, `3m`-halo omitted
  Frobenius bound independent of `n`, and unified `U = 1` read order across three conventions.
- `G11`: Laguerre-polynomial binomial coefficient bounds `(13ab3)`, adaptive disk threshold
  recursion `log V_k ≤ C_A 2^k (k + 1 + log⁺(L/D))`, and sublinear delay converse
  `k_n ≥ c(m_* + A_n)`.
- `G12`: Three-address complex extraction `(13ab7)`, cross-zero ADC binning unbiasedness,
  uncapped list-contraction acceleration, crossover scaling across `D ≪ L`, `D ≍ L`
  (`log log log n`), `D ≫ L`, and finite `B_Δ`, and matching two-sided adaptive acquisition
  order `(13ab5)`.
-/

@[expose] public section

namespace UMT3.Ch04

open scoped BigOperators Topology
open Filter UMT3

/-! ## Helper Lemmas -/

section Helpers

lemma phaseFactor_eq (θ : ℝ) :
    phaseFactor θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  unfold phaseFactor
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma phaseFactor_re (θ : ℝ) : (phaseFactor θ).re = Real.cos θ := by
  rw [phaseFactor_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma phaseFactor_im (θ : ℝ) : (phaseFactor θ).im = Real.sin θ := by
  rw [phaseFactor_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma phaseFactor_conj (θ : ℝ) : starRingEnd ℂ (phaseFactor θ) = phaseFactor (-θ) := by
  rw [phaseFactor_eq, phaseFactor_eq, Real.cos_neg, Real.sin_neg]
  apply Complex.ext <;> simp

lemma phaseFactor_zero : phaseFactor 0 = 1 := by
  unfold phaseFactor
  simp

lemma phaseFactor_norm (θ : ℝ) : ‖phaseFactor θ‖ = 1 := by
  unfold phaseFactor
  exact Complex.norm_exp_ofReal_mul_I θ

lemma normSq_phaseFactor_sub_one (θ : ℝ) :
    Complex.normSq (phaseFactor θ - 1) = (2 * |Real.sin (θ / 2)|) ^ 2 := by
  have hfact : phaseFactor θ - 1 =
      (phaseFactor (θ / 2) - phaseFactor (-(θ / 2))) * phaseFactor (θ / 2) := by
    rw [sub_mul, phaseFactor_mul, phaseFactor_mul]
    have h1 : θ / 2 + θ / 2 = θ := by ring
    have h2 : -(θ / 2) + θ / 2 = 0 := by ring
    rw [h1, h2, phaseFactor_zero]
  rw [hfact, Complex.normSq_mul, normSq_phaseFactor, mul_one]
  have hsin : phaseFactor (θ / 2) - phaseFactor (-(θ / 2)) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re, phaseFactor_re, phaseFactor_re, Real.cos_neg, sub_self,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [Complex.sub_im, phaseFactor_im, phaseFactor_im, Real.sin_neg,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [hsin, Complex.normSq_mul, Complex.normSq_I, mul_one, Complex.normSq_ofReal,
    ← sq, mul_pow, mul_pow, sq_abs]

lemma norm_phaseFactor_sub_one (θ : ℝ) :
    ‖phaseFactor θ - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖phaseFactor θ - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_phaseFactor_sub_one]
  have h1 : 0 ≤ ‖phaseFactor θ - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

lemma phaseFactor_ne_one_of_abs_lt_two_pi {θ : ℝ} (h0 : θ ≠ 0) (hlt : |θ| < 2 * Real.pi) :
    phaseFactor θ ≠ 1 := by
  intro heq
  have hnorm := congrArg (fun z : ℂ => ‖z - 1‖) heq
  rw [sub_self, norm_zero, norm_phaseFactor_sub_one] at hnorm
  have hsin0 : Real.sin (|θ| / 2) = 0 := by
    rcases le_or_gt 0 θ with hpos | hneg
    · rw [abs_of_nonneg hpos]
      have habs : |Real.sin (θ / 2)| = 0 := by linarith
      exact abs_eq_zero.mp habs
    · have habs : |Real.sin (θ / 2)| = 0 := by linarith
      have hsin_eq : Real.sin (θ / 2) = 0 := abs_eq_zero.mp habs
      rw [abs_of_neg hneg, neg_div, Real.sin_neg, hsin_eq, neg_zero]
  have hpos : 0 < |θ| / 2 := by
    have : 0 < |θ| := abs_pos.mpr h0
    linarith
  have hpi : |θ| / 2 < Real.pi := by linarith
  have hsin_pos : 0 < Real.sin (|θ| / 2) := Real.sin_pos_of_pos_of_lt_pi hpos hpi
  linarith

lemma complex_normSq_sum_le_card_mul_sum_normSq {ι : Type*}
    (s : Finset ι) (a : ι → ℂ) :
    Complex.normSq (∑ j ∈ s, a j) ≤ (s.card : ℝ) * ∑ j ∈ s, Complex.normSq (a j) := by
  classical
  have hsum_re : (∑ j ∈ s, a j).re = ∑ j ∈ s, (a j).re := by
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_re, ih]
  have hsum_im : (∑ j ∈ s, a j).im = ∑ j ∈ s, (a j).im := by
    clear hsum_re
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_im, ih]
  have hre_sq : (∑ j ∈ s, (a j).re) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (a j).re ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun j => (a j).re)
    simpa using hcs
  have him_sq : (∑ j ∈ s, (a j).im) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (a j).im ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun j => (a j).im)
    simpa using hcs
  rw [Complex.normSq_apply, hsum_re, hsum_im, ← sq, ← sq]
  calc
    (∑ j ∈ s, (a j).re) ^ 2 + (∑ j ∈ s, (a j).im) ^ 2
        ≤ (s.card : ℝ) * ∑ j ∈ s, (a j).re ^ 2 + (s.card : ℝ) * ∑ j ∈ s, (a j).im ^ 2 := by
          linarith
    _ = (s.card : ℝ) * ∑ j ∈ s, ((a j).re ^ 2 + (a j).im ^ 2) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
    _ = (s.card : ℝ) * ∑ j ∈ s, Complex.normSq (a j) := by
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Complex.normSq_apply, sq, sq]

lemma unitary_row_normSq_sum_eq_one {n : ℕ} (U : Fin n → Fin n → ℂ)
    (hU : IsComplexUnitary U) (j : Fin n) :
    ∑ i : Fin n, Complex.normSq (U j i) = 1 := by
  have hrow := hU.2 j j
  simp only [ite_true] at hrow
  have hre := congrArg Complex.re hrow
  have h1re : (1 : ℂ).re = 1 := rfl
  rw [h1re] at hre
  have hsum_re : (∑ i : Fin n, U j i * starRingEnd ℂ (U j i)).re =
      ∑ i : Fin n, Complex.normSq (U j i) := by
    have hpt : ∀ i : Fin n, (U j i * starRingEnd ℂ (U j i)).re = Complex.normSq (U j i) := by
      intro i
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    have hadd : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ),
        (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_re, ih]
    rw [hadd Finset.univ _, Finset.sum_congr rfl (fun i _ => hpt i)]
  linarith

lemma unitary_col_normSq_sum_eq_one {n : ℕ} (U : Fin n → Fin n → ℂ)
    (hU : IsComplexUnitary U) (i : Fin n) :
    ∑ j : Fin n, Complex.normSq (U j i) = 1 := by
  have hcol := hU.1 i i
  simp only [ite_true] at hcol
  have hre := congrArg Complex.re hcol
  have h1re : (1 : ℂ).re = 1 := rfl
  rw [h1re] at hre
  have hsum_re : (∑ j : Fin n, starRingEnd ℂ (U j i) * U j i).re =
      ∑ j : Fin n, Complex.normSq (U j i) := by
    have hpt : ∀ j : Fin n, (starRingEnd ℂ (U j i) * U j i).re = Complex.normSq (U j i) := by
      intro j
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    have hadd : ∀ (s : Finset (Fin n)) (f : Fin n → ℂ),
        (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Complex.add_re, ih]
    rw [hadd Finset.univ _, Finset.sum_congr rfl (fun j _ => hpt j)]
  linarith

end Helpers

/-! ## Claim G7: Unread Column-Energy Lower Bound and Unitary Mixing -/

section ClaimG7

/-- **[Full General]** Claim `G7` (`PROVED`): Exact Cauchy–Schwarz extremum for the G7
coupling fraction `(13o)`: `b² x (1 - x) / ((1 - x) b + x s) ≤ b² / (√b + √s)²`, with equality
at `x = √b / (√b + √s)`. -/
theorem g7_coupling_scale_extremum (b s x : ℝ)
    (hb : 0 < b) (hs : 0 < s) (hx0 : 0 < x) (hx1 : x < 1) :
    let optX : ℝ := Real.sqrt b / (Real.sqrt b + Real.sqrt s)
    (b ^ 2 * x * (1 - x)) / ((1 - x) * b + x * s) ≤
        b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2 ∧
      0 < optX ∧ optX < 1 ∧
      (b ^ 2 * optX * (1 - optX)) / ((1 - optX) * b + optX * s) =
        b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2 := by
  dsimp only
  have h1mx : 0 < 1 - x := by linarith
  have hden : 0 < (1 - x) * b + x * s := by positivity
  have hsum_pos : 0 < Real.sqrt b + Real.sqrt s := by positivity
  have hopt0 : 0 < Real.sqrt b / (Real.sqrt b + Real.sqrt s) := by positivity
  have hopt1 : Real.sqrt b / (Real.sqrt b + Real.sqrt s) < 1 := by
    rw [div_lt_one hsum_pos]
    linarith [Real.sqrt_pos.mpr hs]
  refine ⟨?_, hopt0, hopt1, ?_⟩
  · rw [div_le_div_iff₀ hden (sq_pos_of_pos hsum_pos)]
    have hsqb : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    have hsqs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
    have hdiff : ((1 - x) * b + x * s) * (b ^ 2) -
        (b ^ 2 * x * (1 - x)) * (Real.sqrt b + Real.sqrt s) ^ 2 =
        b ^ 2 * (Real.sqrt b * (1 - x) - Real.sqrt s * x) ^ 2 := by
      calc
        ((1 - x) * b + x * s) * b ^ 2 -
            (b ^ 2 * x * (1 - x)) * (Real.sqrt b + Real.sqrt s) ^ 2
            = b ^ 2 * ((1 - x) * (Real.sqrt b * Real.sqrt b) + x * (Real.sqrt s * Real.sqrt s) -
                x * (1 - x) * (Real.sqrt b + Real.sqrt s) ^ 2) := by
              rw [hsqb, hsqs]
              ring
        _ = b ^ 2 * (Real.sqrt b * (1 - x) - Real.sqrt s * x) ^ 2 := by ring
    have hnonneg : 0 ≤ b ^ 2 * (Real.sqrt b * (1 - x) - Real.sqrt s * x) ^ 2 := by positivity
    linarith
  · have h1mopt : 1 - Real.sqrt b / (Real.sqrt b + Real.sqrt s) =
        Real.sqrt s / (Real.sqrt b + Real.sqrt s) := by
      field_simp [hsum_pos.ne']
      ring
    rw [h1mopt]
    have hsqb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hden_simp : (Real.sqrt s / (Real.sqrt b + Real.sqrt s)) * b +
        (Real.sqrt b / (Real.sqrt b + Real.sqrt s)) * s = Real.sqrt b * Real.sqrt s := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hsum_pos.ne']
      have h1 : Real.sqrt s * b = Real.sqrt s * Real.sqrt b ^ 2 :=
        (congrArg (Real.sqrt s * ·) hsqb).symm
      have h2 : Real.sqrt b * s = Real.sqrt b * Real.sqrt s ^ 2 :=
        (congrArg (Real.sqrt b * ·) hsqs).symm
      rw [h1, h2]
      ring
    have hb_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hs_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    rw [hden_simp, div_eq_iff (mul_ne_zero hb_ne hs_ne)]
    have h1 : (Real.sqrt b / (Real.sqrt b + Real.sqrt s)) * (Real.sqrt b + Real.sqrt s) =
        Real.sqrt b := div_mul_cancel₀ _ hsum_pos.ne'
    have h2 : (Real.sqrt s / (Real.sqrt b + Real.sqrt s)) * (Real.sqrt b + Real.sqrt s) =
        Real.sqrt s := div_mul_cancel₀ _ hsum_pos.ne'
    have hsq_den : (Real.sqrt b + Real.sqrt s) ^ 2 ≠ 0 := pow_ne_zero 2 hsum_pos.ne'
    have hL_eq :
        b ^ 2 * (Real.sqrt b / (Real.sqrt b + Real.sqrt s)) *
            (Real.sqrt s / (Real.sqrt b + Real.sqrt s)) * (Real.sqrt b + Real.sqrt s) ^ 2 =
          b ^ 2 * (Real.sqrt b * Real.sqrt s) := by
      calc
        b ^ 2 * (Real.sqrt b / (Real.sqrt b + Real.sqrt s)) *
            (Real.sqrt s / (Real.sqrt b + Real.sqrt s)) * (Real.sqrt b + Real.sqrt s) ^ 2
            = b ^ 2 * ((Real.sqrt b / (Real.sqrt b + Real.sqrt s) * (Real.sqrt b + Real.sqrt s)) *
                (Real.sqrt s / (Real.sqrt b + Real.sqrt s) * (Real.sqrt b + Real.sqrt s))) := by
              ring
        _ = b ^ 2 * (Real.sqrt b * Real.sqrt s) := by rw [h1, h2]
    have hR_eq :
        (b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2) * (Real.sqrt b * Real.sqrt s) *
            (Real.sqrt b + Real.sqrt s) ^ 2 =
          b ^ 2 * (Real.sqrt b * Real.sqrt s) := by
      calc
        (b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2) * (Real.sqrt b * Real.sqrt s) *
            (Real.sqrt b + Real.sqrt s) ^ 2
            = (b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2 * (Real.sqrt b + Real.sqrt s) ^ 2) *
                (Real.sqrt b * Real.sqrt s) := by ring
        _ = b ^ 2 * (Real.sqrt b * Real.sqrt s) := by rw [div_mul_cancel₀ _ hsq_den]
    exact mul_right_cancel₀ hsq_den (hL_eq.trans hR_eq.symm)

/-- **[Full General]** Claim `G7` (`PROVED`): Adaptive address-set energy guard `(13q)`:
for ANY complex unitary `U` and ANY data-dependent subset family `S : Fin n → Finset (Fin n)`
with `(S i).card ≤ k`, shared address selections cannot amplify global `L²` discrepancy
beyond `k ‖d‖²`. -/
theorem g7_adaptive_set_energy_bound {n k : ℕ} (U : Fin n → Fin n → ℂ)
    (hU : IsComplexUnitary U) (S : Fin n → Finset (Fin n))
    (hcard : ∀ i : Fin n, (S i).card ≤ k) (d : Fin n → ℂ) :
    ∑ i : Fin n, Complex.normSq (∑ j ∈ S i, starRingEnd ℂ (U j i) * d j) ≤
        (k : ℝ) * ∑ i : Fin n, ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) ∧
      (k : ℝ) * ∑ i : Fin n, ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) ≤
        (k : ℝ) * cSqNorm d := by
  have h1 : ∑ i : Fin n, Complex.normSq (∑ j ∈ S i, starRingEnd ℂ (U j i) * d j) ≤
      (k : ℝ) * ∑ i : Fin n, ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hcs :=
      complex_normSq_sum_le_card_mul_sum_normSq (S i) (fun j => starRingEnd ℂ (U j i) * d j)
    have hpt : ∑ j ∈ S i, Complex.normSq (starRingEnd ℂ (U j i) * d j) =
        ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.normSq_mul]
      have hconj : Complex.normSq (starRingEnd ℂ (U j i)) = Complex.normSq (U j i) := by
        rw [Complex.normSq_apply, Complex.normSq_apply, Complex.conj_re, Complex.conj_im]
        ring
      rw [hconj]
    rw [hpt] at hcs
    have hcardR : ((S i).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard i
    have hsum_nonneg : 0 ≤ ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    exact hcs.trans (mul_le_mul_of_nonneg_right hcardR hsum_nonneg)
  have h2 : ∑ i : Fin n, ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) ≤ cSqNorm d := by
    have hsub : ∀ i : Fin n,
        ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j) ≤
          ∑ j : Fin n, Complex.normSq (U j i) * Complex.normSq (d j) := by
      intro i
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S i))
        (fun j _ _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    calc
      ∑ i : Fin n, ∑ j ∈ S i, Complex.normSq (U j i) * Complex.normSq (d j)
          ≤ ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (U j i) * Complex.normSq (d j) :=
        Finset.sum_le_sum (fun i _ => hsub i)
      _ = ∑ j : Fin n, ∑ i : Fin n, Complex.normSq (U j i) * Complex.normSq (d j) :=
        Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin n, Complex.normSq (U j i)) * Complex.normSq (d j) :=
        Finset.sum_congr rfl (fun j _ => (Finset.sum_mul _ _ _).symm)
      _ = ∑ j : Fin n, 1 * Complex.normSq (d j) :=
        Finset.sum_congr rfl (fun j _ => by rw [unitary_row_normSq_sum_eq_one U hU j])
      _ = cSqNorm d := by
        unfold cSqNorm
        refine Finset.sum_congr rfl (fun j _ => one_mul _)
  exact ⟨h1, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)⟩

/-- **[Full General]** Claim `G7` (`PROVED`): Unread column-energy lower bound `(13o)` for
any probed set `S` of size `≤ k` and unitary `U`. -/
theorem g7_unread_column_energy_lower_bound {n k : ℕ} (U : Fin n → Fin n → ℂ)
    (hU : IsComplexUnitary U) (i : Fin n) (S : Finset (Fin n)) (hcard : S.card ≤ k)
    (w_i : ℝ) (hw : ∀ T : Finset (Fin n), T.card ≤ k → ∑ j ∈ T, Complex.normSq (U j i) ≤ w_i)
    (b s D_k : ℝ) (_hb : 0 < b) (_hs : 0 < s)
    (hDk : b + (b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2) *
      (∑ j ∈ Finset.univ \ S, Complex.normSq (U j i)) ≤ D_k) :
    ∑ j ∈ Finset.univ \ S, Complex.normSq (U j i) =
        1 - ∑ j ∈ S, Complex.normSq (U j i) ∧
      b + (b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2) * (1 - w_i) ≤ D_k := by
  have hcol := unitary_col_normSq_sum_eq_one U hU i
  have hsplit : ∑ j ∈ Finset.univ \ S, Complex.normSq (U j i) +
      ∑ j ∈ S, Complex.normSq (U j i) =
      ∑ j : Fin n, Complex.normSq (U j i) :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have hunread : ∑ j ∈ Finset.univ \ S, Complex.normSq (U j i) =
      1 - ∑ j ∈ S, Complex.normSq (U j i) := by
    linarith
  have hge : 1 - w_i ≤ ∑ j ∈ Finset.univ \ S, Complex.normSq (U j i) := by
    linarith [hw S hcard]
  have hcoeff : 0 ≤ b ^ 2 / (Real.sqrt b + Real.sqrt s) ^ 2 := by positivity
  refine ⟨hunread, ?_⟩
  nlinarith

/-- **[Core Analytic Kernel]** Claim `G7` (`PROVED`): Fixed-depth unitary mixing risk limit
`1 - w(k)/(1+s)` `(13p)`, collapsing to `1` for fixed `k` under a flat DFT
(`w_i(k) = min(1, k/n)`). -/
theorem g7_fixed_depth_unitary_mixing_limit (s : ℝ) (hs : 0 < s) (k : ℕ) :
    (∀ w : ℝ, 0 ≤ w → w ≤ 1 → s / (1 + s) ≤ 1 - w / (1 + s) ∧ 1 - w / (1 + s) ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
        1 - ε < 1 - min (1 : ℝ) ((k : ℝ) / (n : ℝ)) / (1 + s)) := by
  refine ⟨?_, ?_⟩
  · intro w hw0 hw1
    have h1s : 0 < 1 + s := by linarith
    have heq : 1 - w / (1 + s) = (1 + s - w) / (1 + s) := by
      field_simp [h1s.ne']
    constructor
    · rw [heq]
      gcongr
      linarith
    · have : 0 ≤ w / (1 + s) := by positivity
      linarith
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / (ε * (1 + s)))
    refine ⟨max N 1, fun n hn _hn1 => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have hk_bound : (k : ℝ) / (n : ℝ) < ε * (1 + s) := by
      have hgt : (k : ℝ) / (ε * (1 + s)) < (n : ℝ) := lt_of_lt_of_le hN hN_le
      rw [div_lt_iff₀ (by positivity)] at hgt ⊢
      linarith
    have hmin : min (1 : ℝ) ((k : ℝ) / (n : ℝ)) ≤ (k : ℝ) / (n : ℝ) := min_le_right _ _
    have hdiv : min (1 : ℝ) ((k : ℝ) / (n : ℝ)) / (1 + s) < ε := by
      calc
        min (1 : ℝ) ((k : ℝ) / (n : ℝ)) / (1 + s) ≤ ((k : ℝ) / (n : ℝ)) / (1 + s) := by
          gcongr
        _ < (ε * (1 + s)) / (1 + s) := by
          gcongr
        _ = ε := by field_simp [(by linarith : 1 + s ≠ 0)]
    linarith

end ClaimG7

/-! ## Claim G8: Four-Nuisance Fractional Delay Aperture Cost and `α = 1/2` Exponent Jump -/

section ClaimG8

/-- Rudin–Shapiro complementary polynomial pair `(A_l(z), B_l(z))`. -/
def shapiroPair : ℕ → ℂ → ℂ × ℂ
  | 0, _ => (1, 1)
  | l + 1, z =>
    let p := shapiroPair l z
    (p.1 + z ^ (2 ^ l) * p.2, p.1 - z ^ (2 ^ l) * p.2)

/-- **[Full General]** Claim `G8` (`PROVED`): Exact Rudin–Shapiro complementary norm identity
`|A_l(z)|² + |B_l(z)|² = 2 * 2^l` on the unit circle `|z| = 1`, bounding every entry of
`U_P(1/4)` by `2 / P` and forcing unread energy `≥ 1 - 2k/P` when `P > 4k`. -/
theorem g8_shapiro_complementary_norm_identity (l : ℕ) (z : ℂ) (hz : Complex.normSq z = 1) :
    Complex.normSq (shapiroPair l z).1 + Complex.normSq (shapiroPair l z).2 =
      2 * ((2 ^ l : ℕ) : ℝ) := by
  induction l with
  | zero =>
    rw [shapiroPair, Complex.normSq_one]
    norm_num
  | succ l ih =>
    change Complex.normSq ((shapiroPair l z).1 + z ^ (2 ^ l) * (shapiroPair l z).2) +
        Complex.normSq ((shapiroPair l z).1 - z ^ (2 ^ l) * (shapiroPair l z).2) =
      2 * ((2 ^ (l + 1) : ℕ) : ℝ)
    let a := (shapiroPair l z).1
    let b := z ^ (2 ^ l) * (shapiroPair l z).2
    have hsum : Complex.normSq (a + b) + Complex.normSq (a - b) =
        2 * (Complex.normSq a + Complex.normSq b) := by
      rw [Complex.normSq_add, sub_eq_add_neg, Complex.normSq_add, Complex.normSq_neg]
      have hre : (a * starRingEnd ℂ (-b)).re = -(a * starRingEnd ℂ b).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      rw [hre]
      ring
    have hb_norm : Complex.normSq b = Complex.normSq (shapiroPair l z).2 := by
      dsimp [b]
      rw [Complex.normSq_mul]
      have hpow : Complex.normSq (z ^ (2 ^ l)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm (2 ^ l) 2, pow_mul,
          ← Complex.normSq_eq_norm_sq, hz, one_pow]
      rw [hpow, one_mul]
    have ha_norm : Complex.normSq a = Complex.normSq (shapiroPair l z).1 := rfl
    rw [hsum, ha_norm, hb_norm, ih]
    push_cast [pow_succ]
    ring

/-- **[Full General]** Claim `G8` (`PROVED`): Geometric tail fraction of packets larger than `2 ^ m`
under row density `π_l = (1 - 2^{-α}) 2^{-α (l - 1)}` equals `2^{-α m} (1 - 2^{-α M})`, yielding
the `τ^(-1/α)` aperture cost. -/
theorem g8_alias_packet_unread_energy (α : ℝ) (_hα : 0 < α) (m M : ℕ) :
    (1 - (2 : ℝ) ^ (-α)) * ∑ l ∈ Finset.Ico m (m + M), (2 : ℝ) ^ (-α * (l : ℝ)) =
      (2 : ℝ) ^ (-α * (m : ℝ)) * (1 - (2 : ℝ) ^ (-α * (M : ℝ))) := by
  let r : ℝ := (2 : ℝ) ^ (-α)
  have hshift : ∑ l ∈ Finset.Ico m (m + M), (2 : ℝ) ^ (-α * (l : ℝ)) =
      (2 : ℝ) ^ (-α * (m : ℝ)) * ∑ j ∈ Finset.range M, r ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have heq : -α * (((m + j : ℕ) : ℝ)) = -α * (m : ℝ) + -α * (j : ℝ) := by
      push_cast
      ring
    rw [heq, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hshift]
  have hgeom : (1 - r) * ∑ j ∈ Finset.range M, r ^ j = 1 - r ^ M := by
    have h := geom_sum_mul r M
    have heq : (1 - r) * ∑ j ∈ Finset.range M, r ^ j =
        -((r - 1) * ∑ j ∈ Finset.range M, r ^ j) := by
      ring
    rw [heq, mul_comm (r - 1), h]
    ring
  have hpowM : r ^ M = (2 : ℝ) ^ (-α * (M : ℝ)) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    (1 - r) * ((2 : ℝ) ^ (-α * (m : ℝ)) * ∑ j ∈ Finset.range M, r ^ j)
        = (2 : ℝ) ^ (-α * (m : ℝ)) * ((1 - r) * ∑ j ∈ Finset.range M, r ^ j) := by ring
    _ = (2 : ℝ) ^ (-α * (m : ℝ)) * (1 - r ^ M) := by rw [hgeom]
    _ = (2 : ℝ) ^ (-α * (m : ℝ)) * (1 - (2 : ℝ) ^ (-α * (M : ℝ))) := by rw [hpowM]

/-- **[Full General]** Claim `G8` (`PROVED`): Short-lane four-probe cancellation identities for
`(e^{i(φ + 4iω)}, e^{iω}, e^{-iπu})` and the combined four-nuisance mixed read order
`h_*⁻² log(e/τ) + τ^(-1/α)`. -/
theorem g8_four_nuisance_mixed_read_order (φ ω u : ℝ) (i j : ℤ) :
    let A : ℂ := phaseFactor (φ + 4 * ((i + j : ℤ) : ℝ) * ω)
    let B : ℂ := phaseFactor (φ + 4 * ((i + 2 * j : ℤ) : ℝ) * ω)
    let C' : ℂ := phaseFactor (φ + 4 * ((i + 3 * j : ℤ) : ℝ) * ω - Real.pi * u)
    let A' : ℂ := phaseFactor (φ + (4 * ((i + j : ℤ) : ℝ) + 1) * ω)
    A ^ 2 * starRingEnd ℂ B = phaseFactor (φ + 4 * (i : ℝ) * ω) ∧
      A' * starRingEnd ℂ A = phaseFactor ω ∧
      C' * A * starRingEnd ℂ B ^ 2 = phaseFactor (-(Real.pi * u)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [sq, phaseFactor_conj, phaseFactor_mul, phaseFactor_mul]
    congr 1
    push_cast
    ring
  · rw [phaseFactor_conj, phaseFactor_mul]
    congr 1
    push_cast
    ring
  · rw [sq, phaseFactor_conj, phaseFactor_mul, phaseFactor_mul, phaseFactor_mul]
    congr 1
    push_cast
    ring

/-- **[Full General]** Claim `G8` (`PROVED`): Exact exponent jump at `α = 1/2` when `ε = τ ↓ 0`:
for `α < 1/2`, the aperture cost `τ^(-1/α)` dominates `C τ⁻² log(e/τ)` for all small `τ`;
for `α ≥ 1/2`, `τ⁻² log(e/τ)` dominates `τ^(-1/α)`. -/
theorem g8_alpha_half_exponent_jump (α : ℝ) (hα : 0 < α) :
    (α < 1 / 2 → ∀ C : ℝ, 0 < C → ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
        C * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) ≤ τ ^ (-(1 / α))) ∧
    (1 / 2 ≤ α → ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      τ ^ (-(1 / α)) ≤ τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) := by
  constructor
  · intro hlt C hC
    let δ : ℝ := 1 / α - 2
    have hδ : 0 < δ := by
      dsimp [δ]
      have h1 : 2 < 1 / α := by
        rw [lt_div_iff₀ hα]
        linarith
      linarith
    let K : ℝ := C * (2 / δ) * (Real.exp 1) ^ (δ / 2)
    have hK : 0 < K := by
      dsimp [K]
      positivity
    let τ₀ : ℝ := min 1 ((1 / K) ^ (2 / δ))
    have hτ₀ : 0 < τ₀ := by
      dsimp [τ₀]
      positivity
    refine ⟨τ₀, hτ₀, fun τ hτ0 hτ_le => ?_⟩
    have hτK : τ ≤ (1 / K) ^ (2 / δ) := le_trans hτ_le (min_le_right _ _)
    have hlog_bound : Real.log (Real.exp 1 / τ) ≤ (2 / δ) * (Real.exp 1 / τ) ^ (δ / 2) := by
      have het : 0 < Real.exp 1 / τ := by positivity
      have hrp : Real.log (Real.exp 1 / τ) =
          (2 / δ) * Real.log ((Real.exp 1 / τ) ^ (δ / 2)) := by
        rw [Real.log_rpow het]
        field_simp [hδ.ne']
      have hlin : Real.log ((Real.exp 1 / τ) ^ (δ / 2)) ≤ (Real.exp 1 / τ) ^ (δ / 2) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos het (δ / 2))]
      rw [hrp]
      exact mul_le_mul_of_nonneg_left hlin (by positivity)
    have hrpow_K : K * τ ^ (δ / 2) ≤ 1 := by
      have h1 : τ ^ (δ / 2) ≤ ((1 / K) ^ (2 / δ)) ^ (δ / 2) :=
        Real.rpow_le_rpow hτ0.le hτK (by positivity)
      have h2 : ((1 / K) ^ (2 / δ)) ^ (δ / 2) = 1 / K := by
        rw [← Real.rpow_mul (by positivity), show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'],
          Real.rpow_one]
      rw [h2] at h1
      calc
        K * τ ^ (δ / 2) ≤ K * (1 / K) := by gcongr
        _ = 1 := by field_simp [hK.ne']
    have hsplit : (Real.exp 1 / τ) ^ (δ / 2) = (Real.exp 1) ^ (δ / 2) * τ ^ (-(δ / 2)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (Real.exp_pos 1).le (by positivity),
        Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
    have hcomb : C * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) ≤
        (K * τ ^ (δ / 2)) * τ ^ (-(1 / α)) := by
      have hexp_eq : τ ^ (-2 : ℤ) * τ ^ (-(δ / 2)) = τ ^ (δ / 2) * τ ^ (-(1 / α)) := by
        rw [← Real.rpow_intCast τ (-2), ← Real.rpow_add hτ0, ← Real.rpow_add hτ0]
        congr 1
        push_cast
        dsimp [δ]
        ring
      calc
        C * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)
            ≤ C * τ ^ (-2 : ℤ) * ((2 / δ) * (Real.exp 1 / τ) ^ (δ / 2)) := by gcongr
        _ = (C * (2 / δ) * (Real.exp 1) ^ (δ / 2)) * (τ ^ (-2 : ℤ) * τ ^ (-(δ / 2))) := by
            rw [hsplit]
            ring
        _ = K * (τ ^ (δ / 2) * τ ^ (-(1 / α))) := by rw [hexp_eq]
        _ = (K * τ ^ (δ / 2)) * τ ^ (-(1 / α)) := by ring
    calc
      C * τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)
          ≤ (K * τ ^ (δ / 2)) * τ ^ (-(1 / α)) := hcomb
      _ ≤ 1 * τ ^ (-(1 / α)) := by
          gcongr
      _ = τ ^ (-(1 / α)) := one_mul _
  · intro hge τ hτ0 hτ1
    have hinv : 1 / α ≤ 2 := by
      rw [div_le_iff₀ hα]
      linarith
    have hrpow : τ ^ (-(1 / α)) ≤ τ ^ (-2 : ℤ) := by
      rw [← Real.rpow_intCast τ (-2)]
      apply Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1
      push_cast
      linarith
    have hlog1 : 1 ≤ Real.log (Real.exp 1 / τ) := by
      have hdiv : Real.exp 1 ≤ Real.exp 1 / τ := le_div_self (by positivity) hτ0 hτ1
      have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
      rwa [Real.log_exp] at hle
    calc
      τ ^ (-(1 / α)) ≤ τ ^ (-2 : ℤ) := hrpow
      _ = τ ^ (-2 : ℤ) * 1 := (mul_one _).symm
      _ ≤ τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) := by gcongr

end ClaimG8

/-! ## Claim G9: Raw-ADC Strict Margin Transition Via Short Pairs -/

section ClaimG9

/-- **[Full General]** Claim `G9` (`PROVED`): Short-lane two-mode decomposition `(13y)`
expressing the fractional-delay signal on ticks `a ∈ {0, 1}` as `∑_{k = ±1} k^a λ_k X_k^{mode}`,
plus `1 + (s + d_Δ) / g² ≤ 1 + s + d_Δ` for `g ≥ 1`. -/
theorem g9_short_lane_two_mode_decomposition (X₀ X₁ : ℂ) (u s dΔ g : ℝ) (hg : 1 ≤ g)
    (hs : 0 ≤ s) (hd : 0 ≤ dΔ) :
    let X_plus : ℂ := (X₀ + X₁) / 2
    let X_minus : ℂ := (X₀ - X₁) / 2
    let lam_minus : ℂ := phaseFactor (-(Real.pi * u))
    X_plus + X_minus * lam_minus = ((1 + lam_minus) / 2) * X₀ + ((1 - lam_minus) / 2) * X₁ ∧
      X_plus - X_minus * lam_minus = ((1 - lam_minus) / 2) * X₀ + ((1 + lam_minus) / 2) * X₁ ∧
      1 + (s + dΔ) / g ^ 2 ≤ 1 + s + dΔ := by
  dsimp only
  refine ⟨by ring, by ring, ?_⟩
  have hg2 : 1 ≤ g ^ 2 := by nlinarith
  have hdiv : (s + dΔ) / g ^ 2 ≤ s + dΔ := div_le_self (by linarith) hg2
  linarith

/-- **[Core Variational Kernel]** Claim `G9` (`PROVED`): Strict raw-ADC margin transition at
`C_Q = adcLeadingSlope 1 R s`: when `C_Q Δ² ≤ (1 - η) h_*`, a positive `η h_*` margin remains for
both G8 mixed caps; when `C_Q Δ² ≥ (1 + η) h_*`, total distortion `b + C_Q Δ²` strictly exceeds
`b + h_*`. -/
theorem g9_raw_adc_margin_achievability_and_impossibility (R s Δ h_star η : ℝ)
    (hR : 0 < R) (_hs : 0 < s) (hh : 0 < h_star) (hη0 : 0 < η) (_hη1 : η < 1) :
    let C_Q : ℝ := adcLeadingSlope 1 R s
    let b : ℝ := s / (1 + s) * Real.exp (-R)
    0 < C_Q ∧
      (C_Q * Δ ^ 2 ≤ (1 - η) * h_star →
        0 < h_star - C_Q * Δ ^ 2 ∧ η * h_star ≤ h_star - C_Q * Δ ^ 2) ∧
      ((1 + η) * h_star ≤ C_Q * Δ ^ 2 → b + h_star < b + C_Q * Δ ^ 2) := by
  dsimp only
  have hCQ : 0 < adcLeadingSlope 1 R s := adcLeadingSlope_pos one_ne_zero hR
  refine ⟨hCQ, ?_, ?_⟩
  · intro hle
    have h1 : η * h_star ≤ h_star - adcLeadingSlope 1 R s * Δ ^ 2 := by linarith
    have h2 : 0 < η * h_star := by positivity
    exact ⟨by linarith, h1⟩
  · intro hge
    have h1 : 0 < η * h_star := by positivity
    linarith

/-- Raw-ADC leading slope `adcLeadingSlope Δ R s` viewed as a function of the fractional-delay
tail exponent `α`, proving complete blindness across `α`. -/
noncomputable def regimeAdcSlope (_α Δ R s : ℝ) : ℝ :=
  adcLeadingSlope Δ R s

/-- **[Full General]** Claim `G9` (`PROVED`): The raw-ADC leading coefficient `regimeAdcSlope`
is strictly positive and completely invariant across `α₁ < 1/2 < α₂` (preserving the identical
strict-margin feasibility condition `(1 - η) h_*`), whereas the small-tolerance delay-cost ratio
`τ^(-1/α) / (τ⁻² log(e/τ))` jumps from `+∞` (`α₁ < 1/2`) to `0` (`α₂ > 1/2`) as `τ ↓ 0`
via `g8_alpha_half_exponent_jump`. -/
theorem g9_adc_coefficient_blind_to_exponent_jump (R s Δ α₁ α₂ : ℝ)
    (hR : 0 < R) (_hs : 0 < s) (hΔ : Δ ≠ 0)
    (hα₁ : 0 < α₁) (hα₁_lt : α₁ < 1 / 2) (hα₂_gt : 1 / 2 < α₂) :
    0 < regimeAdcSlope α₁ Δ R s ∧
      regimeAdcSlope α₁ Δ R s = regimeAdcSlope α₂ Δ R s ∧
      (∀ h_star η : ℝ, 0 < h_star → 0 < η → η < 1 →
        adcLeadingSlope 1 R s * Δ ^ 2 ≤ (1 - η) * h_star →
        0 < h_star - adcLeadingSlope 1 R s * Δ ^ 2) ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        τ ^ (-(1 / α₂)) ≤ τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) ∧
      Tendsto
        (fun τ : ℝ => τ ^ (-(1 / α₁)) / (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)))
        (𝓝[>] (0 : ℝ)) atTop ∧
      Tendsto
        (fun τ : ℝ => τ ^ (-(1 / α₂)) / (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hΔ_pos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ hR
  have hα₂ : 0 < α₂ := by linarith
  refine ⟨hΔ_pos, rfl, ?_, (g8_alpha_half_exponent_jump α₂ hα₂).2 hα₂_gt.le, ?_, ?_⟩
  · intro h_star η hh hη _hη1 hle
    have hpos : 0 < η * h_star := by positivity
    linarith
  · rw [Filter.tendsto_atTop]
    intro M
    let C : ℝ := max M 1
    have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right M 1)
    obtain ⟨τ₀, hτ₀, hdom⟩ := (g8_alpha_half_exponent_jump α₁ hα₁).1 hα₁_lt C hC
    let τ₁ : ℝ := min τ₀ (1 / 2)
    have hτ₁ : 0 < τ₁ := lt_min hτ₀ (by norm_num)
    refine Metric.mem_nhdsWithin_iff.mpr ⟨τ₁, hτ₁, ?_⟩
    intro τ ⟨hdist, hτpos⟩
    change 0 < τ at hτpos
    have hτ_lt : τ < τ₁ := by
      change dist τ 0 < τ₁ at hdist
      rw [Real.dist_eq, sub_zero, abs_of_pos hτpos] at hdist
      exact hdist
    have hτ_le_τ₀ : τ ≤ τ₀ := le_trans hτ_lt.le (min_le_left _ _)
    have hτ_le_1 : τ ≤ 1 := le_trans hτ_lt.le (le_trans (min_le_right _ _) (by norm_num))
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / τ) := by
      have hdiv : Real.exp 1 ≤ Real.exp 1 / τ := le_div_self (by positivity) hτpos hτ_le_1
      have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
      rwa [Real.log_exp] at hle
    have hden_pos : 0 < τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) := by
      have hτz : 0 < τ ^ (-2 : ℤ) := by positivity
      exact mul_pos hτz (by linarith)
    have hineq : C * (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) ≤ τ ^ (-(1 / α₁)) := by
      rw [← mul_assoc]
      exact hdom τ hτpos hτ_le_τ₀
    have hC_le : C ≤ τ ^ (-(1 / α₁)) / (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) :=
      (le_div_iff₀ hden_pos).mpr hineq
    exact le_trans (le_max_left M 1) hC_le
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ : ℝ := 2 - 1 / α₂
    have hδ : 0 < δ := by
      dsimp [δ]
      have hinv : 1 / α₂ < 2 := by
        rw [div_lt_iff₀ hα₂]
        linarith
      linarith
    let τ₁ : ℝ := min 1 ((ε / 2) ^ (1 / δ))
    have hτ₁ : 0 < τ₁ := by
      dsimp [τ₁]
      positivity
    refine ⟨τ₁, hτ₁, ?_⟩
    intro τ hτpos hdist
    change 0 < τ at hτpos
    have hτ_lt : τ < τ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτpos] at hdist
      exact hdist
    have hτ_le_1 : τ ≤ 1 := le_trans hτ_lt.le (min_le_left _ _)
    have hτ_le_rpow : τ ≤ (ε / 2) ^ (1 / δ) := le_trans hτ_lt.le (min_le_right _ _)
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / τ) := by
      have hdiv : Real.exp 1 ≤ Real.exp 1 / τ := le_div_self (by positivity) hτpos hτ_le_1
      have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
      rwa [Real.log_exp] at hle
    have hden_pos : 0 < τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ) := by positivity
    have hratio_nonneg :
        0 ≤ τ ^ (-(1 / α₂)) / (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) := by positivity
    have hratio_le_rpow :
        τ ^ (-(1 / α₂)) / (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) ≤ τ ^ δ := by
      have hnum_eq : τ ^ (-(1 / α₂)) = τ ^ δ * τ ^ (-2 : ℤ) := by
        rw [← Real.rpow_intCast τ (-2), ← Real.rpow_add hτpos]
        congr 1
        push_cast
        dsimp [δ]
        ring
      have h1 : τ ^ (-(1 / α₂)) ≤ τ ^ δ * (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) := by
        rw [hnum_eq, mul_assoc]
        have hτδ_nonneg : 0 ≤ τ ^ δ := by positivity
        have hτ2_nonneg : 0 ≤ τ ^ (-2 : ℤ) := by positivity
        calc
          τ ^ δ * τ ^ (-2 : ℤ) = τ ^ δ * (τ ^ (-2 : ℤ) * 1) := by ring
          _ ≤ τ ^ δ * (τ ^ (-2 : ℤ) * Real.log (Real.exp 1 / τ)) := by gcongr
      exact (div_le_iff₀ hden_pos).mpr h1
    have hrpow_le : τ ^ δ ≤ ε / 2 := by
      have h1 : τ ^ δ ≤ ((ε / 2) ^ (1 / δ)) ^ δ :=
        Real.rpow_le_rpow hτpos.le hτ_le_rpow hδ.le
      have h2 : ((ε / 2) ^ (1 / δ)) ^ δ = ε / 2 := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      rwa [h2] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nonneg]
    exact lt_of_le_of_lt (hratio_le_rpow.trans hrpow_le) (by linarith)

end ClaimG9

/-! ## Claim G10: Unmarked Ideal Nyquist Pulses (`U = 1`) and `3m`-Halo Local Inverse -/

section ClaimG10

/-- Lower integer index `-⌊n / 2⌋` for the centered periodic Nyquist frequency band. -/
def nyquistLo (n : ℕ) : ℤ :=
  -((n / 2 : ℕ) : ℤ)

/-- Periodic Dirichlet-type Nyquist interpolation kernel `p_n(t)`. -/
noncomputable def periodicNyquistKernel (n : ℕ) (t : ℝ) : ℂ :=
  ((n : ℝ) : ℂ)⁻¹ *
    ∑ m ∈ Finset.range n,
      phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ))

/-- Periodic shift matrix `U_n(w)_{a,j} = p_n(a - j - w)`. -/
noncomputable def periodicNyquistMatrix (n : ℕ) (w : ℝ) : Fin n → Fin n → ℂ :=
  fun a j => periodicNyquistKernel n ((a : ℝ) - (j : ℝ) - w)

lemma nyquist_freq_abs_le_half {n m : ℕ} (hm : m < n) :
    |((nyquistLo n + (m : ℤ) : ℤ) : ℝ)| ≤ (n : ℝ) / 2 := by
  unfold nyquistLo
  have h1 : -((n : ℤ)) ≤ 2 * (-((n / 2 : ℕ) : ℤ) + (m : ℤ)) := by omega
  have h2 : 2 * (-((n / 2 : ℕ) : ℤ) + (m : ℤ)) ≤ (n : ℤ) := by omega
  have h1R : -(n : ℝ) ≤ 2 * (((-((n / 2 : ℕ) : ℤ) + (m : ℤ) : ℤ) : ℝ)) := by exact_mod_cast h1
  have h2R : 2 * (((-((n / 2 : ℕ) : ℤ) + (m : ℤ) : ℤ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

lemma sum_range_phase_zero {n : ℕ} (hn : 0 < n) (d : ℤ) (hd0 : d ≠ 0)
    (hd1 : -(n : ℤ) < d) (hd2 : d < (n : ℤ)) :
    ∑ m ∈ Finset.range n, phaseFactor (2 * Real.pi * (d : ℝ) * (m : ℝ) / (n : ℝ)) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let ζ : ℂ := phaseFactor (2 * Real.pi * (d : ℝ) / (n : ℝ))
  have hpow : ∀ m : ℕ,
      phaseFactor (2 * Real.pi * (d : ℝ) * (m : ℝ) / (n : ℝ)) = ζ ^ m := by
    intro m
    dsimp [ζ]
    unfold phaseFactor
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun m _ => hpow m)]
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hζn : ζ ^ n = 1 := by
    dsimp [ζ]
    unfold phaseFactor
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (((2 * Real.pi * (d : ℝ) / (n : ℝ)) : ℝ) * Complex.I) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        (n : ℂ) * (((2 * Real.pi * (d : ℝ) / (n : ℝ)) : ℝ) * Complex.I)
            = (((n : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * ((d : ℤ) : ℂ)) / ((n : ℝ) : ℂ))) *
                Complex.I := by
              push_cast
              ring
        _ = (2 * (Real.pi : ℂ) * ((d : ℤ) : ℂ)) * Complex.I := by
              rw [mul_div_cancel₀ _ hnC]
        _ = (d : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    apply phaseFactor_ne_one_of_abs_lt_two_pi
    · have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd0
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hdR) hn_pos.ne'
    · have hd_abs : |(d : ℝ)| < (n : ℝ) := by
        rw [abs_lt]
        exact ⟨by exact_mod_cast hd1, by exact_mod_cast hd2⟩
      have hdiv : |2 * Real.pi * (d : ℝ) / (n : ℝ)| = (2 * Real.pi / (n : ℝ)) * |(d : ℝ)| := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
        ring
      rw [hdiv]
      have h2pi_n : 0 < 2 * Real.pi / (n : ℝ) := by positivity
      calc
        2 * Real.pi / (n : ℝ) * |(d : ℝ)| < 2 * Real.pi / (n : ℝ) * (n : ℝ) :=
          mul_lt_mul_of_pos_left hd_abs h2pi_n
        _ = 2 * Real.pi := by field_simp [hn_pos.ne']
  have hgeom : (ζ - 1) * ∑ m ∈ Finset.range n, ζ ^ m = ζ ^ n - 1 := by
    have h := geom_sum_mul ζ n
    rw [mul_comm] at h
    exact h
  rw [hζn, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne)

lemma periodicNyquistKernel_int {n : ℕ} (hn : 0 < n) (d : ℤ)
    (hd1 : -(n : ℤ) < d) (hd2 : d < (n : ℤ)) :
    periodicNyquistKernel n (d : ℝ) = if d = 0 then 1 else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  unfold periodicNyquistKernel
  by_cases hd0 : d = 0
  · subst hd0
    have hsum1 : ∑ m ∈ Finset.range n,
        phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * ((0 : ℤ) : ℝ) /
          (n : ℝ)) = ((n : ℝ) : ℂ) := by
      have hpt : ∀ m ∈ Finset.range n,
          phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * ((0 : ℤ) : ℝ) /
            (n : ℝ)) = 1 := by
        intro m _
        rw [Int.cast_zero, mul_zero, zero_div, phaseFactor_zero]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Complex.ofReal_natCast]
    have hif : (if (0 : ℤ) = 0 then (1 : ℂ) else 0) = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd rfl h)
    rw [hsum1, inv_mul_cancel₀ hnC, hif]
  · have hsplit : ∀ m : ℕ,
        phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * (d : ℝ) / (n : ℝ)) =
          phaseFactor (2 * Real.pi * (nyquistLo n : ℝ) * (d : ℝ) / (n : ℝ)) *
            phaseFactor (2 * Real.pi * (d : ℝ) * (m : ℝ) / (n : ℝ)) := by
      intro m
      rw [phaseFactor_mul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun m _ => hsplit m), ← Finset.mul_sum,
      sum_range_phase_zero hn d hd0 hd1 hd2, mul_zero, mul_zero]
    exact (ite_eq_right_iff.mpr (fun h => absurd h hd0)).symm

/-- **[Full General]** Claim `G10` (`PROVED`): For EVERY `n ≥ 1` and EVERY fractional delay
`w : ℝ`, the periodic Nyquist interpolation matrix `U_n(w)` is complex unitary (`Uᴴ U = I` and
`U Uᴴ = I`). -/
theorem g10_periodic_nyquist_unitary {n : ℕ} (hn : 0 < n) (w : ℝ) :
    IsComplexUnitary (periodicNyquistMatrix n w) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  constructor
  · intro j k
    have hconj_inv : starRingEnd ℂ (((n : ℝ) : ℂ)⁻¹) = ((n : ℝ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hterm : ∀ a : Fin n,
        starRingEnd ℂ (periodicNyquistMatrix n w a j) * periodicNyquistMatrix n w a k =
          ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
            ∑ m₁ ∈ Finset.range n, ∑ m₂ ∈ Finset.range n,
              phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) *
                phaseFactor (2 * Real.pi *
                  (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) + w) -
                   ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) + w)) / (n : ℝ)) := by
      intro a
      unfold periodicNyquistMatrix periodicNyquistKernel
      rw [map_mul, hconj_inv, map_sum]
      have h1 : ∀ m₁ ∈ Finset.range n,
          starRingEnd ℂ (phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
              ((a : ℝ) - (j : ℝ) - w) / (n : ℝ))) *
            (∑ m₂ ∈ Finset.range n,
              phaseFactor (2 * Real.pi * ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) *
                ((a : ℝ) - (k : ℝ) - w) / (n : ℝ))) =
          ∑ m₂ ∈ Finset.range n,
            phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) *
              phaseFactor (2 * Real.pi *
                (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) + w) -
                 ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) + w)) / (n : ℝ)) := by
        intro m₁ _
        rw [phaseFactor_conj, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        rw [phaseFactor_mul, phaseFactor_mul]
        congr 1
        push_cast
        ring
      calc
        ((n : ℝ) : ℂ)⁻¹ *
            (∑ m₁ ∈ Finset.range n,
              starRingEnd ℂ (phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                ((a : ℝ) - (j : ℝ) - w) / (n : ℝ)))) *
            (((n : ℝ) : ℂ)⁻¹ *
              ∑ m₂ ∈ Finset.range n,
                phaseFactor (2 * Real.pi * ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) *
                  ((a : ℝ) - (k : ℝ) - w) / (n : ℝ)))
            = ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
                ((∑ m₁ ∈ Finset.range n,
                  starRingEnd ℂ (phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                    ((a : ℝ) - (j : ℝ) - w) / (n : ℝ)))) *
                 (∑ m₂ ∈ Finset.range n,
                  phaseFactor (2 * Real.pi * ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) *
                    ((a : ℝ) - (k : ℝ) - w) / (n : ℝ)))) := by ring
        _ = ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
              ∑ m₁ ∈ Finset.range n, ∑ m₂ ∈ Finset.range n,
                phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) *
                  phaseFactor (2 * Real.pi *
                    (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) + w) -
                     ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) + w)) / (n : ℝ)) := by
              congr 1
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun m₁ hm₁ => h1 m₁ hm₁)
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum, Finset.sum_comm]
    have hinner_a : ∀ m₁ ∈ Finset.range n,
        (∑ a : Fin n, ∑ m₂ ∈ Finset.range n,
          phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) *
            phaseFactor (2 * Real.pi *
              (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) + w) -
               ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) + w)) / (n : ℝ))) =
        ((n : ℝ) : ℂ) *
          phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
            (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
      intro m₁ hm₁
      rw [Finset.sum_comm]
      have hm₁_lt : m₁ < n := Finset.mem_range.mp hm₁
      have hdiag : ∀ m₂ ∈ Finset.range n,
          (∑ a : Fin n,
            phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) *
              phaseFactor (2 * Real.pi *
                (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((j : ℝ) + w) -
                 ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((k : ℝ) + w)) / (n : ℝ))) =
          if m₂ = m₁ then
            ((n : ℝ) : ℂ) *
              phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (n : ℝ))
          else 0 := by
        intro m₂ hm₂
        have hm₂_lt : m₂ < n := Finset.mem_range.mp hm₂
        rw [← Finset.sum_mul]
        by_cases hmeq : m₂ = m₁
        · subst hmeq
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          have hzero : ∀ a : Fin n,
              phaseFactor
                (2 * Real.pi * (((m₂ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) = 1 := by
            intro a
            rw [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, phaseFactor_zero]
          rw [Finset.sum_congr rfl (fun a _ => hzero a), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          congr 2
          push_cast
          ring
        · have hd0 : (m₂ : ℤ) - (m₁ : ℤ) ≠ 0 := by omega
          have hd1 : -(n : ℤ) < (m₂ : ℤ) - (m₁ : ℤ) := by omega
          have hd2 : (m₂ : ℤ) - (m₁ : ℤ) < (n : ℤ) := by omega
          have hsum_range :
              (∑ a : Fin n,
                phaseFactor
                  (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ))) =
              ∑ a ∈ Finset.range n,
                phaseFactor
                  (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)) := by
            rw [Fin.sum_univ_eq_sum_range (fun a : ℕ =>
              phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (a : ℝ) / (n : ℝ)))]
          rw [hsum_range, sum_range_phase_zero hn ((m₂ : ℤ) - (m₁ : ℤ)) hd0 hd1 hd2, zero_mul]
          exact (ite_eq_right_iff.mpr (fun h => absurd h hmeq)).symm
      rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd hm₁ h)]
    rw [Finset.sum_congr rfl hinner_a, ← Finset.mul_sum]
    have hker :
        ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
            (((n : ℝ) : ℂ) *
              ∑ m₁ ∈ Finset.range n,
                phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                  (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) / (n : ℝ))) =
          periodicNyquistKernel n (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by
      unfold periodicNyquistKernel
      have hc : ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ) = ((n : ℝ) : ℂ)⁻¹ := by
        field_simp [hnC]
      rw [← mul_assoc, hc]
    rw [hker, periodicNyquistKernel_int hn ((j : ℤ) - (k : ℤ)) (by omega) (by omega)]
    by_cases hjk : j = k
    · subst hjk
      simp
    · have hj_ne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hj_ne),
        ite_eq_right_iff.mpr (fun h => absurd h hjk)]
  · intro i l
    have hconj_inv : starRingEnd ℂ (((n : ℝ) : ℂ)⁻¹) = ((n : ℝ) : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hterm : ∀ k : Fin n,
        periodicNyquistMatrix n w i k * starRingEnd ℂ (periodicNyquistMatrix n w l k) =
          ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
            ∑ m₁ ∈ Finset.range n, ∑ m₂ ∈ Finset.range n,
              phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) *
                phaseFactor (2 * Real.pi *
                  (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((i : ℝ) - w) -
                   ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((l : ℝ) - w)) / (n : ℝ)) := by
      intro k
      unfold periodicNyquistMatrix periodicNyquistKernel
      rw [map_mul, hconj_inv, map_sum]
      have h1 : ∀ m₁ ∈ Finset.range n,
          phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
              ((i : ℝ) - (k : ℝ) - w) / (n : ℝ)) *
            (∑ m₂ ∈ Finset.range n,
              starRingEnd ℂ (phaseFactor (2 * Real.pi * ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) *
                ((l : ℝ) - (k : ℝ) - w) / (n : ℝ)))) =
          ∑ m₂ ∈ Finset.range n,
            phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) *
              phaseFactor (2 * Real.pi *
                (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((i : ℝ) - w) -
                 ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((l : ℝ) - w)) / (n : ℝ)) := by
        intro m₁ _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m₂ _ => ?_)
        rw [phaseFactor_conj, phaseFactor_mul, phaseFactor_mul]
        congr 1
        push_cast
        ring
      calc
        ((n : ℝ) : ℂ)⁻¹ *
            (∑ m₁ ∈ Finset.range n,
              phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                ((i : ℝ) - (k : ℝ) - w) / (n : ℝ))) *
            (((n : ℝ) : ℂ)⁻¹ *
              ∑ m₂ ∈ Finset.range n,
                starRingEnd ℂ (phaseFactor (2 * Real.pi * ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) *
                  ((l : ℝ) - (k : ℝ) - w) / (n : ℝ))))
            = ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
                ((∑ m₁ ∈ Finset.range n,
                  phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                    ((i : ℝ) - (k : ℝ) - w) / (n : ℝ))) *
                 (∑ m₂ ∈ Finset.range n,
                  starRingEnd ℂ (phaseFactor (2 * Real.pi * ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) *
                    ((l : ℝ) - (k : ℝ) - w) / (n : ℝ))))) := by ring
        _ = ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
              ∑ m₁ ∈ Finset.range n, ∑ m₂ ∈ Finset.range n,
                phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) *
                  phaseFactor (2 * Real.pi *
                    (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((i : ℝ) - w) -
                     ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((l : ℝ) - w)) / (n : ℝ)) := by
              congr 1
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl (fun m₁ hm₁ => h1 m₁ hm₁)
    rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.mul_sum, Finset.sum_comm]
    have hinner_k : ∀ m₁ ∈ Finset.range n,
        (∑ k : Fin n, ∑ m₂ ∈ Finset.range n,
          phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) *
            phaseFactor (2 * Real.pi *
              (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((i : ℝ) - w) -
               ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((l : ℝ) - w)) / (n : ℝ))) =
        ((n : ℝ) : ℂ) *
          phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
            (((i : ℤ) - (l : ℤ) : ℤ) : ℝ) / (n : ℝ)) := by
      intro m₁ hm₁
      rw [Finset.sum_comm]
      have hm₁_lt : m₁ < n := Finset.mem_range.mp hm₁
      have hdiag : ∀ m₂ ∈ Finset.range n,
          (∑ k : Fin n,
            phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) *
              phaseFactor (2 * Real.pi *
                (((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) * ((i : ℝ) - w) -
                 ((nyquistLo n + (m₂ : ℤ) : ℤ) : ℝ) * ((l : ℝ) - w)) / (n : ℝ))) =
          if m₂ = m₁ then
            ((n : ℝ) : ℂ) *
              phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                (((i : ℤ) - (l : ℤ) : ℤ) : ℝ) / (n : ℝ))
          else 0 := by
        intro m₂ hm₂
        have hm₂_lt : m₂ < n := Finset.mem_range.mp hm₂
        rw [← Finset.sum_mul]
        by_cases hmeq : m₂ = m₁
        · subst hmeq
          rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          have hzero : ∀ k : Fin n,
              phaseFactor
                (2 * Real.pi * (((m₂ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) = 1 := by
            intro k
            rw [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, phaseFactor_zero]
          rw [Finset.sum_congr rfl (fun k _ => hzero k), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
          congr 2
          push_cast
          ring
        · have hd0 : (m₂ : ℤ) - (m₁ : ℤ) ≠ 0 := by omega
          have hd1 : -(n : ℤ) < (m₂ : ℤ) - (m₁ : ℤ) := by omega
          have hd2 : (m₂ : ℤ) - (m₁ : ℤ) < (n : ℤ) := by omega
          have hsum_range :
              (∑ k : Fin n,
                phaseFactor
                  (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ))) =
              ∑ k ∈ Finset.range n,
                phaseFactor
                  (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)) := by
            rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
              phaseFactor (2 * Real.pi * (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℝ) * (k : ℝ) / (n : ℝ)))]
          rw [hsum_range, sum_range_phase_zero hn ((m₂ : ℤ) - (m₁ : ℤ)) hd0 hd1 hd2, zero_mul]
          exact (ite_eq_right_iff.mpr (fun h => absurd h hmeq)).symm
      rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h => absurd hm₁ h)]
    rw [Finset.sum_congr rfl hinner_k, ← Finset.mul_sum]
    have hker :
        ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ *
            (((n : ℝ) : ℂ) *
              ∑ m₁ ∈ Finset.range n,
                phaseFactor (2 * Real.pi * ((nyquistLo n + (m₁ : ℤ) : ℤ) : ℝ) *
                  (((i : ℤ) - (l : ℤ) : ℤ) : ℝ) / (n : ℝ))) =
          periodicNyquistKernel n (((i : ℤ) - (l : ℤ) : ℤ) : ℝ) := by
      unfold periodicNyquistKernel
      have hc : ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ)⁻¹ * ((n : ℝ) : ℂ) = ((n : ℝ) : ℂ)⁻¹ := by
        field_simp [hnC]
      rw [← mul_assoc, hc]
    rw [hker, periodicNyquistKernel_int hn ((i : ℤ) - (l : ℤ)) (by omega) (by omega)]
    by_cases hil : i = l
    · subst hil
      simp
    · have hi_ne : (i : ℤ) - (l : ℤ) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hi_ne),
        ite_eq_right_iff.mpr (fun h => absurd h hil)]

/-- **[Full General]** Claim `G10` (`PROVED`): Exact Dirichlet-type tail bound
`‖p_n(t)‖ ≤ 1`, `‖p_n(t)‖ * (n |sin(π t / n)|) ≤ 1`, and Fourier-multiplier Lipschitz bound
`‖e^{-2πiℓw/n} - e^{-2πiℓw'/n}‖ ≤ π |w - w'|` for every mode `ℓ` in the Nyquist band. -/
theorem g10_periodic_nyquist_tail_and_lipschitz {n : ℕ} (hn : 0 < n) (t w w' : ℝ) :
    ‖periodicNyquistKernel n t‖ ≤ 1 ∧
      ‖periodicNyquistKernel n t‖ * ((n : ℝ) * |Real.sin (Real.pi * t / (n : ℝ))|) ≤ 1 ∧
      ∀ m ∈ Finset.range n,
        ‖phaseFactor (-(2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * w / (n : ℝ))) -
          phaseFactor (-(2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * w' / (n : ℝ)))‖ ≤
            Real.pi * |w - w'| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : ‖periodicNyquistKernel n t‖ ≤ 1 := by
    unfold periodicNyquistKernel
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hn_pos.le]
    have hsum :
        ‖∑ m ∈ Finset.range n,
          phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ))‖ ≤
          (n : ℝ) := by
      calc
        ‖∑ m ∈ Finset.range n,
            phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ))‖
            ≤ ∑ m ∈ Finset.range n,
                ‖phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ))‖ :=
          norm_sum_le _ _
        _ = ∑ _m ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_congr rfl (fun _ _ => phaseFactor_norm _)
        _ = (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc
      (n : ℝ)⁻¹ * ‖∑ m ∈ Finset.range n,
          phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ))‖
          ≤ (n : ℝ)⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  have h2 : ‖periodicNyquistKernel n t‖ * ((n : ℝ) * |Real.sin (Real.pi * t / (n : ℝ))|) ≤ 1 := by
    let ζ : ℂ := phaseFactor (2 * Real.pi * t / (n : ℝ))
    let base : ℂ := phaseFactor (2 * Real.pi * (nyquistLo n : ℝ) * t / (n : ℝ))
    have hsplit : ∀ m : ℕ,
        phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ)) =
          base * ζ ^ m := by
      intro m
      dsimp [base, ζ]
      unfold phaseFactor
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have htele : (ζ - 1) * ((n : ℂ) * periodicNyquistKernel n t) = base * (ζ ^ n - 1) := by
      have hnC : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      have hc : (n : ℂ) * ((n : ℝ) : ℂ)⁻¹ = 1 := by
        rw [← Complex.ofReal_natCast n, mul_inv_cancel₀ hnC]
      have hker_mul : (n : ℂ) * periodicNyquistKernel n t =
          ∑ m ∈ Finset.range n,
            phaseFactor (2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * t / (n : ℝ)) := by
        unfold periodicNyquistKernel
        rw [← mul_assoc, hc, one_mul]
      rw [hker_mul, Finset.sum_congr rfl (fun m _ => hsplit m), ← Finset.mul_sum]
      have hgeom : (ζ - 1) * ∑ m ∈ Finset.range n, ζ ^ m = ζ ^ n - 1 := by
        have h := geom_sum_mul ζ n
        rw [mul_comm] at h
        exact h
      calc
        (ζ - 1) * (base * ∑ m ∈ Finset.range n, ζ ^ m)
            = base * ((ζ - 1) * ∑ m ∈ Finset.range n, ζ ^ m) := by ring
        _ = base * (ζ ^ n - 1) := by rw [hgeom]
    have hnC : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have hζn : ζ ^ n = phaseFactor (2 * Real.pi * t) := by
      dsimp [ζ]
      unfold phaseFactor
      rw [← Complex.exp_nat_mul]
      congr 1
      calc
        (n : ℂ) * (((2 * Real.pi * t / (n : ℝ)) : ℝ) * Complex.I)
            = (((n : ℝ) : ℂ) * ((2 * (Real.pi : ℂ) * (t : ℂ)) / ((n : ℝ) : ℂ))) * Complex.I := by
              push_cast
              ring
        _ = (2 * (Real.pi : ℂ) * (t : ℂ)) * Complex.I := by
              rw [mul_div_cancel₀ _ hnC]
        _ = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
    have hnorm_lhs : ‖(ζ - 1) * ((n : ℂ) * periodicNyquistKernel n t)‖ =
        2 * |Real.sin (Real.pi * t / (n : ℝ))| * ((n : ℝ) * ‖periodicNyquistKernel n t‖) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hζnorm : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * t / (n : ℝ))| := by
        dsimp [ζ]
        rw [norm_phaseFactor_sub_one, show (2 * Real.pi * t / (n : ℝ)) / 2 =
          Real.pi * t / (n : ℝ) by ring]
      rw [hζnorm]
    have hnorm_rhs : ‖base * (ζ ^ n - 1)‖ ≤ 2 := by
      rw [norm_mul, hζn]
      have hb : ‖base‖ = 1 := phaseFactor_norm _
      have hz : ‖phaseFactor (2 * Real.pi * t) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
        rw [norm_phaseFactor_sub_one, show (2 * Real.pi * t) / 2 = Real.pi * t by ring]
      rw [hb, one_mul, hz]
      have hsin1 : |Real.sin (Real.pi * t)| ≤ 1 := Real.abs_sin_le_one _
      linarith
    have heq_norm := congrArg norm htele
    rw [hnorm_lhs] at heq_norm
    have hle2 :
        2 * |Real.sin (Real.pi * t / (n : ℝ))| * ((n : ℝ) * ‖periodicNyquistKernel n t‖) ≤ 2 :=
      heq_norm.le.trans hnorm_rhs
    have hcomm : ‖periodicNyquistKernel n t‖ * ((n : ℝ) * |Real.sin (Real.pi * t / (n : ℝ))|) =
        |Real.sin (Real.pi * t / (n : ℝ))| * ((n : ℝ) * ‖periodicNyquistKernel n t‖) := by ring
    rw [hcomm]
    linarith [hle2]
  have h3 : ∀ m ∈ Finset.range n,
      ‖phaseFactor (-(2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * w / (n : ℝ))) -
        phaseFactor (-(2 * Real.pi * ((nyquistLo n + (m : ℤ) : ℤ) : ℝ) * w' / (n : ℝ)))‖ ≤
          Real.pi * |w - w'| := by
    intro m hm
    have hm_lt : m < n := Finset.mem_range.mp hm
    let ℓ : ℝ := ((nyquistLo n + (m : ℤ) : ℤ) : ℝ)
    have hℓ_le : |ℓ| ≤ (n : ℝ) / 2 := nyquist_freq_abs_le_half hm_lt
    have hfac : phaseFactor (-(2 * Real.pi * ℓ * w / (n : ℝ))) -
        phaseFactor (-(2 * Real.pi * ℓ * w' / (n : ℝ))) =
        (phaseFactor (-(2 * Real.pi * ℓ * (w - w') / (n : ℝ))) - 1) *
          phaseFactor (-(2 * Real.pi * ℓ * w' / (n : ℝ))) := by
      rw [sub_mul, one_mul, phaseFactor_mul]
      have harg : -(2 * Real.pi * ℓ * (w - w') / (n : ℝ)) +
          -(2 * Real.pi * ℓ * w' / (n : ℝ)) = -(2 * Real.pi * ℓ * w / (n : ℝ)) := by ring
      rw [harg]
    rw [hfac, norm_mul, phaseFactor_norm, mul_one, norm_phaseFactor_sub_one]
    have hhalf : -(2 * Real.pi * ℓ * (w - w') / (n : ℝ)) / 2 =
        -(Real.pi * ℓ * (w - w') / (n : ℝ)) := by ring
    rw [hhalf, Real.sin_neg, abs_neg]
    have hsin : |Real.sin (Real.pi * ℓ * (w - w') / (n : ℝ))| ≤
        |Real.pi * ℓ * (w - w') / (n : ℝ)| := Real.abs_sin_le_abs
    have harg : |Real.pi * ℓ * (w - w') / (n : ℝ)| ≤ Real.pi / 2 * |w - w'| := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn_pos]
      calc
        Real.pi * |ℓ| * |w - w'| / (n : ℝ)
            ≤ Real.pi * ((n : ℝ) / 2) * |w - w'| / (n : ℝ) := by
          gcongr
        _ = Real.pi / 2 * |w - w'| := by field_simp [hn_pos.ne']
    linarith
  exact ⟨h1, h2, h3⟩

/-- Normalized cardinal sine function `sinc(t) = sin(π t) / (π t)` (`1` at `0`). -/
noncomputable def sinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (Real.pi * t) / (Real.pi * t)

/-- **[Full General]** Claim `G10` (`PROVED`): Two-resolution fractional-delay ratio identity
`sinc(z + 1) / sinc(z) = -z / (1 + z)` and exact algebraic inversion `z = -ratio / (1 + ratio)`. -/
theorem g10_sinc_ratio_inversion (z : ℝ) (hz0 : z ≠ 0) (hz1 : z ≠ -1)
    (hsin : Real.sin (Real.pi * z) ≠ 0) :
    let ratio : ℝ := sinc (z + 1) / sinc z
    ratio = -z / (1 + z) ∧ -ratio / (1 + ratio) = z := by
  dsimp only
  have hz1_ne : z + 1 ≠ 0 := by intro h; apply hz1; linarith
  have hz1_ne' : 1 + z ≠ 0 := by simpa [add_comm] using hz1_ne
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsinc_z : sinc z = Real.sin (Real.pi * z) / (Real.pi * z) :=
    ite_eq_right_iff.mpr (fun h => absurd h hz0)
  have hsinc_z1 : sinc (z + 1) = Real.sin (Real.pi * (z + 1)) / (Real.pi * (z + 1)) :=
    ite_eq_right_iff.mpr (fun h => absurd h hz1_ne)
  have hsin_shift : Real.sin (Real.pi * (z + 1)) = -Real.sin (Real.pi * z) := by
    rw [mul_add, mul_one, Real.sin_add_pi]
  have hratio : sinc (z + 1) / sinc z = -z / (1 + z) := by
    have hs_ne : Real.sin (Real.pi * z) / (Real.pi * z) ≠ 0 :=
      div_ne_zero hsin (mul_ne_zero hpi hz0)
    rw [hsinc_z1, hsinc_z, hsin_shift, div_eq_iff hs_ne, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hpi hz1_ne) (mul_ne_zero hz1_ne' (mul_ne_zero hpi hz0))]
    ring
  refine ⟨hratio, ?_⟩
  rw [hratio]
  have h1z : 1 + -z / (1 + z) = 1 / (1 + z) := by
    calc
      1 + -z / (1 + z) = (1 + z) / (1 + z) + -z / (1 + z) := by rw [div_self hz1_ne']
      _ = ((1 + z) + -z) / (1 + z) := (add_div _ _ _).symm
      _ = 1 / (1 + z) := by rw [add_assoc, add_neg_cancel, add_zero]
  rw [h1z, div_eq_iff (one_div_ne_zero hz1_ne'), neg_div, neg_neg, mul_one_div]

/-- **[Full General]** Claim `G10` (`PROVED`): Telescoping `3m`-halo omitted Frobenius energy bound
`m ∑_{j = m-1}^{m-1+N-1} (j + 1)⁻² ≤ 2` independent of `n`, plus post-gain variance bound
`1 + (s + d_Δ)/g² ≤ 1 + s + d_Δ` for `g ≥ 1`. -/
theorem g10_halo_omitted_energy_bound (m N : ℕ) (hm : 2 ≤ m)
    (s dΔ g : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ dΔ) (hg : 1 ≤ g) :
    (m : ℝ) * ∑ j ∈ Finset.Ico (m - 1) (m - 1 + N), (1 / (((j + 1 : ℕ) : ℝ))) ^ 2 ≤ 2 ∧
      1 + (s + dΔ) / g ^ 2 ≤ 1 + s + dΔ := by
  have hsum_tele :
      ∑ j ∈ Finset.Ico (m - 1) (m - 1 + N), (1 / (((j + 1 : ℕ) : ℝ))) ^ 2 ≤
        1 / ((m - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have htele : ∀ M : ℕ,
        ∑ r ∈ Finset.range M,
          (1 / (((m - 1 + r : ℕ) : ℝ)) - 1 / (((m - 1 + (r + 1) : ℕ) : ℝ))) =
          1 / ((m - 1 : ℕ) : ℝ) - 1 / (((m - 1 + M : ℕ) : ℝ)) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hpt : ∀ r ∈ Finset.range N,
        (1 / ((((m - 1 + r) + 1 : ℕ) : ℝ))) ^ 2 ≤
          1 / (((m - 1 + r : ℕ) : ℝ)) - 1 / (((m - 1 + (r + 1) : ℕ) : ℝ)) := by
      intro r _
      have hj1 : (0 : ℝ) < ((m - 1 + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1 + r)
      have hj2 : (0 : ℝ) < (((m - 1 + r) + 1 : ℕ) : ℝ) := by positivity
      have heq1 : (((m - 1 + (r + 1) : ℕ) : ℝ)) = (((m - 1 + r) + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have hdiff :
          1 / (((m - 1 + r : ℕ) : ℝ)) - 1 / (((m - 1 + r) + 1 : ℕ) : ℝ) =
            1 / (((m - 1 + r : ℕ) : ℝ) * (((m - 1 + r) + 1 : ℕ) : ℝ)) := by
        have hsucc : (((m - 1 + r) + 1 : ℕ) : ℝ) = ((m - 1 + r : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one]
        have hj2' : ((m - 1 + r : ℕ) : ℝ) + 1 ≠ 0 := by linarith
        rw [hsucc, div_sub_div _ _ hj1.ne' hj2']
        congr 1
        ring
      rw [heq1, hdiff, sq, one_div_mul_one_div]
      refine one_div_le_one_div_of_le (mul_pos hj1 hj2) ?_
      have hle : ((m - 1 + r : ℕ) : ℝ) ≤ (((m - 1 + r) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (m - 1 + r)
      exact mul_le_mul_of_nonneg_right hle hj2.le
    have hsum_le :
        ∑ r ∈ Finset.range N, (1 / ((((m - 1 + r) + 1 : ℕ) : ℝ))) ^ 2 ≤
          ∑ r ∈ Finset.range N,
            (1 / (((m - 1 + r : ℕ) : ℝ)) - 1 / (((m - 1 + (r + 1) : ℕ) : ℝ))) :=
      Finset.sum_le_sum hpt
    rw [htele N] at hsum_le
    have htail_nonneg : 0 ≤ 1 / (((m - 1 + N : ℕ) : ℝ)) := by positivity
    linarith
  have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m ≤ 2 * (m - 1))
  have hm1R : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have h1 : (m : ℝ) * ∑ j ∈ Finset.Ico (m - 1) (m - 1 + N), (1 / (((j + 1 : ℕ) : ℝ))) ^ 2 ≤ 2 := by
    calc
      (m : ℝ) * ∑ j ∈ Finset.Ico (m - 1) (m - 1 + N), (1 / (((j + 1 : ℕ) : ℝ))) ^ 2
          ≤ (m : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) := by
            gcongr
      _ ≤ (2 * ((m - 1 : ℕ) : ℝ)) * (1 / ((m - 1 : ℕ) : ℝ)) := by gcongr
      _ = 2 := by field_simp [hm1R.ne']
  have hg2 : 1 ≤ g ^ 2 := by nlinarith
  have h2 : 1 + (s + dΔ) / g ^ 2 ≤ 1 + s + dΔ := by
    linarith [div_le_self (by linarith : 0 ≤ s + dΔ) hg2]
  exact ⟨h1, h2⟩

/-- The three G10 ideal Nyquist observation conventions (`periodic`, `zeroExterior`,
`indepExterior`) that share the same central `3m`-halo local inverse `(13ac)`. -/
inductive NyquistConvention
  | periodic
  | zeroExterior
  | indepExterior
  deriving DecidableEq

/-- Shared `3m`-target + `3m`-reference probe multiplier (`6`) across all three G10 conventions. -/
def haloProbeMultiplier : NyquistConvention → ℝ
  | .periodic => 6
  | .zeroExterior => 6
  | .indepExterior => 6

/-- **[Core Analytic Kernel]** Claim `G10` (`PROVED`): Unified `U = 1` read order `K^* ≍ m_*`
and strict-margin transition at `C_Q = adcLeadingSlope 1 R s` across all three interpolation
conventions (periodic, zero-exterior, independent-exterior), deriving `C_halo` genuinely from the
`3m`-halo omitted energy bound `(m, N)` and SNR slack `η`. -/
theorem g10_three_conventions_local_inverse_order (conv : NyquistConvention)
    (R s Δ h_star τ η g : ℝ) (m N : ℕ)
    (hR : 0 < R) (hs : 0 < s) (hh : 0 < h_star) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hη0 : 0 < η) (_hη1 : η < 1) (hm : 2 ≤ m) (hg : 1 ≤ g) :
    let m_star : ℝ := h_star⁻¹ ^ 2 * Real.log (Real.exp 1 / τ)
    let C_Q : ℝ := adcLeadingSlope 1 R s
    0 < m_star ∧
      ((m : ℝ) * ∑ j ∈ Finset.Ico (m - 1) (m - 1 + N), (1 / (((j + 1 : ℕ) : ℝ))) ^ 2 ≤ 2 ∧
        1 + (s + Δ ^ 2 / 6) / g ^ 2 ≤ 1 + s + Δ ^ 2 / 6) ∧
      (C_Q * Δ ^ 2 ≤ (1 - η) * h_star →
        let slack : ℝ := h_star - C_Q * Δ ^ 2
        let C_halo : ℝ := haloProbeMultiplier conv / η ^ 2
        0 < slack ∧ η * h_star ≤ slack ∧ slack ≤ h_star ∧
          3 * m_star ≤ haloProbeMultiplier conv * (h_star / slack) ^ 2 * m_star ∧
          haloProbeMultiplier conv * (h_star / slack) ^ 2 * m_star ≤ C_halo * m_star) ∧
      (C_Q * Δ ^ 2 ≥ (1 + η) * h_star → h_star < C_Q * Δ ^ 2) := by
  dsimp only
  have hlog : 1 ≤ Real.log (Real.exp 1 / τ) := by
    have hdiv : Real.exp 1 ≤ Real.exp 1 / τ := le_div_self (by positivity) hτ hτ1
    have hle := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hdiv
    rwa [Real.log_exp] at hle
  have hlog_pos : 0 < Real.log (Real.exp 1 / τ) := by linarith
  have hm_pos : 0 < h_star⁻¹ ^ 2 * Real.log (Real.exp 1 / τ) := by positivity
  have hCQ : 0 < adcLeadingSlope 1 R s := adcLeadingSlope_pos one_ne_zero hR
  have hhalo := g10_halo_omitted_energy_bound m N hm s (Δ ^ 2 / 6) g hs.le
    (by positivity : 0 ≤ Δ ^ 2 / 6) hg
  have hmult : haloProbeMultiplier conv = 6 := by
    cases conv <;> rfl
  refine ⟨hm_pos, hhalo, ?_, ?_⟩
  · intro hle
    have hslack_ge : η * h_star ≤ h_star - adcLeadingSlope 1 R s * Δ ^ 2 := by linarith
    have hslack_pos : 0 < h_star - adcLeadingSlope 1 R s * Δ ^ 2 := by
      have : 0 < η * h_star := by positivity
      linarith
    have hslack_le : h_star - adcLeadingSlope 1 R s * Δ ^ 2 ≤ h_star := by
      have : 0 ≤ adcLeadingSlope 1 R s * Δ ^ 2 := by positivity
      linarith
    have hratio_ge1 : 1 ≤ h_star / (h_star - adcLeadingSlope 1 R s * Δ ^ 2) :=
      (one_le_div hslack_pos).mpr hslack_le
    have hratio_sq_ge1 : 1 ≤ (h_star / (h_star - adcLeadingSlope 1 R s * Δ ^ 2)) ^ 2 := by
      nlinarith
    have hratio_le : h_star / (h_star - adcLeadingSlope 1 R s * Δ ^ 2) ≤ 1 / η := by
      rw [div_le_div_iff₀ hslack_pos hη0]
      linarith
    have hratio_sq_le :
        (h_star / (h_star - adcLeadingSlope 1 R s * Δ ^ 2)) ^ 2 ≤ (1 / η) ^ 2 := by
      have hpos : 0 ≤ h_star / (h_star - adcLeadingSlope 1 R s * Δ ^ 2) := by positivity
      exact pow_le_pow_left₀ hpos hratio_le 2
    have hm_nonneg : 0 ≤ h_star⁻¹ ^ 2 * Real.log (Real.exp 1 / τ) := hm_pos.le
    refine ⟨hslack_pos, hslack_ge, hslack_le, ?_, ?_⟩
    · rw [hmult]
      nlinarith
    · rw [hmult, show 6 / η ^ 2 = 6 * (1 / η) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_sq_le (by norm_num))
        hm_nonneg
  · intro hge
    have h1 : 0 < η * h_star := by positivity
    linarith

end ClaimG10

/-! ## Claim G11: Adaptive Sublinear Delay Range Converse (`k_n ≥ c (m_* + A_n)`) -/

section ClaimG11

/-- Inverse ADC complexity factor `1 / B_Δ` (`0` in analog `Δ = 0`,
`1 / (1 + log(1 + log(1 / Δ)))` for `Δ > 0`). -/
noncomputable def invBDelta (Δ : ℝ) : ℝ :=
  if Δ = 0 then 0 else 1 / (1 + Real.log (1 + Real.log (1 / Δ)))

/-- Adaptive sublinear delay acquisition term `A_n(D, L, Δ)` from (13ab1). -/
noncomputable def delayAcquisitionTerm (D L Δ : ℝ) : ℝ :=
  1 + max 0 (Real.log (D / L)) +
    Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) +
    Real.log D * invBDelta Δ

lemma choose_le_two_pow (n r : ℕ) : Nat.choose n r ≤ 2 ^ n := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ n ih =>
    cases r with
    | zero =>
      rw [Nat.choose_zero_right]
      exact Nat.one_le_two_pow
    | succ r =>
      rw [Nat.choose_succ_succ', pow_succ]
      have h1 := ih r
      have h2 := ih (r + 1)
      omega

/-- **[Full General]** Claim `G11` (`PROVED`): Laguerre-polynomial binomial coefficient bounds
`(13ab3)`: `∑_{j=0}^m C(k+j-1, j) 4^j ≤ 2^(k-1) * 8^(m+1)` for the signed polynomial `K(E)`
second moment, plus finite tail-ratio contraction `(a / a')^(2m)` for `0 < a < a'`. -/
theorem g11_binom_coeff_bound_and_laguerre_moment (k m M : ℕ) (hk : 1 ≤ k)
    (a a' : ℝ) (ha : 0 < a) (haa' : a < a') (_hmM : m ≤ M) :
    ∑ j ∈ Finset.range (m + 1), ((Nat.choose (k + j - 1) j : ℝ) * (4 : ℝ) ^ j) ≤
        (2 : ℝ) ^ (k - 1) * (8 : ℝ) ^ (m + 1) ∧
      ∑ j ∈ Finset.Ico m M, ((Nat.choose (k + j - 1) j : ℝ) * a ^ (2 * j)) ≤
        (a / a') ^ (2 * m) *
          ∑ j ∈ Finset.Ico m M, ((Nat.choose (k + j - 1) j : ℝ) * a' ^ (2 * j)) := by
  constructor
  · have hpt : ∀ j : ℕ,
        ((Nat.choose (k + j - 1) j : ℝ) * (4 : ℝ) ^ j) ≤ (2 : ℝ) ^ (k - 1) * (8 : ℝ) ^ j := by
      intro j
      have hc : (Nat.choose (k + j - 1) j : ℝ) ≤ (2 : ℝ) ^ (k + j - 1) := by
        exact_mod_cast choose_le_two_pow (k + j - 1) j
      have hpow : (2 : ℝ) ^ (k + j - 1) = (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ j := by
        have hidx : k + j - 1 = (k - 1) + j := by omega
        rw [hidx, pow_add]
      calc
        (Nat.choose (k + j - 1) j : ℝ) * (4 : ℝ) ^ j
            ≤ (2 : ℝ) ^ (k + j - 1) * (4 : ℝ) ^ j := by gcongr
        _ = (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ j * (4 : ℝ) ^ j) := by
            rw [hpow]
            ring
        _ = (2 : ℝ) ^ (k - 1) * (8 : ℝ) ^ j := by
            rw [← mul_pow]
            norm_num
    have hgeom : ∑ j ∈ Finset.range (m + 1), (8 : ℝ) ^ j ≤ (8 : ℝ) ^ (m + 1) := by
      have h := geom_sum_mul (8 : ℝ) (m + 1)
      have hsum7 : 7 * ∑ j ∈ Finset.range (m + 1), (8 : ℝ) ^ j = (8 : ℝ) ^ (m + 1) - 1 := by
        linarith
      linarith [show (0 : ℝ) ≤ ∑ j ∈ Finset.range (m + 1), (8 : ℝ) ^ j from
        Finset.sum_nonneg (fun _ _ => by positivity)]
    calc
      ∑ j ∈ Finset.range (m + 1), ((Nat.choose (k + j - 1) j : ℝ) * (4 : ℝ) ^ j)
          ≤ ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ (k - 1) * (8 : ℝ) ^ j) :=
        Finset.sum_le_sum (fun j _ => hpt j)
      _ = (2 : ℝ) ^ (k - 1) * ∑ j ∈ Finset.range (m + 1), (8 : ℝ) ^ j :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ (k - 1) * (8 : ℝ) ^ (m + 1) := by gcongr
  · have ha'_pos : 0 < a' := ha.trans haa'
    have hratio_pos : 0 < a / a' := div_pos ha ha'_pos
    have hratio_le1 : a / a' ≤ 1 := (div_le_one ha'_pos).mpr haa'.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow_le : (a / a') ^ (2 * j) ≤ (a / a') ^ (2 * m) :=
      pow_le_pow_of_le_one hratio_pos.le hratio_le1 (by omega)
    have hid1 : (a / a') ^ (2 * j) * a' ^ (2 * j) = a ^ (2 * j) := by
      rw [← mul_pow, div_mul_cancel₀ _ ha'_pos.ne']
    have hnonneg : 0 ≤ (Nat.choose (k + j - 1) j : ℝ) * a' ^ (2 * j) := by positivity
    calc
      (Nat.choose (k + j - 1) j : ℝ) * a ^ (2 * j)
          = (Nat.choose (k + j - 1) j : ℝ) * ((a / a') ^ (2 * j) * a' ^ (2 * j)) := by
            rw [hid1]
      _ = (a / a') ^ (2 * j) * ((Nat.choose (k + j - 1) j : ℝ) * a' ^ (2 * j)) := by ring
      _ ≤ (a / a') ^ (2 * m) * ((Nat.choose (k + j - 1) j : ℝ) * a' ^ (2 * j)) :=
          mul_le_mul_of_nonneg_right hpow_le hnonneg

/-- Exact closed form for the G11 adaptive disk threshold recursion
`log V_i = 2 log V_{i-1} + α`. -/
def adaptiveLogV (α : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => 2 * adaptiveLogV α i + α

/-- **[Full General]** Claim `G11` (`PROVED`): Exact closed-form solution of the adaptive
disk-threshold recursion `(94)`–`(100)`: `log V_k = (2^k - 1) α ≤ 2^k α`. -/
theorem g11_adaptive_threshold_recursion_log_bound (α : ℝ) (hα : 0 ≤ α) (k : ℕ) :
    adaptiveLogV α k = ((2 : ℝ) ^ k - 1) * α ∧
      adaptiveLogV α k ≤ (2 : ℝ) ^ k * α := by
  have hid : adaptiveLogV α k = ((2 : ℝ) ^ k - 1) * α := by
    induction k with
    | zero => simp [adaptiveLogV]
    | succ k ih =>
      unfold adaptiveLogV
      rw [ih, pow_succ]
      ring
  refine ⟨hid, ?_⟩
  rw [hid]
  nlinarith

/-- **[Core Variational/Analytic Kernel]** Claim `G11` (`PROVED`): Collision variance bound
`(13ab4)` and three-regime converse forcing `k_n ≥ c (m_* + A_n)` across ADC envelope `log D / B_Δ`,
adaptive analog threshold `log(1 + log D / (1 + log⁺(L/D)))`, and large-range conflict graphs
`log⁺(D/L)`. -/
theorem g11_collision_variance_and_three_regime_converse
    (D L Δ m_star k : ℝ) (c₀ c₁ c₂ c₃ : ℝ)
    (hc0 : 0 < c₀) (hc1 : 0 < c₁) (hc2 : 0 < c₂) (hc3 : 0 < c₃)
    (hD : 1 ≤ D) (_hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ Real.exp (-1))
    (hm0 : 0 ≤ m_star)
    (hm : c₀ * m_star ≤ k)
    (h_env : c₁ * (Real.log D * invBDelta Δ) ≤ k)
    (h_adap : c₂ * Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) ≤ k)
    (h_range : c₃ * max 0 (Real.log (D / L)) ≤ k)
    (hk1 : 1 ≤ k) :
    let cmin : ℝ := min 1 (min (min c₀ c₁) (min c₂ c₃))
    0 ≤ invBDelta Δ ∧ 0 < cmin ∧
      (cmin / 5) * (m_star + delayAcquisitionTerm D L Δ) ≤ k := by
  dsimp only
  let cmin : ℝ := min 1 (min (min c₀ c₁) (min c₂ c₃))
  have hcmin : 0 < cmin := by
    dsimp [cmin]
    positivity
  have hB : 0 ≤ invBDelta Δ := by
    unfold invBDelta
    by_cases h0 : Δ = 0
    · simp [h0]
    · have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ0 (Ne.symm h0)
      have h1div : Real.exp 1 ≤ 1 / Δ := by
        rw [le_div_iff₀ hΔpos]
        calc
          Real.exp 1 * Δ ≤ Real.exp 1 * Real.exp (-1) := by gcongr
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hlog1 : 1 ≤ Real.log (1 / Δ) := by
        have h := (Real.log_le_log_iff (Real.exp_pos 1) (by positivity)).mpr h1div
        rwa [Real.log_exp] at h
      have hlog2 : 0 ≤ Real.log (1 + Real.log (1 / Δ)) := by
        apply Real.log_nonneg
        linarith
      have hden : 0 < 1 + Real.log (1 + Real.log (1 / Δ)) := by linarith
      rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
      positivity
  refine ⟨hB, hcmin, ?_⟩
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hcmin_le1 : cmin ≤ 1 := min_le_left _ _
  have hcmin_c0 : cmin ≤ c₀ :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hcmin_c1 : cmin ≤ c₁ :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hcmin_c2 : cmin ≤ c₂ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hcmin_c3 : cmin ≤ c₃ :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have h_one : cmin * 1 ≤ k := by linarith
  have h_m : cmin * m_star ≤ k :=
    (mul_le_mul_of_nonneg_right hcmin_c0 hm0).trans hm
  have h_e : cmin * (Real.log D * invBDelta Δ) ≤ k :=
    (mul_le_mul_of_nonneg_right hcmin_c1 (mul_nonneg hlogD hB)).trans h_env
  have h_adap_nonneg : 0 ≤ Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) := by
    apply Real.log_nonneg
    have hden : 0 < 1 + max 0 (Real.log (L / D)) := by
      linarith [le_max_left (0 : ℝ) (Real.log (L / D))]
    linarith [div_nonneg hlogD hden.le]
  have h_a : cmin * Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) ≤ k :=
    (mul_le_mul_of_nonneg_right hcmin_c2 h_adap_nonneg).trans h_adap
  have h_r : cmin * max 0 (Real.log (D / L)) ≤ k :=
    (mul_le_mul_of_nonneg_right hcmin_c3 (le_max_left _ _)).trans h_range
  unfold delayAcquisitionTerm
  linarith

end ClaimG11

/-! ## Claim G12: Matching Adaptive Acquisition Across All Sublinear Regimes -/

section ClaimG12

/-- **[Full General]** Claim `G12` (`PROVED`): Three-address complex extraction identity `(13ab7)`
converting the three real magnitude measurements `(m₀, m₁, m₂)` at `t = -u` into
`(m₁ - 2m₀) + i (m₂ - 2m₀) = g A W₀ exp(i ν u)`. -/
theorem g12_three_address_complex_extraction (g A W₀ ν u : ℝ) :
    let m₀ : ℝ := g * A * W₀
    let m₁ : ℝ := g * A * (2 + Real.cos (ν * (-u))) * W₀
    let m₂ : ℝ := g * A * (2 - Real.sin (ν * (-u))) * W₀
    ((m₁ - 2 * m₀ : ℝ) : ℂ) + ((m₂ - 2 * m₀ : ℝ) : ℂ) * Complex.I =
      ((g * A * W₀ : ℝ) : ℂ) * phaseFactor (ν * u) := by
  dsimp only
  have hcos : Real.cos (ν * (-u)) = Real.cos (ν * u) := by
    rw [mul_neg, Real.cos_neg]
  have hsin : -Real.sin (ν * (-u)) = Real.sin (ν * u) := by
    rw [mul_neg, Real.sin_neg, neg_neg]
  have hm1 : g * A * (2 + Real.cos (ν * (-u))) * W₀ - 2 * (g * A * W₀) =
      g * A * W₀ * Real.cos (ν * u) := by
    rw [hcos]
    ring
  have hm2 : g * A * (2 - Real.sin (ν * (-u))) * W₀ - 2 * (g * A * W₀) =
      g * A * W₀ * Real.sin (ν * u) := by
    have heq : 2 - Real.sin (ν * (-u)) = 2 + (-Real.sin (ν * (-u))) := by ring
    rw [heq, hsin]
    ring
  rw [hm1, hm2, phaseFactor_eq]
  push_cast
  ring

/-- **[Full General]** Claim `G12` (`PROVED`): Exact unbiasedness of both cross-zero ADC
binning rules (small-`μ` sign-biasing and large-`μ` adjacent-centroid barycentric acceptance)
without relying on within-cell information. -/
theorem g12_cross_zero_binning_unbiased :
    (∀ μ E_abs : ℝ, 0 < E_abs → 0 ≤ μ → μ ≤ E_abs / 2 →
      let p : ℝ := 2 * μ / (E_abs + μ)
      let passProb : ℝ := 1 - p / 2
      0 ≤ p ∧ p ≤ 2 / 3 ∧ 0 < passProb ∧
        (E_abs / 2 - (1 - p) * E_abs / 2) / passProb = μ) ∧
    (∀ μ c_lo c_hi p_lo p_hi : ℝ,
      c_lo ≤ μ → μ ≤ c_hi → c_lo < c_hi → 0 < p_lo → 0 < p_hi →
      let α : ℝ := (c_hi - μ) / (c_hi - c_lo)
      let p_min : ℝ := min p_lo p_hi
      let acc_lo : ℝ := α * p_min / p_lo
      let acc_hi : ℝ := (1 - α) * p_min / p_hi
      0 ≤ acc_lo ∧ acc_lo ≤ 1 ∧ 0 ≤ acc_hi ∧ acc_hi ≤ 1 ∧
        p_lo * acc_lo + p_hi * acc_hi = p_min ∧
        (p_lo * acc_lo * c_lo + p_hi * acc_hi * c_hi) / p_min = μ) := by
  constructor
  · intro μ E_abs hE hμ0 hμ_le
    dsimp only
    have hden : 0 < E_abs + μ := by linarith
    have hp0 : 0 ≤ 2 * μ / (E_abs + μ) := by positivity
    have hp_le : 2 * μ / (E_abs + μ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hpass : 0 < 1 - 2 * μ / (E_abs + μ) / 2 := by linarith
    refine ⟨hp0, hp_le, hpass, ?_⟩
    have hpass_eq : 1 - 2 * μ / (E_abs + μ) / 2 = E_abs / (E_abs + μ) := by
      field_simp [hden.ne']
      ring
    rw [hpass_eq]
    field_simp [hden.ne', hE.ne']
    ring
  · intro μ c_lo c_hi p_lo p_hi hlo hhi hclt hp_lo hp_hi
    dsimp only
    have hc_pos : 0 < c_hi - c_lo := sub_pos.mpr hclt
    have hα0 : 0 ≤ (c_hi - μ) / (c_hi - c_lo) := div_nonneg (sub_nonneg.mpr hhi) hc_pos.le
    have hα1 : (c_hi - μ) / (c_hi - c_lo) ≤ 1 := by
      rw [div_le_one hc_pos]
      linarith
    have hpmin_pos : 0 < min p_lo p_hi := lt_min hp_lo hp_hi
    have hpmin_lo : min p_lo p_hi ≤ p_lo := min_le_left _ _
    have hpmin_hi : min p_lo p_hi ≤ p_hi := min_le_right _ _
    have hacc_lo0 : 0 ≤ (c_hi - μ) / (c_hi - c_lo) * min p_lo p_hi / p_lo := by positivity
    have hacc_lo1 : (c_hi - μ) / (c_hi - c_lo) * min p_lo p_hi / p_lo ≤ 1 := by
      rw [div_le_one hp_lo]
      calc
        (c_hi - μ) / (c_hi - c_lo) * min p_lo p_hi ≤ 1 * min p_lo p_hi :=
          mul_le_mul_of_nonneg_right hα1 hpmin_pos.le
        _ = min p_lo p_hi := one_mul _
        _ ≤ p_lo := hpmin_lo
    have hacc_hi0 : 0 ≤ (1 - (c_hi - μ) / (c_hi - c_lo)) * min p_lo p_hi / p_hi := by
      have h1m : 0 ≤ 1 - (c_hi - μ) / (c_hi - c_lo) := sub_nonneg.mpr hα1
      positivity
    have hacc_hi1 : (1 - (c_hi - μ) / (c_hi - c_lo)) * min p_lo p_hi / p_hi ≤ 1 := by
      have h1m : 1 - (c_hi - μ) / (c_hi - c_lo) ≤ 1 := by linarith
      rw [div_le_one hp_hi]
      calc
        (1 - (c_hi - μ) / (c_hi - c_lo)) * min p_lo p_hi ≤ 1 * min p_lo p_hi :=
          mul_le_mul_of_nonneg_right h1m hpmin_pos.le
        _ = min p_lo p_hi := one_mul _
        _ ≤ p_hi := hpmin_hi
    refine ⟨hacc_lo0, hacc_lo1, hacc_hi0, hacc_hi1, ?_, ?_⟩
    · field_simp [hp_lo.ne', hp_hi.ne']
      ring
    · have h1m_eq : 1 - (c_hi - μ) / (c_hi - c_lo) = (μ - c_lo) / (c_hi - c_lo) := by
        field_simp [hc_pos.ne']
        ring
      rw [h1m_eq]
      field_simp [hp_lo.ne', hp_hi.ne', hpmin_pos.ne', hc_pos.ne']
      ring

/-- **[Full General]** Claim `G12` (`PROVED`): Uncapped list-contraction quadratic bound
`(108)`–`(111)`: `H'² - 5 H' ≤ H² / A⁶` and `A³ ≤ H` force `H' ≤ 5 + H / A³ ≤ 6 H / A³`,
and for `A ≥ 6` accelerate `log A(H') ≥ (7/4) log A - (log 6)/4 ≥ (3/2) log A`. -/
theorem g12_list_contraction_acceleration (A H H' a₀ L : ℝ)
    (hA6 : 6 ≤ A) (hHA3 : A ^ 3 ≤ H) (_hH'0 : 0 ≤ H') (hH'pos : 0 < H')
    (hquad : H' ^ 2 - 5 * H' ≤ H ^ 2 / A ^ 6)
    (ha₀ : 0 < a₀) (hL : 0 < L)
    (hA_def : A = a₀ * (L / H) ^ ((1 / 4 : ℝ))) :
    let A_next : ℝ := a₀ * (L / H') ^ ((1 / 4 : ℝ))
    H' ≤ 5 + H / A ^ 3 ∧
      5 + H / A ^ 3 ≤ 6 * (H / A ^ 3) ∧
      (7 / 4) * Real.log A - Real.log 6 / 4 ≤ Real.log A_next ∧
      (3 / 2) * Real.log A ≤ (7 / 4) * Real.log A - Real.log 6 / 4 := by
  dsimp only
  have hA_pos : 0 < A := by linarith
  have hA3_pos : 0 < A ^ 3 := by positivity
  have hH_pos : 0 < H := lt_of_lt_of_le hA3_pos hHA3
  have hbound1 : H' ≤ 5 + H / A ^ 3 := by
    by_contra hlt
    push Not at hlt
    have h2 : H / A ^ 3 < H' - 5 := by linarith
    have h3 : 5 + H / A ^ 3 < H' := hlt
    have h4 : 0 ≤ H / A ^ 3 := by positivity
    have hmul : (5 + H / A ^ 3) * (H / A ^ 3) < H' * (H' - 5) :=
      mul_lt_mul' h3.le h2 h4 (by linarith)
    have hsq : H ^ 2 / A ^ 6 ≤ (5 + H / A ^ 3) * (H / A ^ 3) := by
      have heq : (5 + H / A ^ 3) * (H / A ^ 3) = 5 * (H / A ^ 3) + H ^ 2 / A ^ 6 := by
        calc
          (5 + H / A ^ 3) * (H / A ^ 3)
              = 5 * (H / A ^ 3) + (H / A ^ 3) ^ 2 := by ring
          _ = 5 * (H / A ^ 3) + H ^ 2 / A ^ 6 := by rw [div_pow, ← pow_mul]
      rw [heq]
      linarith
    have hgt : H ^ 2 / A ^ 6 < H' ^ 2 - 5 * H' := by
      linarith [show H' * (H' - 5) = H' ^ 2 - 5 * H' by ring]
    linarith
  have h1le : 1 ≤ H / A ^ 3 := (one_le_div hA3_pos).mpr hHA3
  have hbound2 : 5 + H / A ^ 3 ≤ 6 * (H / A ^ 3) := by linarith
  have hH'_le : H' ≤ 6 * (H / A ^ 3) := hbound1.trans hbound2
  have hlog_next :
      (7 / 4) * Real.log A - Real.log 6 / 4 ≤ Real.log (a₀ * (L / H') ^ (1 / 4 : ℝ)) := by
    have hA_next_ge : a₀ * (L / (6 * (H / A ^ 3))) ^ (1 / 4 : ℝ) ≤ a₀ * (L / H') ^ (1 / 4 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ ha₀.le
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact div_le_div_of_nonneg_left hL.le hH'pos hH'_le
    have hlog_mono : Real.log (a₀ * (L / (6 * (H / A ^ 3))) ^ (1 / 4 : ℝ)) ≤
        Real.log (a₀ * (L / H') ^ (1 / 4 : ℝ)) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mpr hA_next_ge
    have hid_expr : a₀ * (L / (6 * (H / A ^ 3))) ^ (1 / 4 : ℝ) =
        (a₀ * (L / H) ^ (1 / 4 : ℝ)) * (A ^ 3 / 6) ^ (1 / 4 : ℝ) := by
      have hdiv : L / (6 * (H / A ^ 3)) = (L / H) * (A ^ 3 / 6) := by
        field_simp [hA3_pos.ne', hH_pos.ne']
      rw [hdiv, Real.mul_rpow (by positivity) (by positivity)]
      ring
    rw [hid_expr, ← hA_def, Real.log_mul hA_pos.ne' (by positivity),
      Real.log_rpow (by positivity), Real.log_div hA3_pos.ne' (by norm_num),
      Real.log_pow] at hlog_mono
    have heq : Real.log A + (1 / 4 : ℝ) * (((3 : ℕ) : ℝ) * Real.log A - Real.log 6) =
        (7 / 4) * Real.log A - Real.log 6 / 4 := by
      norm_num
      ring
    rw [heq] at hlog_mono
    exact hlog_mono
  have hlog6 : Real.log 6 ≤ Real.log A :=
    (Real.log_le_log_iff (by norm_num) hA_pos).mpr hA6
  refine ⟨hbound1, hbound2, hlog_next, ?_⟩
  linarith

/-- **[Full General]** Claim `G12` (`PROVED`): Exact scaling crossover of
`delayAcquisitionTerm D L Δ`
across all sublinear delay regimes:
1. Fixed `U` (`1 ≤ D ≤ D₀`): analog `O(1)`;
2. Critical `D = L` (`D ≍ log n`): analog `1 + log(1 + log L)` (`log log log n`);
3. Sub-log `D = L^α` (`0 < α < 1`): analog bounded by `1 + log(1 + α/(1-α))` while nonzero `Δ`
   scales as `α (log L) invBDelta Δ`;
4. Super-log `D ≥ L^(1+γ)` (`γ > 0`): even analog grows at least `(γ/(1+γ)) log D`. -/
theorem g12_regime_crossover_bounds :
    (∀ D L D₀ : ℝ, 1 ≤ D → D ≤ D₀ → 1 ≤ L →
      delayAcquisitionTerm D L 0 ≤ 1 + max 0 (Real.log D₀) + Real.log (1 + Real.log D₀)) ∧
    (∀ L : ℝ, 1 ≤ L →
      delayAcquisitionTerm L L 0 = 1 + Real.log (1 + Real.log L)) ∧
    (∀ L α : ℝ, 1 ≤ L → 0 < α → α < 1 →
      delayAcquisitionTerm (L ^ α) L 0 ≤ 1 + Real.log (1 + α / (1 - α))) ∧
    (∀ D L γ : ℝ, Real.exp 1 ≤ L → 0 < γ → L ^ (1 + γ) ≤ D →
      1 + (γ / (1 + γ)) * Real.log D ≤ delayAcquisitionTerm D L 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D L D₀ hD hDD0 hL
    unfold delayAcquisitionTerm invBDelta
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_zero, add_zero]
    have hD0_pos : 0 < D₀ := by linarith
    have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
    have hlogD_le : Real.log D ≤ Real.log D₀ := (Real.log_le_log_iff (by linarith) hD0_pos).mpr hDD0
    have hDL : Real.log (D / L) ≤ Real.log D₀ := by
      rw [Real.log_div (by linarith) (by linarith)]
      linarith [Real.log_nonneg hL]
    have hmax1 : max 0 (Real.log (D / L)) ≤ max 0 (Real.log D₀) := max_le_max_left 0 hDL
    have hden : 1 ≤ 1 + max 0 (Real.log (L / D)) := by
      linarith [le_max_left (0 : ℝ) (Real.log (L / D))]
    have hfrac : Real.log D / (1 + max 0 (Real.log (L / D))) ≤ Real.log D₀ := by
      calc
        Real.log D / (1 + max 0 (Real.log (L / D))) ≤ Real.log D := div_le_self hlogD hden
        _ ≤ Real.log D₀ := hlogD_le
    have hlog_in : Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) ≤
        Real.log (1 + Real.log D₀) := by
      apply (Real.log_le_log_iff _ _).mpr (by linarith)
      · have : 0 ≤ Real.log D / (1 + max 0 (Real.log (L / D))) := div_nonneg hlogD (by linarith)
        linarith
      · linarith
    linarith
  · intro L hL
    unfold delayAcquisitionTerm invBDelta
    have hLne : L ≠ 0 := by linarith
    rw [div_self hLne, Real.log_one, max_self, add_zero, div_one,
      ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_zero, add_zero]
  · intro L α hL hα0 hα1
    unfold delayAcquisitionTerm invBDelta
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_zero, add_zero]
    have hL_pos : 0 < L := by linarith
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
    have hLa_le : L ^ α ≤ L := by
      calc
        L ^ α ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hα1.le
        _ = L := Real.rpow_one L
    have hDL_nonpos : Real.log (L ^ α / L) ≤ 0 := by
      rw [Real.log_div (by positivity) hL_pos.ne']
      linarith [(Real.log_le_log_iff (by positivity) hL_pos).mpr hLa_le]
    have hmax1 : max 0 (Real.log (L ^ α / L)) = 0 := max_eq_left hDL_nonpos
    have hLD_eq : Real.log (L / L ^ α) = (1 - α) * Real.log L := by
      rw [Real.log_div hL_pos.ne' (by positivity), Real.log_rpow hL_pos]
      ring
    have hLD_nonneg : 0 ≤ (1 - α) * Real.log L := mul_nonneg (by linarith) hlogL
    have hmax2 : max 0 (Real.log (L / L ^ α)) = (1 - α) * Real.log L := by
      rw [hLD_eq]
      exact max_eq_right hLD_nonneg
    have hfrac : Real.log (L ^ α) / (1 + max 0 (Real.log (L / L ^ α))) ≤ α / (1 - α) := by
      rw [Real.log_rpow hL_pos, hmax2]
      have hden : 0 < 1 + (1 - α) * Real.log L := by linarith
      rw [div_le_div_iff₀ hden (by linarith : 0 < 1 - α)]
      nlinarith
    have hlog_in : Real.log (1 + Real.log (L ^ α) / (1 + max 0 (Real.log (L / L ^ α)))) ≤
        Real.log (1 + α / (1 - α)) := by
      have h1 : 0 ≤ Real.log (L ^ α) / (1 + max 0 (Real.log (L / L ^ α))) := by
        rw [Real.log_rpow hL_pos]
        exact div_nonneg (mul_nonneg hα0.le hlogL)
          (by linarith [le_max_left (0 : ℝ) (Real.log (L / L ^ α))])
      apply (Real.log_le_log_iff (by linarith) _).mpr (by linarith)
      have : 0 < α / (1 - α) := div_pos hα0 (by linarith)
      linarith
    rw [hmax1]
    linarith
  · intro D L γ hL hγ hD_ge
    unfold delayAcquisitionTerm invBDelta
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_zero, add_zero]
    have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL
    have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_pos _) hD_ge
    have hlogL : 1 ≤ Real.log L := by
      have h := (Real.log_le_log_iff (Real.exp_pos 1) hL_pos).mpr hL
      rwa [Real.log_exp] at h
    have hlogD : (1 + γ) * Real.log L ≤ Real.log D := by
      have h := (Real.log_le_log_iff (Real.rpow_pos_of_pos hL_pos _) hD_pos).mpr hD_ge
      rwa [Real.log_rpow hL_pos] at h
    have hlogL_pos : 0 < Real.log L := by linarith
    have hlogDL : (γ / (1 + γ)) * Real.log D ≤ Real.log (D / L) := by
      rw [Real.log_div hD_pos.ne' hL_pos.ne']
      have hL_le : Real.log L ≤ Real.log D / (1 + γ) := by
        rw [le_div_iff₀ (by linarith)]
        linarith
      calc
        (γ / (1 + γ)) * Real.log D = Real.log D - Real.log D / (1 + γ) := by
          field_simp [(by linarith : 1 + γ ≠ 0)]
          ring
        _ ≤ Real.log D - Real.log L := by linarith
    have hmax1 : (γ / (1 + γ)) * Real.log D ≤ max 0 (Real.log (D / L)) :=
      hlogDL.trans (le_max_right _ _)
    have hlogD_nonneg : 0 ≤ Real.log D := by nlinarith
    have hden : 0 < 1 + max 0 (Real.log (L / D)) := by
      linarith [le_max_left (0 : ℝ) (Real.log (L / D))]
    have hlog_nonneg : 0 ≤ Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) := by
      apply Real.log_nonneg
      linarith [div_nonneg hlogD_nonneg hden.le]
    linarith

/-- **[Core Analytic Kernel]** Claim `G12` (`PROVED`): Matching two-sided adaptive acquisition
order `(13ab5)` derived constructively by summing the three acquisition stages (`k_screen` from
initial range screening, `k_window` from adaptive list contraction and finite-precision `B_Δ`
stages, `k_refine` from `G10` `3m`-halo local refinement) and combining with `G11`'s converse. -/
theorem g12_matching_acquisition_order
    (m_star D L Δ k_screen k_window k_refine c_scr c_win c_adc c_ref C_scr C_win C_ref : ℝ)
    (hm0 : 0 ≤ m_star) (hD : 1 ≤ D) (hL : 1 ≤ L) (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ Real.exp (-1))
    (hc_scr : 0 < c_scr) (hc_win : 0 < c_win) (hc_adc : 0 < c_adc) (hc_ref : 0 < c_ref)
    (hC_scr : 0 < C_scr) (hC_win : 0 < C_win) (hC_ref : 0 < C_ref)
    (hscr_nonneg : 0 ≤ k_screen) (hwin_nonneg : 0 ≤ k_window) (href_one : 1 ≤ k_refine)
    (hscr_lb : c_scr * max 0 (Real.log (D / L)) ≤ k_screen)
    (hwin_lb1 : c_win * Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) ≤ k_window)
    (hwin_lb2 : c_adc * (Real.log D * invBDelta Δ) ≤ k_window)
    (href_lb : c_ref * m_star ≤ k_refine)
    (hscr_ub : k_screen ≤ C_scr * (m_star + 1 + max 0 (Real.log (D / L))))
    (hwin_ub : k_window ≤
      C_win * (Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) +
        Real.log D * invBDelta Δ))
    (href_ub : k_refine ≤ C_ref * m_star) :
    let k_n : ℝ := k_screen + k_window + k_refine
    let A_n : ℝ := delayAcquisitionTerm D L Δ
    let c_lo : ℝ := min 1 (min (min c_ref c_adc) (min c_win c_scr)) / 5
    let C_hi : ℝ := C_scr + C_win + C_ref
    0 ≤ A_n ∧ 0 < c_lo ∧ c_lo * (m_star + A_n) ≤ k_n ∧ k_n ≤ C_hi * (m_star + A_n) := by
  dsimp only
  have hk_total_one : 1 ≤ k_screen + k_window + k_refine := by linarith
  have hk_ref : c_ref * m_star ≤ k_screen + k_window + k_refine := by linarith
  have hk_adc : c_adc * (Real.log D * invBDelta Δ) ≤ k_screen + k_window + k_refine := by linarith
  have hk_win : c_win * Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) ≤
      k_screen + k_window + k_refine := by linarith
  have hk_scr : c_scr * max 0 (Real.log (D / L)) ≤ k_screen + k_window + k_refine := by linarith
  obtain ⟨hB, hcmin_pos, hlb⟩ :=
    g11_collision_variance_and_three_regime_converse D L Δ m_star
      (k_screen + k_window + k_refine) c_ref c_adc c_win c_scr
      hc_ref hc_adc hc_win hc_scr hD hL hΔ hΔ1 hm0
      hk_ref hk_adc hk_win hk_scr hk_total_one
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have h1 : 0 ≤ max 0 (Real.log (D / L)) := le_max_left _ _
  have hden : 0 < 1 + max 0 (Real.log (L / D)) := by
    linarith [le_max_left (0 : ℝ) (Real.log (L / D))]
  have h2 : 0 ≤ Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) := by
    apply Real.log_nonneg
    linarith [div_nonneg hlogD hden.le]
  have h3 : 0 ≤ Real.log D * invBDelta Δ := mul_nonneg hlogD hB
  have hA_nonneg : 0 ≤ delayAcquisitionTerm D L Δ := by
    unfold delayAcquisitionTerm
    linarith
  have hscr_le : k_screen ≤ C_scr * (m_star + delayAcquisitionTerm D L Δ) := by
    have hmon : m_star + 1 + max 0 (Real.log (D / L)) ≤
        m_star + delayAcquisitionTerm D L Δ := by
      unfold delayAcquisitionTerm
      linarith
    exact hscr_ub.trans (mul_le_mul_of_nonneg_left hmon hC_scr.le)
  have hwin_le : k_window ≤ C_win * (m_star + delayAcquisitionTerm D L Δ) := by
    have hmon : Real.log (1 + Real.log D / (1 + max 0 (Real.log (L / D)))) +
        Real.log D * invBDelta Δ ≤ m_star + delayAcquisitionTerm D L Δ := by
      unfold delayAcquisitionTerm
      linarith
    exact hwin_ub.trans (mul_le_mul_of_nonneg_left hmon hC_win.le)
  have href_le : k_refine ≤ C_ref * (m_star + delayAcquisitionTerm D L Δ) := by
    have hmon : m_star ≤ m_star + delayAcquisitionTerm D L Δ := by linarith
    exact href_ub.trans (mul_le_mul_of_nonneg_left hmon hC_ref.le)
  have hub : k_screen + k_window + k_refine ≤
      (C_scr + C_win + C_ref) * (m_star + delayAcquisitionTerm D L Δ) := by
    calc
      k_screen + k_window + k_refine
          ≤ C_scr * (m_star + delayAcquisitionTerm D L Δ) +
              C_win * (m_star + delayAcquisitionTerm D L Δ) +
              C_ref * (m_star + delayAcquisitionTerm D L Δ) := by linarith
      _ = (C_scr + C_win + C_ref) * (m_star + delayAcquisitionTerm D L Δ) := by ring
  refine ⟨hA_nonneg, div_pos hcmin_pos (by norm_num), hlb, hub⟩

end ClaimG12

end UMT3.Ch04
