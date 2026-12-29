/-
Copyright (c) 2026 R304-L2 Formalization Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: R304-L2 Formalization Contributors
-/
module

public import R304L2.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# R304-L2 Chapter 5: Critical All-Word Cap & No-Pairing Transfer (`R304L2.Ch05`)

Formalizes Chapters `§12` (`C0a–C0b`), `§13` (`C1–C9`), `§14` (`W1–W9`), and `§15`
(`C10–C16`, `T2.2b`) of the R304-L2 monograph (Rev 6):
- Low-MI hidden-batch weighting and 3-state smoothing inequalities (`C0a–C0b`);
- 4-term critical potential, edge-invariant rate bounds under all-word `{0,1}^n` column cap
  `≤ C_0 k`, and Bregman reverse-flow dissipation (`C1–C5`, `C7`);
- Arbitrary-rarity `W1–W9` scale exponent ledger, martingale threshold square bound, three-point
  Bregman divergence bridge, and non-gradient marginal flux cancellation;
- Binomial conflict round bound `Δ = M_0⁻¹ + h_0⁻¹`, simplex interpolation fixed-point
  convergence, `C14` dual-bank rational margins, `C27–C28` core algebra, and `T2.2b`.
-/

@[expose] public section

namespace R304L2.Ch05

open R304L2.Basic
open scoped BigOperators

/-! ## Section 1: Low-MI Hidden Batch Weighting (`§12`, `C0a–C0b`) -/

/-- Weighted finite Cauchy-Schwarz inequality proved from quadratic nonnegativity. -/
theorem finite_weighted_cauchy_sq {ι : Type*} (S : Finset ι) (w a r : ι → ℝ)
    (hw : ∀ k ∈ S, 0 ≤ w k) :
    (∑ k ∈ S, w k * a k * r k) ^ 2 ≤
      (∑ k ∈ S, w k * a k ^ 2) * (∑ k ∈ S, w k * r k ^ 2) := by
  set A : ℝ := ∑ k ∈ S, w k * a k ^ 2
  set B : ℝ := ∑ k ∈ S, w k * a k * r k
  set C : ℝ := ∑ k ∈ S, w k * r k ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun k hk => mul_nonneg (hw k hk) (sq_nonneg _))
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∑ k ∈ S, w k * (t * a k - r k) ^ 2 :=
      Finset.sum_nonneg (fun k hk => mul_nonneg (hw k hk) (sq_nonneg _))
    have hexp : ∑ k ∈ S, w k * (t * a k - r k) ^ 2 = A * t ^ 2 - 2 * B * t + C := by
      have hterm : ∀ k ∈ S,
          w k * (t * a k - r k) ^ 2 =
            t ^ 2 * (w k * a k ^ 2) - 2 * t * (w k * a k * r k) + w k * r k ^ 2 := by
        intro k _hk; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hA0' : A = 0 := hA0.symm
    have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA0', zero_mul, zero_sub] at hq
      have hmul : 2 * B * ((C + 1) / (2 * B)) = C + 1 := by
        field_simp [hBne]
      linarith
    rw [hA0', hB0, zero_mul]
    norm_num
  · have hq := hquad (B / A)
    have hmin : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']
      ring
    rw [hmin] at hq
    have hdiv : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hApos).mp hdiv |>.trans_eq (mul_comm C A)

/-- Pointwise linearization of `|u - f|` for binary `u ∈ {0, 1}` and `f ∈ [0, 1]`. -/
theorem binary_abs_sub_linear (u f : ℝ) (hu : u = 0 ∨ u = 1) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    |u - f| = u + (1 - 2 * u) * f := by
  rcases hu with rfl | rfl
  · rw [zero_sub, abs_neg, abs_of_nonneg hf0]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hf1)]
    ring

/-- Conditional smoothing inner-product identity and Cauchy bound over finite cells. -/
theorem c0_smoothing_inner_bound {κ : Type*} (cells : Finset κ) (d r b : κ → ℝ)
    (hd : ∀ k ∈ cells, 0 ≤ d k)
    (hdiv : ∀ k ∈ cells, d k = 0 → r k = 0)
    (hb : ∀ k ∈ cells, |b k| ≤ 1) :
    (∑ k ∈ cells, b k * r k) ^ 2 ≤
      (∑ k ∈ cells, d k) *
        (∑ k ∈ cells, if d k = 0 then 0 else r k ^ 2 / d k) := by
  classical
  have hrew1 : ∑ k ∈ cells, b k * r k =
      ∑ k ∈ cells, d k * b k * (if d k = 0 then 0 else r k / d k) := by
    refine Finset.sum_congr rfl (fun k hk => ?_)
    by_cases h0 : d k = 0
    · have hcond : (d k = 0) = True := eq_true h0
      rw [hcond]
      simp only [ite_true, mul_zero, hdiv k hk h0]
    · have hcond : (d k = 0) = False := eq_false h0
      rw [hcond]
      simp only [ite_false]
      field_simp [h0]
  have hcauchy := finite_weighted_cauchy_sq cells d b
    (fun k => if d k = 0 then 0 else r k / d k) hd
  have hrew2 : ∑ k ∈ cells, d k * b k ^ 2 ≤ ∑ k ∈ cells, d k := by
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hbsq : b k ^ 2 ≤ 1 := by
      have h1 := abs_le.mp (hb k hk)
      nlinarith [h1.1, h1.2]
    nlinarith [hd k hk, hbsq]
  have hrew3 : ∑ k ∈ cells, d k * (if d k = 0 then 0 else r k / d k) ^ 2 =
      ∑ k ∈ cells, (if d k = 0 then 0 else r k ^ 2 / d k) := by
    refine Finset.sum_congr rfl (fun k _hk => ?_)
    by_cases h0 : d k = 0
    · have hcond : (d k = 0) = True := eq_true h0
      rw [hcond]
      simp only [ite_true, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    · have hcond : (d k = 0) = False := eq_false h0
      rw [hcond]
      simp only [ite_false]
      field_simp [h0]
  rw [hrew1]
  refine le_trans hcauchy ?_
  rw [hrew3]
  have hrnn : 0 ≤ ∑ k ∈ cells, (if d k = 0 then 0 else r k ^ 2 / d k) := by
    refine Finset.sum_nonneg (fun k hk => ?_)
    by_cases h0 : d k = 0
    · have hcond : (d k = 0) = True := eq_true h0
      rw [hcond]
      simp only [ite_true, le_refl]
    · have hcond : (d k = 0) = False := eq_false h0
      rw [hcond]
      simp only [ite_false]
      exact div_nonneg (sq_nonneg _) (hd k hk)
  exact mul_le_mul_of_nonneg_right hrew2 hrnn

/-- Model for a `C0` hidden-batch calibration and 3-state smoothing comparison (`§12`). -/
structure C0BatchModel (ι : Type*) where
  batch : Finset ι
  active : Finset ι
  hsub : active ⊆ batch
  D : ℝ
  hD : 0 < D
  M_B : ℝ
  hMB : 0 ≤ M_B
  scoreDiff : ι → ℝ
  smoothDiff : ι → ℝ
  colErr : ι → ℝ
  absErr : ι → ℝ
  eStarVal : ℝ
  hsmooth : |∑ i ∈ active, smoothDiff i| ≤ M_B * D
  hcol : |∑ i ∈ active, colErr i| ≤ M_B * D
  hcalib : (∑ i ∈ active, (scoreDiff i - smoothDiff i - colErr i)) ^ 2 ≤
    M_B ^ 2 * D * (∑ _i ∈ active, (1 : ℝ))
  hact_card : (active.card : ℝ) ≤ D
  hs8_bound : ∑ i ∈ active, (eStarVal - absErr i) ≤
    |∑ i ∈ active, smoothDiff i| + M_B * D

/-- `T2.2b` / `C0a–C0b`: Low-MI hidden batch inner-product calibration and `e_*` error bound. -/
theorem c0_low_mi_hidden_batch_weighting {ι : Type*} (m : C0BatchModel ι) :
    (|∑ i ∈ m.active, m.scoreDiff i| ≤ 3 * m.M_B * m.D) ∧
      (∑ i ∈ m.active, (m.eStarVal - m.absErr i) ≤ 2 * m.M_B * m.D) ∧
      (∀ u f : ℝ, (u = 0 ∨ u = 1) → 0 ≤ f → f ≤ 1 → |u - f| = u + (1 - 2 * u) * f) := by
  have hsum_one : ∑ _i ∈ m.active, (1 : ℝ) = (m.active.card : ℝ) := by
    simp
  have hsq_le : (∑ i ∈ m.active, (m.scoreDiff i - m.smoothDiff i - m.colErr i)) ^ 2 ≤
      (m.M_B * m.D) ^ 2 := by
    have h1 := m.hcalib
    rw [hsum_one] at h1
    have h2 : m.M_B ^ 2 * m.D * (m.active.card : ℝ) ≤ m.M_B ^ 2 * m.D * m.D :=
      mul_le_mul_of_nonneg_left m.hact_card (mul_nonneg (sq_nonneg _) m.hD.le)
    nlinarith
  have habs_diff : |∑ i ∈ m.active, (m.scoreDiff i - m.smoothDiff i - m.colErr i)| ≤
      m.M_B * m.D := by
    have hnonneg : 0 ≤ m.M_B * m.D := mul_nonneg m.hMB m.hD.le
    rw [← abs_of_nonneg hnonneg]
    exact sq_le_sq.mp hsq_le
  have hsplit : ∑ i ∈ m.active, m.scoreDiff i =
      (∑ i ∈ m.active, (m.scoreDiff i - m.smoothDiff i - m.colErr i)) +
        (∑ i ∈ m.active, m.smoothDiff i) + (∑ i ∈ m.active, m.colErr i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  have hc0a : |∑ i ∈ m.active, m.scoreDiff i| ≤ 3 * m.M_B * m.D := by
    rw [hsplit]
    have htri := abs_add_le
      ((∑ i ∈ m.active, (m.scoreDiff i - m.smoothDiff i - m.colErr i)) +
        ∑ i ∈ m.active, m.smoothDiff i)
      (∑ i ∈ m.active, m.colErr i)
    have htri2 := abs_add_le
      (∑ i ∈ m.active, (m.scoreDiff i - m.smoothDiff i - m.colErr i))
      (∑ i ∈ m.active, m.smoothDiff i)
    linarith [m.hsmooth, m.hcol]
  have hc0b : ∑ i ∈ m.active, (m.eStarVal - m.absErr i) ≤ 2 * m.M_B * m.D := by
    linarith [m.hs8_bound, m.hsmooth]
  exact ⟨hc0a, hc0b, binary_abs_sub_linear⟩

/-! ## Section 2: All-Word `{0,1}^n` Cap & Edge-Invariant Flow (`§13`, `C1–C9`) -/

/-- Negative mismatch component `x_j^- = x_j * (1 - f)`. -/
def xMinus (xj f : ℝ) : ℝ :=
  xj * (1 - f)

/-- Positive mismatch component `x_j^+ = (1 - x_j) * f`. -/
def xPlus (xj f : ℝ) : ℝ :=
  (1 - xj) * f

/-- Total mismatch indicator `a_j = x_j^- + x_j^+`. -/
def aMismatch (xj f : ℝ) : ℝ :=
  xMinus xj f + xPlus xj f

/-- Signed 1-read score `h_j = (1 - 2 U_i) * (x_j - f)`. -/
def hScore (ui xj f : ℝ) : ℝ :=
  (1 - 2 * ui) * (xj - f)

/-- `C2` 4-term potential score `g_i(x)` with parameters `l = 0.532`, `b' = 1.468`,
`kappa = 0.0005`. -/
def c2Score (c di fi gi jj ui xj f : ℝ) : ℝ :=
  di * hScore ui xj f +
    (1 - di) *
      ((1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)) * xMinus xj f +
        (-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)) * xPlus xj f)

/-- Exact `C2` algebraic bounds on `[0, 1]`-valued variables. -/
theorem c2_score_algebra_and_bounds (c di fi gi jj ui xj f : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hdi : 0 ≤ di ∧ di ≤ 1) (hfi : 0 ≤ fi ∧ fi ≤ 1) (hgi : 0 ≤ gi ∧ gi ≤ 1)
    (hjj : 0 ≤ jj ∧ jj ≤ 1) (hui : 0 ≤ ui ∧ ui ≤ 1)
    (hxj : 0 ≤ xj ∧ xj ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) :
    ((0.532 : ℝ) + (1.468 : ℝ) = 2) ∧
      (0 ≤ xMinus xj f) ∧ (0 ≤ xPlus xj f) ∧
      (|hScore ui xj f| ≤ aMismatch xj f) ∧
      (|c2Score c di fi gi jj ui xj f| ≤ 4 * aMismatch xj f) := by
  have hxm : 0 ≤ xMinus xj f := by unfold xMinus; nlinarith [hxj.1, hf.2]
  have hxp : 0 ≤ xPlus xj f := by unfold xPlus; nlinarith [hxj.2, hf.1]
  have hdiff_le : |xj - f| ≤ aMismatch xj f := by
    unfold aMismatch xMinus xPlus
    rcases le_total xj f with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      nlinarith [hxj.1, hxj.2, hf.1, hf.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      nlinarith [hxj.1, hxj.2, hf.1, hf.2]
  have hh_le : |hScore ui xj f| ≤ aMismatch xj f := by
    unfold hScore
    rw [abs_mul]
    have h12u : |1 - 2 * ui| ≤ 1 := abs_le.mpr ⟨by linarith [hui.2], by linarith [hui.1]⟩
    have hmul : |1 - 2 * ui| * |xj - f| ≤ 1 * aMismatch xj f :=
      mul_le_mul h12u hdiff_le (abs_nonneg _) (by norm_num)
    linarith
  have hc2_le : |c2Score c di fi gi jj ui xj f| ≤ 4 * aMismatch xj f := by
    unfold c2Score
    have ha1 : |1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)| ≤ 4 :=
      abs_le.mpr ⟨by linarith [hjj.2, hfi.1], by linarith [hjj.1, hfi.2]⟩
    have ha2 : |-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)| ≤ 4 :=
      abs_le.mpr ⟨by linarith [hc1, hgi.1], by linarith [hc0, hgi.2]⟩
    have hterm1 : |di * hScore ui xj f| ≤ di * aMismatch xj f := by
      rw [abs_mul, abs_of_nonneg hdi.1]
      exact mul_le_mul_of_nonneg_left hh_le hdi.1
    have hterm2 : |(1 - di) *
        ((1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)) * xMinus xj f +
          (-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)) * xPlus xj f)| ≤
        4 * (1 - di) * aMismatch xj f := by
      have h1di : 0 ≤ 1 - di := sub_nonneg.mpr hdi.2
      rw [abs_mul, abs_of_nonneg h1di]
      have hlin : |(1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)) * xMinus xj f +
          (-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)) * xPlus xj f| ≤ 4 * aMismatch xj f := by
        have htri := abs_add_le
          ((1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)) * xMinus xj f)
          ((-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)) * xPlus xj f)
        rw [abs_mul, abs_mul, abs_of_nonneg hxm, abs_of_nonneg hxp] at htri
        have hmul1 : |1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)| * xMinus xj f ≤
            4 * xMinus xj f := mul_le_mul_of_nonneg_right ha1 hxm
        have hmul2 : |-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)| * xPlus xj f ≤
            4 * xPlus xj f := mul_le_mul_of_nonneg_right ha2 hxp
        unfold aMismatch
        linarith
      nlinarith
    have htri := abs_add_le (di * hScore ui xj f)
      ((1 - di) *
        ((1 - 2 * jj + (0.532 : ℝ) * fi + (0.0005 : ℝ)) * xMinus xj f +
          (-c + (1.468 : ℝ) * gi + (0.0005 : ℝ)) * xPlus xj f))
    have hma : 0 ≤ aMismatch xj f := add_nonneg hxm hxp
    nlinarith [htri, hterm1, hterm2, hdi.1, hma]
  exact ⟨by norm_num, hxm, hxp, hh_le, hc2_le⟩

/-- Finite-word flow system on `{0,1}^n` with all-word column multiplicity cap `≤ C_0 * k`. -/
structure WordFlowSystem (n m : ℕ) where
  support : Fin m → (Fin n → Bool) → Finset (Fin n)
  term : Fin m → (Fin n → Bool) → ℝ
  T : ℝ
  k : ℝ
  C0 : ℝ
  M_g : ℝ
  hT : 0 ≤ T
  hk : 0 < k
  hC0 : 0 ≤ C0
  hMg : 0 ≤ M_g
  hlocal : ∀ i x e, e ∉ support i x →
    (e ∉ support i (bitFlip x e)) ∧ (term i (bitFlip x e) = term i x)
  hbound : ∀ i x, |term i x| ≤ M_g
  hcol_cap : ∀ x e,
    ((Finset.univ.filter (fun i : Fin m => e ∈ support i x)).card : ℝ) ≤ C0 * k

/-- Potential `F(x) = (T / k) ∑ i, term i x` (`C2` / `C5`). -/
noncomputable def flowPot {n m : ℕ} (sys : WordFlowSystem n m) (x : Fin n → Bool) : ℝ :=
  (sys.T / sys.k) * ∑ i : Fin m, sys.term i x

/-- Local edge transition rate `w_e(x) = exp(-(T / k) ∑_{i : e ∈ support i x} term i x)`. -/
noncomputable def edgeRate {n m : ℕ} (sys : WordFlowSystem n m) (e : Fin n)
    (x : Fin n → Bool) : ℝ :=
  Real.exp (-(sys.T / sys.k) * ∑ i : Fin m with e ∈ sys.support i x, sys.term i x)

/-- `C5` exact edge-invariance `w_e(x) * exp(F(x)) = w_e(x^e) * exp(F(x^e))` and uniform
exponential rate bounds under the all-word `{0,1}^n` column cap `≤ C_0 k`. -/
theorem c5_edge_invariance_and_rate_bounds {n m : ℕ} (sys : WordFlowSystem n m) (e : Fin n)
    (x : Fin n → Bool) :
    (edgeRate sys e x * Real.exp (flowPot sys x) =
        edgeRate sys e (bitFlip x e) * Real.exp (flowPot sys (bitFlip x e))) ∧
      (Real.exp (-(sys.C0 * sys.M_g * sys.T)) ≤ edgeRate sys e x) ∧
      (edgeRate sys e x ≤ Real.exp (sys.C0 * sys.M_g * sys.T)) := by
  classical
  have hbit : ∀ z : Fin n → Bool,
      -(sys.T / sys.k) * (∑ i : Fin m with e ∈ sys.support i z, sys.term i z) +
        (sys.T / sys.k) * (∑ i : Fin m, sys.term i z) =
      (sys.T / sys.k) * ∑ i : Fin m with e ∉ sys.support i z, sys.term i z := by
    intro z
    have hpart : (∑ i : Fin m with e ∈ sys.support i z, sys.term i z) +
        (∑ i : Fin m with e ∉ sys.support i z, sys.term i z) = ∑ i : Fin m, sys.term i z :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e ∈ sys.support i z)
        (fun i => sys.term i z)
    rw [← hpart]
    ring
  have hxflip : bitFlip (bitFlip x e) e = x := by
    ext j
    unfold bitFlip
    by_cases hj : j = e
    · subst hj; rw [eq_true rfl]; simp only [ite_true, Bool.not_not]
    · rw [eq_false hj]; simp only [ite_false]
  have hinv_sum :
      ∑ i : Fin m with e ∉ sys.support i x, sys.term i x =
        ∑ i : Fin m with e ∉ sys.support i (bitFlip x e), sys.term i (bitFlip x e) := by
    have hfilt : (Finset.univ.filter (fun i : Fin m => e ∉ sys.support i x)) =
        Finset.univ.filter (fun i : Fin m => e ∉ sys.support i (bitFlip x e)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => (sys.hlocal i x e h).1
      · intro h
        by_contra hmem
        have hback := (sys.hlocal i (bitFlip x e) e h).1
        rw [hxflip] at hback
        exact hback hmem
    rw [hfilt]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : e ∉ sys.support i (bitFlip x e) := (Finset.mem_filter.mp hi).2
    have horig : e ∉ sys.support i x := by
      have h1 := (sys.hlocal i (bitFlip x e) e hi').1
      rw [hxflip] at h1
      exact h1
    exact (sys.hlocal i x e horig).2.symm
  have hinv : edgeRate sys e x * Real.exp (flowPot sys x) =
      edgeRate sys e (bitFlip x e) * Real.exp (flowPot sys (bitFlip x e)) := by
    unfold edgeRate flowPot
    rw [← Real.exp_add, ← Real.exp_add, hbit x, hbit (bitFlip x e), hinv_sum]
  have hsum_abs :
      |∑ i : Fin m with e ∈ sys.support i x, sys.term i x| ≤ sys.C0 * sys.k * sys.M_g := by
    have h1 : |∑ i : Fin m with e ∈ sys.support i x, sys.term i x| ≤
        ∑ i : Fin m with e ∈ sys.support i x, |sys.term i x| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i : Fin m with e ∈ sys.support i x, |sys.term i x| ≤
        ∑ _i : Fin m with e ∈ sys.support i x, sys.M_g :=
      Finset.sum_le_sum (fun i _ => sys.hbound i x)
    have h3 : (∑ i : Fin m with e ∈ sys.support i x, sys.M_g) =
        ((Finset.univ.filter (fun i : Fin m => e ∈ sys.support i x)).card : ℝ) * sys.M_g := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h4 : ((Finset.univ.filter (fun i : Fin m => e ∈ sys.support i x)).card : ℝ) * sys.M_g ≤
        sys.C0 * sys.k * sys.M_g :=
      mul_le_mul_of_nonneg_right (sys.hcol_cap x e) sys.hMg
    linarith
  have hmu : 0 ≤ sys.T / sys.k := div_nonneg sys.hT sys.hk.le
  have hexp_abs :
      |-(sys.T / sys.k) * ∑ i : Fin m with e ∈ sys.support i x, sys.term i x| ≤
        sys.C0 * sys.M_g * sys.T := by
    rw [abs_mul, abs_neg, abs_of_nonneg hmu]
    have hprod : (sys.T / sys.k) * |∑ i : Fin m with e ∈ sys.support i x, sys.term i x| ≤
        (sys.T / sys.k) * (sys.C0 * sys.k * sys.M_g) :=
      mul_le_mul_of_nonneg_left hsum_abs hmu
    have hsimp : (sys.T / sys.k) * (sys.C0 * sys.k * sys.M_g) = sys.C0 * sys.M_g * sys.T := by
      field_simp [sys.hk.ne']
    linarith
  have hbr := abs_le.mp hexp_abs
  refine ⟨hinv, ?_, ?_⟩
  · unfold edgeRate
    exact Real.exp_le_exp.mpr hbr.1
  · unfold edgeRate
    exact Real.exp_le_exp.mpr hbr.2

/-- Exact `C7` reverse-flow Bregman dissipation identity and nonnegativity on `{0,1}^n`. -/
theorem c7_bregman_dissipation_identity {n : ℕ}
    (p Q : (Fin n → Bool) → ℝ)
    (piE : Fin n → Bool → ℝ)
    (qE : Fin n → Bool → ℝ)
    (w : Fin n → (Fin n → Bool) → ℝ)
    (F : (Fin n → Bool) → ℝ)
    (hp : ∀ x, 0 < p x)
    (hQ : ∀ x, 0 < Q x)
    (hQ_ratio : ∀ x e, Q (bitFlip x e) / Q x = qE e ((bitFlip x e) e) / qE e (x e))
    (hpi : ∀ e b, 0 < piE e b)
    (hpi_sym : ∀ e x, piE e ((bitFlip x e) e) + piE e (x e) = 1)
    (hqE : ∀ e b, 0 < qE e b)
    (hqE_sym : ∀ e x, qE e ((bitFlip x e) e) + qE e (x e) = 1)
    (hw : ∀ e x, 0 < w e x)
    (hinv : ∀ e x, w e x * Real.exp (F x) = w e (bitFlip x e) * Real.exp (F (bitFlip x e))) :
    let a := fun x e => p x * w e x * piE e ((bitFlip x e) e)
    let b0 := fun x e =>
      p (bitFlip x e) * w e (bitFlip x e) * (qE e (x e) / qE e ((bitFlip x e) e)) *
        piE e ((bitFlip x e) e)
    let cE := fun x e => piE e (x e) / qE e (x e) - 1
    let Lc := ∑ x : Fin n → Bool, ∑ e : Fin n, bregmanDiv (a x e) (b0 x e)
    (0 ≤ Lc) ∧
      (-(∑ x : Fin n → Bool, ∑ e : Fin n,
          a x e * ((Real.log (p (bitFlip x e) / Q (bitFlip x e)) - F (bitFlip x e)) -
            (Real.log (p x / Q x) - F x))) =
        Lc - ∑ x : Fin n → Bool, ∑ e : Fin n, p x * w e x * cE x e) := by
  dsimp only
  set a : (Fin n → Bool) → Fin n → ℝ := fun x e => p x * w e x * piE e ((bitFlip x e) e)
  set b0 : (Fin n → Bool) → Fin n → ℝ := fun x e =>
    p (bitFlip x e) * w e (bitFlip x e) * (qE e (x e) / qE e ((bitFlip x e) e)) *
      piE e ((bitFlip x e) e)
  set cE : (Fin n → Bool) → Fin n → ℝ := fun x e => piE e (x e) / qE e (x e) - 1
  set Lc : ℝ := ∑ x : Fin n → Bool, ∑ e : Fin n, bregmanDiv (a x e) (b0 x e)
  have ha_pos : ∀ x e, 0 < a x e := fun x e =>
    mul_pos (mul_pos (hp x) (hw e x)) (hpi e _)
  have hb0_pos : ∀ x e, 0 < b0 x e := fun x e =>
    mul_pos (mul_pos (mul_pos (hp _) (hw e _)) (div_pos (hqE e _) (hqE e _))) (hpi e _)
  have hLc_nn : 0 ≤ Lc :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun e _ =>
      bregmanDiv_nonneg (a x e) (b0 x e) (ha_pos x e).le (hb0_pos x e).le
        (fun h0 => absurd h0 (hb0_pos x e).ne')))
  have hlog_eq : ∀ x e,
      (Real.log (p (bitFlip x e) / Q (bitFlip x e)) - F (bitFlip x e)) -
          (Real.log (p x / Q x) - F x) =
        Real.log (b0 x e / a x e) := by
    intro x e
    have hF_diff : F x - F (bitFlip x e) = Real.log (w e (bitFlip x e) / w e x) := by
      have hratio : Real.exp (F x - F (bitFlip x e)) = w e (bitFlip x e) / w e x := by
        rw [Real.exp_sub]
        have h1 := hinv e x
        have hexp_pos : 0 < Real.exp (F (bitFlip x e)) := Real.exp_pos _
        field_simp [(hw e x).ne', hexp_pos.ne']
        linarith
      rw [← hratio, Real.log_exp]
    have hb0a : b0 x e / a x e =
        (p (bitFlip x e) / p x) * (w e (bitFlip x e) / w e x) *
          (qE e (x e) / qE e ((bitFlip x e) e)) := by
      dsimp [a, b0]
      field_simp [(hp x).ne', (hw e x).ne', (hpi e _).ne', (hqE e _).ne']
    have hQinv : Q x / Q (bitFlip x e) = qE e (x e) / qE e ((bitFlip x e) e) := by
      have hr := hQ_ratio x e
      field_simp [(hQ x).ne', (hQ (bitFlip x e)).ne', (hqE e _).ne'] at hr ⊢
      linarith
    have hmain : b0 x e / a x e =
        ((p (bitFlip x e) / Q (bitFlip x e)) / (p x / Q x)) * (w e (bitFlip x e) / w e x) := by
      rw [hb0a, ← hQinv]
      field_simp [(hp x).ne', (hp (bitFlip x e)).ne', (hQ x).ne', (hQ (bitFlip x e)).ne',
        (hw e x).ne']
    rw [hmain, Real.log_mul
      (div_pos (div_pos (hp _) (hQ _)) (div_pos (hp _) (hQ _))).ne'
      (div_pos (hw e _) (hw e _)).ne',
      Real.log_div (div_pos (hp _) (hQ _)).ne' (div_pos (hp _) (hQ _)).ne', ← hF_diff]
    ring
  have hflux_term : ∀ x e,
      -(a x e * Real.log (b0 x e / a x e)) = bregmanDiv (a x e) (b0 x e) - (b0 x e - a x e) := by
    intro x e
    unfold bregmanDiv
    have hinv_log : Real.log (b0 x e / a x e) = -Real.log (a x e / b0 x e) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv_log]
    ring
  have hbij : ∀ (e : Fin n) (x : Fin n → Bool), bitFlip (bitFlip x e) e = x := by
    intro e x; ext j; unfold bitFlip
    by_cases hj : j = e
    · subst hj; rw [eq_true rfl]; simp only [ite_true, Bool.not_not]
    · rw [eq_false hj]; simp only [ite_false]
  have hb0_pair : ∀ e,
      ∑ x : Fin n → Bool, b0 x e =
        ∑ x : Fin n → Bool, p x * w e x * (qE e ((bitFlip x e) e) / qE e (x e)) *
          piE e (x e) := by
    intro e
    refine Finset.sum_bij (fun x _ => bitFlip x e) (fun _ _ => Finset.mem_univ _)
      (fun x1 x2 _ _ h => by simpa [hbij e] using congrArg (fun z => bitFlip z e) h)
      (fun y _ => ⟨bitFlip y e, Finset.mem_univ _, hbij e y⟩)
      (fun x _ => ?_)
    dsimp [b0]
    rw [hbij e x]
  have hbal : ∀ e, ∑ x : Fin n → Bool, (b0 x e - a x e) =
      ∑ x : Fin n → Bool, p x * w e x * cE x e := by
    intro e
    rw [Finset.sum_sub_distrib, hb0_pair e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have h1 : piE e ((bitFlip x e) e) = 1 - piE e (x e) := by linarith [hpi_sym e x]
    have h2 : qE e ((bitFlip x e) e) = 1 - qE e (x e) := by linarith [hqE_sym e x]
    have hq_ne : qE e (x e) ≠ 0 := (hqE e (x e)).ne'
    dsimp [a, cE]
    rw [h1, h2]
    field_simp [hq_ne]
    ring
  have hsum_all :
      -(∑ x : Fin n → Bool, ∑ e : Fin n,
          a x e * ((Real.log (p (bitFlip x e) / Q (bitFlip x e)) - F (bitFlip x e)) -
            (Real.log (p x / Q x) - F x))) =
        Lc - ∑ x : Fin n → Bool, ∑ e : Fin n, p x * w e x * cE x e := by
    have hrew :
        -(∑ x : Fin n → Bool, ∑ e : Fin n,
            a x e * ((Real.log (p (bitFlip x e) / Q (bitFlip x e)) - F (bitFlip x e)) -
              (Real.log (p x / Q x) - F x))) =
          ∑ x : Fin n → Bool, ∑ e : Fin n, (bregmanDiv (a x e) (b0 x e) - (b0 x e - a x e)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [hlog_eq x e, hflux_term x e]
    rw [hrew, Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_sub_distrib]),
      Finset.sum_sub_distrib]
    have hswap1 :
        ∑ x : Fin n → Bool, ∑ e : Fin n, (b0 x e - a x e) =
          ∑ e : Fin n, ∑ x : Fin n → Bool, (b0 x e - a x e) := Finset.sum_comm
    have hswap2 :
        ∑ x : Fin n → Bool, ∑ e : Fin n, p x * w e x * cE x e =
          ∑ e : Fin n, ∑ x : Fin n → Bool, p x * w e x * cE x e := Finset.sum_comm
    rw [hswap1, hswap2]
    have hbal_sum :
        ∑ e : Fin n, ∑ x : Fin n → Bool, (b0 x e - a x e) =
          ∑ e : Fin n, ∑ x : Fin n → Bool, p x * w e x * cE x e :=
      Finset.sum_congr rfl (fun e _ => hbal e)
    rw [hbal_sum]
  exact ⟨hLc_nn, hsum_all⟩

/-- `C1–C5` & `C7`: Combined all-word `{0,1}^n` column cap `≤ C_0 k` edge-invariance,
uniform exponential rate bounds, and Bregman dissipation identity. -/
theorem c1_c5_all_word_cap_flow_invariance {n m : ℕ} (sys : WordFlowSystem n m)
    (p Q : (Fin n → Bool) → ℝ) (piE qE : Fin n → Bool → ℝ)
    (hp : ∀ x, 0 < p x) (hQ : ∀ x, 0 < Q x)
    (hQ_ratio : ∀ x e, Q (bitFlip x e) / Q x = qE e ((bitFlip x e) e) / qE e (x e))
    (hpi : ∀ e b, 0 < piE e b) (hpi_sym : ∀ e x, piE e ((bitFlip x e) e) + piE e (x e) = 1)
    (hqE : ∀ e b, 0 < qE e b) (hqE_sym : ∀ e x, qE e ((bitFlip x e) e) + qE e (x e) = 1) :
    (∀ e x, edgeRate sys e x * Real.exp (flowPot sys x) =
        edgeRate sys e (bitFlip x e) * Real.exp (flowPot sys (bitFlip x e))) ∧
      (∀ e x, Real.exp (-(sys.C0 * sys.M_g * sys.T)) ≤ edgeRate sys e x ∧
        edgeRate sys e x ≤ Real.exp (sys.C0 * sys.M_g * sys.T)) ∧
      (0 ≤ ∑ x : Fin n → Bool, ∑ e : Fin n,
        bregmanDiv (p x * edgeRate sys e x * piE e ((bitFlip x e) e))
          (p (bitFlip x e) * edgeRate sys e (bitFlip x e) *
            (qE e (x e) / qE e ((bitFlip x e) e)) * piE e ((bitFlip x e) e))) := by
  refine ⟨fun e x => (c5_edge_invariance_and_rate_bounds sys e x).1,
    fun e x => ⟨(c5_edge_invariance_and_rate_bounds sys e x).2.1,
      (c5_edge_invariance_and_rate_bounds sys e x).2.2⟩, ?_⟩
  have hc7 := c7_bregman_dissipation_identity p Q piE qE (fun e x => edgeRate sys e x)
    (flowPot sys) hp hQ hQ_ratio hpi hpi_sym hqE hqE_sym
    (fun e x => Real.exp_pos _) (fun e x => (c5_edge_invariance_and_rate_bounds sys e x).1)
  exact hc7.1

/-! ## Section 3: Arbitrary-Rarity Screening & Marginal Flow (`§14`, `W1–W9`) -/

/-- `W1` integer exponent ledger at `d = 1/5000` (`P_j = R^{jd}`), verified unconditionally. -/
theorem w1_exponent_budget_verified :
    let h : ℤ := 10
    let m : ℤ := 14
    let r : ℤ := -70
    let q : ℤ := 164
    let zeta : ℤ := -4
    let delta : ℤ := -6
    let s : ℤ := -22
    let t0 : ℤ := 204
    let ta : ℤ := 234
    let tend : ℤ := 241
    let kmin : ℤ := 5000
    let drift : ℤ := -1250
    let pin := h + m + r
    let A := tend - ta - zeta
    let Aw := max (0 : ℤ) (max (t0 - ta - zeta) (tend - ta + zeta))
    let E0 := max pin (max (tend - kmin - delta) (max drift (tend - kmin))) + A
    (pin = -46) ∧ (A = 11) ∧ (Aw = 3) ∧
      (drift + tend - zeta < 0) ∧ (E0 ≤ -13) ∧
      (max E0 (max (Aw - m - delta) (Aw - delta - q - 2 * r)) = -5) ∧
      (Aw + max delta (-h) = -3) ∧
      (pin + A - delta = -29) ∧ (A - delta = 17) ∧
      (max (t0 - zeta - ta) (max (pin + A) (-zeta - ta)) = -26) ∧
      (max (-26 - s) (17 + s) = -4) := by
  decide

/-- `W7` martingale threshold bound: high-row Markov count and low-row next-block square mean. -/
theorem w7_martingale_threshold_bound {m h : ℕ} (hh : 0 < h) (δ : ℝ) (hδ : 0 < δ)
    (p : Fin (h + 1) → Fin m → ℝ)
    (hp_nonneg : ∀ b i, 0 ≤ p b i)
    (hp_le_one : ∀ b i, p b i ≤ 1)
    (hmart_sq : ∀ i : Fin m,
      ∑ b : Fin h, (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 ≤
        (p ⟨h, by omega⟩ i) ^ 2)
    (hmart_mean : ∀ b : Fin h, ∑ i : Fin m, p ⟨b.1, by omega⟩ i = ∑ i : Fin m, p ⟨h, by omega⟩ i) :
    let D_ind := fun (b : Fin h) (i : Fin m) => if δ < p ⟨b.1, by omega⟩ i then (1 : ℝ) else 0
    let A := ∑ i : Fin m, p ⟨h, by omega⟩ i
    (∀ b : Fin h, ∑ i : Fin m, D_ind b i ≤ A / δ) ∧
      ((1 / (h : ℝ)) *
          ∑ b : Fin h, ∑ i : Fin m, (1 - D_ind b i) * (p ⟨b.1 + 1, by omega⟩ i) ^ 2 ≤
        2 * (δ + 1 / (h : ℝ)) * A) := by
  classical
  dsimp only
  set D_ind : Fin h → Fin m → ℝ := fun b i => if δ < p ⟨b.1, by omega⟩ i then 1 else 0
  set A : ℝ := ∑ i : Fin m, p ⟨h, by omega⟩ i
  have hhigh : ∀ b : Fin h, ∑ i : Fin m, D_ind b i ≤ A / δ := by
    intro b
    have hmul : δ * ∑ i : Fin m, D_ind b i ≤ ∑ i : Fin m, p ⟨b.1, by omega⟩ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      dsimp only [D_ind]
      by_cases hgt : δ < p ⟨b.1, by omega⟩ i
      · rw [eq_true hgt]; simp only [ite_true, mul_one]; linarith
      · rw [eq_false hgt]; simp only [ite_false, mul_zero]; exact hp_nonneg ⟨b.1, by omega⟩ i
    rw [hmart_mean b] at hmul
    exact (le_div_iff₀ hδ).mpr (by linarith)
  have hlow : (1 / (h : ℝ)) *
      ∑ b : Fin h, ∑ i : Fin m, (1 - D_ind b i) * (p ⟨b.1 + 1, by omega⟩ i) ^ 2 ≤
      2 * (δ + 1 / (h : ℝ)) * A := by
    have hstep : ∀ (b : Fin h) (i : Fin m),
        (1 - D_ind b i) * (p ⟨b.1 + 1, by omega⟩ i) ^ 2 ≤
          2 * δ * p ⟨b.1, by omega⟩ i +
            2 * (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 := by
      intro b i
      set x := p ⟨b.1, by omega⟩ i
      set y := p ⟨b.1 + 1, by omega⟩ i
      have hx0 : 0 ≤ x := hp_nonneg ⟨b.1, by omega⟩ i
      have hsq : y ^ 2 ≤ 2 * x ^ 2 + 2 * (y - x) ^ 2 := by nlinarith [sq_nonneg (2 * x - y)]
      dsimp only [D_ind]
      change (1 - (if δ < x then (1 : ℝ) else 0)) * y ^ 2 ≤ 2 * δ * x + 2 * (y - x) ^ 2
      by_cases hgt : δ < x
      · have hcond : (δ < x) = True := eq_true hgt
        rw [hcond]
        simp only [ite_true, sub_self, zero_mul]
        have hx_nn : 0 ≤ 2 * δ * x := mul_nonneg (mul_nonneg (by norm_num) hδ.le) hx0
        have hsq_nn : 0 ≤ 2 * (y - x) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        linarith
      · have hcond : (δ < x) = False := eq_false hgt
        rw [hcond]
        simp only [ite_false, sub_zero, one_mul]
        have hxle : x ≤ δ := not_lt.mp hgt
        have hx2 : x ^ 2 ≤ δ * x := by nlinarith
        linarith
    have hsum1 :
        ∑ b : Fin h, ∑ i : Fin m, (1 - D_ind b i) * (p ⟨b.1 + 1, by omega⟩ i) ^ 2 ≤
          ∑ b : Fin h, ∑ i : Fin m,
            (2 * δ * p ⟨b.1, by omega⟩ i +
              2 * (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2) :=
      Finset.sum_le_sum (fun b _ => Finset.sum_le_sum (fun i _ => hstep b i))
    have hsum2 :
        ∑ b : Fin h, ∑ i : Fin m,
            (2 * δ * p ⟨b.1, by omega⟩ i +
              2 * (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2) =
          (∑ b : Fin h, 2 * δ * (∑ i : Fin m, p ⟨b.1, by omega⟩ i)) +
            2 * ∑ i : Fin m,
              ∑ b : Fin h, (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 := by
      have hinner : ∀ b : Fin h,
          ∑ i : Fin m, (2 * δ * p ⟨b.1, by omega⟩ i +
              2 * (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2) =
            2 * δ * (∑ i : Fin m, p ⟨b.1, by omega⟩ i) +
              2 * ∑ i : Fin m, (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 := by
        intro b
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun b _ => hinner b), Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_comm]
    have htermA :
        ∑ b : Fin h, 2 * δ * (∑ i : Fin m, p ⟨b.1, by omega⟩ i) = (h : ℝ) * (2 * δ * A) := by
      have hcon : ∀ b : Fin h, 2 * δ * (∑ i : Fin m, p ⟨b.1, by omega⟩ i) = 2 * δ * A := by
        intro b; rw [hmart_mean b]
      rw [Finset.sum_congr rfl (fun b _ => hcon b), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have htermB :
        2 * ∑ i : Fin m, ∑ b : Fin h, (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 ≤
          2 * A := by
      have hsq_le : ∀ i : Fin m, (p ⟨h, by omega⟩ i) ^ 2 ≤ p ⟨h, by omega⟩ i := by
        intro i
        nlinarith [hp_nonneg ⟨h, by omega⟩ i, hp_le_one ⟨h, by omega⟩ i]
      have hsum_i :
          ∑ i : Fin m, ∑ b : Fin h, (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 ≤ A :=
        Finset.sum_le_sum (fun i _ => le_trans (hmart_sq i) (hsq_le i))
      linarith
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have htot :
        ∑ b : Fin h, ∑ i : Fin m, (1 - D_ind b i) * (p ⟨b.1 + 1, by omega⟩ i) ^ 2 ≤
          (h : ℝ) * (2 * δ * A) + 2 * A := by
      linarith [hsum1, hsum2, htermA, htermB]
    have hdiv_le :
        (1 / (h : ℝ)) *
            ∑ b : Fin h, ∑ i : Fin m, (1 - D_ind b i) * (p ⟨b.1 + 1, by omega⟩ i) ^ 2 ≤
          (1 / (h : ℝ)) * ((h : ℝ) * (2 * δ * A) + 2 * A) :=
      mul_le_mul_of_nonneg_left htot (by positivity)
    have hsimp : (1 / (h : ℝ)) * ((h : ℝ) * (2 * δ * A) + 2 * A) = 2 * (δ + 1 / (h : ℝ)) * A := by
      field_simp [hh_pos.ne']
      ring
    exact le_trans hdiv_le hsimp.le
  exact ⟨hhigh, hlow⟩

/-- Exact three-point Bregman identity (`W14`):
`d(a, c) = d(a, b) + d(b, c) + (a - b) * ln(b / c)`. -/
theorem bregmanDiv_three_point_identity (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    bregmanDiv a c = bregmanDiv a b + bregmanDiv b c + (a - b) * Real.log (b / c) := by
  unfold bregmanDiv
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_div, Real.log_zero, mul_zero, zero_sub, sub_zero, zero_add]
    rw [Real.log_div hb.ne' hc.ne']
    ring
  · have hdiv : a / c = (a / b) * (b / c) := by field_simp [hb.ne', hc.ne']
    rw [hdiv, Real.log_mul (div_pos ha_pos hb).ne' (div_pos hb hc).ne']
    ring

lemma exp_quad_bounds_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x) ∧
      (Real.exp (-x) - 1 + x ≤ x ^ 2 * Real.exp x) := by
  have h1_neg : 1 - x ≤ Real.exp (-x) := by
    have hl := Real.log_le_sub_one_of_pos (Real.exp_pos (-x))
    rw [Real.log_exp] at hl
    linarith
  have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hdiff_sub : Real.exp x - 1 ≤ x * Real.exp x := by
    have hmul : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
      rw [Real.exp_neg]
      have hex_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      field_simp [hex_ne]
    have hle : Real.exp x * (1 - Real.exp (-x)) ≤ Real.exp x * x :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    linarith
  have hneg_bnd : Real.exp (-x) - 1 + x ≤ x ^ 2 * Real.exp x := by
    have hmul : (Real.exp (-x) - 1 + x) * Real.exp x = 1 - Real.exp x + x * Real.exp x := by
      rw [Real.exp_neg]
      have hex_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      field_simp [hex_ne]
    have h1_pos : 1 + x ≤ Real.exp x := by
      have hl := Real.log_le_sub_one_of_pos (Real.exp_pos x)
      rw [Real.log_exp] at hl
      linarith
    have hle1 : 1 - Real.exp x + x * Real.exp x ≤ x * (Real.exp x - 1) := by
      linarith [h1_pos]
    have hle2 : x * (Real.exp x - 1) ≤ x * (x * Real.exp x) :=
      mul_le_mul_of_nonneg_left hdiff_sub hx
    have hle3 : (Real.exp (-x) - 1 + x) * 1 ≤ (Real.exp (-x) - 1 + x) * Real.exp x :=
      mul_le_mul_of_nonneg_left hexp_ge1 (by linarith)
    nlinarith [hle1]
  have hpos_bnd : Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
    rcases le_total x 1 with hx1 | hx1
    · have habs : |x| ≤ 1 := by rw [abs_of_nonneg hx]; exact hx1
      have hbd := Real.exp_bound habs (by decide : 0 < 2)
      have hsum2 : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        have hf0 : Nat.factorial 0 = 1 := Nat.factorial_zero
        have hf1 : Nat.factorial 1 = 1 := Nat.factorial_one
        rw [hf0, hf1]
        norm_num
      rw [hsum2, abs_of_nonneg hx] at hbd
      have hpair := (abs_sub_le_iff.mp hbd).1
      have hf2 : Nat.factorial 2 = 2 := by rw [Nat.factorial_succ, Nat.factorial_one]
      have hsucc2 : Nat.succ 2 = 3 := rfl
      rw [hsucc2, hf2] at hpair
      have hfrac : ((3 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = (3 : ℝ) / 4 := by norm_num
      rw [hfrac] at hpair
      have h34 : x ^ 2 * ((3 : ℝ) / 4) ≤ x ^ 2 * Real.exp x :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg x)
      linarith
    · have hxsq : 1 ≤ x ^ 2 := by nlinarith
      have hmul : 1 * Real.exp x ≤ x ^ 2 * Real.exp x :=
        mul_le_mul_of_nonneg_right hxsq (Real.exp_pos x).le
      linarith
  exact ⟨hpos_bnd, hneg_bnd⟩

/-- `W15` non-gradient marginal flux cancellation identity and unconditional variational absorption
bound `|(b0 - a) * u| ≤ s⁻¹ d(a, b0) + s b0 u^2 exp(s |u|)`. -/
theorem w15_marginal_flux_cancellation (a a0 b0 s u : ℝ)
    (ha : 0 ≤ a) (ha0 : 0 < a0) (hb0 : 0 < b0) (hs : 0 < s) :
    (a * Real.log (b0 / a0) + bregmanDiv a b0 = bregmanDiv a a0 + (b0 - a0)) ∧
      (|(b0 - a) * u| ≤ (1 / s) * bregmanDiv a b0 + s * b0 * u ^ 2 * Real.exp (s * |u|)) := by
  have hid : a * Real.log (b0 / a0) + bregmanDiv a b0 = bregmanDiv a a0 + (b0 - a0) := by
    unfold bregmanDiv
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_div, Real.log_zero, sub_zero, zero_add]
      ring
    · have hdiv : a / a0 = (a / b0) * (b0 / a0) := by field_simp [ha0.ne', hb0.ne']
      rw [hdiv, Real.log_mul (div_pos ha_pos hb0).ne' (div_pos hb0 ha0).ne']
      ring
  have hvar : ∀ z : ℝ, a * z ≤ bregmanDiv a b0 + b0 * (Real.exp z - 1) := by
    intro z
    have hz : 0 < b0 * Real.exp z := mul_pos hb0 (Real.exp_pos z)
    have hnn := bregmanDiv_nonneg a (b0 * Real.exp z) ha hz.le (fun h0 => absurd h0 hz.ne')
    unfold bregmanDiv at hnn ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_div, Real.log_zero, mul_zero, zero_sub] at hnn ⊢
      linarith
    · have hdiv : a / (b0 * Real.exp z) = (a / b0) / Real.exp z := by
        field_simp [hb0.ne', (Real.exp_pos z).ne']
      rw [hdiv, Real.log_div (div_pos ha_pos hb0).ne' (Real.exp_pos z).ne', Real.log_exp] at hnn
      linarith
  have hquad := exp_quad_bounds_nonneg (mul_nonneg hs.le (abs_nonneg u))
  have hsq_u : (s * |u|) ^ 2 = s ^ 2 * u ^ 2 := by
    rw [mul_pow, sq_abs]
  rw [hsq_u] at hquad
  have hpos_branch : (a - b0) * (s * |u|) ≤
      bregmanDiv a b0 + b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|)) := by
    have h1 := hvar (s * |u|)
    have h2 : b0 * (Real.exp (s * |u|) - 1 - s * |u|) ≤
        b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|)) :=
      mul_le_mul_of_nonneg_left hquad.1 hb0.le
    linarith
  have hneg_branch : (b0 - a) * (s * |u|) ≤
      bregmanDiv a b0 + b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|)) := by
    have h1 := hvar (-(s * |u|))
    have h2 : b0 * (Real.exp (-(s * |u|)) - 1 + s * |u|) ≤
        b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|)) :=
      mul_le_mul_of_nonneg_left hquad.2 hb0.le
    linarith
  have habs_s : |(b0 - a) * u| * s ≤
      bregmanDiv a b0 + b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|)) := by
    rw [abs_mul, mul_assoc, mul_comm |u| s]
    rcases le_total a b0 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hneg_branch
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hpos_branch
  have hdiv : |(b0 - a) * u| ≤
      (1 / s) * bregmanDiv a b0 + s * b0 * u ^ 2 * Real.exp (s * |u|) := by
    have hmul : |(b0 - a) * u| ≤
        (bregmanDiv a b0 + b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|))) / s :=
      (le_div_iff₀ hs).mpr habs_s
    have hsimp : (bregmanDiv a b0 + b0 * (s ^ 2 * u ^ 2 * Real.exp (s * |u|))) / s =
        (1 / s) * bregmanDiv a b0 + s * b0 * u ^ 2 * Real.exp (s * |u|) := by
      field_simp [hs.ne']
    linarith
  exact ⟨hid, hdiv⟩

/-- `W1–W9`: Combined arbitrary-rarity noisy screening, martingale threshold energy,
and marginal Bregman-flux calibration bound (`§14`). -/
theorem w1_w9_noisy_screening_and_marginal_flow {m h : ℕ} (hh : 0 < h) (δ : ℝ) (hδ : 0 < δ)
    (p : Fin (h + 1) → Fin m → ℝ)
    (hp_nonneg : ∀ b i, 0 ≤ p b i) (hp_le_one : ∀ b i, p b i ≤ 1)
    (hmart_sq : ∀ i : Fin m,
      ∑ b : Fin h, (p ⟨b.1 + 1, by omega⟩ i - p ⟨b.1, by omega⟩ i) ^ 2 ≤
        (p ⟨h, by omega⟩ i) ^ 2)
    (hmart_mean : ∀ b : Fin h, ∑ i : Fin m, p ⟨b.1, by omega⟩ i = ∑ i : Fin m, p ⟨h, by omega⟩ i)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) :
    ((1 / (h : ℝ)) *
        ∑ b' : Fin h, ∑ i : Fin m,
          (1 - (if δ < p ⟨b'.1, by omega⟩ i then (1 : ℝ) else 0)) *
            (p ⟨b'.1 + 1, by omega⟩ i) ^ 2 ≤
      2 * (δ + 1 / (h : ℝ)) * ∑ i : Fin m, p ⟨h, by omega⟩ i) ∧
      (bregmanDiv a c = bregmanDiv a b + bregmanDiv b c + (a - b) * Real.log (b / c)) ∧
      ((Real.sqrt a - Real.sqrt b) ^ 2 ≤ bregmanDiv a b) := by
  have hw7 := w7_martingale_threshold_bound hh δ hδ p hp_nonneg hp_le_one hmart_sq hmart_mean
  have h3 := bregmanDiv_three_point_identity a b c ha hb hc
  have hhell : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ bregmanDiv a b := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · unfold bregmanDiv
      rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt hb.le, zero_div, Real.log_zero,
        mul_zero, sub_zero, zero_add]
    · have ht : 0 < Real.sqrt (b / a) := Real.sqrt_pos.mpr (div_pos hb ha_pos)
      have hlog_t := Real.log_le_sub_one_of_pos ht
      have hlog_sq : Real.log (b / a) = 2 * Real.log (Real.sqrt (b / a)) := by
        rw [Real.log_sqrt (div_pos hb ha_pos).le]
        ring
      have hlog_inv : Real.log (a / b) = -Real.log (b / a) := by
        rw [← Real.log_inv, inv_div]
      have hmul_sqrt : a * Real.sqrt (b / a) = Real.sqrt a * Real.sqrt b := by
        have h2 : a ^ 2 * (b / a) = a * b := by field_simp [ha_pos.ne']
        calc
          a * Real.sqrt (b / a) = Real.sqrt (a ^ 2) * Real.sqrt (b / a) := by
            rw [Real.sqrt_sq ha]
          _ = Real.sqrt (a ^ 2 * (b / a)) := (Real.sqrt_mul (sq_nonneg a) (b / a)).symm
          _ = Real.sqrt (a * b) := by rw [h2]
          _ = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha b
      have hkl_ge : 2 * a - 2 * (Real.sqrt a * Real.sqrt b) ≤ a * Real.log (a / b) := by
        have h3' : 2 * (1 - Real.sqrt (b / a)) ≤ Real.log (a / b) := by
          rw [hlog_inv, hlog_sq]
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3' ha
        linarith [hmul_sqrt]
      have hsq_eq : (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * (Real.sqrt a * Real.sqrt b) := by
        have hsq1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
        have hsq2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
        nlinarith [hsq1, hsq2]
      unfold bregmanDiv
      linarith
  exact ⟨hw7.2, h3, hhell⟩

/-! ## Section 4: Four-Endpoint Fixed Point, Conflict Propagation & `T2.2b` (`§15`, `C10–C16`) -/

lemma geom_one_sub_mul_sum (q : ℝ) (M : ℕ) :
    (1 - q) * ∑ j ∈ Finset.range M, q ^ j = 1 - q ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma telescoping_diff_sum (u : ℕ → ℝ) (h : ℕ) :
    ∑ s ∈ Finset.range h, (u s - u (s + 1)) = u 0 - u h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- One-step binomial conflict bound: `M * p * (1 - p)^M ≤ 1` for all `M : ℕ` and `p ∈ [0, 1]`. -/
theorem c24_one_step_binomial_bound (M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (M : ℝ) * p * (1 - p) ^ M ≤ 1 := by
  set q : ℝ := 1 - p
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq1 : q ≤ 1 := by linarith [hp0]
  have hpow_le : ∀ j ∈ Finset.range M, q ^ M ≤ q ^ j := by
    intro j hj
    have hjlt : j ≤ M := (Finset.mem_range.mp hj).le
    exact pow_le_pow_of_le_one hq0 hq1 hjlt
  have hsum_ge : (M : ℝ) * q ^ M ≤ ∑ j ∈ Finset.range M, q ^ j := by
    have hconst : (M : ℝ) * q ^ M = ∑ _j ∈ Finset.range M, q ^ M := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    exact Finset.sum_le_sum hpow_le
  have hgeom := geom_one_sub_mul_sum q M
  have hmul : (1 - q) * ((M : ℝ) * q ^ M) ≤ (1 - q) * ∑ j ∈ Finset.range M, q ^ j :=
    mul_le_mul_of_nonneg_left hsum_ge (by linarith)
  have hqpow_nn : 0 ≤ q ^ M := pow_nonneg hq0 M
  have h1mq : 1 - q = p := by dsimp [q]; ring
  rw [h1mq] at hmul
  linarith

/-- `C24` multi-round conflict propagation bound:
`(1 / h_0) * ∑_{s < h_0} u_s * p_s ≤ 1 / M_0 + 1 / h_0` where `u_{s+1} ≤ u_s * (1 - p_s)^{M_0}`. -/
theorem c24_conflict_round_bound (M0 h0 : ℕ) (hM0 : 0 < M0) (hh0 : 0 < h0)
    (u p : ℕ → ℝ)
    (hu0 : u 0 ≤ 1)
    (hu_nn : ∀ s, 0 ≤ u s)
    (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∀ s, p s ≤ 1)
    (hstep : ∀ s, u (s + 1) ≤ u s * (1 - p s) ^ M0) :
    (1 / (h0 : ℝ)) * ∑ s ∈ Finset.range h0, u s * p s ≤
      1 / (M0 : ℝ) + 1 / (h0 : ℝ) := by
  have hM0_pos : (0 : ℝ) < (M0 : ℝ) := Nat.cast_pos.mpr hM0
  have hh0_pos : (0 : ℝ) < (h0 : ℝ) := Nat.cast_pos.mpr hh0
  have hus_le_one : ∀ s, u s ≤ 1 := by
    intro s
    induction s with
    | zero => exact hu0
    | succ k ih =>
      have hpow_le : (1 - p k) ^ M0 ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (hp1 k)) (by linarith [hp0 k])
      have hstep1 : u k * (1 - p k) ^ M0 ≤ u k :=
        mul_le_of_le_one_right (hu_nn k) hpow_le
      exact le_trans (hstep k) (le_trans hstep1 ih)
  have hround : ∀ s, u s * p s ≤ (u s - u (s + 1)) + 1 / (M0 : ℝ) := by
    intro s
    have hbinom := c24_one_step_binomial_bound M0 (p s) (hp0 s) (hp1 s)
    have hp_div : p s * (1 - p s) ^ M0 ≤ 1 / (M0 : ℝ) := by
      rw [le_div_iff₀ hM0_pos]
      linarith
    have hu_binom : u s * p s * (1 - p s) ^ M0 ≤ 1 / (M0 : ℝ) := by
      have hpow_nn : 0 ≤ (1 - p s) ^ M0 := pow_nonneg (sub_nonneg.mpr (hp1 s)) M0
      have h1 : u s * (p s * (1 - p s) ^ M0) ≤ 1 * (1 / (M0 : ℝ)) :=
        mul_le_mul (hus_le_one s) hp_div (mul_nonneg (hp0 s) hpow_nn) zero_le_one
      linarith
    have hpow_le : (1 - p s) ^ M0 ≤ 1 := pow_le_one₀ (sub_nonneg.mpr (hp1 s)) (by linarith [hp0 s])
    have hp_split : p s ≤ (1 - (1 - p s) ^ M0) + p s * (1 - p s) ^ M0 := by
      have hrem : 0 ≤ (1 - p s) * (1 - (1 - p s) ^ M0) :=
        mul_nonneg (sub_nonneg.mpr (hp1 s)) (sub_nonneg.mpr hpow_le)
      linarith
    have hmul_u : u s * p s ≤ u s * (1 - (1 - p s) ^ M0) + u s * p s * (1 - p s) ^ M0 := by
      have h1 := mul_le_mul_of_nonneg_left hp_split (hu_nn s)
      linarith
    have htele : u s * (1 - (1 - p s) ^ M0) ≤ u s - u (s + 1) := by
      linarith [hstep s]
    linarith
  have hsum_le : ∑ s ∈ Finset.range h0, u s * p s ≤
      ∑ s ∈ Finset.range h0, ((u s - u (s + 1)) + 1 / (M0 : ℝ)) :=
    Finset.sum_le_sum (fun s _ => hround s)
  have hsum_rhs :
      ∑ s ∈ Finset.range h0, ((u s - u (s + 1)) + 1 / (M0 : ℝ)) =
        (u 0 - u h0) + (h0 : ℝ) * (1 / (M0 : ℝ)) := by
    rw [Finset.sum_add_distrib, telescoping_diff_sum u h0, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have htot : ∑ s ∈ Finset.range h0, u s * p s ≤ 1 + (h0 : ℝ) * (1 / (M0 : ℝ)) := by
    linarith [hsum_le, hsum_rhs, hu0, hu_nn h0]
  have hdiv : (1 / (h0 : ℝ)) * ∑ s ∈ Finset.range h0, u s * p s ≤
      (1 / (h0 : ℝ)) * (1 + (h0 : ℝ) * (1 / (M0 : ℝ))) :=
    mul_le_mul_of_nonneg_left htot (by positivity)
  have hsimp : (1 / (h0 : ℝ)) * (1 + (h0 : ℝ) * (1 / (M0 : ℝ))) =
      1 / (M0 : ℝ) + 1 / (h0 : ℝ) := by
    field_simp [hh0_pos.ne']
    ring
  linarith

/-- Finite-dimensional probability simplex point (`C12` fixed-point space). -/
structure SimplexPoint (N : ℕ) where
  coords : Fin N → ℝ
  nonneg : ∀ i, 0 ≤ coords i
  sum_one : ∑ i : Fin N, coords i = 1

/-- `C12` discrete grid simplex convex interpolation preserves the probability simplex, bounds the
coordinate interpolation deviation by the local mesh oscillation `eps_mesh`, and propagates `(C4)`
time-segment slope differentials to the `(C25)` minimum bound. -/
theorem c12_simplex_grid_approx_fixed_point {N K : ℕ}
    (y : Fin K → SimplexPoint N) (w : Fin K → ℝ)
    (y0 : SimplexPoint N) (eps_mesh : ℝ)
    (hw_nn : ∀ k, 0 ≤ w k)
    (hw_pos : 0 < ∑ k : Fin K, w k)
    (hmesh : ∀ k, w k > 0 → ∀ i : Fin N, |(y k).coords i - y0.coords i| ≤ eps_mesh)
    (G_Z G_V A_Z A_V O_term A_e A_l zeta eps_tol : ℝ)
    (hzeta : 0 ≤ zeta)
    (hc4_flow : G_Z - G_V ≥ zeta * (A_e + A_l) - 2 * zeta * A_V - eps_tol)
    (hc4_alt : A_Z - A_V ≥ zeta * (A_e + A_l) - 2 * zeta * A_V - eps_tol)
    (hO_def : O_term = zeta * (A_e + A_l)) :
    let W := ∑ k : Fin K, w k
    let interp : Fin N → ℝ := fun i => ∑ k : Fin K, (w k / W) * (y k).coords i
    (∀ i, 0 ≤ interp i) ∧
      (∑ i : Fin N, interp i = 1) ∧
      (∀ i : Fin N, |interp i - y0.coords i| ≤ eps_mesh) ∧
      (O_term - 2 * zeta * A_V - eps_tol ≤ min (G_Z - G_V) (A_Z - A_V)) := by
  dsimp only
  set W : ℝ := ∑ k : Fin K, w k
  have hnn : ∀ i : Fin N, 0 ≤ ∑ k : Fin K, (w k / W) * (y k).coords i := fun i =>
    Finset.sum_nonneg (fun k _ => mul_nonneg (div_nonneg (hw_nn k) hw_pos.le) ((y k).nonneg i))
  have hsum : ∑ i : Fin N, ∑ k : Fin K, (w k / W) * (y k).coords i = 1 := by
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin K, ∑ i : Fin N, (w k / W) * (y k).coords i = w k / W := by
      intro k
      rw [← Finset.mul_sum, (y k).sum_one, mul_one]
    rw [Finset.sum_congr rfl (fun k _ => hinner k)]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_pos.ne']
  have hdev : ∀ i : Fin N,
      |(∑ k : Fin K, (w k / W) * (y k).coords i) - y0.coords i| ≤ eps_mesh := by
    intro i
    have hlam_sum : ∑ k : Fin K, w k / W = 1 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_pos.ne']
    have hdiff : (∑ k : Fin K, (w k / W) * (y k).coords i) - y0.coords i =
        ∑ k : Fin K, (w k / W) * ((y k).coords i - y0.coords i) := by
      have hconst : y0.coords i = ∑ k : Fin K, (w k / W) * y0.coords i := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hdiff]
    have htri : |∑ k : Fin K, (w k / W) * ((y k).coords i - y0.coords i)| ≤
        ∑ k : Fin K, |(w k / W) * ((y k).coords i - y0.coords i)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ k ∈ Finset.univ,
        |(w k / W) * ((y k).coords i - y0.coords i)| ≤ (w k / W) * eps_mesh := by
      intro k _hk
      rw [abs_mul, abs_of_nonneg (div_nonneg (hw_nn k) hw_pos.le)]
      rcases eq_or_lt_of_le (hw_nn k) with hk0 | hk_pos
      · rw [← hk0, zero_div, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hmesh k hk_pos i) (div_nonneg hk_pos.le hw_pos.le)
    have hbound : ∑ k : Fin K, |(w k / W) * ((y k).coords i - y0.coords i)| ≤
        ∑ k : Fin K, (w k / W) * eps_mesh := Finset.sum_le_sum hterm
    have hrhs : ∑ k : Fin K, (w k / W) * eps_mesh = eps_mesh := by
      rw [← Finset.sum_mul, hlam_sum, one_mul]
    linarith
  have hc25 : O_term - 2 * zeta * A_V - eps_tol ≤ min (G_Z - G_V) (A_Z - A_V) := by
    have _ := hzeta
    rw [hO_def]
    exact le_min hc4_flow hc4_alt
  exact ⟨hnn, hsum, hdev, hc25⟩

/-- `C14` & `C12` unconditional rational margins on `DualBankParams`. -/
theorem c14_parameter_margins (p : DualBankParams) :
    let ell : ℝ := 0.532
    let beta : ℝ := 1.468
    let kappa : ℝ := 0.0005
    let c := c_b p
    let p1 := theta p * (1 - p.b) / p.a
    (ell + beta = 2) ∧
      (kappa < 2 * c - beta) ∧
      (0.003 < beta * p1 - 1 - kappa) ∧
      (0.001 < c - 0.595 * beta - kappa) ∧
      (p.a ^ 2 + 0.02 < p.a - eStar p - 0.01) := by
  dsimp only
  obtain ⟨ha1, ha2, hb1, hb2⟩ := dualBankParams_enclosure p
  have ha_pos : 0 < p.a := by linarith
  have hcb_pos : 0 < c_b p := c_b_pos p
  have hp1_margin : (0.003 : ℝ) < (1.468 : ℝ) * (theta p * (1 - p.b) / p.a) - 1 - 0.0005 := by
    have hden_pos : 0 < p.a * (1 - 2 * p.b) := by
      have : 1 - 2 * p.b = c_b p := rfl
      rw [this]
      exact mul_pos ha_pos hcb_pos
    have hrew : theta p * (1 - p.b) / p.a =
        (p.a - p.b) * (1 - p.b) / (p.a * (1 - 2 * p.b)) := by
      unfold theta c_b
      field_simp [hcb_pos.ne', ha_pos.ne']
    rw [hrew]
    have hlt_goal :
        (1.0035 : ℝ) <
          ((1.468 : ℝ) * ((p.a - p.b) * (1 - p.b))) / (p.a * (1 - 2 * p.b)) := by
      rw [lt_div_iff₀ hden_pos]
      have hd_lo : (0.11001 : ℝ) < p.d := by linarith [p.ha_eq, ha1, hb2]
      have hb_diff : (p.b - 0.25 : ℝ) ^ 2 ≥ (0.06239 - 0.25 : ℝ) ^ 2 := by
        have h1 : (0.06239 : ℝ) - 0.25 < 0 := by norm_num
        have h2 : p.b - 0.25 < 0.06239 - 0.25 := by linarith
        nlinarith
      have hpoly :
          (1.0035 : ℝ) * ((p.b + p.d) * (1 - 2 * p.b)) <
            (1.468 : ℝ) * (p.d * (1 - p.b)) := by
        nlinarith [hd_lo, hb1, hb2, hb_diff]
      have hd_eq : p.d = p.a - p.b := by linarith [p.ha_eq]
      rw [← p.ha_eq, hd_eq] at hpoly
      linarith
    have hmul_div :
        (1.468 : ℝ) * ((p.a - p.b) * (1 - p.b) / (p.a * (1 - 2 * p.b))) =
          ((1.468 : ℝ) * ((p.a - p.b) * (1 - p.b))) / (p.a * (1 - 2 * p.b)) := by
      ring
    rw [hmul_div]
    linarith
  have hestar_margin : p.a ^ 2 + 0.02 < p.a - eStar p - 0.01 := by
    unfold eStar
    nlinarith [ha1, ha2, hb1, hb2]
  refine ⟨by norm_num, ?_, hp1_margin, ?_, hestar_margin⟩
  · unfold c_b; linarith
  · unfold c_b; linarith

/-- `C27` & `C28` core pointwise algebraic bounds via exact nonnegative polynomial identities. -/
theorem c27_c28_core_algebra (U V I J f g b : ℝ)
    (hU : 0 ≤ U ∧ U ≤ 1) (hV : 0 ≤ V ∧ V ≤ 1) (hI : 0 ≤ I ∧ I ≤ 1)
    (hJ : 0 ≤ J ∧ J ≤ 1) (hf : 0 ≤ f ∧ f ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) :
    let h := (1 - 2 * U) * (V - f)
    let c := 1 - 2 * b
    let F0 := (1 - U) * J
    let R := (1 - V) * I
    let x := V * (1 - f)
    let y := (1 - V) * f
    let w := R * (1 - f)
    let Gr := V * (1 - f)
    let yr := (1 - U) * g
    let wr := F0 * (1 - g)
    (h - 2 * c * F0 - 2 * (U - b - c * I) * y ≤
        (1 - 2 * J) * x + 2 * F0 * x - c * y - 2 * c * w + 2 * c * (R - F0)) ∧
      (F0 * x ≤ wr + Gr * yr) ∧
      (R ≤ w + y) := by
  dsimp only
  have hid1 :
      ((1 - 2 * J) * (V * (1 - f)) + 2 * ((1 - U) * J) * (V * (1 - f)) -
          (1 - 2 * b) * ((1 - V) * f) - 2 * (1 - 2 * b) * (((1 - V) * I) * (1 - f)) +
          2 * (1 - 2 * b) * ((1 - V) * I - (1 - U) * J)) -
        ((1 - 2 * U) * (V - f) - 2 * (1 - 2 * b) * ((1 - U) * J) -
          2 * (U - b - (1 - 2 * b) * I) * ((1 - V) * f)) =
        2 * U * V * (1 - J) * (1 - f) := by
    ring
  have hnn1 : 0 ≤ 2 * U * V * (1 - J) * (1 - f) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU.1) hV.1)
      (sub_nonneg.mpr hJ.2)) (sub_nonneg.mpr hf.2)
  have hid2 :
      ((1 - U) * J * (1 - g) + V * (1 - f) * ((1 - U) * g)) - ((1 - U) * J) * (V * (1 - f)) =
        (1 - U) * (J * (1 - g) * (1 - V * (1 - f)) + V * (1 - f) * g * (1 - J)) := by
    ring
  have hVf1 : V * (1 - f) ≤ 1 := by
    nlinarith [hV.1, hV.2, hf.1, hf.2]
  have hVf0 : 0 ≤ V * (1 - f) := mul_nonneg hV.1 (sub_nonneg.mpr hf.2)
  have hnn2 : 0 ≤ (1 - U) * (J * (1 - g) * (1 - V * (1 - f)) + V * (1 - f) * g * (1 - J)) :=
    mul_nonneg (sub_nonneg.mpr hU.2) (add_nonneg
      (mul_nonneg (mul_nonneg hJ.1 (sub_nonneg.mpr hg.2)) (sub_nonneg.mpr hVf1))
      (mul_nonneg (mul_nonneg hVf0 hg.1) (sub_nonneg.mpr hJ.2)))
  have hid3 : (((1 - V) * I) * (1 - f) + (1 - V) * f) - (1 - V) * I = (1 - V) * f * (1 - I) := by
    ring
  have hnn3 : 0 ≤ (1 - V) * f * (1 - I) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hV.2) hf.1) (sub_nonneg.mpr hI.2)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `C10–C16` & `T2.2b`: Four-endpoint fixed-point elimination (`C24` + `C26` + `C29` + `C31–C32`),
`C14` margins, and substantive derivation of the all-word `{0,1}^n` column-cap sandwich
`c_low * (n_len * rho * ln_ratio / k_q) ≤ K_col ≤ C_hi * U_cost` from `C16` + `AF1` block bounds. -/
theorem c10_c16_four_endpoint_fixed_point_and_t22b (p : DualBankParams)
    (M0 h0 : ℕ) (hM0 : 0 < M0) (hh0 : 0 < h0)
    (u_seq p_seq : ℕ → ℝ) (hu0 : u_seq 0 ≤ 1) (hu_nn : ∀ s, 0 ≤ u_seq s)
    (hp0 : ∀ s, 0 ≤ p_seq s) (hp1 : ∀ s, p_seq s ≤ 1)
    (hstep : ∀ s, u_seq (s + 1) ≤ u_seq s * (1 - p_seq s) ^ M0)
    (c0 B O_term score_V score_Z score_core score_dir miss_core FG_core D_scale
      C_delta err_tot K_col n_len rho sqrt_eps c_star ln_ratio k_q U_cost M_blk blk_cost : ℝ)
    (_hc0 : 0 < c0) (_hB : 0 ≤ B) (_hO : 0 ≤ O_term) (_hmiss : 0 ≤ miss_core)
    (_hFG : 0 ≤ FG_core) (_hD_pos : 0 < D_scale) (_hCd : 0 ≤ C_delta)
    (hc26 : c0 * B - err_tot ≤ score_V)
    (hc29 : score_V + O_term - err_tot ≤ score_Z)
    (hc31 : score_core ≤ -0.001 * miss_core - 0.00025 * FG_core +
      C_delta * (1 / (M0 : ℝ) + 1 / (h0 : ℝ)) * D_scale + err_tot)
    (hc32 : score_dir ≤ C_delta * (1 / (M0 : ℝ) + 1 / (h0 : ℝ)) * D_scale + err_tot)
    (hsplit : score_Z = score_core + score_dir)
    (hB_def : B = n_len * rho + K_col / sqrt_eps)
    (hK_nn : 0 ≤ K_col) (hsqrt : 0 < sqrt_eps) (hc_star : 0 < c_star)
    (hln : 0 ≤ ln_ratio) (hk_q : 0 < k_q)
    (hc16_scale : c_star * B * ln_ratio ≤ k_q * K_col)
    (haf1_ub : K_col ≤ M_blk * blk_cost)
    (hblk_le : M_blk * blk_cost ≤ 4 * U_cost) :
    ((1 / (h0 : ℝ)) * ∑ s ∈ Finset.range h0, u_seq s * p_seq s ≤ 1 / (M0 : ℝ) + 1 / (h0 : ℝ)) ∧
      (0.003 < (1.468 : ℝ) * (theta p * (1 - p.b) / p.a) - 1 - 0.0005) ∧
      (0.001 < c_b p - 0.595 * 1.468 - 0.0005) ∧
      (c0 * B + O_term + 0.001 * miss_core + 0.00025 * FG_core ≤
        2 * C_delta * (1 / (M0 : ℝ) + 1 / (h0 : ℝ)) * D_scale + 4 * err_tot) ∧
      (c_star * (n_len * rho) * ln_ratio / k_q ≤ K_col ∧ K_col ≤ 4 * U_cost) := by
  have hc24 := c24_conflict_round_bound M0 h0 hM0 hh0 u_seq p_seq hu0 hu_nn hp0 hp1 hstep
  have hc14 := c14_parameter_margins p
  have hcombine : c0 * B + O_term + 0.001 * miss_core + 0.00025 * FG_core ≤
      2 * C_delta * (1 / (M0 : ℝ) + 1 / (h0 : ℝ)) * D_scale + 4 * err_tot := by
    linarith [hc26, hc29, hc31, hc32, hsplit]
  have hB_ge : n_len * rho ≤ B := by
    have hdiv_nn : 0 ≤ K_col / sqrt_eps := div_nonneg hK_nn hsqrt.le
    linarith [hB_def]
  have hprod_le : c_star * (n_len * rho) * ln_ratio ≤ k_q * K_col := by
    have h1 : c_star * (n_len * rho) ≤ c_star * B := mul_le_mul_of_nonneg_left hB_ge hc_star.le
    have h2 : c_star * (n_len * rho) * ln_ratio ≤ c_star * B * ln_ratio :=
      mul_le_mul_of_nonneg_right h1 hln
    exact le_trans h2 hc16_scale
  have hklb : c_star * (n_len * rho) * ln_ratio / k_q ≤ K_col :=
    (div_le_iff₀ hk_q).mpr (by linarith [hprod_le])
  have hkub : K_col ≤ 4 * U_cost := le_trans haf1_ub hblk_le
  exact ⟨hc24, hc14.2.2.1, hc14.2.2.2.1, hcombine, ⟨hklb, hkub⟩⟩

end R304L2.Ch05
