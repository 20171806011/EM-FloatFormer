import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Stage 8 Math Lab: Shared Kernel Prelude (`Stage8Math.Prelude`)

Reusable, zero-`sorry`, standard-axioms-only algebraic, information-theoretic, and
linear-algebraic building blocks for the EM-FloatFormer Stage 8 theorem clusters
(M8, M9+M5, M6+M7, M1-M4):

1. **Gaussian Variance Reduction & Temporal Decorrelation (M8, M5, M6, M7)**:
   - `gaussGain`, `gaussMMSE`, monotonicity, strict concavity with exact midpoint deficit.
   - `decorrLiveMMSE`, `decorrEffPrec`: exact archival-vs-live phase boundary `rho_*^2`
     and effective precision ceiling `rho^2 / (1 - rho^2)` under temporal decorrelation.
2. **Binary & Finite-Alphabet KL Divergence, Log-Sum, and Pinsker's Inequality (M8, M5, M2, M4)**:
   - `klBin`, `binary_pinsker` for all `p ∈ [0, 1]`, `q ∈ (0, 1)`.
   - `log_sum_ineq`, `klDiv_nonneg`, `tvDist`, `tvDist_eq_pos_part` (Scheffé identity),
     and full finite-alphabet `pinsker_finset`: `2 * (tvDist s P Q)^2 ≤ klDiv s P Q`.
   - `lecam_binary_error_lower`, `lecam_mse_tv_lower`, `lecam_mse_kl_lower`, and
     `all_miss_coupling_lower`.
3. **Fisher Cone, Confound Nullspace, and Minimal Disambiguating Probe (M9, M5, M7)**:
   - Coordinate Euclidean space `Vec d`, `dot`, `normSq`, `cauchy_schwarz_sq`.
   - `nullspace_opposite_update`: observational equivalence in `ker(O)` forces arbitrary
     opposite updates on any non-orthogonal target functional `v`.
   - `identifiable_iff_orth_ker`: exact identifiability criterion.
   - `transfer_cone_weighted_cs`: exact weighted Cauchy-Schwarz transfer-cone risk bound
     for `v = Oᵀ w`, and `kernel_component_risk_floor` for `v_perp ∈ ker(O)`.
   - `minimal_disambiguating_probe_rank`: `k < finrank W` extra linear probes always leave
     a nonzero confound in `W ∩ ker(O_aug)`.
4. **Weighted AM-GM, Exponential Bit-Budget Splitting, and Subgradient KKT Optimality (M8, M6)**:
   - `weighted_am_gm`, `exp_bit_split_lower`, `exp_bit_split_attained`, and
     `exp_bit_split_clamped_opt` for `A * exp(-c1 * b1) + B * exp(-c2 * b2)`.
   - `subgrad_kkt_min_opt` for general water-filling / constrained allocation optimality.
5. **Finite-Encoder Pigeonhole / Packing Fiber Bound (M8, M5, M6, M1-M4)**:
   - `exists_fiber_card_ge_avg` and `pigeonhole_collision_of_card_lt`.
-/

namespace Stage8Math.Prelude

open scoped BigOperators Matrix

/-! ## Section 1: Gaussian Variance Reduction & Temporal Decorrelation -/

/-- Scalar unit-prior Bayesian risk-reduction response `g(s) = s / (1 + s)`. -/
noncomputable def gaussGain (s : ℝ) : ℝ := s / (1 + s)

/-- Posterior Gaussian variance `v / (1 + v * s)` under prior variance `v` and precision `s`. -/
noncomputable def gaussMMSE (v s : ℝ) : ℝ := v / (1 + v * s)

@[simp]
theorem gaussGain_zero : gaussGain 0 = 0 := by
  simp [gaussGain]

theorem gaussGain_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gaussGain s :=
  div_nonneg hs (by linarith)

theorem gaussGain_lt_one {s : ℝ} (hs : 0 ≤ s) : gaussGain s < 1 := by
  unfold gaussGain
  rw [div_lt_one (by linarith)]
  linarith

theorem gaussGain_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    gaussGain s ≤ gaussGain t := by
  unfold gaussGain
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem gaussGain_strictMono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    gaussGain s < gaussGain t := by
  unfold gaussGain
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Exact concavity deficit identity for `gaussGain` on `[0, ∞)`. -/
theorem gaussGain_concave_gap {s1 s2 a : ℝ}
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    gaussGain (a * s1 + (1 - a) * s2) - (a * gaussGain s1 + (1 - a) * gaussGain s2) =
      a * (1 - a) * (s1 - s2) ^ 2 /
        ((1 + a * s1 + (1 - a) * s2) * (1 + s1) * (1 + s2)) := by
  unfold gaussGain
  have h1 : 1 + s1 ≠ 0 := by linarith
  have h2 : 1 + s2 ≠ 0 := by linarith
  have hm : 0 ≤ a * s1 + (1 - a) * s2 := by nlinarith
  have h3 : 1 + (a * s1 + (1 - a) * s2) ≠ 0 := by linarith
  have h4 : 1 + a * s1 + (1 - a) * s2 ≠ 0 := by linarith
  field_simp
  ring

theorem gaussGain_concave {s1 s2 a : ℝ}
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * gaussGain s1 + (1 - a) * gaussGain s2 ≤ gaussGain (a * s1 + (1 - a) * s2) := by
  have hgap := gaussGain_concave_gap hs1 hs2 ha0 ha1
  have hm : 0 ≤ a * s1 + (1 - a) * s2 := by nlinarith
  have hden : 0 < (1 + a * s1 + (1 - a) * s2) * (1 + s1) * (1 + s2) := by
    have ha : 0 < 1 + a * s1 + (1 - a) * s2 := by linarith
    have hb : 0 < 1 + s1 := by linarith
    have hc : 0 < 1 + s2 := by linarith
    positivity
  have hnum : 0 ≤ a * (1 - a) * (s1 - s2) ^ 2 := by
    have h1a : 0 ≤ 1 - a := by linarith
    positivity
  have hnn : 0 ≤ a * (1 - a) * (s1 - s2) ^ 2 /
      ((1 + a * s1 + (1 - a) * s2) * (1 + s1) * (1 + s2)) := div_nonneg hnum hden.le
  linarith

theorem gaussMMSE_eq_sub_gain {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) :
    gaussMMSE v s = v * (1 - gaussGain (v * s)) := by
  unfold gaussMMSE gaussGain
  have hden : 1 + v * s ≠ 0 := by nlinarith
  field_simp
  ring

theorem gaussMMSE_antitone_prec {v s1 s2 : ℝ} (hv : 0 ≤ v) (hs1 : 0 ≤ s1) (h12 : s1 ≤ s2) :
    gaussMMSE v s2 ≤ gaussMMSE v s1 := by
  rw [gaussMMSE_eq_sub_gain hv hs1, gaussMMSE_eq_sub_gain hv (le_trans hs1 h12)]
  have hmul : v * s1 ≤ v * s2 := mul_le_mul_of_nonneg_left h12 hv
  have hgain : gaussGain (v * s1) ≤ gaussGain (v * s2) :=
    gaussGain_mono (mul_nonneg hv hs1) hmul
  nlinarith

/-- MMSE of estimating unit-variance `X_0` from a live noisy measurement of the
decorrelated state `X_1 = rho * X_0 + sqrt(1 - rho^2) * Z` at SNR `lam`. -/
noncomputable def decorrLiveMMSE (rho lam : ℝ) : ℝ :=
  1 - rho ^ 2 * gaussGain lam

/-- Exact phase boundary `rho_*^2 = (1 - dArch) * (1 + lam) / lam` separating archival
lookup (`dArch`) from fresh decorrelated live re-measurement (`decorrLiveMMSE rho lam`). -/
theorem decorr_phase_boundary {rho lam dArch : ℝ} (hlam : 0 < lam) :
    decorrLiveMMSE rho lam < dArch ↔ (1 - dArch) * (1 + lam) / lam < rho ^ 2 := by
  unfold decorrLiveMMSE gaussGain
  have h1lam : 0 < 1 + lam := by linarith
  have hgpos : 0 < lam / (1 + lam) := div_pos hlam h1lam
  constructor
  · intro hlt
    have h1 : 1 - dArch < rho ^ 2 * (lam / (1 + lam)) := by linarith
    have h2 : (1 - dArch) / (lam / (1 + lam)) < rho ^ 2 := (div_lt_iff₀ hgpos).mpr h1
    have heq : (1 - dArch) / (lam / (1 + lam)) = (1 - dArch) * (1 + lam) / lam := by
      field_simp
    rwa [heq] at h2
  · intro hlt
    have heq : (1 - dArch) / (lam / (1 + lam)) = (1 - dArch) * (1 + lam) / lam := by
      field_simp
    have h2 : (1 - dArch) / (lam / (1 + lam)) < rho ^ 2 := by rwa [heq]
    have h1 : 1 - dArch < rho ^ 2 * (lam / (1 + lam)) := (div_lt_iff₀ hgpos).mp h2
    linarith

/-- Irreplaceable-memory floor: if `dArch < 1 - rho^2`, archival lookup strictly beats
live re-measurement at EVERY finite SNR `lam ≥ 0`. -/
theorem decorr_archival_irreplaceable {rho lam dArch : ℝ}
    (hlam : 0 ≤ lam) (hgap : dArch < 1 - rho ^ 2) :
    dArch < decorrLiveMMSE rho lam := by
  unfold decorrLiveMMSE
  have hglt : gaussGain lam ≤ 1 := (gaussGain_lt_one hlam).le
  have hr2 : 0 ≤ rho ^ 2 := sq_nonneg rho
  nlinarith

/-- Effective Fisher precision contributed to `X_0` by a live measurement of SNR `s`
on a temporally decorrelated channel with correlation `rho`. -/
noncomputable def decorrEffPrec (rho s : ℝ) : ℝ :=
  rho ^ 2 * s / (1 + (1 - rho ^ 2) * s)

/-- Effective precision of a decorrelated live measurement is uniformly capped by both
the raw measurement precision `s` and the decorrelation ceiling `rho^2 / (1 - rho^2)`. -/
theorem decorrEffPrec_bounds {rho s : ℝ}
    (hr0 : 0 ≤ rho) (hr1 : rho < 1) (hs : 0 ≤ s) :
    0 ≤ decorrEffPrec rho s ∧
    decorrEffPrec rho s ≤ s ∧
    decorrEffPrec rho s ≤ rho ^ 2 / (1 - rho ^ 2) := by
  have hr2_le : rho ^ 2 < 1 := by nlinarith
  have h1r2 : 0 < 1 - rho ^ 2 := by linarith
  have hden : 0 < 1 + (1 - rho ^ 2) * s := by nlinarith
  unfold decorrEffPrec
  refine ⟨div_nonneg (by positivity) hden.le, ?_, ?_⟩
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg s, mul_nonneg h1r2.le (sq_nonneg s)]
  · rw [div_le_div_iff₀ hden h1r2]
    nlinarith [sq_nonneg rho]

/-- Equivalence between `gaussMMSE 1 (decorrEffPrec rho lam)` and `decorrLiveMMSE rho lam`. -/
theorem gaussMMSE_decorrEffPrec_eq {rho lam : ℝ}
    (hr0 : 0 ≤ rho) (hr1 : rho ≤ 1) (hlam : 0 ≤ lam) :
    gaussMMSE 1 (decorrEffPrec rho lam) = decorrLiveMMSE rho lam := by
  unfold gaussMMSE decorrEffPrec decorrLiveMMSE gaussGain
  have h1r2 : 0 ≤ 1 - rho ^ 2 := by nlinarith
  have hden1 : 1 + (1 - rho ^ 2) * lam ≠ 0 := by nlinarith
  have hden2 : 1 + lam ≠ 0 := by linarith
  have hden3 : 1 + 1 * (rho ^ 2 * lam / (1 + (1 - rho ^ 2) * lam)) ≠ 0 := by
    have hnn : 0 ≤ rho ^ 2 * lam / (1 + (1 - rho ^ 2) * lam) := by positivity
    linarith
  field_simp
  ring

/-! ## Section 2: Binary & Finite-Alphabet KL, Log-Sum, Pinsker, and Le Cam Kernels -/

/-- Binary KL divergence `D_KL(Bern(p) || Bern(q))` in nats. -/
noncomputable def klBin (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

private lemma hasDerivAt_const_sub_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c - t) (-1) x := by
  simpa using (hasDerivAt_id' x).const_sub c

private lemma neg_log_ge_two_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    2 * (1 - q) ^ 2 ≤ -Real.log q := by
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt
  · simp
  · let g : ℝ → ℝ := fun x => -Real.log x - 2 * (1 - x) ^ 2
    have hcont : ContinuousOn g (Set.Icc q 1) := by
      have hlog : ContinuousOn Real.log (Set.Icc q 1) :=
        Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le hq0 hx.1)
      have hpoly : ContinuousOn (fun x : ℝ => 2 * (1 - x) ^ 2) (Set.Icc q 1) :=
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
      exact hlog.neg.sub hpoly
    have hderiv : ∀ x ∈ Set.Ioo q 1,
        HasDerivAt g (-(1 - 2 * x) ^ 2 / x) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans hq0 hx.1
      have h1 : HasDerivAt (fun t => -Real.log t) (-x⁻¹) x :=
        (Real.hasDerivAt_log hx0.ne').neg
      have h2 : HasDerivAt (fun t : ℝ => 2 * (1 - t) ^ 2) (-(4 * (1 - x))) x := by
        have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := hasDerivAt_const_sub_id 1 x
        have hb : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
          ha.pow 2
        have hc := hb.const_mul (2 : ℝ)
        convert hc using 1
        ring
      have hsub := h1.sub h2
      convert hsub using 1
      field_simp [hx0.ne']
      ring
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc q 1)) := by
      rw [interior_Icc]
      exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
    have hnonpos : ∀ x ∈ interior (Set.Icc q 1), deriv g x ≤ 0 := by
      rw [interior_Icc]
      intro x hx
      rw [(hderiv x hx).deriv]
      have hx0 : 0 < x := lt_trans hq0 hx.1
      have hnum : 0 ≤ (1 - 2 * x) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (1 - 2 * x) ^ 2 / x := div_nonneg hnum hx0.le
      have heq : -(1 - 2 * x) ^ 2 / x = -((1 - 2 * x) ^ 2 / x) := by ring
      linarith
    have hanti : AntitoneOn g (Set.Icc q 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc q 1) hcont hdiff hnonpos
    have hle : g 1 ≤ g q := hanti ⟨le_rfl, hq1⟩ ⟨hq1, le_rfl⟩ hq1
    have hg1 : g 1 = 0 := by simp [g]
    dsimp [g] at hle hg1
    linarith

/-- Exact binary Pinsker inequality: `2 * (p - q)^2 ≤ klBin p q` for all `p ∈ [0, 1]`,
`q ∈ (0, 1)`. -/
theorem binary_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ klBin p q := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · -- p = 0
    unfold klBin
    have h1 : 1 - (0 : ℝ) = 1 := by ring
    rw [zero_mul, zero_add, h1, one_mul, one_div, Real.log_inv]
    have h := neg_log_ge_two_sq (q := 1 - q) (by linarith) (by linarith)
    nlinarith
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · -- p = 1
      unfold klBin
      simp only [sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv]
      exact neg_log_ge_two_sq hq0 hq1.le
    · -- 0 < p < 1
      rcases lt_trichotomy q p with hqp | rfl | hpq
      · -- q < p: g is antitone on [q, p]
        let g : ℝ → ℝ := fun x =>
          p * (Real.log p - Real.log x) + (1 - p) * (Real.log (1 - p) - Real.log (1 - x)) -
            2 * (p - x) ^ 2
        have hg_eq : ∀ x ∈ Set.Icc q p, g x = klBin p x - 2 * (p - x) ^ 2 := by
          intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le hq0 hx.1
          have hx1 : x < 1 := lt_of_le_of_lt hx.2 hp_lt1
          dsimp [g, klBin]
          rw [Real.log_div hp_pos.ne' hx0.ne',
            Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - x ≠ 0)]
        have hcont : ContinuousOn g (Set.Icc q p) := by
          have h1 : ContinuousOn Real.log (Set.Icc q p) :=
            Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le hq0 hx.1)
          have h2 : ContinuousOn (fun x => Real.log (1 - x)) (Set.Icc q p) :=
            Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
              fun x hx => ne_of_gt (by linarith [hx.2] : 0 < 1 - x)
          exact ((continuousOn_const.mul (continuousOn_const.sub h1)).add
            (continuousOn_const.mul (continuousOn_const.sub h2))).sub
            (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
        have hderiv : ∀ x ∈ Set.Ioo q p,
            HasDerivAt g ((x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
          intro x hx
          have hx0 : 0 < x := lt_trans hq0 hx.1
          have hx1 : x < 1 := lt_trans hx.2 hp_lt1
          have h1x : 0 < 1 - x := by linarith
          have hd1 : HasDerivAt (fun t => p * (Real.log p - Real.log t)) (-(p / x)) x := by
            have h := ((hasDerivAt_const x (Real.log p)).sub (Real.hasDerivAt_log hx0.ne')).const_mul p
            convert h using 1
            field_simp [hx0.ne']
            ring
          have hd2 : HasDerivAt (fun t => (1 - p) * (Real.log (1 - p) - Real.log (1 - t)))
              ((1 - p) / (1 - x)) x := by
            have hinner : HasDerivAt (fun t => 1 - t) (-1) x := hasDerivAt_const_sub_id 1 x
            have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
              (Real.hasDerivAt_log h1x.ne').comp x hinner
            have h := ((hasDerivAt_const x (Real.log (1 - p))).sub hlog).const_mul (1 - p)
            convert h using 1
            field_simp [h1x.ne']
            ring
          have hd3 : HasDerivAt (fun t => 2 * (p - t) ^ 2) (-(4 * (p - x))) x := by
            have ha : HasDerivAt (fun t => p - t) (-1) x := hasDerivAt_const_sub_id p x
            have hb := (ha.pow 2).const_mul (2 : ℝ)
            convert hb using 1
            ring
          have htot := (hd1.add hd2).sub hd3
          convert htot using 1
          field_simp [hx0.ne', h1x.ne']
          ring
        have hdiff : DifferentiableOn ℝ g (interior (Set.Icc q p)) := by
          rw [interior_Icc]
          exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
        have hnonpos : ∀ x ∈ interior (Set.Icc q p), deriv g x ≤ 0 := by
          rw [interior_Icc]
          intro x hx
          rw [(hderiv x hx).deriv]
          have hx0 : 0 < x := lt_trans hq0 hx.1
          have h1x : 0 < 1 - x := by linarith [hx.2]
          have hxp : x - p ≤ 0 := by linarith [hx.2]
          have hden : 0 < x * (1 - x) := mul_pos hx0 h1x
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hxp (sq_nonneg _)) hden.le
        have hanti : AntitoneOn g (Set.Icc q p) :=
          antitoneOn_of_deriv_nonpos (convex_Icc q p) hcont hdiff hnonpos
        have hle : g p ≤ g q := hanti ⟨le_rfl, hqp.le⟩ ⟨hqp.le, le_rfl⟩ hqp.le
        have hgp : g p = 0 := by simp [g]
        rw [hg_eq q ⟨le_rfl, hqp.le⟩, hgp] at hle
        linarith
      · -- q = p
        unfold klBin
        rw [div_self hq0.ne', div_self (by linarith : 1 - q ≠ 0)]
        simp
      · -- p < q: g is monotone on [p, q]
        let g : ℝ → ℝ := fun x =>
          p * (Real.log p - Real.log x) + (1 - p) * (Real.log (1 - p) - Real.log (1 - x)) -
            2 * (p - x) ^ 2
        have hg_eq : ∀ x ∈ Set.Icc p q, g x = klBin p x - 2 * (p - x) ^ 2 := by
          intro x hx
          have hx0 : 0 < x := lt_of_lt_of_le hp_pos hx.1
          have hx1 : x < 1 := lt_of_le_of_lt hx.2 hq1
          dsimp [g, klBin]
          rw [Real.log_div hp_pos.ne' hx0.ne',
            Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - x ≠ 0)]
        have hcont : ContinuousOn g (Set.Icc p q) := by
          have h1 : ContinuousOn Real.log (Set.Icc p q) :=
            Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le hp_pos hx.1)
          have h2 : ContinuousOn (fun x => Real.log (1 - x)) (Set.Icc p q) :=
            Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
              fun x hx => ne_of_gt (by linarith [hx.2] : 0 < 1 - x)
          exact ((continuousOn_const.mul (continuousOn_const.sub h1)).add
            (continuousOn_const.mul (continuousOn_const.sub h2))).sub
            (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
        have hderiv : ∀ x ∈ Set.Ioo p q,
            HasDerivAt g ((x - p) * (1 - 2 * x) ^ 2 / (x * (1 - x))) x := by
          intro x hx
          have hx0 : 0 < x := lt_trans hp_pos hx.1
          have hx1 : x < 1 := lt_trans hx.2 hq1
          have h1x : 0 < 1 - x := by linarith
          have hd1 : HasDerivAt (fun t => p * (Real.log p - Real.log t)) (-(p / x)) x := by
            have h := ((hasDerivAt_const x (Real.log p)).sub (Real.hasDerivAt_log hx0.ne')).const_mul p
            convert h using 1
            field_simp [hx0.ne']
            ring
          have hd2 : HasDerivAt (fun t => (1 - p) * (Real.log (1 - p) - Real.log (1 - t)))
              ((1 - p) / (1 - x)) x := by
            have hinner : HasDerivAt (fun t => 1 - t) (-1) x := hasDerivAt_const_sub_id 1 x
            have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
              (Real.hasDerivAt_log h1x.ne').comp x hinner
            have h := ((hasDerivAt_const x (Real.log (1 - p))).sub hlog).const_mul (1 - p)
            convert h using 1
            field_simp [h1x.ne']
            ring
          have hd3 : HasDerivAt (fun t => 2 * (p - t) ^ 2) (-(4 * (p - x))) x := by
            have ha : HasDerivAt (fun t => p - t) (-1) x := hasDerivAt_const_sub_id p x
            have hb := (ha.pow 2).const_mul (2 : ℝ)
            convert hb using 1
            ring
          have htot := (hd1.add hd2).sub hd3
          convert htot using 1
          field_simp [hx0.ne', h1x.ne']
          ring
        have hdiff : DifferentiableOn ℝ g (interior (Set.Icc p q)) := by
          rw [interior_Icc]
          exact fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt
        have hnonneg : ∀ x ∈ interior (Set.Icc p q), 0 ≤ deriv g x := by
          rw [interior_Icc]
          intro x hx
          rw [(hderiv x hx).deriv]
          have hx0 : 0 < x := lt_trans hp_pos hx.1
          have h1x : 0 < 1 - x := by linarith [hx.2]
          have hxp : 0 ≤ x - p := by linarith [hx.1]
          have hden : 0 < x * (1 - x) := mul_pos hx0 h1x
          exact div_nonneg (mul_nonneg hxp (sq_nonneg _)) hden.le
        have hmono : MonotoneOn g (Set.Icc p q) :=
          monotoneOn_of_deriv_nonneg (convex_Icc p q) hcont hdiff hnonneg
        have hle : g p ≤ g q := hmono ⟨le_rfl, hpq.le⟩ ⟨hpq.le, le_rfl⟩ hpq.le
        have hgp : g p = 0 := by simp [g]
        rw [hg_eq q ⟨hpq.le, le_rfl⟩, hgp] at hle
        linarith

/-- Finite-alphabet log-sum inequality (convention `0 * log 0 = 0`). -/
theorem log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 < b i) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) * Real.log ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.log (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi => by
      have h := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm i hi
      exact h
    rw [← hA0, zero_mul]
    have hsum0 : ∑ i ∈ s, a i * Real.log (a i / b i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, zero_mul]
    rw [hsum0]
  · have hterm : ∀ i ∈ s,
        a i - (A / B) * b i ≤ a i * Real.log (a i / b i) - a i * Real.log (A / B) := by
      intro i hi
      have hai := ha i hi
      have hbi := hb i hi
      rcases eq_or_lt_of_le hai with hai0 | hai_pos
      · rw [← hai0, zero_mul, zero_mul, sub_self, zero_sub]
        have : 0 ≤ (A / B) * b i := by positivity
        linarith
      · have hratio_pos : 0 < (A * b i) / (B * a i) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hlog hai_pos.le
        have hlog_eq : Real.log ((A * b i) / (B * a i)) =
            Real.log (A / B) - Real.log (a i / b i) := by
          have h1 : (A * b i) / (B * a i) = (A / B) / (a i / b i) := by
            field_simp [hB.ne', hbi.ne', hai_pos.ne']
          rw [h1, Real.log_div (div_pos hA_pos hB).ne' (div_pos hai_pos hbi).ne']
        have halg : a i * ((A * b i) / (B * a i) - 1) = (A / B) * b i - a i := by
          field_simp [hB.ne', hai_pos.ne']
        rw [hlog_eq, halg] at hmul
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hAB : (A / B) * B = A := div_mul_cancel₀ A hB.ne'
    change A - (A / B) * B ≤ (∑ i ∈ s, a i * Real.log (a i / b i)) - A * Real.log (A / B) at hsum
    linarith

/-- Finite-alphabet KL divergence `∑_{i ∈ s} P i * log (P i / Q i)` in nats. -/
noncomputable def klDiv {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, P i * Real.log (P i / Q i)

/-- Finite-alphabet total variation distance `(1/2) * ∑_{i ∈ s} |P i - Q i|`. -/
noncomputable def tvDist {ι : Type*} (s : Finset ι) (P Q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ s, |P i - Q i|

/-- Gibbs' inequality: `0 ≤ klDiv s P Q` for probability distributions with `Q > 0`. -/
theorem klDiv_nonneg {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    0 ≤ klDiv s P Q := by
  have h := log_sum_ineq s P Q hP hQ (by linarith)
  rw [hsumP, hsumQ, div_one, Real.log_one, mul_zero] at h
  exact h

/-- Scheffé's identity: `tvDist s P Q = ∑_{P i ≥ Q i} (P i - Q i)`. -/
theorem tvDist_eq_pos_part {ι : Type*} [DecidableEq ι] (s : Finset ι) (P Q : ι → ℝ)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    tvDist s P Q = ∑ i ∈ s.filter (fun i => Q i ≤ P i), (P i - Q i) := by
  classical
  let sp := s.filter (fun i => Q i ≤ P i)
  let sm := s.filter (fun i => ¬(Q i ≤ P i))
  have hsplit_abs :
      ∑ i ∈ s, |P i - Q i| =
        (∑ i ∈ sp, |P i - Q i|) + (∑ i ∈ sm, |P i - Q i|) :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => Q i ≤ P i) (fun i => |P i - Q i|)).symm
  have hsplit_diff :
      ∑ i ∈ s, (P i - Q i) =
        (∑ i ∈ sp, (P i - Q i)) + (∑ i ∈ sm, (P i - Q i)) :=
    (Finset.sum_filter_add_sum_filter_not s (fun i => Q i ≤ P i) (fun i => P i - Q i)).symm
  have hdiff0 : ∑ i ∈ s, (P i - Q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsumP, hsumQ, sub_self]
  have hsp : ∑ i ∈ sp, |P i - Q i| = ∑ i ∈ sp, (P i - Q i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : Q i ≤ P i := (Finset.mem_filter.mp hi).2
    exact abs_of_nonneg (by linarith)
  have hsm : ∑ i ∈ sm, |P i - Q i| = -(∑ i ∈ sm, (P i - Q i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : P i < Q i := lt_of_not_ge (Finset.mem_filter.mp hi).2
    exact abs_of_neg (by linarith)
  unfold tvDist
  rw [hsplit_abs, hsp, hsm]
  linarith

/-- Pointwise overlap identity: `∑ min(P i, Q i) = 1 - tvDist s P Q`. -/
theorem sum_min_eq_one_sub_tvDist {ι : Type*} (s : Finset ι) (P Q : ι → ℝ)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    ∑ i ∈ s, min (P i) (Q i) = 1 - tvDist s P Q := by
  have hpt : ∀ i ∈ s, min (P i) (Q i) = (P i + Q i - |P i - Q i|) / 2 := fun i _ => by
    rcases le_total (P i) (Q i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      ring
  rw [Finset.sum_congr rfl hpt]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsumP, hsumQ]
  unfold tvDist
  ring

/-- Full finite-alphabet Pinsker's inequality: `2 * (tvDist s P Q)^2 ≤ klDiv s P Q`. -/
theorem pinsker_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    2 * (tvDist s P Q) ^ 2 ≤ klDiv s P Q := by
  classical
  let sp := s.filter (fun i => Q i ≤ P i)
  let sm := s.filter (fun i => ¬(Q i ≤ P i))
  set p := ∑ i ∈ sp, P i
  set q := ∑ i ∈ sp, Q i
  have hP_split : p + ∑ i ∈ sm, P i = 1 := by
    rw [← hsumP]
    exact Finset.sum_filter_add_sum_filter_not s (fun i => Q i ≤ P i) P
  have hQ_split : q + ∑ i ∈ sm, Q i = 1 := by
    rw [← hsumQ]
    exact Finset.sum_filter_add_sum_filter_not s (fun i => Q i ≤ P i) Q
  have htv : tvDist s P Q = p - q := by
    rw [tvDist_eq_pos_part s P Q hsumP hsumQ, Finset.sum_sub_distrib]
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun i hi => hP i (Finset.mem_filter.mp hi).1
  have hp_rem0 : 0 ≤ ∑ i ∈ sm, P i := Finset.sum_nonneg fun i hi => hP i (Finset.mem_filter.mp hi).1
  have hp1 : p ≤ 1 := by linarith
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i hi => (hQ i (Finset.mem_filter.mp hi).1).le
  have hq_rem0 : 0 ≤ ∑ i ∈ sm, Q i :=
    Finset.sum_nonneg fun i hi => (hQ i (Finset.mem_filter.mp hi).1).le
  have hq1 : q ≤ 1 := by linarith
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hsp_empty : sp = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hQi : 0 < Q i := hQ i (Finset.mem_filter.mp hi).1
      have hle : Q i ≤ q := Finset.single_le_sum
        (fun j hj => (hQ j (Finset.mem_filter.mp hj).1).le) hi
      linarith
    have hp_zero : p = 0 := by simp [p, hsp_empty]
    rw [htv, hp_zero, ← hq_zero]
    have hnn := klDiv_nonneg s P Q hP hQ hsumP hsumQ
    linarith [show (2 : ℝ) * (0 - 0) ^ 2 = 0 by ring]
  · rcases eq_or_lt_of_le hq1 with hq_one | hq_lt1
    · have hsm_empty : sm = ∅ := by
        by_contra hne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hQi : 0 < Q i := hQ i (Finset.mem_filter.mp hi).1
        have hle : Q i ≤ ∑ j ∈ sm, Q j := Finset.single_le_sum
          (fun j hj => (hQ j (Finset.mem_filter.mp hj).1).le) hi
        linarith
      have hp_rem_zero : ∑ i ∈ sm, P i = 0 := by simp [sm, hsm_empty]
      have hp_one : p = 1 := by linarith
      rw [htv, hp_one, hq_one]
      have hnn := klDiv_nonneg s P Q hP hQ hsumP hsumQ
      linarith [show (2 : ℝ) * (1 - 1) ^ 2 = 0 by ring]
    · have hkl_split : klDiv s P Q = klDiv sp P Q + klDiv sm P Q := by
        unfold klDiv
        exact (Finset.sum_filter_add_sum_filter_not s (fun i => Q i ≤ P i)
          (fun i => P i * Real.log (P i / Q i))).symm
      have hls1 : p * Real.log (p / q) ≤ klDiv sp P Q :=
        log_sum_ineq sp P Q
          (fun i hi => hP i (Finset.mem_filter.mp hi).1)
          (fun i hi => hQ i (Finset.mem_filter.mp hi).1) hq_pos
      have hls2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ klDiv sm P Q := by
        have hp_rem_eq : ∑ i ∈ sm, P i = 1 - p := by linarith
        have hq_rem_eq : ∑ i ∈ sm, Q i = 1 - q := by linarith
        have h := log_sum_ineq sm P Q
          (fun i hi => hP i (Finset.mem_filter.mp hi).1)
          (fun i hi => hQ i (Finset.mem_filter.mp hi).1) (by linarith)
        rwa [hp_rem_eq, hq_rem_eq] at h
      have hbp := binary_pinsker hp0 hp1 hq_pos hq_lt1
      unfold klBin at hbp
      rw [htv, hkl_split]
      linarith

/-- Square-root form of Pinsker's inequality: `tvDist s P Q ≤ sqrt (klDiv s P Q / 2)`. -/
theorem tvDist_le_sqrt_half_klDiv {ι : Type*} [DecidableEq ι] (s : Finset ι) (P Q : ι → ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    tvDist s P Q ≤ Real.sqrt (klDiv s P Q / 2) := by
  have hpin := pinsker_finset s P Q hP hQ hsumP hsumQ
  have htv_nn : 0 ≤ tvDist s P Q := by
    unfold tvDist
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hsq : (tvDist s P Q) ^ 2 ≤ klDiv s P Q / 2 := by linarith
  calc tvDist s P Q = Real.sqrt ((tvDist s P Q) ^ 2) := (Real.sqrt_sq htv_nn).symm
    _ ≤ Real.sqrt (klDiv s P Q / 2) := Real.sqrt_le_sqrt hsq

/-- Le Cam binary test error floor: for any randomized test `φ : ι → [0, 1]`,
`E_P[1 - φ] + E_Q[φ] ≥ 1 - tvDist s P Q`. -/
theorem lecam_binary_error_lower {ι : Type*} (s : Finset ι) (P Q phi : ι → ℝ)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1)
    (hphi : ∀ i ∈ s, 0 ≤ phi i ∧ phi i ≤ 1) :
    1 - tvDist s P Q ≤ (∑ i ∈ s, P i * (1 - phi i)) + (∑ i ∈ s, Q i * phi i) := by
  rw [← sum_min_eq_one_sub_tvDist s P Q hsumP hsumQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h0 := (hphi i hi).1
  have h1 := (hphi i hi).2
  have hm1 : min (P i) (Q i) ≤ P i := min_le_left _ _
  have hm2 : min (P i) (Q i) ≤ Q i := min_le_right _ _
  have h1p : 0 ≤ 1 - phi i := by linarith
  nlinarith

/-- Parallelogram midpoint squared-error identity:
`(g - t1)^2 + (g - t2)^2 ≥ (t1 - t2)^2 / 2`. -/
theorem sq_add_sq_ge_half_sub_sq (g t1 t2 : ℝ) :
    (t1 - t2) ^ 2 / 2 ≤ (g - t1) ^ 2 + (g - t2) ^ 2 := by
  nlinarith [sq_nonneg (2 * g - t1 - t2)]

/-- Le Cam TV-based MSE lower bound for shared-action / two-hypothesis estimation:
`(1/2)(E_P[(g - t1)^2] + E_Q[(g - t2)^2]) ≥ (t1 - t2)^2 / 4 * (1 - tvDist s P Q)`. -/
theorem lecam_mse_tv_lower {ι : Type*} (s : Finset ι) (P Q g : ι → ℝ) (t1 t2 : ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 ≤ Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    (t1 - t2) ^ 2 / 4 * (1 - tvDist s P Q) ≤
      (1 / 2 : ℝ) * ((∑ i ∈ s, P i * (g i - t1) ^ 2) + (∑ i ∈ s, Q i * (g i - t2) ^ 2)) := by
  rw [← sum_min_eq_one_sub_tvDist s P Q hsumP hsumQ, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hmin_nn : 0 ≤ min (P i) (Q i) := le_min (hP i hi) (hQ i hi)
  have hm1 : min (P i) (Q i) ≤ P i := min_le_left _ _
  have hm2 : min (P i) (Q i) ≤ Q i := min_le_right _ _
  have hsq := sq_add_sq_ge_half_sub_sq (g i) t1 t2
  have h1 : min (P i) (Q i) * ((g i - t1) ^ 2 + (g i - t2) ^ 2) ≤
      P i * (g i - t1) ^ 2 + Q i * (g i - t2) ^ 2 := by
    nlinarith [sq_nonneg (g i - t1), sq_nonneg (g i - t2)]
  have h2 : (t1 - t2) ^ 2 / 2 * min (P i) (Q i) ≤
      min (P i) (Q i) * ((g i - t1) ^ 2 + (g i - t2) ^ 2) := by
    nlinarith
  linarith

/-- Le Cam KL-based MSE lower bound combining `lecam_mse_tv_lower` and `pinsker_finset`. -/
theorem lecam_mse_kl_lower {ι : Type*} [DecidableEq ι] (s : Finset ι) (P Q g : ι → ℝ) (t1 t2 : ℝ)
    (hP : ∀ i ∈ s, 0 ≤ P i) (hQ : ∀ i ∈ s, 0 < Q i)
    (hsumP : ∑ i ∈ s, P i = 1) (hsumQ : ∑ i ∈ s, Q i = 1) :
    (t1 - t2) ^ 2 / 4 * (1 - Real.sqrt (klDiv s P Q / 2)) ≤
      (1 / 2 : ℝ) * ((∑ i ∈ s, P i * (g i - t1) ^ 2) + (∑ i ∈ s, Q i * (g i - t2) ^ 2)) := by
  have htv := lecam_mse_tv_lower s P Q g t1 t2 hP (fun i hi => (hQ i hi).le) hsumP hsumQ
  have hpin := tvDist_le_sqrt_half_klDiv s P Q hP hQ hsumP hsumQ
  have hsq_nn : 0 ≤ (t1 - t2) ^ 2 / 4 := by positivity
  have hmono : (t1 - t2) ^ 2 / 4 * (1 - Real.sqrt (klDiv s P Q / 2)) ≤
      (t1 - t2) ^ 2 / 4 * (1 - tvDist s P Q) :=
    mul_le_mul_of_nonneg_left (by linarith) hsq_nn
  exact le_trans hmono htv

/-- Abstract M8 all-miss coupling inequality: if `err + pHit + tv ≥ 1/2` and
`2 * tv^2 ≤ info / M`, then `err + pHit + sqrt (info / (2 * M)) ≥ 1/2`. -/
theorem all_miss_coupling_lower {err pHit tv info M : ℝ}
    (hM : 0 < M) (htv_nn : 0 ≤ tv) (hpin : 2 * tv ^ 2 ≤ info / M)
    (hcouple : 1 / 2 ≤ err + pHit + tv) :
    1 / 2 ≤ err + pHit + Real.sqrt (info / (2 * M)) := by
  have hsq : tv ^ 2 ≤ info / (2 * M) := by
    have heq : info / M / 2 = info / (2 * M) := by field_simp [hM.ne']
    linarith
  have htv_le : tv ≤ Real.sqrt (info / (2 * M)) := by
    calc tv = Real.sqrt (tv ^ 2) := (Real.sqrt_sq htv_nn).symm
      _ ≤ Real.sqrt (info / (2 * M)) := Real.sqrt_le_sqrt hsq
  linarith

/-! ## Section 3: Fisher Cone, Confound Nullspace, and Minimal Disambiguating Probe (M9) -/

/-- Explicit Euclidean coordinate vector space `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Euclidean inner product on `Vec d`. -/
def dot {d : ℕ} (u v : Vec d) : ℝ := ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm on `Vec d`. -/
def normSq {d : ℕ} (u : Vec d) : ℝ := dot u u

lemma dot_comm {d : ℕ} (u v : Vec d) : dot u v = dot v u := by
  simp only [dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm (u i) (v i)

lemma dot_add_left {d : ℕ} (u v w : Vec d) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {d : ℕ} (u v w : Vec d) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_sub_left {d : ℕ} (u v w : Vec d) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {d : ℕ} (u v w : Vec d) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma dot_smul_left {d : ℕ} (c : ℝ) (u v : Vec d) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {d : ℕ} (c : ℝ) (u v : Vec d) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma normSq_nonneg {d : ℕ} (u : Vec d) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma normSq_add {d : ℕ} (u v : Vec d) :
    normSq (u + v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u]
  ring

lemma normSq_smul {d : ℕ} (c : ℝ) (u : Vec d) : normSq (c • u) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

/-- Cauchy-Schwarz inequality on `Vec d`: `(dot u v)^2 ≤ normSq u * normSq v`. -/
theorem cauchy_schwarz_sq {d : ℕ} (u v : Vec d) :
    (dot u v) ^ 2 ≤ normSq u * normSq v := by
  by_cases hu : normSq u = 0
  · have hui : ∀ i : Fin d, u i = 0 := fun i => by
      have hsum : ∑ j : Fin d, u j * u j = 0 := hu
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp
        hsum i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    have hdot : dot u v = 0 := Finset.sum_eq_zero fun i _ => by rw [hui i, zero_mul]
    rw [hu, hdot]
    norm_num
  · have hu_pos : 0 < normSq u := lt_of_le_of_ne (normSq_nonneg u) (Ne.symm hu)
    let t : ℝ := -(dot u v) / normSq u
    have hnn : 0 ≤ normSq (t • u + v) := normSq_nonneg _
    rw [normSq_add, normSq_smul, dot_smul_left] at hnn
    have hsimp : t ^ 2 * normSq u + 2 * (t * dot u v) + normSq v =
        normSq v - (dot u v) ^ 2 / normSq u := by
      dsimp [t]
      field_simp [hu_pos.ne']
      ring
    rw [hsimp] at hnn
    have hdiv : (dot u v) ^ 2 / normSq u ≤ normSq v := by linarith
    have hmul := (div_le_iff₀ hu_pos).mp hdiv
    linarith

/-- Adjoint identity `dot (Oᵀ *ᵥ w) δ = dot w (O *ᵥ δ)`. -/
theorem dot_transpose_mulVec {m d : ℕ} (O : Matrix (Fin m) (Fin d) ℝ)
    (w : Vec m) (δ : Vec d) :
    dot (Oᵀ.mulVec w) δ = dot w (O.mulVec δ) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Nullspace Confound Separation (M9)**: if `h ∈ ker(O)` and `dot v h ≠ 0`, then for any
state `θ` and any target shift `Δ`, there exists `θ'` observationally identical to `θ` on
all probes `O` whose target functional shifts by `Δ` (hence can force opposite updates). -/
theorem nullspace_opposite_update {m d : ℕ} (O : Matrix (Fin m) (Fin d) ℝ)
    (v h θ : Vec d) (hker : O.mulVec h = 0) (hvh : dot v h ≠ 0) (Δ : ℝ) :
    ∃ θ' : Vec d, O.mulVec θ' = O.mulVec θ ∧ dot v θ' = dot v θ + Δ := by
  let α : ℝ := Δ / dot v h
  refine ⟨θ + α • h, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hker, smul_zero, add_zero]
  · rw [dot_add_right, dot_smul_right]
    have hcancel : α * dot v h = Δ := div_mul_cancel₀ Δ hvh
    rw [hcancel]

/-- **Exact Linear Identifiability Criterion (M9)**: a target functional `v` is uniquely
determined by the linear probe operator `O` iff `v` is orthogonal to `ker(O)`. -/
theorem identifiable_iff_orth_ker {m d : ℕ} (O : Matrix (Fin m) (Fin d) ℝ) (v : Vec d) :
    (∀ θ₁ θ₂ : Vec d, O.mulVec θ₁ = O.mulVec θ₂ → dot v θ₁ = dot v θ₂) ↔
      (∀ h : Vec d, O.mulVec h = 0 → dot v h = 0) := by
  constructor
  · intro hid h hker
    have h0 : O.mulVec (0 : Vec d) = 0 := Matrix.mulVec_zero O
    have heq := hid h 0 (hker.trans h0.symm)
    simpa [dot] using heq
  · intro horth θ₁ θ₂ hobs
    have hdiff : O.mulVec (θ₁ - θ₂) = 0 := by
      rw [Matrix.mulVec_sub, hobs, sub_self]
    have hd := horth (θ₁ - θ₂) hdiff
    rw [dot_sub_right] at hd
    linarith

/-- **Pythagorean Decomposition across Rowspace and Kernel (M9)**:
if `v = Oᵀ w + v_perp` with `O v_perp = 0`, then `normSq v = normSq (Oᵀ w) + normSq v_perp`. -/
theorem rowspace_ker_pythagoras {m d : ℕ} (O : Matrix (Fin m) (Fin d) ℝ)
    (w : Vec m) (v_perp : Vec d) (hperp : O.mulVec v_perp = 0) :
    normSq (Oᵀ.mulVec w + v_perp) = normSq (Oᵀ.mulVec w) + normSq v_perp := by
  rw [normSq_add, dot_transpose_mulVec, hperp]
  have h0 : dot w (0 : Vec m) = 0 := by simp [dot]
  rw [h0]
  ring

/-- **Weighted Fisher-Cone Transfer Bound (M9)**: if target functional `v = Oᵀ w` lies in
the calibration rowspace and each probe channel `i` has Fisher weight `τ i > 0`, then for
every parameter perturbation `δ`,
`(dot v δ)^2 ≤ (∑ i, (w i)^2 / τ i) * (∑ i, τ i * (O *ᵥ δ i)^2)`. -/
theorem transfer_cone_weighted_cs {m d : ℕ} (O : Matrix (Fin m) (Fin d) ℝ)
    (w τ : Vec m) (δ : Vec d) (hτ : ∀ i : Fin m, 0 < τ i) :
    (dot (Oᵀ.mulVec w) δ) ^ 2 ≤
      (∑ i : Fin m, (w i) ^ 2 / τ i) * (∑ i : Fin m, τ i * (O.mulVec δ i) ^ 2) := by
  rw [dot_transpose_mulVec]
  let u : Vec m := fun i => w i / Real.sqrt (τ i)
  let z : Vec m := fun i => Real.sqrt (τ i) * O.mulVec δ i
  have hdot : dot w (O.mulVec δ) = dot u z := by
    unfold dot
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : Real.sqrt (τ i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hτ i))
    dsimp [u, z]
    field_simp [hsq]
  have hu : normSq u = ∑ i : Fin m, (w i) ^ 2 / τ i := by
    unfold normSq dot
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [u]
    rw [← sq, div_pow, Real.sq_sqrt (hτ i).le]
  have hz : normSq z = ∑ i : Fin m, τ i * (O.mulVec δ i) ^ 2 := by
    unfold normSq dot
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [z]
    have h1 : (Real.sqrt (τ i) * O.mulVec δ i) * (Real.sqrt (τ i) * O.mulVec δ i) =
        (Real.sqrt (τ i)) ^ 2 * (O.mulVec δ i) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (hτ i).le]
  rw [hdot, ← hu, ← hz]
  exact cauchy_schwarz_sq u z

/-- **Unidentifiable Kernel Risk Floor (M9)**: if `v = Oᵀ w + v_perp` with `O v_perp = 0`
and `v_perp ≠ 0`, then for every budget `R : ℝ` there exists a zero-probe-residual
perturbation `δ ∈ ker(O)` with `normSq δ = R^2` and `dot v δ = R * sqrt (normSq v_perp)`. -/
theorem kernel_component_risk_floor {m d : ℕ} (O : Matrix (Fin m) (Fin d) ℝ)
    (w : Vec m) (v_perp : Vec d) (hperp : O.mulVec v_perp = 0)
    (hne : 0 < normSq v_perp) (R : ℝ) :
    ∃ δ : Vec d,
      O.mulVec δ = 0 ∧
      normSq δ = R ^ 2 ∧
      dot (Oᵀ.mulVec w + v_perp) δ = R * Real.sqrt (normSq v_perp) := by
  let r := Real.sqrt (normSq v_perp)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hne
  let δ : Vec d := (R / r) • v_perp
  refine ⟨δ, ?_, ?_, ?_⟩
  · dsimp [δ]
    rw [Matrix.mulVec_smul, hperp, smul_zero]
  · dsimp [δ]
    rw [normSq_smul, div_pow, Real.sq_sqrt hne.le]
    field_simp [hne.ne']
  · dsimp [δ]
    rw [dot_add_left, dot_smul_right, dot_smul_right, dot_transpose_mulVec, hperp]
    have h0 : dot w (0 : Vec m) = 0 := by simp [dot]
    rw [h0, mul_zero, zero_add]
    change (R / r) * normSq v_perp = R * r
    have hsq : r ^ 2 = normSq v_perp := Real.sq_sqrt hne.le
    rw [← hsq]
    field_simp [hr_pos.ne']

/-- **Minimal Disambiguating Probe Rank Theorem (M9 / T4)**:
Let `W` be a confound subspace of `ℝ^d` (`Vec d`) and `P : Matrix (Fin k) (Fin d) ℝ` be
`k` new linear probes. If `k < Module.finrank ℝ W`, there exists a nonzero confound
`h ∈ W` annihilated by all `k` new probes (`P *ᵥ h = 0`). Hence at least `dim(W)` new
linear probes are strictly necessary to resolve `W`. -/
theorem minimal_disambiguating_probe_rank {k d : ℕ}
    (W : Submodule ℝ (Vec d)) (P : Matrix (Fin k) (Fin d) ℝ)
    (hk : k < Module.finrank ℝ W) :
    ∃ h : Vec d, h ∈ W ∧ h ≠ 0 ∧ P.mulVec h = 0 := by
  let L : W →ₗ[ℝ] Vec k := P.mulVecLin.comp W.subtype
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ k := by
    have hle := Submodule.finrank_le (LinearMap.range L)
    simpa [Vec, Module.finrank_pi] using hle
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨⟨h, hhW⟩, hhker, hhne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨h, hhW, ?_, ?_⟩
  · intro h0
    apply hhne
    exact Subtype.ext h0
  · exact LinearMap.mem_ker.mp hhker

/-! ## Section 4: Weighted AM-GM, Exponential Bit-Budget Split, & KKT Optimality (M8, M6) -/

/-- Weighted AM-GM inequality: `x^p * y^q ≤ p * x + q * y` for `x, y > 0`, `p, q > 0`,
`p + q = 1`. -/
theorem weighted_am_gm {x y p q : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    x ^ p * y ^ q ≤ p * x + q * y := by
  let G : ℝ := x ^ p * y ^ q
  have hG : 0 < G := mul_pos (Real.rpow_pos_of_pos hx p) (Real.rpow_pos_of_pos hy q)
  have hlogG : Real.log G = p * Real.log x + q * Real.log y := by
    dsimp [G]
    rw [Real.log_mul (Real.rpow_pos_of_pos hx p).ne' (Real.rpow_pos_of_pos hy q).ne',
      Real.log_rpow hx, Real.log_rpow hy]
  have h1 : Real.log (x / G) ≤ x / G - 1 := Real.log_le_sub_one_of_pos (div_pos hx hG)
  have h2 : Real.log (y / G) ≤ y / G - 1 := Real.log_le_sub_one_of_pos (div_pos hy hG)
  have hcomb : p * Real.log (x / G) + q * Real.log (y / G) = 0 := by
    rw [Real.log_div hx.ne' hG.ne', Real.log_div hy.ne' hG.ne', hlogG]
    have : p * (Real.log x - (p * Real.log x + q * Real.log y)) +
        q * (Real.log y - (p * Real.log x + q * Real.log y)) =
        (1 - (p + q)) * (p * Real.log x + q * Real.log y) := by ring
    rw [this, hpq, sub_self, zero_mul]
  have hineq : 0 ≤ p * (x / G - 1) + q * (y / G - 1) := by
    have hm1 := mul_le_mul_of_nonneg_left h1 hp.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hq.le
    linarith
  have hrew : p * (x / G - 1) + q * (y / G - 1) = (p * x + q * y) / G - (p + q) := by
    field_simp [hG.ne']
    ring
  rw [hrew, hpq] at hineq
  have hdiv : 1 ≤ (p * x + q * y) / G := by linarith
  have hmul := (one_le_div hG).mp hdiv
  exact hmul

/-- Exact unconstrained optimal split value for `A * exp(-c1 * b1) + B * exp(-c2 * b2)`
subject to `b1 + b2 = b`. -/
noncomputable def expSplitB1 (A B c1 c2 b : ℝ) : ℝ :=
  (c2 * b + Real.log (c1 * A / (c2 * B))) / (c1 + c2)

/-- **Universal Lower Bound for Exponential Bit-Budget Splitting (M8 / M6)**:
for `A, B, c1, c2 > 0` and any `b1 + b2 = b`,
`A * exp(-c1 * b1) + B * exp(-c2 * b2) ≥ C(A, B, c1, c2) * exp(-(c1 * c2 / (c1 + c2)) * b)`. -/
theorem exp_bit_split_lower {A B c1 c2 b b1 b2 : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc1 : 0 < c1) (hc2 : 0 < c2) (hsum : b1 + b2 = b) :
    (A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
        (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
        Real.exp (-(c1 * c2 / (c1 + c2)) * b) ≤
      A * Real.exp (-c1 * b1) + B * Real.exp (-c2 * b2) := by
  have hc12 : 0 < c1 + c2 := by linarith
  let p : ℝ := c2 / (c1 + c2)
  let q : ℝ := c1 / (c1 + c2)
  have hp : 0 < p := div_pos hc2 hc12
  have hq : 0 < q := div_pos hc1 hc12
  have hpq : p + q = 1 := by
    dsimp [p, q]
    field_simp [hc12.ne']
    ring
  let x : ℝ := A * Real.exp (-c1 * b1) / p
  let y : ℝ := B * Real.exp (-c2 * b2) / q
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have ham := weighted_am_gm hx hy hp hq hpq
  have hrhs : p * x + q * y = A * Real.exp (-c1 * b1) + B * Real.exp (-c2 * b2) := by
    dsimp [x, y]
    rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne']
  have hlhs : x ^ p * y ^ q =
      (A * (c1 + c2) / c2) ^ p * (B * (c1 + c2) / c1) ^ q *
        Real.exp (-(c1 * c2 / (c1 + c2)) * b) := by
    have hx_eq : x = (A * (c1 + c2) / c2) * Real.exp (-c1 * b1) := by
      dsimp [x, p]
      field_simp [hc2.ne', hc12.ne']
    have hy_eq : y = (B * (c1 + c2) / c1) * Real.exp (-c2 * b2) := by
      dsimp [y, q]
      field_simp [hc1.ne', hc12.ne']
    rw [hx_eq, hy_eq, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hexp : Real.exp (-c1 * b1 * p) * Real.exp (-c2 * b2 * q) =
        Real.exp (-(c1 * c2 / (c1 + c2)) * b) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [p, q]
      rw [← hsum]
      field_simp [hc12.ne']
      ring
    calc (A * (c1 + c2) / c2) ^ p * Real.exp (-c1 * b1 * p) *
          ((B * (c1 + c2) / c1) ^ q * Real.exp (-c2 * b2 * q))
        = (A * (c1 + c2) / c2) ^ p * (B * (c1 + c2) / c1) ^ q *
            (Real.exp (-c1 * b1 * p) * Real.exp (-c2 * b2 * q)) := by ring
      _ = (A * (c1 + c2) / c2) ^ p * (B * (c1 + c2) / c1) ^ q *
            Real.exp (-(c1 * c2 / (c1 + c2)) * b) := by rw [hexp]
  rw [hlhs, hrhs] at ham
  exact ham

/-- **Exact Attainment at `expSplitB1` (M8 / M6)**: the universal lower bound is attained
with exact equality at `b1* = expSplitB1 A B c1 c2 b`, `b2* = b - b1*`. -/
theorem exp_bit_split_attained {A B c1 c2 b : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    let b1 := expSplitB1 A B c1 c2 b
    let b2 := b - b1
    A * Real.exp (-c1 * b1) + B * Real.exp (-c2 * b2) =
      (A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
        (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
        Real.exp (-(c1 * c2 / (c1 + c2)) * b) := by
  intro b1 b2
  have hc12 : 0 < c1 + c2 := by linarith
  have hr_pos : 0 < c1 * A / (c2 * B) := by positivity
  have h1 : A * Real.exp (-c1 * b1) =
      (c2 / (c1 + c2)) *
        ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
          (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
          Real.exp (-(c1 * c2 / (c1 + c2)) * b)) := by
    have hpos_lhs : 0 < A * Real.exp (-c1 * b1) := by positivity
    have hpos_rhs : 0 < (c2 / (c1 + c2)) *
        ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
          (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
          Real.exp (-(c1 * c2 / (c1 + c2)) * b)) := by positivity
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
    congr 1
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_exp]
    dsimp [b1, expSplitB1]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hc1.ne' hA.ne', Real.log_mul hc2.ne' hB.ne',
      Real.log_div hc2.ne' hc12.ne',
      Real.log_div (by positivity) hc2.ne', Real.log_mul hA.ne' hc12.ne',
      Real.log_div (by positivity) hc1.ne', Real.log_mul hB.ne' hc12.ne']
    field_simp [hc12.ne']
    ring
  have h2 : B * Real.exp (-c2 * b2) =
      (c1 / (c1 + c2)) *
        ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
          (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
          Real.exp (-(c1 * c2 / (c1 + c2)) * b)) := by
    have hpos_lhs : 0 < B * Real.exp (-c2 * b2) := by positivity
    have hpos_rhs : 0 < (c1 / (c1 + c2)) *
        ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
          (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
          Real.exp (-(c1 * c2 / (c1 + c2)) * b)) := by positivity
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
    congr 1
    rw [Real.log_mul hB.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_exp]
    dsimp [b2, b1, expSplitB1]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hc1.ne' hA.ne', Real.log_mul hc2.ne' hB.ne',
      Real.log_div hc1.ne' hc12.ne',
      Real.log_div (by positivity) hc2.ne', Real.log_mul hA.ne' hc12.ne',
      Real.log_div (by positivity) hc1.ne', Real.log_mul hB.ne' hc12.ne']
    field_simp [hc12.ne']
    ring
  rw [h1, h2]
  have hfrac : c2 / (c1 + c2) + c1 / (c1 + c2) = 1 := by
    field_simp [hc12.ne']
    ring
  calc (c2 / (c1 + c2)) *
        ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
          (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
          Real.exp (-(c1 * c2 / (c1 + c2)) * b)) +
        (c1 / (c1 + c2)) *
          ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
            (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
            Real.exp (-(c1 * c2 / (c1 + c2)) * b))
      = (c2 / (c1 + c2) + c1 / (c1 + c2)) *
          ((A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
            (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
            Real.exp (-(c1 * c2 / (c1 + c2)) * b)) := by ring
    _ = (A * (c1 + c2) / c2) ^ (c2 / (c1 + c2)) *
          (B * (c1 + c2) / c1) ^ (c1 / (c1 + c2)) *
          Real.exp (-(c1 * c2 / (c1 + c2)) * b) := by rw [hfrac, one_mul]

/-- **General Subgradient KKT Optimality Kernel (Water-Filling / Bit Allocation)**:
If each coordinate objective `φ i` satisfies a supporting-tangent inequality
`φ i x ≥ φ i (xStar i) + g i * (x - xStar i)` with KKT multiplier `lam ≤ 0`,
`lam ≤ g i` everywhere, and complementary slackness `xStar i > 0 → g i = lam`, then
`xStar` globally minimizes `∑ i ∈ s, φ i (x i)` over all `x ≥ 0` with
`∑ i ∈ s, x i ≤ ∑ i ∈ s, xStar i`. -/
theorem subgrad_kkt_min_opt {ι : Type*} (s : Finset ι)
    (φ : ι → ℝ → ℝ) (xStar x g : ι → ℝ) (lam : ℝ)
    (hlam : lam ≤ 0)
    (hsub : ∀ i ∈ s, φ i (xStar i) + g i * (x i - xStar i) ≤ φ i (x i))
    (hxStar_nn : ∀ i ∈ s, 0 ≤ xStar i)
    (hx_nn : ∀ i ∈ s, 0 ≤ x i)
    (hdual : ∀ i ∈ s, lam ≤ g i)
    (hcomp : ∀ i ∈ s, 0 < xStar i → g i = lam)
    (hbud : ∑ i ∈ s, x i ≤ ∑ i ∈ s, xStar i) :
    ∑ i ∈ s, φ i (xStar i) ≤ ∑ i ∈ s, φ i (x i) := by
  have hstep : ∀ i ∈ s, lam * (x i - xStar i) ≤ g i * (x i - xStar i) := by
    intro i hi
    rcases eq_or_lt_of_le (hxStar_nn i hi) with h0 | hpos
    · rw [← h0, sub_zero]
      exact mul_le_mul_of_nonneg_right (hdual i hi) (hx_nn i hi)
    · rw [hcomp i hi hpos]
  have hsum1 : ∑ i ∈ s, (φ i (xStar i) + lam * (x i - xStar i)) ≤ ∑ i ∈ s, φ i (x i) :=
    Finset.sum_le_sum fun i hi => le_trans (by linarith [hstep i hi]) (hsub i hi)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum1
  have hbudget_term : 0 ≤ lam * ((∑ i ∈ s, x i) - (∑ i ∈ s, xStar i)) :=
    mul_nonneg_of_nonpos_of_nonpos hlam (by linarith)
  linarith

/-! ## Section 5: Finite-Encoder Pigeonhole & Average Fiber Lower Bound -/

/-- **Average-Fiber Pigeonhole Bound**: for any encoder `e : α → β` on finite sets `S`, `T`
with `T.Nonempty` and `∀ x ∈ S, e x ∈ T`, there exists a codeword `m ∈ T` whose fiber has
real cardinality at least `|S| / |T|`. -/
theorem exists_fiber_card_ge_avg {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (e : α → β)
    (hT : T.Nonempty) (hmap : ∀ x ∈ S, e x ∈ T) :
    ∃ m ∈ T, (S.card : ℝ) / (T.card : ℝ) ≤ ((S.filter (fun x => e x = m)).card : ℝ) := by
  classical
  by_contra h
  push Not at h
  have hsum_lt :
      ∑ m ∈ T, ((S.filter (fun x => e x = m)).card : ℝ) <
        ∑ _m ∈ T, (S.card : ℝ) / (T.card : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hT h
  have hpart : ∑ m ∈ T, (S.filter (fun x => e x = m)).card = S.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨e x, hmap x hx, hx, rfl⟩⟩
    · intro m1 _ m2 _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hpartR : ∑ m ∈ T, ((S.filter (fun x => e x = m)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hpart
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hrhs : ∑ _m ∈ T, (S.card : ℝ) / (T.card : ℝ) = (S.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hTpos.ne'
  linarith

/-- **Direct Pigeonhole Collision**: if `T.card < S.card`, any map `e : S → T` has two
distinct inputs colliding to the same codeword. -/
theorem pigeonhole_collision_of_card_lt {α β : Type*}
    (S : Finset α) (T : Finset β) (e : α → β)
    (hmap : ∀ x ∈ S, e x ∈ T) (hcard : T.card < S.card) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ e x = e y := by
  exact Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap

/-! ## Section 6: Standard Kernel Axiom Audit -/

#print axioms gaussGain_concave
#print axioms decorr_phase_boundary
#print axioms decorr_archival_irreplaceable
#print axioms decorrEffPrec_bounds
#print axioms gaussMMSE_decorrEffPrec_eq
#print axioms binary_pinsker
#print axioms log_sum_ineq
#print axioms klDiv_nonneg
#print axioms tvDist_eq_pos_part
#print axioms pinsker_finset
#print axioms lecam_binary_error_lower
#print axioms lecam_mse_tv_lower
#print axioms lecam_mse_kl_lower
#print axioms all_miss_coupling_lower
#print axioms cauchy_schwarz_sq
#print axioms nullspace_opposite_update
#print axioms identifiable_iff_orth_ker
#print axioms rowspace_ker_pythagoras
#print axioms transfer_cone_weighted_cs
#print axioms kernel_component_risk_floor
#print axioms minimal_disambiguating_probe_rank
#print axioms weighted_am_gm
#print axioms exp_bit_split_lower
#print axioms exp_bit_split_attained
#print axioms subgrad_kkt_min_opt
#print axioms exists_fiber_card_ge_avg
#print axioms pigeonhole_collision_of_card_lt

end Stage8Math.Prelude
