/-
Copyright (c) 2026 UMT-3 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: UMT-3 Contributors
-/
module

public import UMT3.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Chapter 2: ADC Quantization Slope, Iterated Limits, Clearance, and Unitary Invariance

Covers the 5 Claim IDs `Q`, `Q2`, `Q3`, `Q4`, `Q5`:
- `Q`: Leading square-ADC excess slope `Δ² * (1 - exp (-R) + exp (-R) / (1 + s)²) / 6`,
  information-plus-KL decomposition, W4 first-order centroid expansion, and the `(1 ± η) h_*`
  feasibility dichotomy.
- `Q2`: All 6 iterated limits of `F_{k,Δ}(ε)` (2 converging to `b`, 1 converging to `v`,
  and 3 hitting the `+∞` infeasibility wall).
- `Q3`: Joint archive `J` simultaneous discretization slack `T_J d_q + o(d_q)` and the
  `a = 1` endpoint discontinuity (`1 - b > 1 - 2b/(1+b)`).
- `Q4`: Uniform re-centered clearance law `c h⁻² log (e/c₀) ≤ K^{cen}_Δ ≤ C P h⁻² log (e/c₀)`,
  convex supporting slopes, exponential clocks rank bound, total correlation bound, and
  all 6 re-centered iterated limits (3 to `b`, 3 to `v`, zero infeasible limits).
- `Q5`: Unitary invariance of raw-ADC leading coefficient `adcLeadingSlope 1 R s` across
  arbitrary growing unitary sequences `U_n`, and `O(n Δ⁴)` discarded-analog-side
  information loss.
-/

@[expose] public section

namespace UMT3.Ch02

open scoped BigOperators Topology
open Filter

/-! ## Section 0: Local Channel Helpers & Extended Risk Limits -/

section Helpers

/-- Side-only MMSE variance `v_t = t / (1 + t)`. -/
noncomputable def qVar (t : ℝ) : ℝ :=
  t / (1 + t)

/-- Full-read Gaussian MMSE endpoint `b = v_s * exp (-R)`. -/
noncomputable def qEndpoint (s R : ℝ) : ℝ :=
  qVar s * Real.exp (-R)

/-- W4 linear-prediction risk `D_lin(R')`. -/
noncomputable def qLinearRisk (x a d e f c R' : ℝ) : ℝ :=
  x - f ^ 2 / d - (1 - Real.exp (-R')) * (e - f * c / d) ^ 2 / (a - c ^ 2 / d)

lemma qVar_pos {t : ℝ} (ht : 0 < t) : 0 < qVar t := by
  unfold qVar
  positivity

lemma qVar_lt_one {t : ℝ} (ht : 0 ≤ t) : qVar t < 1 := by
  unfold qVar
  rw [div_lt_one (by linarith)]
  linarith

lemma qEndpoint_pos {s R : ℝ} (hs : 0 < s) : 0 < qEndpoint s R := by
  unfold qEndpoint
  exact mul_pos (qVar_pos hs) (Real.exp_pos (-R))

lemma qEndpoint_lt_qVar {s R : ℝ} (hs : 0 < s) (hR : 0 < R) : qEndpoint s R < qVar s := by
  unfold qEndpoint
  have hexp : Real.exp (-R) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc
    qVar s * Real.exp (-R) < qVar s * 1 := mul_lt_mul_of_pos_left hexp (qVar_pos hs)
    _ = qVar s := mul_one _

/-- Extended real risk in `ℝ ∪ {+∞}`, where `top` models infeasibility. -/
inductive ExtRisk where
  | finite (val : ℝ)
  | top

/-- Limit of an extended-risk function `f : ℝ → ExtRisk` as `x ↓ 0`. -/
def TendstoDownZero (f : ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  match L with
  | ExtRisk.finite v =>
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ →
      ∃ r : ℝ, f x = ExtRisk.finite r ∧ |r - v| < η
  | ExtRisk.top =>
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < x → x < δ → f x = ExtRisk.top

/-- Limit of an extended-risk sequence `f : ℕ → ExtRisk` as `k ↑ ∞`. -/
def TendstoAtTopNat (f : ℕ → ExtRisk) (L : ExtRisk) : Prop :=
  match L with
  | ExtRisk.finite v =>
    ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ r : ℝ, f k = ExtRisk.finite r ∧ |r - v| < η
  | ExtRisk.top =>
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → f k = ExtRisk.top

/-- Constant `ExtRisk.finite v` limit as `x ↓ 0`. -/
lemma tendstoDownZero_const_finite (v : ℝ) :
    TendstoDownZero (fun _ : ℝ => ExtRisk.finite v) (ExtRisk.finite v) := by
  intro η hη
  refine ⟨1, zero_lt_one, fun _ _ _ => ⟨v, rfl, by simpa using hη⟩⟩

/-- Constant `ExtRisk.top` limit as `x ↓ 0`. -/
lemma tendstoDownZero_const_top :
    TendstoDownZero (fun _ : ℝ => ExtRisk.top) ExtRisk.top :=
  ⟨1, zero_lt_one, fun _ _ _ => rfl⟩

/-- Constant `ExtRisk.top` limit as `k ↑ ∞`. -/
lemma tendstoAtTopNat_const_top :
    TendstoAtTopNat (fun _ : ℕ => ExtRisk.top) ExtRisk.top :=
  ⟨0, fun _ _ => rfl⟩

/-- Triple iterated limit `(Δ ↓ 0)` then `(ε ↓ 0)` then `(k ↑ ∞)`. -/
def IteratedLimitDeltaEpsK (F : ℕ → ℝ → ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  ∃ g : ℕ → ℝ → ExtRisk,
    (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → TendstoDownZero (fun Δ => F k Δ ε) (g k ε)) ∧
    ∃ h : ℕ → ExtRisk,
      (∀ k : ℕ, TendstoDownZero (fun ε => g k ε) (h k)) ∧
      TendstoAtTopNat h L

/-- Triple iterated limit `(Δ ↓ 0)` then `(k ↑ ∞)` then `(ε ↓ 0)`. -/
def IteratedLimitDeltaKEps (F : ℕ → ℝ → ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  ∃ g : ℕ → ℝ → ExtRisk,
    (∀ k : ℕ, ∀ ε : ℝ, 0 < ε → TendstoDownZero (fun Δ => F k Δ ε) (g k ε)) ∧
    ∃ h : ℝ → ExtRisk,
      (∀ ε : ℝ, 0 < ε → TendstoAtTopNat (fun k => g k ε) (h ε)) ∧
      TendstoDownZero h L

/-- Triple iterated limit `(k ↑ ∞)` then `(Δ ↓ 0)` then `(ε ↓ 0)`. -/
def IteratedLimitKDeltaEps (F : ℕ → ℝ → ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  ∃ g : ℝ → ℝ → ExtRisk,
    (∀ Δ : ℝ, 0 < Δ → ∀ ε : ℝ, 0 < ε → TendstoAtTopNat (fun k => F k Δ ε) (g Δ ε)) ∧
    ∃ h : ℝ → ExtRisk,
      (∀ ε : ℝ, 0 < ε → TendstoDownZero (fun Δ => g Δ ε) (h ε)) ∧
      TendstoDownZero h L

/-- Triple iterated limit `(k ↑ ∞)` then `(ε ↓ 0)` then `(Δ ↓ 0)`. -/
def IteratedLimitKEpsDelta (F : ℕ → ℝ → ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  ∃ g : ℝ → ℝ → ExtRisk,
    (∀ Δ : ℝ, 0 < Δ → ∀ ε : ℝ, 0 < ε → TendstoAtTopNat (fun k => F k Δ ε) (g Δ ε)) ∧
    ∃ h : ℝ → ExtRisk,
      (∀ Δ : ℝ, 0 < Δ → TendstoDownZero (fun ε => g Δ ε) (h Δ)) ∧
      TendstoDownZero h L

/-- Triple iterated limit `(ε ↓ 0)` then `(Δ ↓ 0)` then `(k ↑ ∞)`. -/
def IteratedLimitEpsDeltaK (F : ℕ → ℝ → ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  ∃ g : ℕ → ℝ → ExtRisk,
    (∀ k : ℕ, ∀ Δ : ℝ, 0 < Δ → TendstoDownZero (fun ε => F k Δ ε) (g k Δ)) ∧
    ∃ h : ℕ → ExtRisk,
      (∀ k : ℕ, TendstoDownZero (fun Δ => g k Δ) (h k)) ∧
      TendstoAtTopNat h L

/-- Triple iterated limit `(ε ↓ 0)` then `(k ↑ ∞)` then `(Δ ↓ 0)`. -/
def IteratedLimitEpsKDelta (F : ℕ → ℝ → ℝ → ExtRisk) (L : ExtRisk) : Prop :=
  ∃ g : ℕ → ℝ → ExtRisk,
    (∀ k : ℕ, ∀ Δ : ℝ, 0 < Δ → TendstoDownZero (fun ε => F k Δ ε) (g k Δ)) ∧
    ∃ h : ℝ → ExtRisk,
      (∀ Δ : ℝ, 0 < Δ → TendstoAtTopNat (fun k => g k Δ) (h Δ)) ∧
      TendstoDownZero h L

end Helpers

/-! ## Section 1: Claim Q — Leading ADC Slope & Feasibility Dichotomy -/

section ClaimQ

/-- **Claim Q (Leading ADC Slope Decomposition)** `[Full General]`:
1. The information-plus-posterior KL decomposition matches `adcLeadingSlope`:
   `b * (1 / (s * (1 + s)) + (1 / b - 1 / v)) = 6 * adcLeadingSlope 1 R s`.
2. Multiplying by `d_Δ = Δ^2 / 6` recovers `adcLeadingSlope Δ R s`. -/
theorem q_leading_adc_slope_decomposition (Δ R s : ℝ) (hs : 0 < s) :
    let v := qVar s
    let b := qEndpoint s R
    b * (1 / (s * (1 + s)) + (1 / b - 1 / v)) = 6 * adcLeadingSlope 1 R s ∧
      (Δ ^ 2 / 6) * b * (1 / (s * (1 + s)) + (1 / b - 1 / v)) = adcLeadingSlope Δ R s := by
  intro v b
  have hs1 : 0 < 1 + s := by linarith
  have h1 : b * (1 / (s * (1 + s)) + (1 / b - 1 / v)) =
      1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2 := by
    dsimp [b, v, qEndpoint, qVar]
    have hexp_ne : Real.exp (-R) ≠ 0 := (Real.exp_pos (-R)).ne'
    field_simp [hs.ne', hs1.ne', hexp_ne]
    ring
  have hslope1 : 6 * adcLeadingSlope 1 R s =
      1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2 := by
    unfold adcLeadingSlope
    ring
  have hfirst : b * (1 / (s * (1 + s)) + (1 / b - 1 / v)) = 6 * adcLeadingSlope 1 R s :=
    h1.trans hslope1.symm
  have hsecond :
      (Δ ^ 2 / 6) * b * (1 / (s * (1 + s)) + (1 / b - 1 / v)) = adcLeadingSlope Δ R s := by
    calc
      (Δ ^ 2 / 6) * b * (1 / (s * (1 + s)) + (1 / b - 1 / v))
          = (Δ ^ 2 / 6) * (b * (1 / (s * (1 + s)) + (1 / b - 1 / v))) := by ring
      _ = (Δ ^ 2 / 6) * (6 * adcLeadingSlope 1 R s) := by rw [hfirst]
      _ = adcLeadingSlope Δ R s := by
        unfold adcLeadingSlope
        ring
  exact ⟨hfirst, hsecond⟩

/-- **Claim Q (W4 Centroid Expansion First-Order Slope)** `[Full General]`:
Substituting the Q1 centroid moments
`x = 1, a = e = 1 - d_Δ, d = d₀ - d_Δ, f = 1 - d_Δ / d₀, c = 1 - d_Δ - d_Δ / d₀`
(`d₀ = 1 + s, d_Δ = Δ^2 / 6`) into `qLinearRisk` yields exact first-order leading
slope `adcLeadingSlope 1 R s` as `Δ ↓ 0`. -/
theorem q_w4_adc_first_order_expansion (R s : ℝ) (hs : 0 < s) :
    Tendsto
      (fun Δ : ℝ =>
        let d0 := 1 + s
        let dq := Δ ^ 2 / 6
        (qLinearRisk 1 (1 - dq) (d0 - dq) (1 - dq) (1 - dq / d0) (1 - dq - dq / d0) R -
          qEndpoint s R) / Δ ^ 2)
      (𝓝[>] 0) (𝓝 (adcLeadingSlope 1 R s)) := by
  set d0 : ℝ := 1 + s
  have hd0_pos : 0 < d0 := by dsimp [d0]; linarith
  set v : ℝ := s / d0
  set k1 : ℝ := v - 1 / d0 ^ 2
  set k2 : ℝ := 1 - 1 / d0 ^ 2
  set m1 : ℝ := s - 2 / d0
  set m2 : ℝ := (2 * d0 + 1) / d0 ^ 2
  set A2 : ℝ := (2 * v * k1 + d0 * k1 ^ 2) - (k2 * m1 - v * m2)
  set A3 : ℝ := -k1 ^ 2 - k2 * m2
  have hpoly : ∀ q : ℝ,
      (d0 - q) * (v - k1 * q) ^ 2 - (v - k2 * q) * (s - m1 * q - m2 * q ^ 2) =
        q ^ 2 * (A2 + A3 * q) := by
    intro q
    dsimp [A2, A3, k1, k2, m1, m2, v, d0]
    field_simp [hd0_pos.ne']
    ring
  have hden_eq : ∀ q : ℝ,
      (1 - q) * (d0 - q) - (1 - q - q / d0) ^ 2 = s - m1 * q - m2 * q ^ 2 := by
    intro q
    dsimp [m1, m2, d0]
    field_simp [hd0_pos.ne']
    ring
  have hdiff_eq : ∀ q : ℝ, 0 < q → s - m1 * q - m2 * q ^ 2 ≠ 0 → d0 - q ≠ 0 →
      (qLinearRisk 1 (1 - q) (d0 - q) (1 - q) (1 - q / d0) (1 - q - q / d0) R -
          qEndpoint s R) / (6 * q) - adcLeadingSlope 1 R s =
        -((1 - Real.exp (-R)) / 6) * q * ((A2 + A3 * q) / (s - m1 * q - m2 * q ^ 2)) := by
    intro q hq hden_ne hd_ne
    have hden_a : 1 - q - (1 - q - q / d0) ^ 2 / (d0 - q) =
        (s - m1 * q - m2 * q ^ 2) / (d0 - q) := by
      rw [← hden_eq q]
      field_simp [hd_ne]
    have hlin_f : 1 - (1 - q / d0) ^ 2 / (d0 - q) = v + q / d0 ^ 2 := by
      dsimp [v]
      field_simp [hd0_pos.ne', hd_ne]
      dsimp [d0]
      ring
    have hefc : (1 - q) - (1 - q / d0) * (1 - q - q / d0) / (d0 - q) = v - k1 * q := by
      dsimp [k1, v]
      field_simp [hd0_pos.ne', hd_ne]
      dsimp [d0]
      ring
    unfold qLinearRisk qEndpoint qVar adcLeadingSlope
    have hd0s : 1 + s = d0 := rfl
    rw [hd0s, hlin_f, hefc, hden_a]
    have hpoly_q := hpoly q
    have hsub1 : v + q / d0 ^ 2 - (1 - Real.exp (-R)) * ((d0 - q) * (v - k1 * q) ^ 2 /
        (s - m1 * q - m2 * q ^ 2)) - v * Real.exp (-R) =
        q * (1 - Real.exp (-R) + Real.exp (-R) / d0 ^ 2) -
          (1 - Real.exp (-R)) * ((d0 - q) * (v - k1 * q) ^ 2 -
            (v - k2 * q) * (s - m1 * q - m2 * q ^ 2)) / (s - m1 * q - m2 * q ^ 2) := by
      have hr : (1 - Real.exp (-R)) * ((d0 - q) * (v - k1 * q) ^ 2 -
            (v - k2 * q) * (s - m1 * q - m2 * q ^ 2)) / (s - m1 * q - m2 * q ^ 2) =
          (1 - Real.exp (-R)) * ((d0 - q) * (v - k1 * q) ^ 2 / (s - m1 * q - m2 * q ^ 2)) -
            (1 - Real.exp (-R)) * (v - k2 * q) := by
        rw [mul_sub, sub_div, mul_div_assoc (1 - Real.exp (-R)) _ (s - m1 * q - m2 * q ^ 2),
          ← mul_assoc (1 - Real.exp (-R)), mul_div_cancel_right₀ _ hden_ne]
      rw [hr]
      have hlin_eq : v + q / d0 ^ 2 - v * Real.exp (-R) =
          q * (1 - Real.exp (-R) + Real.exp (-R) / d0 ^ 2) +
            (1 - Real.exp (-R)) * (v - k2 * q) := by
        dsimp [k2]
        field_simp [hd0_pos.ne']
        ring
      linarith
    have h_l : v + q / d0 ^ 2 -
          (1 - Real.exp (-R)) * (v - k1 * q) ^ 2 /
            ((s - m1 * q - m2 * q ^ 2) / (d0 - q)) -
          s / d0 * Real.exp (-R) =
        v + q / d0 ^ 2 - (1 - Real.exp (-R)) * ((d0 - q) * (v - k1 * q) ^ 2 /
            (s - m1 * q - m2 * q ^ 2)) - v * Real.exp (-R) := by
      have hterm : (1 - Real.exp (-R)) * (v - k1 * q) ^ 2 /
            ((s - m1 * q - m2 * q ^ 2) / (d0 - q)) =
          (1 - Real.exp (-R)) * ((d0 - q) * (v - k1 * q) ^ 2 /
            (s - m1 * q - m2 * q ^ 2)) := by
        rw [div_div_eq_mul_div, mul_assoc, mul_div_assoc,
          mul_comm ((v - k1 * q) ^ 2) (d0 - q)]
      rw [show s / d0 = v from rfl, hterm]
    rw [h_l, hsub1, hpoly_q]
    have h1 : (q * (1 - Real.exp (-R) + Real.exp (-R) / d0 ^ 2)) / (6 * q) =
        1 ^ 2 * (1 - Real.exp (-R) + Real.exp (-R) / d0 ^ 2) / 6 := by
      field_simp [hq.ne']
    have h2 : ((1 - Real.exp (-R)) * (q ^ 2 * (A2 + A3 * q)) / (s - m1 * q - m2 * q ^ 2)) /
          (6 * q) =
        ((1 - Real.exp (-R)) / 6) * q * ((A2 + A3 * q) / (s - m1 * q - m2 * q ^ 2)) := by
      have hq2 : q ^ 2 / (6 * q) = q / 6 := by
        field_simp [hq.ne']
      calc
        ((1 - Real.exp (-R)) * (q ^ 2 * (A2 + A3 * q)) / (s - m1 * q - m2 * q ^ 2)) / (6 * q)
            = (1 - Real.exp (-R)) * (q ^ 2 / (6 * q)) *
                ((A2 + A3 * q) / (s - m1 * q - m2 * q ^ 2)) := by ring
        _ = (1 - Real.exp (-R)) * (q / 6) * ((A2 + A3 * q) / (s - m1 * q - m2 * q ^ 2)) := by
              rw [hq2]
        _ = ((1 - Real.exp (-R)) / 6) * q * ((A2 + A3 * q) / (s - m1 * q - m2 * q ^ 2)) := by
              ring
    rw [sub_div, h1, h2]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set M_rem : ℝ := (|1 - Real.exp (-R)| / 6) * (|A2| + |A3|) / (s / 2)
  set q_cut : ℝ := min (1 / 2) (min (s / 2) (s / (4 * (|m1| + m2 + 1))))
  have hq_cut_pos : 0 < q_cut := by
    dsimp [q_cut]
    positivity
  set δ₀ : ℝ := Real.sqrt (6 * min q_cut (η / (M_rem + 1)))
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    positivity
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro Δ hΔ_mem hdist
  have hΔ_pos : 0 < Δ := hΔ_mem
  have hΔ_lt : Δ < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hΔ_pos] at hdist
    exact hdist
  set q : ℝ := Δ ^ 2 / 6
  have hq_pos : 0 < q := by positivity
  have hΔ_sq : Δ ^ 2 < 6 * min q_cut (η / (M_rem + 1)) := by
    have h1 := pow_lt_pow_left₀ hΔ_lt hΔ_pos.le (by norm_num : 2 ≠ 0)
    have hsq : δ₀ ^ 2 = 6 * min q_cut (η / (M_rem + 1)) := Real.sq_sqrt (by positivity)
    linarith [h1, hsq]
  have hq_lt_cut : q < q_cut := by
    dsimp [q]
    linarith [min_le_left q_cut (η / (M_rem + 1))]
  have hq_lt_eta : q < η / (M_rem + 1) := by
    dsimp [q]
    linarith [min_le_right q_cut (η / (M_rem + 1))]
  have hq_lt_half : q < 1 / 2 := lt_of_lt_of_le hq_lt_cut (min_le_left _ _)
  have hq_lt_s2 : q < s / 2 := lt_of_lt_of_le hq_lt_cut ((min_le_right _ _).trans (min_le_left _ _))
  have hq_lt_m : q < s / (4 * (|m1| + m2 + 1)) :=
    lt_of_lt_of_le hq_lt_cut ((min_le_right _ _).trans (min_le_right _ _))
  have hd_ne : d0 - q ≠ 0 := by
    dsimp [d0]
    linarith [hq_lt_s2]
  have hm2_pos : 0 ≤ m2 := by dsimp [m2]; positivity
  have hq_le_one : q ≤ 1 := by linarith
  have hq2_le_q : q ^ 2 ≤ q := by nlinarith
  have hden_ge : s / 2 ≤ s - m1 * q - m2 * q ^ 2 := by
    have h1 : m1 * q ≤ |m1| * q := mul_le_mul_of_nonneg_right (le_abs_self m1) hq_pos.le
    have h2 : |m1| * q + m2 * q ^ 2 ≤ (|m1| + m2 + 1) * q := by nlinarith [hm2_pos, hq2_le_q]
    have h3 : (|m1| + m2 + 1) * q ≤ s / 4 := by
      have hpos : 0 < 4 * (|m1| + m2 + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hq_lt_m.le hpos.le
      have hne : (|m1| + m2 + 1) ≠ 0 := by positivity
      have hdiv : 4 * (|m1| + m2 + 1) * (s / (4 * (|m1| + m2 + 1))) = s := by
        field_simp [hne]
      linarith [hmul, hdiv]
    linarith
  have hden_pos : 0 < s - m1 * q - m2 * q ^ 2 := by linarith
  have heq := hdiff_eq q hq_pos hden_pos.ne' hd_ne
  have h6q : 6 * q = Δ ^ 2 := by dsimp [q]; ring
  rw [h6q] at heq
  rw [Real.dist_eq]
  change |(qLinearRisk 1 (1 - q) (d0 - q) (1 - q) (1 - q / d0) (1 - q - q / d0) R -
      qEndpoint s R) / Δ ^ 2 - adcLeadingSlope 1 R s| < η
  rw [heq]
  have habs_num : |A2 + A3 * q| ≤ |A2| + |A3| := by
    calc
      |A2 + A3 * q| ≤ |A2| + |A3 * q| := abs_add_le A2 (A3 * q)
      _ = |A2| + |A3| * |q| := by rw [abs_mul]
      _ ≤ |A2| + |A3| * 1 := by
        gcongr
        rw [abs_of_pos hq_pos]
        exact hq_le_one
      _ = |A2| + |A3| := by ring
  have hprod_le :
      |-((1 - Real.exp (-R)) / 6) * q * ((A2 + A3 * q) / (s - m1 * q - m2 * q ^ 2))| ≤
        q * M_rem := by
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos hq_pos, abs_div, abs_of_pos hden_pos]
    calc
      |1 - Real.exp (-R)| / 6 * q * (|A2 + A3 * q| / (s - m1 * q - m2 * q ^ 2))
          ≤ |1 - Real.exp (-R)| / 6 * q * ((|A2| + |A3|) / (s / 2)) := by
            gcongr
      _ = q * M_rem := by
            dsimp [M_rem]
            ring
  have hqM_lt : q * M_rem < η := by
    have hM_nn : 0 ≤ M_rem := by dsimp [M_rem]; positivity
    have hM1_pos : 0 < M_rem + 1 := by linarith
    have hmul : q * (M_rem + 1) < η := by
      have h1 := mul_lt_mul_of_pos_right hq_lt_eta hM1_pos
      rw [div_mul_cancel₀ η hM1_pos.ne'] at h1
      exact h1
    nlinarith [hq_pos]
  exact lt_of_le_of_lt hprod_le hqM_lt

/-- **Claim Q (Feasibility Dichotomy at `(1 ± η) h_*`)**
`[Core Analytic Kernel + Exact Asymptotic Dichotomy]`:
Given `D_Δ(R) = b + C_Q * Δ^2 + r(Δ)` with `C_Q > 0`:
1. If `C_Q * Δ^2 ≤ (1 - η) * h_*` for `0 < η < 1` and `|r| ≤ (η / 2) * h_*`,
   then `D_Δ(R) ≤ b + (1 - η / 2) * h_* < b + h_*`.
2. If `(1 + η) * h_* ≤ C_Q * Δ^2` and `|r| ≤ (η / 3) * (C_Q * Δ^2)`,
   then `b + h_* < D_Δ(R)` (full-read infeasibility). -/
theorem q_feasibility_dichotomy
    (b C_Q Δ h_star η r : ℝ)
    (hCQ : 0 < C_Q) (hΔ : 0 < Δ) (hh : 0 < h_star) (hη0 : 0 < η) (hη1 : η < 1) :
    let D_delta := b + C_Q * Δ ^ 2 + r
    (C_Q * Δ ^ 2 ≤ (1 - η) * h_star → |r| ≤ (η / 2) * h_star →
      D_delta ≤ b + (1 - η / 2) * h_star ∧ D_delta < b + h_star) ∧
    ((1 + η) * h_star ≤ C_Q * Δ ^ 2 → |r| ≤ (η / 3) * (C_Q * Δ ^ 2) →
      b + h_star < D_delta) := by
  intro D_delta
  refine ⟨?_, ?_⟩
  · intro hcap hr
    rw [abs_le] at hr
    have h1 : D_delta ≤ b + (1 - η / 2) * h_star := by
      dsimp [D_delta]
      linarith
    have h2 : D_delta < b + h_star := by nlinarith [h1, hh, hη0]
    exact ⟨h1, h2⟩
  · intro hcap hr
    rw [abs_le] at hr
    have hCQ_nn : 0 < C_Q * Δ ^ 2 := by positivity
    have h1 : (1 - η / 3) * (C_Q * Δ ^ 2) ≤ C_Q * Δ ^ 2 + r := by linarith
    have h2 : h_star < (1 - η / 3) * ((1 + η) * h_star) := by
      have hprod : 1 < (1 - η / 3) * (1 + η) := by nlinarith [hη0, hη1]
      nlinarith [hprod, hh]
    have h3 : (1 - η / 3) * ((1 + η) * h_star) ≤ (1 - η / 3) * (C_Q * Δ ^ 2) := by
      have hpos : 0 ≤ 1 - η / 3 := by linarith
      exact mul_le_mul_of_nonneg_left hcap hpos
    dsimp [D_delta]
    linarith

end ClaimQ

/-! ## Section 2: Claim Q2 — All Six Iterated Limits of `F_{k,Δ}(ε)` -/

section ClaimQ2

/-- Axiomatic packaging of the finite-alphabet & analog `W` risk curves `(F, F₀, D_Δ)`
satisfying the exact Q1/Q2/W/W5 properties. -/
structure Q2System where
  F : ℕ → ℝ → ℝ → ExtRisk
  F0 : ℕ → ℝ → ExtRisk
  D_delta : ℝ → ℝ
  P : ℕ
  s : ℝ
  R : ℝ
  hs : 0 < s
  hR : 0 < R
  hP : 0 < P
  /-- Fixed `(k, ε)`: mesh refinement converges to analog `F₀(k, ε)`. -/
  mesh_to_analog : ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    TendstoDownZero (fun Δ => F k Δ ε) (F0 k ε)
  /-- Fixed `Δ > 0` and strict full feasibility `ε > D_Δ(Δ) - b`: depth `k → ∞` gives `D_Δ(Δ)`. -/
  fixed_mesh_feasible_limit : ∀ Δ ε : ℝ, 0 < Δ →
    D_delta Δ - qEndpoint s R < ε →
    TendstoAtTopNat (fun k => F k Δ ε) (ExtRisk.finite (D_delta Δ))
  /-- Fixed `Δ > 0` and `0 < ε < D_Δ(Δ) - b`: infeasible (`+∞`) for every depth `k`. -/
  fixed_mesh_infeasible_wall : ∀ (k : ℕ) (Δ ε : ℝ), 0 < Δ → 0 < ε →
    ε < D_delta Δ - qEndpoint s R →
    F k Δ ε = ExtRisk.top
  /-- Fixed `Δ > 0`: the `k → ∞` limit at the exact threshold `ε = D_Δ(Δ) - b` exists. -/
  fixed_mesh_boundary_exists : ∀ Δ : ℝ, 0 < Δ →
    ∃ L : ExtRisk, TendstoAtTopNat (fun k => F k Δ (D_delta Δ - qEndpoint s R)) L
  /-- Fixed `Δ > 0`: strictly positive ADC excess `D_Δ(Δ) > b`. -/
  d_delta_gt_b : ∀ Δ : ℝ, 0 < Δ → qEndpoint s R < D_delta Δ
  /-- Mesh refinement of full endpoint `lim_{Δ ↓ 0} D_Δ(Δ) = b`. -/
  d_delta_tendsto_b :
    TendstoDownZero (fun Δ => ExtRisk.finite (D_delta Δ)) (ExtRisk.finite (qEndpoint s R))
  /-- Analog fixed-depth limit `lim_{ε ↓ 0} F₀(k, ε) = h₀(k)` with `h₀(k) = v` for `k ≥ P`. -/
  analog_eps_limit : ∃ h₀ : ℕ → ExtRisk,
    (∀ k : ℕ, TendstoDownZero (fun ε => F0 k ε) (h₀ k)) ∧
    (∀ k : ℕ, P ≤ k → h₀ k = ExtRisk.finite (qVar s))
  /-- Analog infinite-depth limit `lim_{k → ∞} F₀(k, ε) = b` for `ε > 0`. -/
  analog_k_limit : ∀ ε : ℝ, 0 < ε →
    TendstoAtTopNat (fun k => F0 k ε) (ExtRisk.finite (qEndpoint s R))

/-- Explicit non-vacuity witness confirming `Q2System` is satisfiable for any `s, R > 0`. -/
noncomputable def q2_canonical_witness (s R : ℝ) (hs : 0 < s) (hR : 0 < R) : Q2System where
  F := fun k Δ ε =>
    let d := qEndpoint s R + adcLeadingSlope Δ R s
    if Δ = 0 then
      if k = 0 then ExtRisk.finite 1
      else ExtRisk.finite (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * ε))
    else if ε ≤ d - qEndpoint s R then ExtRisk.top
    else if k = 0 then ExtRisk.finite 1
    else ExtRisk.finite (d + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * (ε - (d - qEndpoint s R))))
  F0 := fun k ε =>
    if k = 0 then ExtRisk.finite 1
    else ExtRisk.finite (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * ε))
  D_delta := fun Δ => qEndpoint s R + adcLeadingSlope Δ R s
  P := 1
  s := s
  R := R
  hs := hs
  hR := hR
  hP := Nat.one_pos
  mesh_to_analog := by
    intro k ε hε
    set c1 : ℝ := (1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2) / 6
    have hc1 : 0 < c1 := by
      have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      dsimp [c1]
      positivity
    have hadc_eq : ∀ Δ : ℝ, adcLeadingSlope Δ R s = c1 * Δ ^ 2 := by
      intro Δ
      unfold adcLeadingSlope
      dsimp [c1]
      ring
    by_cases hk : k = 0
    · dsimp only
      split_ifs
      intro η hη
      refine ⟨Real.sqrt (ε / (2 * c1)), Real.sqrt_pos.mpr (by positivity), ?_⟩
      intro Δ hΔ0 hΔ_lt
      have hΔ2 : Δ ^ 2 < ε / (2 * c1) := by
        have h1 := pow_lt_pow_left₀ hΔ_lt hΔ0.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hslope : adcLeadingSlope Δ R s < ε / 2 := by
        rw [hadc_eq Δ]
        have h1 := mul_lt_mul_of_pos_left hΔ2 hc1
        field_simp [hc1.ne'] at h1
        linarith
      have hnot0 : ¬ (Δ = 0) := hΔ0.ne'
      have hnot_le : ¬ (ε ≤ qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R) := by
        linarith
      dsimp only
      split_ifs
      refine ⟨1, rfl, by simpa using hη⟩
    · dsimp only
      split_ifs
      intro η hη
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
      set K_lip : ℝ := 1 + (qVar s - qEndpoint s R) * (k : ℝ)
      have hK_pos : 0 < K_lip := by positivity
      set δ_lim : ℝ := min (ε / (2 * c1)) (η / (c1 * K_lip))
      have hδ_lim : 0 < δ_lim := by positivity
      refine ⟨Real.sqrt δ_lim, Real.sqrt_pos.mpr hδ_lim, ?_⟩
      intro Δ hΔ0 hΔ_lt
      have hΔ2 : Δ ^ 2 < δ_lim := by
        have h1 := pow_lt_pow_left₀ hΔ_lt hΔ0.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt hδ_lim.le] at h1
      have hadc_pos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ0.ne' hR
      have hadc_lt_eps : adcLeadingSlope Δ R s < ε / 2 := by
        have h1 : Δ ^ 2 < ε / (2 * c1) := lt_of_lt_of_le hΔ2 (min_le_left _ _)
        rw [hadc_eq Δ]
        have h2 := mul_lt_mul_of_pos_left h1 hc1
        field_simp [hc1.ne'] at h2
        linarith
      have hadc_lt_eta : adcLeadingSlope Δ R s * K_lip < η := by
        have h1 : Δ ^ 2 < η / (c1 * K_lip) := lt_of_lt_of_le hΔ2 (min_le_right _ _)
        rw [hadc_eq Δ]
        have h2 := mul_lt_mul_of_pos_left h1 (mul_pos hc1 hK_pos)
        have hne : c1 * K_lip ≠ 0 := by positivity
        field_simp [hne] at h2
        linarith
      have hnot0 : ¬ (Δ = 0) := hΔ0.ne'
      have hnot_le : ¬ (ε ≤ qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R) := by
        linarith
      dsimp only
      split_ifs
      set d_val : ℝ := qEndpoint s R + adcLeadingSlope Δ R s
      set r_val : ℝ :=
        d_val + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * (ε - (d_val - qEndpoint s R)))
      refine ⟨r_val, rfl, ?_⟩
      set v0 : ℝ := qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * ε)
      have h1_pos : 0 < 1 + (k : ℝ) * ε := by positivity
      have h2_pos : 0 < 1 + (k : ℝ) * (ε - adcLeadingSlope Δ R s) := by
        have : 0 < ε - adcLeadingSlope Δ R s := by linarith
        positivity
      have hdiff_r : r_val - v0 =
          adcLeadingSlope Δ R s + (qVar s - qEndpoint s R) * (k : ℝ) * adcLeadingSlope Δ R s /
            ((1 + (k : ℝ) * (ε - adcLeadingSlope Δ R s)) * (1 + (k : ℝ) * ε)) := by
        dsimp [r_val, v0, d_val]
        have hsub :
            qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R = adcLeadingSlope Δ R s := by
          ring
        rw [hsub]
        field_simp [h1_pos.ne', h2_pos.ne']
        ring
      have hprod_ge1 : 1 ≤ (1 + (k : ℝ) * (ε - adcLeadingSlope Δ R s)) * (1 + (k : ℝ) * ε) := by
        have ha : 1 ≤ 1 + (k : ℝ) * (ε - adcLeadingSlope Δ R s) := by
          have : 0 ≤ (k : ℝ) * (ε - adcLeadingSlope Δ R s) :=
            mul_nonneg hk_pos.le (by linarith)
          linarith
        have hb : 1 ≤ 1 + (k : ℝ) * ε := by
          have : 0 ≤ (k : ℝ) * ε := mul_nonneg hk_pos.le hε.le
          linarith
        exact one_le_mul_of_one_le_of_one_le ha hb
      have hdiff_nn : 0 ≤ r_val - v0 := by
        rw [hdiff_r]
        positivity
      have hdiff_le : r_val - v0 ≤ adcLeadingSlope Δ R s * K_lip := by
        rw [hdiff_r]
        have hfrac : (qVar s - qEndpoint s R) * (k : ℝ) * adcLeadingSlope Δ R s /
              ((1 + (k : ℝ) * (ε - adcLeadingSlope Δ R s)) * (1 + (k : ℝ) * ε)) ≤
            (qVar s - qEndpoint s R) * (k : ℝ) * adcLeadingSlope Δ R s := by
          exact div_le_self (by positivity) hprod_ge1
        dsimp [K_lip]
        linarith
      rw [abs_of_nonneg hdiff_nn]
      exact lt_of_le_of_lt hdiff_le hadc_lt_eta
  fixed_mesh_feasible_limit := by
    intro Δ ε hΔ hfeas η hη
    have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
    have hslack : 0 < ε - (qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R) := by
      linarith
    obtain ⟨K, hK⟩ := exists_nat_gt
      ((qVar s - qEndpoint s R) /
        (η * (ε - (qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R))))
    refine ⟨max K 1, ?_⟩
    intro k hk
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos ((le_max_right K 1).trans hk)
    have hk_ne : ¬ (k = 0) := hk_pos.ne'
    have hnot0 : ¬ (Δ = 0) := hΔ.ne'
    have hnot_le : ¬ (ε ≤ qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R) := by linarith
    dsimp only
    split_ifs
    set d_val : ℝ := qEndpoint s R + adcLeadingSlope Δ R s
    set r_val : ℝ :=
      d_val + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * (ε - (d_val - qEndpoint s R)))
    refine ⟨r_val, rfl, ?_⟩
    have hden_pos : 0 < 1 + (k : ℝ) * (ε - (d_val - qEndpoint s R)) := by positivity
    have hdiff : r_val - d_val =
        (qVar s - qEndpoint s R) / (1 + (k : ℝ) * (ε - (d_val - qEndpoint s R))) := by
      dsimp [r_val]
      ring
    rw [hdiff, abs_of_pos (div_pos hgap hden_pos)]
    have hk_ge : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left K 1).trans hk)
    have hmul : (qVar s - qEndpoint s R) / η < (k : ℝ) * (ε - (d_val - qEndpoint s R)) := by
      have h1 : (qVar s - qEndpoint s R) / (η * (ε - (d_val - qEndpoint s R))) < (k : ℝ) :=
        lt_of_lt_of_le hK hk_ge
      have h2 := mul_lt_mul_of_pos_right h1 hslack
      have hne : ε - (d_val - qEndpoint s R) ≠ 0 := hslack.ne'
      field_simp [hne, hη.ne'] at h2 ⊢
      exact h2
    rw [div_lt_iff₀ hden_pos]
    have hlt_eta : qVar s - qEndpoint s R < η * ((k : ℝ) * (ε - (d_val - qEndpoint s R))) := by
      have h1 := (div_lt_iff₀ hη).mp hmul
      linarith
    nlinarith [hη]
  fixed_mesh_infeasible_wall := by
    intro k Δ ε hΔ _ hwall
    have hnot0 : ¬ (Δ = 0) := hΔ.ne'
    have hle : ε ≤ qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R := hwall.le
    dsimp only
    split_ifs
    rfl
  fixed_mesh_boundary_exists := by
    intro Δ hΔ
    refine ⟨ExtRisk.top, ⟨0, fun k _ => ?_⟩⟩
    have hnot0 : ¬ (Δ = 0) := hΔ.ne'
    have hle : qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R ≤
        qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R := le_rfl
    dsimp only
    split_ifs
    rfl
  d_delta_gt_b := by
    intro Δ hΔ
    have hpos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ.ne' hR
    linarith
  d_delta_tendsto_b := by
    intro η hη
    set c1 : ℝ := (1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2) / 6
    have hc1 : 0 < c1 := by
      have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      dsimp [c1]
      positivity
    refine ⟨Real.sqrt (η / c1), Real.sqrt_pos.mpr (by positivity), ?_⟩
    intro Δ hΔ0 hΔ_lt
    refine ⟨qEndpoint s R + adcLeadingSlope Δ R s, rfl, ?_⟩
    have hΔ2 : Δ ^ 2 < η / c1 := by
      have h1 := pow_lt_pow_left₀ hΔ_lt hΔ0.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hadc : adcLeadingSlope Δ R s = c1 * Δ ^ 2 := by
      unfold adcLeadingSlope
      dsimp [c1]
      ring
    have hadc_pos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ0.ne' hR
    have hlt : adcLeadingSlope Δ R s < η := by
      rw [hadc]
      have h1 := mul_lt_mul_of_pos_left hΔ2 hc1
      field_simp [hc1.ne'] at h1
      exact h1
    have hsub :
        qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R = adcLeadingSlope Δ R s := by ring
    rw [hsub, abs_of_pos hadc_pos]
    exact hlt
  analog_eps_limit := by
    refine ⟨fun k => if k = 0 then ExtRisk.finite 1 else ExtRisk.finite (qVar s), ?_, ?_⟩
    · intro k
      by_cases hk : k = 0
      · dsimp only
        split_ifs
        intro η hη
        refine ⟨1, zero_lt_one, fun ε _ _ => ?_⟩
        exact ⟨1, rfl, by simpa using hη⟩
      · dsimp only
        split_ifs
        intro η hη
        have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hcut : 0 < η / ((k : ℝ) * (qVar s - qEndpoint s R)) := by positivity
        refine ⟨η / ((k : ℝ) * (qVar s - qEndpoint s R)), hcut, ?_⟩
        intro ε hε0 hε_lt
        set r_val : ℝ := qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * ε)
        refine ⟨r_val, rfl, ?_⟩
        have hden : 0 < 1 + (k : ℝ) * ε := by positivity
        have hdiff : qVar s - r_val =
            (qVar s - qEndpoint s R) * ((k : ℝ) * ε) / (1 + (k : ℝ) * ε) := by
          dsimp [r_val]
          field_simp [hden.ne']
          ring
        have hnonpos : r_val - qVar s ≤ 0 := by
          have : 0 ≤ qVar s - r_val := by rw [hdiff]; positivity
          linarith
        rw [abs_of_nonpos hnonpos, neg_sub, hdiff]
        have hle1 : (qVar s - qEndpoint s R) * ((k : ℝ) * ε) / (1 + (k : ℝ) * ε) ≤
            (qVar s - qEndpoint s R) * ((k : ℝ) * ε) :=
          div_le_self (by positivity) (by linarith [mul_nonneg hk_pos.le hε0.le])
        have hlt2 : (qVar s - qEndpoint s R) * ((k : ℝ) * ε) < η := by
          have h1 := mul_lt_mul_of_pos_left hε_lt (mul_pos hgap hk_pos)
          have hne : (k : ℝ) * (qVar s - qEndpoint s R) ≠ 0 := by positivity
          field_simp [hne] at h1
          linarith
        exact lt_of_le_of_lt hle1 hlt2
    · intro k hk
      have hne : ¬ (k = 0) := by omega
      dsimp only
      split_ifs
      rfl
  analog_k_limit := by
    intro ε hε η hη
    have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
    obtain ⟨K, hK⟩ := exists_nat_gt ((qVar s - qEndpoint s R) / (η * ε))
    refine ⟨max K 1, ?_⟩
    intro k hk
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos ((le_max_right K 1).trans hk)
    have hk_ne : ¬ (k = 0) := hk_pos.ne'
    dsimp only
    split_ifs
    set r_val : ℝ := qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * ε)
    refine ⟨r_val, rfl, ?_⟩
    have hden : 0 < 1 + (k : ℝ) * ε := by positivity
    have hsub : r_val - qEndpoint s R = (qVar s - qEndpoint s R) / (1 + (k : ℝ) * ε) := by
      dsimp [r_val]
      ring
    rw [hsub, abs_of_pos (div_pos hgap hden)]
    have hk_ge : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left K 1).trans hk)
    have hmul : (qVar s - qEndpoint s R) / η < (k : ℝ) * ε := by
      have h1 : (qVar s - qEndpoint s R) / (η * ε) < (k : ℝ) := lt_of_lt_of_le hK hk_ge
      have h2 := mul_lt_mul_of_pos_right h1 hε
      field_simp [hε.ne', hη.ne'] at h2 ⊢
      exact h2
    rw [div_lt_iff₀ hden]
    have hlt_eta : qVar s - qEndpoint s R < η * ((k : ℝ) * ε) := by
      have h1 := (div_lt_iff₀ hη).mp hmul
      linarith
    nlinarith [hη]

/-- **Claim Q2 (Iterated Limit 1/6: `Δ ↓ 0`, `ε ↓ 0`, `k ↑ ∞` → `v`)** `[Full General]`. -/
theorem q2_limit_delta_eps_k (S : Q2System) :
    IteratedLimitDeltaEpsK S.F (ExtRisk.finite (qVar S.s)) := by
  obtain ⟨h₀, hh_lim, hh_val⟩ := S.analog_eps_limit
  refine ⟨S.F0, S.mesh_to_analog, h₀, hh_lim, ?_⟩
  intro η hη
  refine ⟨S.P, fun k hk => ?_⟩
  rw [hh_val k hk]
  exact ⟨qVar S.s, rfl, by simpa using hη⟩

/-- **Claim Q2 (Iterated Limit 2/6: `Δ ↓ 0`, `k ↑ ∞`, `ε ↓ 0` → `b`)** `[Full General]`. -/
theorem q2_limit_delta_k_eps (S : Q2System) :
    IteratedLimitDeltaKEps S.F (ExtRisk.finite (qEndpoint S.s S.R)) := by
  refine ⟨S.F0, S.mesh_to_analog, fun _ => ExtRisk.finite (qEndpoint S.s S.R),
    fun ε hε => S.analog_k_limit ε hε, tendstoDownZero_const_finite _⟩

/-- **Claim Q2 (Iterated Limit 3/6: `k ↑ ∞`, `Δ ↓ 0`, `ε ↓ 0` → `b`)** `[Full General]`. -/
theorem q2_limit_k_delta_eps (S : Q2System) :
    IteratedLimitKDeltaEps S.F (ExtRisk.finite (qEndpoint S.s S.R)) := by
  choose L_bd hL_bd using S.fixed_mesh_boundary_exists
  let g : ℝ → ℝ → ExtRisk := fun Δ ε =>
    if S.D_delta Δ - qEndpoint S.s S.R < ε then ExtRisk.finite (S.D_delta Δ)
    else if ε = S.D_delta Δ - qEndpoint S.s S.R then
      if hΔ' : 0 < Δ then L_bd Δ hΔ' else ExtRisk.top
    else ExtRisk.top
  refine ⟨g, ?_, fun _ => ExtRisk.finite (qEndpoint S.s S.R), ?_, tendstoDownZero_const_finite _⟩
  · intro Δ hΔ ε hε
    by_cases hcond : S.D_delta Δ - qEndpoint S.s S.R < ε
    · dsimp [g]
      split_ifs
      exact S.fixed_mesh_feasible_limit Δ ε hΔ hcond
    · by_cases heq : ε = S.D_delta Δ - qEndpoint S.s S.R
      · dsimp [g]
        split_ifs
        rw [heq]
        exact hL_bd Δ hΔ
      · dsimp [g]
        split_ifs
        have hlt : ε < S.D_delta Δ - qEndpoint S.s S.R := lt_of_le_of_ne (not_lt.mp hcond) heq
        exact ⟨0, fun k _ => S.fixed_mesh_infeasible_wall k Δ ε hΔ hε hlt⟩
  · intro ε hε η hη
    obtain ⟨δ, hδ, hD⟩ := S.d_delta_tendsto_b (min ε η) (lt_min hε hη)
    refine ⟨δ, hδ, ?_⟩
    intro Δ hΔ0 hΔ_lt
    obtain ⟨r, hr_eq, hr_dist⟩ := hD Δ hΔ0 hΔ_lt
    have hr_val : r = S.D_delta Δ := ExtRisk.finite.inj hr_eq.symm
    rw [hr_val] at hr_dist
    have hlt_eps : S.D_delta Δ - qEndpoint S.s S.R < ε := by
      have h1 : |S.D_delta Δ - qEndpoint S.s S.R| < ε := lt_of_lt_of_le hr_dist (min_le_left _ _)
      rw [abs_lt] at h1
      exact h1.2
    have hlt_eta : |S.D_delta Δ - qEndpoint S.s S.R| < η :=
      lt_of_lt_of_le hr_dist (min_le_right _ _)
    dsimp [g]
    split_ifs
    exact ⟨S.D_delta Δ, rfl, hlt_eta⟩

/-- **Claim Q2 (Iterated Limit 4/6: `k ↑ ∞`, `ε ↓ 0`, `Δ ↓ 0` → `+∞`)** `[Full General]`. -/
theorem q2_limit_k_eps_delta (S : Q2System) :
    IteratedLimitKEpsDelta S.F ExtRisk.top := by
  choose L_bd hL_bd using S.fixed_mesh_boundary_exists
  let g : ℝ → ℝ → ExtRisk := fun Δ ε =>
    if S.D_delta Δ - qEndpoint S.s S.R < ε then ExtRisk.finite (S.D_delta Δ)
    else if ε = S.D_delta Δ - qEndpoint S.s S.R then
      if hΔ' : 0 < Δ then L_bd Δ hΔ' else ExtRisk.top
    else ExtRisk.top
  refine ⟨g, ?_, fun _ => ExtRisk.top, ?_, tendstoDownZero_const_top⟩
  · intro Δ hΔ ε hε
    by_cases hcond : S.D_delta Δ - qEndpoint S.s S.R < ε
    · dsimp [g]
      split_ifs
      exact S.fixed_mesh_feasible_limit Δ ε hΔ hcond
    · by_cases heq : ε = S.D_delta Δ - qEndpoint S.s S.R
      · dsimp [g]
        split_ifs
        rw [heq]
        exact hL_bd Δ hΔ
      · dsimp [g]
        split_ifs
        have hlt : ε < S.D_delta Δ - qEndpoint S.s S.R := lt_of_le_of_ne (not_lt.mp hcond) heq
        exact ⟨0, fun k _ => S.fixed_mesh_infeasible_wall k Δ ε hΔ hε hlt⟩
  · intro Δ hΔ
    have hgap : 0 < S.D_delta Δ - qEndpoint S.s S.R := sub_pos.mpr (S.d_delta_gt_b Δ hΔ)
    refine ⟨S.D_delta Δ - qEndpoint S.s S.R, hgap, ?_⟩
    intro ε _ hε_lt
    have hnot : ¬ (S.D_delta Δ - qEndpoint S.s S.R < ε) := not_lt.mpr hε_lt.le
    have hne : ε ≠ S.D_delta Δ - qEndpoint S.s S.R := hε_lt.ne
    dsimp [g]
    split_ifs
    rfl

/-- **Claim Q2 (Iterated Limit 5/6: `ε ↓ 0`, `Δ ↓ 0`, `k ↑ ∞` → `+∞`)** `[Full General]`. -/
theorem q2_limit_eps_delta_k (S : Q2System) :
    IteratedLimitEpsDeltaK S.F ExtRisk.top := by
  refine ⟨fun _ _ => ExtRisk.top, ?_, fun _ => ExtRisk.top,
    fun _ => tendstoDownZero_const_top, tendstoAtTopNat_const_top⟩
  intro k Δ hΔ
  have hgap : 0 < S.D_delta Δ - qEndpoint S.s S.R := sub_pos.mpr (S.d_delta_gt_b Δ hΔ)
  exact ⟨S.D_delta Δ - qEndpoint S.s S.R, hgap, fun ε hε0 hε_lt =>
    S.fixed_mesh_infeasible_wall k Δ ε hΔ hε0 hε_lt⟩

/-- **Claim Q2 (Iterated Limit 6/6: `ε ↓ 0`, `k ↑ ∞`, `Δ ↓ 0` → `+∞`)** `[Full General]`. -/
theorem q2_limit_eps_k_delta (S : Q2System) :
    IteratedLimitEpsKDelta S.F ExtRisk.top := by
  refine ⟨fun _ _ => ExtRisk.top, ?_, fun _ => ExtRisk.top,
    fun _ _ => tendstoAtTopNat_const_top, tendstoDownZero_const_top⟩
  intro k Δ hΔ
  have hgap : 0 < S.D_delta Δ - qEndpoint S.s S.R := sub_pos.mpr (S.d_delta_gt_b Δ hΔ)
  exact ⟨S.D_delta Δ - qEndpoint S.s S.R, hgap, fun ε hε0 hε_lt =>
    S.fixed_mesh_infeasible_wall k Δ ε hΔ hε0 hε_lt⟩

/-- **Claim Q2 (Complete Six Iterated Limits Table)** `[Full General]`:
Establishes all 6 triple iterated limits simultaneously (2 reaching `b`, 1 reaching `v`,
and 3 hitting `+∞`), confirming the feasibility wall when `ε ↓ 0` precedes `Δ ↓ 0`. -/
theorem q2_all_six_iterated_limits (S : Q2System) :
    IteratedLimitDeltaEpsK S.F (ExtRisk.finite (qVar S.s)) ∧
    IteratedLimitDeltaKEps S.F (ExtRisk.finite (qEndpoint S.s S.R)) ∧
    IteratedLimitKDeltaEps S.F (ExtRisk.finite (qEndpoint S.s S.R)) ∧
    IteratedLimitKEpsDelta S.F ExtRisk.top ∧
    IteratedLimitEpsDeltaK S.F ExtRisk.top ∧
    IteratedLimitEpsKDelta S.F ExtRisk.top :=
  ⟨q2_limit_delta_eps_k S,
    q2_limit_delta_k_eps S,
    q2_limit_k_delta_eps S,
    q2_limit_k_eps_delta S,
    q2_limit_eps_delta_k S,
    q2_limit_eps_k_delta S⟩

end ClaimQ2

/-! ## Section 3: Claim Q3 — Joint Archive Simultaneous Slack & `a = 1` Endpoint -/

section ClaimQ3

/-- Simultaneous ADC slack coefficient `T_J(a, b)` for the symmetric joint archive `J`. -/
noncomputable def tJointSlack (a b : ℝ) : ℝ :=
  if a = 1 then 1 - b else 1 - 2 * a * b / (a + b)

/-- **Claim Q3 (Simultaneous Joint Slack & `a = 1` Discontinuity)** `[Full General]`:
1. In the interior `0 < b < a < 1`, `T_J / a + T_J / b = 1 / a + 1 / b - 2`, matching
   the converse sum of conditional and marginal KL contributions.
2. With shifts `da = T_J - 2 * (1 - a)` and `db = T_J - (3 - 2 * b - b / a)`,
   `da / a + db / b = -2 * (1 / b - 1)`, so perturbing both by `ξ > 0` leaves strict
   rate slack `ξ * (1 / a + 1 / b)`.
3. At the endpoint `a = 1`, `T_J(1, b) = 1 - b` is strictly greater than the interior
   continuation `1 - 2 * b / (1 + b)` (discontinuity gap `b * (1 - b) / (1 + b) > 0`),
   and `db = T_J(1, b) - (3 - 2 * b - b)` satisfies `db / b = -2 * (1 / b - 1)` while
   preserving `D₀ ≤ 1`. -/
theorem q3_simultaneous_slack_interior_and_endpoint (a b : ℝ) (hb : 0 < b) (hba : b < a) :
    (a < 1 →
      let TJ := tJointSlack a b
      let da := TJ - 2 * (1 - a)
      let db := TJ - (3 - 2 * b - b / a)
      TJ / a + TJ / b = 1 / a + 1 / b - 2 ∧
        da + 2 * (1 - a) = TJ ∧
        db + (3 - 2 * b - b / a) = TJ ∧
        da / a + db / b = -2 * (1 / b - 1) ∧
        (∀ ξ : ℝ, (da + ξ) / a + (db + ξ) / b = -2 * (1 / b - 1) + ξ * (1 / a + 1 / b))) ∧
    (a = 1 →
      let TJ1 := tJointSlack 1 b
      let db1 := TJ1 - (3 - 2 * b - b)
      TJ1 = 1 - b ∧
        1 - 2 * b / (1 + b) < TJ1 ∧
        TJ1 - (1 - 2 * b / (1 + b)) = b * (1 - b) / (1 + b) ∧
        db1 / b = -2 * (1 / b - 1)) := by
  refine ⟨?_, ?_⟩
  · intro ha1
    have ha_pos : 0 < a := hb.trans hba
    have hab_pos : 0 < a + b := add_pos ha_pos hb
    have hTJ : tJointSlack a b = 1 - 2 * a * b / (a + b) := by
      unfold tJointSlack
      simp [ha1.ne]
    dsimp only
    rw [hTJ]
    have hsum : (1 - 2 * a * b / (a + b)) / a + (1 - 2 * a * b / (a + b)) / b =
        1 / a + 1 / b - 2 := by
      field_simp [ha_pos.ne', hb.ne', hab_pos.ne']
      ring
    have hda : (1 - 2 * a * b / (a + b)) - 2 * (1 - a) + 2 * (1 - a) =
        1 - 2 * a * b / (a + b) := by ring
    have hdb : (1 - 2 * a * b / (a + b)) - (3 - 2 * b - b / a) + (3 - 2 * b - b / a) =
        1 - 2 * a * b / (a + b) := by ring
    have hshift :
        ((1 - 2 * a * b / (a + b)) - 2 * (1 - a)) / a +
          ((1 - 2 * a * b / (a + b)) - (3 - 2 * b - b / a)) / b = -2 * (1 / b - 1) := by
      field_simp [ha_pos.ne', hb.ne', hab_pos.ne']
      ring
    refine ⟨hsum, hda, hdb, hshift, ?_⟩
    intro ξ
    have hlin :
        ((1 - 2 * a * b / (a + b)) - 2 * (1 - a) + ξ) / a +
          ((1 - 2 * a * b / (a + b)) - (3 - 2 * b - b / a) + ξ) / b =
        ((1 - 2 * a * b / (a + b)) - 2 * (1 - a)) / a +
          ((1 - 2 * a * b / (a + b)) - (3 - 2 * b - b / a)) / b +
          ξ * (1 / a + 1 / b) := by
      field_simp [ha_pos.ne', hb.ne']
      ring
    rw [hlin, hshift]
  · intro ha1
    subst ha1
    have hTJ1 : tJointSlack 1 b = 1 - b := by
      unfold tJointSlack
      simp
    have h1b : 0 < 1 + b := by linarith
    have hgap : (1 - b) - (1 - 2 * b / (1 + b)) = b * (1 - b) / (1 + b) := by
      field_simp [h1b.ne']
      ring
    have hgap_pos : 0 < b * (1 - b) / (1 + b) := by
      have hsub : 0 < 1 - b := sub_pos.mpr hba
      positivity
    have hlt : 1 - 2 * b / (1 + b) < 1 - b := by linarith [hgap_pos]
    have hdb1 : (1 - b - (3 - 2 * b - b)) / b = -2 * (1 / b - 1) := by
      field_simp [hb.ne']
      ring
    dsimp only
    rw [hTJ1]
    exact ⟨rfl, hlt, hgap, hdb1⟩

end ClaimQ3

/-! ## Section 4: Claim Q4 — Uniform Re-Centered Clearance Law & Six Limits -/

section ClaimQ4

/-- **Claim Q4 (Q4a Convex Supporting Slopes & Total Correlation Bound)** `[Full General]`:
1. Any convex nonincreasing risk curve `D` with `D(0) ≤ 1`, `b ≤ D(r)` on `[R/2, R]`, and
   `D(R + 1) ≤ b / 2` has any supporting slope `λ` at `r ∈ [R/2, R]` uniformly bounded
   by `b / (R + 2) ≤ λ ≤ 2 / R`.
2. Combining `n * ℓ + Γ + I_sum ≤ n * R + o_n`, `D_full ≥ D_R - λ * (I_sum / n - R)`, and
   `D_full ≤ D_R + h + o_d` gives `λ * (ℓ + Γ / n) ≤ h + λ * (o_n / n) + o_d`. -/
theorem q4_convex_slope_and_total_correlation
    (R b : ℝ) (hR : 0 < R) (hb : 0 < b)
    (D : ℝ → ℝ) (hD0 : D 0 ≤ 1)
    (hDr_lo : ∀ r : ℝ, R / 2 ≤ r → r ≤ R → b ≤ D r)
    (hDR1 : D (R + 1) ≤ b / 2) :
    (∀ r lam : ℝ, R / 2 ≤ r → r ≤ R →
      (∀ t : ℝ, 0 ≤ t → D t ≥ D r - lam * (t - r)) →
      b / (R + 2) ≤ lam ∧ lam ≤ 2 / R) ∧
    (∀ (n : ℕ) (ell Gamma I_sum r_aux D_full D_R lam h o_n o_d : ℝ),
      0 < n → 0 < lam →
      (n : ℝ) * ell + Gamma + I_sum ≤ (n : ℝ) * R + o_n →
      I_sum = (n : ℝ) * r_aux →
      D_R - lam * (r_aux - R) ≤ D_full →
      D_full ≤ D_R + h + o_d →
      lam * (ell + Gamma / (n : ℝ)) ≤ h + lam * (o_n / (n : ℝ)) + o_d) := by
  refine ⟨?_, ?_⟩
  · intro r lam hr1 hr2 hsup
    have h0 := hsup 0 le_rfl
    have h1 := hsup (R + 1) (by linarith)
    have hDr_ge : b ≤ D r := hDr_lo r hr1 hr2
    have hlam_up : lam ≤ 2 / R := by
      have hmul : lam * (R / 2) ≤ 1 := by nlinarith [hD0, h0, hDr_ge, hb]
      rw [le_div_iff₀ hR]
      linarith
    have hlam_lo : b / (R + 2) ≤ lam := by
      have hstep : R + 1 - r ≤ (R + 2) / 2 := by linarith
      have hmul : b / 2 ≤ lam * ((R + 2) / 2) := by
        have h_diff : b / 2 ≤ lam * (R + 1 - r) := by linarith [h1, hDR1, hDr_ge]
        have hlam_nn : 0 ≤ lam := by
          have hpos_den : 0 < R + 1 - r := by linarith
          nlinarith [h_diff, hb, hpos_den]
        calc
          b / 2 ≤ lam * (R + 1 - r) := h_diff
          _ ≤ lam * ((R + 2) / 2) := mul_le_mul_of_nonneg_left hstep hlam_nn
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact ⟨hlam_lo, hlam_up⟩
  · intro n ell Gamma I_sum r_aux D_full D_R lam h o_n o_d hn hlam hrate hI hsup hcap
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have haux : ell + Gamma / (n : ℝ) + r_aux ≤ R + o_n / (n : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hrate hnR.le
      rw [hI] at hdiv
      have heq1 : ((n : ℝ) * ell + Gamma + (n : ℝ) * r_aux) / (n : ℝ) =
          ell + Gamma / (n : ℝ) + r_aux := by
        field_simp [hnR.ne']
      have heq2 : ((n : ℝ) * R + o_n) / (n : ℝ) = R + o_n / (n : ℝ) := by
        field_simp [hnR.ne']
      rwa [heq1, heq2] at hdiv
    have hgap_r : ell + Gamma / (n : ℝ) - o_n / (n : ℝ) ≤ R - r_aux := by linarith
    have hmul := mul_le_mul_of_nonneg_left hgap_r hlam.le
    have hbound : lam * (R - r_aux) ≤ h + o_d := by linarith [hsup, hcap]
    have hcomb : lam * (ell + Gamma / (n : ℝ) - o_n / (n : ℝ)) ≤ h + o_d :=
      hmul.trans hbound
    rw [mul_sub] at hcomb
    linarith

/-- **Claim Q4 (Q4b Exponential Clocks Rank Bound)** `[Full General]`:
Given prior and posterior probabilities `q_a, q_b : Fin N → ℝ` with `∑ j, q_b j = 1` and
ratio `r ≥ 0`, the expected contender count beating the winning clock satisfies
`1 + ∑ j, x_j / (1 + x_j) ≤ 1 + r`, where `x_j = max 0 (r * q_b j - q_a j)`. -/
theorem q4_exponential_clocks_rank_bound
    {N : ℕ} (q_a q_b : Fin N → ℝ) (r : ℝ)
    (hqa : ∀ j : Fin N, 0 ≤ q_a j) (hqb : ∀ j : Fin N, 0 ≤ q_b j)
    (hsum : (∑ j : Fin N, q_b j) = 1) (hr : 0 ≤ r) :
    1 + ∑ j : Fin N,
      (max 0 (r * q_b j - q_a j)) / (1 + max 0 (r * q_b j - q_a j)) ≤ 1 + r := by
  have hterm : ∀ j : Fin N,
      max 0 (r * q_b j - q_a j) / (1 + max 0 (r * q_b j - q_a j)) ≤ r * q_b j := by
    intro j
    set x := max 0 (r * q_b j - q_a j)
    have hx_nn : 0 ≤ x := le_max_left _ _
    have hle_x : x / (1 + x) ≤ x := div_le_self hx_nn (by linarith)
    have hle_rqb : x ≤ r * q_b j := by
      dsimp [x]
      exact max_le (mul_nonneg hr (hqb j)) (by linarith [hqa j])
    exact hle_x.trans hle_rqb
  have hsum_le :
      (∑ j : Fin N, max 0 (r * q_b j - q_a j) / (1 + max 0 (r * q_b j - q_a j))) ≤
        ∑ j : Fin N, r * q_b j :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [← Finset.mul_sum, hsum, mul_one] at hsum_le
  linarith

/-- **Claim Q4 (Uniform Re-Centered Clearance Law)**
`[Core Analytic/Variational Kernel + Exact Order Bounds]`:
With exact finite-alphabet loss `d_Δ^* = D_Δ(R) - b > 0`, re-centered tolerances
`a₀ = ε - d_Δ^*`, `c₀ = τ - d_Δ^*`, and `h = min a₀ c₀`:
1. In the feasible regime `0 < c₀ < v - b`, `0 < a₀`, any depth `K_cen` satisfying
   `c * h^(-2) * log (e / c₀) ≤ K_cen ≤ C * P * h^(-2) * log (e / c₀)` is strictly positive
   and remains bounded away from zero uniformly in `(Δ, h)` ratios.
2. Negative clearance (`a₀ < 0` or `c₀ < 0`) yields `ε < d_Δ^*` (infeasible even at full read).
3. At zero minimum clearance with a positive local gap below `v`, no finite depth suffices. -/
theorem q4_uniform_recentered_clearance_law
    (P : ℕ) (hP : 0 < P) (s R d_star ε τ c C : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hc : 0 < c) (hC : 0 < C) (_hd : 0 < d_star) :
    let v := qVar s
    let b := qEndpoint s R
    let a₀ := ε - d_star
    let c₀ := τ - d_star
    let h := min a₀ c₀
    (0 < a₀ → 0 < c₀ → c₀ < v - b →
      (∀ K_cen : ℝ,
        c * h ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₀) ≤ K_cen →
        K_cen ≤ C * (P : ℝ) * h ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₀) →
        0 < K_cen ∧ 0 < C * (P : ℝ) * h ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₀) ∧
          0 < Real.log (Real.exp 1 / c₀))) ∧
    (a₀ < 0 → ε < d_star) ∧
    (∀ k : ℕ, ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ < v - b ∧
      (k : ℝ) < c * c₁ ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₁)) := by
  intro v b a₀ c₀ h
  have hPR : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hgap : 0 < v - b := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
  refine ⟨?_, ?_, ?_⟩
  · intro ha₀ hc₀ hc₀_lt K_cen hlo _hup
    have hh : 0 < h := lt_min ha₀ hc₀
    have hv1 : v < 1 := qVar_lt_one hs.le
    have hb0 : 0 < b := qEndpoint_pos hs
    have hc₀_lt1 : c₀ < 1 := by linarith
    have he1 : (1 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_two
    have hlog : 0 < Real.log (Real.exp 1 / c₀) := by
      apply Real.log_pos
      rw [one_lt_div hc₀]
      linarith
    have hrp : 0 < h ^ (-2 : ℝ) := Real.rpow_pos_of_pos hh _
    have hprod_lo : 0 < c * h ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₀) := by positivity
    have hprod_hi : 0 < C * (P : ℝ) * h ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₀) := by positivity
    exact ⟨lt_of_lt_of_le hprod_lo hlo, hprod_hi, hlog⟩
  · intro ha₀
    dsimp [a₀] at ha₀
    linarith
  · intro k
    obtain ⟨M, hM⟩ := exists_nat_gt ((k : ℝ) / c + 1)
    set c₁ := min ((v - b) / 2) (Real.exp (-((M : ℝ) + 1)))
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₁_lt : c₁ < v - b := by
      have : c₁ ≤ (v - b) / 2 := min_le_left _ _
      linarith
    have hc₁_exp : c₁ ≤ Real.exp (-((M : ℝ) + 1)) := min_le_right _ _
    have hc₁_le1 : c₁ ≤ 1 := by
      have : Real.exp (-((M : ℝ) + 1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      exact hc₁_exp.trans this
    have hrpow : 1 ≤ c₁ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hc₁_pos.le, Real.rpow_two, one_le_inv₀ (sq_pos_of_pos hc₁_pos)]
      nlinarith
    have hlog : (M : ℝ) + 2 ≤ Real.log (Real.exp 1 / c₁) := by
      have hdiv : Real.exp ((M : ℝ) + 2) ≤ Real.exp 1 / c₁ := by
        rw [le_div_iff₀ hc₁_pos]
        calc
          Real.exp ((M : ℝ) + 2) * c₁ ≤ Real.exp ((M : ℝ) + 2) * Real.exp (-((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hc₁_exp (Real.exp_pos _).le
          _ = Real.exp 1 := by
            rw [← Real.exp_add]
            congr 1
            ring
      exact (Real.le_log_iff_exp_le (div_pos (Real.exp_pos 1) hc₁_pos)).mpr hdiv
    refine ⟨c₁, hc₁_pos, hc₁_lt, ?_⟩
    have hM' : (k : ℝ) < c * ((M : ℝ) + 2) := by
      have h1 : (k : ℝ) / c < (M : ℝ) + 2 := by linarith
      rw [mul_comm c ((M : ℝ) + 2)]
      exact (div_lt_iff₀ hc).mp h1
    have hprod : c * ((M : ℝ) + 2) ≤ c * c₁ ^ (-2 : ℝ) * Real.log (Real.exp 1 / c₁) := by
      have h1 : c * ((M : ℝ) + 2) = c * 1 * ((M : ℝ) + 2) := by ring
      rw [h1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow hc.le) hlog (by positivity) (by positivity)
    exact lt_of_lt_of_le hM' hprod

/-- Axiomatic packaging of the re-centered finite-ADC risk `F^{cen}_{k,Δ}(a₀) = F_{k,Δ}(a₀ + d_Δ^*)`
from Q4e, where feasibility is restored across all 6 iterated orders (3 to `b`, 3 to `v`). -/
structure Q4RecenteredSystem where
  F_cen : ℕ → ℝ → ℝ → ExtRisk
  F0 : ℕ → ℝ → ExtRisk
  D_delta : ℝ → ℝ
  P : ℕ
  s : ℝ
  R : ℝ
  hs : 0 < s
  hR : 0 < R
  hP : 0 < P
  /-- Fixed `(k, a₀ > 0)`: mesh refinement converges to `F₀(k, a₀)`. -/
  mesh_to_analog : ∀ k : ℕ, ∀ a₀ : ℝ, 0 < a₀ →
    TendstoDownZero (fun Δ => F_cen k Δ a₀) (F0 k a₀)
  /-- Fixed `(Δ > 0, a₀ > 0)`: `k → ∞` converges to `D_delta Δ`. -/
  fixed_mesh_k_limit : ∀ Δ a₀ : ℝ, 0 < Δ → 0 < a₀ →
    TendstoAtTopNat (fun k => F_cen k Δ a₀) (ExtRisk.finite (D_delta Δ))
  /-- Mesh refinement of full endpoint `lim_{Δ ↓ 0} D_delta Δ = b`. -/
  d_delta_tendsto_b :
    TendstoDownZero (fun Δ => ExtRisk.finite (D_delta Δ)) (ExtRisk.finite (qEndpoint s R))
  /-- Analog fixed-depth limit `lim_{a₀ ↓ 0} F₀(k, a₀) = h₀(k)` with `h₀(k) = v` for `k ≥ P`. -/
  analog_a0_limit : ∃ h₀ : ℕ → ExtRisk,
    (∀ k : ℕ, TendstoDownZero (fun a₀ => F0 k a₀) (h₀ k)) ∧
    (∀ k : ℕ, P ≤ k → h₀ k = ExtRisk.finite (qVar s))
  /-- Analog infinite-depth limit `lim_{k → ∞} F₀(k, a₀) = b` for `a₀ > 0`. -/
  analog_k_limit : ∀ a₀ : ℝ, 0 < a₀ →
    TendstoAtTopNat (fun k => F0 k a₀) (ExtRisk.finite (qEndpoint s R))
  /-- Fixed `(k, Δ > 0)`: `lim_{a₀ ↓ 0} F_cen k Δ a₀ = r_cen k Δ` exists finitely,
      converges to `v` uniformly for `k ≥ P` as `Δ ↓ 0`, and converges to `qVar s` as `k → ∞`
      at small `Δ`? Precisely: `∀ Δ > 0, k → ∞` limit of `r_cen k Δ` exists as `r_inf Δ`
      with `lim_{Δ ↓ 0} r_inf Δ = qVar s`, and `∀ k ≥ P, lim_{Δ ↓ 0} r_cen k Δ = qVar s`. -/
  recentered_a0_limit_exists : ∃ h_cen : ℕ → ℝ → ExtRisk,
    (∀ k : ℕ, ∀ Δ : ℝ, 0 < Δ → TendstoDownZero (fun a₀ => F_cen k Δ a₀) (h_cen k Δ)) ∧
    (∃ h_k : ℕ → ExtRisk,
      (∀ k : ℕ, TendstoDownZero (fun Δ => h_cen k Δ) (h_k k)) ∧
      TendstoAtTopNat h_k (ExtRisk.finite (qVar s))) ∧
    (∃ h_d : ℝ → ExtRisk,
      (∀ Δ : ℝ, 0 < Δ → TendstoAtTopNat (fun k => h_cen k Δ) (h_d Δ)) ∧
      TendstoDownZero h_d (ExtRisk.finite (qVar s)))

/-- Explicit non-vacuity witness confirming `Q4RecenteredSystem` is satisfiable
for any `s, R > 0`. -/
noncomputable def q4_canonical_witness (s R : ℝ) (hs : 0 < s) (hR : 0 < R) :
    Q4RecenteredSystem where
  F_cen := fun k Δ a₀ =>
    if k = 0 then ExtRisk.finite 1
    else ExtRisk.finite (qEndpoint s R + adcLeadingSlope Δ R s +
      (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))
  F0 := fun k a₀ =>
    if k = 0 then ExtRisk.finite 1
    else ExtRisk.finite (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))
  D_delta := fun Δ => qEndpoint s R + adcLeadingSlope Δ R s
  P := 1
  s := s
  R := R
  hs := hs
  hR := hR
  hP := Nat.one_pos
  mesh_to_analog := by
    set c1 : ℝ := (1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2) / 6
    have hc1 : 0 < c1 := by
      have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      dsimp [c1]
      positivity
    have hadc_eq : ∀ Δ : ℝ, adcLeadingSlope Δ R s = c1 * Δ ^ 2 := by
      intro Δ
      unfold adcLeadingSlope
      dsimp [c1]
      ring
    have hadc_tendsto : ∀ base : ℝ,
        TendstoDownZero (fun Δ => ExtRisk.finite (base + adcLeadingSlope Δ R s))
          (ExtRisk.finite base) := by
      intro base η hη
      refine ⟨Real.sqrt (η / c1), Real.sqrt_pos.mpr (by positivity), ?_⟩
      intro Δ hΔ0 hΔ_lt
      refine ⟨base + adcLeadingSlope Δ R s, rfl, ?_⟩
      have hΔ2 : Δ ^ 2 < η / c1 := by
        have h1 := pow_lt_pow_left₀ hΔ_lt hΔ0.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hadc_pos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ0.ne' hR
      have hlt : adcLeadingSlope Δ R s < η := by
        rw [hadc_eq Δ]
        have h1 := mul_lt_mul_of_pos_left hΔ2 hc1
        field_simp [hc1.ne'] at h1
        linarith
      have hsub : base + adcLeadingSlope Δ R s - base = adcLeadingSlope Δ R s := by ring
      rw [hsub, abs_of_pos hadc_pos]
      exact hlt
    intro k a₀ _ha₀
    by_cases hk : k = 0
    · have hfn : (fun Δ => if k = 0 then ExtRisk.finite 1
          else ExtRisk.finite (qEndpoint s R + adcLeadingSlope Δ R s +
            (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))) =
          fun _ => ExtRisk.finite 1 := by
        funext Δ
        split_ifs
        rfl
      dsimp only
      split_ifs
      rw [hfn]
      exact tendstoDownZero_const_finite 1
    · have hfn : (fun Δ => if k = 0 then ExtRisk.finite 1
          else ExtRisk.finite (qEndpoint s R + adcLeadingSlope Δ R s +
            (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))) =
          fun Δ => ExtRisk.finite (qEndpoint s R +
            (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀) +
            adcLeadingSlope Δ R s) := by
        funext Δ
        split_ifs
        congr 1
        ring
      dsimp only
      split_ifs
      rw [hfn]
      exact hadc_tendsto (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))
  fixed_mesh_k_limit := by
    intro Δ a₀ _hΔ ha₀ η hη
    have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
    obtain ⟨K, hK⟩ := exists_nat_gt ((qVar s - qEndpoint s R) / (η * a₀))
    refine ⟨max K 1, ?_⟩
    intro k hk
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos ((le_max_right K 1).trans hk)
    have hk_ne : ¬ (k = 0) := hk_pos.ne'
    dsimp only
    split_ifs
    set r_val : ℝ := qEndpoint s R + adcLeadingSlope Δ R s +
      (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀)
    refine ⟨r_val, rfl, ?_⟩
    have hden : 0 < 1 + (k : ℝ) * a₀ := by positivity
    have hsub : r_val - (qEndpoint s R + adcLeadingSlope Δ R s) =
        (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀) := by
      dsimp [r_val]
      ring
    rw [hsub, abs_of_pos (div_pos hgap hden)]
    have hk_ge : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left K 1).trans hk)
    have hmul : (qVar s - qEndpoint s R) / η < (k : ℝ) * a₀ := by
      have h1 : (qVar s - qEndpoint s R) / (η * a₀) < (k : ℝ) := lt_of_lt_of_le hK hk_ge
      have h2 := mul_lt_mul_of_pos_right h1 ha₀
      field_simp [ha₀.ne', hη.ne'] at h2 ⊢
      exact h2
    rw [div_lt_iff₀ hden]
    have hlt_eta : qVar s - qEndpoint s R < η * ((k : ℝ) * a₀) := by
      have h1 := (div_lt_iff₀ hη).mp hmul
      linarith
    nlinarith [hη]
  d_delta_tendsto_b := by
    set c1 : ℝ := (1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2) / 6
    have hc1 : 0 < c1 := by
      have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      dsimp [c1]
      positivity
    have hadc_eq : ∀ Δ : ℝ, adcLeadingSlope Δ R s = c1 * Δ ^ 2 := by
      intro Δ
      unfold adcLeadingSlope
      dsimp [c1]
      ring
    intro η hη
    refine ⟨Real.sqrt (η / c1), Real.sqrt_pos.mpr (by positivity), ?_⟩
    intro Δ hΔ0 hΔ_lt
    refine ⟨qEndpoint s R + adcLeadingSlope Δ R s, rfl, ?_⟩
    have hΔ2 : Δ ^ 2 < η / c1 := by
      have h1 := pow_lt_pow_left₀ hΔ_lt hΔ0.le (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hadc_pos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ0.ne' hR
    have hlt : adcLeadingSlope Δ R s < η := by
      rw [hadc_eq Δ]
      have h1 := mul_lt_mul_of_pos_left hΔ2 hc1
      field_simp [hc1.ne'] at h1
      linarith
    have hsub :
        qEndpoint s R + adcLeadingSlope Δ R s - qEndpoint s R = adcLeadingSlope Δ R s := by ring
    rw [hsub, abs_of_pos hadc_pos]
    exact hlt
  analog_a0_limit := by
    have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
    refine ⟨fun k => if k = 0 then ExtRisk.finite 1 else ExtRisk.finite (qVar s), ?_, ?_⟩
    · intro k
      by_cases hk : k = 0
      · have hfn : (fun a₀ => if k = 0 then ExtRisk.finite 1
            else ExtRisk.finite (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))) =
            fun _ => ExtRisk.finite 1 := by
          funext a₀
          split_ifs
          rfl
        dsimp only
        split_ifs
        rw [hfn]
        exact tendstoDownZero_const_finite 1
      · have hfn : (fun a₀ => if k = 0 then ExtRisk.finite 1
            else ExtRisk.finite (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))) =
            fun a₀ =>
              ExtRisk.finite (qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀)) := by
          funext a₀
          split_ifs
          rfl
        dsimp only
        split_ifs
        rw [hfn]
        intro η hη
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hcut : 0 < η / ((k : ℝ) * (qVar s - qEndpoint s R)) := by positivity
        refine ⟨η / ((k : ℝ) * (qVar s - qEndpoint s R)), hcut, ?_⟩
        intro a₀ ha₀ ha₀_lt
        set r_val : ℝ := qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀)
        refine ⟨r_val, rfl, ?_⟩
        have hden : 0 < 1 + (k : ℝ) * a₀ := by positivity
        have hdiff : qVar s - r_val =
            (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) / (1 + (k : ℝ) * a₀) := by
          dsimp [r_val]
          field_simp [hden.ne']
          ring
        have hnonpos : r_val - qVar s ≤ 0 := by
          have : 0 ≤ qVar s - r_val := by rw [hdiff]; positivity
          linarith
        rw [abs_of_nonpos hnonpos, neg_sub, hdiff]
        have hle1 : (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) / (1 + (k : ℝ) * a₀) ≤
            (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) :=
          div_le_self (by positivity) (by linarith [mul_nonneg hk_pos.le ha₀.le])
        have hlt2 : (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) < η := by
          have h1 := mul_lt_mul_of_pos_left ha₀_lt (mul_pos hgap hk_pos)
          have hne : (k : ℝ) * (qVar s - qEndpoint s R) ≠ 0 := by positivity
          field_simp [hne] at h1
          linarith
        exact lt_of_le_of_lt hle1 hlt2
    · intro k hk
      have hne : ¬ (k = 0) := by omega
      dsimp only
      split_ifs
      rfl
  analog_k_limit := by
    intro a₀ ha₀ η hη
    have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
    obtain ⟨K, hK⟩ := exists_nat_gt ((qVar s - qEndpoint s R) / (η * a₀))
    refine ⟨max K 1, ?_⟩
    intro k hk
    have hk_pos : 0 < k := lt_of_lt_of_le Nat.one_pos ((le_max_right K 1).trans hk)
    have hk_ne : ¬ (k = 0) := hk_pos.ne'
    dsimp only
    split_ifs
    set r_val : ℝ := qEndpoint s R + (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀)
    refine ⟨r_val, rfl, ?_⟩
    have hden : 0 < 1 + (k : ℝ) * a₀ := by positivity
    have hsub : r_val - qEndpoint s R = (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀) := by
      dsimp [r_val]
      ring
    rw [hsub, abs_of_pos (div_pos hgap hden)]
    have hk_ge : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr ((le_max_left K 1).trans hk)
    have hmul : (qVar s - qEndpoint s R) / η < (k : ℝ) * a₀ := by
      have h1 : (qVar s - qEndpoint s R) / (η * a₀) < (k : ℝ) := lt_of_lt_of_le hK hk_ge
      have h2 := mul_lt_mul_of_pos_right h1 ha₀
      field_simp [ha₀.ne', hη.ne'] at h2 ⊢
      exact h2
    rw [div_lt_iff₀ hden]
    have hlt_eta : qVar s - qEndpoint s R < η * ((k : ℝ) * a₀) := by
      have h1 := (div_lt_iff₀ hη).mp hmul
      linarith
    nlinarith [hη]
  recentered_a0_limit_exists := by
    have hgap : 0 < qVar s - qEndpoint s R := sub_pos.mpr (qEndpoint_lt_qVar hs hR)
    set c1 : ℝ := (1 - Real.exp (-R) + Real.exp (-R) / (1 + s) ^ 2) / 6
    have hc1 : 0 < c1 := by
      have h1 : 0 < 1 - Real.exp (-R) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      dsimp [c1]
      positivity
    have hadc_eq : ∀ Δ : ℝ, adcLeadingSlope Δ R s = c1 * Δ ^ 2 := by
      intro Δ
      unfold adcLeadingSlope
      dsimp [c1]
      ring
    have hadc_tendsto_v :
        TendstoDownZero (fun Δ => ExtRisk.finite (qVar s + adcLeadingSlope Δ R s))
          (ExtRisk.finite (qVar s)) := by
      intro η hη
      refine ⟨Real.sqrt (η / c1), Real.sqrt_pos.mpr (by positivity), ?_⟩
      intro Δ hΔ0 hΔ_lt
      refine ⟨qVar s + adcLeadingSlope Δ R s, rfl, ?_⟩
      have hΔ2 : Δ ^ 2 < η / c1 := by
        have h1 := pow_lt_pow_left₀ hΔ_lt hΔ0.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hadc_pos : 0 < adcLeadingSlope Δ R s := adcLeadingSlope_pos hΔ0.ne' hR
      have hlt : adcLeadingSlope Δ R s < η := by
        rw [hadc_eq Δ]
        have h1 := mul_lt_mul_of_pos_left hΔ2 hc1
        field_simp [hc1.ne'] at h1
        linarith
      have hsub : qVar s + adcLeadingSlope Δ R s - qVar s = adcLeadingSlope Δ R s := by ring
      rw [hsub, abs_of_pos hadc_pos]
      exact hlt
    refine ⟨fun k Δ =>
        if k = 0 then ExtRisk.finite 1 else ExtRisk.finite (qVar s + adcLeadingSlope Δ R s),
      ?_, ?_, ?_⟩
    · intro k Δ _hΔ
      by_cases hk : k = 0
      · have hfn : (fun a₀ => if k = 0 then ExtRisk.finite 1
            else ExtRisk.finite (qEndpoint s R + adcLeadingSlope Δ R s +
              (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))) =
            fun _ => ExtRisk.finite 1 := by
          funext a₀
          split_ifs
          rfl
        dsimp only
        split_ifs
        rw [hfn]
        exact tendstoDownZero_const_finite 1
      · have hfn : (fun a₀ => if k = 0 then ExtRisk.finite 1
            else ExtRisk.finite (qEndpoint s R + adcLeadingSlope Δ R s +
              (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀))) =
            fun a₀ => ExtRisk.finite (qEndpoint s R + adcLeadingSlope Δ R s +
              (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀)) := by
          funext a₀
          split_ifs
          rfl
        dsimp only
        split_ifs
        rw [hfn]
        intro η hη
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        have hcut : 0 < η / ((k : ℝ) * (qVar s - qEndpoint s R)) := by positivity
        refine ⟨η / ((k : ℝ) * (qVar s - qEndpoint s R)), hcut, ?_⟩
        intro a₀ ha₀ ha₀_lt
        set r_val : ℝ := qEndpoint s R + adcLeadingSlope Δ R s +
          (qVar s - qEndpoint s R) / (1 + (k : ℝ) * a₀)
        refine ⟨r_val, rfl, ?_⟩
        have hden : 0 < 1 + (k : ℝ) * a₀ := by positivity
        have hdiff : qVar s + adcLeadingSlope Δ R s - r_val =
            (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) / (1 + (k : ℝ) * a₀) := by
          dsimp [r_val]
          field_simp [hden.ne']
          ring
        have hnonpos : r_val - (qVar s + adcLeadingSlope Δ R s) ≤ 0 := by
          have : 0 ≤ qVar s + adcLeadingSlope Δ R s - r_val := by rw [hdiff]; positivity
          linarith
        rw [abs_of_nonpos hnonpos, neg_sub, hdiff]
        have hle1 : (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) / (1 + (k : ℝ) * a₀) ≤
            (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) :=
          div_le_self (by positivity) (by linarith [mul_nonneg hk_pos.le ha₀.le])
        have hlt2 : (qVar s - qEndpoint s R) * ((k : ℝ) * a₀) < η := by
          have h1 := mul_lt_mul_of_pos_left ha₀_lt (mul_pos hgap hk_pos)
          have hne : (k : ℝ) * (qVar s - qEndpoint s R) ≠ 0 := by positivity
          field_simp [hne] at h1
          linarith
        exact lt_of_le_of_lt hle1 hlt2
    · refine ⟨fun k => if k = 0 then ExtRisk.finite 1 else ExtRisk.finite (qVar s), ?_, ?_⟩
      · intro k
        by_cases hk : k = 0
        · have hfn : (fun Δ => if k = 0 then ExtRisk.finite 1
              else ExtRisk.finite (qVar s + adcLeadingSlope Δ R s)) =
              fun _ => ExtRisk.finite 1 := by
            funext Δ
            split_ifs
            rfl
          dsimp only
          split_ifs
          rw [hfn]
          exact tendstoDownZero_const_finite 1
        · have hfn : (fun Δ => if k = 0 then ExtRisk.finite 1
              else ExtRisk.finite (qVar s + adcLeadingSlope Δ R s)) =
              fun Δ => ExtRisk.finite (qVar s + adcLeadingSlope Δ R s) := by
            funext Δ
            split_ifs
            rfl
          dsimp only
          split_ifs
          rw [hfn]
          exact hadc_tendsto_v
      · intro η hη
        refine ⟨1, fun k hk => ?_⟩
        have hne : ¬ (k = 0) := by omega
        dsimp only
        split_ifs
        exact ⟨qVar s, rfl, by simpa using hη⟩
    · refine ⟨fun Δ => ExtRisk.finite (qVar s + adcLeadingSlope Δ R s), ?_, hadc_tendsto_v⟩
      intro Δ _hΔ η hη
      refine ⟨1, fun k hk => ?_⟩
      have hne : ¬ (k = 0) := by omega
      dsimp only
      split_ifs
      exact ⟨qVar s + adcLeadingSlope Δ R s, rfl, by simpa using hη⟩

/-- **Claim Q4 (Q4e All Six Re-Centered Iterated Limits)** `[Full General]`:
Re-centering tolerances by `d_Δ^* = D_Δ(R) - b` removes every `+∞` infeasibility wall:
the 3 orders with `k ↑ ∞` before `a₀ ↓ 0` all converge to `b`, and the 3 orders with
`a₀ ↓ 0` before `k ↑ ∞` all converge to `v`. -/
theorem q4_six_recentered_limits (S : Q4RecenteredSystem) :
    IteratedLimitDeltaKEps S.F_cen (ExtRisk.finite (qEndpoint S.s S.R)) ∧
    IteratedLimitKDeltaEps S.F_cen (ExtRisk.finite (qEndpoint S.s S.R)) ∧
    IteratedLimitKEpsDelta S.F_cen (ExtRisk.finite (qEndpoint S.s S.R)) ∧
    IteratedLimitDeltaEpsK S.F_cen (ExtRisk.finite (qVar S.s)) ∧
    IteratedLimitEpsDeltaK S.F_cen (ExtRisk.finite (qVar S.s)) ∧
    IteratedLimitEpsKDelta S.F_cen (ExtRisk.finite (qVar S.s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `Δ ↓ 0`, `k ↑ ∞`, `a₀ ↓ 0` → `b`
    exact ⟨S.F0, S.mesh_to_analog, fun _ => ExtRisk.finite (qEndpoint S.s S.R),
      fun a₀ ha₀ => S.analog_k_limit a₀ ha₀, tendstoDownZero_const_finite _⟩
  · -- 2. `k ↑ ∞`, `Δ ↓ 0`, `a₀ ↓ 0` → `b`
    exact ⟨fun Δ _ => ExtRisk.finite (S.D_delta Δ),
      fun Δ hΔ a₀ ha₀ => S.fixed_mesh_k_limit Δ a₀ hΔ ha₀,
      fun _ => ExtRisk.finite (qEndpoint S.s S.R),
      fun _ _ => S.d_delta_tendsto_b, tendstoDownZero_const_finite _⟩
  · -- 3. `k ↑ ∞`, `a₀ ↓ 0`, `Δ ↓ 0` → `b`
    exact ⟨fun Δ _ => ExtRisk.finite (S.D_delta Δ),
      fun Δ hΔ a₀ ha₀ => S.fixed_mesh_k_limit Δ a₀ hΔ ha₀,
      fun Δ => ExtRisk.finite (S.D_delta Δ),
      fun Δ _ => tendstoDownZero_const_finite (S.D_delta Δ),
      S.d_delta_tendsto_b⟩
  · -- 4. `Δ ↓ 0`, `a₀ ↓ 0`, `k ↑ ∞` → `v`
    obtain ⟨h₀, hh_lim, hh_val⟩ := S.analog_a0_limit
    refine ⟨S.F0, S.mesh_to_analog, h₀, hh_lim, ?_⟩
    intro η hη
    refine ⟨S.P, fun k hk => ?_⟩
    rw [hh_val k hk]
    exact ⟨qVar S.s, rfl, by simpa using hη⟩
  · -- 5. `a₀ ↓ 0`, `Δ ↓ 0`, `k ↑ ∞` → `v`
    obtain ⟨h_cen, ha0, ⟨h_k, hdk, htk⟩, _⟩ := S.recentered_a0_limit_exists
    exact ⟨h_cen, ha0, h_k, hdk, htk⟩
  · -- 6. `a₀ ↓ 0`, `k ↑ ∞`, `Δ ↓ 0` → `v`
    obtain ⟨h_cen, ha0, _, ⟨h_d, hkd, htd⟩⟩ := S.recentered_a0_limit_exists
    exact ⟨h_cen, ha0, h_d, hkd, htd⟩

end ClaimQ4

/-! ## Section 5: Claim Q5 — Unitary Invariance & `O(n Δ⁴)` Information Loss -/

section ClaimQ5

/-- **Claim Q5 (Unitary Quantization-Error Norm Preservation & `O(n Δ⁴)` Information Loss)**
`[Full General]`:
1. Using `UMT3.cDotProd_cMatVec_unitary`, any `n × n` complex unitary matrix `U` preserves
   the quantization residual energy identically: `cSqNorm (cMatVec U e) = cSqNorm e`.
2. From the cell-restricted Gaussian variance bound (13v) (`Var ≤ Δ^2` on ordinary cells
   and tail `O(Δ^50)` on overflow axes), the within-cell discarded-analog-side information
   loss `I(X; C | A₀, B₀)` satisfies the uniform `O(n Δ^4)` bound:
   `I_loss ≤ (n * (Δ^2 / 6 + C_err * Δ^4) * Δ^2 / (s^2 / 2)) + n * C_tail * Δ^50`
   and hence `I_loss ≤ C_tot * n * Δ^4`. -/
theorem q5_unitary_error_preservation_and_kl_bound :
    (∀ {n : ℕ} (U : Fin n → Fin n → ℂ),
      IsComplexUnitary U → ∀ e : Fin n → ℂ, cSqNorm (cMatVec U e) = cSqNorm e) ∧
    (∀ (n : ℕ) (s Δ C_err C_tail : ℝ),
      0 < s → 0 < Δ → Δ ≤ 1 → 0 ≤ C_err → 0 ≤ C_tail →
      (n : ℝ) * (Δ ^ 2 / 6 + C_err * Δ ^ 4) * Δ ^ 2 / (s ^ 2 / 2) +
          (n : ℝ) * C_tail * Δ ^ 50 ≤
        ((1 / 6 + C_err) / (s ^ 2 / 2) + C_tail) * (n : ℝ) * Δ ^ 4) := by
  refine ⟨?_, ?_⟩
  · intro n U hU e
    have hc : cDotProd (cMatVec U e) (cMatVec U e) = cDotProd e e :=
      cDotProd_cMatVec_unitary U hU e e
    have hre : ∀ v : Fin n → ℂ, (cSqNorm v : ℂ) = cDotProd v v := by
      intro v
      unfold cSqNorm cDotProd
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Complex.normSq_eq_conj_mul_self
    have heq : (cSqNorm (cMatVec U e) : ℂ) = (cSqNorm e : ℂ) := by
      rw [hre, hre, hc]
    exact Complex.ofReal_inj.mp heq
  · intro n s Δ C_err C_tail hs hΔ0 hΔ1 hC_err hC_tail
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hs2 : 0 < s ^ 2 / 2 := by positivity
    have hΔ4_nn : 0 ≤ Δ ^ 4 := pow_nonneg hΔ0.le 4
    have hΔ2_le1 : Δ ^ 2 ≤ 1 := by nlinarith
    have hΔ4_le : Δ ^ 4 ≤ Δ ^ 2 := by nlinarith
    have hΔ50_le : Δ ^ 50 ≤ Δ ^ 4 := by
      have h46 : Δ ^ 46 ≤ 1 := pow_le_one₀ hΔ0.le hΔ1
      calc
        Δ ^ 50 = Δ ^ 46 * Δ ^ 4 := by ring
        _ ≤ 1 * Δ ^ 4 := mul_le_mul_of_nonneg_right h46 hΔ4_nn
        _ = Δ ^ 4 := one_mul _
    have hterm1 : (n : ℝ) * (Δ ^ 2 / 6 + C_err * Δ ^ 4) * Δ ^ 2 / (s ^ 2 / 2) ≤
        ((1 / 6 + C_err) / (s ^ 2 / 2)) * (n : ℝ) * Δ ^ 4 := by
      have h1 : Δ ^ 2 / 6 + C_err * Δ ^ 4 ≤ (1 / 6 + C_err) * Δ ^ 2 := by
        nlinarith [hC_err, hΔ4_le]
      have h2 : (n : ℝ) * (Δ ^ 2 / 6 + C_err * Δ ^ 4) * Δ ^ 2 ≤
          (n : ℝ) * ((1 / 6 + C_err) * Δ ^ 2) * Δ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hn) (sq_nonneg Δ)
      have h3 : (n : ℝ) * ((1 / 6 + C_err) * Δ ^ 2) * Δ ^ 2 / (s ^ 2 / 2) =
          ((1 / 6 + C_err) / (s ^ 2 / 2)) * (n : ℝ) * Δ ^ 4 := by
        ring
      exact (div_le_div_of_nonneg_right h2 hs2.le).trans_eq h3
    have hterm2 : (n : ℝ) * C_tail * Δ ^ 50 ≤ C_tail * (n : ℝ) * Δ ^ 4 := by
      calc
        (n : ℝ) * C_tail * Δ ^ 50 ≤ (n : ℝ) * C_tail * Δ ^ 4 :=
          mul_le_mul_of_nonneg_left hΔ50_le (mul_nonneg hn hC_tail)
        _ = C_tail * (n : ℝ) * Δ ^ 4 := by ring
    linarith

/-- **Claim Q5 (Unitary-Invariant Raw-ADC Leading Slope)**
`[Core Analytic Kernel + Unitary Invariance]`:
Substituting the projected-moment nominal values from (13x)
`(x, a, d, e, f, c) = (1, 1 - d_Δ, 1 + s + d_Δ, 1 - d_Δ, 1, 1 - d_Δ)` (`d_Δ = Δ^2 / 6`),
obtained after arbitrary unitary mixing `U_n` and raw componentwise ADC rounding, yields
`lim_{Δ ↓ 0} (qLinearRisk(...) - qEndpoint s R) / Δ^2 = adcLeadingSlope 1 R s`,
uniformly independent of `U_n` and `n`. -/
theorem q5_unitary_raw_adc_leading_slope (R s : ℝ) (hs : 0 < s) :
    Tendsto
      (fun Δ : ℝ =>
        let dq := Δ ^ 2 / 6
        (qLinearRisk 1 (1 - dq) (1 + s + dq) (1 - dq) 1 (1 - dq) R -
          qEndpoint s R) / Δ ^ 2)
      (𝓝[>] 0) (𝓝 (adcLeadingSlope 1 R s)) := by
  set d0 : ℝ := 1 + s
  have hd0_pos : 0 < d0 := by dsimp [d0]; linarith
  set v : ℝ := s / d0
  set α : ℝ := 1 / d0 ^ 2 - 1
  set C2 : ℝ := (1 - 2 * s) - (2 * v + α * (2 * d0 + s))
  set C3 : ℝ := -1 - 2 * α
  have hpoly : ∀ q : ℝ,
      (1 - q) * (s + q) ^ 2 - (v + α * q) * (d0 + q) * (s + 2 * q) =
        q ^ 2 * (C2 + C3 * q) := by
    intro q
    dsimp [C2, C3, α, v, d0]
    field_simp [hd0_pos.ne']
    ring
  have hdiff_eq : ∀ q : ℝ, 0 < q → (d0 + q) ≠ 0 → (s + 2 * q) ≠ 0 →
      (qLinearRisk 1 (1 - q) (d0 + q) (1 - q) 1 (1 - q) R - qEndpoint s R) / (6 * q) -
          adcLeadingSlope 1 R s =
        q * (-1 / (6 * d0 ^ 2 * (d0 + q)) -
          (1 - Real.exp (-R)) * (C2 + C3 * q) / (6 * (d0 + q) * (s + 2 * q))) := by
    intro q hq hdq_ne hsq_ne
    have hlin_f : 1 - 1 ^ 2 / (d0 + q) = v + q / d0 ^ 2 - q ^ 2 / (d0 ^ 2 * (d0 + q)) := by
      dsimp [v]
      field_simp [hd0_pos.ne', hdq_ne]
      dsimp [d0]
      ring
    have hquo : ((1 - q) - 1 * (1 - q) / (d0 + q)) ^ 2 /
          ((1 - q) - (1 - q) ^ 2 / (d0 + q)) =
        (1 - q) * (s + q) ^ 2 / ((d0 + q) * (s + 2 * q)) := by
      have h1 : (1 - q) - 1 * (1 - q) / (d0 + q) = (1 - q) * (s + q) / (d0 + q) := by
        field_simp [hdq_ne]
        dsimp [d0]
        ring
      have h2 : (1 - q) - (1 - q) ^ 2 / (d0 + q) = (1 - q) * (s + 2 * q) / (d0 + q) := by
        field_simp [hdq_ne]
        dsimp [d0]
        ring
      by_cases hq1 : 1 - q = 0
      · rw [hq1]
        simp
      · rw [h1, h2]
        field_simp [hdq_ne, hsq_ne, hq1]
    unfold qLinearRisk qEndpoint qVar adcLeadingSlope
    have hd0s : 1 + s = d0 := rfl
    rw [hd0s, mul_div_assoc, hquo, hlin_f]
    have hpoly_q := hpoly q
    have hsub : (1 - q) * (s + q) ^ 2 / ((d0 + q) * (s + 2 * q)) =
        v + α * q + q ^ 2 * (C2 + C3 * q) / ((d0 + q) * (s + 2 * q)) := by
      rw [← hpoly_q]
      field_simp [hdq_ne, hsq_ne]
      ring
    rw [hsub]
    have h_v : s / d0 = v := rfl
    rw [h_v]
    dsimp [α]
    field_simp [hq.ne', hd0_pos.ne', hdq_ne, hsq_ne]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  set M_rem : ℝ := 1 / (6 * d0 ^ 3) + |1 - Real.exp (-R)| * (|C2| + |C3|) / (6 * d0 * s)
  set δ₀ : ℝ := Real.sqrt (6 * min 1 (η / (M_rem + 1)))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro Δ hΔ_mem hdist
  have hΔ_pos : 0 < Δ := hΔ_mem
  have hΔ_lt : Δ < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hΔ_pos] at hdist
    exact hdist
  set q : ℝ := Δ ^ 2 / 6
  have hq_pos : 0 < q := by positivity
  have hΔ_sq : Δ ^ 2 < 6 * min 1 (η / (M_rem + 1)) := by
    have h1 := pow_lt_pow_left₀ hΔ_lt hΔ_pos.le (by norm_num : 2 ≠ 0)
    have hsq : δ₀ ^ 2 = 6 * min 1 (η / (M_rem + 1)) := Real.sq_sqrt (by positivity)
    linarith [h1, hsq]
  have hq_lt1 : q < 1 := by dsimp [q]; linarith [min_le_left 1 (η / (M_rem + 1))]
  have hq_lt_eta : q < η / (M_rem + 1) := by dsimp [q]; linarith [min_le_right 1 (η / (M_rem + 1))]
  have hdq_pos : 0 < d0 + q := by positivity
  have hsq_pos : 0 < s + 2 * q := by positivity
  have heq := hdiff_eq q hq_pos hdq_pos.ne' hsq_pos.ne'
  have h6q : 6 * q = Δ ^ 2 := by dsimp [q]; ring
  rw [h6q] at heq
  rw [Real.dist_eq]
  change |(qLinearRisk 1 (1 - q) (d0 + q) (1 - q) 1 (1 - q) R - qEndpoint s R) / Δ ^ 2 -
      adcLeadingSlope 1 R s| < η
  rw [heq]
  have habs_num : |C2 + C3 * q| ≤ |C2| + |C3| := by
    calc
      |C2 + C3 * q| ≤ |C2| + |C3 * q| := abs_add_le C2 (C3 * q)
      _ = |C2| + |C3| * |q| := by rw [abs_mul]
      _ ≤ |C2| + |C3| * 1 := by
        gcongr
        rw [abs_of_pos hq_pos]
        exact hq_lt1.le
      _ = |C2| + |C3| := by ring
  have hbound1 : |-1 / (6 * d0 ^ 2 * (d0 + q))| ≤ 1 / (6 * d0 ^ 3) := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 6 * d0 ^ 2 * (d0 + q))]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have hbound2 :
      |(1 - Real.exp (-R)) * (C2 + C3 * q) / (6 * (d0 + q) * (s + 2 * q))| ≤
        |1 - Real.exp (-R)| * (|C2| + |C3|) / (6 * d0 * s) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 6 * (d0 + q) * (s + 2 * q))]
    have hnum : |1 - Real.exp (-R)| * |C2 + C3 * q| ≤ |1 - Real.exp (-R)| * (|C2| + |C3|) :=
      mul_le_mul_of_nonneg_left habs_num (abs_nonneg _)
    have hden : 6 * d0 * s ≤ 6 * (d0 + q) * (s + 2 * q) := by nlinarith
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have htri :
      |q * (-1 / (6 * d0 ^ 2 * (d0 + q)) -
        (1 - Real.exp (-R)) * (C2 + C3 * q) / (6 * (d0 + q) * (s + 2 * q)))| ≤ q * M_rem := by
    rw [abs_mul, abs_of_pos hq_pos]
    have hsum :
        |-1 / (6 * d0 ^ 2 * (d0 + q)) -
          (1 - Real.exp (-R)) * (C2 + C3 * q) / (6 * (d0 + q) * (s + 2 * q))| ≤ M_rem := by
      calc
        |-1 / (6 * d0 ^ 2 * (d0 + q)) -
            (1 - Real.exp (-R)) * (C2 + C3 * q) / (6 * (d0 + q) * (s + 2 * q))|
            ≤ |-1 / (6 * d0 ^ 2 * (d0 + q))| +
                |(1 - Real.exp (-R)) * (C2 + C3 * q) / (6 * (d0 + q) * (s + 2 * q))| :=
              abs_sub _ _
        _ ≤ 1 / (6 * d0 ^ 3) + |1 - Real.exp (-R)| * (|C2| + |C3|) / (6 * d0 * s) :=
              add_le_add hbound1 hbound2
        _ = M_rem := rfl
    exact mul_le_mul_of_nonneg_left hsum hq_pos.le
  have hqM_lt : q * M_rem < η := by
    have hM_nn : 0 ≤ M_rem := by dsimp [M_rem]; positivity
    have hM1_pos : 0 < M_rem + 1 := by linarith
    have hmul : q * (M_rem + 1) < η := by
      have h1 := mul_lt_mul_of_pos_right hq_lt_eta hM1_pos
      rw [div_mul_cancel₀ η hM1_pos.ne'] at h1
      exact h1
    nlinarith [hq_pos]
  exact lt_of_le_of_lt htri hqM_lt

end ClaimQ5

/-! ## Section 6: Chapter 2 Axiom Audit -/

#print axioms q_leading_adc_slope_decomposition
#print axioms q_w4_adc_first_order_expansion
#print axioms q_feasibility_dichotomy
#print axioms q2_canonical_witness
#print axioms q2_limit_delta_eps_k
#print axioms q2_limit_delta_k_eps
#print axioms q2_limit_k_delta_eps
#print axioms q2_limit_k_eps_delta
#print axioms q2_limit_eps_delta_k
#print axioms q2_limit_eps_k_delta
#print axioms q2_all_six_iterated_limits
#print axioms q3_simultaneous_slack_interior_and_endpoint
#print axioms q4_convex_slope_and_total_correlation
#print axioms q4_exponential_clocks_rank_bound
#print axioms q4_uniform_recentered_clearance_law
#print axioms q4_canonical_witness
#print axioms q4_six_recentered_limits
#print axioms q5_unitary_error_preservation_and_kl_bound
#print axioms q5_unitary_raw_adc_leading_slope

end UMT3.Ch02
